-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------

{- Lifting of closures without captures.

  A lambda without free variables is a top-level function: each becomes a `DefFun`
  `@lam<n>-f`, with the free type variables of the lambda as its type parameters, and is used
  as the static closure `Fun g` (instantiated with those variables). `Fun` is ground, so
  `Closed` extracts the values that hold such closures.

  The lambdas are lifted bottom-up, so the body of a lifted lambda already uses the functions
  of the lambdas inside it. A lambda's parameters are owned (`[lam]`), as a closure needs
  (`[fun]`), and so is its result. A lambda that is not directly under a pointer keeps its
  form if it has free type variables, as its use needs a `[tyapp]`.

  An eta-expansion `fn(x̄) h[B̄](x̄)` is not lifted but becomes `h[B̄]` if h can be a closure
  (`[fun]`: owned parameters and result), so that it needs no function of its own.

  A call through a variable bound to a known function, `let x = ret h[B̄]`, is a direct call
  `h[B̄](v̄)`, so that an adapter calling x captures nothing and is lifted too. This includes a
  function that is lifted here, and one that elaboration casts: through `let cast[B] x = h[B̄]`,
  the call is the call of h at its type U, whose result is cast to that of B (`Build.castTo`);
  a token that B adds as the last parameter is not passed but paired with the result. The
  binding goes away if x has no other use.

  A lifted function has the annotation of the function it comes from, without allocations:
  `fip(n)` becomes `fip` and `fbip(n)` becomes `fbip`, as `CheckFip` requires of the
  functions passed as closures.
-}
module Lidar.Passes.LiftLams( liftLamsProgram ) where

import qualified Data.Map as M
import qualified Data.Set as S
import Control.Monad.State( State, runState, state )
import Data.List( mapAccumL, nub )
import Data.Maybe( fromMaybe )
import Lidar.Name( Name, makeHiddenName )
import Lidar.Syntax
import Lidar.Build( castTo )
import Lidar.Types( alphaEq, forallA, inst, tokenParam, unToken )
import Lidar.Traversal( descendA, descendAll, descendE, descendV, fvA, fvE, usedIn )
import Lidar.Passes.Common( NameSupply, freshFor, freshPathFrom, tvarsA )

liftLamsProgram :: Program -> Program
liftLamsProgram prog
  = prog{ progSigs = M.union (progSigs prog) (M.fromList [(defName d, sigOf d fip) | (d,fip) <- lifted])
        , progDefs = concat [ds ++ [d] | (d,ds) <- results] }
  where
    (_,results) = mapAccumL liftOne (M.keysSet (progSigs prog)) (progDefs prog)
    liftOne used d = let result@(_,ds) = liftDef (progSigs prog) used d
                     in (S.union used (S.fromList (map defName ds)), result)
    lifted = [(d, lambdaFip (fipOf (progSigs prog) (defName f))) | (f,ds) <- results, d <- ds]
    sigOf d = SigFun (defParams d) [(m,t) | (_,m,t) <- defArgs d] (defResMode d) (defRes d)

-- the annotation of a function lifted from a lambda of a function with the given annotation:
-- a closure may be called any number of times, so it allocates nothing
lambdaFip :: Fip -> Fip
lambdaFip fip
  = case fip of
      Fip _    -> Fip (AllocAtMost 0)
      Fbip _ t -> Fbip (AllocAtMost 0) t
      NoFip t  -> NoFip t

-- a definition with its lambdas lifted, and the functions of those lambdas
liftDef :: Sigs -> S.Set Name -> Def -> (Def,[Def])
liftDef sigs used def
  = let (body,(_,lifted,_)) = runState (liftE (defBody def)) (1,[],freshFor def)
    in (def{ defBody = body }, reverse lifted)
  where
    -- the next number, the functions so far (last first), and the fresh names
    liftE :: VExpr -> State (Int,[Def],NameSupply) VExpr
    liftE expr
      = case expr of
          Let x t e1 e2
            -> do e1' <- liftE e1
                  case knownFun e1' of
                    Just h -> do e2' <- liftE =<< directCalls x h e2
                                 return (if usedIn x (fvE e2') then Let x t e1' e2' else e2')
                    Nothing -> Let x t e1' <$> liftE e2
          LetCast v b x e
            -> do v' <- liftV v
                  case funVal v' of
                    Just (h,tys,u) -> do e' <- liftE =<< directCalls x (Known h tys (Just (u,VPtr b))) e
                                         return (if usedIn x (fvE e') then LetCast v' b x e' else e')
                    Nothing -> LetCast v' b x <$> liftE e
          _ -> descendE pure liftV (const liftE) expr

    liftV val
      = do val' <- descendV liftA liftV val
           case val' of
             Ptr _ (Lam ps _ e) | Just (h,ty,tys) <- eta ps e
               -> return (TyApp (Ptr ty (Fun h)) tys)
             Ptr _ lam@(Lam ps r e) | closed lam
               -> do let tvs = nub (tvarsA S.empty lam)
                     g <- define tvs ps r e
                     return (TyApp (Ptr (forallA tvs (AFun [(m,t) | (_,m,t) <- ps] r)) (Fun g)) (map AVar tvs))
             _ -> return val'

    liftA val
      = case val of
          Lam ps r e -> do e' <- liftE e
                           let lam = Lam ps r e'
                           case eta ps e' of
                             Just (h,_,[]) -> return (Fun h)
                             _ | closed lam && null (tvarsA S.empty lam) -> Fun <$> define [] ps r e'
                               | otherwise -> return lam
          _ -> descendA pure liftA liftV val

    closed lam = S.null (fvA lam)

    -- the function, its type and the type arguments of an eta-expansion of a function that
    -- can be a closure
    eta ps e
      = case e of
          Call h tys vs | vs == [Var x | (x,_,_) <- ps]
                        , Just (SigFun tvs qs Owned r _) <- M.lookup h sigs, all ((== Owned) . fst) qs
            -> Just (h, forallA tvs (AFun qs r), tys)
          _ -> Nothing

    define :: [TVar] -> [(Path,Mode,VType)] -> VType -> VExpr -> State (Int,[Def],NameSupply) Name
    define tvs ps r e
      = state (\(n,ds,ns) -> let (g,next) = freshLam n
                             in (g, (next, DefFun g tvs ps Owned r e InlineAuto (passesOf def) : ds, ns)))

    -- Hidden and ordinary names can have the same stem after adding the lambda prefix.
    freshLam n = let g = makeHiddenName ("lam" ++ show n) (defName def)
                 in if S.member g used then freshLam (n+1) else (g,n+1)

    -- the calls through x of the known function h, as direct calls
    directCalls :: Path -> Known -> VExpr -> State (Int,[Def],NameSupply) VExpr
    directCalls x h = go
      where
        go expr = case expr of
                    Deref (Var y) d (App d' vs) | y == x, d == d'
                      -> fromMaybe expr . callAt h vs <$> fresh
                    _ -> descendAll (const go) expr

    fresh :: State (Int,[Def],NameSupply) Path
    fresh = state (\(n,ds,ns) -> let (r,ns') = freshPathFrom "direct" ns in (r,(n,ds,ns')))

-- a known function `h[B̄]`, with its type `U` and the type `V` of a `[let-cast]` of it
data Known = Known Name [AType] (Maybe (VType,VType))

knownFun :: VExpr -> Maybe Known
knownFun e
  = case e of
      Ret v -> (\(h,tys,_) -> Known h tys Nothing) <$> funVal v
      _ -> Nothing

-- a function value `h[B̄]`, with its type
funVal :: VVal -> Maybe (Name,[AType],VType)
funVal v
  = case v of
      Ptr a (Fun h) -> Just (h,[],VPtr a)
      TyApp (Ptr (AForall tvs a) (Fun h)) tys -> Just (h,tys,VPtr (inst tvs tys a))
      TyApp (Ptr a (Fun h)) [] -> Just (h,[],VPtr a)
      _ -> Nothing

-- The direct call of a known function with the arguments of a call of its closure, with `res`
-- for its result if it is cast. Only the token and the result may differ in a cast.
callAt :: Known -> [VVal] -> Path -> Maybe VExpr
callAt (Known h tys cast) vs res
  = case cast of
      Nothing -> Just (Call h tys vs)
      Just (VPtr (AFun ps r), VPtr (AFun qs w))
        | (ps',tokU) <- tokenParam ps, (qs',tokV) <- tokenParam qs
        , not tokU || tokV, length ps' == length qs'
        , and (zipWith (\(_,p) (_,q) -> alphaEq p q) ps' qs')
        -> let call = Call h tys (if tokU then vs else take (length ps') vs)
           in case drop (length ps') vs of
                [k] | not tokU -> do w0 <- unToken w
                                     Let res r call <$> castTo r w0 res (\v -> Just (Ret (Tuple [v,k])))
                _ | alphaEq r w -> Just call
                  | otherwise -> Let res r call <$> castTo r w res (Just . Ret)
      Just _ -> Nothing
