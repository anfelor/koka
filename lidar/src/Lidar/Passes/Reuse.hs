-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------

{- Drop-guided reuse (after Perceus, before drop specialization).

  A drop of a box that is a heap block becomes `let r = reuse z in drop z.contents; e`: if the
  box was unique, its block is kept as a reuse credit `r` (`DropSpec` expands the form). A
  `free` of a credit (from Perceus's `reuse`, or from `Lazy`) keeps the credit instead. A box of the same
  size that is allocated in the continuation of the drop uses that block. A credit
  that is used in some branch of a case is freed in the other branches.
  Credit descriptions follow payload destructuring and credit aliases, allowing
  code generation to specialize `box@r` by omitting unchanged field stores.
  Closures get no credits. The body of a join point (which runs at most once) asks
  its jumps for the credits it needs as extra parameters: an allocation that finds
  no credit adds one. A jump passes an available credit of each size, or an empty one.
  Credit parameters get a description when their nonempty arguments agree on it.
  The body of a recursive join point, like a closure, gets no credits from its jumps.
  A join body asks for its credits before its jumps are seen, so all of them may pass empty
  ones. Such credits are removed at the end (`emptyCredits`).
-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
module Lidar.Passes.Reuse( reuseProgram ) where

import qualified Data.Map as M
import Data.List( nub, transpose, (\\) )
import Data.Maybe( fromMaybe )
import Data.Functor.Identity( Identity(..) )
import Lidar.Name
import Lidar.Syntax
import Lidar.Traversal( child, descendA, descendE, descendV, fvV, jumpArgs, mapA, mapV, destructAOf, destructVOf, dsAlts, dsBuild, dsScrut )
import Lidar.Passes.Common( defGamma, dropValue, trivialTy, NameSupply, freshFor, freshPathFrom, perBody, reuseChildren, scopeOf, substJump )
import Lidar.Env( Env, envOf, boxContents, reuseSize, dataBody, M, ask, asks, evalM, get, gets, liftE, local, modify, put, state )
import Lidar.Query( Gamma, bindAll, inferV, inferAVar, globType, lamGamma, inferVar, altTypes, unboxRuGamma, copyRuGamma, dropRuCredit, reuseBoxGamma, allocRuGamma, lockGamma, uniqueGamma, inferE, noJoins )

-- credits with the size of their block
type Credits = [(Path,Int)]

-- `reJoins`: the sizes of the credits that each join point in scope asks for
data REnv = REnv{ reEnv :: Env, reGamma :: Gamma, reJoins :: M.Map Name [Int] }

-- `rsCredits`: the available credits, newest first;
-- `rsAsked`: in the body of a join point, the credits that it asks for;
-- `rsPassed`: for each credit that a join point asks for, the descriptions of the credits
-- that its jumps pass (not the empty ones)
data RS = RS{ rsUniq :: NameSupply, rsCredits :: Credits, rsAsked :: Maybe Credits, rsPassed :: M.Map Name [[Maybe Contents]] }

type R a = M REnv RS a

fresh :: R Path
fresh = state (\s -> let (x,u) = freshPathFrom "ru" (rsUniq s) in (x,s{ rsUniq = u }))

credits :: R Credits
credits = gets rsCredits

setCredits :: Credits -> R ()
setCredits cs = modify (\s -> s{ rsCredits = cs })

asked :: R Credits
asked = gets (fromMaybe [] . rsAsked)

-- use up a credit
spend :: Path -> R ()
spend r = credits >>= setCredits . filter ((/= r) . fst)

-- a credit for a block of n bytes: an available one, or one asked for by a join point body
takeCredit :: Int -> R (Maybe Path)
takeCredit n
  = do cs <- credits
       case [r | (r,m) <- cs, m == n] of
         (r:_) -> spend r >> return (Just r)
         [] -> do mbAsked <- gets rsAsked
                  case mbAsked of
                    Just as -> do r <- fresh
                                  modify (\s -> s{ rsAsked = Just (as ++ [(r,n)]) })
                                  return (Just r)
                    Nothing -> return Nothing

-- closures start without credits; a join point body may ask for them
scope :: Maybe Credits -> R a -> R (a, Maybe Credits)
scope ask action
  = do s <- get
       put s{ rsCredits = [], rsAsked = ask }
       x <- action
       s' <- get
       put s'{ rsCredits = rsCredits s, rsAsked = rsAsked s }
       return (x, rsAsked s')

-- | Reuse in the definitions that do not opt out of it.
reuseProgram :: Program -> (Program,[String])
reuseProgram prog = perBody reuseDef prog
  where
    reuseDef d
      | passReuse (passesOf d) = emptyCredits <$> evalM (ruE (defBody d)) (REnv (envOf prog) (defGamma d) M.empty) (RS (freshFor d) [] Nothing M.empty)
      | otherwise = Right (defBody d)

bind :: [(Path,Ty)] -> R a -> R a
bind bs = local (\re -> re{ reGamma = bindAll bs (reGamma re) })

withGamma :: Gamma -> R a -> R a
withGamma g = local (\re -> re{ reGamma = g })

typeOfV :: VVal -> R VType
typeOfV v = do re <- ask
               liftE (inferV (reEnv re) (reGamma re) v)

typeOfName :: Path -> R Ty
typeOfName x = asks reGamma >>= liftE . (`inferVar` x)

-- expressions

ruE :: VExpr -> R VExpr
ruE expr
  | Just ds <- destructVOf expr
  = do t   <- typeOfV (dsScrut ds)
       env <- asks reEnv
       tss <- liftE (altTypes env (V t) expr)
       v   <- ruV (dsScrut ds)
       es  <- branches [(zip xs ts,e) | ((xs,e),ts) <- zip (dsAlts ds) tss]
       return (dsBuild ds v es)
ruE expr
  | Just ds <- destructAOf expr
  = do t <- typeOfName (dsScrut ds)
       env <- asks reEnv
       tss <- liftE (altTypes env t expr)
       es <- branches [(zip xs ts,e) | ((xs,e),ts) <- zip (dsAlts ds) tss]
       return (dsBuild ds (dsScrut ds) es)
ruE expr
  = case expr of
      Let x t e1 e2
        -> do e1' <- ruE e1
              -- Keep descriptions that are still in scope through credit aliases.
              re <- ask
              t' <- case t of
                      VReuse _ _ Nothing -> liftE (inferE (reEnv re) (reGamma re) noJoins e1')
                      _ -> return t
              Let x t' e1' <$> bind [(x,V t')] (ruE e2)
      LetGlob x g ts e
        -> do env <- asks reEnv
              t <- liftE (globType env g ts)
              LetGlob x g ts <$> bind [(x,V t)] (ruE e)
      Join j tvs ps e1 e2
        -> do (e1',as) <- scope (Just []) (bind [(x,V t) | (x,_,t) <- ps] (ruE e1))
              finishJoin j tvs ps e1' (fromMaybe [] as) e2
      JoinRec t ds e
        -> do let group = M.fromList [(joinName d,[]) | d <- ds]
              ds' <- mapM (\d -> (\(e1,_) -> d{ joinBody = e1 }) <$> scope Nothing (local (\re -> re{ reJoins = group }) (bind [(x,V t') | (x,_,t') <- joinParams d] (ruE (joinBody d))))) ds
              JoinRec t ds' <$> local (\re -> re{ reJoins = M.union group (reJoins re) }) (ruE e)
      Jump j ts vs
        -> do vs' <- mapM ruV vs
              ns  <- asks (M.findWithDefault [] j . reJoins)
              rs  <- mapM takeCredit ns
              g   <- asks reGamma
              let described r = case M.lookup r g of
                                  Just (V (VReuse _ _ d)) -> [d]
                                  _ -> [Nothing]
              modify (\s -> s{ rsPassed = M.insertWith (zipWith (++)) j (map (maybe [] described) rs) (rsPassed s) })
              return (Jump j ts (vs' ++ [maybe (NoReuse n Nothing) Var r | (r,n) <- zip rs ns]))
      CaseLit v alts def
        -> do es <- branches [([],e) | e <- map snd alts ++ [def]]
              return (CaseLit v (zip (map fst alts) es) (last es))
      Drop x e
        -> do g <- asks reGamma
              t <- liftE (inferVar g x)
              env <- asks reEnv
              case t of
                V _ -> Drop x <$> ruE e   -- a context, whose block is not reused
                A a -> dropA env a
          where
            dropA env a
              = case boxContents a >>= reuseSize of
                  Right n -> do r <- fresh
                                g <- asks reGamma
                                t <- liftE (dropRuCredit g x)
                                bind [(r,V t)] (offer r n (reuseDrop x r) (Drop x) e)
                  -- A single-constructor datatype (such as FIP padding) can hide
                  -- a reusable box. Unrolling transfers ownership without copying.
                  Left _ | Right b@(ABox s) <- dataBody env a, Right _ <- reuseSize s
                    -> do let y = child x SRoll
                          g <- asks reGamma
                          reuseChildren (scopeOf (M.keys g)) . Unroll x y <$> bind [(y,A b)] (ruE (Drop y e))
                  Left _ -> Drop x <$> ruE e
      Free r e
        -> do t <- typeOfName r
              case t of
                V (VReuse _ n _) -> offer r n return (Free r) e
                _ -> fail ("free of a non-credit: " ++ show r)
      IsUnique x e1 e2
        -> do g <- asks reGamma
              es <- branchActions [withGamma (uniqueGamma g x) (ruE e1), ruE e2]
              return (IsUnique x (es !! 0) (es !! 1))
      IfFull r e1 e2
        -> do es <- branches [([],e1),([],e2)]
              return (IfFull r (es !! 0) (es !! 1))
      UnboxRu v e
        -> do g <- asks reGamma
              g' <- liftE (unboxRuGamma g v)
              UnboxRu v <$> withGamma g' (ruE e)
      CopyRu z r e
        -> do g <- asks reGamma
              g' <- liftE (copyRuGamma g z r)
              CopyRu z r <$> withGamma g' (ruE e)
      AllocRu z r e
        -> do g <- asks reGamma
              g' <- liftE (allocRuGamma g z r)
              AllocRu z r <$> withGamma g' (ruE e)
      DropRu{} -> fail ("unexpected drop-reuse before Reuse: " ++ show expr)
      -- a `free r` in the body is offered as any other
      ReuseBox t r e
        -> do g <- asks reGamma
              g' <- liftE (reuseBoxGamma g t r)
              ReuseBox t r <$> withGamma g' (ruE e)
      Lock z e
        -> do re <- ask
              g' <- liftE (lockGamma (reGamma re) z)
              Lock z <$> withGamma g' (ruE e)
      Ret _ -> plain
      Unreachable _ _ -> plain
      Call _ _ _ -> plain
      App _ _ -> plain
      Gen _ _ -> plain
      Append{} -> plain
      Plug{} -> plain
      CtxCopy{} -> plain
      CastEv{} -> plain
      Exceptional{} -> plain
      Total k e -> Total k <$> bind [(k,V VWorld)] (ruE e)
      Memoize{} -> plain
      Dup n x e -> Dup n x <$> ruE e
      -- destructuring forms are handled above
      Proj{} -> plain
      CaseV{} -> plain
      IsNull{} -> plain
      CaseA{} -> plain
      SplitA{} -> plain
      IfWhnf{} -> plain
      Deref{} -> plain
      LetCast{} -> plain
      Unroll{} -> plain
      Unbox{} -> plain
      Unscalar{} -> plain
      Unpack{} -> plain
      CaseOpen{} -> plain
  where
    plain = descendE pure ruV (\_ e -> ruE e) expr

-- Add the credits that the body asks for as parameters.
finishJoin :: Name -> [TVar] -> [(Path,Mode,VType)] -> VExpr -> Credits -> VExpr -> R VExpr
finishJoin j tvs ps body rs entry
  = do entry' <- local (\re -> re{ reJoins = M.insert j (map snd rs) (reJoins re) }) (ruE entry)
       ds <- gets (M.findWithDefault [] j . rsPassed)
       modify (\s -> s{ rsPassed = M.delete j (rsPassed s) })
       g <- asks reGamma
       let describe d = case nub d of
                          [Just c@(Contents _ v _)] | all (`M.member` g) (foldMap fvV v) -> Just c
                          _ -> Nothing
       return (Join j tvs (ps ++ [(r,Owned,VReuse MaybeEmpty n (describe d)) | ((r,n),d) <- zip rs (ds ++ repeat [])]) body entry')

-- `drop x; e` as `let r = reuse x in drop x.contents; e` (reading the contents first)
reuseDrop :: Path -> Path -> VExpr -> R VExpr
reuseDrop x r e
  = do re <- ask
       s <- liftE (inferAVar (reGamma re) x >>= boxContents)
       let y = child x SContents
           readY = if M.member y (reGamma re) then id else Unbox x y
       dropped <- dropValue (trivialTy (reEnv re)) fresh (scopeOf (y : M.keys (reGamma re))) y (V s) e
       return (readY (ReuseBox x r dropped))

-- Make a credit available in the continuation; retain the original operation if unused.
offer :: Path -> Int -> (VExpr -> R VExpr) -> (VExpr -> VExpr) -> VExpr -> R VExpr
offer r n use unusedOp e
  = do credits >>= setCredits . ((r,n) :)
       t <- asks (M.findWithDefault (V (VReuse MaybeEmpty n Nothing)) r . reGamma)
       e' <- bind [(r,t)] (ruE e)
       unused <- any ((== r) . fst) <$> credits
       if unused then do spend r
                         return (unusedOp e')
                 else use e'

-- every branch starts with the same credits, plus those that earlier branches asked for;
-- credits used in some branch are freed in the others
branches :: [([(Path,Ty)],VExpr)] -> R [VExpr]
branches alts = branchActions [bind bs (ruE e) | (bs,e) <- alts]

branchActions :: [R VExpr] -> R [VExpr]
branchActions alts
  = do cs <- credits
       as0 <- asked
       let run [] = return []
           run (action:rest)
             = do as <- asked
                  let avail = cs ++ (as \\ as0)
                  setCredits avail
                  e' <- action
                  left <- credits
                  as' <- asked
                  let used = [r | (r,_) <- avail ++ (as' \\ as), r `notElem` map fst left]
                  rs <- run rest
                  return ((e',used):rs)
       rs <- run alts
       let usedAny = nub (concatMap snd rs)
       setCredits [c | c <- cs, fst c `notElem` usedAny]
       return [freeAll e [r | r <- usedAny, r `notElem` used] | (e,used) <- rs]
  where
    freeAll e@Unreachable{} _ = e
    freeAll e rs = foldr Free e rs

-- Remove the credit parameters of join points whose jumps all pass empty credits, top down, so
-- that a credit that a body passes on to a nested join point is empty there too. Allocations in
-- an empty credit are fresh, its `free`s vanish, and where it is passed, it is an empty credit
-- of the same type.
emptyCredits :: VExpr -> VExpr
emptyCredits = emptyE M.empty

-- `es`: the credits in scope that are empty, with their types
emptyE :: M.Map Path VType -> VExpr -> VExpr
emptyE es expr
  = case expr of
      Join j tvs ps e1 e0
        -> let e0' = emptyE es e0
               isEmpty (_,_,VReuse{}) vs = all isNoReuse vs
               isEmpty _ _ = False
               gone = zipWith isEmpty ps (transpose (jumpArgs j e0') ++ repeat [])
               keep xs = [x | (x,False) <- zip xs gone]
               es' = M.union (M.fromList [(x,t) | ((x,_,t),True) <- zip ps gone]) es
           in Join j tvs (keep ps) (emptyE es' e1) (substJump j (\ts -> Jump j ts . keep) e0')
      Free r e | M.member r es -> emptyE es e
      IfFull r _ e2 | M.member r es -> emptyE es e2
      _ -> runIdentity (descendE pure (Identity . emptyV es) (\_ e -> Identity (emptyE es e)) expr)
  where
    isNoReuse v = case v of
                    NoReuse _ _ -> True
                    _ -> False

emptyV :: M.Map Path VType -> VVal -> VVal
emptyV es val
  = case val of
      Var r | Just (VReuse _ n p) <- M.lookup r es -> NoReuse n p
      _ -> mapV (emptyA es) (emptyV es) val

emptyA :: M.Map Path VType -> AVal -> AVal
emptyA es val
  = case val of
      BoxAt r v | M.member r es -> Box (emptyV es v)
      Lam ps t e -> Lam ps t (emptyE es e)
      _ -> mapA id (emptyA es) (emptyV es) val

-- values: inner boxes are allocated first

ruV :: VVal -> R VVal
ruV (Context b k) = Context b <$> bind [(nameHole,V (VPtr b))] (ruV k)
ruV v = descendV ruA ruV v

ruA :: AVal -> R AVal
ruA val
  = case val of
      Lam ps r e -> do g <- asks reGamma
                       Lam ps r . fst <$> scope Nothing (withGamma (lamGamma ps e g) (ruE e))
      Box w -> do tw <- typeOfV w
                  w' <- ruV w
                  case reuseSize tw of
                    Right n -> maybe (Box w') (`BoxAt` w') <$> takeCredit n
                    Left _ -> return (Box w')
      _ -> descendA pure ruA ruV val
