-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- Establish path names at the Core-to-typed-IR boundary, right after elaboration.

  The binder of a destructuring of a variable `z` becomes `z` followed by the step of the
  destructuring form (`descendB`), so that its name says where it comes from. Every other
  binder is a root, and a root name is bound only once in a definition: a root that is bound
  again gets a fresh name. The intervening passes preserve these invariants; their
  output is checked directly, without repairing its binders.

  A path denotes one value, so it is bound at most once in a scope (`Check`): a destructuring
  of a variable whose binders in one of its alternatives are already in scope is that
  alternative. A cast of a variable `z` while `z.cast` is in scope casts `z.cast` instead,
  since that binder may have another type. The default alternative of `[case-a]` is only that if the default binder in
  scope comes from a `[case-a]` with the same alternatives, since its type depends on them.

  The names in a description need not be in scope (see `Contents`). A name out of scope is
  renamed like its first binder in the definition, so the pass runs twice: once to find the
  new names of the binders and once to rename. All binders of a name in a description are
  aliases (`Linear`), but their paths may differ.
-}
module Lidar.Passes.Paths( pathsProgram ) where

import qualified Data.Map as M
import qualified Data.Set as S
import Control.Monad.State
import Control.Monad( when )
import Data.Maybe( listToMaybe )
import Data.Functor.Const( Const(..) )
import Lidar.Types( Sub, Types(subst) )
import Lidar.Name
import Lidar.Syntax
import Lidar.Traversal( child, descendA, descendB, descendV, pathOf, scrutVar )
import Lidar.Passes.Common( replaceAType, replaceContents, replaceVType, substTypesV )

-- the new names of the variables in scope, and the new names in scope (also of variables whose
-- name an inner binder shadows)
data Ren = Ren{ renNames :: M.Map Path Path, renScope :: S.Set Path
              , renPacks :: M.Map Path [TVar]  -- witnesses of each unpack in scope
              , renTypes :: Sub, renTypeScope :: S.Set TVar }

-- bind variables to new names
bindRen :: [(Path,Path)] -> Ren -> Ren
bindRen bs ren = ren{ renNames = M.union (M.fromList bs) (renNames ren)
                    , renScope = S.union (S.fromList (map snd bs)) (renScope ren) }

noRen :: [TVar] -> Ren
noRen tvs = Ren M.empty S.empty M.empty M.empty (S.fromList tvs)

-- Keep enclosing witnesses available under shadowing binders. Types in annotations
-- have their own binders, which `subst` already handles capture-avoidantly.
bindTypes :: Ren -> [TVar] -> ([TVar],Ren)
bindTypes ren tvs = (xs, (aliasTypes ren tvs xs){ renTypeScope = S.union scope (S.fromList xs) })
  where
    scope = renTypeScope ren
    fresh = filter (`S.notMember` S.union scope (S.fromList tvs)) [0..]
    clashes = M.fromList (zip (filter (`S.member` scope) tvs) fresh)
    xs = [M.findWithDefault v v clashes | v <- tvs]

aliasTypes :: Ren -> [TVar] -> [TVar] -> Ren
aliasTypes ren tvs xs = ren{ renTypes = M.union aliases (foldr M.delete (renTypes ren) tvs) }
  where aliases = M.fromList [(v,AVar x) | (v,x) <- zip tvs xs, v /= x]

renameType :: Types t => Ren -> t -> t
renameType ren t | M.null (renTypes ren) = t
                 | otherwise = subst (renTypes ren) t

-- `rsUsed`: the root names bound so far; `rsBound`: each binder with its new name, newest first;
-- `rsRests`: the alternatives of the `[case-a]` that last bound each default binder
data RS = RS{ rsUniq :: Int, rsUsed :: S.Set Name, rsBound :: [(Path,Path)], rsRests :: M.Map Path [Int] }

-- the new names of the first binders of the variables of the definition (for descriptions)
type Global = M.Map Path Path

type R a = State RS a

pathsProgram :: Program -> Program
pathsProgram prog = prog{ progDefs = map pathsDef (progDefs prog) }

pathsDef :: Def -> Def
pathsDef def
  = let (_,st) = run M.empty
    in fst (run (M.fromList (rsBound st)))   -- the oldest binder wins
  where
    run global = runState (renDef global def) (RS 0 S.empty [] M.empty)

renDef :: Global -> Def -> R Def
renDef global def
  = case def of
      DefFun{ defArgs = args, defRes = res, defBody = body }
        -> do xs <- mapM (\(x,_,_) -> bindRoot x) args
              let ren = bindRen (zip [x | (x,_,_) <- args] xs) initial
                  sub = described global ren
              body' <- renE global ren body
              return def{ defArgs = [(x',m,replaceVType sub t) | (x',(_,m,t)) <- zip xs args], defRes = replaceVType sub res, defBody = body' }
      DefVal x tvs ini t body
        -> DefVal x tvs ini (replaceVType (described global initial) t) <$> renE global initial body
  where initial = noRen (defParams def)

-- the substitution for descriptions: the variables in scope, and the others by their binders
described :: Global -> Ren -> M.Map Path VVal
described global ren = M.map Var (M.union (renNames ren) global)

look :: Ren -> Path -> Path
look ren x = M.findWithDefault x x (renNames ren)

record :: Path -> Path -> R Path
record x x' = do modify (\st -> st{ rsBound = (x,x') : rsBound st })
                 return x'

-- a root keeps its name unless it is already bound
bindRoot :: Path -> R Path
bindRoot x
  = do used <- gets rsUsed
       case x of
         Path n [] | not (S.member n used) -> use n
         _ -> fresh >>= use
  where
    use n = do modify (\st -> st{ rsUsed = S.insert n (rsUsed st) })
               record x (root n)
    fresh = do st <- get
               let n = newHiddenName ("path" ++ show (rsUniq st))
               put st{ rsUniq = rsUniq st + 1 }
               if S.member n (rsUsed st) then fresh else return n

renE :: Global -> Ren -> VExpr -> R VExpr
renE global ren expr
  = do rests <- gets rsRests
       case (expr, known rests) of
         (Unpack v tvs x e, _) ->
           do v' <- renV global ren v
              x' <- bind (x,[SPack])
              let inner = bindRen [(x,x')] ren
              case M.lookup x' (renPacks ren) of
                Just ws -> renE global (aliasTypes inner tvs ws) e
                Nothing -> do let (ws,inner') = bindTypes inner tvs
                              Unpack v' ws x' <$> renE global (inner'{ renPacks = M.insert x' ws (renPacks ren) }) e
         (Gen tvs e, _) -> let (ws,inner) = bindTypes ren tvs
                           in Gen ws <$> renE global inner e
         (Join j tvs ps b e, _) -> do JoinDef _ ws qs b' <- renJoin (JoinDef j tvs ps b)
                                      Join j ws qs b' <$> renE global ren e
         (JoinRec t ds e, _) -> JoinRec (tyV t) <$> mapM renJoin ds <*> renE global ren e
         (LetCast (Var z) b x e, _) -> do x' <- record x (child (lastCast (look ren z)) SCast)
                                          LetCast (Var (lastCast (look ren z))) (tyA b) x'
                                            <$> renE global (bindRen [(x,x')] ren) e
         (_, Just (bs,e)) -> do mapM_ (uncurry record) bs
                                renE global (bindRen bs ren) e
         _ -> descendB (pure . look ren) (renV global ren) alt annotated
  where
    renJoin (JoinDef j tvs ps b) = do
      let (ws,inner) = bindTypes ren tvs
      xs <- mapM (\(x,_,_) -> bindRoot x) ps
      let inner' = bindRen (zip [x | (x,_,_) <- ps] xs) inner
          qs = [(y,m,replaceVType sub (renameType inner t)) | (y,(_,m,t)) <- zip xs ps]
      JoinDef j ws qs <$> renE global inner' b
    tyV = replaceVType sub . renameType ren
    tyA = replaceAType sub . renameType ren
    inScope = renScope ren
    -- a cast of `z` while `z.cast` is in scope (at another type, perhaps) casts that cast
    lastCast z = if child z SCast `S.member` inScope then lastCast (child z SCast) else z
    -- an alternative whose binders are in scope
    known rests
          = do z <- scrut
               let alts = getConst (descendB (const (Const [])) (const (Const [])) (\bs e -> Const [(bs,e)]) expr)
               listToMaybe [(zip (map fst bs) ps, e) | (bs@(_:_),e) <- alts
                           , let ss = map snd bs, all (not . null) ss
                           , [SRest] `notElem` ss || M.lookup (child z SRest) rests == Just indices
                           , let ps = map (foldl child z) ss, all (`S.member` inScope) ps]
    indices = case expr of
                CaseA _ as _ -> [i | (i,_,_) <- as]
                _ -> []
    sub = described global ren
    scrut = look ren <$> scrutVar expr
    alt bs e = do xs <- mapM bind bs
                  e' <- renE global (bindRen (zip (map fst bs) xs) ren) e
                  return (xs,e')
    bind (x,s) = case pathOf scrut s of
                   Just x' -> do when (s == [SRest]) (modify (\st -> st{ rsRests = M.insert x' indices (rsRests st) }))
                                 record x x'
                   Nothing -> bindRoot x
    annotated = case expr of
      Let x t e1 e2 -> Let x (tyV t) e1 e2
      LetGlob x g ts e -> LetGlob x g (map tyA ts) e
      CastEv u t e -> CastEv (tyV u) (tyV t) e
      Unreachable msg t -> Unreachable msg (tyV t)
      Call f ts vs -> Call f (map tyA ts) vs
      Jump j ts vs -> Jump j (map tyA ts) vs
      LetCast v b x e -> LetCast v (tyA b) x e   -- of a value that is not a variable
      _ -> expr

renV :: Global -> Ren -> VVal -> R VVal
renV global ren val
  = case val of
      Var x -> pure (Var (look ren x))
      Inj i t v -> Inj i (tyV t) <$> renV global ren v
      Ptr a v -> Ptr (tyA a) <$> renA global ren v
      Pack t ts v -> Pack (tyV t) (map tyA ts) <$> renV global ren v
      TyApp v ts -> (`TyApp` map tyA ts) <$> renV global ren v
      Context b v -> Context (tyA b) <$> renV global ren v
      Null t -> pure (Null (tyV t))
      NoReuse n p -> pure (NoReuse n (fmap contents p))
      _ -> descendV (renA global ren) (renV global ren) val
  where
    sub = described global ren
    contents (Contents k p t) = replaceContents sub (Contents k (fmap (substTypesV (renTypes ren)) p) (renameType ren t))
    tyV = replaceVType sub . renameType ren
    tyA = replaceAType sub . renameType ren

renA :: Global -> Ren -> AVal -> R AVal
renA global ren val
  = case val of
      Lam ps r e -> do xs <- mapM (\(x,_,_) -> bindRoot x) ps
                       let ren' = bindRen (zip [x | (x,_,_) <- ps] xs) ren
                           tyV = replaceVType (described global ren') . renameType ren
                       Lam [(x',m,tyV t) | (x',(_,m,t)) <- zip xs ps] (tyV r) <$> renE global ren' e
      InjA i a v -> InjA i (tyA a) <$> renA global ren v
      InjLazy d a v -> InjLazy d (tyA a) <$> renA global ren v
      Roll a v -> Roll (tyA a) <$> renA global ren v
      OpenCon c ts vs -> OpenCon c (map tyA ts) <$> mapM (renV global ren) vs
      _ -> descendA (pure . look ren) (renA global ren) (renV global ren) val
  where
    tyA = replaceAType (described global ren) . renameType ren
