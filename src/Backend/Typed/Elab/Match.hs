-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- Compilation of pattern matching to one-level single-scrutinee matches.

  Rows without a refutable pattern in the column that is matched are copied into
  every branch, so the body of each guard becomes a join point: a local function
  that is only called in tail position. It is defined before the match, so the
  variables of the patterns of its row that it uses are passed as arguments (its
  parameters are fresh), and it captures the other free variables. It is
  polymorphic in the existentials of the patterns of its row, which are only
  unpacked before the jumps. One with a single jump is inlined there (`withJoins`), so that
  elaboration sees the variables of the patterns, at their own types; elaboration turns the
  others into `Join` and `Jump`.

  The rows after a guard that can fail are matched again wherever the guard ends
  up. If that duplicates tests, they become a join point of their own instead
  (`fallback`), which every failure of the rows before jumps to.

  Koka's test for a yield, `match yielding() { True -> e₃; False -> e₂ }`, is already a
  one-level match: it stays a match on `yielding()` (without the unused aliases of its
  patterns), which elaboration turns into a call of `yielding` on the token.
-}
module Backend.Typed.Elab.Match( matchCore ) where

import Data.List( nubBy, findIndex, partition )
import qualified Data.Set as S
import Common.Name
import Common.NamePrim( nameYielding )
import Backend.Typed.Elab.Common( nameUnreachable, impossibleMessage, isPrim )
import Common.Unique
import Kind.Newtypes( Newtypes, newtypesLookupAny )
import Type.Type
import Type.TypeVar( ftv, tvsMember, subNew, (|->) )
import Core.Core
import Core.CoreVar( HasExpVar(bv), freeLocals, (|~>) )
import Core.Pretty()

type Bind = (TName,TName)
type Row  = ([Bind],[Pattern],[Guard])

matchCore :: Newtypes -> Core -> Unique Core
matchCore nt core
  = do defs <- mapM (matchDefGroup nt) (coreProgDefs core)
       return core{ coreProgDefs = defs }

matchDefGroup :: Newtypes -> DefGroup -> Unique DefGroup
matchDefGroup nt (DefRec defs)  = DefRec <$> mapM (matchDef nt) defs
matchDefGroup nt (DefNonRec def) = DefNonRec <$> matchDef nt def

matchDef :: Newtypes -> Def -> Unique Def
matchDef nt def
  = do e <- matchExpr nt (defExpr def)
       return def{ defExpr = e }

matchExpr :: Newtypes -> Expr -> Unique Expr
matchExpr nt expr
  = case expr of
      Lam pars eff body -> Lam pars eff <$> go body
      App f args        -> App <$> go f <*> mapM go args
      TypeLam tvs e     -> TypeLam tvs <$> go e
      TypeApp e tps     -> (\e' -> TypeApp e' tps) <$> go e
      Let dgs body      -> Let <$> mapM (matchDefGroup nt) dgs <*> go body
      Case [scrut] brs | Just brs' <- yieldTest scrut brs
                        -> Case [scrut] <$> mapM (matchBranch nt) brs'
      Case scruts brs   -> do scruts' <- mapM go scruts
                              brs'    <- mapM (matchBranch nt) brs
                              matchCase (Env nt (typeOf expr) (unreachable (typeOf expr))) scruts' brs'
      _                 -> return expr
  where
    go = matchExpr nt

-- the branches of a test for a yield, with their patterns `True`, `False` or `_`
yieldTest :: Expr -> [Branch] -> Maybe [Branch]
yieldTest scrut brs
  = case scrut of
      App f [] | isPrim nameYielding f -> mapM simple brs
      _ -> Nothing
  where
    simple (Branch [p] [Guard t e]) | isExprTrue t = (\p' -> Branch [p'] [Guard t e]) <$> pat e p
    simple _ = Nothing
    pat e p = case p of
                PatVar x q | not (tnamesMember x (freeLocals e)) -> pat e q
                PatCon{ patConPatterns = [] } -> Just p
                PatWild -> Just p
                _ -> Nothing

matchBranch :: Newtypes -> Branch -> Unique Branch
matchBranch nt (Branch pats guards)
  = Branch pats <$> mapM (\(Guard t e) -> Guard <$> matchExpr nt t <*> matchExpr nt e) guards

-- the result type and the result when no row matches
data Env = Env{ envNT :: Newtypes, envType :: Type, envFailure :: Expr }

matchCase :: Env -> [Expr] -> [Branch] -> Unique Expr
matchCase env scruts brs
  = do (binds,xs) <- unzip <$> mapM scrutVar scruts
       rows <- mapM joinBranch brs
       body <- matchRows env xs rows
       return (makeLet (concat binds) body)

matchRows :: Env -> [TName] -> [([DefGroup],Row)] -> Unique Expr
matchRows env xs rows
  = do tree <- withJoins (concatMap fst rows) <$> compile env xs (map snd rows)
       case findIndex (canFail . snd) (init rows) of
         Nothing -> return tree
         Just k  -> do let (pre,post) = splitAt (k+1) rows
                       (jdef,jump) <- closeJoin [] S.empty =<< matchRows env xs post
                       shared <- withJoins (concatMap fst pre) . makeLet [jdef] <$> compile env{ envFailure = jump } xs (map snd pre)
                       return (if tests shared < tests tree then shared else tree)
  where
    canFail (_,_,guards) = not (any (\(Guard t _) -> isExprTrue t) guards)

-- the join points `jdefs` around `tree`, where one with a single jump is inlined instead
withJoins :: [DefGroup] -> Expr -> Expr
withJoins jdefs tree = makeLet (map DefNonRec multi) (foldr inline tree single)
  where
    (single,multi) = partition (\d -> uses (defName d) == 1) (flattenDefGroups jdefs)
    -- a jump in a default counts twice, as a lazy match copies its default (`lazyCase`)
    uses j = foldExpr (\e n -> case e of
                                 Var x _ | getName x == j -> n + 1
                                 Case _ brs -> n + length [() | Branch [PatWild] [Guard _ (App f _)] <- brs, jumpTo j f]
                                 _ -> n) (0 :: Int) tree
    -- the type arguments of the jump are the existentials of the join point (`closeJoin`)
    inline d = rewriteBottomUp (\e -> case e of
                                        App f args | jumpTo (defName d) f, Lam ps _ body <- untype (defExpr d) -> zip ps args |~> body
                                        _ -> e)
    jumpTo j f = case f of
                   Var x _     -> getName x == j
                   TypeApp g _ -> jumpTo j g
                   _           -> False
    untype e = case e of
                 TypeLam _ e' -> untype e'
                 _            -> e

tests :: Expr -> Int
tests expr
  = case expr of
      Lam _ _ e     -> tests e
      App f args    -> sum (map tests (f:args))
      TypeLam _ e   -> tests e
      TypeApp e _   -> tests e
      Let dgs e     -> sum [tests (defExpr d) | d <- flattenDefGroups dgs] + tests e
      Case ss brs   -> 1 + sum (map tests ss) + sum [tests t + tests e | Branch _ gs <- brs, Guard t e <- gs]
      _             -> 0

unreachable :: Type -> Expr
unreachable tp = Var (TName nameUnreachable tp) InfoNone

joinBranch :: Branch -> Unique ([DefGroup],Row)
joinBranch (Branch pats guards)
  = do (joins,guards') <- unzip <$> mapM (joinGuard (concatMap patExistentials pats) (bv pats)) guards
       return (concat joins, ([],pats,guards'))

joinGuard :: [TypeVar] -> TNames -> Guard -> Unique ([DefGroup],Guard)
joinGuard exists bound (Guard test body)
  | isAtom body = return ([],Guard test body)
  | otherwise   = do (jdef,jump) <- closeJoin exists bound body
                     return ([jdef],Guard test jump)
  where
    isAtom e = case e of
                 Var _ _     -> True
                 Lit _       -> True
                 Con _ _     -> True
                 TypeApp e' _ -> isAtom e'
                 App _ _ | Just _ <- impossibleMessage e -> True   -- `[unreachable]`
                 _           -> False

-- abstracts over the existentials `exists` that are free in the body, and over the variables
-- `bound` by the patterns that it uses
closeJoin :: [TypeVar] -> TNames -> Expr -> Unique (DefGroup,Expr)
closeJoin exists bound body
  = do j  <- uniqueName "join"
       let tvs = filter (`tvsMember` ftv body) exists
           xs  = filter (`tnamesMember` bound) (tnamesList (freeLocals body))
       ps <- mapM (freshVar . typeOf) xs
       let lam = addTypeLambdas tvs (Lam ps typeTotal ([(x,Var p InfoNone) | (x,p) <- zip xs ps] |~> body))
       return (DefNonRec (makeDef j lam), App (makeTypeApp (Var (TName j (typeOf lam)) InfoNone) (map TVar tvs)) [Var x InfoNone | x <- xs])

patExistentials :: Pattern -> [TypeVar]
patExistentials pat
  = case pat of
      PatCon{ patConPatterns = ps, patExists = exists } -> exists ++ concatMap patExistentials ps
      PatVar _ p -> patExistentials p
      _          -> []

scrutVar :: Expr -> Unique ([DefGroup],TName)
scrutVar (Var x _) = return ([],x)
scrutVar e = do x <- freshVar (typeOf e)
                return ([DefNonRec (makeDef (getName x) e)],x)

freshVar :: Type -> Unique TName
freshVar tp = do n <- uniqueName "m"
                 return (TName n tp)

compile :: Env -> [TName] -> [Row] -> Unique Expr
compile env _ [] = return (envFailure env)
compile env xs rows@(_:rest)
  = do let rows'@((binds,pats,guards):_) = map (stripVars xs) rows
       case findIndex isRefutable pats of
         Nothing -> do fallback <- compile env xs rest
                       return (guardChain binds guards fallback)
         Just i  -> switch env xs i rows'

bindDefs :: [Bind] -> [DefGroup]
-- `stripVars` appends bindings in pattern order, with outer nodes before their
-- children. Preserve that order when their field getters become IR projections.
bindDefs binds = [DefNonRec (makeDef (getName y) (Var x InfoNone)) | (y,x) <- binds]

stripVars :: [TName] -> Row -> Row
stripVars xs (binds,pats,guards)
  = let (bs,ps) = unzip (zipWith strip xs pats)
    in (binds ++ concat bs, ps, guards)
  where
    strip x (PatVar y p) = let (bs,p') = strip x p in ((y,x):bs,p')
    strip _ p            = ([],p)

isRefutable :: Pattern -> Bool
isRefutable PatWild = False
isRefutable _       = True

-- Like Koka's C backend (`genGuard`), a pattern variable is bound where it is first needed:
-- before the test that uses it, or at the start of the body
guardChain :: [Bind] -> [Guard] -> Expr -> Expr
guardChain _ [] fallback = fallback
guardChain binds (Guard test body : gs) fallback
  | isExprTrue test = makeLet (bindDefs bodyBinds) body
  | otherwise       = makeLet (bindDefs testBinds) $
                      Case [test] [Branch [patTrue] [Guard exprTrue (makeLet (bindDefs bodyBinds) body)]
                                  ,Branch [PatWild] [Guard exprTrue (guardChain rest gs fallback)]]
  where (testBinds,bodyBinds,rest) = splitBinds binds test body

-- the binds that a test uses, those that only its body uses, and those left for the next guard.
-- Koka names every pattern (`@pat`), mostly without using it.
splitBinds :: [Bind] -> Expr -> Expr -> ([Bind],[Bind],[Bind])
splitBinds binds test body = (testBinds, filter (usedIn body) rest, rest)
  where (testBinds,rest) = partition (usedIn test) binds
        usedIn e (y,_)   = y `S.member` freeLocals e

switch :: Env -> [TName] -> Int -> [Row] -> Unique Expr
switch env xs i rows
  = do let x     = xs !! i
           heads = nubBy sameHead [p | (_,ps,_) <- rows, let p = ps !! i, isRefutable p]
       brs <- mapM (specialize env xs i rows) heads
       def <- if complete (envNT env) heads then return [] else defaultBranch env xs i rows
       return (Case [Var x InfoNone] (brs ++ def))

sameHead :: Pattern -> Pattern -> Bool
sameHead (PatCon c1 _ _ _ _ _ _ _) (PatCon c2 _ _ _ _ _ _ _) = getName c1 == getName c2
sameHead (PatLit l1) (PatLit l2) = l1 == l2
sameHead _ _ = False

specialize :: Env -> [TName] -> Int -> [Row] -> Pattern -> Unique Branch
specialize env xs i rows p@(PatCon c _ repr targs exists tres info skip)
  = do ys <- mapM freshVar targs
       let xs'   = take i xs ++ ys ++ drop (i+1) xs
           rows' = [row' | row <- rows, Just row' <- [specRow (length ys) row]]
       body <- compile env xs' rows'
       return (Branch [PatCon c [PatVar y PatWild | y <- ys] repr targs exists tres info skip] [Guard exprTrue body])
  where
    specRow n (bs,ps,gs)
      = case ps !! i of
          PatWild -> Just (bs, take i ps ++ replicate n PatWild ++ drop (i+1) ps, gs)
          q | sameHead p q -> Just (renameExists q (bs, take i ps ++ patConPatterns q ++ drop (i+1) ps, gs))
          _ -> Nothing
    -- the branch binds the existentials of p
    renameExists q (bs,ps,gs)
      = let sub = subNew [(a,TVar b) | (a,b) <- zip (patExists q) (patExists p), a /= b]
        in ([(sub |-> y,sub |-> x) | (y,x) <- bs], sub |-> ps, sub |-> gs)
specialize env xs i rows p@(PatLit _)
  = do body <- compile env (dropAt i xs) [(bs,dropAt i ps,gs) | (bs,ps,gs) <- rows, let q = ps !! i, not (isRefutable q) || sameHead p q]
       return (Branch [p] [Guard exprTrue body])
specialize _ _ _ _ _ = error "Backend.Typed.Elab.Match.specialize: unexpected pattern"

-- the constructors that are left out fail. They can be unreachable: the rows after a guard
-- (the fallback of `matchRows`) need not be exhaustive, as they are only matched where it fails.
defaultBranch :: Env -> [TName] -> Int -> [Row] -> Unique [Branch]
defaultBranch env xs i rows
  = do body <- compile env (dropAt i xs) [(bs,dropAt i ps,gs) | (bs,ps,gs) <- rows, not (isRefutable (ps !! i))]
       return [Branch [PatWild] [Guard exprTrue body]]

complete :: Newtypes -> [Pattern] -> Bool
complete nt heads@(PatCon{ patConInfo = info } : _)
  = case newtypesLookupAny (conInfoTypeName info) nt of
      Just di -> not (dataInfoIsOpen di) && length heads == length (dataInfoConstrs di)
      Nothing -> False
complete _ _ = False

dropAt :: Int -> [a] -> [a]
dropAt i xs = take i xs ++ drop (i+1) xs
