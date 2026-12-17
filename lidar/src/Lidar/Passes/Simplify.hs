-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- Copy propagation (before Perceus): `let x = ret y in e` becomes `e[x := y]`.

  Pattern matching binds many aliases (such as the whole scrutinee); an alias that
  is still live keeps the scrutinee alive, so destructuring could not take ownership.
  Roots are unique throughout a definition. Substitution renames descendant paths
  and descriptions too, and reuses destructured children already in scope.

  To begin with, a let whose bound expression is `unreachable` is `unreachable` at the type of its
  body, `let x : T = unreachable in e` ~> `unreachable : U` with `e : U`. Case-of-case (with the
  commuting conversions of `Anf`) copies a continuation into the null alternative of the
  `[is-null]` that extracts a tested result, whose value there is `unreachable`. Both abort at
  the same point with the same message, and `[unreachable]` allows any context, so `e`'s
  obligations go too. A join point then has one jump less.

  Then join points with at most one jump, or whose body only returns a value without
  lambdas, are inlined: each jump becomes a binding of the parameters to the arguments
  (aliases that copy propagation then removes), and instantiates the type parameters. First,
  a parameter `x : V?` whose jumps all pass `some w`, and whose null test starts the join body,
  becomes `x : V`: the jumps pass `w`, and the test is its value branch (likewise for
  `V? ⊗ World`, `(some w, k)` and the null test of `x.0`). Then a jump whose arguments select an alternative of
  a destructuring at the start of the join body (under dereferences, unfolds and projections) is replaced
  by a copy of that alternative, if it does not use its binder, with the same bindings. With
  the commuting conversions of `Anf`, this is case-of-case: in
  `join j(x) = case x of {...} in ... jump j(inj₁ ()) ...` the jump becomes the first
  alternative.

  Inlining can put a case on a boxed sum `z` in the default of a case on `z`, whose binder
  `z.rest` it would bind again (`substStep` reuses the outer case only if both took the same
  tags). The inner case then scrutinizes `z.rest` instead: it drops the alternatives that
  the outer case took, keeps its default only if a tag remains, and is its default if no
  alternative remains.

  Afterwards, a fresh context that is only appended is inlined: elaboration binds the
  argument of `c ++ ctx K` (Koka's `cctx/(++)`) and copies it as if it may be shared
  but the literal is unique, and appended in place it extends `c` without testing
  whether it is empty (see `genAppend` in `CGen`).

  Finally, a case on a known value (an injection, or a value that the definition binds with
  `let x = ret v`, through the pointers and folds of `v`), or an `is-null` of a known `some`
  or `null`, is replaced by its alternative if that does not use its binder. An `is-null`
  whose value is unused and whose null branch is `unreachable` goes away: in `std/core/hnd`, a
  dummy may pass with the flag clear (the result of a final yield's continuation, or of a
  closure at a type variable), and only a used value needs the test. Inlining leaves such cases, mostly on constructors without
  fields. The bindings of values, projections, pointers, folds and globals that are then unused are removed.
  A let that only returns its binder is its bound expression, `let x = e in ret x` ~> `e`, so
  that a call there is in tail position (for `TailRec`): Lean's IR binds every call.

  A box built from the contents that `let box` read out of a pointer is that pointer:
  `ptr (box ⟨p.deref.scan | p.deref.raw⟩)` ~> `p`, which has the same type, as `Box V` is
  structural. Specialization reads a key such as a pair out of its box to compare it and passes
  it on to code that takes it boxed; as a new box, it would be allocated again whenever the old
  one is shared, as its block can be reused only if it is unique. A folded box is left alone:
  `fold` names its datatype, which may differ from that of `p` with the same contents.

  Last, a binding whose results are all `some` loses its null test, as a join parameter does:

    let x : V? = K[ret (some v)] in is-null x of { null -> e₃; x.some -> e₂ }
      ~>   let x : V = K[ret v] in e₂[x.some := x]
-}
module Lidar.Passes.Simplify( simplifyProgram ) where

import qualified Data.Map as M
import qualified Data.Set as S
import Control.Monad.State( State, evalState, state )
import Data.Functor.Const( Const(..) )
import Data.Functor.Identity( Identity(..) )
import Data.Maybe( fromMaybe, isJust )
import Lidar.Name( Name )
import Lidar.Syntax
import Lidar.Traversal( Visit(..), varPath, injection, child, descendA, descendAll, descendE, descendS, fvE, fvFrom, fvV, hasRegion, jumpArgs, lamsV, stepsFrom, subexprs
                      , usedIn, within, visitV, root, bindPaths, bindVal, bindParts, paramPaths, whole )
import Lidar.Passes.Common( mapAll, NameSupply, SubstExpr, Replacement(..), lookupPrefix, renaming, tupleField, bindSub, cloneE, defGamma, defResult, defScope, descendTyped, freshFor, freshNameFrom, lamsTyped, nonNull, perBody, project, scopeOf, someVal, substEIn, substJump, substJumpM, substV, substStep, subTypes, substTypesE, valueAt, withoutNull, withSubexprs )
import Lidar.Types( Types(..) )
import Lidar.Env( Env, M, envOf, evalM )
import Lidar.Query( Gamma )

simplifyProgram :: Program -> (Program,[String])
simplifyProgram prog = perBody (simplifyDef (envOf prog)) prog

simplifyDef :: Env -> Def -> Either String VExpr
simplifyDef env def
  = do copied <- evalM (restsE env (defGamma def) (copyE (defScope def) (const Nothing) inlined)) () ()
       return (nonNullE (fst (knownE M.empty (reboxE (freshE copied)))))
  where
    inlined = evalState (inlineE (cutE (defResult def) (defBody def))) (freshFor def)

-- a let whose bound expression is `unreachable`, as `unreachable` at the type `w` of the let,
-- bottom-up: a let cut there may be the bound expression of another
cutE :: VType -> VExpr -> VExpr
cutE w expr
  = case withSubexprs expr' (zipWith cutE (subTypes w expr') (subexprs expr')) of
      Let _ _ (Unreachable msg _) _ -> Unreachable msg w
      e -> e
  where
    expr' = runIdentity (descendE pure (lamsV (\_ r e -> pure (cutE r e))) (\_ e -> pure e) expr)

-- join points

inlineE :: VExpr -> State NameSupply VExpr
inlineE expr
  = case expr of
      Join j tvs ps0 e1 e2
        -> do (ps,e1',e2n) <- narrowJoin j ps0 <$> inlineE e1 <*> inlineE e2
              let bindArgs body ts vs = let sub = M.fromList (zip tvs ts)
                                        in foldr (\((x,_,t),v) e -> Let x (subst sub t) (Ret v) e) (substTypesE sub body) (zip ps vs)
                  known :: [AType] -> [VVal] -> State NameSupply VExpr
                  clone = cloneE (root <$> state (freshNameFrom "known"))
                  known ts vs = case selected (M.fromList (concat [bindParts x v | ((x,_,_),v) <- zip ps vs])) e1' of
                                   Just alt -> clone (bindArgs alt ts vs)
                                   Nothing | returns e1' -> clone (bindArgs e1' ts vs)
                                           | otherwise -> return (Jump j ts vs)
              e2' <- substJumpM j known e2n
              return (case length (jumpArgs j e2') of
                        0 -> e2'
                        1 -> substJump j (bindArgs e1') e2'
                        _ -> Join j tvs ps e1' e2')
      _ -> descendAll (const inlineE) expr

-- A parameter `x : V?` (or `x : V? ⊗ World`) of the join point `j`, whose body starts with
-- the null test of `x` (or of `x.0`) and whose jumps all pass `some w` (or `(some w, k)`),
-- becomes `x : V`: the jumps pass `w`, and the value branch replaces the test.
narrowJoin :: Name -> [(Bind,Mode,VType)] -> VExpr -> VExpr -> ([(Bind,Mode,VType)],VExpr,VExpr)
narrowJoin j ps body rest
  = case [(i,(x,m,t'),body') | (i,(x,m,t)) <- zip [0..] ps, Just (t',body') <- [withoutNull (bindScan x) t body]] of
      [(i,p,body')] | all (isJust . someVal . (!! i)) (jumpArgs j rest)
        -> (setAt i p ps, body', substJump j (\ts vs -> Jump j ts (setAt i (unSome (vs !! i)) vs)) rest)
      _ -> (ps,body,rest)
  where
    unSome v = fromMaybe v (someVal v)
    setAt i y ys = take i ys ++ [y] ++ drop (i + 1) ys

-- whether a join body only returns a value, which costs no more than a jump when inlined
returns :: VExpr -> Bool
returns expr
  = case expr of
      Ret v -> null (getConst (visitV (lamsV (\_ _ _ -> Const [()])) v))
      _ -> False

-- The alternative of a destructuring (under dereferences, unfolds and projections) that the
-- known values select, if it does not use its binder.
selected :: M.Map Path Val -> VExpr -> Maybe VExpr
selected known expr
  = case expr of
      Deref v x e -> ifUsed x (Deref v x) <$> selected (shadow [x] known) e
      Unfold v x e -> ifUsed x (Unfold v x) <$> selected (shadow [x] known) e
      Proj v i x e -> ifUsed x (Proj v i x) <$> selected (field v i x (shadow [x] known)) e
      _ -> case decided known expr of
             Just (x,e) | not (used x e) -> Just e
             _ -> Nothing
  where
    -- with the known value of `x`, the field `i` of `v`
    field v i x vals = case knownValue vals v >>= (\w -> tupleField w i) of
      Just w -> M.insert x w vals
      Nothing -> vals

knownValue :: M.Map Path Val -> Val -> Maybe Val
knownValue vals w | Just x <- varPath (whole w) = do
  Replace v <- valueAt vals x
  return v
knownValue _ v = Just v

copyE :: SubstExpr
copyE scope sub expr
  = case expr of
      Let x _ (Ret v) e | parts <- bindParts x (substV sub v), all (copied . snd) parts
        -> copyE scope (bindSub [(z,y) | (z,w) <- parts, Just y <- [varPath (whole w)]] (units parts)) e
      _ -> inlineApply (substStep copyE scope sub expr)
  where
    copied v = varPath (whole v) /= Nothing || unit v
    -- a part of unit type can still be used after the binder is gone
    units parts p = case [v | (z,v) <- parts, z == p, unit v] of
                      v:_ -> Just (Replace v)
                      [] -> sub p
    unit v = whole v == VVal SUnit RUnit

-- Copy propagation exposes let-bound adapters that elaboration cannot fuse.
-- Inline only an immediate, single call, including one whose result is let-bound, and not a
-- `[total]` region, which may be in token-threaded code here (`Traversal.hasRegion`).
-- Parameter bindings must not capture names in the actual arguments.
inlineApply :: VExpr -> VExpr
inlineApply expr
  = case expr of
      Let f0 _ (Ret (VVal (Ptr _ (Lam ps _ body)) RUnit)) rest | not (hasRegion body)
        -> let f = bindScan f0
               apply (Deref (SVar x) g (App h vs))
                 | x == f, g == h, length ps == length vs
                 , all (S.notMember f . fvV) vs
                 , all (\p -> all (S.notMember p . fvV) vs) (paramPaths ps)
                 = Just (foldr (\((p,_,t),v) e -> Let p t (Ret v) e) body (zip ps vs))
               apply _ = Nothing
           in case rest of
                Let x t call e | S.notMember f (fvE e), Just body' <- apply call
                  -> Let x t body' e
                Let x t (CastEv u s call) e | S.notMember f (fvE e), Just body' <- apply call
                  -> Let x t (CastEv u s body') e
                Let x t (Let r u call cast) e | S.notMember f (fvE e), S.notMember f (fvE cast), Just body' <- apply call
                  -> Let x t (Let r u body' cast) e
                _ | Just body' <- apply rest -> body'
                _ -> expr
      _ -> expr

-- cases in the default of a case on the same sum

restsE :: Env -> Gamma -> VExpr -> M () () VExpr
restsE env g expr
  = case expr of
      CaseA z alts def
        | Just (r, A (ASum ts)) <- M.lookupGE (child z (SRest [])) g
        , r `within` z, [SRest excluded] <- stepsFrom z r
        , Just e <- inRest r (map fst ts) excluded alts def
        -> restsE env g e
      _ -> descendTyped env g (lamsTyped g (restsE env)) (restsE env) expr
  where
    -- Retest the remaining tags when a surviving default can keep its type.
    inRest r tags excluded alts def
      | Just{} <- def', any (`notElem` selected) excluded = Nothing
      | otherwise = case (alts', def') of
          ([], Just (d,e)) -> Just (retarget (renaming (M.singleton d r)) e)
          ([], Nothing)   -> Nothing
          _               -> Just (retarget (const Nothing) (CaseA r alts' def'))
      where
        alts' = [alt | alt@(i,_,_) <- alts, i `elem` tags]
        selected = [i | (i,_,_) <- alts]
        def' = if all (`elem` selected) tags then Nothing else def
        retarget = substEIn (scopeOf (M.keys g))

shadow :: [Path] -> M.Map Path a -> M.Map Path a
shadow xs sub = foldr M.delete sub xs

-- boxes rebuilt from their own contents

reboxE :: VExpr -> VExpr
reboxE = runIdentity . goE
  where
    goE = descendE pure goV (const goE)
    goV = Visit (Identity . goS) pure
    goS v = case v of
              Ptr _ a | Just p <- reboxed a -> SVar p
              _ -> runIdentity (descendS goA goV v)
    goA a = case a of
              Lam ps r e -> Lam ps r <$> goE e
              _ -> descendA pure goA goV a

-- The pointer `p` whose block holds the contents of `box v`, if `v` is what `let box` read out of
-- `p.deref`.
reboxed :: AVal -> Maybe Path
reboxed a
  = case a of
      Box (VVal s r) -> do Path x zs <- contents s r
                           case reverse zs of
                             SDeref:ps -> Just (Path x (reverse ps))
                             _ -> Nothing
      _ -> Nothing
  where
    contents s r = case (s,r) of
                     (SVar z, RVar y) | Just z' <- part SScan z, Just y' <- part SRaw y, z' == y' -> Just z'
                     (SVar z, RUnit) -> part SScan z
                     (SUnit, RVar y) -> part SRaw y
                     _ -> Nothing
    part s (Path x zs) = case reverse zs of
                           s':rs | s' == s -> Just (Path x (reverse rs))
                           _ -> Nothing

-- fresh contexts

freshE :: VExpr -> VExpr
freshE expr
  = case expr of
      Let x _ (Ret (VVal k@Context{} RUnit)) e
        | Just e' <- appendFresh (bindScan x) k e -> freshE e'
      _ -> mapAll (const freshE) expr

-- Inline the fresh context `x = k` into an append that follows immediately and is its only
-- use, as `let c = ctx-copy c₀ in let d = ctx-copy x in c ++ d`: the copy of `x` goes away.
appendFresh :: Path -> SVal -> VExpr -> Maybe VExpr
appendFresh x k expr
  = case expr of
      Let d _ (CtxCopy (SVar z)) e | z == x, S.notMember x (fvE e) -> appended (bindScan d) e
      Let c t e1@(CtxCopy _) e | S.notMember x (fvE e1) -> Let c t e1 <$> appendFresh x k e
      _ -> Nothing
  where
    appended d e = case e of
                     Let y t e1 e2 | Just e1' <- append d e1, S.notMember d (fvE e2) -> Just (Let y t e1' e2)
                     _ -> append d e
    append d (Append c (SVar z)) | z == d, S.notMember d (fvV (VVal c RUnit)) = Just (Append c k)
    append _ _ = Nothing

-- bindings whose results are all `some`, without their null test (`nonNull`)
nonNullE :: VExpr -> VExpr
nonNullE = nonNull . mapAll (const nonNullE)

-- cases of known values

-- The result comes with its free variables, which `knownE` keeps as it rebuilds (`fvFrom`).
knownE :: M.Map Path Val -> VExpr -> (VExpr, S.Set Path)
knownE known expr
  = case expr of
      Let x t e1 e2
        -> let (e1',fv1) = knownE known e1
               known' = case e1' of
                          Ret v -> M.union (M.fromList (bindParts x v)) (shadow (bindPaths x) known)
                          _     -> shadow (bindPaths x) known
               r2@(e2',fv2) = knownE known' e2
           in if isRet e1' && not (any (`usedIn` fv2) (bindPaths x)) then r2
              else if e2' == Ret (bindVal x t) then (e1',fv1)
              else rebuilt [fv1,fv2] (Let x t e1' e2')
      Proj v i x e -> keepIfUsed [x] (Proj v i x) [] (knownE (shadow [x] known) e)
      Deref v x e -> keepIfUsed [x] (Deref v x) [] (knownE (shadow [x] known) e)
      LetCast v b x e -> keepIfUsed [x] (LetCast v b x) [] (knownE (shadow [x] known) e)
      LetGlob x g ts e -> keepIfUsed (bindPaths x) (LetGlob x g ts) [] (knownE (shadow (bindPaths x) known) e)
      Unfold v x e -> keepIfUsed [x] (Unfold v x) [] (knownE (shadow [x] known) e)
      _ | Just (x,e) <- decided known expr -> taken x e
      IsNull v n@Unreachable{} (x,e) -> keepIfUsed [x] (\e' -> IsNull v n (x,e')) [S.empty] (knownE (shadow [x] known) e)
      _ -> descend
  where
    descend = uncurry rebuilt (descendE pure (lamsV (\ps _ e -> ([], fst (knownE (shadow (paramPaths ps) known) e))))
                                         (\xs e -> let (e',fv) = knownE (shadow xs known) e in ([fv], e')) expr)
    -- the taken alternative, unless it uses its binder
    taken x e = let r@(_,fv) = knownE (shadow [x] known) e
                in if usedIn x fv then descend else r
    isRet (Ret _) = True
    isRet _ = False

-- an expression with its free variables, given those of its subexpressions
rebuilt :: [S.Set Path] -> VExpr -> (VExpr, S.Set Path)
rebuilt fvs e = (e, fvFrom fvs e)

-- `ifUsed` on an expression with its free variables; `wrap` puts it last among subexpressions
-- whose free variables are `fvs`
keepIfUsed :: [Path] -> (VExpr -> VExpr) -> [S.Set Path] -> (VExpr, S.Set Path) -> (VExpr, S.Set Path)
keepIfUsed xs wrap fvs r@(e,fv) = if any (`usedIn` fv) xs then rebuilt (fvs ++ [fv]) (wrap e) else r

-- the alternative of a destructuring of a known value, with its binder
decided :: M.Map Path Val -> VExpr -> Maybe (Path,VExpr)
decided known expr
  = case expr of
      CaseV v alts
        | Just i <- knownValue known v >>= injection
        -> alt i alts Nothing
      CaseA v alts def
        | Just (InjA i _ _) <- knownAt known v
        -> alt i alts def
      SplitA v k (x,e1) (y,e2)
        | Just (InjA i _ _) <- knownAt known v
        -> Just (if i < k then (x,e1) else (y,e2))
      IfWhnf v (x,e1) (y,e2)
        | Just (InjLazy d _ _) <- knownAt known v
        -> Just (if d == Whnf then (x,e1) else (y,e2))
      IsNull v n (x,e)
        -> case knownValue known (SV v) of
             Just (SV (Some _)) -> Just (x,e)
             Just (SV (Null _)) -> Just (x,n)
             _ -> Nothing
      _ -> Nothing
  where
    alt i alts def = case [(x,e) | (j,x,e) <- alts, j == i] ++ maybe [] pure def of
                       (a:_) -> Just a
                       [] -> Nothing

-- keep a destructuring with the binder `x` around `e` if `e` uses it
ifUsed :: Path -> (VExpr -> VExpr) -> VExpr -> VExpr
ifUsed x wrap e = if used x e then wrap e else e

used :: Path -> VExpr -> Bool
used x e = usedIn x (fvE e)

-- the known boxed value at a path that passes through a pointer of a known value
knownAt :: M.Map Path Val -> Path -> Maybe AVal
knownAt = lookupPrefix inside
  where
    inside v steps = case break (== SDeref) steps of
                       (vs,SDeref:as) | Just (Replace (SV (Ptr _ a))) <- project v vs -> insideA a as
                       _ -> Nothing
    insideA a steps
      = case (a,steps) of
          (_,[]) -> Just a
          (Fold _ b, SFold:as) -> insideA b as
          (InjA i _ _, SInjA j _:as) | i == j -> insideA a as
          (InjA i _ _, SRest excluded:as) | i `notElem` excluded -> insideA a as
          (InjA i _ _, SLo k:as) | i < k -> insideA a as
          (InjA i _ _, SHi k:as) | i >= k -> insideA a as
          (InjLazy Whnf _ b, SWhnf:as) -> insideA b as
          (InjLazy Delay _ b, SDelay:as) -> insideA b as
          _ -> Nothing
