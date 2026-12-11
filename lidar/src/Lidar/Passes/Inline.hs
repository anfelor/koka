-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- Inlining of structural values (the last pass).

  A structural value (variables, pairs, injections, `()` and literals) is rebuilt from its
  children at no cost, so `let x = ret v` becomes `e[x := v]`, at any type and however often `x`
  is used: a destructuring of `x` is that of `v`, which selects its alternative. A descendant of `x` is the descendant of `v` at its steps
  (`valueAt`). A name denotes the same value in the whole definition, so the substitution
  applies everywhere, including the descriptions that name `x` out of its scope.

  Afterwards the payload of a `box@r` names the same values as the description of `r`, so
  code generation compares them syntactically to omit the stores of unchanged fields. It runs
  after `JoinArgs`, so that a captured variable is inlined into the join body as well.

  In an enum alternative, a reused payload can name its old enum field instead of the
  equal constructor constant. Only variables still in scope are used; enum values carry no ownership. Descriptions
  and the checking rules stay unchanged.

  Bindings that keep the operand of a dereference or cast named are retained when
  inlining would require a fresh root, and so are those of values that are duplicated as
  a whole (`[dup]` takes a variable). Existentials are not inlined: unpacking a known
  `pack` would substitute its types. Nor is a value that names a persistent variable
  (`[let-glob]`) or one below it: the variable that it is bound to is counted.
-}
module Lidar.Passes.Inline( inlineProgram ) where

import qualified Data.Map as M
import qualified Data.Set as S
import Data.Maybe( fromMaybe )
import Data.Functor.Const( Const(..) )
import Lidar.Syntax
import Lidar.Traversal( bindersE, descendA, descendAll, descendV, fvV, mapV )
import Lidar.Passes.Common( mapAll, belowAny, letGlobs, defGamma, descendTyped, defScope, perBody, project, substEIn, substVType, valueAt )
import Lidar.Env( Env, envOf, M, ask, evalM, liftE, local )
import Lidar.Query( Gamma, inferVar, lamGamma )

-- the structural values bound by lets
type Values = M.Map Path VVal

inlineProgram :: Program -> (Program,[String])
inlineProgram prog
  = perBody (\d -> evalM (reuseE (defBody d)) (envOf inlined,defGamma d,M.empty) ()) inlined
  where
    inlined = prog{ progDefs = map inlineDef (progDefs prog) }

inlineDef :: Def -> Def
inlineDef def
  = case def of
      DefFun{ defArgs = ps } -> def{ defArgs = [(x,m,substVType sub t) | (x,m,t) <- ps], defRes = substVType sub (defRes def), defBody = body }
      DefVal{} -> def{ defType = substVType sub (defType def), defBody = body }
  where
    (bindings,scruts,splitBoxes,tested) = valuesE (defBody def)
    -- A structural let can own a copy of a borrowed reference. A uniqueness
    -- test on that copy needs its owning root even when the pointers are equal.
    allVals = M.withoutKeys bindings tested
    -- A dereference or cast of a variable binds a child of its operand path.
    -- Keep that path when substituting a literal would require a fresh root.
    kept = S.fromList [root n | x@(Path n _) <- S.toList scruts, Just v <- [known allVals x], not (variable v)]
    -- Taking a box removes its path from scope. Keep separate roots when inlining
    -- would give another binder that same path: it may still be used after the take,
    -- including as a capture of a join reached from the unique branch.
    resolved x = case known allVals x of
                   Just (Var y) -> y
                   _ -> x
    taken = S.map resolved splitBoxes
    aliases = M.fromListWith S.union [(y,S.singleton x) | x <- bindersE (defBody def), let y = resolved x, S.member y taken]

    separate | S.null taken || M.null allVals = S.empty
             | otherwise = S.fromList [root n | xs <- M.elems aliases, S.size xs > 1, Path n _ <- S.toList xs]
    globs = letGlobs (defBody def)
    vals = M.filter (not . any (belowAny globs) . fvV) (M.withoutKeys allVals (S.union kept separate))
    sub = known vals
    body = substEIn (defScope def) sub (inlineE vals (defBody def))
    variable (Var _) = True
    variable _ = False

-- the value of a variable, in terms of variables that are not inlined
known :: Values -> Path -> Maybe VVal
known vals x = resolve <$> valueAt vals x
  where
    resolve v = case v of
                  Var y -> fromMaybe v (known vals y)
                  _ -> mapV id resolve v

structural :: VVal -> Bool
structural v
  = case v of
      Var _ -> True
      Tuple ws -> all structural ws
      Inj _ _ w -> structural w
      UnitV -> True
      Lit _ -> True
      _ -> False

valuesE :: VExpr -> (Values,S.Set Path,S.Set Path,S.Set Path)
valuesE expr = here <> getConst (descendAll (\_ e -> Const (valuesE e)) expr)
  where
    here = case expr of
             Let x _ (Ret v) _ | structural v -> (M.singleton x v,mempty,mempty,mempty)
             Deref (Var x) _ _ -> (mempty,S.singleton x,mempty,mempty)
             LetCast (Var x) _ _ _ -> (mempty,S.singleton x,mempty,mempty)
             Dup _ x _ -> (mempty,S.singleton x,mempty,mempty)
             UnboxRu x _ -> (mempty,mempty,S.singleton x,mempty)
             ReuseBox x _ _ -> (mempty,mempty,S.singleton x,mempty)
             Lock x _ -> (mempty,mempty,S.singleton x,mempty)
             IsUnique (Path n _) _ _ -> (mempty,mempty,mempty,S.singleton (root n))
             _ -> mempty

-- remove the lets of the inlined values, and the forms that use them as a whole
inlineE :: Values -> VExpr -> VExpr
inlineE vals expr
  = case expr of
      Let x _ _ e | M.member x vals -> inlineE vals e
      Proj (Var z) _ _ e | Just Tuple{} <- known vals z -> inlineE vals e
      CaseV (Var z) alts | Just (Inj i _ _) <- known vals z, (e:_) <- [e | (j,_,e) <- alts, j == i] -> inlineE vals e
      _ -> mapAll (\_ -> inlineE vals) expr

-- The enum facts are local to a branch, unlike the structural lets above.
type Reuse a = M (Env,Gamma,Values) () a

-- In an alternative of a case on an enum, the enum is known.
reuseE :: VExpr -> Reuse VExpr
reuseE expr
  = do (env,g,facts) <- ask
       let under g' = local (const (env,g',facts)) . reuseE
       case expr of
         CaseV (Var z) alts | Right (V t) <- inferVar g z, enumType t
           -> CaseV (Var z) <$> sequence [(,,) i x <$> local (const (env,M.insert x (V VUnit) g,M.insert z (Inj i t UnitV) facts)) (reuseE e)
                                           | (i,x,e) <- alts]
         _ -> descendTyped env g reuseV under expr

enumType :: VType -> Bool
enumType (VSum ts) = not (null ts) && all ((== VUnit) . snd) ts
enumType _ = False

reuseV :: VVal -> Reuse VVal
reuseV = descendV reuseA reuseV

reuseA :: AVal -> Reuse AVal
reuseA val
  = case val of
      BoxAt r v -> do (_,g,facts) <- ask
                      v' <- reuseV v
                      t <- liftE (inferVar g r)
                      return (BoxAt r (case t of
                        V (VReuse _ _ (Just (Contents _ (Just old) _))) -> restore g facts old v'
                        _ -> v'))
      Lam ps r e -> Lam ps r <$> local (\(env,g,_) -> (env,lamGamma ps e g,M.empty)) (reuseE e)
      _ -> descendA pure reuseA reuseV val

-- Prefer the old field's variable only where the branch proves it equals the new constant.
-- Description names may be out of scope, and must not become runtime uses.
restore :: Gamma -> Values -> VVal -> VVal -> VVal
restore g facts old new
  | Var x <- old, Just (V t) <- M.lookup x g, enumType t, M.lookup x facts == Just new
  = Var x
  | Tuple ws <- new, Just xs <- mapM (\i -> project old [SField i (posField i)]) [0 .. length ws - 1]
  = Tuple (zipWith (restore g facts) xs ws)
  | otherwise = new
