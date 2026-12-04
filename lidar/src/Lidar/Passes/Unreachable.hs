-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------

{- `unreachable` as an assumption (`optAssumeUnreachable`, right after `Paths`).

  By default, reaching `[unreachable]` aborts. Under the option it is undefined, as C's
  `__builtin_unreachable`, so a dead alternative is never taken. An alternative is dead if
  every path of it reaches `unreachable` (or jumps to a dead join point) after nothing but
  bindings of values and of top-level values, destructurings and tests, which have no effect.
  A test whose alternatives are all dead is dead itself. Then:
  - a test that has a single live alternative is that alternative, if it does not use its
    binders (`[is-null]`, `[if-whnf]`, `[split-a]`, `[case]`, `[case-a]`, `[case-open]`);
  - `[case-lit]` and `[case-open]` lose their dead alternatives, whose values go to the
    default, and a dead default is replaced by the last alternative, if it does not use its
    binders.
  A test whose live alternative uses its binders stays: code generation emits the dead
  alternative's `unreachable` as the assumption, and the C compiler drops the test.
-}
module Lidar.Passes.Unreachable( unreachableProgram ) where

import qualified Data.Set as S
import Lidar.Name( Name )
import Lidar.Syntax
import Lidar.Traversal( Destruct(..), destructAOf, destructVOf, fvE, usedIn )
import Lidar.Passes.Common( mapAll )

unreachableProgram :: Program -> Program
unreachableProgram prog = prog{ progDefs = [d{ defBody = pruneE S.empty (defBody d) } | d <- progDefs prog] }

-- Prune an expression bottom-up, given the dead join points in scope.
pruneE :: S.Set Name -> VExpr -> VExpr
pruneE dj expr
  = case expr of
      Join j tvs ps e1 e2
        -> let e1' = pruneE dj e1
               dj' = if dead dj e1' then S.insert j dj else S.delete j dj
           in Join j tvs ps e1' (pruneE dj' e2)
      _ -> pruned dj (mapAll (const (pruneE dj)) expr)

-- A test without its dead alternatives, given that its alternatives are pruned.
pruned :: S.Set Name -> VExpr -> VExpr
pruned dj expr
  = case expr of
      CaseLit v alts def -> caseLit v [alt | alt@(_,e) <- alts, not (dead dj e)] def
      CaseOpen v alts def -> caseOpen v [alt | alt@(_,_,e) <- alts, not (dead dj e)] def
      _ | Just alts <- alternatives expr, length alts > 1
        , [(xs,e)] <- filter (not . dead dj . snd) alts
        , unused xs e
        -> e
      _ -> expr
  where
    unused xs e = not (any (`usedIn` fvE e) xs)
    caseLit v alts def
      | null alts = def
      | dead dj def = caseLit v (init alts) (snd (last alts))
      | otherwise = CaseLit v alts def
    caseOpen v alts def
      | null alts = def
      | dead dj def, (_,xs,e) <- last alts, unused xs e = caseOpen v (init alts) e
      | otherwise = CaseOpen v alts def

-- Whether every path of an expression reaches `unreachable` without an effect before.
dead :: S.Set Name -> VExpr -> Bool
dead dj expr
  = case expr of
      Unreachable{} -> True
      Jump j _ _ -> S.member j dj
      Let _ _ (Ret _) e -> dead dj e
      Let _ _ e1 _ -> dead dj e1
      LetGlob _ _ _ e -> dead dj e
      Join j _ _ e1 e2 -> dead (if dead dj e1 then S.insert j dj else S.delete j dj) e2
      CaseLit _ alts def -> all (dead dj) (def : map snd alts)
      _ -> maybe False (all (dead dj . snd)) (alternatives expr)

-- the alternatives of a destructuring, with their binders
alternatives :: VExpr -> Maybe [([Path],VExpr)]
alternatives expr
  = case (destructAOf expr, destructVOf expr) of
      (Just d,_) -> Just (dsAlts d)
      (_,Just d) -> Just (dsAlts d)
      _ -> Nothing
