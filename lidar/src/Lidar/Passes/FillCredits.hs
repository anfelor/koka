-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- Filling the credit of a uniqueness test in its shared branch (after `JoinArgs`, before
  `ExpandReuse`).

  The test that makes a credit (Lean's `reset`) leaves it empty in the shared branch. `DropSpec`
  makes the test the scope of a join point, which takes the credit (besides the variables that
  it passes on) for a `drop-reuse` from `Reuse`:

    join j(ȳ,r : ◇n[k; z.contents : V]) = e
    if-unique z then (..; jump j(v̄,r')) else (..; jump j(w̄,no-reuse n [k; z.contents : V]))

  or, for a `drop-reuse` without such variables, binds it by a `let` (`dropReuse`, or
  `reuseDef` for a `reuse`, whose shared branch starts with `dup z.contents`):

    let r : ◇n[k; z.contents : V] = if-unique z then (let @ r' = z in ..; ret r')
                                    else ([dup z.contents;] drop z; ret no-reuse n [k; z.contents : V]) in e

  The credit is the one that describes the contents of `z`. If every path of `e` allocates in
  it (`consumed`), the shared branch fills it with a copy of the block of `z` (`[copy-ru]`)
  instead, so that it is full on both paths:

    join j(ȳ,r : ◆n[k; z.contents : V]) = e
    if-unique z then (..; jump j(v̄,r')) else (let @copy c = z in ..; jump j(w̄,c))

  `ExpandReuse` then tests nothing in `e`. Lean's `ExpandResetReuse` also keeps one `e`, but
  passes it a flag `isShared` and tests that again at each `reuse` in `e`, where the shared path
  allocates a fresh block and stores every field (as Koka's Perceus backend tests its reuse
  token). As the copy has the description of the block, code generation
  stores only the fields that change on both paths. The shared path pays for this:

  - the allocation moves before the calls of `e` (`map` without TRMC, for example, allocates
    on the way down);
  - the copy writes the fields that `e` then overwrites;

  If no allocation keeps a field of `z` (`keepsField`), the copy preserves nothing: the shared
  branch fills the credit with a fresh block with the header of `z` instead (`[alloc-ru]`), and
  the credit forgets its contents, which the allocations would not use, but keeps its tag:

    join j(ȳ,r : ◆n[k; _ : V]) = e
    if-unique z then (..; jump j(v̄,r')) else (let @alloc c = z in ..; jump j(w̄,c))
-}
module Lidar.Passes.FillCredits( fillCreditsProgram ) where

import qualified Data.Set as S
import Data.Functor.Const( Const(..) )
import Data.Monoid( Any(..), All(..) )
import Control.Monad.State
import Lidar.Syntax
import Lidar.Types( collapse )
import Lidar.Traversal( child, descendA, descendAll, descendE, descendV, fvE, fvV )
import Lidar.Passes.Common( NameSupply, freshFor, freshPathFrom, substJump )

type C a = State NameSupply a

fillCreditsProgram :: Program -> Program
fillCreditsProgram prog
  = prog{ progDefs = [d{ defBody = evalState (fillE (defBody d)) (freshFor d) } | d <- progDefs prog] }

fillE :: VExpr -> C VExpr
fillE expr
  = case expr of
      Join j tvs ps e (IsUnique z u s)
        | ((i,r,m,n,p):_) <- [(i,r,m,n,p) | (i,(r,m,VReuse MaybeEmpty n p)) <- zip [0 :: Int ..] ps, describes z p]
        , consumed r e
        -> do c <- state (freshPathFrom "fc")
              let (t,fill) = filled z r n p e c
                  ps' = [if k == i then (r,m,t) else b | (k,b) <- zip [0..] ps]
                  s' = substJump j (\ts vs -> Jump j ts [if k == i then Var c else v | (k,v) <- zip [0..] vs]) s
              Join j tvs ps' <$> fillE e <*> (IsUnique z <$> fillE u <*> (fill <$> fillE s'))
      Let r (VReuse MaybeEmpty n p) (IsUnique z u s) e
        | Just shared <- releases z s, describes z p, consumed r e
        -> do c <- state (freshPathFrom "fc")
              u' <- fillE u
              let (t,fill) = filled z r n p e c
              Let r t (IsUnique z u' (fill (shared (Ret (Var c))))) <$> fillE e
      _ -> descendAll (\_ -> fillE) expr

-- The shared branch of a `let`-bound credit for the block of `z`, `[dup z.contents;] drop z;
-- ret no-reuse ..`, without its result
releases :: Path -> VExpr -> Maybe (VExpr -> VExpr)
releases z s
  = case s of
      Drop z' (Ret (NoReuse _ _)) | z' == z -> Just (Drop z)
      Dup 1 y (Drop z' (Ret (NoReuse _ _))) | y == child z SContents, z' == z -> Just (Dup 1 y . Drop z)
      _ -> Nothing

-- the description of a credit for the block of `z`
describes :: Path -> Maybe Contents -> Bool
describes z p
  = case p of
      Just (Contents _ (Just (Var x)) _) -> x == child z SContents
      _ -> False

-- The type of the credit `r` of size `n` and description `p` for the block of `z`, filled in the
-- shared branch by `c`, and the binding of `c`: a copy of the block if the allocations in `e`
-- keep a field of it, and a fresh block with its header otherwise
filled :: Path -> Path -> Int -> Maybe Contents -> VExpr -> Path -> (VType,VExpr -> VExpr)
filled z r n p e c
  | keepsField z r e = (VReuse Full n p,CopyRu z c)
  | otherwise = (VReuse Full n (forget <$> p),AllocRu z c)
  where forget (Contents k _ s) = Contents k Nothing s

-- whether some allocation in the credit `r` keeps a field of the block of `z`: its payload is
-- the contents of `z`, or a tuple with a field `z.contents.i` at the index `i` (code generation
-- stores only the fields that change), or with an enum constant, which `Inline` replaces by the
-- old field where the branch proves them equal
keepsField :: Path -> Path -> VExpr -> Bool
keepsField z r = any keeps . allocsE
  where
    zc = child z SContents
    keeps v = case collapse v of
                Var y -> y == zc
                Tuple ws -> or (zipWith isField [0..] ws)
                _ -> False
    isField i (Var (Path x ss)) | (SField j _ : rs) <- reverse ss = j == i && Path x (reverse rs) == zc
    isField _ (Inj _ _ UnitV) = True
    isField _ _ = False
    allocsE = getConst . descendE (const (Const [])) (Const . allocsV) (\_ e -> Const (allocsE e))
    allocsV = getConst . descendV (Const . allocsA) (Const . allocsV)
    allocsA a = case a of
                  BoxAt r' v | r' == r -> v : allocsV v
                  _ -> getConst (descendA (const (Const [])) (Const . allocsA) (Const . allocsV) a)

-- Lean's `consumed`: every path consumes the credit directly, by an allocation in it, and not by
-- a `free` or by passing it on to a join point, function or result. Unlike in Lean, a jump to a
-- join point whose body consumes the credit (which it captures) consumes it too, as the body
-- runs at most once, and only by a jump.
consumed :: Path -> VExpr -> Bool
consumed = go S.empty
  where
    -- `js`: the join points in scope whose bodies consume the credit
    go js r expr
      = case expr of
          Free r' e -> r' /= r && go js r e
          Let _ _ e1 e2 | isStatement e1 -> if mentions e1 then direct e1 else go js r e2
                        | otherwise -> not (mentions e1) && go js r e2
          Join k _ _ e1 e2 | mentions e1 -> go js r e1 && go (S.insert k js) r e2
                           | otherwise -> go js r e2
          JoinRec _ ds e | any (mentions . joinBody) ds -> all (go js r . joinBody) ds && go (S.union (S.fromList (map joinName ds)) js) r e
                         | otherwise -> go js r e
          IfFull r' _ _ | r' == r -> False
          Jump k _ vs | S.member k js -> not (any (varIn r) vs)
          _ | isStatement expr -> direct expr
          _ -> getAll (getConst (descendE (const (Const (All True))) (\v -> Const (All (not (S.member r (fvV v)))))
                                         (\_ e -> Const (All (go js r e))) expr))
      where
        mentions e = S.member r (fvE e)
        direct stmt = let vs = statementValues stmt
                      in any (boxesIn r) vs && not (any (varIn r) vs)

isStatement :: VExpr -> Bool
isStatement e
  = case e of
      Ret _ -> True
      Call{} -> True
      App{} -> True
      Jump{} -> True
      Append{} -> True
      Plug{} -> True
      CtxCopy{} -> True
      Memoize{} -> True
      _ -> False

statementValues :: VExpr -> [VVal]
statementValues = getConst . descendE (const (Const [])) (Const . pure) (\_ _ -> Const [])

-- whether a value allocates in the credit
boxesIn :: Path -> VVal -> Bool
boxesIn r = getAny . getConst . descendV (Const . Any . boxesInA) (Const . Any . boxesIn r)
  where
    boxesInA a = case a of
                   BoxAt r' v -> r' == r || boxesIn r v
                   _ -> getAny (getConst (descendA (const (Const (Any False))) (Const . Any . boxesInA) (Const . Any . boxesIn r) a))

-- whether a value uses the credit as a value (and not by allocating in it)
varIn :: Path -> VVal -> Bool
varIn r v = case v of
              Var x -> x == r
              _ -> getAny (getConst (descendV (Const . Any . varInA) (Const . Any . varIn r) v))
  where
    varInA a = getAny (getConst (descendA (const (Const (Any False))) (Const . Any . varInA) (Const . Any . varIn r) a))
