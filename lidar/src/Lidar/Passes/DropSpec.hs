-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- Drop specialization (after reuse).

  Perceus gives up a box `t` whose contents it reads, and whose block has a reuse size, with the
  reuse form `let r = reuse t in e`: the contents of `t` are moved out, and its block becomes a
  credit `r`, full if `t` was unique (`Syntax.ReuseBox`). Where `e` does not allocate a block of
  the same size, `r` is freed (`free r`). Otherwise `Reuse` uses it, and also makes the form from
  a plain `drop` of a box whose block it uses.

  The drops of fields `f̄` of the contents at the start of `e` (and the projections,
  dereferences, casts and unrollings of fields among them, which move before the form) move
  into its unique branch, and cancel the dups of the shared one, which duplicates the other
  fields:

    let r = reuse t in drop f̄; e
      ~>  join j(r) = e
          if-unique t then (let @ r' = t in drop f̄; jump j(r'))
          else (dup <fields of t.contents not in f̄>; drop t; jump j(no-reuse n))

  Where `free r` comes before or after the drops, the unique branch frees the block instead and
  the join point takes no credit. This plain case saves a dup and a decrement per field passed
  on, at the cost of the code that drops the others. It is specialized only if the unique branch
  drops at most `dropsPerPassed` values per field passed on (a guess, not measured); otherwise it
  is left as `dup <fields not in f̄>; drop t; e`. A block with many fields of which only a few
  are read, as in Lean's structure projections, then costs no more code than in Lean. A form not
  followed by drops or `free r` becomes its definition (`reuseDef`).
-}
module Lidar.Passes.DropSpec( dropSpecProgram ) where

import qualified Data.Map as M
import Lidar.Syntax
import Lidar.Build( compose )
import Lidar.Traversal( child, fieldsAt, scrutVar, stepsFrom, subexprs, within )
import Lidar.Passes.Common( trivialTy, defGamma, typedChildren, NameSupply, freshFor, freshNameFrom, perBody, projectAll, scopeOf )
import Lidar.Env( Env, envOf, boxContents, M, ask, evalM, liftE, local, state )
import Lidar.Query( Gamma, bindAll, inferAVar, reuseCredit, reuseBoxGamma, reuseDef )

type D a = M (Env,Gamma) NameSupply a

bind :: [(Path,Ty)] -> D a -> D a
bind bs = local (\(env,g) -> (env,bindAll bs g))

withGamma :: Gamma -> D a -> D a
withGamma g = local (\(env,_) -> (env,g))

dropSpecProgram :: Program -> (Program,[String])
dropSpecProgram prog = perBody (\d -> evalM (dsE (defBody d)) (envOf prog,defGamma d) (freshFor d)) prog

dsE :: VExpr -> D VExpr
dsE expr
  = case expr of
      ReuseBox t r e -> reuseBox t r e
      _ -> typedChildren dsE expr

-- The most values that the unique branch of a plain drop may drop per field it passes on.
dropsPerPassed :: Int
dropsPerPassed = 3

-- the number of drops, or dups, in an expression
drops, dups :: VExpr -> Int
drops = count (\e -> case e of { Drop{} -> True; _ -> False })
dups = count (\e -> case e of { Dup{} -> True; _ -> False })

count :: (VExpr -> Bool) -> VExpr -> Int
count p e = fromEnum (p e) + sum (map (count p) (subexprs e))

-- `let r = reuse t in e`. The drops of fields of `t.contents` at the start of `e` move into its
-- unique branch, whose shared branch duplicates the other fields instead (the projections,
-- dereferences, casts and unrollings of fields among them move before it). A plain drop (`free r`
-- before or after the drops) is not specialized if the drops are more than `dropsPerPassed`
-- per field passed on. Without drops or `free r`, it becomes its definition.
reuseBox :: Path -> Path -> VExpr -> D VExpr
reuseBox t r = reads False []
  where
    p = child t SContents
    -- the field of `t.contents` that a drop of `y` drops: `y`, or the pointer that `y` aliases
    -- (by dereferences, casts and unrollings)
    fieldOf y | not (y `within` p) = Nothing
              | otherwise = case span isField (stepsFrom p y) of
                              (fs,as) | all isAlias as -> Just (foldl child p fs)
                              _ -> Nothing
    isField s = case s of
                  SField _ _ -> True
                  _ -> False
    isAlias s = s `elem` [SDeref,SCast,SRoll]
    -- `plain`: whether a `free r` was seen; `ds`: the drops seen, with the fields they drop
    reads plain ds expr
      = case expr of
          Free r' e | r' == r, not plain -> reads True ds e
          Deref (Var x) _ _ | Just _ <- fieldOf x -> typedChildren (reads plain ds) expr
          Proj (Var x) _ _ _ | Just _ <- fieldOf x -> typedChildren (reads plain ds) expr
          LetCast (Var x) _ _ _ | Just _ <- fieldOf x -> typedChildren (reads plain ds) expr
          Unroll x _ _ | Just _ <- fieldOf x -> typedChildren (reads plain ds) expr
          Drop y e | Just f <- fieldOf y -> reads plain (ds ++ [(Drop y,f)]) e
          -- a dropped sum
          Let u VUnit e1 e | Just f <- scrutVar e1 >>= fieldOf -> bind [(u,V VUnit)] (reads plain (ds ++ [(Let u VUnit e1,f)]) e)
          _ -> expand plain ds expr
    expand plain ds e
      = do (env,g) <- ask
           s <- liftE (inferAVar g t >>= boxContents)
           t'@(VReuse _ n desc) <- liftE (reuseCredit g t)
           g' <- liftE (reuseBoxGamma g t r)
           let passed = dupExcept env g (map snd ds) p s
               dropped = compose (map fst ds)
           body <- withGamma (if plain then M.delete r g' else g') (dsE e)
           if null ds && not plain then liftE (reuseDef g t r body)
           else if plain && drops (dropped (Ret UnitV)) > dropsPerPassed * dups (passed (Ret UnitV)) then return (passed (Drop t body))
           else do j <- state (freshNameFrom "dsj")
                   let (ps,give,giveNone)
                         | plain = ([],Free (child t SCredit) (Jump j [] []),Jump j [] [])
                         | otherwise = ([(r,Owned,t')],Jump j [] [Var (child t SCredit)],Jump j [] [NoReuse n desc])
                   return (Join j [] ps body (IsUnique t (UnboxRu t (dropped give)) (passed (Drop t giveNone))))

-- Duplicate `v : t` except for its fields `xs`, which the unique branch drops.
dupExcept :: Env -> Gamma -> [Path] -> Path -> VType -> VExpr -> VExpr
dupExcept env g xs v t e
  | trivialTy env (V t) || any (v `within`) xs = e
  | not (any (`within` v) xs) = Dup 1 v e
  | otherwise = projectAll (scopeOf (M.keys g)) v fields (foldr (\(y,_,s) -> dupExcept env g xs y s) e fields)
  where
    fields = fieldsAt v t
