-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- Drop specialization (after reuse).

  Perceus takes the descendants of the contents of a box `z` that it gives up by duplicating them
  and dropping the box:

    dup x₁; ..; dup xₙ; drop z; e

  If the box is unique, the dups and the drop cancel out: the descendants are taken without
  reference counting, and the block becomes a reuse credit, which still contains them. The
  other descendants of the contents are dropped, and the block is freed. Both branches leave
  the descendants owned, and continue at a join point:

    join j() = e
    if-unique z then (let @ r' = z in drop ..; free r'; jump j())
    else (dup x₁; ..; dup xₙ; drop z; jump j())

  The shared branch is the original code. Where `e` allocates a block of the same size, `Reuse`
  has made the drop a `drop-reuse`, specialized below.

  A plain drop saves a dup and a decrement per descendant passed on, at the cost of the code that
  drops the rest of the contents. It is specialized only if the unique branch drops at most
  `dropsPerPassed` values per descendant passed on (a guess, not measured); otherwise the dups and
  the drop stay. A block with many fields of which only a few are read, as in Lean's structure
  projections, then costs no more code than in Lean. A `drop-reuse` is always specialized.

  Where `Reuse` did not use the block of an inner box, `FuseDrops` has fused its level into the
  transfer. As in Koka's Parc, a descendant that is under a pointer in the contents is then
  duplicated in the unique branch as well, and the box on the way to it is dropped
  (`underLevels`), which is specialized in turn: the unique branch of a nested pattern reuses
  the inner block too.

  A `let r = drop-reuse z in e` is specialized in the same way, except that the join point takes
  the block as a credit, which the shared branch leaves empty:

    join j(r : ◇n[tag(z); z.contents : V]) = e
    if-unique z then (let @ r' = z in drop ..; jump j(r'))
    else (dup x₁; ..; dup xₙ; drop z; jump j(no-reuse n))

  Without such dups, it becomes its definition:

    let r = drop-reuse z in e  ≜  let box z.contents = z in
                                  let r = (if-unique z then (let @ r' = z in discard z.contents; ret r')
                                           else (drop z; ret no-reuse n)) in e
-}
module Lidar.Passes.DropSpec( dropSpecProgram ) where

import qualified Data.Map as M
import Control.Monad( foldM )
import Lidar.Syntax
import Lidar.Build( compose )
import Lidar.Traversal( child, fieldsAt, stepsFrom, subexprs, within )
import Lidar.Passes.Common( Way(..), transferOf, underLevels, trivialTy, defGamma, typedChildren, NameSupply, dropValue, freshFor, freshNameFrom, freshPathFrom, perBody, projectAll, scopeOf )
import Lidar.Env( Env, envOf, boxContents, M, ask, evalM, get, liftE, local, put, state )
import Lidar.Query( Gamma, bindAll, inferAVar, unboxRuGamma, dropRuCredit )

type D a = M (Env,Gamma) NameSupply a

fresh :: String -> D Path
fresh s = state (freshPathFrom ("ds" ++ s))

bind :: [(Path,Ty)] -> D a -> D a
bind bs = local (\(env,g) -> (env,bindAll bs g))

withGamma :: Gamma -> D a -> D a
withGamma g = local (\(env,_) -> (env,g))

dropSpecProgram :: Program -> (Program,[String])
dropSpecProgram prog = perBody (\d -> evalM (dsE (defBody d)) (envOf prog,defGamma d) (freshFor d)) prog

dsE :: VExpr -> D VExpr
dsE expr
  = do (_,g) <- ask
       case transferOf g expr of
         Just (others,ways,z,s,ru,e)
           -> do spec <- specialize ways z s ru e
                 case spec of
                   Just e' -> return (compose (map (Dup 1) others) e')
                   Nothing -> keepTransfer expr
         _ -> case expr of
                DropRu z r e -> dropReuse z r e
                _ -> typedChildren dsE expr

-- A transfer that is not specialized: its dups and drop stay as they are.
keepTransfer :: VExpr -> D VExpr
keepTransfer expr
  = case expr of
      Dup n x e -> Dup n x <$> keepTransfer e
      Drop z e -> Drop z <$> dsE e
      _ -> fail "keepTransfer: not a transfer"

-- The most values that the unique branch of a plain drop may drop per descendant it passes on.
dropsPerPassed :: Int
dropsPerPassed = 3

drops :: VExpr -> Int
drops e = (case e of { Drop{} -> 1; _ -> 0 }) + sum (map drops (subexprs e))

-- In the unique branch, a descendant under a pointer is duplicated, and its box is dropped after
-- the dups of its descendants (so that the drop is specialized as well). The unique branch frees
-- the block, or passes it to the join point for a `drop-reuse` binder `ru`. Nothing if a plain
-- drop is not worth specializing (then the names it took are given back).
specialize :: [(Path,Way)] -> Path -> VType -> Maybe Path -> VExpr -> D (Maybe VExpr)
specialize ways z s ru e
  = do (_,g) <- ask
       names <- get
       j <- state (freshNameFrom "dsj")
       let p = child z SContents
           r = child z SCredit
           moved = [x | (x,Moved) <- ways]
           unders = [q | (_,Under q _) <- ways]
           covered = [Dup 1 x | (x,Covered) <- ways]
       (ps,give,giveNone) <- case ru of
                               Nothing -> return ([],Free r (Jump j [] []),Jump j [] [])
                               Just x -> do t@(VReuse _ n desc) <- liftE (dropRuCredit g z)
                                            return ([(x,Owned,t)],Jump j [] [Var r],Jump j [] [NoReuse n desc])
       g' <- liftE (unboxRuGamma g z)
       taken <- withGamma g' (dropExcept (moved ++ unders) p s (compose covered (underLevels ways give)))
       if ru == Nothing && drops taken > dropsPerPassed * length ways
         then put names >> return Nothing
         else do unique <- dsE (UnboxRu z taken)
                 let shared = compose (map (Dup 1 . fst) ways) (Drop z giveNone)
                 body <- bind [(x,V t) | (x,_,t) <- ps] (dsE e)
                 return (Just (Join j [] ps body (IsUnique z unique shared)))

-- `let r = drop-reuse z in e` without a transfer to specialize: its definition, where the
-- unique branch drops the contents.
dropReuse :: Path -> Path -> VExpr -> D VExpr
dropReuse z r e
  = do (env,g) <- ask
       t@(VReuse _ n desc) <- liftE (dropRuCredit g z)
       s <- liftE (inferAVar g z >>= boxContents)
       let y = child z SContents
           -- the contents are read once
           readY = if M.member y g then id else Unbox z y
       discard <- dropValue (trivialTy env) (fresh "d") (scopeOf (M.keys g)) y (V s) (Ret (Var (child z SCredit)))
       body <- bind [(r,V t)] (dsE e)
       return (readY (Let r t (IsUnique z (UnboxRu z discard) (Drop z (Ret (NoReuse n desc)))) body))

-- Drop `v : t` except for its descendants `xs`, which the unique branch passes on.
dropExcept :: [Path] -> Path -> VType -> VExpr -> D VExpr
dropExcept xs v t e
  = do (env,g) <- ask
       case t of
         _ | any (v `within`) xs -> return e
           | not (any (`within` v) xs) -> dropValue (trivialTy env) (fresh "d") (scopeOf (M.keys g)) v (V t) e
         VProd{} -> do let fields = fieldsAt v t
                       body <- bind [(y,V s) | (y,_,s) <- fields] (foldM (\rest (y,_,s) -> dropExcept xs y s rest) e (reverse fields))
                       return (projectAll (scopeOf (M.keys g)) v fields body)
         _ -> case [(y,s) | (y,V s) <- M.toList g, y `within` v, length (stepsFrom v y) == 1, any (`within` y) xs] of
                [(y,s)] -> dropExcept xs y s e
                _ -> fail ("cannot drop the rest of " ++ show v)
