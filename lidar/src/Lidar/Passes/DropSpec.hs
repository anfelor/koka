-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- Drop specialization (after Perceus, before reuse).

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

  The shared branch is the original code. If `e` allocates a block of the same size, `Reuse`
  passes the credit to the join point instead of freeing it.

  Perceus reaches a descendant in the contents of an inner box one level at a time: it
  duplicates the pointer `q` to the inner box `b` in the contents of `z`, and settles `q` after
  the drop of `z`:

    dup ȳ; dup q; drop z; dup x̄; drop b; e   ~>   dup ȳ; dup x̄; drop z; e

  Where `b` is still dropped plainly (`Reuse` did not use its block), the levels are fused
  first, from the inside out, as on the right. Then, as in Koka's Parc, a descendant that is
  under a pointer in the contents is duplicated in the unique branch as well, and the box on
  the way to it is dropped, which is specialized in turn: the unique branch of a nested pattern
  reuses the inner block too.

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
import Control.Monad( foldM, guard )
import Data.Functor.Identity( runIdentity )
import Data.List( nub, partition )
import Lidar.Syntax
import Lidar.Build( compose )
import Lidar.Traversal( child, descendAll, fieldsAt, sameBlock, stepsFrom, within )
import Lidar.Passes.Common( trivialTy, defGamma, typedChildren, NameSupply, dropValue, freshFor, freshNameFrom, freshPathFrom, perBody, projectAll, scopeOf )
import Lidar.Env( Env, envOf, boxContents, reuseSize, M, ask, evalM, liftE, local, state )
import Lidar.Query( Gamma, bindAll, inferAVar, unboxRuGamma, dropRuCredit )

type D a = M (Env,Gamma) NameSupply a

fresh :: String -> D Path
fresh s = state (freshPathFrom ("ds" ++ s))

bind :: [(Path,Ty)] -> D a -> D a
bind bs = local (\(env,g) -> (env,bindAll bs g))

withGamma :: Gamma -> D a -> D a
withGamma g = local (\(env,_) -> (env,g))

dropSpecProgram :: Program -> (Program,[String])
dropSpecProgram prog = perBody (\d -> evalM (dsE (fuse (defBody d))) (envOf prog,defGamma d) (freshFor d)) prog

-- Fuse the levels of a nested transfer whose inner box is dropped plainly (see the top): the
-- dups of the inner transfer take the place of that of its pointer `q`.
fuse :: VExpr -> VExpr
fuse = runIdentity . go
  where
    go e = fuseAt <$> descendAll (const go) e
    fuseAt expr
      = case dupsThenDrop expr of
          Just (ys,z,ru,rest)
            | Just (xs,b,e) <- plainDrop rest
            , (before,_:after) <- break (\q -> q `within` child z SContents && boxOf q b) ys
            -> fuseAt (compose (map (Dup 1) (before ++ xs ++ after)) (maybe (Drop z) (DropRu z) ru e))
          _ -> expr
    plainDrop (Dup 1 x e) = (\(xs,b,r) -> (x:xs,b,r)) <$> plainDrop e
    plainDrop (Drop b e) = Just ([],b,e)
    plainDrop _ = Nothing
    boxOf q b = b `within` q && take 1 (stepsFrom q b) == [SDeref] && all sameBlock (stepsFrom q b)

dsE :: VExpr -> D VExpr
dsE expr
  = do (_,g) <- ask
       case transferOf g expr of
         Just (others,inside,z,s,ru,e) | Just ways <- mapM (wayTo (child z SContents) inside) inside
           -> compose (map (Dup 1) others) <$> specialize (zip inside ways) z s ru e
         _ -> case expr of
                DropRu z r e -> dropReuse z r e
                _ -> typedChildren dsE expr

-- The dups of descendants of the contents of a box `z` (among other dups) that Perceus makes
-- before it drops `z`, a heap block, with the type of the contents. Instead of the drop, `Reuse`
-- may have bound its block to a credit `r` with `let r = drop-reuse z`.
transferOf :: Gamma -> VExpr -> Maybe ([Path],[Path],Path,VType,Maybe Path,VExpr)
transferOf g expr
  = do (xs,z,ru,e) <- dupsThenDrop expr
       let (inside,others) = partition (`within` child z SContents) xs
       guard (not (null inside))
       s <- either (const Nothing) Just (inferAVar g z >>= boxContents)
       _ <- either (const Nothing) Just (reuseSize s)
       return (others,inside,z,s,ru,e)

-- the dups before a drop or drop-reuse
dupsThenDrop :: VExpr -> Maybe ([Path],Path,Maybe Path,VExpr)
dupsThenDrop (Dup 1 x e) = (\(xs,z,ru,r) -> (x:xs,z,ru,r)) <$> dupsThenDrop e
dupsThenDrop (Drop z e) = Just ([],z,Nothing,e)
dupsThenDrop (DropRu z r e) = Just ([],z,Just r,e)
dupsThenDrop _ = Nothing

-- How the unique branch takes a duplicated descendant of the contents
data Way = Moved             -- passed on
         | Covered           -- duplicated, as a descendant of another duplicated one
         | Under Path Path   -- duplicated, under a pointer in the contents: the pointer and the
                             -- box on the way (its dereference, through destructurings that keep it)

-- the way of a duplicated descendant `x` of the contents `p` with duplicated descendants `xs`, unless
-- there is no box on the way to it under a pointer.
wayTo :: Path -> [Path] -> Path -> Maybe Way
wayTo p xs x
  | any (\y -> y /= x && x `within` y) xs = Just Covered
  | otherwise = case break (== SDeref) (stepsFrom p x) of
                  (_,[]) -> Just Moved
                  (as,rest) -> case break (== SContents) rest of
                                 (bs,_:_) -> Just (Under (foldl child p as) (foldl child p (as ++ bs)))
                                 _ -> Nothing

-- In the unique branch, a descendant under a pointer is duplicated, and its box is dropped after
-- the dups of its descendants (so that the drop is specialized as well). The unique branch frees
-- the block, or passes it to the join point for a `drop-reuse` binder `ru`.
specialize :: [(Path,Way)] -> Path -> VType -> Maybe Path -> VExpr -> D VExpr
specialize ways z s ru e
  = do (_,g) <- ask
       j <- state (freshNameFrom "dsj")
       let p = child z SContents
           r = child z SCredit
           moved = [x | (x,Moved) <- ways]
           unders = [(q,b) | (_,Under q b) <- ways]
           covered = [Dup 1 x | (x,Covered) <- ways]
           dups b = [Dup 1 x | (x,Under _ b') <- ways, b' == b]
       (ps,give,giveNone) <- case ru of
                               Nothing -> return ([],Free r (Jump j [] []),Jump j [] [])
                               Just x -> do t@(VReuse _ n desc) <- liftE (dropRuCredit g z)
                                            return ([(x,Owned,t)],Jump j [] [Var r],Jump j [] [NoReuse n desc])
       g' <- liftE (unboxRuGamma g z)
       taken <- withGamma g' (dropExcept (moved ++ nub (map fst unders)) p s
                  (compose covered (compose [compose (dups b) . Drop b | b <- nub (map snd unders)] give)))
       unique <- dsE (UnboxRu z taken)
       let shared = compose (map (Dup 1 . fst) ways) (Drop z giveNone)
       body <- bind [(x,V t) | (x,_,t) <- ps] (dsE e)
       return (Join j [] ps body (IsUnique z unique shared))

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
