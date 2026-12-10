-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- Fusion of nested drops (after reuse, before DropSpec).

  Perceus reaches a descendant in the contents of an inner box one level at a time: it
  duplicates the pointer `q` to the inner box `b` in the contents of `z`, and settles `q` after
  the drop of `z`. It drops a dead pointer `q` in the contents the same way, with no `x̄`. This
  lets `Reuse` take the block of `b`. Where `b` is still dropped plainly, the levels are fused,
  from the inside out:

    dup ȳ; dup q; drop z; dup x̄; drop b; e   ~>   dup ȳ; dup x̄; drop z; e

  A level whose box became a `drop-reuse` stays, and the levels after it are fused past it.
  DropSpec then specializes the fused transfer as Koka's Parc does: its unique branch takes the
  descendants under `q` and drops `b` in turn (`Way`'s `Under`), and CheckFip reads it the same way.
-}
module Lidar.Passes.FuseDrops( fuseDropsProgram ) where

import Data.Functor.Identity( runIdentity )
import Lidar.Syntax
import Lidar.Build( compose )
import Lidar.Traversal( child, descendAll, within )
import Lidar.Passes.Common( boxOf, dupsThenDrop )

fuseDropsProgram :: Program -> Program
fuseDropsProgram prog = prog{ progDefs = [d{ defBody = fuse (defBody d) } | d <- progDefs prog] }

-- the dups of the inner transfer take the place of that of its pointer `q`
fuse :: VExpr -> VExpr
fuse = runIdentity . go
  where
    go e = fuseAt <$> descendAll (const go) e
    fuseAt expr
      = case dupsThenDrop expr of
          Just (ys,z,ru,rest)
            | Just (ys',e) <- plainLevel (child z SContents) ys rest
            -> fuseAt (compose (map (Dup 1) ys') (maybe (Drop z) (DropRu z) ru e))
          _ -> expr
    -- the dups `ys` with the first plain level below the contents `p` fused in, and what remains
    plainLevel p ys expr
      = do (xs,b,ru,e) <- dupsThenDrop expr
           (before,_:after) <- Just (break (\q -> q `within` p && boxOf q b) ys)
           case ru of
             Nothing -> Just (before ++ xs ++ after,e)
             Just r -> do (ys',e') <- plainLevel p ys e
                          Just (ys',compose (map (Dup 1) xs) (DropRu b r e'))
