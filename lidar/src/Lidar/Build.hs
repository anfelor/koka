-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- Builders for typed IR expressions and values.
module Lidar.Build where

import Lidar.Syntax
import Lidar.Traversal( child )
import Lidar.Types( alphaEq, unNull, unToken, yields )

-- A continuation that wraps an expression.
type K = VExpr -> VExpr

compose :: [K] -> K
compose = foldr (.) id

-- The dummy of a yield with the token `k` at the type `W`, the result of a token-threaded
-- function: `ret (null, k) : V? ⊗ World`. Where `W` is `V ⊗ World`, the function cannot yield
-- by its type, so a yield there is `unreachable`.
yieldedWith :: VType -> VVal -> VExpr
yieldedWith w k
  | yields w = Ret (Tuple [Null (unNull (maybe w id (unToken w))), k])
  | otherwise = Unreachable Nothing w

-- `z : U` at a type `W` that differs from U only in the types of pointers, which are cast by an
-- unchecked `[let-cast]`, and in `?`s that it adds (`[some]`) or keeps (`[is-null]`, which maps
-- the value), given to `k` (once in each branch of an `[is-null]`). Products are cast field by
-- field. `Nothing` if `W` removes a `?` or differs otherwise.
castTo :: VType -> VType -> Path -> (VVal -> Maybe VExpr) -> Maybe VExpr
castTo u w z k
  | alphaEq u w = k (Var z)
  | otherwise
  = case (u,w) of
      (VPtr _, VPtr b) -> let zc = child z SCast in LetCast (Var z) b zc <$> k (Var zc)
      (VOrNull s, VOrNull t) -> let zs = child z SSome
                                in IsNull (Var z) <$> k (Null t) <*> ((,) zs <$> castTo s t zs (k . Some))
      (_, VOrNull t) -> castTo u t z (k . Some)
      (VProd fs, VProd gs) | length fs == length gs
        -> let xs = [child z (SField i f) | (i,(f,_)) <- zip [0..] fs]
               go acc [] = k (Tuple (reverse acc))
               go acc ((x,s,t):rest) = castTo s t x (\v -> go (v:acc) rest)
           in compose [Proj (Var z) i x | (i,x) <- zip [0..] xs] <$> go [] (zip3 xs (map snd fs) (map snd gs))
      _ -> Nothing

-- the product of values (`Types.prodV`)
prodVal :: [VVal] -> VVal
prodVal []  = UnitV
prodVal [v] = v
prodVal vs  = Tuple vs

-- the values of the fields of a constructor `fields`, followed by those of its padding
padFields :: [VType] -> [VVal] -> [VVal]
padFields fields vs = vs ++ map zero (drop (length vs) fields)
  where
    zero (VRaw RFloat64) = Lit (LitFloat 0)
    zero _ = Lit (LitChar '\0')
