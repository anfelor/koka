-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------

{- The names of generated programs.

  Names come from small pools that stress the printer's escaping and the parser's resolution of
  names: reserved words and numbered keywords (`let`, `v12`, `inj3`, `box@x`), operators, names
  that differ only in case (Lean has them), locally qualified and hidden names, and the words
  that are keywords only in some positions (`tail`, `fip`, `decl`). Constructor and field labels
  are shared across datatypes, so that printed paths must fall back to their full steps.
-}
module Gen.Names( stems, labelStems, moduleNames, localQuals, genStem, distinctStems ) where

import Test.QuickCheck

-- stems of variables, functions, values and datatypes
stems :: [String]
stems = plain ++ reservedWords ++ operators ++ cased ++ hidden
  where
    plain = ["x", "y", "z", "f", "g", "xs", "acc", "go", "map", "foo-bar", "x'", "a1", "it"]
    reservedWords = ["let", "in", "case", "ret", "data", "fn", "v12", "inj3", "inj-a0", "box@x", "reuse4"
                    , "cell8", "I", "World", "any", "int", "string", "Box", "NaN", "Infinity", "ptr"
                    , "tail", "fip", "fbip", "decl", "value", "open", "rec", "and", "hole", "uint64"]
    operators = ["++", "+", "<=>", "&&"]
    cased = ["Foo", "foo", "FOO"]
    hidden = ["@x", "@ret", "@unknown"]

-- stems of constructors and fields, shared by all datatypes
labelStems :: [String]
labelStems = ["Cons", "Nil", "head", "tail", "Just", "Nothing", "x", "inj0", "inj1", "field0", "field1"
             , "left", "right", "contents", "credit", "some", "rest", "deref", "roll", "lo", "hi", "Leaf"
             , "Node", "node", "value", "++", "@hidden", "case", "let"]

moduleNames :: [String]
moduleNames = ["fuzz", "std/core/types", "a-b/c", "let", "Test"]

-- local qualifiers, as in `int/show`
localQuals :: [String]
localQuals = ["int", "list", "@implicit"]

genStem :: [String] -> Gen String
genStem = elements

-- n distinct stems from a pool
distinctStems :: Int -> [String] -> Gen [String]
distinctStems n pool = take n <$> shuffle (pool ++ [p ++ show i | i <- [1 .. n], p <- take 1 pool])
