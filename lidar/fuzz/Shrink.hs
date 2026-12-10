-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------

{- Shrinking of generated programs (see `Plan/FUZZ-PLAN.md`).

  `shrinkProgram` lists smaller variants of a program, the larger steps first:

  1. remove a definition (its signature stays, so that it becomes an external), a signature
     that has no definition, with its external, an external, a datatype, or the foreign code;
  2. at each subexpression, outermost first: replace it with `unreachable`; with a
     subexpression of the same type (the body of a `let` or `join`, an alternative of a
     destructuring); remove an alternative; or set the literals of its operands to zero.

  The variants are not checked: a binder that is still used, a jump to a removed join point or
  a missing alternative makes a variant ill-typed, and the callers keep only the variants that
  `checkTypes` accepts. The type of a new `unreachable` comes from `annotateProgram`.
-}
module Shrink( shrinkProgram, shrinkWhile, contexts, splits ) where

import qualified Data.Map as M
import Control.Monad.State( evalState, state )
import Data.Functor.Const( Const(..) )
import Data.Functor.Identity( Identity(..) )
import Lidar
import Lidar.Traversal( descendAll, descendE, subexprs, mapV, mapA )

shrinkProgram :: Program -> [Program]
shrinkProgram p = removals p ++ concatMap annotated (exprShrinks p)
  where
    annotated q = case annotateProgram q of
                    (q',[]) -> [q']
                    _       -> []

-- Greedily the smallest program that a predicate holds for, by `shrinkProgram`.
shrinkWhile :: Monad m => (Program -> m Bool) -> Program -> m Program
shrinkWhile bad p = firstM (shrinkProgram p)
  where
    firstM qs = case qs of
                  [] -> return p
                  q : rest -> do b <- bad q
                                 if b then shrinkWhile bad q else firstM rest

removals :: Program -> [Program]
removals p
  =  [p{ progDefs = before ++ after } | (before, _ : after) <- splits (progDefs p)]
  ++ [p{ progSigs = M.delete f (progSigs p), progExterns = M.delete f (progExterns p) }
     | f <- M.keys (progSigs p), f `notElem` map defName (progDefs p)]
  ++ [p{ progExterns = M.delete f (progExterns p) } | f <- M.keys (progExterns p)]
  ++ [p{ progTypes = M.delete t (progTypes p) } | t <- M.keys (progTypes p)]
  ++ [p{ progForeign = noForeign } | progForeign p /= noForeign]
  where noForeign = Foreign [] [] []

exprShrinks :: Program -> [Program]
exprShrinks p
  = [ p{ progDefs = before ++ d{ defBody = plug e' } : after }
    | (before, d : after) <- splits (progDefs p)
    , (e, plug) <- contexts (defBody d)
    , e' <- shrinkE e ]

-- the smaller expressions of the same type
shrinkE :: VExpr -> [VExpr]
shrinkE e
  = unreachable ++ sameType ++ fewerAlts e ++ [e' | let e' = zeroLits e, e' /= e]
  where
    unreachable = case e of
                    Unreachable Nothing _ -> []
                    Unreachable (Just _) t -> [Unreachable Nothing t]
                    _ -> [Unreachable Nothing unknownV]
    sameType = case e of
                 Let _ _ _ e2 -> [e2]
                 Gen{} -> []
                 Total{} -> []
                 CastEv{} -> []
                 _ -> subexprs e

fewerAlts :: VExpr -> [VExpr]
fewerAlts e
  = case e of
      CaseV v alts -> [CaseV v as | as <- dropOne alts]
      CaseA z alts def -> [CaseA z as def | as <- dropOne alts] ++ [CaseA z alts Nothing | Just _ <- [def]]
      CaseLit v alts def -> [CaseLit v as def | as <- dropOne alts]
      CaseOpen z alts def -> [CaseOpen z as def | as <- dropOne alts, not (null as)]  -- else it prints as `case-lit`
      _ -> []
  where dropOne xs = [before ++ after | (before, _ : after) <- splits xs]

-- the expression with the literals of its operands set to zero
zeroLits :: VExpr -> VExpr
zeroLits = runIdentity . descendE pure (Identity . goV) (\_ -> Identity)
  where
    goV v = case v of
              Lit l -> Lit (zero l)
              _ -> mapV goA goV v
    goA = mapA id goA goV
    zero l = case l of
               LitSmallInt _ -> LitSmallInt 0
               LitInt t _ -> LitInt t 0
               LitChar _ -> LitChar 'a'
               LitFloat _ -> LitFloat 0

-- each subexpression (including the expression itself and the bodies of lambdas), outermost
-- first, with a function that replaces it
contexts :: VExpr -> [(VExpr, VExpr -> VExpr)]
contexts e = (e, id) : [(s, plug . k) | (c, plug) <- children e, (s, k) <- contexts c]

children :: VExpr -> [(VExpr, VExpr -> VExpr)]
children e = [(c, replace i) | (i, c) <- zip [0 :: Int ..] cs]
  where
    cs = getConst (descendAll (\_ c -> Const [c]) e)
    replace i c' = evalState (descendAll (\_ c -> state (\n -> (if n == i then c' else c, n + 1))) e) 0

-- each element of a list with the elements before and after it
splits :: [a] -> [([a],[a])]
splits xs = [splitAt i xs | i <- [0 .. length xs - 1]]
