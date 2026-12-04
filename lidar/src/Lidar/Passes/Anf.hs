-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- A-normal form (after `Contify`).

  Nested lets are reassociated. Roots are unique throughout a definition, so moving a let
  out of its bound computation cannot capture a variable in its continuation. A test for a
  yield keeps its shape (see `Yields`): a let is not moved into or out of the bound
  computation of a result that may yield.

  A let whose bound computation has several tail positions becomes a join point for its
  continuation (a commuting conversion, as in case-of-case):

    let x = case v of { injᵢ y -> eᵢ } in e   ~>   join j(x) = e in case v of { injᵢ y -> eᵢ' }

  where each tail `ret w` of eᵢ becomes `jump j(w)`, and any other tail `t` becomes
  `let x' = t in jump j(x')`. Jumps to the join points of the bound computation stay, as
  their bodies are converted. The join point captures the free variables of the
  continuation (Perceus passes them at the jumps). The conversion is skipped if the bound
  computation binds one of them again, if x is a context, which may need to be unique, or if
  x may be the dummy of a yield.

  This runs after `Contify`, as converting the calls of a closure in the tail positions
  would prevent its contification. `Simplify` then inlines the joins with a single jump or a
  body that only returns a value (as for `let x = case ... in ret x`), and replaces the jumps with a known argument by the alternative of the join body.
-}
module Lidar.Passes.Anf( anfProgram ) where

import qualified Data.Set as S
import Data.Functor.Const( Const(..) )
import Data.Maybe( fromMaybe )
import Data.Monoid( Sum(..) )
import Lidar.Name
import Lidar.Syntax
import Lidar.Traversal( bindersE, descendAll, descendE, fvE, subexprs )
import Lidar.Passes.Common( NameSupply, freshFor, freshNameFrom, perBody )
import Lidar.Env( M, evalM, state )
import Lidar.Types( yields )

type P a = M () NameSupply a

fresh :: String -> P Name
fresh s = state (freshNameFrom s)

anfProgram :: Program -> (Program,[String])
anfProgram prog = perBody (\d -> evalM (anfE (defBody d)) () (freshFor d)) prog

anfE :: VExpr -> P VExpr
anfE expr
  = do expr' <- descendAll (const anfE) expr
       case expr' of
         Let x t e1 e2 -> bind x t e1 e2
         _ -> return expr'

bind :: Path -> VType -> VExpr -> VExpr -> P VExpr
bind x t (Let y s e1 e2) body | not (yields t || yields s) = Let y s e1 <$> bind x t e2 body
bind x t (LetGlob y h ts e) body = LetGlob y h ts <$> bind x t e body
bind x t e body
  | tailCount e > 1, joinable, S.disjoint (fvE body) (S.fromList (bindersE e))
  = do j <- fresh "join"
       Join j [] [(x,Owned,t)] body <$> toJumps j t e
  | otherwise = return (Let x t e body)
  where
    joinable = case t of
                 VCtx{} -> False
                 _ -> not (yields t)

-- Replace each tail position of an expression by a jump to `j` that passes its result.
toJumps :: Name -> VType -> VExpr -> P VExpr
toJumps j t expr
  = fromMaybe (tailJump expr) (descendTails (toJumps j t) expr)
  where
    jump v = Jump j [] [v]
    tailJump e = case e of
                   Ret v -> return (jump v)
                   _ -> do y <- root <$> fresh "res"
                           return (Let y t e (jump (Var y)))

-- One layer of the tail positions of an expression, or `Nothing` if it is a tail itself. A
-- jump has none, and a lambda, `gen` and a recursive join point are tails. So is a test for a
-- yield: the continuation cannot know its outcome, and `Yields` removes the test of a call
-- whose result is only reboxed in the bound expression of a let.
descendTails :: Applicative f => (VExpr -> f VExpr) -> VExpr -> Maybe (f VExpr)
descendTails go expr
  = case expr of
      Let x t e1 e2 -> Just (Let x t e1 <$> go e2)
      IfYielding{} -> Nothing
      Jump{} -> Just (pure expr)
      Gen{} -> Nothing
      CastEv{} -> Nothing
      Total{} -> Nothing
      JoinRec{} -> Nothing
      _ | null (subexprs expr) -> Nothing
        | otherwise -> Just (descendE pure pure (\_ e -> go e) expr)

tailCount :: VExpr -> Int
tailCount e = maybe 1 (getSum . getConst) (descendTails (Const . Sum . tailCount) e)
