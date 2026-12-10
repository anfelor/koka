-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------
{-# LANGUAGE RankNTypes #-}

{- Mutation of generated programs (see `Plan/FUZZ-PLAN.md`), to test the contract of
  `checkTypes` rather than only programs that are well-typed by construction.

  `mutate` applies 1–3 random local mutations of these kinds:

  - `mode`: flip a parameter of a function (in its signature and definition) or of a join point
    between owned and borrowed;
  - `variable`: replace a variable (a value or an operand) by another one that the definition
    binds, which may also duplicate a use;
  - `index`: change the index of an injection, an alternative or a projection;
  - `type argument`: replace a type argument of a call, `let glob` or jump.

  Most mutants are ill-typed, and the callers keep the ones that `checkTypes` accepts.
-}
module Mutate( mutate ) where

import qualified Data.Map as M
import Control.Monad.State( evalState, state )
import Data.Functor.Const( Const(..) )
import Test.QuickCheck hiding ( Fun )
import Lidar
import Lidar.Traversal( descendE, descendV, descendA, bindersE )
import Shrink( contexts, splits )

-- Apply 1–3 mutations, and name their kinds.
mutate :: Program -> Gen (Program,[String])
mutate p0 = do k <- choose (1,3)
               go (k :: Int) p0 []
  where
    go 0 p ks = return (p, reverse ks)
    go k p ks = case [(kind, ms) | (kind, ms) <- mutants p, not (null ms)] of
                  [] -> return (p, reverse ks)
                  groups -> do (kind, ms) <- elements groups
                               p' <- elements ms
                               go (k-1) p' (kind : ks)

-- the mutants of a program, by kind
mutants :: Program -> [(String,[Program])]
mutants p
  = [ ("mode", paramModes p ++ inDefs (const joinModes))
    , ("variable", inDefs (\d -> variables (definedVars d)))
    , ("index", inDefs (const indices))
    , ("type argument", inDefs (const typeArgs)) ]
  where
    -- the mutants of each subexpression of each definition
    inDefs f = [ p{ progDefs = before ++ d{ defBody = plug e' } : after }
               | (before, d : after) <- splits (progDefs p)
               , (e, plug) <- contexts (defBody d)
               , e' <- f d e ]

-- the variables that a definition binds
definedVars :: Def -> [Path]
definedVars d = [x | DefFun{ defArgs = ps } <- [d], (x,_,_) <- ps] ++ bindersE (defBody d)

flipMode :: Mode -> [Mode]
flipMode m = case m of
               Owned -> [Borrowed]
               Borrowed -> [Owned]
               Unique -> []

-- flip the mode of a parameter of a function, in its signature and its definition
paramModes :: Program -> [Program]
paramModes p
  = [ p{ progSigs = M.insert f (SigFun tvs (setAt i (m',t) ps) q r fip) (progSigs p)
       , progDefs = before ++ DefFun f dtvs (setAt i (x,m',t) as) dq dr body inl pa : after }
    | (before, DefFun f dtvs as dq dr body inl pa : after) <- splits (progDefs p)
    , Just (SigFun tvs ps q r fip) <- [M.lookup f (progSigs p)]
    , (i, (x,m,t)) <- zip [0 ..] as
    , m' <- flipMode m ]
  where setAt i y xs = take i xs ++ y : drop (i + 1) xs

-- flip the mode of a parameter of a join point
joinModes :: VExpr -> [VExpr]
joinModes e
  = case e of
      Join j tvs ps e1 e2 -> [ Join j tvs (before ++ (x,m',t) : after) e1 e2
                             | (before, (x,m,t) : after) <- splits ps, m' <- flipMode m ]
      _ -> []

-- replace an operand or a variable in a value of the expression (not of its subexpressions)
variables :: [Path] -> VExpr -> [VExpr]
variables xs e
  =  [plug y | (x, plug) <- holesOf (\f -> descendE f pure (\_ -> pure)) e, y <- xs, y /= x]
  ++ [plug v' | (v, plug) <- holesOf (\f -> descendE pure f (\_ -> pure)) e
              , (Var x, plugV) <- valueSites v, y <- xs, y /= x, let v' = plugV (Var y)]

-- change an index in the expression or its values
indices :: VExpr -> [VExpr]
indices e
  = here ++ [plug v' | (v, plug) <- holesOf (\f -> descendE pure f (\_ -> pure)) e
                     , (w, plugV) <- valueSites v, w' <- indexV w, let v' = plugV w']
  where
    here = case e of
             CaseV v alts -> [CaseV v (b ++ (j,x,a) : c) | (b, (i,x,a) : c) <- splits alts, j <- others i (map fst3 alts)]
             CaseA z alts def -> [CaseA z (b ++ (j,x,a) : c) def | (b, (i,x,a) : c) <- splits alts, j <- [i-1, i+1], j >= 0]
             Proj v i x b -> [Proj v j x b | j <- [i-1, i+1], j >= 0]
             _ -> []
    fst3 (i,_,_) = i
    others i is = [j | j <- is, j /= i] ++ [maximum is + 1]

-- change the index of an injection
indexV :: VVal -> [VVal]
indexV v
  = case v of
      Inj i t w -> [Inj j t w | j <- [i-1, i+1], j >= 0]
      Ptr a w -> map (Ptr a) (indexA w)
      _ -> []
  where
    indexA a = case a of
                 InjA i t w -> [InjA j t w | j <- [i-1, i+1], j >= 0]
                 Roll t w -> map (Roll t) (indexA w)
                 _ -> []

-- replace a type argument by another one of the same list or a fixed one
typeArgs :: VExpr -> [VExpr]
typeArgs e
  = case e of
      Call f tys vs -> [Call f tys' vs | tys' <- replaceOne tys]
      LetGlob x y tys b -> [LetGlob x y tys' b | tys' <- replaceOne tys]
      Jump j tys vs -> [Jump j tys' vs | tys' <- replaceOne tys]
      _ -> []
  where
    replaceOne tys = [b ++ t' : c | (b, t : c) <- splits tys, t' <- tys ++ [APrim PInt, AUnit, AAny], t' /= t]

-- each value inside a value (through boxed values, but not into the bodies of lambdas), the
-- value itself first, with a function that replaces it
valueSites :: VVal -> [(VVal, VVal -> VVal)]
valueSites v = (v, id) : [(w, plug . k) | (c, plug) <- holesOf belowV v, (w, k) <- valueSites c]
  where
    belowV :: Applicative f => (VVal -> f VVal) -> VVal -> f VVal
    belowV fv = descendV goA fv
      where goA = descendA pure goA fv

-- the elements of a traversal, each with a function that replaces it
holesOf :: (forall f. Applicative f => (a -> f a) -> s -> f s) -> s -> [(a, a -> s)]
holesOf trav s = [(a, replace i) | (i, a) <- zip [0 :: Int ..] (getConst (trav (\x -> Const [x]) s))]
  where
    replace i a' = evalState (trav (\x -> state (\n -> (if n == i then a' else x, n + 1))) s) 0
