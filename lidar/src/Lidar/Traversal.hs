-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- Traversals, structural queries and path operations for the typed IR.
module Lidar.Traversal where

import qualified Data.Set as S
import Data.Functor.Const( Const(..) )
import Data.Functor.Identity( Identity(..) )
import Data.List( isPrefixOf, sort )
import Data.Maybe( isJust )
import Data.Monoid( Sum(..) )
import Lidar.Name( Name )
import Lidar.Syntax

-- the steps from the scrutinee of a `[case-open]` alternative for `c` to its binders: the
-- fields of the product `v.C` (`[proj]`), or `v.C` itself if there is one field
openSteps :: Name -> [Path] -> [[Step]]
openSteps c [_] = [[SOpen c]]
openSteps c xs = [[SOpen c, projStep i x] | (i,x) <- zip [0..] xs]

-- one-level traversals

-- Names are operands, not values: a traversal must preserve their variable form.
-- Lambda bodies are handled separately from the values directly inside a value.
descendA :: Applicative f => (Path -> f Path) -> (AVal -> f AVal) -> (VVal -> f VVal) -> AVal -> f AVal
descendA fn fa fv val
  = case val of
      InjA i a v     -> InjA i a <$> fa v
      Roll a v       -> Roll a <$> fa v
      InjLazy d a v  -> InjLazy d a <$> fa v
      Box v          -> Box <$> fv v
      Scalar v       -> Scalar <$> fv v
      OpenCon c ts vs -> OpenCon c ts <$> traverse fv vs
      BoxAt r v      -> BoxAt <$> fn r <*> fv v
      Fun _          -> pure val
      UnitA          -> pure val
      Constant _     -> pure val
      Lam _ _ _      -> pure val

descendV :: Applicative f => (AVal -> f AVal) -> (VVal -> f VVal) -> VVal -> f VVal
descendV fa fv val
  = case val of
      Inj i t v      -> Inj i t <$> fv v
      Tuple vs       -> Tuple <$> traverse fv vs
      Ptr a v        -> Ptr a <$> fa v
      Pack t ts v    -> Pack t ts <$> fv v
      TyApp v ts     -> (`TyApp` ts) <$> fv v
      Up v           -> Up <$> fv v
      Context b v    -> Context b <$> fv v
      Some v         -> Some <$> fv v
      Null _         -> pure val
      Hole           -> pure val
      Var _          -> pure val
      UnitV          -> pure val
      Lit _          -> pure val
      NoReuse _ _    -> pure val   -- a description is not an operand

mapA :: (Path -> Path) -> (AVal -> AVal) -> (VVal -> VVal) -> AVal -> AVal
mapA fn fa fv = runIdentity . descendA (Identity . fn) (Identity . fa) (Identity . fv)

mapV :: (AVal -> AVal) -> (VVal -> VVal) -> VVal -> VVal
mapV fa fv = runIdentity . descendV (Identity . fa) (Identity . fv)

-- the bodies of the lambdas in a value (but not in their bodies), with their parameters and
-- result types
lamsV :: Applicative f => ([(Path,Mode,VType)] -> VType -> VExpr -> f VExpr) -> VVal -> f VVal
lamsV f = goV
  where
    goV = descendV goA goV
    goA (Lam ps r e) = Lam ps r <$> f ps r e
    goA a = descendA pure goA goV a

-- the operands and subexpressions of an expression, with the variables bound in each subexpression
descendE :: Applicative f => (Path -> f Path) -> (VVal -> f VVal) -> ([Path] -> VExpr -> f VExpr) -> VExpr -> f VExpr
descendE fn fv fe = descendB fn fv (\bs e -> let xs = map fst bs in (,) xs <$> fe xs e)

-- `descendE` that also applies `fe` to the bodies of the lambdas in the operands, with their
-- parameters
descendAll :: Applicative f => ([Path] -> VExpr -> f VExpr) -> VExpr -> f VExpr
descendAll fe = descendE pure (lamsV (\ps _ -> fe [x | (x,_,_) <- ps])) fe

-- the subexpressions of an expression, in the order of `descendE`
subexprs :: VExpr -> [VExpr]
subexprs = getConst . descendE (const (Const [])) (const (Const [])) (\_ e -> Const [e])

-- Whether an expression has a `[total]` region, outside of its lambdas. Such an expression
-- cannot be inlined into token-threaded code.
hasRegion :: VExpr -> Bool
hasRegion expr
  = case expr of
      Total{} -> True
      _ -> any hasRegion (subexprs expr)

-- Like `descendE`, but each binder comes with its steps from the scrutinee, and `fb` gives new
-- binders for a subexpression. The binders of a `let`, a dup, a join point, the credit of
-- `[unbox-ru]` and `[copy-ru]`, the cell of `[lock]` and the token of `[total]` have no
-- steps, and neither has that of `[unscalar]`, which copies the contents of
-- a scalar.
descendB :: Applicative f => (Path -> f Path) -> (VVal -> f VVal) -> ([(Path,[Step])] -> VExpr -> f ([Path],VExpr)) -> VExpr -> f VExpr
descendB fn fv fb expr
  = case expr of
      Ret v                 -> Ret <$> fv v
      Let x t e1 e2         -> (\e1' (x',e2') -> Let x' t e1' e2') <$> plain e1 <*> one x [] e2
      LetGlob x g ts e      -> (\(x',e') -> LetGlob x' g ts e') <$> one x [] e
      Unreachable _ _       -> pure expr
      Call f ts vs          -> Call f ts <$> traverse fv vs
      App f vs              -> App <$> fn f <*> traverse fv vs
      Proj v i x e          -> (\v' (x',e') -> Proj v' i x' e') <$> fv v <*> one x [projStep i x] e
      CaseV v alts          -> CaseV <$> fv v <*> traverse (\(i,x,e) -> (\(x',e') -> (i,x',e')) <$> one x [injVStep i x] e) alts
      CaseA v alts def      -> CaseA <$> fn v <*> traverse (\(i,x,e) -> (\(x',e') -> (i,x',e')) <$> one x [injAStep i x] e) alts
                                       <*> traverse (\(x,e) -> one x [restStep [i | (i,_,_) <- alts]] e) def
      SplitA v k (x,e1) (y,e2) -> SplitA <$> fn v <*> pure k <*> one x [SLo k] e1 <*> one y [SHi k] e2
      IfWhnf v (x,e1) (y,e2) -> IfWhnf <$> fn v <*> one x [SWhnf] e1 <*> one y [SDelay] e2
      Deref v x e           -> (\v' (x',e') -> Deref v' x' e') <$> fv v <*> one x [SDeref] e
      LetCast v b x e       -> (\v' (x',e') -> LetCast v' b x' e') <$> fv v <*> one x [SCast] e
      Unroll v x e          -> (\v' (x',e') -> Unroll v' x' e') <$> fn v <*> one x [SRoll] e
      Unbox v x e           -> (\v' (x',e') -> Unbox v' x' e') <$> fn v <*> one x [SContents] e
      Unscalar v x e        -> (\v' (x',e') -> Unscalar v' x' e') <$> fn v <*> one x [] e
      Unpack v tvs x e      -> (\v' (x',e') -> Unpack v' tvs x' e') <$> fv v <*> one x [SPack] e
      IsNull v n (x,e)      -> (\v' n' (x',e') -> IsNull v' n' (x',e')) <$> fv v <*> plain n <*> one x [SSome] e
      CaseLit v alts def    -> CaseLit <$> fv v <*> traverse (\(l,e) -> (,) l <$> plain e) alts <*> plain def
      CaseOpen v alts def -> CaseOpen <$> fn v <*> traverse (\(c,xs,e) -> (\(xs',e') -> (c,xs',e')) <$> fb (zip xs (openSteps c xs)) e) alts
                                          <*> plain def
      Gen tvs e             -> Gen tvs <$> plain e
      Drop x e              -> Drop <$> fn x <*> plain e
      Free r e              -> Free <$> fn r <*> plain e
      Dup n x e             -> Dup n <$> fn x <*> plain e
      IsUnique x e1 e2      -> IsUnique <$> fn x <*> plain e1 <*> plain e2
      IfFull r e1 e2        -> IfFull <$> fn r <*> plain e1 <*> plain e2
      UnboxRu v e           -> (\v' (_,e') -> UnboxRu v' e') <$> fn v <*> one (child v SCredit) [SCredit] e
      CopyRu v r e          -> (\v' (r',e') -> CopyRu v' r' e') <$> fn v <*> one r [] e
      DropRu v r e          -> (\v' (r',e') -> DropRu v' r' e') <$> fn v <*> one r [] e
      ReuseBox v r e        -> (\v' (r',e') -> ReuseBox v' r' e') <$> fn v <*> one r [] e
      AllocRu v r e         -> (\v' (r',e') -> AllocRu v' r' e') <$> fn v <*> one r [] e
      Lock z e              -> (\z' (_,e') -> Lock z' e') <$> fn z <*> one (child z SCredit) [SCredit] e
      Join j tvs ps e1 e2   -> (\(ps',e1') e2' -> Join j tvs ps' e1' e2') <$> params ps e1 <*> plain e2
      JoinRec t ds e        -> JoinRec t <$> traverse (\(JoinDef j tvs ps e1) -> uncurry (JoinDef j tvs) <$> params ps e1) ds <*> plain e
      Jump j ts vs          -> Jump j ts <$> traverse fv vs
      Append c d            -> Append <$> fv c <*> fv d
      Plug c v              -> Plug <$> fv c <*> fv v
      CtxCopy c             -> CtxCopy <$> fv c
      CastEv u t e          -> CastEv u t <$> plain e
      Total k e             -> uncurry Total <$> one k [] e
      Exceptional e         -> Exceptional <$> plain e
      Memoize c d k v       -> Memoize <$> fv c <*> pure d <*> pure k <*> fv v
  where
    plain e = snd <$> fb [] e
    params ps e = (\(xs,e') -> ([(x',m,t) | (x',(_,m,t)) <- zip xs ps],e')) <$> fb [(x,[]) | (x,_,_) <- ps] e
    one x s e = (\(xs,e') -> (single xs,e')) <$> fb [(x,s)] e
    single xs = case xs of
                  [x] -> x
                  _   -> error "Lidar.Traversal.descendB: expecting one binder"

-- the binder at a step from a variable
child :: Path -> Step -> Path
child (Path x ss) s = Path x (ss ++ [s])

-- Cast the last alias in scope: an earlier cast can have a different target type.
lastCast :: S.Set Path -> Path -> Path
lastCast scope z
  | S.member next scope = lastCast scope next
  | otherwise = z
  where next = child z SCast

restStep :: [Int] -> Step
restStep = SRest . sort

-- tag(z): the tag of the block of a box `z`, the alternative of a sum that it was reached
-- through (`[case-a]`), or 0 if it is the only one
boxTag :: Path -> Int
boxTag (Path _ ss)
  = case reverse ss of
      (SInjA i _ : _) -> i
      _ -> 0

-- the step to the alternative i of a `[case]` from its binder x, which names its constructor if
-- it is a path to that alternative (`FromCore.valueAlt`): not if the scrutinee is not a variable
injVStep :: Int -> Path -> Step
injVStep i (Path _ ss)
  = case reverse ss of
      (SInjV _ c : _) -> SInjV i c
      _ -> SInjV i (tagCon i)

-- the step to the field i of a product from its binder x, which names the field if it is a
-- path to that field: not if the scrutinee is not a variable
projStep :: Int -> Path -> Step
projStep i (Path _ ss)
  = case reverse ss of
      (SField _ f : _) -> SField i f
      _ -> SField i (posField i)

-- the step to the alternative i of a `[case-a]` from its binder x, which is a path to that
-- alternative and so names its constructor (`FromCore.boxedAlt`)
injAStep :: Int -> Path -> Step
injAStep i (Path x ss)
  = case reverse ss of
      (SInjA _ c : _) -> SInjA i c
      _ -> error ("Lidar.Traversal.injAStep: the binder " ++ show (Path x ss) ++ " is not an alternative")

-- the other child of the parent of a child of a box
sibling :: Step -> Maybe Step
sibling s
  = case s of
      SContents -> Just SCredit
      SCredit   -> Just SContents
      _         -> Nothing

-- A child without a sibling is all of its parent (in its alternative), so a use of it is a use
-- of the parent. A field of a product has siblings, as products have at least two fields where
-- elaboration generates them (`[proj]`).
canonical :: Path -> Path
canonical (Path x ss) = Path x (reverse (dropWhile (not . hasSibling) (reverse ss)))
  where
    hasSibling s = case s of
                     SField _ _ -> True
                     _ -> isJust (sibling s)

-- Whether the binder at a step from a variable has the same blocks: all but the contents and
-- the block of a box and the fields of `[case-open]`. Below a persistent variable, these are
-- persistent (see "Structural rules" in `Syntax`).
sameBlock :: Step -> Bool
sameBlock s
  = case s of
      SContents -> False
      SCredit -> False
      SOpen _ -> False
      _ -> True

-- `x` is `y` or one of its descendants
within :: Path -> Path -> Bool
within (Path x ss) (Path y ts) = x == y && ts `isPrefixOf` ss

-- the steps from a variable to one of its descendants
stepsFrom :: Path -> Path -> [Step]
stepsFrom (Path _ ts) (Path _ ss) = drop (length ts) ss

-- The path of a binder with steps (`descendB`) from the scrutinee `scrutVar`; the other
-- binders are roots.
pathOf :: Maybe Path -> [Step] -> Maybe Path
pathOf _ [] = Nothing
pathOf z ss = (\x -> foldl child x ss) <$> z

-- the fields of a product variable (`[proj]`), named by their paths
fieldsAt :: Path -> VType -> [(Path,Int,VType)]
fieldsAt x t
  = case t of
      VProd fs -> [(child x (SField i f),i,s) | (i,(f,s)) <- zip [0..] fs]
      _ -> []

-- `[unbox-ru]` and `[lock]` of a box `z` take its contents out of its block and bind its
-- block `z.credit`: the box and the body
takesContents :: VExpr -> Maybe (Path,VExpr)
takesContents expr
  = case expr of
      UnboxRu z e -> Just (z,e)
      Lock z e -> Just (z,e)
      _ -> Nothing

-- the variable that a destructuring form destructures
scrutVar :: VExpr -> Maybe Path
scrutVar expr
  = case expr of
      _ | Just (z,_) <- takesContents expr -> Just z
        | Just ds <- destructAOf expr -> Just (dsScrut ds)
        | Just ds <- destructVOf expr, Var z <- dsScrut ds -> Just z
        | otherwise -> Nothing

-- the type arguments and arguments of each jump to a join point; jumps are never inside
-- values, and an inner join of the same name shadows it (also in its body if it is recursive)
jumps :: Name -> VExpr -> [([AType],[VVal])]
jumps j expr
  = case expr of
      Jump k ts vs | k == j -> [(ts,vs)]
      Join k _ _ e1 _ | k == j -> jumps j e1
      JoinRec _ ds _ | j `elem` map joinName ds -> []
      _ -> getConst (descendE (const (Const [])) (const (Const [])) (\_ e -> Const (jumps j e)) expr)

-- the arguments of each jump to a join point
jumpArgs :: Name -> VExpr -> [[VVal]]
jumpArgs j = map snd . jumps j

-- the join points that an expression jumps to (those `k` with `jumps k expr` non-empty), in one
-- traversal; same shadowing as `jumps`
jumpTargets :: VExpr -> S.Set Name
jumpTargets expr
  = case expr of
      Jump k _ _ -> S.singleton k
      Join k _ _ e1 e2 -> S.union (jumpTargets e1) (S.delete k (jumpTargets e2))
      JoinRec _ ds e -> S.unions (jumpTargets e : map (jumpTargets . joinBody) ds) `S.difference` S.fromList (map joinName ds)
      _ -> getConst (descendE (const (Const S.empty)) (const (Const S.empty)) (\_ e -> Const (jumpTargets e)) expr)

-- free variables

-- The variables that a join point with parameters `xs` and body `e` captures: the free
-- variables of the body that are not descendants of a parameter, and the captures (`caps`)
-- of the join points that the body jumps to.
joinCaptures :: (Name -> S.Set Path) -> [Path] -> VExpr -> S.Set Path
joinCaptures caps xs e
  = S.unions (S.filter (\y -> not (any (y `within`) xs)) (fvE e) : map caps (S.toList (jumpTargets e)))

-- The captures of a group of recursive join points: those of all bodies, which jump only
-- within the group.
joinRecCaptures :: [JoinDef] -> S.Set Path
joinRecCaptures ds = S.unions [joinCaptures (const S.empty) [x | (x,_,_) <- ps] e | JoinDef _ _ ps e <- ds]

fvA :: AVal -> S.Set Path
fvA val
  = case val of
      Lam ps _ e -> fvE e `S.difference` S.fromList [x | (x,_,_) <- ps]
      _ -> getConst (descendA (Const . S.singleton) (Const . fvA) (Const . fvV) val)

fvV :: VVal -> S.Set Path
fvV val
  = case val of
      Var x -> S.singleton x
      _ -> getConst (descendV (Const . fvA) (Const . fvV) val)

fvE :: VExpr -> S.Set Path
fvE expr = getConst (descendE (Const . S.singleton) (Const . fvV) (\xs e -> Const (fvE e `S.difference` S.fromList xs)) expr)

-- the top-level functions and values that an expression refers to: those it calls, and its
-- globals and functions as values
globalsE :: VExpr -> S.Set Name
globalsE expr = here <> getConst (descendE (const (Const S.empty)) (Const . globalsV) (\_ e -> Const (globalsE e)) expr)
  where here = case expr of
                 Call f _ _ -> S.singleton f
                 LetGlob _ x _ _ -> S.singleton x
                 _ -> S.empty

globalsV :: VVal -> S.Set Name
globalsV val = getConst (descendV (Const . globalsA) (Const . globalsV) val)

globalsA :: AVal -> S.Set Name
globalsA val
  = case val of
      Fun f -> S.singleton f
      Lam _ _ e -> globalsE e
      _ -> getConst (descendA (const (Const S.empty)) (Const . globalsA) (Const . globalsV) val)

-- The free variables of an expression, given those of its subexpressions in the order of
-- `descendE`. A pass that rebuilds an expression bottom-up can keep them as it goes, rather
-- than calling `fvE`, which is quadratic in the length of a `let` chain.
fvFrom :: [S.Set Path] -> VExpr -> S.Set Path
fvFrom fvs expr = S.unions (operands : zipWith (\xs fv -> fv `S.difference` S.fromList xs) binders fvs)
  where
    operands = getConst (descendE (Const . S.singleton) (Const . fvV) (\_ _ -> Const S.empty) expr)
    binders = getConst (descendE (const (Const [])) (const (Const [])) (\xs _ -> Const [xs]) expr)

-- Whether `x` or a path below it is in a set of free variables. The paths below `x` follow it
-- in `Ord Path`.
usedIn :: Path -> S.Set Path -> Bool
usedIn x fvs = maybe False (`within` x) (S.lookupGE x fvs)

-- the occurrences of the hole, except in nested contexts and closures (which do not bind it)
holes :: VVal -> Int
holes = getSum . holesV
  where
    holesV v = case v of
                 Hole -> Sum 1
                 Context _ _ -> Sum 0
                 _ -> getConst (descendV (Const . holesA) (Const . holesV) v)
    holesA a = case a of
                 Lam{} -> Sum 0
                 _ -> getConst (descendA (const (Const (Sum 0))) (Const . holesA) (Const . holesV) a)

-- all bound variables (with repetitions)
bindersE :: VExpr -> [Path]
bindersE = getConst . descendE (const (Const [])) (Const . bindersV) (\xs e -> Const (xs ++ bindersE e))

bindersA :: AVal -> [Path]
bindersA val
  = case val of
      Lam ps _ e -> [x | (x,_,_) <- ps] ++ bindersE e
      _ -> getConst (descendA (const (Const [])) (Const . bindersA) (Const . bindersV) val)

bindersV :: VVal -> [Path]
bindersV = getConst . descendV (Const . bindersA) (Const . bindersV)

-- destructuring forms: the scrutinee, the alternatives with their binders, and a rebuild function.
-- Boxed scrutinees are names; unboxed scrutinees are values.
data Destruct v = Destruct{ dsScrut :: v, dsAlts :: [([Path],VExpr)], dsBuild :: v -> [VExpr] -> VExpr }

destructAOf :: VExpr -> Maybe (Destruct Path)
destructAOf expr
  = case expr of
      SplitA v k (x,e1) (y,e2) -> Just (Destruct v [([x],e1),([y],e2)]
                                      (\v' es -> SplitA v' k (x,head es) (y,last es)))
      IfWhnf v (x,e1) (y,e2) -> Just (Destruct v [([x],e1),([y],e2)]
                                    (\v' es -> IfWhnf v' (x,head es) (y,last es)))
      CaseA v alts def -> Just (Destruct v ([([x],e) | (_,x,e) <- alts] ++ maybe [] (\(x,e) -> [([x],e)]) def)
                                  (\v' es -> CaseA v' [(i,x,e) | ((i,x,_),e) <- zip alts es]
                                    (fmap (\(x,_) -> (x,last es)) def)))
      Unroll v x e          -> Just (Destruct v [([x],e)] (\v' es -> Unroll v' x (head es)))
      Unbox v x e           -> Just (Destruct v [([x],e)] (\v' es -> Unbox v' x (head es)))
      Unscalar v x e        -> Just (Destruct v [([x],e)] (\v' es -> Unscalar v' x (head es)))
      CaseOpen v alts def -> Just (Destruct v ([(xs,e) | (_,xs,e) <- alts] ++ [([],def)])
                                       (\v' es -> CaseOpen v' [(c,xs,e) | ((c,xs,_),e) <- zip alts es] (last es)))
      Proj{} -> Nothing
      CaseV{} -> Nothing
      Deref{} -> Nothing
      LetCast{} -> Nothing
      Unpack{} -> Nothing
      IsNull{} -> Nothing
      Ret{} -> Nothing
      Let{} -> Nothing
      LetGlob{} -> Nothing
      Unreachable{} -> Nothing
      Call{} -> Nothing
      App{} -> Nothing
      CaseLit{} -> Nothing
      Gen{} -> Nothing
      Dup{} -> Nothing
      Drop{} -> Nothing
      Free{} -> Nothing
      IsUnique{} -> Nothing
      IfFull{} -> Nothing
      UnboxRu{} -> Nothing
      CopyRu{} -> Nothing
      DropRu{} -> Nothing
      ReuseBox{} -> Nothing
      AllocRu{} -> Nothing
      Lock{} -> Nothing
      Join{} -> Nothing
      JoinRec{} -> Nothing
      Jump{} -> Nothing
      Append{} -> Nothing
      Plug{} -> Nothing
      CtxCopy{} -> Nothing
      CastEv{} -> Nothing
      Total{} -> Nothing
      Exceptional{} -> Nothing
      Memoize{} -> Nothing

destructVOf :: VExpr -> Maybe (Destruct VVal)
destructVOf expr
  = case expr of
      SplitA{} -> Nothing
      Proj v i x e          -> Just (Destruct v [([x],e)] (\v' es -> Proj v' i x (head es)))
      CaseV v alts          -> Just (Destruct v [([x],e) | (_,x,e) <- alts] (\v' es -> CaseV v' [(i,x,e) | ((i,x,_),e) <- zip alts es]))
      Deref v x e           -> Just (Destruct v [([x],e)] (\v' es -> Deref v' x (head es)))
      LetCast v b x e       -> Just (Destruct v [([x],e)] (\v' es -> LetCast v' b x (head es)))
      Unpack v tvs x e      -> Just (Destruct v [([x],e)] (\v' es -> Unpack v' tvs x (head es)))
      IsNull v n (x,e)      -> Just (Destruct v [([],n),([x],e)] (\v' es -> IsNull v' (head es) (x,last es)))
      CaseA{} -> Nothing
      Unroll{} -> Nothing
      Unbox{} -> Nothing
      Unscalar{} -> Nothing
      CaseOpen{} -> Nothing
      Ret{} -> Nothing
      Let{} -> Nothing
      LetGlob{} -> Nothing
      Unreachable{} -> Nothing
      Call{} -> Nothing
      App{} -> Nothing
      CaseLit{} -> Nothing
      Gen{} -> Nothing
      Dup{} -> Nothing
      Drop{} -> Nothing
      Free{} -> Nothing
      IsUnique{} -> Nothing
      IfWhnf{} -> Nothing
      IfFull{} -> Nothing
      UnboxRu{} -> Nothing
      CopyRu{} -> Nothing
      DropRu{} -> Nothing
      ReuseBox{} -> Nothing
      AllocRu{} -> Nothing
      Lock{} -> Nothing
      Join{} -> Nothing
      JoinRec{} -> Nothing
      Jump{} -> Nothing
      Append{} -> Nothing
      Plug{} -> Nothing
      CtxCopy{} -> Nothing
      CastEv{} -> Nothing
      Total{} -> Nothing
      Exceptional{} -> Nothing
      Memoize{} -> Nothing

-- An alternative of a test with two alternatives (`[case]`, `[case-a]` or `[split-a]`), taken
-- against the other one: whether it is the first, both alternatives, and the test with new
-- bodies for them.
data TestSide = TestSide{ sideTest :: VExpr, sideFirst :: Bool
                        , sideTaken :: (Path,VExpr), sideOther :: (Path,VExpr)
                        , sideRebuild :: VExpr -> VExpr -> VExpr }

testSides :: VExpr -> [TestSide]
testSides expr
  = case expr of
      CaseV v [(i,x,a),(j,y,b)] -> both (x,a) (y,b) (\a' b' -> CaseV v [(i,x,a'),(j,y,b')])
      CaseA v [(i,x,a),(j,y,b)] Nothing -> both (x,a) (y,b) (\a' b' -> CaseA v [(i,x,a'),(j,y,b')] Nothing)
      CaseA v [(i,x,a)] (Just (y,b)) -> both (x,a) (y,b) (\a' b' -> CaseA v [(i,x,a')] (Just (y,b')))
      SplitA v k (x,a) (y,b) -> both (x,a) (y,b) (\a' b' -> SplitA v k (x,a') (y,b'))
      _ -> []
  where
    both l r build = [TestSide expr True l r build, TestSide expr False r l (flip build)]

-- The side of a test whose other alternative is `failure`, which does not use its binder:
-- consecutive tests with one failure form a conjunction.
failingTo :: VExpr -> VExpr -> Maybe TestSide
failingTo failure expr
  = case [s | s <- testSides expr, let (y,other) = sideOther s, other == failure, not (any (`within` y) (fvE other))] of
      (s:_) -> Just s
      [] -> Nothing
