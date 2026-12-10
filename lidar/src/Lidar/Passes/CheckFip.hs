-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- Validation of `fip`, `fbip` and `tail` annotations from Reuse onward, independently of
  the frontend's check (`Core.CheckFBIP`), whose rules it follows.

  A FIP function makes no allocations or deallocations when its owned arguments are unique.
  The check runs a definition under that assumption: `if-unique` takes its first branch,
  a transfer of the contents of a box (`transferOf`) moves them instead of sharing them,
  and a credit is full where it is bound at a full type (`[unbox-ru]`), in the first
  branch of `if-full`, and where it is the result of such a branch (through a `let` or a
  jump). On these paths:

  - `box` allocates, as do `box@r` for a credit that may
    be empty and open constructors. A box that is not the payload of a constructor (below
    `roll`) boxes a value for polymorphism, which Koka's frontend does not count. The count
    follows the frontend: the maximum over branches, the sum in sequence, and an allocation
    in sequence with a call to the recursive group is unbounded. A call adds the
    allocations its callee is annotated with, and must be callable from the definition.
  - A drop of a value with a heap block, a `free` of a full credit and the application of an
    owned closure deallocate.
  - A `dup` shares a value and prevents its reuse, except for a borrowed function: the IR
    has no borrowed application, so applying it duplicates it first.
  - A call to the recursive group uses stack, in a tail position or not: only a jump to a
    recursive join point in its body becomes a loop (TailRec has made join points of the
    tail calls it could). The recursive group of a definition is its strongly connected
    component in the graph of references between definitions (`recGroups`), outside the
    paths that are not checked on which an effect yields (below): Koka's continuations
    `@mlift` call the function they come from, also through a TailRec worker.
  - A static closure `Fun h` allocates nothing, but may be called any number of times. As in
    the frontend for a function passed as an argument, the annotation of `h` must be
    subsumed by that of the definition, `h` must not allocate unless the definition may
    allocate without limit, and it must not be in the recursive group unless the definition
    may recurse.

  As in the frontend, `int` is assumed small (it is neither shared nor freed), and literals,
  scalars and globals are not counted. The evidence operations that open effects are `fip`
  externs. Paths that end in `unreachable` are not taken, and neither are those that reach
  `exceptional` (such as those on which an effect yields: the frontend checks a function
  before its monadic translation), whose calls do not count for recursion either.
-}
module Lidar.Passes.CheckFip( checkFip ) where

import qualified Data.Map as M
import qualified Data.Set as S
import Data.List( nub, intercalate )
import Data.Functor.Const( Const(..) )
import Data.Functor.Identity( Identity(..) )
import Control.Monad( unless, when )
import Lidar.Name
import Lidar.Syntax
import Lidar.Traversal( descendA, descendAll, descendE, descendV, destructAOf, destructVOf, dsAlts, dsScrut, canonical, globalsE, within )
import Lidar.Pretty( ppr )
import Lidar.Passes.Common( Way(..), recGroups, transferOf, trivialTy, underLevels )
import Lidar.Env( Env(..), envOf, M, ask, asks, gets, liftE, local, modify, runM, state )
import Lidar.Query( Gamma, bindAll, globType, inferVar, inferV, altTypes, unboxRuGamma, copyRuGamma, dropRuGamma, reuseBoxGamma, allocRuGamma, lockGamma, uniqueGamma )

-- The allocations of the most allocating path; whether there are allocations, calls to the
-- recursive group, and both in sequence; and the types of the values boxed for polymorphism.
data Cost = Cost{ cAlloc :: FipAlloc, cAllocs :: Bool, cSelf :: Bool, cLoop :: Bool, cBoxed :: S.Set String }

-- sequential composition
instance Semigroup Cost where
  Cost n a s l b <> Cost n' a' s' l' b'
    = Cost (n <> n') (a || a') (s || s') (l || l' || (a && s') || (a' && s)) (S.union b b')

instance Monoid Cost where
  mempty = Cost (AllocAtMost 0) False False False S.empty

-- alternative composition
alternatives :: [Cost] -> Cost
alternatives = foldr alt mempty
  where
    alt (Cost n a s l b) (Cost n' a' s' l' b') = Cost (max n n') (a || a') (s || s') (l || l') (S.union b b')

allocation :: Cost
allocation = mempty{ cAlloc = AllocAtMost 1, cAllocs = True }

-- the definition under check: its annotation, its recursive group, and its borrowed parameters
data Info = Info{ iFip :: Fip, iGroup :: S.Set Name, iBorrowed :: [Path] }

-- a join point in scope: its instance, parameters, body, and the environment of its
-- definition; or a recursive join point in its own body
data JoinPt = JoinPt Int [(Path,Mode,VType)] VExpr FEnv | Loop

-- `fFull`: the credits that are full besides those of a full type;
-- `fFailing`: the join points whose bodies fail
data FEnv = FEnv{ fInfo :: Info, fEnv :: Env, fGamma :: Gamma, fFull :: S.Set Path
                , fJoins :: M.Map Name JoinPt, fFailing :: S.Set Name }

-- `fsRuns`: the results of the join point bodies, for each instance and the fullness of its arguments
data FS = FS{ fsUniq :: Int, fsRuns :: M.Map (Int,[Bool]) (Cost,Bool), fsMsgs :: [String] }

type F a = M FEnv FS a

-- the messages for the definitions with a `fip`, `fbip` or `tail` annotation
checkFip :: Program -> [String]
checkFip prog
  = concat [checkDef d fip | d@DefFun{} <- progDefs prog, let fip = fipOf (progSigs prog) (defName d), not (isFipTop fip)]
  where
    groups = recGroups (globalsE . unexceptional) prog
    checkDef d fip
      = let info = Info fip (M.findWithDefault S.empty (defName d) groups) [x | (x,Borrowed,_) <- defArgs d]
            fenv = FEnv info (envOf prog) (M.fromList [(x,V t) | (x,_,t) <- defArgs d]) S.empty M.empty S.empty
            label msg = show (defName d) ++ ": " ++ show fip ++ " fun: " ++ msg
        in case runM (fipE (defBody d)) fenv (FS 0 M.empty []) of
             Right ((cost,_),st) -> map label (nub (fsMsgs st) ++ allocMsg fip cost)
             Left err -> [label ("internal: " ++ err)]

-- an expression without its exceptional paths, which are not checked
unexceptional :: VExpr -> VExpr
unexceptional expr
  = case expr of
      Exceptional _ -> Exceptional (Ret UnitV)
      _ -> runIdentity (descendAll (\_ e -> Identity (unexceptional e)) expr)

allocMsg :: Fip -> Cost -> [String]
allocMsg fip cost
  = ["function allocates " ++ prettyAlloc n ++ " but was declared as allocating " ++ prettyAlloc (fipAlloc fip) ++ boxed
    | n > fipAlloc fip]
  where
    n = if cLoop cost then AllocUnlimited else cAlloc cost
    boxed | S.null (cBoxed cost) = ""
          | otherwise = " (it boxes values for polymorphism as " ++ intercalate ", " (S.toList (cBoxed cost)) ++ ")"

prettyAlloc :: FipAlloc -> String
prettyAlloc a
  = case a of
      AllocAtMost 0  -> "nothing"
      AllocAtMost n  -> "at most " ++ show n
      AllocFinitely  -> "a finite amount"
      AllocUnlimited -> "unlimited"

mayAlloc, mayDealloc, mayRecurse :: Fip -> Bool
mayAlloc fip = fipAlloc fip == AllocUnlimited
mayDealloc fip
  = case fip of
      Fip _ -> False
      _     -> True
mayRecurse fip
  = case fip of
      Fip _    -> False
      Fbip _ t -> not t
      NoFip t  -> not t

-- `callable f g`: a function annotated with f may be called from one annotated with g
callable :: Fip -> Fip -> Bool
callable f g
  = case (f,g) of
      (Fip _, _)        -> True
      (Fbip _ _, Fbip _ _) -> True
      (_, NoFip _)      -> True
      _                 -> False

warn :: String -> F ()
warn msg = modify (\s -> s{ fsMsgs = fsMsgs s ++ [msg] })

-- report the message unless the annotation allows it
require :: (Fip -> Bool) -> String -> F ()
require may msg
  = do fip <- asks (iFip . fInfo)
       unless (may fip) (warn msg)

bind :: [(Path,Ty)] -> F a -> F a
bind bs = local (\fe -> fe{ fGamma = bindAll bs (fGamma fe) })

withFull :: [Path] -> F a -> F a
withFull rs = local (\fe -> fe{ fFull = S.union (S.fromList rs) (fFull fe) })

typeOfVar :: Path -> F Ty
typeOfVar x = asks fGamma >>= liftE . flip inferVar x

isFull :: Path -> F Bool
isFull r
  = do full <- asks fFull
       t <- typeOfVar r
       return (S.member r full || isFullType t)
  where
    isFullType (V (VReuse Full _ _)) = True
    isFullType _ = False

-- whether a value is a full credit
fullV :: VVal -> F Bool
fullV v
  = case v of
      Var r -> isFull r
      _     -> return False

-- values that need no reference counting, and `int`, which the frontend assumes to be small
untracked :: Ty -> F Bool
untracked t
  = do env <- asks fEnv
       return (trivialTy env t || isInt t)
  where
    isInt (A a) = isIntA a
    isInt (V (VPtr a)) = isIntA a
    isInt _ = False
    isIntA a = a == APrim PInt

-- `x` is an immediate value on this path: one of its binders that is all of it (`canonical`)
-- is of a trivial type
immediate :: Path -> F Bool
immediate x
  = do fe <- ask
       return (or [trivialTy (fEnv fe) t | (y,t) <- M.toList (fGamma fe), y `within` x, canonical y == canonical x])

isBorrowed :: Path -> F Bool
isBorrowed x = asks (any (x `within`) . iBorrowed . fInfo)

-- the cost of an expression, and whether the credit it returns (if any) is full
fipE :: VExpr -> F (Cost,Bool)
fipE expr
  | Just ds <- destructAOf expr
  = do t <- typeOfVar (dsScrut ds)
       destruct t ds
  | Just ds <- destructVOf expr
  = do fe <- ask
       t <- liftE (inferV (fEnv fe) (fGamma fe) (dsScrut ds))
       c <- fipV (dsScrut ds)
       (c',full) <- destruct (V t) ds
       return (c <> c',full)
  where
    destruct t ds
      = do env <- asks fEnv
           tss <- liftE (altTypes env t expr)
           alive <- alivePaths
           branches [bind (zip xs ts) (fipE e) | ((xs,e),ts) <- zip (dsAlts ds) tss, alive e]
fipE expr
  = case expr of
      Ret v -> (,) <$> fipV v <*> fullV v
      Let x t e1 e2
        -> do (c1,full) <- fipE e1
              (c2,full') <- bind [(x,V t)] (withFull [x | full] (fipE e2))
              return (c1 <> c2,full')
      Call f _ vs
        -> do cs <- mapM fipV vs
              c <- call f
              return (mconcat cs <> c,False)
      App f vs
        -> do cs <- mapM fipV vs
              b <- isBorrowed f
              unless b (require mayDealloc ("owned calls to functions require deallocation: " ++ show f))
              return (mconcat cs,False)
      CaseLit v alts def
        -> do c <- fipV v
              alive <- alivePaths
              (c',full) <- branches [fipE e | e <- map snd alts ++ [def], alive e]
              return (c <> c',full)
      Gen _ e -> fipE e
      CastEv _ _ e -> fipE e
      -- reading a global neither allocates nor frees
      LetGlob x g ts e
        -> do env <- asks fEnv
              t <- liftE (globType env g ts)
              bind [(x,V t)] (fipE e)
      Total k e -> bind [(k,V VWorld)] (fipE e)
      Drop x e
        -> do t <- typeOfVar x
              u <- untracked t
              i <- immediate x
              unless (u || i) (require mayDealloc ("dropping " ++ show x ++ " causes deallocation"))
              fipE e
      Free r e
        -> do full <- isFull r
              when full (require mayDealloc ("freeing the reuse credit " ++ show r ++ " causes deallocation"))
              fipE e
      -- a transfer moves the descendants it passes on (DropSpec puts the dups of a transfer
      -- into the shared branch), and takes those under an inner box (fused by FuseDrops) as its
      -- unique branch does, with another transfer after its drop
      Dup _ x e
        -> do g <- asks fGamma
              case transferOf g expr of
                Just (others,ways,z,_,ru,e')
                  -> do mapM_ dup (others ++ [y | (y,Covered) <- ways])
                        fipE (maybe (Drop z) (DropRu z) ru (underLevels ways e'))
                Nothing
                  -> do dup x
                        fipE e
      IsUnique x e1 _ -> local (\fe -> fe{ fGamma = uniqueGamma (fGamma fe) x }) (fipE e1)
      IfFull r e1 e2
        -> do full <- isFull r
              alive <- alivePaths
              if full then fipE e1 else branches ([withFull [r] (fipE e1) | alive e1] ++ [fipE e2 | alive e2])
      UnboxRu z e
        -> do g <- asks fGamma
              g' <- liftE (unboxRuGamma g z)
              local (\fe -> fe{ fGamma = g' }) (fipE e)
      -- only in the shared branch of `if-unique`, which is not taken
      CopyRu z r e
        -> do g <- asks fGamma
              g' <- liftE (copyRuGamma g z r)
              local (\fe -> fe{ fGamma = g' }) (fipE e)
      AllocRu z r e
        -> do g <- asks fGamma
              g' <- liftE (allocRuGamma g z r)
              local (\fe -> fe{ fGamma = g' }) (fipE e)
      -- the box is unique, so its block becomes a full credit
      DropRu x r e
        -> do g <- asks fGamma
              g' <- liftE (dropRuGamma g x r)
              local (\fe -> fe{ fGamma = g' }) (withFull [r] (fipE e))
      -- the box is unique, so its contents are moved out and its block becomes a full credit
      ReuseBox t r e
        -> do g <- asks fGamma
              g' <- liftE (reuseBoxGamma g t r)
              local (\fe -> fe{ fGamma = g' }) (withFull [r] (fipE e))
      Lock z e
        -> do fe <- ask
              g' <- liftE (lockGamma (fGamma fe) z)
              local (\fe' -> fe'{ fGamma = g' }) (fipE e)
      Join j _ ps e1 e2
        -> do i <- state (\s -> (fsUniq s, s{ fsUniq = fsUniq s + 1 }))
              failing <- asks fFailing
              let enter fe = fe{ fJoins = M.insert j (JoinPt i ps e1 fe) (fJoins fe)
                               , fFailing = if fails failing e1 then S.insert j failing else failing }
              local enter (fipE e2)
      -- the bodies are closed, and a jump to the group in a body is a loop (their parameters
      -- are those of the functions they were made from);
      -- each body runs from the jumps that enter it
      JoinRec _ ds e
        -> do is <- mapM (const (state (\s -> (fsUniq s, s{ fsUniq = fsUniq s + 1 })))) ds
              let body ps fe = fe{ fInfo = (fInfo fe){ iBorrowed = [x | (x,Borrowed,_) <- ps] ++ iBorrowed (fInfo fe) }
                                 , fJoins = M.fromList [(joinName d,Loop) | d <- ds], fFailing = S.empty }
                  enter fe = fe{ fJoins = M.union (M.fromList [(j,JoinPt i ps e1 (body ps fe)) | (i,JoinDef j _ ps e1) <- zip is ds]) (fJoins fe)
                               , fFailing = S.union (S.fromList [j | JoinDef j _ _ e1 <- ds, fails S.empty e1]) (fFailing fe) }
              local enter (fipE e)
      Jump j _ vs
        -> do cs <- mapM fipV vs
              (c,full) <- jump j vs
              return (mconcat cs <> c,full)
      Unreachable _ _ -> return (mempty,False)
      Exceptional _ -> return (mempty,False)
      -- the operations on contexts cost what their operands do, and memoization writes over the
      -- block of its cell: it neither allocates nor frees
      Append c d -> operands [c,d]
      Plug c v -> operands [c,v]
      CtxCopy c -> operands [c]
      Memoize _ _ _ w -> operands [w]
      _ -> fail ("unexpected expression: " ++ ppr expr)
  where
    dup x = do t <- typeOfVar x
               u <- untracked t
               b <- isBorrowed x
               unless (u || (b && isFun t))
                 (require mayAlloc ("the variable " ++ show x ++ " is duplicated (causing sharing and preventing reuse)"))
    operands vs = do cs <- mapM fipV vs
                     return (mconcat cs,False)
    isFun t = case t of
                V (VPtr a) -> isFunA a
                A a        -> isFunA a
                _          -> False
    isFunA a = case a of
                 AFun _ _      -> True
                 AForall _ b   -> isFunA b
                 _             -> False

-- the expressions that do not fail
alivePaths :: F (VExpr -> Bool)
alivePaths = asks (\fe -> not . fails (fFailing fe))

-- every path of an expression ends in `unreachable` or reaches `exceptional`, given the join
-- points whose bodies fail
fails :: S.Set Name -> VExpr -> Bool
fails failing expr
  = case expr of
      Unreachable _ _ -> True
      Exceptional _ -> True
      Jump j _ _ -> S.member j failing
      Let _ _ e1 e2 -> fails failing e1 || fails failing e2
      Join j _ _ e1 e2 -> fails (if fails failing e1 then S.insert j failing else failing) e2
      JoinRec _ ds e -> fails (S.union (S.fromList [j | JoinDef j _ _ e1 <- ds, fails S.empty e1]) failing) e
      _ -> let es = subexprs expr in not (null es) && all (fails failing) es

-- the subexpressions of an expression
subexprs :: VExpr -> [VExpr]
subexprs = getConst . descendE (const (Const [])) (const (Const [])) (\_ e -> Const [e])

branches :: [F (Cost,Bool)] -> F (Cost,Bool)
branches fs
  = do rs <- sequence fs
       return (alternatives (map fst rs),all snd rs)

-- the body of a join point for the arguments of a jump, once for each fullness of the arguments
jump :: Name -> [VVal] -> F (Cost,Bool)
jump j vs
  = do js <- asks fJoins
       pt <- maybe (fail ("unknown join point " ++ show j)) return (M.lookup j js)
       case pt of
         Loop -> return (mempty{ cSelf = True },False)
         JoinPt i ps body fe
           -> do fulls <- mapM fullV vs
                 runs <- gets fsRuns
                 case M.lookup (i,fulls) runs of
                   Just r -> return r
                   Nothing -> do let enter = fe{ fGamma = bindAll [(x,V t) | (x,_,t) <- ps] (fGamma fe)
                                               , fFull = S.union (S.fromList [x | ((x,_,_),True) <- zip ps fulls]) (fFull fe) }
                                 r <- local (const enter) (fipE body)
                                 modify (\s -> s{ fsRuns = M.insert (i,fulls) r (fsRuns s) })
                                 return r

call :: Name -> F Cost
call f
  = do info <- asks fInfo
       let self = S.member f (iGroup info)
       when self (require mayRecurse ("call to a (mutually) recursive function: " ++ show f))
       fip <- annotation f
       if callable fip (iFip info)
         then return (credits fip){ cSelf = self }
         else do warn ("calling a non-fip function: " ++ show f)
                 return mempty
  where
    credits fip = case fip of
                    Fip n    -> mempty{ cAlloc = n }
                    Fbip n _ -> mempty{ cAlloc = n }
                    NoFip _  -> mempty

fipV :: VVal -> F Cost
fipV v
  = case v of
      Ptr t a -> fipA (Just t) a
      Context b k -> bind [(nameHole,V (VPtr b))] (fipV k)
      _ -> mconcat <$> sequence (getConst (descendV (\a -> Const [fipA Nothing a]) (\w -> Const [fipV w]) v))

-- the cost of a boxed value, given the type of the pointer to it unless it is the payload of a
-- constructor
fipA :: Maybe AType -> AVal -> F Cost
fipA ptr val
  = case val of
      Box w -> (<> boxing) <$> fipV w
      BoxAt r w -> do c <- fipV w
                      full <- isFull r
                      return (if full then c else c <> boxing)
      Roll _ a -> fipA Nothing a
      InjA _ _ a -> fipA ptr a
      InjLazy _ _ a -> fipA ptr a
      OpenCon _ _ ws -> (<> allocation) . mconcat <$> mapM fipV ws
      Fun h -> do closure h
                  return mempty
      Lam ps _ e -> do require mayAlloc "allocating a lambda expression"
                       let enter fe = fe{ fGamma = bindAll [(x,V t) | (x,_,t) <- ps] (fGamma fe), fJoins = M.empty }
                       fst <$> local enter (fipE e)
      _ -> mconcat <$> sequence (getConst (descendA (const (Const [])) (\a -> Const [fipA Nothing a]) (\w -> Const [fipV w]) val))
  where
    boxing = maybe allocation (\a -> allocation{ cBoxed = S.singleton (ppr (A a)) }) ptr

-- a function passed as a static closure
closure :: Name -> F ()
closure h
  = do info <- asks fInfo
       fip <- annotation h
       unless (fipSubsumes (iFip info) fip)
         (warn ("the function " ++ show h ++ " is passed as a closure, but is " ++ annotated fip))
       unless (fipAlloc fip == AllocAtMost 0)
         (require mayAlloc ("the function " ++ show h ++ " is passed as a closure and may be called an unlimited number of times, but allocates"))
       when (S.member h (iGroup info))
         (require mayRecurse ("the (mutually) recursive function " ++ show h ++ " is passed as a closure"))
  where
    annotated fip = if isFipTop fip then "not annotated" else "annotated as " ++ show fip

annotation :: Name -> F Fip
annotation f = asks (\fe -> fipOf (envSigs (fEnv fe)) f)
