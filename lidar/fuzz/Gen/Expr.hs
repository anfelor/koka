-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------

{- The type-directed generator of programs in the input fragment (what elaboration emits).

  `genE ctx n W` generates an expression of type W with about n forms, `genVal` and `genAVal`
  the values of a type. Each form is an option that may not apply (a value of an abstract type
  needs a variable of that type); `tryOptions` picks among the options that do. The generator
  aims for well-typed programs, but `checkTypes` decides (see `Plan/FUZZ-PLAN.md`).

  Binders are fresh roots within a definition (`Paths` renames them), except for the binders of
  destructurings of variables that name a constructor or field: they carry the step of their
  form (`Traversal.injAStep`, `projStep`, `injVStep`), as elaboration gives them.
-}
module Gen.Expr( genProgram, genProgramWith ) where

import qualified Data.Map as M
import qualified Data.Set as S
import Control.Monad( replicateM, forM, mfilter )
import Control.Monad.State( StateT, evalStateT, get, put, gets, modify, lift )
import Data.List( sortOn )
import Test.QuickCheck hiding ( Fun )
import Lidar.Name
import Lidar.Syntax
import Lidar.Traversal( fvA )
import Lidar.Types( alphaEq, inst, forallA )
import Lidar.Env( Env(..), dataBody )
import Lidar.Passes.Common( trivialTy )
import Gen.Names
import Gen.Env

-- a variable in scope: its path, type, and the labels of the datatype that its sum comes from
data Bound = Bound Path Ty (Maybe [ConLabel])

data Ctx = Ctx{ cEnv :: GEnv
              , cVars :: [Bound]
              , cTVars :: [TVar]
              , cJoins :: [(Name,[VType])]    -- the join points that a jump may reach (in tail position)
              , cGlobs :: [Name]              -- the global values that `let glob` may read
              , cUniques :: [(Path,VType)]    -- the unique variables, used once as unique (`useUnique`)
              , cUnique :: Bool }             -- whether the result must be unique

-- the root stems bound so far in the definition, a counter for fresh names, and the unique
-- variables used so far (in any branch: a variable used in one branch is not used in the next)
data GS = GS{ gsUsed :: S.Set String, gsNext :: Int, gsConsumed :: S.Set Path }

type G = StateT GS Gen

g :: Gen a -> G a
g = lift

lidarEnv :: GEnv -> Env
lidarEnv env = Env (geTypes env) (geSigs env) (geExterns env)

scope :: Ctx -> TyScope
scope ctx = scopeOf (cEnv ctx) (cTVars ctx)

bind :: Path -> Ty -> Ctx -> Ctx
bind x t ctx = ctx{ cVars = Bound x t Nothing : cVars ctx }

bindL :: Path -> Ty -> Maybe [ConLabel] -> Ctx -> Ctx
bindL x t ls ctx = ctx{ cVars = Bound x t ls : cVars ctx }

noJoins :: Ctx -> Ctx
noJoins ctx = ctx{ cJoins = [] }

-- the context of a subexpression that is not in tail position, whose result is owned
nested :: Ctx -> Ctx
nested ctx = ctx{ cJoins = [], cUnique = False }

bindUnique :: Path -> VType -> Ctx -> Ctx
bindUnique x t ctx = ctx{ cUniques = (x,t) : cUniques ctx }

next :: G Int
next = do st <- get
          put st{ gsNext = gsNext st + 1 }
          return (gsNext st)

-- a fresh root name, from the pool if it is unused in the definition
freshName :: G Name
freshName
  = do s <- g (genStem stems)
       used <- gets gsUsed
       s' <- if S.member s used then (\i -> s ++ show i) <$> next else return s
       modify (\st -> st{ gsUsed = S.insert s' (gsUsed st) })
       q <- g (frequency [(8, return ""), (1, elements localQuals)])
       return (newLocallyQualified "" q s')

freshRoot :: G Path
freshRoot = root <$> freshName

-- a binder that carries the step of its destructuring
freshStep :: Step -> G Path
freshStep s = (\x -> Path x [s]) <$> freshName

freshTVar :: G TVar
freshTVar = (+ 500) <$> next

-- Pick among weighted options until one applies.
tryOptions :: [(Int, G (Maybe a))] -> G (Maybe a)
tryOptions opts
  = case [o | o@(w,_) <- opts, w > 0] of
      [] -> return Nothing
      live -> do i <- g (frequency [(w, return i) | (i,(w,_)) <- zip [0 :: Int ..] live])
                 r <- snd (live !! i)
                 case r of
                   Just _ -> return r
                   Nothing -> tryOptions (take i live ++ drop (i+1) live)

allJust :: [G (Maybe a)] -> G (Maybe [a])
allJust = fmap sequence . sequence

--------------------------------------------------------------------------
-- Programs
--------------------------------------------------------------------------

genProgram :: Gen Program
genProgram = genEnv >>= genProgramWith

genProgramWith :: GEnv -> Gen Program
genProgramWith env
  = sized $ \size ->
    do let fuel = 2 + size `div` 2
           sigOf n = geSigs env M.! n
           vals = [n | n <- geDefined env, SigVal{} <- [sigOf n]]
       defs <- forM (geDefined env) $ \n ->
                 evalStateT (genDef env (takeWhile (/= n) vals) fuel n (sigOf n)) (GS S.empty 0 S.empty)
       fhs <- foreignCode
       fes <- foreignCode
       fss <- foreignCode
       return Program{ progName = geModule env, progTypes = geTypes env, progSigs = geSigs env
                     , progExterns = geExterns env, progForeign = Foreign fhs fes fss, progDefs = defs }
  where
    foreignCode = frequency [(4, return []), (1, (:[]) <$> elements ["#include <x.h>", "static int x = \"a\\\"b\";\n", "\t\1234"])]

genDef :: GEnv -> [Name] -> Int -> Name -> Sig -> G Def
genDef env vals fuel n sig
  = case sig of
      SigFun tvs ps q r _
        -> do xs <- mapM (const freshRoot) ps
              let param (x,(m,t)) = if m == Unique then bindUnique x t else bind x (V t)
                  ctx = foldr param (ctx0 tvs [n' | n' <- M.keys (geSigs env), isVal n']) (zip xs ps)
              body <- genE ctx{ cUnique = q == Unique } fuel r
              inl <- g (frequency [(4, return InlineAuto), (1, return InlineAlways), (1, return InlineNever)])
              pa <- g (frequency [(4, return allPasses), (1, DefPasses <$> arbitrary <*> arbitrary)])
              return (DefFun n tvs [(x,m,t) | (x,(m,t)) <- zip xs ps] q r body inl pa)
      SigVal tvs t
        -> do body <- genE (ctx0 tvs vals) fuel t
              ini <- g (elements [AtLoad, OnDemand])
              return (DefVal n tvs ini t body)
      SigCon{} -> error "Gen.Expr.genDef: a constructor"
  where
    ctx0 tvs globs = Ctx env [] tvs [] globs [] False
    isVal n' = case geSigs env M.! n' of
                 SigVal{} -> True
                 _ -> False

--------------------------------------------------------------------------
-- Expressions
--------------------------------------------------------------------------

genE :: Ctx -> Int -> VType -> G VExpr
genE ctx n t
  = do r <- tryOptions (if n <= 0 then leaves else leaves ++ inner)
       maybe (unreachable ctx t) return r
  where
    unique = cUnique ctx
    leaves = [ (6, fmap Ret <$> genValAt (if unique then Unique else Owned) ctx (min n 3) t)
             , (if null (cJoins ctx) then 0 else 2, genJump ctx n t)
             , (1, genCall ctx 0 t) ]
    n1 = n `div` 3
    n2 = n - 1 - n1
    inner = [ (5, genLet ctx n1 n2 t)
            , (4, genCall ctx n2 t)
            , (2, genApp ctx n2 t)
            , (8, genDestructVar ctx (n-1) t)
            , (2, genDestructVal ctx (n-1) t)
            , (2, genJoin ctx n1 n2 t)
            , (if unique then 0 else 2, genGen ctx (n-1) t)
            , (1, Just . Exceptional <$> genE (noJoins ctx) (n-1) t)
            , (1, genLetGlob ctx (n-1) t)
            , (3, genCtxOp ctx n2 t)
            , (1, Just <$> unreachable ctx t) ]

unreachable :: Ctx -> VType -> G VExpr
unreachable _ t
  = do msg <- g (frequency [(3, return Nothing), (1, Just <$> elements ["impossible", "a \"quoted\"\n\tmessage", "\955 \1234", ""])])
       return (Unreachable msg t)

-- a type for a binder: of a variable in scope, the result, or a new one
genBinderType :: Ctx -> VType -> G VType
genBinderType ctx t
  = g (frequency ([ (4, genVType (scope ctx) True 1), (1, return t) ]
                  ++ [ (3, elements vs) | let vs = [v | Bound _ (V v) _ <- cVars ctx], not (null vs) ]
                  ++ [ (1, uncurry (VCtx MaybeEmpty) <$> elements cs) | let cs = geCtxs (cEnv ctx), not (null cs) ]))

genLet :: Ctx -> Int -> Int -> VType -> G (Maybe VExpr)
genLet ctx n1 n2 t
  = do u <- genBinderType ctx t
       unique <- g (frequency [(1, return True), (if isCtx u then 1 else 5, return False)])
       e1 <- genE (nested ctx){ cUnique = unique } n1 u
       x <- freshRoot
       Just . Let x u e1 <$> genE (bindAt unique x u ctx) n2 t

isCtx :: VType -> Bool
isCtx t = case t of
            VCtx{} -> True
            _ -> False

-- a let binder, unique if its expression has a unique result
bindAt :: Bool -> Path -> VType -> Ctx -> Ctx
bindAt unique x u = if unique then bindUnique x u else bind x (V u)

-- bind the result of e at type u (unique if e has a unique result), or return it if u is the
-- result type and e has a unique result where one is needed
bindResult :: Ctx -> Int -> VType -> Bool -> VType -> VExpr -> G VExpr
bindResult ctx n t unique u e
  = do tail' <- g (frequency [(3, return True), (1, return False)])
       if tail' && alphaEq t u && (unique || not (cUnique ctx))
         then return e
         else do x <- freshRoot
                 Let x u e <$> genE (bindAt unique x u ctx) n t

genCall :: Ctx -> Int -> VType -> G (Maybe VExpr)
genCall ctx n t
  = case [(f,tvs,ps,q,r) | (f,SigFun tvs ps q r _) <- M.toList (geSigs (cEnv ctx))] of
      [] -> return Nothing
      fs -> do (f,tvs,ps,q,r) <- g (elements fs)
               tys <- g (mapM (genTyArg (scope ctx)) tvs)
               margs <- allJust [genValAt m ctx (argFuel n) (inst tvs tys p) | (m,p) <- ps]
               let u = inst tvs tys r
                   unique = q == Unique
               case margs of
                 Just args | n > 0 -> Just <$> bindResult ctx n t unique u (Call f tys args)
                           | alphaEq t u && (unique || not (cUnique ctx)) -> return (Just (Call f tys args))
                 _ -> return Nothing

genApp :: Ctx -> Int -> VType -> G (Maybe VExpr)
genApp ctx n t
  = case [(x,ps,r) | Bound x (A (AFun ps r)) _ <- cVars ctx] of
      [] -> return Nothing
      cs -> do (x,ps,r) <- g (elements cs)
               margs <- allJust [genVal ctx (argFuel n) p | (_,p) <- ps]
               case margs of
                 Just args -> Just <$> bindResult ctx n t False r (App x args)
                 Nothing -> return Nothing

genJump :: Ctx -> Int -> VType -> G (Maybe VExpr)
genJump ctx n _
  = case cJoins ctx of
      [] -> return Nothing
      js -> do (j,ps) <- g (elements js)
               fmap (Jump j []) <$> allJust [genVal ctx (argFuel n) p | p <- ps]

-- The fuel of arguments: a lambda among them has a body of less fuel than the expression.
argFuel :: Int -> Int
argFuel n = max 0 (min 2 n)

genJoin :: Ctx -> Int -> Int -> VType -> G (Maybe VExpr)
genJoin ctx n1 n2 t
  = do j <- freshName
       k <- g (choose (0,2))
       ps <- replicateM k (genBinderType ctx t)
       xs <- replicateM k freshRoot
       e1 <- genE (foldr (\(x,p) -> bind x (V p)) ctx (zip xs ps)) n1 t
       e2 <- genE ctx{ cJoins = (j,ps) : cJoins ctx } n2 t
       return (Just (Join j [] [(x,Owned,p) | (x,p) <- zip xs ps] e1 e2))

genGen :: Ctx -> Int -> VType -> G (Maybe VExpr)
genGen ctx n t
  = case t of
      VPtr (AForall tvs a) -> do tvs' <- mapM (const freshTVar) tvs
                                 let a' = inst tvs (map AVar tvs') a
                                 Just . Gen tvs' <$> genE (nested ctx){ cTVars = tvs' ++ cTVars ctx } n (VPtr a')
      _ -> return Nothing

-- Operations on the contexts in scope: plugging the hole of a unique one (whose result is
-- owned), appending a context to a unique one, and copying one. The first operand is a
-- variable, as `Annotate` cannot restore the omitted annotation of a context value there.
genCtxOp :: Ctx -> Int -> VType -> G (Maybe VExpr)
genCtxOp ctx n t
  = tryOptions [(2, plug), (2, append), (1, copy)]
  where
    types = geTypes (cEnv ctx)
    plug = takeUnique ctx isCtx >>= \mx -> case mx of
             Just (x, VCtx _ a b) -> do mv <- genVal ctx (argFuel n) (VPtr b)
                                        traverse (bindResult ctx n t False (VPtr a) . Plug (Var x)) mv
             _ -> return Nothing
    append = takeUnique ctx isCtx >>= \mx -> case mx of
               Just (x, VCtx _ a b) -> do c <- g (elements (b : holeTypes types 3 b))
                                          md <- genValAt Unique ctx (argFuel n) (VCtx MaybeEmpty b c)
                                          traverse (bindResult ctx n t True (VCtx MaybeEmpty a c) . Append (Var x)) md
               _ -> return Nothing
    copy = case [(x,u) | Bound x (V u@VCtx{}) _ <- cVars ctx] of
             [] -> return Nothing
             xs -> do (x,u) <- g (elements xs)
                      Just <$> bindResult ctx n t True u (CtxCopy (Var x))

genLetGlob :: Ctx -> Int -> VType -> G (Maybe VExpr)
genLetGlob ctx n t
  = case cGlobs ctx of
      [] -> return Nothing
      xs -> do y <- g (elements xs)
               case geSigs (cEnv ctx) M.! y of
                 SigVal tvs u -> do tys <- g (mapM (genTyArg (scope ctx)) tvs)
                                    x <- freshRoot
                                    let u' = inst tvs tys u
                                    Just . LetGlob x y tys <$> genE (bind x (V u') ctx) n t
                 _ -> return Nothing

--------------------------------------------------------------------------
-- Destructuring
--------------------------------------------------------------------------

-- destructure a variable in scope
genDestructVar :: Ctx -> Int -> VType -> G (Maybe VExpr)
genDestructVar ctx n t
  = case cVars ctx of
      [] -> return Nothing
      vs -> tryOptions [(weight i b, destruct ctx n t b) | (i,b) <- zip [0 :: Int ..] vs]
  where
    -- recent variables first, and boxed ones, which only a destructuring can use
    weight i (Bound _ ty _) = (if i < 2 then 3 else 1) * (case ty of { A _ -> 4; V _ -> 1 })

-- destructure a value of a new type
genDestructVal :: Ctx -> Int -> VType -> G (Maybe VExpr)
genDestructVal ctx n t
  = do u <- g (genVType (scope ctx) True 2)
       mv <- genVal ctx 2 u
       untyped <- g (frequency [(3, return False), (1, return True)])
       case mv of
         Just v | untyped || typed v -> destructV ctx n t Nothing v u
         _ -> return Nothing

-- Whether the type of a value follows from it (`Annotate.synthV`): the printer omits the
-- annotations of injections, packs and `null`, so a scrutinee or an operand of `up` with them
-- has no type in the printed program.
typed :: VVal -> Bool
typed v
  = case v of
      Var _ -> True
      UnitV -> True
      Lit _ -> True
      Tuple vs -> all typed vs
      Ptr _ a -> typedA a
      TyApp w _ -> typed w
      Some w -> typed w
      Up _ -> True
      _ -> False
  where
    typedA a = case a of
                 Fun _ -> True
                 UnitA -> True
                 Constant _ -> True
                 Box w -> typed w
                 Scalar w -> typed w
                 Lam{} -> True
                 OpenCon{} -> True
                 _ -> False

destruct :: Ctx -> Int -> VType -> Bound -> G (Maybe VExpr)
destruct ctx n t (Bound z ty ls)
  = case ty of
      V u -> destructV ctx n t (Just z) (Var z) u
      A a -> destructA ctx n t z ls a

-- binders: with the step of their form if the scrutinee is a variable
binder :: Maybe Path -> Step -> G Path
binder z s = maybe freshRoot (const (freshStep s)) z

destructV :: Ctx -> Int -> VType -> Maybe Path -> VVal -> VType -> G (Maybe VExpr)
destructV ctx n t z v u
  = case u of
      VProd fs -> do i <- g (choose (0, length fs - 1))
                     let (f,ti) = fs !! i
                     x <- binder z (SField i f)
                     Just . Proj v i x <$> genE (bind x (V ti) ctx) n t
      VSum ts -> do alts <- forM (zip [0..] ts) $ \(i,(c,ti)) ->
                              do x <- binder z (SInjV i c)
                                 e <- genE (bind x (V ti) ctx) (share (length ts)) t
                                 return (i,x,e)
                    Just . CaseV v <$> g (shuffle alts)
      VPtr a -> do rare <- g (frequency [(1, return True), (5, return False)])
                   tryOptions [ (if usable a then 4 else 0, deref a)
                              , (if a == AAny || rare then 1 else 0, cast) ]
      VRaw r -> do k <- g (choose (0,3))
                   ls <- g (sortOn show . dedup <$> replicateM k (genLit r))
                   alts <- forM [l | Just l <- ls] $ \l -> (,) l <$> genE ctx (share (k+1)) t
                   Just . CaseLit v alts <$> genE ctx (share (k+1)) t
      VExists bs b -> do tvs <- mapM (const freshTVar) bs
                         x <- freshRoot
                         let b' = inst bs (map AVar tvs) b
                         Just . Unpack v tvs x <$> genE (bind x (V b') ctx){ cTVars = tvs ++ cTVars ctx } n t
      VOrNull b -> do x <- freshRoot
                      e1 <- genE ctx (share 2) t
                      e2 <- genE (bind x (V b) ctx) (share 2) t
                      return (Just (IsNull v e1 (x,e2)))
      _ -> return Nothing
  where
    deref a = do x <- freshRoot
                 Just . Deref v x <$> genE (bind x (A a) ctx) n t
    -- unchecked: any pointer type
    cast = do b <- g (genAType (scope ctx) 1)
              x <- freshRoot
              Just . LetCast v b x <$> genE (bind x (V (VPtr b)) ctx) n t
    -- a boxed operand that a destructuring or an application can use
    usable a = case a of
                 ABox _ -> True
                 AScalar _ -> True
                 ASum _ -> True
                 AFun _ _ -> True
                 ACon tn _ -> either (const False) (const True) (dataBody (lidarEnv (cEnv ctx)) a)
                              || not (null (openCons (cEnv ctx) tn))
                 _ -> False
    share k = n `div` k
    dedup = foldr (\l ls -> if any (sameLit l) ls then ls else l : ls) []
    sameLit a b = show a == show b

destructA :: Ctx -> Int -> VType -> Path -> Maybe [ConLabel] -> AType -> G (Maybe VExpr)
destructA ctx n t z ls a
  = case a of
      ABox u -> do x <- freshRoot
                   Just . Unbox z x <$> genE (bind x (V u) ctx) n t
      AScalar r -> do x <- freshRoot
                      Just . Unscalar z x <$> genE (bind x (V (VRaw r)) ctx) n t
      ACon tn _ | Right b <- dataBody (lidarEnv (cEnv ctx)) a
        -> do x <- freshRoot
              let labels = tdefLabels <$> M.lookup tn (geTypes (cEnv ctx))
              Just . Unroll z x <$> genE (bindL x (A b) labels ctx) n t
      ASum ts -> g (frequency [(3, return True), (if length ts > 1 then 1 else 0, return False)]) >>= \isCase ->
                 if isCase then caseA ts else splitA ts
      ACon tn tys | cs@(_:_) <- openCons (cEnv ctx) tn -> caseOpen tys cs
      _ -> return Nothing
  where
    conOf i = case ls of
                Just labels | i < length labels -> Con (lblCon (labels !! i))
                _ -> tagCon i
    caseA ts = do k <- g (choose (if length ts > 1 then 1 else length ts, length ts))
                  chosen <- take k <$> g (shuffle ts)
                  let rest = [(i,ti) | (i,ti) <- ts, i `notElem` map fst chosen]
                      m = n `div` (k + 1)
                  alts <- forM chosen $ \(i,ti) ->
                            do x <- freshStep (SInjA i (conOf i))
                               e <- genE (bind x (A ti) ctx) m t
                               return (i,x,e)
                  def <- if null rest then return Nothing
                         else do d <- freshRoot
                                 Just . (,) d <$> genE (bindL d (A (ASum rest)) ls ctx) m t
                  return (Just (CaseA z alts def))
    -- some of the constructors (at least one, so that it prints as a `case` of an open type),
    -- and the default
    caseOpen tys cs = do k <- g (choose (1, length cs))
                         chosen <- take k <$> g (shuffle cs)
                         let m = n `div` (k + 1)
                         alts <- forM chosen $ \(c,tvs,fs) ->
                                   do xs <- mapM (const freshRoot) fs
                                      let ctx' = foldr (\(x,f) -> bind x (V (inst tvs tys f))) ctx (zip xs fs)
                                      (,,) c xs <$> genE ctx' m t
                         Just . CaseOpen z alts <$> genE ctx m t
    splitA ts = do k <- g (elements (map fst (drop 1 ts)))
                   let (l,r) = span ((< k) . fst) ts
                   x <- freshRoot
                   y <- freshRoot
                   e1 <- genE (bindL x (A (ASum l)) ls ctx) (n `div` 2) t
                   e2 <- genE (bindL y (A (ASum r)) ls ctx) (n `div` 2) t
                   return (Just (SplitA z k (x,e1) (y,e2)))

--------------------------------------------------------------------------
-- Values
--------------------------------------------------------------------------

-- a literal of a raw type (`float32` has none)
genLit :: Raw -> Gen (Maybe Lit)
genLit r
  = case r of
      RInt it -> let (lo,hi) = intRange it
                 in Just . LitInt it <$> oneof [elements [lo, hi, 0, max (-1) lo], choose (lo,hi)]
      RChar -> Just . LitChar <$> oneof [elements "a\n\t\\'\"\0\DEL\1234\128512", arbitrary]
      RFloat64 -> Just . LitFloat <$> oneof [elements [0, -0.0, 1/0, -1/0, 0/0, 1.5e-300, 1e22, 0.1], arbitrary]
      RFloat32 -> return Nothing

genString :: Gen String
genString = oneof [elements ["", "abc", "a\"b\\c\n", "\0\1\DEL", "\955\128512", "\1234\&5", "\SOH"], arbitrary]

genVal :: Ctx -> Int -> VType -> G (Maybe VVal)
genVal = genValAt Owned

-- A value at a mode: owned (or borrowed, as variables and generated values of other types are
-- structural), or unique. A unique value is made of unique variables (`useUnique`), variables
-- of trivial types, and structural values (`CheckLinear.uniqueV`).
genValAt :: Mode -> Ctx -> Int -> VType -> G (Maybe VVal)
genValAt m ctx n t
  = tryOptions ((3, var) : [(3, useUnique ctx t) | unique] ++ structural)
  where
    unique = m == Unique
    var = case [Var x | Bound x (V u) _ <- cVars ctx, alphaEq t u, not unique || trivialTy (lidarEnv (cEnv ctx)) (V u)] of
            [] -> return Nothing
            vs -> Just <$> g (elements vs)
    deeper = n > 0
    structural
      = case t of
          VUnit -> [(1, return (Just UnitV))]
          VRaw r -> [(1, fmap Lit <$> g (genLit r))]
          VPtr (APrim PInt) -> [(1, Just . Lit . LitSmallInt <$> g (choose (-(2^(29::Int)), 2^(29::Int) - 1)))]
                               ++ [(1, Just . intLit <$> g (elements [2^(29::Int), -(2^(29::Int)) - 1, 2^(100::Int)])) | not unique]
          VPtr (APrim PString) -> [(1, Just . stringLit <$> g genString) | not unique]
          VPtr AAny -> [(2, do a <- g (genAType (scope ctx) 1)
                               mv <- genValAt m ctx n (VPtr a)
                               return (Up <$> mfilter typed mv))]
          VPtr a -> [(2, fmap (\v -> Ptr (annot a v) v) <$> genAVal ctx (n-1) a) | not unique, deeper || cheap a]
          VSum ts -> [(1, tryOptions [(1, fmap (Inj i t) <$> genValAt m ctx (n-1) ti) | (i,(_,ti)) <- zip [0..] ts]) | deeper]
          VProd fs -> [(1, fmap Tuple <$> allJust [genValAt m ctx (n-1) ti | (_,ti) <- fs]) | deeper]
          VExists bs b -> [(1, do tys <- g (replicateM (length bs) (genAType (scope ctx) 1))
                                  fmap (Pack t tys) <$> genValAt m ctx (n-1) (inst bs tys b)) | deeper]
          VOrNull b -> [(1, return (Just (Null b))), (2, fmap Some <$> genValAt m ctx n b)]
          VCtx f a b -> [(2, genContext ctx n f a b)]
          _ -> []
    -- a function as its signature, an alpha-equivalent type (as `Annotate` gives it)
    annot a v = case v of
                  Fun f | SigFun tvs ps _ r _ <- geSigs (cEnv ctx) M.! f -> forallA tvs (AFun ps r)
                  _ -> a
    cheap a = case a of
                AFun _ _ -> True
                AForall _ _ -> True
                AUnit -> True
                _ -> False

-- A fresh context `ctx K` of type `ctx⟨A,B⟩`, empty only if it may be (`Query.isCtxValue`).
genContext :: Ctx -> Int -> Fill -> AType -> AType -> G (Maybe VVal)
genContext ctx n f a b
  = tryOptions ([(1, return (Just (Context b Hole))) | f == MaybeEmpty, alphaEq a b]
                ++ [(3, fmap (Context b) <$> path n a)])
  where
    types = geTypes (cEnv ctx)
    has a' = any (alphaEq b) (holeTypes types 3 a')
    -- `ptr C`: a block of type A' whose fields lead to the hole
    path k a' = if has a' then fmap (Ptr a') <$> block k a' else return Nothing
    block k a'
      = case a' of
          ABox v -> fmap Box <$> field k v
          ASum ts -> tryOptions [(1, fmap (InjA i a') <$> block k ti) | (i,ti) <- ts, has ti]
          ACon _ _ | Right body <- dataBody (lidarEnv (cEnv ctx)) a' -> fmap (Roll a') <$> block k body
          _ -> return Nothing
    field k v
      = case v of
          VPtr a' -> tryOptions ([(3, return (Just Hole)) | alphaEq a' b] ++ [(1, path (k-1) a') | k > 0])
          VProd fs -> do let here = [i | (i,(_,t)) <- zip [0..] fs, holed t]
                         if null here then return Nothing else
                           do i <- g (elements here)
                              allJust [if j == i then field k t else genVal ctx (argFuel k) t | (j,(_,t)) <- zip [0 :: Int ..] fs]
                                >>= return . fmap Tuple
          _ -> return Nothing
    holed t = case t of
                VPtr a' -> alphaEq a' b || has a'
                VProd fs -> any (holed . snd) fs
                _ -> False

-- a unique variable of a type, which is then used up
useUnique :: Ctx -> VType -> G (Maybe VVal)
useUnique ctx t = fmap (Var . fst) <$> takeUnique ctx (alphaEq t)

-- a unique variable whose type satisfies a predicate, which is then used up
takeUnique :: Ctx -> (VType -> Bool) -> G (Maybe (Path,VType))
takeUnique ctx p
  = do used <- gets gsConsumed
       case [(x,u) | (x,u) <- cUniques ctx, p u, not (S.member x used)] of
         [] -> return Nothing
         xs -> do (x,u) <- g (elements xs)
                  modify (\st -> st{ gsConsumed = S.insert x (gsConsumed st) })
                  return (Just (x,u))

genAVal :: Ctx -> Int -> AType -> G (Maybe AVal)
genAVal ctx n a
  = case a of
      AUnit -> return (Just UnitA)
      ABox u -> fmap Box <$> genVal ctx n u
      AScalar r -> fmap Scalar <$> genVal ctx n (VRaw r)
      ASum ts -> tryOptions [(1, fmap (InjA i a) <$> genAVal ctx (n-1) ti) | (i,ti) <- ts]
      ACon _ _ | Right b <- dataBody (lidarEnv (cEnv ctx)) a -> fmap (Roll a) <$> genAVal ctx n b
      ACon tn tys | cs@(_:_) <- openCons (cEnv ctx) tn
        -> tryOptions [(1, fmap (OpenCon c tys) <$> allJust [genVal ctx (n-1) (inst tvs tys f) | f <- fs]) | (c,tvs,fs) <- cs]
      APrim PInt -> return (Just (Constant (ConstInt (2^(64::Int)))))
      APrim PString -> Just . Constant . ConstString <$> g genString
      AFun ps r -> tryOptions ((1, funs) : [(2, lam ps r) | n >= 0])
      AForall _ _ -> funs
      _ -> return Nothing
  where
    funs = case [Fun f | (f, SigFun tvs ps _ r _) <- M.toList (geSigs (cEnv ctx))
                       , all ((== Owned) . fst) ps, alphaEq a (forallA tvs (AFun ps r))] of
             [] -> return Nothing
             fs -> Just <$> g (elements fs)
    lam ps r = do xs <- mapM (const freshRoot) ps
                  used <- gets gsConsumed
                  -- A lambda owns its captures. Capturing an available unique
                  -- variable therefore consumes its uniqueness in the outer scope.
                  let available = [(x,t) | (x,t) <- cUniques ctx, S.notMember x used]
                      owned = zip xs (map snd ps) ++ available
                      ctx' = foldr (\(x,t) -> bind x (V t)) (nested ctx){ cUniques = [] } owned
                  e <- genE ctx' (n `div` 2) r
                  let closure = Lam [(x,m,p) | (x,(m,p)) <- zip xs ps] r e
                      captured = S.intersection (S.fromList (map fst available)) (fvA closure)
                  modify (\st -> st{ gsConsumed = S.union captured (gsConsumed st) })
                  return (Just closure)
