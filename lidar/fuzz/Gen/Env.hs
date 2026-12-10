-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------

{- The global environment of a generated program: its datatypes, signatures and externals.

  Datatypes and signatures are generated before the definitions, so that definitions can call
  each other (also mutually recursively) and datatypes can refer to each other. Types contain no
  credits, cells, tokens or lazy sums (see `Plan/FUZZ-PLAN.md`), and no `?` inside a heap
  block. Context types `ctx⟨A,B⟩` come from a pool of closed types, in which B is mostly the
  type of a field that a context of A can have its hole in (`holeTypes`).

  The IR has no kinds: the generator keeps them apart by number. The type parameters of
  signatures from 50 on are higher-kinded (`higherKinded`), of kind `* -> *`: a type applies
  them (`a⟨B⟩`), and a call instantiates them with a type lambda, a partially applied datatype
  or another such variable (`genTyArg`).
-}
module Gen.Env( GEnv(..), TyScope(..), genEnv, genVType, genAType, genTyArg, genRaw, scopeOf, refTypes, holeTypes
              , openCons ) where

import qualified Data.Map as M
import Control.Monad( replicateM, forM )
import Test.QuickCheck
import Lidar.Name
import Lidar.Syntax
import Lidar.Layout( layout, checkLayout )
import Lidar.Types( alphaEq )
import Lidar.Env( Env(..), dataBody )
import Gen.Names

-- the environment: the module, its datatypes and signatures, and the names that get a
-- definition, in order (the others are externals)
data GEnv = GEnv{ geModule :: Name, geTypes :: TypeDefs, geSigs :: Sigs, geExterns :: Externs, geDefined :: [Name]
                , geCtxs :: [(AType,AType)] }

-- the named types (with their arity), the type variables that a type may mention, and the
-- pool of context types
data TyScope = TyScope{ tsCons :: [(Name,Int)], tsVars :: [TVar], tsCtxs :: [(AType,AType)] }

scopeOf :: GEnv -> [TVar] -> TyScope
scopeOf env tvs = TyScope [(tdefName d, length (tdefParams d)) | d <- M.elems (geTypes env), isNamed d] tvs (geCtxs env)
  where
    -- a value datatype is inlined at its uses
    isNamed d = case tdefBody d of
                  BodyValue _ -> False
                  _ -> True

-- the reference datatypes with a body
refTypes :: GEnv -> [TypeDef]
refTypes env = [d | d@TypeDef{ tdefBody = BodyRef _ } <- M.elems (geTypes env)]

-- the constructors of an open datatype, with their type parameters and fields
openCons :: GEnv -> Name -> [(Name,[TVar],[VType])]
openCons env n = [(c,tvs,fs) | (c, SigCon tvs fs n') <- M.toList (geSigs env), n' == n]

-- the higher-kinded type variables, of kind `* -> *`
higherKinded :: TVar -> Bool
higherKinded v = 50 <= v && v < 100

genRaw :: Gen Raw
genRaw = elements allRaws

-- A boxed type, for type arguments and pointers. Its boxes contain no `?`.
genAType :: TyScope -> Int -> Gen AType
genAType sc d
  = frequency ([ (3, return (APrim PInt)), (1, return (APrim PString)), (1, return AUnit)
               , (1, AScalar <$> genRaw), (1, return AAny) ]
               ++ [ (4, AVar <$> elements vs) | let vs = filter (not . higherKinded) (tsVars sc), not (null vs) ]
               ++ [ (2, (\h b -> AApp h [b]) <$> elements hs <*> genAType sc (d-1))
                  | d > 0, let hs = filter higherKinded (tsVars sc), not (null hs) ]
               ++ [ (4, do (n,k) <- elements (tsCons sc); ACon n <$> replicateM k (genAType sc (d-1))) | d > 0, not (null (tsCons sc)) ]
               ++ [ (2, ABox <$> genVType sc False (d-1)) | d > 0 ]
               ++ [ (1, genFun sc (d-1)) | d > 0 ])

-- A type argument for a type variable: of its kind. One of kind `* -> *` is a type lambda, a
-- datatype applied to all but its last argument, or a variable of that kind.
genTyArg :: TyScope -> TVar -> Gen AType
genTyArg sc v
  | higherKinded v
  = frequency ([ (3, ALam [lam] <$> genAType sc{ tsVars = lam : tsVars sc } 1) ]
               ++ [ (2, do (n,k) <- elements cs; ACon n <$> replicateM (k-1) (genAType sc 0)) | not (null cs) ]
               ++ [ (1, AVar <$> elements hs) | not (null hs) ])
  | otherwise = genAType sc 1
  where
    lam = 3000
    cs = [c | c@(_,k) <- tsCons sc, k > 0]
    hs = filter higherKinded (tsVars sc)

-- the type of a closure: its parameters are owned
genFun :: TyScope -> Int -> Gen AType
genFun sc d
  = do n <- choose (0,2)
       ps <- replicateM n (genVType sc True d)
       r <- genVType sc True d
       return (AFun [(Owned,p) | p <- ps] r)

-- whether a type has a layout (`checkLayout`): a product cannot hold scanned words after raw
-- ones, such as a box after a value sum with raw fields
validLayout :: VType -> Bool
validLayout t = null (checkLayout (layout t))

-- An unboxed type with a valid layout; `?` only at the top if `nullable`.
genVType :: TyScope -> Bool -> Int -> Gen VType
genVType sc nullable d
  = do t <- (`suchThat` validLayout) $ frequency ([ (4, VRaw <$> genRaw), (5, VPtr <$> genAType sc d), (1, return VUnit) ]
                       ++ [ (2, genProd) | d > 0 ]
                       ++ [ (2, genSum) | d > 0 ]
                       ++ [ (1, genExists) | d > 0 ]
                       ++ [ (1, genPoly) | d > 0 ]
                       ++ [ (1, (\(a,b) -> VCtx MaybeEmpty a b) <$> elements (tsCtxs sc)) | d > 0, not (null (tsCtxs sc)) ])
       frequency [(5, return t), (if nullable then 1 else 0, return (VOrNull t))]
  where
    genProd = do n <- choose (1,3)
                 ts <- replicateM n (genVType sc False (d-1))
                 fs <- labels n posField Field
                 return (VProd (zip fs ts))
    genSum = do n <- choose (1,3)
                ts <- replicateM n (frequency [(2, return VUnit), (3, genVType sc False (d-1))])
                cs <- labels n tagCon Con
                return (VSum (zip cs ts))
    genExists = do let b = 1000 + d
                   t <- genVType sc{ tsVars = b : tsVars sc } False (d-1)
                   return (VExists [b] t)
    -- a pointer to a polymorphic function, as Koka passes polymorphic functions
    genPoly = do let b = 2000 + d
                 f <- genFun sc{ tsVars = b : tsVars sc } (d-1)
                 return (VPtr (AForall [b] f))
    -- the labels of the components of a sum or product: mostly by position, as in elaboration
    labels n def mk = oneof [ return (map def [0 .. n-1])
                            , map (mk . newName) <$> distinctStems n labelStems ]

genEnv :: Gen GEnv
genEnv
  = do m <- elements moduleNames
       let global s = newQualified m s
       nRef <- choose (0,4)
       nAbs <- choose (0,1)
       nVal <- choose (0,1)
       nOpen <- choose (0,1)
       tstems <- distinctStems (nRef + nAbs + nVal + nOpen) stems
       let (refNames, rest) = splitAt nRef (map global tstems)
           (absNames, rest2) = splitAt nAbs rest
           (valNames, openNames) = splitAt nVal rest2
       refArities <- replicateM nRef (frequency [(3, return 0), (3, return 1), (1, return 2)])
       openArities <- replicateM nOpen (frequency [(2, return 0), (1, return 1)])
       let cons0 = zip refNames refArities ++ [(n,0) | n <- absNames] ++ zip openNames openArities
       -- the constructors of a module have distinct names: three for each datatype
       cpool <- chunks <$> distinctStems (3 * (nRef + nVal + nOpen)) labelStems
       refs <- forM (zip3 refNames refArities cpool) $ \(n,k,cs) -> genRefType (TyScope cons0 [0 .. k-1] []) n k cs
       vals <- mapM (\(n,cs) -> genValueType (TyScope cons0 [] []) n cs) (zip valNames (drop nRef cpool))
       opens <- forM (zip3 openNames openArities (drop (nRef + nVal) cpool)) $ \(n,k,cs) ->
                  genOpenCons (TyScope cons0 [0 .. k-1] []) m n k cs
       let abstracts = [TypeDef n [] BodyAbstract [] | n <- absNames]
           openDefs = [TypeDef n [0 .. k-1] BodyOpen [] | (n,k) <- zip openNames openArities]
           types = M.fromList [(tdefName d, d) | d <- refs ++ abstracts ++ vals ++ openDefs]
       ctxs <- genCtxTypes types (TyScope cons0 [] []) [(tdefName d, length (tdefParams d)) | d <- refs]
       let env0 = GEnv (newModuleName m) types M.empty M.empty [] ctxs
       nFun <- choose (1,5)
       nGlob <- choose (0,2)
       nExt <- choose (0,2)
       -- open constructors are signatures too
       let conStems = concat (take nOpen (drop (nRef + nVal) cpool))
       gstems <- distinctStems (nFun + nGlob + nExt) (filter (`notElem` conStems) stems)
       let (funNames, rest') = splitAt nFun (map global gstems)
           (globNames, extNames) = splitAt nGlob rest'
       funSigs <- mapM (const (genFunSig env0)) (funNames ++ extNames)
       globSigs <- mapM (const (genValSig env0)) globNames
       externs <- fmap concat $ forM (zip extNames (drop nFun funSigs)) $ \(n,s) ->
                    frequency [(1, return []), (1, (\x -> [(n,x)]) <$> genExtern m s)]
       return env0{ geSigs = M.fromList (zip (funNames ++ extNames) funSigs ++ zip globNames globSigs ++ concat opens)
                  , geExterns = M.fromList externs
                  , geDefined = funNames ++ globNames }
  where
    chunks xs = case xs of
                  [] -> []
                  _ -> take 3 xs : chunks (drop 3 xs)

-- `data T⟨ā⟩ := ⊕ᵢ Aᵢ`, with a label for each alternative, from the given constructor names
genRefType :: TyScope -> Name -> Int -> [String] -> Gen TypeDef
genRefType sc n k cnames
  = do nAlts <- frequency [(1, return 1), (4, return 2), (2, return 3)]
       let cstems = take nAlts cnames
       alts <- forM cstems $ \c -> do (t,fs) <- genAlt
                                      ds <- mapM (const genDecl) fs
                                      return (t, ConLabel (conName c) fs ds)
       let body = case alts of
                    [(t,_)] -> t
                    _ -> ASum (zip [0..] (map fst alts))
       return (TypeDef n [0 .. k-1] (BodyRef body) (map snd alts))
  where
    conName c = newLocallyQualified (nameModule n) "" c
    genAlt = (`suchThat` (\(a,_) -> case a of { ABox t -> validLayout t; _ -> True })) $ frequency [ (1, return (AUnit, []))
                       , (4, do nf <- frequency [(1, return 0), (3, return 1), (3, return 2), (1, return 3)]
                                fs <- map (Field . newName) <$> distinctStems nf labelStems
                                exists <- frequency [(6, return False), (1, return True)]
                                let b = 100
                                    sc' = if exists then sc{ tsVars = b : tsVars sc } else sc
                                ts <- replicateM nf (genVType sc' False 2)
                                let contents = case (fs,ts) of
                                                 ([],[]) -> VUnit
                                                 ([_],[t]) -> t
                                                 _ -> VProd (zip fs ts)
                                return (ABox (if exists then VExists [b] contents else contents), fs)) ]
    genDecl = frequency [(4, return Nothing), (1, Just . newQualified (nameModule n) <$> genStem stems)]

-- the constructors `C : ∀ā. V̄ -> T⟨ā⟩` of an open datatype T, from the given names (possibly
-- none, as in a module that only declares the type)
genOpenCons :: TyScope -> String -> Name -> Int -> [String] -> Gen [(Name,Sig)]
genOpenCons sc m n k cnames
  = do nCons <- choose (0,2)
       forM (take nCons cnames) $ \c ->
         do nf <- frequency [(1, return 0), (3, return 1), (2, return 2)]
            fs <- replicateM nf (genVType sc False 1)
            return (newQualified m c, SigCon [0 .. k-1] fs n)

-- `data T value := ...`, which only C generation reads
genValueType :: TyScope -> Name -> [String] -> Gen TypeDef
genValueType sc n cnames
  = (`suchThat` (\d -> case tdefBody d of { BodyValue t -> validLayout t; _ -> True })) $ oneof [ (\r -> TypeDef n [] (BodyValue (VRaw r)) []) <$> genRaw
          , do nCons <- choose (1,3)
               let cstems = take nCons cnames
               alts <- forM cstems $ \c -> do nf <- choose (0,2)
                                              fs <- map (Field . newName) <$> distinctStems nf labelStems
                                              ts <- replicateM nf (genVType sc False 1)
                                              let t = case ts of
                                                        [] -> VUnit
                                                        [t1] -> t1
                                                        _ -> VProd (zip fs ts)
                                              return (t, ConLabel (newQualified (nameModule n) c) fs (map (const Nothing) fs))
               let body = case alts of
                            [(t,_)] -> t
                            _ -> VSum [(Con (lblCon l), t) | (t,l) <- alts]
               return (TypeDef n [] (BodyValue body) (map snd alts)) ]

genFunSig :: GEnv -> Gen Sig
genFunSig env
  = do tvs <- genSigTVars (frequency [(4, return 0), (2, return 1), (1, return 2)])
       let sc = scopeOf env tvs
       n <- choose (0,3)
       ps <- replicateM n ((,) <$> frequency [(4, return Owned), (1, return Borrowed)] <*> genVType sc True 2)
       r <- genVType sc True 2
       fip <- frequency [ (6, return (NoFip False)), (1, return (NoFip True))
                        , (1, Fip <$> genAlloc), (1, Fbip <$> genAlloc <*> arbitrary) ]
       return (SigFun tvs ps Owned r fip)
  where
    -- no unique parameters or results: the input check does not check them (only `Owned` and
    -- `Borrowed` signatures are supported in input programs)
    genAlloc = frequency [(3, return (AllocAtMost 0)), (1, AllocAtMost <$> choose (1,3)), (1, return AllocFinitely)]

genValSig :: GEnv -> Gen Sig
genValSig env
  = do tvs <- genSigTVars (frequency [(3, return 0), (1, return 1)])
       SigVal tvs <$> genVType (scopeOf env tvs) True 2

-- the type parameters of a signature: of kind `*`, then sometimes one of kind `* -> *`
genSigTVars :: Gen Int -> Gen [TVar]
genSigTVars count
  = do k <- count
       h <- frequency [(5, return 0), (1, return 1)]
       return ([0 .. k-1] ++ take h [50 ..])

-- the C metadata of an external
genExtern :: String -> Sig -> Gen Extern
genExtern m sig
  = do let n = case sig of
                 SigFun _ ps _ _ _ -> length ps
                 _ -> 0
       xs <- distinctStems n stems
       ks <- replicateM (n + 1) ktype
       fmt <- elements ["kk_f(#1)", "#1 + #2", "\"quoted\\n\"", "", "kk_\1234(#1, kk_context())"]
       return (Extern fmt (zip (map newName xs) (init ks)) (last ks))
  where
    ktype = oneof [return KBox, return KFun, KCon . newQualified m <$> genStem stems]

-- The pool of context types `ctx⟨A,B⟩`: for some closed types A (instances of the reference
-- datatypes and others), B is A itself (the empty context) or the type of a field that the
-- hole of a context of A can be in.
genCtxTypes :: TypeDefs -> TyScope -> [(Name,Int)] -> Gen [(AType,AType)]
genCtxTypes types sc refs
  = do insts <- forM refs $ \(n,k) -> ACon n <$> replicateM k (genAType sc 1)
       others <- replicateM 2 (genAType sc 2)
       let pairs = concat [(a,a) : [(a,b) | b <- holeTypes types 3 a] | a <- insts ++ others]
       k <- choose (0,4)
       take k <$> shuffle pairs

-- The types B of the fields in which a one-hole value of type A* can have its hole, through at
-- most d pointers (`Query.isCtxValue`): fields of boxes, through sums, datatypes and products.
holeTypes :: TypeDefs -> Int -> AType -> [AType]
holeTypes types d a
  | d <= 0 = []
  | otherwise
  = case a of
      ABox v -> fields v
      ASum ts -> nubAlpha (concatMap (holeTypes types d . snd) ts)
      ACon _ _ | Right b <- dataBody (Env types M.empty M.empty) a -> holeTypes types d b
      _ -> []
  where
    fields v = case v of
                 VPtr b -> nubAlpha (b : holeTypes types (d-1) b)
                 VProd fs -> nubAlpha (concatMap (fields . snd) fs)
                 _ -> []
    nubAlpha = foldr (\x xs -> if any (alphaEq x) xs then xs else x : xs) []
