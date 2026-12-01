-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- Koka-to-IR type translation and constructor metadata.
module Backend.Typed.Elab.TypeInfo( Tr
                                  , elabType, elabFunType, elabScheme, needsToken
                                  , isValueInfo, elabArgs, elabInstArgs
                                  , conIndex, conFieldTypes, conFieldNames, schemeFieldTypes, conCount, conShape, conExists
                                  , isLazyInfo, lazyIndirectIndex
                                  , dataInfoOf, valueBody, valueDecl, kType, primType
                                  , tvarStar
                                  ) where

import qualified Data.Map as M
import Data.List( elemIndex, findIndex )
import Data.Maybe( isJust )
import Common.Name
import Common.NamePrim
import Common.Syntax( dataDefIsValue )
import Kind.Kind( Kind, kindStar, hasKindStarResult, isKindStar, extractKindFun )
import Kind.Newtypes
import Type.Type
import qualified Type.TypeVar as TV
import Common.NamePrim( nameTpDiv )
import Core.Core( isMonEffect )
import Lidar.Syntax
import Backend.Typed.LidarName( toLidar )
import qualified Lidar.Name as L
import Lidar.Types
import Lidar.Elab.Representation
import Lidar.Layout( CT(CBox,CUnit), layout, blockSize )

type Tr a = Either String a

tvarStar :: TypeVar -> Bool
tvarStar tv = hasKindStarResult (typevarKind tv)

tvarId :: TypeVar -> TVar
tvarId = typevarId

-- The calling convention of function types. Effects are erased, so a function type inside a
-- type argument (`list<(int) -> int>`) is `Uniform`: it takes the token and may return null
-- whatever its effect, as it equals the instance of an effect-polymorphic one
-- (`list<(a) -> e a>` at `e := total`). Elsewhere it is `Direct`, chosen by its effect.
data Conv = Direct | Uniform
          deriving Eq

elabType :: Newtypes -> Type -> Tr VType
elabType = elabTypeC Direct

elabTypeC :: Conv -> Newtypes -> Type -> Tr VType
elabTypeC c nt tp
  = case tp of
      TSyn _ _ t     -> elabTypeC c nt t
      TVar tv | tvarStar tv -> Right (varV (tvarId tv))
      TFun _ _ _     -> VPtr <$> elabFunTypeC c nt tp
      TForall tvs rho | not (any tvarStar tvs) -> elabTypeC c nt rho
      TForall tvs rho -> do t <- elabTypeC c nt rho
                            case t of
                              _ | not (any (`elem` map tvarId tvs) (ftv t)) -> Right t
                              VPtr a -> Right (VPtr (forallA (map tvarId (filter tvarStar tvs)) a))
                              _ -> Left ("quantification over a non-pointer type: " ++ show t)
      TCon tc        -> elabCon nt (typeconName tc) []
      TApp (TCon tc) args -> elabCon nt (typeconName tc) args
      TApp (TSyn _ _ t) args -> elabType nt (TApp t args)
      TApp (TVar tv) args | tvarStar tv -> VPtr . AApp (tvarId tv) <$> elabArgsK nt (fst (extractKindFun (typevarKind tv))) args
      _              -> Left ("unsupported type: " ++ show tp)

-- an argument of a higher kind: a type constructor, possibly partially applied
elabHigher :: Newtypes -> Type -> Tr AType
elabHigher nt tp
  = case tp of
      TSyn _ _ t     -> elabHigher nt t
      TVar tv | tvarStar tv -> Right (AVar (tvarId tv))
      TCon tc        -> elabConHigher nt (typeconName tc) []
      TApp (TCon tc) args -> elabConHigher nt (typeconName tc) args
      TApp (TSyn _ _ t) args -> elabHigher nt (TApp t args)
      TApp (TVar tv) args | tvarStar tv -> AApp (tvarId tv) <$> elabArgsK nt (fst (extractKindFun (typevarKind tv))) args
      _              -> Left ("unsupported type constructor: " ++ show tp)

-- The result of a function whose calls may yield, as Koka's monadic translation decides
-- (`Core.isMonType`), may be the dummy of a yield (`W?`). A function whose effect is more than
-- `div` (`needsToken`, which every effect that may yield needs) takes the effect token as its
-- last parameter and returns it as the last field of its result (`Types.withToken`).
-- Inside a type argument, every function type takes the token and may return null (`Conv`).
elabFunType :: Newtypes -> Type -> Tr AType
elabFunType = elabFunTypeC Direct

elabFunTypeC :: Conv -> Newtypes -> Type -> Tr AType
elabFunTypeC c nt tp
  = case tp of
      TSyn _ _ t      -> elabFunTypeC c nt t
      TForall tvs rho -> forallA (map tvarId (filter tvarStar tvs)) <$> elabFunTypeC c nt rho
      TFun pars eff res -> let token = c == Uniform || needsToken eff
                               mayNull = c == Uniform || isMonEffect eff
                           in AFun <$> ((++ [(Owned,VToken) | token]) <$> mapM (\(_,t) -> (,) Owned <$> elabTypeC c nt t) pars)
                                   <*> ((if token then withToken else id) . (if mayNull then orNull else id) <$> elabTypeC c nt res)
      _ -> do t <- elabTypeC c nt tp
              case t of
                VPtr a -> Right a
                _      -> Left ("quantification over a non-pointer type: " ++ show t)

-- Whether a function with the effect `eff` takes the effect token: its effect is open, or has
-- a label other than `div`.
needsToken :: Effect -> Bool
needsToken eff
  = let (ls,tl) = extractEffectExtend eff
    in not (isEffectEmpty tl) || not (all isDiv ls)
  where
    isDiv l = case expandSyn l of
                TCon tc -> typeConName tc == nameTpDiv
                _ -> False

elabScheme :: Newtypes -> Type -> Tr ([TVar],VType)
elabScheme nt tp
  = case tp of
      TSyn _ _ t      -> elabScheme nt t
      TForall tvs rho -> (,) (map tvarId (filter tvarStar tvs)) <$> elabType nt rho
      _               -> (,) [] <$> elabType nt tp

dataInfoOf :: Newtypes -> Name -> Tr DataInfo
dataInfoOf nt name
  = maybe (Left ("unknown datatype: " ++ show name)) Right (newtypesLookupAny name nt)

elabCon :: Newtypes -> Name -> [Type] -> Tr VType
elabCon nt name [a,b] | name == nameTpCCtxx
  = VCtx MaybeEmpty <$> elabArg nt kindStar a <*> elabArg nt kindStar b
elabCon _ name [] | name == nameTpAny
  = Right (VPtr AAny)
elabCon _ name [] | Just p <- primType name
  = Right (VPtr (APrim p))
elabCon nt name args
  = do info  <- dataInfoOf nt name
       vargs <- elabArgs nt (dataInfoParams info) args
       if isValueInfo info then valueBody nt info vargs
                           else Right (VPtr (ACon (toLidar name) vargs))

-- the datatypes that are builtin IR types
primType :: Name -> Maybe Prim
primType name
  | name == nameTpInt    = Just PInt
  | name == nameTpString = Just PString
  | otherwise            = Nothing

-- a partially applied value type is a type lambda over the boxed representation of its body
elabConHigher :: Newtypes -> Name -> [Type] -> Tr AType
elabConHigher nt name args
  = do info  <- dataInfoOf nt name
       vargs <- elabArgs nt (dataInfoParams info) args
       let rest = drop (length vargs) (map tvarId (filter tvarStar (dataInfoParams info)))
       if not (isValueInfo info) then Right (ACon (toLidar name) vargs)
       else ALam rest . rep <$> valueBody nt info (vargs ++ map AVar rest)

elabArgs :: Newtypes -> [TypeVar] -> [Type] -> Tr [AType]
elabArgs nt tvs args = elabArgsK nt (map typevarKind tvs) args

elabArgsK :: Newtypes -> [Kind] -> [Type] -> Tr [AType]
elabArgsK nt kinds args = sequence [elabArg nt k arg | (k,arg) <- zip kinds args, hasKindStarResult k]

elabArg :: Newtypes -> Kind -> Type -> Tr AType
elabArg nt k arg
  | isKindStar k = rep <$> elabTypeC Uniform nt arg
  | otherwise    = elabHigher nt arg

-- The arguments of a type application of a value of type `forall tvs. body`. A type variable
-- that no type argument in `body` contains is instantiated at the `Direct` convention, as its
-- instance only replaces it outside type arguments: `id<(int) -> int>` takes the function as it is.
elabInstArgs :: Newtypes -> [TypeVar] -> Type -> [Type] -> Tr [AType]
elabInstArgs nt tvs body args
  = sequence [inst tv arg | (tv,arg) <- zip tvs args, hasKindStarResult (typevarKind tv)]
  where
    nested = inArgs body
    inst tv arg
      | isKindStar (typevarKind tv) && tv `notElem` nested = rep <$> elabType nt arg
      | otherwise = elabArg nt (typevarKind tv) arg

-- the type variables that occur in type arguments of a type
inArgs :: Type -> [TypeVar]
inArgs tp
  = case tp of
      TSyn _ _ t        -> inArgs t
      TForall _ t       -> inArgs t
      TFun pars _ res   -> concatMap (inArgs . snd) pars ++ inArgs res
      TApp t args       -> inArgs t ++ concatMap (TV.tvsList . TV.ftv) args
      _                 -> []

isValueInfo :: DataInfo -> Bool
isValueInfo info = dataDefIsValue (dataInfoDef info) || dataInfoName info == nameTpUnit

valueBody :: Newtypes -> DataInfo -> [AType] -> Tr VType
valueBody nt info vargs
  = case dataInfoConstrs info of
      []    -> VRaw <$> rawType (dataInfoName info)
      [con] -> conValueFields nt vargs con
      cons  -> VSum <$> mapM (\con -> (,) (Con (toLidar (conInfoName con))) <$> conValueFields nt vargs con) cons

-- Koka's C type of a Koka type (as `Backend.C.FromCore` declares externals)
kType :: Type -> KType
kType tp
  = case tp of
      TForall _ t    -> kType t
      TFun _ _ _    -> KFun
      TApp t _      -> kType t
      TVar _        -> KBox
      TSyn _ _ t    -> kType t
      TCon tc       -> KCon (toLidar (typeConName tc))

-- the value datatype that a Koka type names, if any (`lblDecls`)
valueDecl :: Newtypes -> Type -> Maybe L.Name
valueDecl nt tp
  = case tp of
      TSyn _ _ t -> valueDecl nt t
      TApp t _   -> valueDecl nt t
      TCon tc | Just info <- newtypesLookupAny (typeconName tc) nt, isValueInfo info -> Just (toLidar (typeconName tc))
      _          -> Nothing

-- the primitive value types, which have no constructors; a `marker` is an `int32` (as in Koka)
rawType :: Name -> Tr Raw
rawType n
  | n == nameTpChar    = Right RChar
  | n == nameTpSSizeT  = Right (RInt (IntType Signed WSize))
  | n == nameTpIntPtrT = Right (RInt (IntType Signed WPtr))
  | n == nameTpFloat   = Right RFloat64
  | n == nameTpFloat32 = Right RFloat32
  | n == nameTpFloat16 = Right RFloat32
  | n == nameTpInt64   = Right (RInt (IntType Signed W64))
  | n == nameTpInt32 || n == nameTpMarker = Right (RInt (IntType Signed W32))
  | n == nameTpInt16   = Right (RInt (IntType Signed W16))
  | n == nameTpInt8    = Right (RInt (IntType Signed W8))
  | n == nameTpByte    = Right (RInt (IntType Unsigned W8))
  | otherwise          = Left ("unknown raw type " ++ show n)

conValueFields :: Newtypes -> [AType] -> ConInfo -> Tr VType
conValueFields nt vargs con = existsV (conExists con) <$> conFields nt vargs con

existsV :: [TVar] -> VType -> VType
existsV [] t  = t
existsV tvs t = VExists tvs t

conFields :: Newtypes -> [AType] -> ConInfo -> Tr VType
conFields nt vargs con = prodFields . zip (conFieldNames con) <$> conFieldTypes nt vargs con

-- The fields of a constructor. A thunk is padded after its fields if its block would be
-- smaller than that of an indirection `Box(τ*)`, so that `[memoize]` can write one over it.
-- A unit payload needs an 8-byte padding field; other small payloads need only a
-- 4-byte char. `Build.padFields` supplies zero values for these fields.
conFieldTypes :: Newtypes -> [AType] -> ConInfo -> Tr [VType]
conFieldTypes nt vargs con = pad <$> schemeFieldTypes nt vargs (conInfoType con)
  where
    pad fs | conInfoIsLazy con && not (null fs) && blockSize ct < blockSize CBox
           = fs ++ [case ct of { CUnit -> vtFloat; _ -> vtChar }]
           | otherwise = fs
      where ct = layout (prodV fs)

-- the names of the fields of a constructor in the source, followed by that of its padding (as
-- `conFieldTypes`)
conFieldNames :: ConInfo -> [Field]
conFieldNames con
  = [if nameIsNil n then posField i else Field (toLidar n) | (i,(n,_)) <- zip [0..] (conInfoParams con)] ++ [Field (L.newName "padding")]

schemeFieldTypes :: Newtypes -> [AType] -> Type -> Tr [VType]
schemeFieldTypes nt vargs scheme
  = do let (_,fields,params,_) = conScheme scheme
           sub = M.fromList (zip (map tvarId params) vargs)
       map (subst sub) <$> mapM (elabType nt) fields

conScheme :: Type -> ([TypeVar],[Type],[TypeVar],[TypeVar])
conScheme scheme
  = let (tvs,rho)    = splitScheme scheme
        (fields,res) = case rho of
                         TFun ps _ r -> (map snd ps, r)
                         r           -> ([], r)
        params       = [tv | TVar tv <- resultArgs res, tvarStar tv]
        exists       = [tv | tv <- tvs, tvarStar tv, not (tvarId tv `elem` map tvarId params)]
    in (tvs,fields,params,exists)

splitScheme :: Type -> ([TypeVar],Type)
splitScheme tp
  = case tp of
      TForall tvs t -> (tvs,expandSyn t)
      TSyn _ _ t    -> splitScheme t
      _             -> ([],expandSyn tp)

resultArgs :: Type -> [Type]
resultArgs tp
  = case expandSyn tp of
      TApp _ args -> args
      _           -> []

conExists :: ConInfo -> [TVar]
conExists con = let (_,_,_,exists) = conScheme (conInfoType con) in map tvarId exists

conShape :: Newtypes -> [AType] -> ConInfo -> Tr AType
conShape nt vargs con
  | null (conInfoParams con) = Right AUnit
  | otherwise = ABox <$> conValueFields nt vargs con

-- a lazy datatype has an indirection among its constructors
isLazyInfo :: DataInfo -> Bool
isLazyInfo = isJust . lazyIndirectIndex

-- the index of the indirection of a lazy datatype
lazyIndirectIndex :: DataInfo -> Maybe Int
lazyIndirectIndex info = findIndex (isLazyIndirectConName . conInfoName) (dataInfoConstrs info)

conCount :: DataInfo -> Int
conCount = length . dataInfoConstrs

conIndex :: DataInfo -> Name -> Tr Int
conIndex info cname
  = maybe (Left ("unknown constructor: " ++ show cname)) Right
          (elemIndex cname (map conInfoName (dataInfoConstrs info)))
