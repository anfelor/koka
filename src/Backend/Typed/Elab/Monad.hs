-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
{-# LANGUAGE GeneralizedNewtypeDeriving #-}

module Backend.Typed.Elab.Monad( Env(..), St(..), E
                              , runE, failE, tr, env, withLocals, withTypedLocals, withFields, withTVars, withHole
                              , withResult, result
                              , rootOf, fresh, freshName, recordSig, note, vt
                              , currentToken, setToken, takeToken, takeTokenIf, tokenIn, funBody, regionAllowed, region, branch
                              ) where

import Control.Monad.Reader
import Control.Monad.State
import qualified Data.Map as M
import qualified Data.Set as S
import Data.Maybe( isJust, isNothing )
import Common.Name
import Type.Type( Type )
import Kind.Newtypes
import Lidar.Build( K )
import Lidar.Syntax
import Backend.Typed.LidarName( toLidar )
import Lidar.Types( withToken )
import Backend.Typed.Elab.TypeInfo

-- `envHoles`: the variables bound to the parts of a constructor context under construction:
-- a value that contains the hole, or (`Nothing`) the address of the hole. They are not bound
-- in the IR; their uses become parts of a `ctx` value.
-- `envResult`: the type at which an expression in tail position is elaborated (`withResult`).
-- `envBinders`: the types of the binders of locals, whose uses may have other effects, and
-- which may be `V?` where the Koka type is `V` (a result that may be the dummy of a yield).
-- `envSigs`: the signatures of the globals, by their Koka names.
-- `envTypes`: the datatypes of the program and its imports.
-- `envExterns`: the externals in scope. `envTrusted`: whether a `V?` is used as a `V` without a
-- test for null (`Coerce.extractNull`).
data Env = Env{ envNT :: Newtypes, envTypes :: TypeDefs, envLocals :: S.Set Name, envTVars :: S.Set TVar, envSigs :: M.Map Name Sig
              , envHoles :: M.Map Name (Maybe VVal)
              , envFields :: M.Map Name (K,VVal), envResult :: VType, envBinders :: M.Map Name VType
              , envExterns :: S.Set Name, envTrusted :: Bool }

-- `stToken`: the current effect token, if the expression is token-threaded (see "The effect
-- token" in `Syntax`). Elaboration follows the order of evaluation: a call takes the token,
-- and a binder of the result of a call sets the next one.
-- `stOuter`: whether a token is in scope that the expression does not thread, as in a `let`
-- whose expression takes none (`bindExpr`).
-- `stSigs`: the signatures of the globals used so far, by their Koka names.
data St = St{ stUniq :: Int, stSigs :: M.Map Name Sig, stNotes :: [String], stToken :: Maybe Path, stOuter :: Bool }

-- Elaboration owns its environment, state and failure independently of IR passes.
newtype E a = E (ReaderT Env (StateT St (Either String)) a)
            deriving (Functor, Applicative, Monad, MonadReader Env, MonadState St)

instance MonadFail E where
  fail msg = E (lift (lift (Left msg)))

runE :: E a -> Env -> St -> Either String (a,St)
runE (E m) e st = runStateT (runReaderT m e) st

failE :: String -> E a
failE = fail

tr :: Tr a -> E a
tr = either failE return

env :: E Env
env = ask

withLocals :: [Name] -> E a -> E a
withLocals xs = local (\e -> e{ envLocals = foldr S.insert (envLocals e) xs
                                           , envFields = foldr M.delete (envFields e) xs, envBinders = foldr M.delete (envBinders e) xs })

-- locals with the types of their binders
withTypedLocals :: [(Name,VType)] -> E a -> E a
withTypedLocals xs m = withLocals (map fst xs) (local (\e -> e{ envBinders = M.union (M.fromList xs) (envBinders e) }) m)

-- Pattern-field getters are emitted at each use, rather than eagerly at the
-- match. Paths subsequently reuses already established canonical components.
-- A field with a type is bound at that type, and coerced at each use, like a typed local.
withFields :: [(Name,(K,VVal),Maybe VType)] -> E a -> E a
withFields fs action = withLocals [x | (x,_,_) <- fs]
  (local (\e -> e{ envFields = M.union (M.fromList [(x,g) | (x,g,_) <- fs]) (envFields e)
                 , envBinders = M.union (M.fromList [(x,t) | (x,_,Just t) <- fs])
                                        (M.withoutKeys (envBinders e) (S.fromList [x | (x,_,_) <- fs])) }) action)

withHole :: Name -> Maybe VVal -> E a -> E a
withHole x v = local (\e -> e{ envHoles = M.insert x v (envHoles e) })

-- the result type of the expressions in tail position
withResult :: VType -> E a -> E a
withResult t = local (\e -> e{ envResult = t })

result :: E VType
result = asks envResult

withTVars :: [TVar] -> E a -> E a
withTVars tvs = local (\e -> e{ envTVars = foldr S.insert (envTVars e) tvs })

freshName :: String -> E Name
freshName s = state (\st -> (newHiddenName (s ++ show (stUniq st)), st{ stUniq = stUniq st + 1 }))

-- the IR variable of a Koka local
rootOf :: Name -> Path
rootOf = root . toLidar

fresh :: String -> E Path
fresh s = rootOf <$> freshName s

recordSig :: Name -> Sig -> E ()
recordSig name sig = modify (\st -> st{ stSigs = M.insertWith (\_ old -> old) name sig (stSigs st) })

note :: String -> E ()
note msg = modify (\st -> st{ stNotes = stNotes st ++ [msg] })

vt :: Type -> E VType
vt tp = do e <- env
           tr (elabType (envNT e) tp)

currentToken :: E (Maybe Path)
currentToken = gets stToken

setToken :: Maybe Path -> E ()
setToken k = modify (\st -> st{ stToken = k })

-- The current token, which the caller consumes. Code without a token takes one only inside a
-- `[total]` region (`region`).
takeToken :: E (K,VVal)
takeToken
  = do mk <- currentToken
       case mk of
         Just k -> do setToken Nothing
                      return (id, Var k)
         Nothing -> failE "a token is needed in code without one"

-- the token argument of a call, if the callee takes one (`takeToken`)
takeTokenIf :: Bool -> E (K,[VVal])
takeTokenIf False = return (id,[])
takeTokenIf True = do (k,v) <- takeToken
                      return (k,[v])

-- an elaboration with the current token `k`, after which the token is what it was before;
-- without one, the current token stays in scope (`stOuter`)
tokenIn :: Maybe Path -> E a -> E a
tokenIn k m = do st <- get
                 scoped k (stOuter st || (isNothing k && isJust (stToken st))) m

-- the body of a function, whose token is `k`: no other token is in scope
funBody :: Maybe Path -> E a -> E a
funBody k = scoped k False

scoped :: Maybe Path -> Bool -> E a -> E a
scoped k outer m = do st0 <- get
                      put st0{ stToken = k, stOuter = outer }
                      x <- m
                      modify (\st -> st{ stToken = stToken st0, stOuter = stOuter st0 })
                      return x

-- whether the expression may be a `[total]` region: no token is in scope
regionAllowed :: E Bool
regionAllowed = gets (\st -> isNothing (stToken st) && not (stOuter st))

-- An expression at the type `result` that takes a token: in code without one, it is a
-- `[total]` region, whose body has a token and its result type with a token.
region :: E VExpr -> E VExpr
region m
  = do mk <- currentToken
       case mk of
         Just _ -> m
         Nothing -> do k <- fresh "k"
                       r <- result
                       Total k <$> tokenIn (Just k) (withResult (withToken r) m)

-- a branch, which starts with the current token, as do the other branches
branch :: E a -> E a
branch m = do k <- currentToken
              tokenIn k m
