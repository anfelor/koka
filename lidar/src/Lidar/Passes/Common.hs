-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- Construction and rewriting helpers used only by typed IR passes.
module Lidar.Passes.Common where

import qualified Data.Map as M
import qualified Data.Set as S
import Data.Functor.Const( Const(..) )
import Data.Functor.Identity( Identity(..) )
import Data.List( nub, partition, sortOn )
import Data.Graph( flattenSCC, stronglyConnComp )
import Data.Maybe( listToMaybe, fromMaybe )
import Control.Monad( foldM, guard )
import Control.Monad.State( runState, state )
import Lidar.Syntax
import Lidar.Types( Sub, Types(..), inst, allTVars, mapReuseContents, traverseReuseContents, withToken )
import Lidar.Traversal
import Lidar.Env( Env(..), M, dataBody, boxContents, reuseSize, ask, local )
import Lidar.Query( Gamma, bindAll, inferVar, inferAVar, inferV, globType, altTypes, lamGamma, tokenTy, uniqueGamma, unboxRuGamma, copyRuGamma, dropRuGamma, reuseBoxGamma, allocRuGamma, lockGamma )
import Lidar.Pretty( ppr )
import Lidar.Name( Name, newHiddenName )

-- the recursive group of each definition: its strongly connected component in the graph of
-- the globals that the bodies of definitions refer to (`globalsE`, or fewer)
recGroups :: (VExpr -> S.Set Name) -> Program -> M.Map Name (S.Set Name)
recGroups globals prog
  = M.fromList [ (f,group) | scc <- stronglyConnComp [(d,defName d,S.toList (globals (defBody d))) | d <- progDefs prog]
                           , let group = S.fromList (map defName (flattenSCC scc)), f <- S.toList group ]

-- the modes of the parameters of a call with n arguments
paramModes :: Env -> Name -> Int -> [Mode]
paramModes env f n
  = case M.lookup f (envSigs env) of
      Just (SigFun _ ps _ _ _) -> map fst ps ++ replicate (n - length ps) Owned
      _ -> replicate n Owned

-- the mode of the result of a call
resultMode :: Env -> Name -> Mode
resultMode env f
  = case M.lookup f (envSigs env) of
      Just (SigFun _ _ q _ _) -> q
      _ -> Owned

-- values of these types need no references, also through named types
trivialTy :: Env -> Ty -> Bool
trivialTy env = isTrivialWith (either (const Nothing) Just . dataBody env)

-- A variable holds no references if its type is trivial, or if it is an alias (`keepsPtr`) of
-- a variable whose type is: a `[let-cast]` of a trivial pointer may have a type that is not.
trivialVarIn :: Env -> Gamma -> Path -> Bool
trivialVarIn env g x
  = any (maybe False (trivialTy env) . (`M.lookup` g)) (x : [p | p <- prefixes x, all keepsPtr (stepsFrom p x)])

-- the steps that keep the pointer of a boxed value (the binder is an alias)
keepsPtr :: Step -> Bool
keepsPtr s
  = case s of
      SDeref -> True
      SCast -> True
      SRoll -> True
      SInjA _ _ -> True
      SRest{} -> True
      SLo{} -> True
      SHi{} -> True
      SWhnf -> True
      SDelay -> True
      _ -> False

-- values of these types need no reference counting, where `unroll` gives the body of a
-- named type if it is known (a type with a single constructor without fields, for example)
isTrivialWith :: (AType -> Maybe AType) -> Ty -> Bool
isTrivialWith unroll t
  = case t of
      V v -> trivialV v
      A a -> trivialA a
  where
    trivialV v = case v of
                   VRaw _       -> True
                   VUnit        -> True
                   VProd fs     -> all (trivialV . snd) fs
                   VSum ts      -> all (trivialV . snd) ts
                   VExists _ b  -> trivialV b
                   VPtr a       -> trivialA a
                   VReuse _ _ _   -> False
                   VCtx _ _ _   -> False
                   VCell _ _    -> False
                   VOrNull b    -> trivialV b
                   VWorld       -> False
    trivialA a = case a of
                   AUnit     -> True
                   ASum ts   -> all (trivialA . snd) ts
                   ACon _ _  -> maybe False trivialA (unroll a)
                   AAny      -> False
                   APrim _   -> False
                   ALazy l b -> trivialA l && trivialA b
                   ABox _    -> False
                   AScalar _ -> False
                   AFun _ _  -> False
                   AForall _ _ -> False
                   AVar _    -> False
                   AApp _ _  -> False
                   ALam _ _  -> False

-- Run a pass on each definition; a definition that fails is kept, with its error.
perDef :: (Def -> Either String Def) -> Program -> (Program,[String])
perDef f prog = (prog{ progDefs = map fst results },concatMap snd results)
  where
    results = [either (\err -> (d,[show (defName d) ++ ": " ++ err])) (\d' -> (d',[])) (f d) | d <- progDefs prog]

perBody :: (Def -> Either String VExpr) -> Program -> (Program,[String])
perBody f = perDef (\d -> (\e -> d{ defBody = e }) <$> f d)

-- A fresh-name supply belongs to one definition, shared by all of a pass's
-- nested scopes. Reserve description names too: they can outlive their binders.
data NameSupply = NameSupply Int (S.Set Name)

freshFor :: Def -> NameSupply
freshFor d = NameSupply 0 (S.fromList [n | Path n _ <- args ++ mentionedE body ++ types])
  where
    body = defBody d
    args = case d of DefFun{ defArgs = ps } -> [x | (x,_,_) <- ps]; DefVal{} -> []
    types = case d of
      DefFun{ defArgs = ps, defRes = r } -> concatMap (mentionedT . (\(_,_,t) -> t)) ps ++ mentionedT r
      DefVal{ defType = t } -> mentionedT t

freshNameFrom :: String -> NameSupply -> (Name,NameSupply)
freshNameFrom prefix (NameSupply i used)
  | S.member n used = freshNameFrom prefix (NameSupply (i+1) used)
  | otherwise = (n,NameSupply (i+1) (S.insert n used))
  where n = newHiddenName (prefix ++ show i)

freshPathFrom :: String -> NameSupply -> (Path,NameSupply)
freshPathFrom prefix supply = let (n,supply') = freshNameFrom prefix supply in (root n,supply')

mentionedT :: VType -> [Path]
mentionedT t = getConst (traverseReuseContents (\p -> Const (case p of Nothing -> []; Just (Contents _ v s) -> foldMap mentionedV v ++ mentionedT s)) t)

mentionedE :: VExpr -> [Path]
mentionedE e = annotations ++ getConst (descendE (Const . (:[])) (Const . mentionedV) (\xs body -> Const (xs ++ mentionedE body)) e)
  where annotations = case e of
          Let _ t _ _ -> mentionedT t
          LetGlob _ _ ts _ -> concatMap (mentionedT . VPtr) ts
          CastEv u t _ -> mentionedT u ++ mentionedT t
          Unreachable _ t -> mentionedT t
          Call _ ts _ -> concatMap (mentionedT . VPtr) ts
          Jump _ ts _ -> concatMap (mentionedT . VPtr) ts
          LetCast _ b _ _ -> mentionedT (VPtr b)
          Join _ _ ps _ _ -> concatMap mentionedT [t | (_,_,t) <- ps]
          JoinRec t ds _ -> concatMap mentionedT (t : [t' | d <- ds, (_,_,t') <- joinParams d])
          _ -> []

mentionedV :: VVal -> [Path]
mentionedV v = annotations ++ getConst (descendV (Const . mentionedA) (Const . mentionedV) v)
  where annotations = case v of
          Var x -> [x]
          Inj _ t _ -> mentionedT t
          Ptr a _ -> mentionedT (VPtr a)
          Pack t ts _ -> mentionedT t ++ concatMap (mentionedT . VPtr) ts
          TyApp _ ts -> concatMap (mentionedT . VPtr) ts
          Context a _ -> mentionedT (VPtr a)
          Null t -> mentionedT t
          NoReuse _ p -> case p of Nothing -> []; Just (Contents _ w t) -> foldMap mentionedV w ++ mentionedT t
          _ -> []

mentionedA :: AVal -> [Path]
mentionedA a = case a of
  Lam ps t e -> [x | (x,_,_) <- ps] ++ concatMap (mentionedT . (\(_,_,s) -> s)) ps ++ mentionedT t ++ mentionedE e
  _ -> annotations ++ getConst (descendA (Const . (:[])) (Const . mentionedA) (Const . mentionedV) a)
  where annotations = case a of
          InjA _ t _ -> mentionedT (VPtr t)
          Roll t _ -> mentionedT (VPtr t)
          InjLazy _ t _ -> mentionedT (VPtr t)
          OpenCon _ ts _ -> concatMap (mentionedT . VPtr) ts
          _ -> []

-- Discard an owned value by destructuring it down to boxed operands and credits.
-- Children use their canonical paths, reusing those already in scope. Sequencing
-- a sum or existential drop needs a fresh root from the caller. Children of a trivial
-- type (`trivialTy`) are not discarded.
dropValue :: Monad m => (Ty -> Bool) -> m Path -> Scope -> Path -> Ty -> VExpr -> m VExpr
dropValue trivial _ _ _ t e
  | trivial t = return e
dropValue trivial fresh scope x t e
  = case t of
      A _ -> return (Drop x e)
      V v -> case v of
        VPtr _ -> do let y = child x SDeref
                     return (reuseChildren scope (Deref (Var x) y (Drop y e)))
        VProd{} -> do let fields = [f | f@(_,_,s) <- fieldsAt x v, not (trivial (V s))]
                          inner = bindScope [y | (y,_,_) <- fields] scope
                      body <- foldM (\rest (y,_,s) -> dropValue trivial fresh inner y (V s) rest) e (reverse fields)
                      return (projectAll scope x fields body)
        VSum ts -> do u <- fresh
                      alts <- mapM dropAlt (zip [0..] ts)
                      -- A continuation can bind roots. Keep it outside the case,
                      -- rather than copying its binders into every alternative.
                      return (Let u VUnit (reuseChildren scope (CaseV (Var x) alts)) e)
          where
            dropAlt (i,(c,s)) = do let y = child x (SInjV i c)
                                   body <- dropValue trivial fresh (bindScope [y] scope) y (V s) (Ret UnitV)
                                   return (i,y,body)
        VExists tvs s
          -> do let y = child x SPack
                u <- fresh
                -- Keep the continuation outside the existential's scope.
                -- Use printable IDs and avoid capture by binders in the payload.
                let used = S.fromList (tvs ++ allTVars s)
                    bs = take (length tvs) (filter (`S.notMember` used) [0..])
                    s' = inst tvs (map AVar bs) s
                body <- dropValue trivial fresh (bindPack y bs scope) y (V s') (Ret UnitV)
                return (Let u VUnit (reuseChildren scope (Unpack (Var x) bs y body)) e)
        -- the null is not dropped: it may have a garbage tag
        VOrNull s
          -> do let y = child x SSome
                u <- fresh
                body <- dropValue trivial fresh (bindScope [y] scope) y (V s) (Ret UnitV)
                return (Let u VUnit (reuseChildren scope (IsNull (Var x) (Ret UnitV) (y,body))) e)
        VReuse _ _ _ -> return (Free x e)
        VCtx _ _ _ -> return (Drop x e)
        -- a cell is linear and never dropped, which `Check` rejects
        VCell _ _ -> return (Drop x e)
        -- a token is left unused only on a path that diverges (`let x = unreachable in …`, after
        -- a test for null); it has no representation, and `CheckLinear` rejects it elsewhere
        VWorld -> return e
        VUnit -> return e
        VRaw _ -> return e

-- project fields of a product variable around an expression, reusing those in scope
projectAll :: Scope -> Path -> [(Path,Int,VType)] -> VExpr -> VExpr
projectAll scope x fields body = foldr (\(y,i,_) e -> reuseChildren scope (Proj (Var x) i y e)) body fields

-- the bodies of the alternatives of a `CaseV`, by index
altBodies :: [(Int,Path,VExpr)] -> [VExpr]
altBodies alts = [e | (_,_,e) <- sortOn (\(i,_,_) -> i) alts]

-- the descendant of a value at steps from it, if the value shows it
project :: VVal -> [Step] -> Maybe VVal
project v [] = Just v
project v (s:ss)
  = case (v,s) of
      (Var x, _) -> Just (Var (foldl child x (s:ss)))
      (Tuple ws, SField i _) | i < length ws -> project (ws !! i) ss
      (Inj i _ w, SInjV j _) | i == j -> project w ss
      (Pack _ _ w, SPack) -> project w ss
      (Some w, SSome) -> project w ss
      _ -> Nothing

-- the known value of a variable: the descendant of the known value of the longest prefix of its path
valueAt :: M.Map Path VVal -> Path -> Maybe VVal
valueAt vals (Path x ss)
  = case [w | k <- [length ss, length ss - 1 .. 0], Just v <- [M.lookup (Path x (take k ss)) vals], Just w <- [project v (drop k ss)]] of
      (w:_) -> Just w
      [] -> Nothing

-- values that are not null

-- `let x : V? = e₁ in is-null x of { null -> e₃; x.some -> e₂ }`, where the results of e₁ are
-- all `some`, as `let x : V = e₁' in e₂[x.some := x]`, and likewise for `x : V? ⊗ World` and
-- the null test of `x.0`
nonNull :: VExpr -> VExpr
nonNull expr
  = case expr of
      Let x t e1 body
        | Just (t',body') <- withoutNull x t body
        , Just e1' <- unwrap someVal nonNullType e1
        -> Let x t' e1' body'
      _ -> expr

-- For a body that starts with the null test of `x : V?` (or of `x.0`, under the projections of
-- `x : V? ⊗ World`): the type of `x` without the `?`, and the body with the value branch in
-- place of the test, where `x` (or `x.0`) is the value. The value branch must not use the
-- tested variable other than through its binder.
withoutNull :: Path -> VType -> VExpr -> Maybe (VType,VExpr)
withoutNull x t body
  = do t' <- nonNullType t
       (fields,x0,(y,e)) <- case body of
                              IsNull (Var x') _ alt | x' == x, VOrNull{} <- t -> Just (id,x,alt)
                              Proj (Var x1) 0 x0 (Proj (Var x2) 1 k (IsNull (Var x0') _ alt))
                                | x1 == x, x2 == x, x0' == x0, VProd{} <- t -> Just (Proj (Var x) 0 x0 . Proj (Var x) 1 k, x0, alt)
                              _ -> Nothing
       if all (\z -> z `within` y || not (z `within` x0 || x0 `within` z)) (fvE e)
         then Just (t', fields (renamePath y x0 e))
         else Nothing

-- `V` for `V?`, and `V ⊗ World` for `V? ⊗ World`
nonNullType :: VType -> Maybe VType
nonNullType t
  = case t of
      VOrNull u -> Just u
      VProd [(f,VOrNull u),tok] -> Just (VProd [(f,u),tok])
      _ -> Nothing

-- `v` for `some v`, and `(v, k)` for `(some v, k)`
someVal :: VVal -> Maybe VVal
someVal v
  = case v of
      Some w -> Just w
      Tuple [Some w, k] -> Just (Tuple [w,k])
      _ -> Nothing

-- The results of an expression unwrapped by `val`, and the types of its `unreachable`s by `ty`.
-- Jumps go to join points within the expression (a bound expression has no joins in scope),
-- whose bodies are unwrapped as well.
unwrap :: (VVal -> Maybe VVal) -> (VType -> Maybe VType) -> VExpr -> Maybe VExpr
unwrap val ty expr
  = case expr of
      Ret v -> Ret <$> val v
      Unreachable msg t -> Unreachable msg <$> ty t
      Jump{} -> Just expr
      Let x t e1 e2 -> Let x t e1 <$> go e2
      LetGlob x g ts e -> LetGlob x g ts <$> go e
      Join j tvs ps e1 e2 -> Join j tvs ps <$> go e1 <*> go e2
      CaseLit v alts def -> CaseLit v <$> traverse (traverse go) alts <*> go def
      _ | Just ds <- destructAOf expr -> dsBuild ds (dsScrut ds) <$> traverse (go . snd) (dsAlts ds)
        | Just ds <- destructVOf expr -> dsBuild ds (dsScrut ds) <$> traverse (go . snd) (dsAlts ds)
        | otherwise -> Nothing
  where
    go = unwrap val ty

-- replace each jump to a join point
substJump :: Name -> ([AType] -> [VVal] -> VExpr) -> VExpr -> VExpr
substJump j f = runIdentity . substJumpM j (\ts vs -> Identity (f ts vs))

substJumpM :: Applicative m => Name -> ([AType] -> [VVal] -> m VExpr) -> VExpr -> m VExpr
substJumpM j f expr
  = case expr of
      Jump k ts vs | k == j -> f ts vs
      Join k tvs ps e1 e2 | k == j -> (\e1' -> Join k tvs ps e1' e2) <$> substJumpM j f e1
      JoinRec _ ds _ | j `elem` map joinName ds -> pure expr
      _ -> descendE pure pure (\_ e -> substJumpM j f e) expr

-- substitute types for type variables, which the expression does not bind again
substTypesE :: Sub -> VExpr -> VExpr
substTypesE sub expr
  = runIdentity (descendE Identity (Identity . substTypesV sub) (\_ e -> Identity (substTypesE sub e)) annotated)
  where
    annotated = case expr of
      Let x t e1 e2         -> Let x (subst sub t) e1 e2
      LetGlob x g ts e      -> LetGlob x g (map (subst sub) ts) e
      CastEv u t e          -> CastEv (subst sub u) (subst sub t) e
      Unreachable msg t     -> Unreachable msg (subst sub t)
      Call f ts vs          -> Call f (map (subst sub) ts) vs
      Join j tvs ps e1 e2   -> Join j tvs [(x,m,subst sub t) | (x,m,t) <- ps] e1 e2
      JoinRec t ds e        -> JoinRec (subst sub t) [d{ joinParams = [(x,m,subst sub t') | (x,m,t') <- joinParams d] } | d <- ds] e
      Jump j ts vs          -> Jump j (map (subst sub) ts) vs
      LetCast v b x e       -> LetCast v (subst sub b) x e
      _                     -> expr

substTypesV :: Sub -> VVal -> VVal
substTypesV sub val
  = mapV (substTypesA sub) (substTypesV sub) annotated
  where
    annotated = case val of
      Inj i t v   -> Inj i (subst sub t) v
      Ptr a v     -> Ptr (subst sub a) v
      Pack t ts v -> Pack (subst sub t) (map (subst sub) ts) v
      TyApp v ts  -> TyApp v (map (subst sub) ts)
      Context b v -> Context (subst sub b) v
      Null t      -> Null (subst sub t)
      NoReuse n c -> NoReuse n ((\(Contents k p t) -> Contents k (substTypesV sub <$> p) (subst sub t)) <$> c)
      _           -> val

substTypesA :: Sub -> AVal -> AVal
substTypesA sub val
  = case val of
      Lam ps r e      -> Lam [(x,m,subst sub t) | (x,m,t) <- ps] (subst sub r) (substTypesE sub e)
      InjA i a v      -> InjA i (subst sub a) (substTypesA sub v)
      Roll a v        -> Roll (subst sub a) (substTypesA sub v)
      InjLazy d a v   -> InjLazy d (subst sub a) (substTypesA sub v)
      OpenCon c ts vs -> OpenCon c (map (subst sub) ts) (map (substTypesV sub) vs)
      _               -> mapA id (substTypesA sub) (substTypesV sub) val

varOf :: VVal -> Path
varOf (Var y) = y
varOf v       = error ("Lidar.Passes.Common.varOf: not a variable: " ++ show v)

-- substitution of unboxed values (their free variables must not be bound in the scope).
-- A substitution at a named operand must itself be a variable; use a let for other values.
replaceA :: M.Map Path VVal -> AVal -> AVal
replaceA = substA . valueAt

replaceV :: M.Map Path VVal -> VVal -> VVal
replaceV = substV . valueAt

replaceVType :: M.Map Path VVal -> VType -> VType
replaceVType = substVType . valueAt

replaceContents :: M.Map Path VVal -> Contents -> Contents
replaceContents = substContents . valueAt

replaceAType :: M.Map Path VVal -> AType -> AType
replaceAType = substAType . valueAt

replaceE :: M.Map Path VVal -> VExpr -> VExpr
replaceE sub expr
  | M.null sub = expr
  | otherwise = substE (valueAt sub) expr

-- substitution by a function from variables to their values (binders shadow it)
type Subst = Path -> Maybe VVal

-- the substitution without the binders of a scope
hide :: [Path] -> Subst -> Subst
hide xs sub x = if any (x `within`) xs then Nothing else sub x

-- Substitution's expression callback allows a pass to fuse its own rewrites
-- with the traversal, rather than traversing a continuation again per alias.
type SubstExpr = Scope -> Subst -> VExpr -> VExpr

substA :: Subst -> AVal -> AVal
substA sub val = substAWith id substEIn (scopeFor sub (fvA val)) sub val

substAWith :: (Path -> Path) -> SubstExpr -> Scope -> Subst -> AVal -> AVal
substAWith renameRoot recur scope sub val
  = case val of
      Lam ps r e -> let xs = [x | (x,_,_) <- ps]
                        ys = map renameRoot xs
                        sub' = bindSub (zip xs ys) sub
                        -- only the captures are in scope in the body (`[lam]`)
                        captures = restrictScope (substFree sub' (fvE e)) scope
                    in Lam [(y,m,substVType sub' t) | (y,(_,m,t)) <- zip ys ps]
                         (substVType sub' r) (recur (bindScope ys captures) sub' e)
      InjA i a v -> InjA i (substAType sub a) (goA v)
      Roll a v -> Roll (substAType sub a) (goA v)
      InjLazy d a v -> InjLazy d (substAType sub a) (goA v)
      OpenCon c ts vs -> OpenCon c (map (substAType sub) ts) (map goV vs)
      _ -> mapA (substName sub) goA goV val
  where
    goA = substAWith renameRoot recur scope sub
    goV = substVWith renameRoot recur scope sub

substV :: Subst -> VVal -> VVal
substV sub val = substVWith id substEIn (scopeFor sub (fvV val)) sub val

substVWith :: (Path -> Path) -> SubstExpr -> Scope -> Subst -> VVal -> VVal
substVWith renameRoot recur scope sub val
  = case val of
      Var x -> maybe val id (sub x)
      Inj i t v -> Inj i (substVType sub t) (goV v)
      Ptr a v -> Ptr (substAType sub a) (goA v)
      Pack t ts v -> Pack (substVType sub t) (map (substAType sub) ts) (goV v)
      TyApp v ts -> TyApp (goV v) (map (substAType sub) ts)
      Context b v -> Context (substAType sub b) (goV v)
      Null t -> Null (substVType sub t)
      NoReuse n p -> NoReuse n (fmap (substContents sub) p)
      _ -> mapV goA goV val
  where
    goA = substAWith renameRoot recur scope sub
    goV = substVWith renameRoot recur scope sub

substVType :: Subst -> VType -> VType
substVType sub = mapReuseContents (fmap (substContents sub))

substContents :: Subst -> Contents -> Contents
substContents sub (Contents k p t) = Contents k (substV sub <$> p) (substVType sub t)

substAType :: Subst -> AType -> AType
substAType sub a = case substVType sub (VPtr a) of
                     VPtr b -> b
                     _ -> a

substName :: Subst -> Path -> Path
substName sub x = maybe x varOf (sub x)

-- The variables in scope, and the witnesses that each unpacked payload among them was unpacked
-- with. A default path includes its excluded tags. A scope built from the variables of a context
-- (`scopeOf`) records no witnesses.
data Scope = Scope{ scopePaths :: S.Set Path, scopePacks :: M.Map Path [TVar] }

scopeOf :: [Path] -> Scope
scopeOf xs = Scope (S.fromList xs) M.empty

inScope :: Path -> Scope -> Bool
inScope x scope = S.member x (scopePaths scope)

-- only the given variables of a scope (the captures of a lambda)
restrictScope :: S.Set Path -> Scope -> Scope
restrictScope xs (Scope paths packs) = Scope (S.intersection paths xs) (M.restrictKeys packs xs)

defScope :: Def -> Scope
defScope d = case d of
  DefFun{ defArgs = ps } -> scopeOf [x | (x,_,_) <- ps]
  DefVal{} -> scopeOf []

bindScope :: [Path] -> Scope -> Scope
bindScope xs scope = scope{ scopePaths = S.union (S.fromList xs) (scopePaths scope) }

-- bind an unpacked payload with its witnesses
bindPack :: Path -> [TVar] -> Scope -> Scope
bindPack x tvs scope = (bindScope [x] scope){ scopePacks = M.insert x tvs (scopePacks scope) }

-- the scope of an alternative of a destructuring with the given binders
bindAlt :: VExpr -> [Path] -> Scope -> Scope
bindAlt expr xs scope = case (expr,xs) of
  (Unpack _ tvs _ _, [x]) -> bindPack x tvs scope
  _ -> bindScope xs scope

-- Reuse an already established alternative. The type variables that an unpack binds are
-- replaced by the witnesses of the unpack in scope.
knownAlt :: Scope -> VExpr -> Maybe (Int,Sub)
knownAlt scope expr = do
  z <- scrutVar expr
  let alts = getConst (descendB (const (Const [])) (const (Const [])) (\bs e -> Const [(bs,e)]) expr)
  i <- listToMaybe [i | (i,(bs@(_:_),_)) <- zip [0..] alts, let ss = map snd bs, all (not . null) ss
                      , all (\s -> inScope (foldl child z s) scope) ss]
  return (i,witnesses (child z SPack))
  where
    witnesses x = case (expr, M.lookup x (scopePacks scope)) of
      (Unpack _ tvs _ _, Just ws) -> M.fromList [(v,AVar w) | (v,w) <- zip tvs ws, v /= w]
      _ -> M.empty

-- the body of an alternative with the witnesses of `knownAlt`
withWitnesses :: Sub -> VExpr -> VExpr
withWitnesses tys e = if M.null tys then e else substTypesE tys e

-- Reuse children already in scope while constructing a destructuring form.
reuseChildren :: Scope -> VExpr -> VExpr
reuseChildren scope expr = case knownAlt scope expr of
  Just (i,tys) -> withWitnesses tys (snd (getConst (descendB (const (Const [])) (const (Const [])) (\bs e -> Const [(bs,e)]) expr) !! i))
  Nothing -> expr

-- Retarget a newly constructed destructuring and its continuation. Existing root
-- binders (including those of non-variable scrutinees) keep their identity.
nameChildren :: VExpr -> VExpr
nameChildren expr = runIdentity (descendB Identity Identity branch expr)
  where
    branch bs e = let xs = [fromMaybe x (pathOf (scrutVar expr) step) | (x,step) <- bs]
                      ren = M.fromList [(x,y) | ((x,_),y) <- zip bs xs, x /= y]
                  in Identity (xs,renameE ren e)

substE :: Subst -> VExpr -> VExpr
substE sub expr = substEIn (scopeFor sub (fvE expr)) sub expr

scopeFor :: Subst -> S.Set Path -> Scope
scopeFor sub xs = Scope (substFree sub xs) M.empty

-- the free variables after substitution, of an expression with the given ones
substFree :: Subst -> S.Set Path -> S.Set Path
substFree sub = S.unions . map (\x -> maybe (S.singleton x) fvV (sub x)) . S.toList

-- Substitution rebuilds destructuring binders along with their scrutinee. This
-- preserves path names while doing the substitution's existing traversal; it is
-- not a subsequent normalization pass. Descriptions use the same substitution.
substEIn :: Scope -> Subst -> VExpr -> VExpr
substEIn = substStep substEIn

-- One expression layer, including value annotations and the scopes of lambdas.
substStep :: SubstExpr -> SubstExpr
substStep = substStepWith id

-- A copy also gives each root binder a new name. Canonical children and all
-- description annotations follow the same substitution as ordinary operands.
substStepWith :: (Path -> Path) -> SubstExpr -> SubstExpr
substStepWith renameRoot recur scope sub expr
  = case chosen of
      Just (bs,e) -> recur scope (under bs) e
      Nothing -> runIdentity (descendB Identity Identity branch operands)
  where
    annotated = case expr of
      Let x t e1 e2 -> Let x (substVType sub t) e1 e2
      LetGlob x g ts e -> LetGlob x g (map (substAType sub) ts) e
      CastEv u t e -> CastEv (substVType sub u) (substVType sub t) e
      Unreachable msg t -> Unreachable msg (substVType sub t)
      Call f ts vs -> Call f (map (substAType sub) ts) vs
      Jump j ts vs -> Jump j (map (substAType sub) ts) vs
      LetCast v b x e -> LetCast v (substAType sub b) x e
      Join j tvs ps e1 e2 -> Join j tvs (params ps) e1 e2
      JoinRec t ds e -> JoinRec (substVType sub t) [d{ joinParams = params (joinParams d) } | d <- ds] e
      _ -> expr
    params ps = let sub' = hide [x | (x,_,_) <- ps] sub in [(x,m,substVType sub' t) | (x,m,t) <- ps]
    operands = case substituted of
                 LetCast (Var z) b x e -> LetCast (Var (lastCast (scopePaths scope) z)) b x e
                 _ -> substituted
    substituted = runIdentity (descendB (Identity . substName sub) (Identity . substVWith renameRoot recur scope sub)
                             (\bs e -> Identity (map fst bs,e)) annotated)
    named bs = [(x,fromMaybe (renameRoot x) (pathOf (scrutVar operands) step)) | (x,step) <- bs]
    under bs = bindSub bs sub
    alts = getConst (descendB (const (Const [])) (const (Const [])) (\bs e -> Const [(bs,e)]) operands)
    namedOperands = runIdentity (descendB Identity Identity (\bs e -> Identity (map snd (named bs),e)) operands)
    chosen = do (i,tys) <- knownAlt scope namedOperands
                let (bs,e) = alts !! i
                return (named bs,withWitnesses tys e)
    branch bs e =
      let pairs = named bs
          xs = map snd pairs
      in Identity (xs,recur (bindAlt operands xs scope) (under pairs) e)

-- Extend a substitution with the (possibly renamed) binders of a scope.
bindSub :: [(Path,Path)] -> Subst -> Subst
bindSub bs sub p = case [(x,y) | (x,y) <- bs, p `within` x] of
  ((x,y):_) -> project (Var y) (stepsFrom x p)
  [] -> sub p

-- Copy an expression without duplicating its root binders. Free variables keep
-- their identities; descriptions of bound variables are renamed even out of scope.
cloneE :: Monad m => m Path -> VExpr -> m VExpr
cloneE fresh expr = do
  let xs = S.toList (S.fromList [x | x@(Path _ []) <- bindersE expr])
  ys <- mapM (const fresh) xs
  let ren = M.fromList (zip xs ys)
      renameRoot x = M.findWithDefault x x ren
      sub = valueAt (M.map Var ren)
      go = substStepWith renameRoot go
  return (if null xs then expr else go (scopeFor sub (fvE expr)) sub expr)

-- renaming includes boxed operands as well as unboxed variables
renameA :: M.Map Path Path -> AVal -> AVal
renameA = replaceA . M.map Var

renameV :: M.Map Path Path -> VVal -> VVal
renameV = replaceV . M.map Var

renameE :: M.Map Path Path -> VExpr -> VExpr
renameE = replaceE . M.map Var

-- rename a variable and its descendants, also where they are bound
renamePath :: Path -> Path -> VExpr -> VExpr
renamePath x y = renameE (M.singleton x y)

mapLams :: ([(Path,Mode,VType)] -> VType -> VExpr -> VExpr) -> VVal -> VVal
mapLams f = runIdentity . lamsV (\ps r e -> Identity (f ps r e))

mapAll :: ([Path] -> VExpr -> VExpr) -> VExpr -> VExpr
mapAll fe = runIdentity . descendAll (\xs -> Identity . fe xs)

-- replace the subexpressions of an expression, in the order of `descendE`
withSubexprs :: VExpr -> [VExpr] -> VExpr
withSubexprs expr es = fst (runState (descendE pure pure (\_ _ -> state next) expr) es)
  where
    next (e:rest) = (e,rest)
    next [] = error "Lidar.Passes.Common.withSubexprs: too few subexpressions"

-- The context of each subexpression of an expression (in the order of `descendE`), as in its
-- typing rule.
subGammas :: Env -> Gamma -> VExpr -> Either String [Gamma]
subGammas env g expr
  | Just ds <- destructAOf expr = inferVar g (dsScrut ds) >>= alts (dsAlts ds)
  | Just ds <- destructVOf expr = inferV env g (dsScrut ds) >>= alts (dsAlts ds) . V
  | otherwise
  = case expr of
      Let x t _ _ -> return [g, M.insert x (V t) g]
      LetGlob x y ts _ -> do t <- globType env y ts
                             return [M.insert x (V t) g]
      Total k _ -> return [M.insert k (V VWorld) g]
      Gen _ _ -> return [M.filter (not . tokenTy) g]
      Join _ _ ps _ _ -> return [bindAll [(x,V t) | (x,_,t) <- ps] g, g]
      JoinRec _ ds _ -> return ([bindAll [(x,V t) | (x,_,t) <- joinParams d] g | d <- ds] ++ [g])
      Dup{} -> return [g]
      IsUnique x _ _ -> return [uniqueGamma g x, g]
      IfFull r _ _ -> do t <- inferV env g (Var r)
                         case t of
                           VReuse _ n p -> return [M.insert r (V (VReuse Full n p)) g, M.delete r g]
                           _ -> Left ("test of a non-credit: " ++ ppr t)
      UnboxRu z _ -> pure <$> unboxRuGamma g z
      CopyRu z r _ -> pure <$> copyRuGamma g z r
      DropRu x r _ -> pure <$> dropRuGamma g x r
      ReuseBox t r _ -> pure <$> reuseBoxGamma g t r
      AllocRu z r _ -> pure <$> allocRuGamma g z r
      Lock z _ -> pure <$> lockGamma g z
      _ -> return (map (const g) (subexprs expr))
  where
    alts as t = do tss <- altTypes env t expr
                   return [bindAll (zip xs ts) g | ((xs,_),ts) <- zip as tss]

-- The type of each subexpression of an expression of type `w` (in the order of `descendE`), as
-- in its typing rule.
subTypes :: VType -> VExpr -> [VType]
subTypes w expr
  = case expr of
      Let _ t _ _ -> [t, w]
      CastEv u _ _ -> [u]
      Total _ _ -> [withToken w]
      Gen tvs _ -> case w of
                     VPtr (AForall tvs' a) -> [VPtr (inst tvs' (map AVar tvs) a)]
                     _ -> error ("Lidar.Passes.Common.subTypes: a generalization of type " ++ ppr w)
      _ -> map (const w) (subexprs expr)

-- the result type of a definition
defResult :: Def -> VType
defResult d = case d of
  DefFun{ defRes = t } -> t
  DefVal{ defType = t } -> t

-- the context of the body of a definition
defGamma :: Def -> Gamma
defGamma d = case d of
  DefFun{ defArgs = ps } -> M.fromList [(x,V t) | (x,_,t) <- ps]
  DefVal{} -> M.empty

-- One layer of a traversal that keeps the context: the operands, then each subexpression
-- under its context.
descendTyped :: MonadFail m => Env -> Gamma -> (VVal -> m VVal) -> (Gamma -> VExpr -> m VExpr) -> VExpr -> m VExpr
descendTyped env g fv fe expr
  = do gs <- either fail return (subGammas env g expr)
       expr' <- descendE pure fv (\_ e -> pure e) expr
       withSubexprs expr' <$> sequence (zipWith fe gs (subexprs expr'))

-- the lambdas in a value, with their bodies under their contexts
lamsTyped :: Applicative m => Gamma -> (Gamma -> VExpr -> m VExpr) -> VVal -> m VVal
lamsTyped g fe = lamsV (\ps _ e -> fe (lamGamma ps e g) e)

-- `descendTyped` for a pass that keeps the context in its environment, also into lambdas
typedChildren :: (VExpr -> M (Env,Gamma) s VExpr) -> VExpr -> M (Env,Gamma) s VExpr
typedChildren f expr
  = do (env,g) <- ask
       let under g' = local (const (env,g')) . f
       descendTyped env g (lamsTyped g under) under expr

-- the variables that the `[let-glob]`s of an expression bind, also in its lambdas
letGlobs :: VExpr -> S.Set Path
letGlobs expr = here <> getConst (descendAll (\_ e -> Const (letGlobs e)) expr)
  where
    here = case expr of
             LetGlob x _ _ _ -> S.singleton x
             _ -> S.empty

-- whether a variable is one of a set or below one
belowAny :: S.Set Path -> Path -> Bool
belowAny xs y = any (`S.member` xs) (y : prefixes y)

-- the variables on the path to a variable, from its root
prefixes :: Path -> [Path]
prefixes (Path x ss) = [Path x (take k ss) | k <- [0 .. length ss - 1]]

-- the type variables that are not bound
outside :: S.Set TVar -> [TVar] -> [TVar]
outside bound = filter (`S.notMember` bound)

-- the type variables that the annotations mention and that are not bound, by the given ones or
-- inside (by `gen`, `unpack` and join points), with repetitions
tvarsE :: S.Set TVar -> VExpr -> [TVar]
tvarsE bound expr
  = case expr of
      Unpack v tvs _ e  -> tvarsV bound v ++ tvarsE (with tvs) e
      Gen tvs e           -> tvarsE (with tvs) e
      Join _ tvs ps e1 e2 -> joinDef tvs ps e1 ++ tvarsE bound e2
      JoinRec t ds e -> outside bound (ftv t) ++ concat [joinDef tvs ps e1 | JoinDef _ tvs ps e1 <- ds] ++ tvarsE bound e
      _ -> outside bound annotations ++ getConst (descendE (const (Const [])) (Const . tvarsV bound) (\_ e -> Const (tvarsE bound e)) expr)
  where
    with tvs = S.union bound (S.fromList tvs)
    joinDef tvs ps e1 = outside (with tvs) (concat [ftv t | (_,_,t) <- ps]) ++ tvarsE (with tvs) e1
    annotations = case expr of
      Let _ t _ _        -> ftv t
      LetGlob _ _ ts _   -> concatMap ftv ts
      CastEv u t _       -> ftv u ++ ftv t
      Unreachable _ t    -> ftv t
      Call _ ts _        -> concatMap ftv ts
      Jump _ ts _        -> concatMap ftv ts
      LetCast _ b _ _    -> ftv b
      _                  -> []

tvarsV :: S.Set TVar -> VVal -> [TVar]
tvarsV bound val
  = outside bound annotations ++ getConst (descendV (Const . tvarsA bound) (Const . tvarsV bound) val)
  where
    annotations = case val of
      Inj _ t _   -> ftv t
      Ptr a _     -> ftv a
      Pack t ts _ -> ftv t ++ concatMap ftv ts
      TyApp _ ts  -> concatMap ftv ts
      Context b _ -> ftv b
      Null t      -> ftv t
      NoReuse _ c -> maybe [] (\(Contents _ p t) -> foldMap (tvarsV bound) p ++ ftv t) c
      _           -> []

tvarsA :: S.Set TVar -> AVal -> [TVar]
tvarsA bound val
  = case val of
      Lam ps r e -> outside bound (concat [ftv t | (_,_,t) <- ps] ++ ftv r) ++ tvarsE bound e
      _ -> outside bound annotations ++ getConst (descendA (const (Const [])) (Const . tvarsA bound) (Const . tvarsV bound) val)
  where
    annotations = case val of
      InjA _ a _      -> ftv a
      Roll a _        -> ftv a
      OpenCon _ ts _  -> concatMap ftv ts
      _               -> []

-- A transfer: the dups of descendants of the contents of a box `z` (among other dups) that
-- Perceus makes before it drops `z`, a heap block, with the type of the contents and the way
-- that `DropSpec`'s unique branch takes each of these descendants. Instead of the drop, `Reuse`
-- may have bound its block to a credit `r` with `let r = drop-reuse z`. `DropSpec` specializes
-- exactly the transfers; under the uniqueness assumption, `CheckFip` counts their moves as such.
transferOf :: Gamma -> VExpr -> Maybe ([Path],[(Path,Way)],Path,VType,Maybe Path,VExpr)
transferOf g expr
  = do (xs,z,ru,e) <- dupsThenDrop expr
       let (inside,others) = partition (`within` child z SContents) xs
       guard (not (null inside))
       s <- either (const Nothing) Just (inferAVar g z >>= boxContents)
       _ <- either (const Nothing) Just (reuseSize s)
       ways <- mapM (wayTo (child z SContents) inside) inside
       return (others,zip inside ways,z,s,ru,e)

-- `b` is the box of the pointer `q`: its dereference, through destructurings that keep it. Perceus
-- drops a pointer in the contents of a box through it, and DropSpec fuses that level.
boxOf :: Path -> Path -> Bool
boxOf q b = b `within` q && take 1 (stepsFrom q b) == [SDeref] && all sameBlock (stepsFrom q b)

-- the dups before a drop or drop-reuse
dupsThenDrop :: VExpr -> Maybe ([Path],Path,Maybe Path,VExpr)
dupsThenDrop (Dup 1 x e) = (\(xs,z,ru,r) -> (x:xs,z,ru,r)) <$> dupsThenDrop e
dupsThenDrop (Drop z e) = Just ([],z,Nothing,e)
dupsThenDrop (DropRu z r e) = Just ([],z,Just r,e)
dupsThenDrop _ = Nothing

-- How the unique branch of a transfer takes a duplicated descendant of the contents
data Way = Moved             -- passed on
         | Covered           -- duplicated, as a descendant of another duplicated one
         | Under Path Path   -- duplicated, under a pointer in the contents: the pointer and the
                             -- box on the way (its dereference, through destructurings that keep it)
         deriving Eq

-- the way of a duplicated descendant `x` of the contents `p` with duplicated descendants `xs`, unless
-- there is no box on the way to it under a pointer.
wayTo :: Path -> [Path] -> Path -> Maybe Way
wayTo p xs x
  | any (\y -> y /= x && x `within` y) xs = Just Covered
  | otherwise = case break (== SDeref) (stepsFrom p x) of
                  (_,[]) -> Just Moved
                  (as,rest) -> case break (== SContents) rest of
                                 (bs,_:_) -> Just (Under (foldl child p as) (foldl child p (as ++ bs)))
                                 _ -> Nothing

-- What the unique branch of a transfer does with the descendants `Under` a pointer: it
-- duplicates those of each box on the way, then drops the box, a transfer in turn.
underLevels :: [(Path,Way)] -> VExpr -> VExpr
underLevels ways e = foldr level e (nub [b | (_,Under _ b) <- ways])
  where
    level b rest = foldr (Dup 1) (Drop b rest) [x | (x,Under _ b') <- ways, b' == b]
