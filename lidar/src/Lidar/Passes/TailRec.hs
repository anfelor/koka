-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- Tail calls within a group of functions become loops (right after Perceus).

  A function whose body calls itself in tail position becomes a recursive join point
  (`[join-rec]`) whose parameters are those of the function, with the same modes:

    fun f⟨ā⟩(x̄ :q̄ V̄) : W = e   ~>   fun f⟨ā⟩(ȳ :q̄ V̄) : W = join rec j⟨b̄⟩(x̄ :q̄ V̄) : W = e' in jump j[b̄](ȳ)

  where e' replaces the self tail calls `f[B̄](v̄)` of e by `jump j[B̄ restricted to b̄](v̄)`.
  The join point quantifies over the type parameters b̄ of f that the calls change (for
  polymorphic recursion). These must not occur in W (`[join-rec]` requires b̄ ∉ ftv(W)), so
  a call can only become a jump if it passes the parameters in W unchanged. The others stay
  those of f, so that `JoinArgs` can capture variables whose types mention them. The body
  of the function only has its parameters in scope, so the join point is closed.

  Functions f₁, ..., fₙ (n ≥ 2) that call each other in tail position share a worker, which
  takes the owned arguments of one of them as an unboxed sum, and whose group of join points
  has a body for each function:

    fun w⟨ā,b̄₁,...,b̄ₙ⟩(s :q ⊕ᵢ ⊗V̄ᵢ, z̄ :p̄ Ū) : W
      = join rec : W { j₁⟨c̄₁⟩(x̄₁ :q V̄₁, ȳ₁ :p̄ Ū₁) = e₁'; ...; jₙ⟨c̄ₙ⟩(x̄ₙ :q V̄ₙ, ȳₙ :p̄ Ūₙ) = eₙ' }
        in case s of { injᵢ y -> jump jᵢ[c̄ᵢ](y.field₀, ..., z̄) }
    inline fun fᵢ⟨āᵢ,b̄ᵢ⟩(x̄ᵢ :q V̄ᵢ, ȳᵢ :p̄ Ūᵢ) : Wᵢ = w[āᵢ,any,...,b̄ᵢ,...,any](injᵢ (x̄ᵢ), ȳᵢ)

  where eᵢ' replaces the tail calls to the functions of the group by jumps, as above. The
  parameters ȳᵢ, which the worker takes as its own z̄ (in their order, but in the join points
  at their positions among x̄ᵢ), are the borrowed ones and those that hold a token, which a sum
  cannot. The results Wᵢ and the types Ūᵢ are W and Ū up to a renaming of their type
  parameters āᵢ to ā, and the other type parameters b̄ᵢ of the functions are distinct; the
  other functions' are `any` in a wrapper. The parameters in the sum have the same mode q, the
  others the same modes p̄, and the results the same mode and `fip` annotation.
  If packing all the arguments of an alternative would interrupt the scanned prefix, the
  worker takes several sums with the same tag, each carrying one group of arguments.
  Only the entry to the worker packs and unpacks them; the jumps still pass arguments directly.
  The bodies are renamed apart, as the names of a definition are unique. The other calls
  to fᵢ stay calls of its wrapper, which is `inline` (even if fᵢ is `noinline`): C generation
  defines it in the header, where the C compiler can inline it into its callers.
-}
module Lidar.Passes.TailRec( tailRecProgram ) where

import qualified Data.Map as M
import Data.Functor.Const( Const(..) )
import Data.Functor.Identity( Identity(..) )
import Data.Graph( SCC(..), stronglyConnComp )
import qualified Data.Set as S
import Data.List( nub, transpose, zip4 )
import Control.Monad( zipWithM )
import Control.Monad.State( evalState, state )
import Data.Maybe( fromMaybe, maybeToList )
import Lidar.Name( Name, makeHiddenName )
import Lidar.Syntax
import Lidar.Types( Types(..), atAny, holdsToken, inst, prodV )
import Lidar.Build( compose, prodVal )
import Lidar.Layout( checkLayout, layout )
import Lidar.Traversal( child, descendE, fieldsAt, jumps )
import Lidar.Passes.Common( NameSupply(..), freshFor, substJump, substTypesE, freshNameFrom, freshPathFrom, mentionedT, renameE, cloneE )

-- the worker of a group of functions, named after its first one
loopWorkerName :: Name -> Name
loopWorkerName = makeHiddenName "loop"

tailRecProgram :: Program -> Program
tailRecProgram prog
  = prog{ progSigs = M.union (M.fromList [(defName w,sigOf w (fipOf sigs (defName v))) | (w,v:_) <- mutuals]) sigs
        , progDefs = concatMap place (progDefs prog) }
  where
    sigs = progSigs prog
    funs = M.fromList [(defName d,d) | d <- progDefs prog, sharesLoops d]
    groups = [ds | CyclicSCC scc@(_:_:_) <- stronglyConnComp [(d,defName d,mutualCalls sigs funs d) | d <- M.elems funs]
                 , let ds = [d | d <- progDefs prog, defName d `elem` map defName scc]   -- in program order
                       tvs = concatMap defParams ds
                 , length tvs == length (nub tvs), length (nub [m | d <- ds, p@(_,m,_) <- defArgs d, packs p]) <= 1]
    mutuals = map mutual groups
    workers = M.fromList [(defName (head vs),w) | (w,vs) <- mutuals]
    wrappers = M.fromList [(defName v,v) | (_,vs) <- mutuals, v <- vs]
    place d = maybeToList (M.lookup (defName d) workers) ++ [M.findWithDefault (tailRecDef d) (defName d) wrappers]
    -- the worker has the annotation of its group
    sigOf w fip = SigFun (defParams w) [(m,t) | (_,m,t) <- defArgs w] (defResMode w) (defRes w) fip

tailRecDef :: Def -> Def
tailRecDef def
  = case def of
      DefFun{ defName = f, defParams = tvs, defArgs = args, defRes = res, defBody = body }
        | all (\(_,_,t) -> null (mentionedT t)) args     -- the parameters are renamed
        , body0 <- tailJumps (M.singleton f (tvs,cands,j)) body, body0 /= body
        -> let (ys,_) = foldr (\_ (ps,s) -> let (p,s') = freshPathFrom "arg" s in (p:ps,s')) ([],supply') args
               (bs,bodies) = restrict j cands [body0]
           in def{ defArgs = [(y,m,t) | (y,(_,m,t)) <- zip ys args]
                 , defBody = JoinRec res [JoinDef j bs args e | e <- bodies] (Jump j (map AVar bs) (map Var ys)) }
      _ -> def
  where
    (j,supply') = freshNameFrom "loop" (freshFor def)
    -- the type parameters that a loop over the body may quantify over
    cands = loose [defRes def] def

-- the type parameters of a function that are not in the given types
loose :: [VType] -> Def -> [TVar]
loose ts d = [a | a <- defParams d, a `notElem` concatMap ftv ts]

-- restrict the jumps to `j` in the bodies to the candidates `cs` that some jump changes, which
-- the join point quantifies over
restrict :: Name -> [TVar] -> [VExpr] -> ([TVar],[VExpr])
restrict j cs bodies = (bs, map (substJump j (\ts -> Jump j [t | (t,c) <- zip ts cs, c `elem` bs])) bodies)
  where
    bs = [c | (i,c) <- zip [0..] cs, any (\(ts,_) -> ts !! i /= AVar c) (concatMap (jumps j) bodies)]

-- Whether a function can share a worker: its parameters are not renamed.
sharesLoops :: Def -> Bool
sharesLoops d
  = case d of
      DefFun{ defArgs = args } -> all (\(_,_,t) -> null (mentionedT t)) args
      DefVal{} -> False

-- whether a parameter goes into the sum of a worker: the others (borrowed or holding a token)
-- are parameters of the worker of their own
packs :: (Path,Mode,VType) -> Bool
packs (_,m,t) = m /= Borrowed && not (holdsToken t)

-- Consecutive packed arguments that can share a product. A valid argument is always
-- a valid group on its own, even when two mixed aggregates cannot share a scanned prefix.
packGroups :: [(Path,Mode,VType)] -> [[(Path,VType)]]
packGroups args
  | valid ps = [ps]
  | otherwise = foldr add [] ps
  where
    ps = [(x,t) | p@(x,_,t) <- args, packs p]
    valid = null . checkLayout . layout . prodV . map snd
    add t (g:gs) | valid (t:g) = (t:g):gs
    add t gs = [t]:gs

-- the types that the functions of a worker's group share up to a renaming: the result and the
-- parameters that the worker takes as its own
shared :: Def -> [VType]
shared d = defRes d : [t | p@(_,_,t) <- defArgs d, not (packs p)]

-- the functions that a function calls in tail position, if they can share a worker: with the
-- same shared types up to a renaming of their type parameters, which the call passes unchanged
mutualCalls :: Sigs -> M.Map Name Def -> Def -> [Name]
mutualCalls sigs funs d
  = nub [g | (g,tys) <- getConst (tailCallsM (\g tys _ -> Const [(g,tys)]) (defBody d))
           , Just e <- [M.lookup g funs], length tys == length (defParams e)
           , fipOf sigs g == fipOf sigs (defName d), defResMode e == defResMode d
           , ownModes e == ownModes d
           , Just _ <- [renaming (shared e) (shared d)]
           , and (zipWith alphaEq (map (inst (defParams e) tys) (shared e)) (shared d))]
  where
    ownModes x = [m | p@(_,m,_) <- defArgs x, not (packs p)]

-- the renaming of the type variables of `ts` that gives `us`
renaming :: [VType] -> [VType] -> Maybe (M.Map TVar TVar)
renaming ts us
  | length as == length bs, length ts == length us, and (zipWith alphaEq (map (subst sub) ts) us) = Just (M.fromList (zip as bs))
  | otherwise = Nothing
  where
    as = nub (concatMap ftv ts)
    bs = nub (concatMap ftv us)
    sub = M.fromList (zip as (map AVar bs))

-- the worker of a group of functions, and their wrappers
mutual :: [Def] -> (Def,[Def])
mutual ds
  = (DefFun w tvs (sumArgs ++ own) (defResMode d1) res (JoinRec res points entry) InlineAuto (defPasses d1)
    , zipWith wrapper [0..] ds)
  where
    d1 = head ds
    res = defRes d1
    w = loopWorkerName (defName d1)
    q = head ([m | d <- ds, p@(_,m,_) <- defArgs d, packs p] ++ [Owned])
    -- the shared type parameters (those of the first function), then the others
    wtvs = nub (concatMap ftv (shared d1))
    others d = loose (shared d) d
    tvs = wtvs ++ concatMap others ds
    sigmas = [fromMaybe M.empty (renaming (shared d) (shared d1)) | d <- ds]
    -- the parameters that the worker takes as its own
    own = [(z,m,t) | (z,(_,m,t)) <- zip zs (filter (not . packs) (defArgs d1))]
    -- the parameters and bodies with the type parameters of the worker, those after the first
    -- renamed apart
    supply = NameSupply 0 (S.unions [used | d <- ds, let NameSupply _ used = freshFor d])
    (renamed,js,ss,zs) = flip evalState supply $
                          (,,,) <$> zipWithM apart [0 :: Int ..] (zip ds sigmas)
                                <*> mapM (const (state (freshNameFrom "loop"))) ds
                                <*> mapM (const (state (freshPathFrom "args"))) [1..width]
                                <*> mapM (const (state (freshPathFrom "arg"))) (filter (not . packs) (defArgs d1))
    apart i (d,sigma)
      = do let sub = M.map AVar sigma
               ps = [(x,m,subst sub t) | (x,m,t) <- defArgs d]
               body = substTypesE sub (defBody d)
           if i == 0 then return (ps,body)
           else do ys <- mapM (const fresh) ps
                   body' <- cloneE fresh (renameE (M.fromList [(x,y) | ((x,_,_),y) <- zip ps ys]) body)
                   return ([(y,m,t) | ((_,m,t),y) <- zip ps ys], body')
    fresh = state (freshPathFrom "x")
    -- the type parameters of each function in the worker, and those its join may quantify over
    targets = M.fromList [(defName d,([M.findWithDefault a a sigma | a <- defParams d],others d,j)) | (d,sigma,j) <- zip3 ds sigmas js]
    (css,bodies) = foldr (\(d,j) (cs,bs) -> let (c,bs') = restrict j (others d) bs in (c:cs,bs'))
                         ([],[tailJumps targets body | (_,body) <- renamed]) (zip ds js)
    points = [JoinDef j c ps body | (j,c,(ps,_),body) <- zip4 js css renamed bodies]
    -- Each row is one wrapper's arguments. Pad shorter rows with unit so that every
    -- worker parameter is a sum over the same alternatives, in the same order.
    groups = map (packGroups . defArgs) ds
    width = maximum (map length groups)
    rows = [take width (gs ++ repeat []) | gs <- groups]
    payloads = [map (subst (M.map AVar sigma) . prodV . map snd) row | (row,sigma) <- zip rows sigmas]
    sumTypes = [VSum (zip (map tagCon [0..]) col) | col <- transpose payloads]
    sumArgs = zipWith (\s t -> (s,q,t)) ss sumTypes
    arm s i k = let y = child s (SInjV i (tagCon i)) in (i,y,k y)
    entry = CaseV (Var (head ss)) [arm (head ss) i (enter i p row) | (i,p,row) <- zip3 [0..] points rows]
    enter i p row y = unpack y (head row) (rest (zip (tail ss) (tail row)))
      where
        rest [] vals = Jump (joinName p) (map AVar (joinTVars p)) (interleave (joinParams p) vals [Var z | (z,_,_) <- own])
        rest ((s,ts):more) vals = CaseV (Var s)
          [arm s k (\z -> if k == i then unpack z ts (rest more . (vals ++)) else Unreachable Nothing res)
          | k <- [0 .. length ds - 1]]
    unpack _ [] k = k []
    unpack y [_] k = k [Var y]
    unpack y ts k = let fs = fieldsAt y (prodV (map snd ts))
                    in compose [Proj (Var y) ix x | (x,ix,_) <- fs] (k [Var x | (x,_,_) <- fs])
    wrapper i d
      = let inverse = M.fromList [(b,a) | (a,b) <- M.toList (sigmas !! i)]
            tys = [AVar (M.findWithDefault b b inverse) | b <- wtvs]
                  ++ concat [map (if k == i then AVar else const atAny) (others e) | (k,e) <- zip [0 :: Int ..] ds]
            packed = [Inj i (inst tvs tys t) (prodVal [Var x | (x,_) <- group])
                     | (group,t) <- zip (rows !! i) sumTypes]
        in d{ defBody = Call w tys (packed ++ [Var x | p@(x,_,_) <- defArgs d, not (packs p)])
            , defInline = InlineAlways }

-- the arguments of parameters, taken from the first list for those in a sum and from the second
-- for the others
interleave :: [(Path,Mode,VType)] -> [a] -> [a] -> [a]
interleave ps xs ys
  = case (ps,xs,ys) of
      (p:ps',x:xs',_) | packs p -> x : interleave ps' xs' ys
      (p:ps',_,y:ys') | not (packs p) -> y : interleave ps' xs ys'
      _ -> []

-- replace the tail calls to the functions of `points` by jumps to their join points, with the
-- type parameters of the functions in the join and those that the join may quantify over:
-- the calls must pass the others unchanged
tailJumps :: M.Map Name ([TVar],[TVar],Name) -> VExpr -> VExpr
tailJumps points = runIdentity . tailCallsM call
  where
    call g tys vs
      = Identity $ case M.lookup g points of
          Just (tvs,bs,j) | length tys == length tvs, and [ty == AVar a | (a,ty) <- zip tvs tys, a `notElem` bs]
            -> Jump j [ty | (a,ty) <- zip tvs tys, a `elem` bs] vs
          _ -> Call g tys vs

-- apply a function to the calls in tail position
tailCallsM :: Applicative m => (Name -> [AType] -> [VVal] -> m VExpr) -> VExpr -> m VExpr
tailCallsM f = go
  where
    go expr
      = case expr of
          Call g tys vs -> f g tys vs
          -- not in tail position
          Let x t e1 e2 -> Let x t e1 <$> go e2
          Gen _ _ -> pure expr
          CastEv{} -> pure expr
          Exceptional{} -> pure expr
          Total{} -> pure expr
          JoinRec t ds e -> JoinRec t ds <$> go e
          _ -> descendE pure pure (\_ e -> go e) expr
