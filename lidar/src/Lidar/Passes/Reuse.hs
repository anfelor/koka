-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------

{- Drop-guided reuse (after Perceus).

  A drop of a box that is a heap block becomes a drop-reuse: if the box was unique,
  its fields are dropped and its block is kept as a reuse credit (`dropReuse`). A
  `free` of a credit (from drop specialization) keeps the credit instead. A box of the same
  size that is allocated in the continuation of the drop uses that block. A credit
  that is used in some branch of a case is freed in the other branches.
  Credit descriptions follow payload destructuring and credit aliases, allowing
  code generation to specialize `box@r` by omitting unchanged field stores.
  Closures get no credits. The body of a join point (which runs at most once) asks
  its jumps for the credits it needs as extra parameters: an allocation that finds
  no credit adds one. A jump passes an available credit of each size, or an empty one.
  Drop specialization reserves its own block for its join body: if used, the unique branch
  passes that block and the shared branch passes an empty credit, never an unrelated outer
  credit. If unused, the block is still freed before the jump.
  Other credit parameters get a description when their nonempty arguments agree on it.
  The body of a recursive join point, like a closure, gets no credits from its jumps.
  A uniqueness test gives its unique branch priority: its shared branch may use incoming
  credits only where the unique branch uses them too, and may not ask for more. Otherwise
  a shared-only fallback could spend an outer credit and free it on the unique path.
  A join body asks for its credits before its jumps are seen, so all of them may pass empty
  ones. Such credits are removed at the end (`emptyCredits`).
-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
module Lidar.Passes.Reuse( reuseProgram ) where

import qualified Data.Map as M
import Data.List( nub, transpose, (\\) )
import Data.Maybe( fromMaybe )
import Data.Functor.Identity( Identity(..) )
import Lidar.Name
import Lidar.Syntax
import Lidar.Traversal( boxTag, child, descendA, descendE, descendV, fvV, jumpArgs, mapA, mapV, destructAOf, destructVOf, dsAlts, dsBuild, dsScrut )
import Lidar.Passes.Common( trivialTy, defGamma, NameSupply, dropValue, freshFor, freshPathFrom, perBody, reuseChildren, scopeOf, substJump )
import Lidar.Env( Env, envOf, boxContents, reuseSize, dataBody, M, ask, asks, evalM, get, gets, liftE, local, modify, put, state )
import Lidar.Query( Gamma, bindAll, inferV, globType, lamGamma, inferVar, inferAVar, altTypes, unboxRuGamma, copyRuGamma, allocRuGamma, lockGamma, uniqueGamma, inferE, noJoins )

-- credits with the size of their block
type Credits = [(Path,Int)]

-- `reJoins`: the sizes of the credits that each join point in scope asks for
data REnv = REnv{ reEnv :: Env, reGamma :: Gamma, reJoins :: M.Map Name [Int], reAsk :: Bool }

-- `rsCredits`: the available credits, newest first;
-- `rsAsked`: in the body of a join point, the credits that it asks for;
-- `rsPassed`: for each credit that a join point asks for, the descriptions of the credits
-- that its jumps pass (not the empty ones)
data RS = RS{ rsUniq :: NameSupply, rsCredits :: Credits, rsAsked :: Maybe Credits, rsPassed :: M.Map Name [[Maybe Contents]] }

type R a = M REnv RS a

fresh :: R Path
fresh = state (\s -> let (x,u) = freshPathFrom "ru" (rsUniq s) in (x,s{ rsUniq = u }))

credits :: R Credits
credits = gets rsCredits

setCredits :: Credits -> R ()
setCredits cs = modify (\s -> s{ rsCredits = cs })

asked :: R Credits
asked = gets (fromMaybe [] . rsAsked)

-- use up a credit
spend :: Path -> R ()
spend r = credits >>= setCredits . filter ((/= r) . fst)

-- a credit for a block of n bytes: an available one, or one asked for by a join point body
takeCredit :: Int -> R (Maybe Path)
takeCredit n
  = do cs <- credits
       case [r | (r,m) <- cs, m == n] of
         (r:_) -> spend r >> return (Just r)
         [] -> do canAsk <- asks reAsk
                  mbAsked <- if canAsk then gets rsAsked else return Nothing
                  case mbAsked of
                    Just as -> do r <- fresh
                                  modify (\s -> s{ rsAsked = Just (as ++ [(r,n)]) })
                                  return (Just r)
                    Nothing -> return Nothing

-- closures start without credits; a join point body may ask for them
scope :: Maybe Credits -> R a -> R (a, Maybe Credits)
scope ask action
  = do s <- get
       put s{ rsCredits = [], rsAsked = ask }
       x <- local (\re -> re{ reAsk = True }) action
       s' <- get
       put s'{ rsCredits = rsCredits s, rsAsked = rsAsked s }
       return (x, rsAsked s')

-- | Reuse in the definitions that do not opt out of it.
reuseProgram :: Program -> (Program,[String])
reuseProgram prog = perBody reuseDef prog
  where
    reuseDef d
      | passReuse (passesOf d) = emptyCredits <$> evalM (ruE (defBody d)) (REnv (envOf prog) (defGamma d) M.empty True) (RS (freshFor d) [] Nothing M.empty)
      | otherwise = Right (defBody d)

bind :: [(Path,Ty)] -> R a -> R a
bind bs = local (\re -> re{ reGamma = bindAll bs (reGamma re) })

withGamma :: Gamma -> R a -> R a
withGamma g = local (\re -> re{ reGamma = g })

typeOfV :: VVal -> R VType
typeOfV v = do re <- ask
               liftE (inferV (reEnv re) (reGamma re) v)

typeOfName :: Path -> R Ty
typeOfName x = asks reGamma >>= liftE . (`inferVar` x)

-- expressions

ruE :: VExpr -> R VExpr
ruE expr
  | Just ds <- destructVOf expr
  = do t   <- typeOfV (dsScrut ds)
       env <- asks reEnv
       tss <- liftE (altTypes env (V t) expr)
       v   <- ruV (dsScrut ds)
       es  <- branches [(zip xs ts,e) | ((xs,e),ts) <- zip (dsAlts ds) tss]
       return (dsBuild ds v es)
ruE expr
  | Just ds <- destructAOf expr
  = do t <- typeOfName (dsScrut ds)
       env <- asks reEnv
       tss <- liftE (altTypes env t expr)
       es <- branches [(zip xs ts,e) | ((xs,e),ts) <- zip (dsAlts ds) tss]
       return (dsBuild ds (dsScrut ds) es)
ruE expr
  = case expr of
      Let x t e1 e2
        -> do e1' <- ruE e1
              -- Keep descriptions that are still in scope through credit aliases.
              re <- ask
              t' <- case t of
                      VReuse _ _ Nothing -> liftE (inferE (reEnv re) (reGamma re) noJoins e1')
                      _ -> return t
              Let x t' e1' <$> bind [(x,V t')] (ruE e2)
      LetGlob x g ts e
        -> do env <- asks reEnv
              t <- liftE (globType env g ts)
              LetGlob x g ts <$> bind [(x,V t)] (ruE e)
      IfYielding v (k3,e3) (k2,e2)
        -> do es <- branches [([(k3,V VToken)],e3),([(k2,V VToken)],e2)]
              return (IfYielding v (k3,es !! 0) (k2,es !! 1))
      Join j [] [] e (IsUnique z u@(UnboxRu z' _) s)
        | z == z', Just u' <- passFreed j (child z SCredit) u, sharedJump j z s
        -> do g <- asks reGamma
              contents <- liftE (inferAVar g z >>= boxContents)
              n <- liftE (reuseSize contents)
              r <- fresh
              let desc = Just (Contents (Just (boxTag z)) (Just (Var (child z SContents))) contents)
                  t = VReuse MaybeEmpty n desc
              ((e',used),as) <- scope (Just []) (bind [(r,V t)] (do
                setCredits [(r,n)]
                body <- ruE e
                used <- notElem r . map fst <$> credits
                return (body,used)))
              let ps = [(r,Owned,t) | used]
                  entry | used = IsUnique z u' (substJump j (\ts vs -> Jump j ts (vs ++ [NoReuse n desc])) s)
                        | otherwise = IsUnique z u s
              finishJoin j [] ps e' (fromMaybe [] as) entry
      Join j tvs ps e1 e2
        -> do (e1',as) <- scope (Just []) (bind [(x,V t) | (x,_,t) <- ps] (ruE e1))
              finishJoin j tvs ps e1' (fromMaybe [] as) e2
      JoinRec t ds e
        -> do let group = M.fromList [(joinName d,[]) | d <- ds]
              ds' <- mapM (\d -> (\(e1,_) -> d{ joinBody = e1 }) <$> scope Nothing (local (\re -> re{ reJoins = group }) (bind [(x,V t') | (x,_,t') <- joinParams d] (ruE (joinBody d))))) ds
              JoinRec t ds' <$> local (\re -> re{ reJoins = M.union group (reJoins re) }) (ruE e)
      Jump j ts vs
        -> do vs' <- mapM ruV vs
              ns  <- asks (M.findWithDefault [] j . reJoins)
              rs  <- mapM takeCredit ns
              g   <- asks reGamma
              let described r = case M.lookup r g of
                                  Just (V (VReuse _ _ d)) -> [d]
                                  _ -> [Nothing]
              modify (\s -> s{ rsPassed = M.insertWith (zipWith (++)) j (map (maybe [] described) rs) (rsPassed s) })
              return (Jump j ts (vs' ++ [maybe (NoReuse n Nothing) Var r | (r,n) <- zip rs ns]))
      CaseLit v alts def
        -> do es <- branches [([],e) | e <- map snd alts ++ [def]]
              return (CaseLit v (zip (map fst alts) es) (last es))
      Drop x e
        -> do g <- asks reGamma
              t <- liftE (inferVar g x)
              env <- asks reEnv
              case t of
                V _ -> Drop x <$> ruE e   -- a context, whose block is not reused
                A a -> dropA env a
          where
            dropA env a
              = case boxContents a >>= reuseSize of
                  Right n -> do r <- fresh
                                offer r n (dropReuse x r n) (Drop x) e
                  -- A single-constructor datatype (such as FIP padding) can hide
                  -- a reusable box. Unrolling transfers ownership without copying.
                  Left _ | Right b@(ABox s) <- dataBody env a, Right _ <- reuseSize s
                    -> do let y = child x SRoll
                          g <- asks reGamma
                          reuseChildren (scopeOf (M.keys g)) . Unroll x y <$> bind [(y,A b)] (ruE (Drop y e))
                  Left _ -> Drop x <$> ruE e
      Free r e
        -> do t <- typeOfName r
              case t of
                V (VReuse _ n _) -> offer r n return (Free r) e
                _ -> fail ("free of a non-credit: " ++ show r)
      IsUnique x e1 e2
        -> do g <- asks reGamma
              es <- branchActionsWith True [withGamma (uniqueGamma g x) (ruE e1), sharedDrop x e2]
              return (IsUnique x (es !! 0) (es !! 1))
      IfFull r e1 e2
        -> do es <- branches [([],e1),([],e2)]
              return (IfFull r (es !! 0) (es !! 1))
      UnboxRu v e
        -> do g <- asks reGamma
              g' <- liftE (unboxRuGamma g v)
              UnboxRu v <$> withGamma g' (ruE e)
      CopyRu z r e
        -> do g <- asks reGamma
              g' <- liftE (copyRuGamma g z r)
              CopyRu z r <$> withGamma g' (ruE e)
      AllocRu z r e
        -> do g <- asks reGamma
              g' <- liftE (allocRuGamma g z r)
              AllocRu z r <$> withGamma g' (ruE e)
      Lock z e
        -> do re <- ask
              g' <- liftE (lockGamma (reGamma re) z)
              Lock z <$> withGamma g' (ruE e)
      Ret _ -> plain
      Unreachable _ _ -> plain
      Call _ _ _ -> plain
      App _ _ -> plain
      Gen _ _ -> plain
      Append{} -> plain
      Plug{} -> plain
      CtxCopy{} -> plain
      CastEv{} -> plain
      Total k e -> Total k <$> bind [(k,V VToken)] (ruE e)
      Memoize{} -> plain
      Dup n x e -> Dup n x <$> ruE e
      -- destructuring forms are handled above
      Proj{} -> plain
      CaseV{} -> plain
      IsNull{} -> plain
      CaseA{} -> plain
      SplitA{} -> plain
      IfWhnf{} -> plain
      Deref{} -> plain
      LetCast{} -> plain
      Unroll{} -> plain
      Unbox{} -> plain
      Unscalar{} -> plain
      Unpack{} -> plain
      CaseOpen{} -> plain
  where
    plain = descendE pure ruV (\_ e -> ruE e) expr

-- DropSpec can nest specializations before the original free/jump. Only accept jumps
-- that release this block, so the reserved parameter always has its own source.
passFreed :: Name -> Path -> VExpr -> Maybe VExpr
passFreed j r (Free r' (Jump k ts vs))
  | r == r', j == k = Just (Jump k ts (vs ++ [Var r]))
passFreed j _ (Jump k _ _) | j == k = Nothing
passFreed j r e = descendE Just Just (\_ -> passFreed j r) e

sharedJump :: Name -> Path -> VExpr -> Bool
sharedJump j z (Dup _ _ e) = sharedJump j z e
sharedJump j z (Drop x (Jump k [] [])) = x == z && k == j
sharedJump _ _ _ = False

-- Finish the ordinary credit requests after any source-specific parameters.
finishJoin :: Name -> [TVar] -> [(Path,Mode,VType)] -> VExpr -> Credits -> VExpr -> R VExpr
finishJoin j tvs ps body rs entry
  = do entry' <- local (\re -> re{ reJoins = M.insert j (map snd rs) (reJoins re) }) (ruE entry)
       ds <- gets (M.findWithDefault [] j . rsPassed)
       modify (\s -> s{ rsPassed = M.delete j (rsPassed s) })
       g <- asks reGamma
       let describe d = case nub d of
                          [Just c@(Contents _ v _)] | all (`M.member` g) (foldMap fvV v) -> Just c
                          _ -> Nothing
       return (Join j tvs (ps ++ [(r,Owned,VReuse MaybeEmpty n (describe d)) | ((r,n),d) <- zip rs (ds ++ repeat [])]) body entry')

-- Make a credit available in the continuation; retain the original operation if unused.
offer :: Path -> Int -> (VExpr -> R VExpr) -> (VExpr -> VExpr) -> VExpr -> R VExpr
offer r n use unusedOp e
  = do credits >>= setCredits . ((r,n) :)
       t <- asks (M.findWithDefault (V (VReuse MaybeEmpty n Nothing)) r . reGamma)
       e' <- bind [(r,t)] (ruE e)
       unused <- any ((== r) . fst) <$> credits
       if unused then do spend r
                         return (unusedOp e')
                 else use e'

-- the paper's `[dropru]`, derived from `[if-unique]` and `[unbox-ru]`
dropReuse :: Path -> Path -> Int -> VExpr -> R VExpr
dropReuse x r n e
  = do g <- asks reGamma
       env <- asks reEnv
       s <- liftE (inferAVar g x >>= boxContents)
       let y = child x SContents
           -- as in `DropSpec`, both branches describe the block, so that `FillCredits` can fill it
           desc = Just (Contents (Just (boxTag x)) (Just (Var y)) s)
           -- the contents are read once
           readY = if M.member y g then id else Unbox x y
       body <- dropValue (trivialTy env) fresh (scopeOf (M.keys g)) y (V s) (Ret (Var (child x SCredit)))
       return (readY (Let r (VReuse MaybeEmpty n desc) (IsUnique x (UnboxRu x body)
                                               (Drop x (Ret (NoReuse n desc))))
                        e))

-- every branch starts with the same credits, plus those that earlier branches asked for;
-- credits used in some branch are freed in the others
branches :: [([(Path,Ty)],VExpr)] -> R [VExpr]
branches alts = branchActions [bind bs (ruE e) | (bs,e) <- alts]

-- DropSpec's shared arm only duplicates fields before releasing the tested box. Duplication cannot make that box unique, so do not offer its block for reuse.
-- Stop at any other operation: a release or call could change its reference count.
sharedDrop :: Path -> VExpr -> R VExpr
sharedDrop z (Dup n x e) = Dup n x <$> sharedDrop z e
sharedDrop z (Drop x e) | x == z = Drop x <$> ruE e
sharedDrop _ e = ruE e

branchActions :: [R VExpr] -> R [VExpr]
branchActions = branchActionsWith False

branchActionsWith :: Bool -> [R VExpr] -> R [VExpr]
branchActionsWith unique alts
  = do cs <- credits
       as0 <- asked
       let run _ [] = return []
           run prior (action:rest)
             = do as <- asked
                  let shared = unique && not (null prior)
                      incoming = if shared then [c | c <- cs, fst c `elem` concat prior] else cs
                      avail = incoming ++ (as \\ as0)
                  setCredits avail
                  e' <- local (\re -> re{ reAsk = reAsk re && not shared }) action
                  left <- credits
                  as' <- asked
                  let used = [r | (r,_) <- avail ++ (as' \\ as), r `notElem` map fst left]
                  rs <- run (used:prior) rest
                  return ((e',used):rs)
       rs <- run [] alts
       let usedAny = nub (concatMap snd rs)
       setCredits [c | c <- cs, fst c `notElem` usedAny]
       return [freeAll e [r | r <- usedAny, r `notElem` used] | (e,used) <- rs]
  where
    freeAll e@Unreachable{} _ = e
    freeAll e rs = foldr Free e rs

-- Remove the credit parameters of join points whose jumps all pass empty credits, top down, so
-- that a credit that a body passes on to a nested join point is empty there too. Allocations in
-- an empty credit are fresh, its `free`s vanish, and where it is passed, it is an empty credit
-- of the same type.
emptyCredits :: VExpr -> VExpr
emptyCredits = emptyE M.empty

-- `es`: the credits in scope that are empty, with their types
emptyE :: M.Map Path VType -> VExpr -> VExpr
emptyE es expr
  = case expr of
      Join j tvs ps e1 e0
        -> let e0' = emptyE es e0
               isEmpty (_,_,VReuse{}) vs = all isNoReuse vs
               isEmpty _ _ = False
               gone = zipWith isEmpty ps (transpose (jumpArgs j e0') ++ repeat [])
               keep xs = [x | (x,False) <- zip xs gone]
               es' = M.union (M.fromList [(x,t) | ((x,_,t),True) <- zip ps gone]) es
           in Join j tvs (keep ps) (emptyE es' e1) (substJump j (\ts -> Jump j ts . keep) e0')
      Free r e | M.member r es -> emptyE es e
      IfFull r _ e2 | M.member r es -> emptyE es e2
      _ -> runIdentity (descendE pure (Identity . emptyV es) (\_ e -> Identity (emptyE es e)) expr)
  where
    isNoReuse v = case v of
                    NoReuse _ _ -> True
                    _ -> False

emptyV :: M.Map Path VType -> VVal -> VVal
emptyV es val
  = case val of
      Var r | Just (VReuse _ n p) <- M.lookup r es -> NoReuse n p
      _ -> mapV (emptyA es) (emptyV es) val

emptyA :: M.Map Path VType -> AVal -> AVal
emptyA es val
  = case val of
      BoxAt r v | M.member r es -> Box (emptyV es v)
      Lam ps t e -> Lam ps t (emptyE es e)
      _ -> mapA id (emptyA es) (emptyV es) val

-- values: inner boxes are allocated first

ruV :: VVal -> R VVal
ruV (Context b k) = Context b <$> bind [(nameHole,V (VPtr b))] (ruV k)
ruV v = descendV ruA ruV v

ruA :: AVal -> R AVal
ruA val
  = case val of
      Lam ps r e -> do g <- asks reGamma
                       Lam ps r . fst <$> scope Nothing (withGamma (lamGamma ps e g) (ruE e))
      Box w -> do tw <- typeOfV w
                  w' <- ruV w
                  case reuseSize tw of
                    Right n -> maybe (Box w') (`BoxAt` w') <$> takeCredit n
                    Left _ -> return (Box w')
      _ -> descendA pure ruA ruV val
