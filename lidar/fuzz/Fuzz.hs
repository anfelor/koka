-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------

{- A QuickCheck fuzzer of lidar (see `Plan/FUZZ-PLAN.md`).

    stack run lidar-fuzz -- [-n N] [--seed S] [--size K] [--property P]

  The properties:

  - `gen`: how many generated programs `checkTypes` accepts, and why it rejects the others
    (a statistic of the generator, which never fails);
  - `roundtrip`: printing a generated program (named by its paths) and parsing it back gives
    the program, up to the annotations that the printer omits; and `Annotate` restores them;
  - `roundtrip-lowered`: the same for the lowered programs, which contain the forms that only
    passes produce;
  - `lower`: a program that `checkTypes` accepts lowers without errors;
  - `mutate`: so does a mutant of a generated program that `checkTypes` accepts (`Mutate`).

  QuickCheck shrinks a counterexample with `Shrink`, possibly to one that fails differently;
  `--no-shrink` reports it as generated (shrinking a timeout takes 10 s per step).
  `--sample` prints N generated programs instead, `--check FILE` checks and lowers a
  printed program (a counterexample, say), and `--shrink FILE` shrinks a printed program
  while its lowering fails in the same pass with the same error.
-}
module Main( main ) where

import qualified Data.Map as M
import qualified Data.Set as S
import Data.List( isPrefixOf )
import Control.Monad( unless, join )
import Control.DeepSeq( force )
import Control.Exception( evaluate )
import System.Timeout( timeout )
import System.Environment( getArgs )
import System.Exit( exitFailure )
import Test.QuickCheck
import Test.QuickCheck.Random( mkQCGen )
import Test.QuickCheck.Gen( unGen )
import Lidar
import Lidar.Types( inst )
import Lidar.Passes.Paths( pathsProgram )
import Lidar.Passes.CheckTypes( checkProgram )
import Lidar.Traversal( bindersE, subexprs, lamsV, descendE, mapV, mapA )
import Data.Functor.Identity( Identity(..) )
import Data.Functor.Const( Const(..) )
import Erase( eraseProgram )
import Gen.Expr( genProgram )
import Shrink( shrinkProgram, shrinkWhile )
import Mutate( mutate )

data Args' = Args'{ aCount :: Int, aSeed :: Maybe Int, aSize :: Int, aProps :: [String], aFiles :: [FilePath], aShrinks :: [FilePath], aNoShrink :: Bool }

usage :: String
usage = "usage: lidar-fuzz [-n N] [--seed S] [--size K] [--property gen|roundtrip|roundtrip-lowered|lower|mutate]... [--sample] [--check FILE]... [--shrink FILE]... [--no-shrink]"

parseArgs :: [String] -> Either String Args'
parseArgs = go (Args' 1000 Nothing 30 [] [] [] False)
  where
    go a args
      = case args of
          [] -> Right a{ aProps = if null (aProps a) && null (aFiles a) && null (aShrinks a) then allProps else reverse (aProps a) }
          ("-n" : n : rest) -> go a{ aCount = read n } rest
          ("--seed" : s : rest) -> go a{ aSeed = Just (read s) } rest
          ("--size" : k : rest) -> go a{ aSize = read k } rest
          ("--property" : p : rest) | p `elem` allProps -> go a{ aProps = p : aProps a } rest
          ("--check" : f : rest) -> go a{ aFiles = aFiles a ++ [f] } rest
          ("--shrink" : f : rest) -> go a{ aShrinks = aShrinks a ++ [f] } rest
          ("--no-shrink" : rest) -> go a{ aNoShrink = True } rest
          ("--sample" : rest) -> go a{ aProps = "sample" : aProps a } rest
          _ -> Left usage
    allProps = ["gen", "roundtrip", "roundtrip-lowered", "lower", "mutate"]

main :: IO ()
main
  = do args <- getArgs
       case parseArgs args of
         Left msg -> putStrLn msg >> exitFailure
         Right a -> do oks <- mapM (run a) (aProps a)
                       foks <- mapM checkFile (aFiles a)
                       soks <- mapM shrinkFile (aShrinks a)
                       if and (oks ++ foks ++ soks) then return () else exitFailure

run :: Args' -> String -> IO Bool
run a "sample"
  = do let gen = resize (aSize a) (vectorOf (aCount a) genProgram)
       ps <- maybe (generate gen) (\s -> return (unGen gen (mkQCGen s) (aSize a))) (aSeed a)
       mapM_ (putStrLn . ppr) ps
       return True
run a p
  = do putStrLn ("--- " ++ p)
       let qargs = stdArgs{ maxSuccess = aCount a, maxSize = aSize a, maxDiscardRatio = 20, chatty = True
                          , replay = fmap (\s -> (mkQCGen s, 0)) (aSeed a) }
       r <- quickCheckWithResult qargs ((if aNoShrink a then noShrinking else id) (property' p))
       return (isSuccess r)
  where
    property' name
      = case name of
          "gen" -> property prop_gen
          "roundtrip" -> property prop_roundTrip
          "roundtrip-lowered" -> property prop_roundTripLowered
          "mutate" -> property prop_mutate
          _ -> property prop_lower

-- Check a printed program (a counterexample, say): parse and annotate it, then report the
-- errors of the input check, of the full check after `pathsProgram` (with the program it
-- checked), and of the lowering (with the program after the failing pass).
checkFile :: FilePath -> IO Bool
checkFile f
  = do s <- readFile f
       putStrLn ("--- " ++ f)
       case parseProgram M.empty M.empty M.empty s of
         Left err -> putStrLn ("parse error: " ++ err) >> return False
         Right q -> do let (p,msgs) = annotateProgram q
                           p' = pathsProgram p
                           (lowered,errs,_) = lowerProgram options p
                       report "annotate" (concatMap snd msgs)
                       report "checkTypes" (checkTypes p)
                       report "checkProgram after paths" (checkProgram p')
                       unless (null (checkProgram p')) (putStrLn (ppr p'))
                       report "lowerProgram" [pass ++ ": " ++ err | (pass,err) <- errs]
                       unless (null errs) (putStrLn (ppr lowered))
                       return (null errs)
  where
    report what errs = putStrLn (what ++ ": " ++ if null errs then "ok" else unlines ("" : errs))

-- Shrink a printed program while its lowering fails in the same pass with the same error, and
-- print the result.
shrinkFile :: FilePath -> IO Bool
shrinkFile f
  = do s <- readFile f
       putStrLn ("--- shrinking " ++ f)
       case parseProgram M.empty M.empty M.empty s of
         Left err -> putStrLn ("parse error: " ++ err) >> return False
         Right q -> do let p = fst (annotateProgram q)
                       mbkey <- failure p
                       case mbkey of
                         Nothing -> putStrLn "the program does not fail to lower" >> return False
                         Just key -> do p' <- shrinkWhile (fmap (== Just key) . failure) p
                                        putStrLn (ppr p')
                                        putStrLn (fst key ++ ": " ++ snd key)
                                        return True
  where
    -- the pass and the error (without its definition and details) of the first failure to
    -- lower a program that `checkTypes` accepts, within 10 seconds
    failure p
      | not (null (checkTypes p)) = return Nothing
      | otherwise = fmap join (timeout 10000000 (evaluate (force (firstError p))))
    firstError p = case lowerProgram options p of
                     (_, (pass,err) : _, _) -> Just (pass, kind err)
                     _ -> Nothing
    kind err = takeWhile (/= ':') (drop 2 (dropWhile (/= ':') err))

--------------------------------------------------------------------------
-- Properties
--------------------------------------------------------------------------

-- a program, shown in counterexamples as it prints
newtype Prog = Prog Program

instance Show Prog where
  show (Prog p) = ppr p

instance Arbitrary Prog where
  arbitrary = Prog <$> genProgram
  shrink (Prog p) = map Prog (shrinkProgram p)

options :: Options
options = Options{ optReuse = True, optClosed = True, optPeephole = True
                 , optLazies = Lazies M.empty S.empty M.empty, optCheckBetween = True
                 , optFoldable = chosen 2, optExtractable = chosen 3
                 , optAssumeUnreachable = True }
  where
    -- every k-th function by the characters of its stem: a subset that varies between
    -- programs, but follows from the program, so that `--check` and `--shrink` reproduce it
    -- (all generated functions are pure, as there are no tokens)
    chosen k f = sum (map fromEnum (nameStem f)) `mod` k == (0 :: Int)

prop_gen :: Prog -> Property
prop_gen (Prog p)
  = let errs = checkTypes p
    in tabulate "checkTypes" [maybe "accepted" kind (firstError errs)] $
       tabulate "forms" (forms p) $
       property True
  where
    firstError errs = case errs of
                        e:_ -> Just e
                        [] -> Nothing
    -- the error without the name of its definition and the types it mentions
    kind e = takeWhile (/= ':') (drop 2 (dropWhile (/= ':') (dropWhile (/= ' ') e)))

prop_roundTrip :: Prog -> Property
prop_roundTrip (Prog p0)
  = let p = pathsProgram p0
    in within 10000000 $ classify (null (checkTypes p0)) "well-typed" (roundTrip p)

prop_roundTripLowered :: Prog -> Property
prop_roundTripLowered (Prog p)
  = null (checkTypes p) ==>
    within 10000000 $
    let (q,errs,_) = lowerProgram options p
    in classify (not (null errs)) "lowering failed" (roundTrip q)

prop_lower :: Prog -> Property
prop_lower (Prog p)
  = null (checkTypes p) ==>
    within 10000000 $
    let (_,errs,_) = lowerProgram options p
    in counterexample (unlines [pass ++ ": " ++ err | (pass,err) <- errs]) (null errs)

-- A mutant that `checkTypes` accepts, with the kinds of its mutations; generation tries a few
-- mutants of one program, as most are rejected.
data Mutant = Mutant Program [String]

instance Show Mutant where
  show (Mutant p ks) = "mutations: " ++ show ks ++ "\n" ++ ppr p

instance Arbitrary Mutant where
  arbitrary = do p <- genProgram
                 tries <- vectorOf 20 (mutate p)
                 return (case [(q,ks) | (q,ks) <- tries, q /= p, null (checkTypes q)] of
                           (q,ks) : _ -> Mutant q ks
                           [] -> Mutant p [])
  shrink (Mutant p ks) = [Mutant q ks | q <- shrinkProgram p]

prop_mutate :: Mutant -> Property
prop_mutate (Mutant p ks)
  = not (null ks) && null (checkTypes p) ==>
    tabulate "mutations" ks $
    within 10000000 $
    let (_,errs,_) = lowerProgram options p
    in counterexample (unlines [pass ++ ": " ++ err | (pass,err) <- errs]) (null errs)

-- Printing and parsing back gives the program, up to the omitted annotations (compared by `show`,
-- which also shows the names of constructors and fields that `Eq` ignores, and `NaN`); the text
-- is the same; and `Annotate` restores the annotations of a well-typed program.
roundTrip :: Program -> Property
roundTrip p
  = let s = ppr p
    in case parseProgram M.empty M.empty M.empty s of
         Left err -> counterexample ("parse error: " ++ err ++ "\n" ++ numberLines s) False
         Right q -> counterexample ("printed:\n" ++ numberLines s) $
                    conjoin [ parsedBack (eraseProgram p) q
                            , same "printed again" s (ppr q)
                            , annotated q ]
  where
    parsedBack e q
      | show e /= show q && e == q && relabelled = label "one path bound with different labels" True
      | otherwise = same "parsed program /= erased program" (show e) (show q)
    -- A definition binds one path twice with different labels: the printer prints them alike, as
    -- paths compare by tag and index (by design).
    relabelled = any (clash . binders) (progDefs p)
    clash xs = or [show x /= show y | x <- xs, y <- xs, x == y]
    binders d = [x | DefFun{ defArgs = ps } <- [d], (x,_,_) <- ps] ++ bindersE (defBody d)
    -- A scrutinee that is not a variable and whose type does not follow from it (an injection,
    -- say) has no type in the printed program: `Annotate` cannot restore it (by design).
    annotated q
      | not (null (checkProgram p)) = property True
      | any (any (isPrefixOf "a destructuring of a value of an unknown type") . snd) msgs = label "scrutinee without a type" True
      -- annotations are types, whose labels do not matter (`Eq` ignores them)
      | otherwise = counterexample ("annotate messages: " ++ show msgs)
                      (if normal p == normal q' then property True else same "annotated /= program" (show p) (show q'))
      where (q',msgs) = annotateProgram q

-- the program for `Eq`, with each `NaN` replaced by 0 (`NaN /= NaN`) and the bound type
-- variables of `Ptr` annotations renamed to negative numbers (`Annotate` chooses fresh ones)
normal :: Program -> Program
normal prog = prog{ progDefs = map def (progDefs prog) }
  where
    def d = case d of
              DefFun f tvs ps q r e inl pa -> DefFun f tvs ps q r (goE e) inl pa
              DefVal x tvs ini t e -> DefVal x tvs ini t (goE e)
    goE e = case e of
              CaseLit v alts d -> CaseLit (goV v) [(lit l, goE b) | (l,b) <- alts] (goE d)
              _ -> runIdentity (descendE pure (Identity . goV) (\_ -> Identity . goE) e)
    goV v = case v of
              Lit l -> Lit (lit l)
              Ptr (AForall bs t) a -> Ptr (AForall bs' (inst bs (map AVar bs') t)) (goA a)
                where bs' = [-1, -2 .. negate (length bs)]
              _ -> mapV goA goV v
    goA a = case a of
              Lam ps r e -> Lam ps r (goE e)
              _ -> mapA id goA goV a
    lit l = case l of
              LitFloat x | isNaN x -> LitFloat 0
              _ -> l

-- two strings are the same, or the context of their first difference
same :: String -> String -> String -> Property
same what s1 s2
  = counterexample (what ++ " at " ++ show i ++ ":\n  expected: " ++ around s1 ++ "\n  actual  : " ++ around s2) (s1 == s2)
  where
    i = length (takeWhile id (zipWith (==) s1 s2))
    around s = take 300 (drop (i - 150) s)

numberLines :: String -> String
numberLines s = unlines [pad (show n) ++ "  " ++ l | (n,l) <- zip [1 :: Int ..] (lines s)]
  where pad x = replicate (4 - length x) ' ' ++ x

-- the forms of a program's expressions
forms :: Program -> [String]
forms p = concatMap (go . defBody) (progDefs p)
  where
    go e = takeWhile (/= ' ') (show e) : concatMap go (subexprs e ++ lams e)
    lams e = concat [getConst (lamsV (\_ _ b -> Const [b]) v) | v <- values e]
    values e = case e of
                 Ret v -> [v]
                 Call _ _ vs -> vs
                 App _ vs -> vs
                 Jump _ _ vs -> vs
                 _ -> []
