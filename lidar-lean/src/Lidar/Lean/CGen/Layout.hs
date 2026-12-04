------------------------------------------------------------------------------
-- Copyright 2026, Anton Lorenzen
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------
{-|
The representation of lidar's types in Lean's runtime (@lean.h@).

Every pointer @A*@ is a @lean_object*@: a constructor object, a unit alternative or a scalar
boxed by @lean_box@, a closure, or one of the runtime's own objects (@Nat@, @String@, arrays).
An unboxed value is a list of /leaves/ (@leanLeaves@), each held in a C local: a
product has one per leaf, @𝟙@ and the effect token have none. A credit is the block it holds,
or @NULL@ if it is empty.

Lean's scalars are unsigned (a @char@ is a @uint32_t@); Lean has no signed raw types.

Lean has no value sums, except enumerations, so a value sum has a layout of lidar-lean's own: a
tag, then slots. The tag is a scalar of the size Lean gives an enumeration of the alternatives.
Each kind of leaf has as many slots as the alternative with the most leaves of that kind, and the
j-th leaf of that kind of an alternative is in the j-th slot of the kind. The slots that the
alternative does not use hold @lean_box(0)@, @NULL@ or @0@, so dup and drop need no tag. An
enumeration has no slots.

A box @Box V@ with tag i is a constructor object with tag i (Lean's @cidx@), whose fields are the
leaves of V in Lean's order (@getCtorLayout@ in Lean's @ToImpureType.lean@): the objects, then
the @usize@ fields, then the other scalars by decreasing size, each group in the order of V.
A box with more objects than a constructor object holds (@LEAN_MAX_CTOR_NUM_OBJS@) keeps the
first 254 and links to a chain of spill objects (constructor objects with tag 0) in its last
object field; each spill object holds the next 254 objects and links to the next one, except the
last, which holds the rest (@spilled@ fields in Lean's @ToImpureType.lean@).
-}
module Lidar.Lean.CGen.Layout
  ( Leaf(..), leanLeaves, cType
  , SumLayout(..), sumLayout, injLeaves, altLeaves
  , Slot(..), Payload(..), payload, allocCtor, readSlot, writeSlot, allocSpills, releaseSpills
  , boxScalar, unboxScalar, scalarSize
  ) where

import qualified Data.Map as M
import Data.List( nub )
import Data.Maybe( isJust )
import Lidar.Syntax
import Lidar.Layout( leaves )

-- | The representation of a leaf.
data Leaf = LObj          -- ^ a @lean_object*@
          | LCredit       -- ^ a block, or @NULL@
          | LScalar Raw   -- ^ an unsigned scalar or a float
          deriving (Eq, Show)

-- | The leaves of a value in Lean's runtime: those of @Lidar.Layout.leaves@, with a value sum as
-- its tag and slots. Each leaf has its type, except the tag and slots of a sum.
leanLeaves :: VType -> Either String [(Leaf, Maybe VType)]
leanLeaves t = concat <$> mapM leafOf (leaves t)

leafOf :: VType -> Either String [(Leaf, Maybe VType)]
leafOf t
  = case t of
      VPtr _ -> one LObj
      VCell _ _ -> one LObj
      VRaw r | isJust (leanScalar r) -> one (LScalar r)
      VReuse{} -> one LCredit
      VSum ts -> do l <- sumLayout ts
                    return [(x,Nothing) | x <- LScalar (sumTag l) : sumSlots l]
      _ -> Left ("no representation in Lean's runtime for a leaf of type " ++ show t)
  where one l = Right [(l, Just t)]

-- | The layout of a value sum: its tag, its slots, and for each alternative the slot of each of
-- its leaves.
data SumLayout = SumLayout{ sumTag :: Raw, sumSlots :: [Leaf], sumAlts :: [[Int]] }

sumLayout :: [(Con,VType)] -> Either String SumLayout
sumLayout ts
  = do alts <- mapM (fmap (map fst) . leanLeaves . snd) ts
       let kinds = nub (concat alts)
           count k ls = length (filter (== k) ls)
           slots = [k | k <- kinds, _ <- [1 .. maximum (map (count k) alts)]]
           first k = length (takeWhile (/= k) slots)
           slotsOf ls = [first k + count k (take i ls) | (i,k) <- zip [0..] ls]
       return (SumLayout (enumRaw (length ts)) slots (map slotsOf alts))

-- | The leaves of the injection into alternative i of a value with the given leaves, after the tag.
injLeaves :: SumLayout -> Int -> [String] -> [String]
injLeaves l i es = [maybe (filler k) id (lookup j (zip (sumAlts l !! i) es)) | (j,k) <- zip [0..] (sumSlots l)]
  where filler k = case k of
                     LObj -> "lean_box(0)"
                     LCredit -> "NULL"
                     LScalar _ -> "0"

-- | The leaves of alternative i, from the leaves of a sum after the tag.
altLeaves :: SumLayout -> Int -> [String] -> [String]
altLeaves l i es = map (es !!) (sumAlts l !! i)

-- the scalar of an enumeration with n constructors, as Lean's `toImpureType`
enumRaw :: Int -> Raw
enumRaw n
  | n < 256   = RInt (IntType Unsigned W8)
  | n < 65536 = RInt (IntType Unsigned W16)
  | otherwise = RInt (IntType Unsigned W32)

-- Lean's scalar of a raw type: its C type, its size as a field of a constructor (Nothing for a
-- `usize` field), and the suffix of its accessors (`lean_ctor_get_uint32`)
leanScalar :: Raw -> Maybe (String, Maybe Int, String)
leanScalar r
  = case r of
      RInt (IntType Unsigned WSize) -> Just ("size_t", Nothing, "usize")
      RInt (IntType Unsigned w) | w /= WPtr -> Just (rawName r ++ "_t", Just (widthBits w `div` 8), rawName r)
      RChar    -> Just ("uint32_t", Just 4, "uint32")
      RFloat64 -> Just ("double", Just 8, "float")
      RFloat32 -> Just ("float", Just 4, "float32")
      _        -> Nothing

-- the scalar of a leaf, which `leanLeaves` only gives for Lean's scalars
scalarOf :: Raw -> (String, Maybe Int, String)
scalarOf r = maybe (error ("Lidar.Lean.CGen.Layout: no scalar in Lean's runtime for " ++ show r)) id (leanScalar r)

cType :: Leaf -> String
cType l
  = case l of
      LObj -> "lean_object*"
      LCredit -> "lean_object*"
      LScalar r -> let (c,_,_) = scalarOf r in c

scalarSize :: Raw -> Maybe Int
scalarSize r = let (_,n,_) = scalarOf r in n

accessor :: Raw -> String
accessor r = let (_,_,a) = scalarOf r in a

-- | Where a leaf of a payload is: an object field, an object field of the spill object at a
-- depth, a @usize@ field (by index among them), or a scalar field at a byte offset after the
-- objects and @usize@ fields.
data Slot = SObj Int | SSpill Int Int | SUSize Int | SScalar Raw Int

-- | The layout of the payload of a constructor object: the numbers of object and @usize@
-- fields, the size of the other scalars, the slot of each leaf, and the number of object fields
-- of each spill object, by depth.
data Payload = Payload{ plObjs :: Int, plUSize :: Int, plScalars :: Int, plSlots :: [Slot], plSpills :: [Int] }

maxCtorObjs, spillLink :: Int
maxCtorObjs = 255
spillLink = maxCtorObjs - 1

payload :: [Leaf] -> Either String Payload
payload ls
  | LCredit `elem` ls = Left "a credit in a constructor object"
  | otherwise = Right (Payload (if spills == 0 then nobjs else maxCtorObjs) (length usizes) (sum (map snd scalars))
                               (map (slots M.!) (map fst indexed))
                               [if d < spills then maxCtorObjs else nobjs - spills * spillLink | d <- [1 .. spills]])
  where
    nobjs = length objs
    spills = if nobjs <= maxCtorObjs then 0 else (nobjs - 1) `div` spillLink
    objSlot j | spills == 0 = SObj j
              | otherwise = case j `divMod` spillLink of
                              (0,i) -> SObj i
                              (d,i) -> SSpill d i
    indexed = zip [0 :: Int ..] ls
    objs = [i | (i,LObj) <- indexed]
    usizes = [i | (i,LScalar r) <- indexed, scalarSize r == Nothing]
    -- by decreasing size, each size in leaf order
    scalars = [(i,n) | n <- [8,4,2,1], (i,LScalar r) <- indexed, scalarSize r == Just n]
    scalarRaw i = case ls !! i of { LScalar r -> r; _ -> RInt (IntType Unsigned W8) }
    slots = M.fromList (zip objs (map objSlot [0..]) ++ zip usizes (map SUSize [0..])
                        ++ [(i,SScalar (scalarRaw i) off) | ((i,_),off) <- zip scalars (scanl (+) 0 (map snd scalars))])

-- | A fresh constructor object with the given tag for the payload.
allocCtor :: Int -> Payload -> String
allocCtor tag pl = "lean_alloc_ctor(" ++ show tag ++ ", " ++ show (plObjs pl) ++ ", " ++ scalarArea pl ++ ")"
  where scalarArea p = "sizeof(size_t)*" ++ show (plUSize p) ++ " + " ++ show (plScalars p)

-- the byte offset of a scalar field, as Lean's `lean_ctor_get_uint8` takes it
scalarOffset :: Payload -> Int -> String
scalarOffset pl off = "sizeof(void*)*" ++ show (plObjs pl + plUSize pl) ++ " + " ++ show off

-- | The value of a slot of the constructor object @o@.
readSlot :: Payload -> String -> Slot -> String
readSlot pl o s
  = case s of
      SObj i -> "lean_ctor_get(" ++ o ++ ", " ++ show i ++ ")"
      SSpill d i -> "lean_ctor_get(" ++ spillAt o d ++ ", " ++ show i ++ ")"
      SUSize i -> "lean_ctor_get_usize(" ++ o ++ ", " ++ show (plObjs pl + i) ++ ")"
      SScalar r off -> "lean_ctor_get_" ++ accessor r ++ "(" ++ o ++ ", " ++ scalarOffset pl off ++ ")"

-- | The statement that writes @v@ into a slot of the constructor object @o@.
writeSlot :: Payload -> String -> Slot -> String -> String
writeSlot pl o s v
  = case s of
      SObj i -> "lean_ctor_set(" ++ o ++ ", " ++ show i ++ ", " ++ v ++ ");"
      SSpill d i -> "lean_ctor_set(" ++ spillAt o d ++ ", " ++ show i ++ ", " ++ v ++ ");"
      SUSize i -> "lean_ctor_set_usize(" ++ o ++ ", " ++ show (plObjs pl + i) ++ ", " ++ v ++ ");"
      SScalar r off -> "lean_ctor_set_" ++ accessor r ++ "(" ++ o ++ ", " ++ scalarOffset pl off ++ ", " ++ v ++ ");"

-- the spill object at depth d of the constructor object o (o itself at depth 0)
spillAt :: String -> Int -> String
spillAt o 0 = o
spillAt o d = "lean_ctor_get(" ++ spillAt o (d-1) ++ ", " ++ show spillLink ++ ")"

-- | The statements that give the constructor object @o@ fresh spill objects, before its slots
-- are written.
allocSpills :: Payload -> String -> [String]
allocSpills pl o
  = [ "lean_ctor_set(" ++ spillAt o (d-1) ++ ", " ++ show spillLink ++ ", lean_alloc_ctor(0, " ++ show n ++ ", 0));"
    | (d,n) <- zip [1..] (plSpills pl) ]

-- | The statements that release the spill objects of the unique constructor object @o@ whose
-- contents were read out without changing reference counts, when its block becomes a credit
-- (@lt_release_spills@).
releaseSpills :: Payload -> String -> [String]
releaseSpills pl o
  | null (plSpills pl) = []
  | otherwise = ["lt_release_spills(" ++ spillAt o 1 ++ ");"]

-- | Lean's box of a scalar (@Scalar raw@): immediate for small integers, an object otherwise.
boxScalar :: Raw -> String -> String
boxScalar r e = "lean_box" ++ boxSuffix r ++ "(" ++ e ++ ")"

-- | The scalar in a box; the box is not consumed.
unboxScalar :: Raw -> String -> String
unboxScalar r e = "lean_unbox" ++ boxSuffix r ++ "(" ++ e ++ ")"

boxSuffix :: Raw -> String
boxSuffix r
  = case scalarSize r of
      Just n | n <= 2 -> ""
      _ -> "_" ++ accessor r
