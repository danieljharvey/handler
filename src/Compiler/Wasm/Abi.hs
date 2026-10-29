-- | How a value is laid out when it leaves the GC heap.
--
-- The canonical ABI carries a value in one of two ways, and which one it uses
-- depends on how many machine words the value needs.
--
-- * A __parameter__ is flattened. A record becomes its fields, in order, and
--   a string or a list becomes a pointer and a length. Only what a string or
--   a list holds goes into memory.
-- * A __result__ wider than one word goes through linear memory. An export
--   writes the value and hands back where it put it; an import is handed a
--   pointer and writes into that.
--
-- Every number here was measured against @wasm-tools@ rather than read off a
-- specification. See the roadmap.
module Compiler.Wasm.Abi
  ( flatWidth,
    sizeOf,
    alignOf,
    fieldOffsets,
    maxFlatParams,
    crosses,
  )
where

import Compiler.Types
import Data.Set qualified as S

-- | How many @i32@ values a type flattens to.
flatWidth :: TypeTable -> Ty -> Int
flatWidth table = \case
  TNamed name args -> maybe 0 (flatWidth table) (expand table name args)
  TVariant _ -> 0
  TUnit -> 0
  TString -> 2
  TArray _ -> 2
  TRecord fields -> sum (map (flatWidth table . snd) fields)
  _ -> 1

-- | How many bytes a type takes in linear memory.
sizeOf :: TypeTable -> Ty -> Int
sizeOf table ty = case ty of
  TNamed name args -> maybe 0 (sizeOf table) (expand table name args)
  TVariant _ -> 0
  TUnit -> 0
  TString -> 8
  TArray _ -> 8
  TRecord fields -> roundUp (alignOf table ty) (end (fieldOffsets table fields))
  _ -> 4
  where
    end [] = 0
    end offsets = maximum [at + sizeOf table fieldType | (_, fieldType, at) <- offsets]

alignOf :: TypeTable -> Ty -> Int
alignOf table = \case
  TNamed name args -> maybe 1 (alignOf table) (expand table name args)
  TVariant _ -> 1
  TUnit -> 1
  TString -> 4
  TArray _ -> 4
  TRecord [] -> 1
  TRecord fields -> maximum (map (alignOf table . snd) fields)
  _ -> 4

-- | Where each field sits, in declaration order.
--
-- A field starts at the next offset its own type is happy with, which is what
-- @{ at: point, tag: s32 }@ putting @tag@ at 8 confirmed.
fieldOffsets :: TypeTable -> [(Label, Ty)] -> [(Label, Ty, Int)]
fieldOffsets table = go 0
  where
    go _ [] = []
    go at ((name, ty) : rest) =
      let start = roundUp (alignOf table ty) at
       in (name, ty, start) : go (start + sizeOf table ty) rest

roundUp :: Int -> Int -> Int
roundUp to n = ((n + to - 1) `div` to) * to

-- | The canonical ABI stops flattening after this many words and spills to
-- memory instead. Nothing here spills, so a wider value is refused.
maxFlatParams :: Int
maxFlatParams = 16

-- | Whether a value of this type can leave at all.
--
-- A function cannot: there is no way to hand a closure to a host. A record
-- can, so long as everything in it can and it is not so wide that the ABI
-- would spill it.
-- A type that mentions itself is refused before anything here walks it, so
-- 'sizeOf' and the rest never see a cycle.
crosses :: TypeTable -> Ty -> Bool
crosses table = go mempty
  where
    go seen ty = case ty of
      TNamed name args
        | name `S.member` seen -> False
        | otherwise ->
            maybe False (go (S.insert name seen)) (expand table name args)
      TUnit -> True
      TInt -> True
      TBool -> True
      TString -> True
      TRecord fields ->
        all (go seen . snd) fields && flatWidth table ty <= maxFlatParams
      -- A variant would need a discriminant and a payload wide enough for
      -- every case, and the ABI joins those in a way nothing here does yet.
      TVariant _ -> False
      -- An array is a WIT list: a pointer and a length, with its values one
      -- after another in memory. A record in one is in memory, so it is not
      -- flattened and its width does not count.
      TArray held -> go seen held || inMemory seen held
      TVar _ -> False
      TFun {} -> False
    -- A record too wide to flatten can still be written into memory.
    inMemory seen = \case
      TRecord fields -> all (\(_, ty) -> go seen ty || inMemory seen ty) fields
      TNamed name args
        | name `S.member` seen -> False
        | otherwise -> maybe False (inMemory (S.insert name seen)) (expand table name args)
      _ -> False
