{-# LANGUAGE OverloadedStrings #-}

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
  ( Flat (..),
    flatTypes,
    flatName,
    joinFlat,
    paramTypes,
    flatWidth,
    sizeOf,
    alignOf,
    fieldOffsets,
    maxFlatParams,
    paramWords,
    spills,
    crosses,
    witCases,
    nameVariants,
    discriminantSize,
    payloadOffset,
  )
where

import Compiler.Types
import Data.Map qualified as M
import Data.Set qualified as S

-- | One core value a flattened type is made of.
data Flat = FlatI32 | FlatI64 | FlatF64
  deriving (Eq, Show)

flatName :: Flat -> String
flatName = \case
  FlatI32 -> "i32"
  FlatI64 -> "i64"
  FlatF64 -> "f64"

-- | The core values a type flattens to, in order.
--
-- A variant is its discriminant, then one word for each position of its
-- widest case. Two cases that put different types at one position share the
-- ABI's join of them: an i32 and an f64 meet as an i64, which holds the
-- i32 zero-extended and the f64's bits.
flatTypes :: TypeTable -> Ty -> [Flat]
flatTypes table = \case
  TNamed name args -> maybe [] (flatTypes table) (expand table name args)
  TVariant cases -> FlatI32 : foldr (joinAll . flatTypes table . snd) [] cases
  TUnit -> []
  TString -> [FlatI32, FlatI32]
  TArray _ -> [FlatI32, FlatI32]
  TRecord fields -> concatMap (flatTypes table . snd) fields
  TFloat -> [FlatF64]
  TInt64 -> [FlatI64]
  _ -> [FlatI32]
  where
    joinAll (a : as) (b : bs) = joinFlat a b : joinAll as bs
    joinAll as [] = as
    joinAll [] bs = bs

-- | Where two cases put different core types at one position.
joinFlat :: Flat -> Flat -> Flat
joinFlat a b
  | a == b = a
  | otherwise = FlatI64

-- | The core parameters a parameter of this type takes: its words, or one
-- pointer when it spills.
paramTypes :: TypeTable -> Ty -> [Flat]
paramTypes table ty = if spills table ty then [FlatI32] else flatTypes table ty

-- | How many core values a type flattens to.
flatWidth :: TypeTable -> Ty -> Int
flatWidth table = length . flatTypes table

-- | How many bytes a type takes in linear memory.
sizeOf :: TypeTable -> Ty -> Int
sizeOf table ty = case ty of
  TNamed name args -> maybe 0 (sizeOf table) (expand table name args)
  -- The discriminant, the payload of the biggest case after it, and the
  -- whole rounded up to the variant's alignment.
  TVariant cases ->
    roundUp
      (alignOf table ty)
      (payloadOffset table cases + maximum (0 : map (sizeOf table . snd) cases))
  TUnit -> 0
  -- A bool is one byte in memory, though it flattens to a whole word.
  TBool -> 1
  TString -> 8
  TArray _ -> 8
  TFloat -> 8
  TInt64 -> 8
  TRecord fields -> roundUp (alignOf table ty) (end (fieldOffsets table fields))
  _ -> 4
  where
    end [] = 0
    end offsets = maximum [at + sizeOf table fieldType | (_, fieldType, at) <- offsets]

alignOf :: TypeTable -> Ty -> Int
alignOf table = \case
  TNamed name args -> maybe 1 (alignOf table) (expand table name args)
  TVariant cases -> max (discriminantSize cases) (caseAlign table cases)
  TUnit -> 1
  TBool -> 1
  TString -> 4
  TArray _ -> 4
  TFloat -> 8
  TInt64 -> 8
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

-- | How many bytes the discriminant of a variant takes: one byte while there
-- are at most 256 cases, two up to 65536, and four after that.
discriminantSize :: [(Label, Ty)] -> Int
discriminantSize cases
  | length cases <= 256 = 1
  | length cases <= 65536 = 2
  | otherwise = 4

-- | The alignment of the most demanding payload. A case with none asks for
-- nothing.
caseAlign :: TypeTable -> [(Label, Ty)] -> Int
caseAlign table cases = maximum (1 : map (alignOf table . snd) cases)

-- | Where a variant's payload starts: after the discriminant, at the
-- alignment every case's payload is happy with. Every case starts there.
payloadOffset :: TypeTable -> [(Label, Ty)] -> Int
payloadOffset table cases = roundUp (caseAlign table cases) (discriminantSize cases)

-- | A variant's cases in the order WIT numbers them, or 'Nothing' when the
-- type is not a variant a declaration names.
--
-- A declared variant keeps the order it was declared in. @option@ is WIT's
-- own @option@, which puts @none@ first, so its order is WIT's and not the
-- declaration's.
witCases :: TypeTable -> Ty -> Maybe [(Label, Ty)]
witCases table = \case
  TNamed name [held]
    | name == tdName optionType -> Just [(Label "None", TUnit), (Label "Some", held)]
  TNamed name args -> case expand table name args of
    Just (TVariant cases) -> Just cases
    Just inner@(TNamed {}) -> witCases table inner
    _ -> Nothing
  _ -> Nothing

-- | Give every closed variant in a type the name of the declaration it came
-- from.
--
-- Inference types a declared variant by its cases, so the answer of a
-- program has lost the name WIT needs. A case belongs to one declaration,
-- so the first case finds it, and matching the declared payloads against
-- these says what the declaration's parameters are. A variant no
-- declaration has is left as it is, and does not cross.
nameVariants :: TypeTable -> Ty -> Ty
nameVariants table = go
  where
    go ty = case ty of
      TVariant cases@((first, _) : _)
        | Just (name, params, declared) <- declaring first,
          map fst cases `sameSet` map fst declared ->
            let solved = foldl (solve cases) M.empty declared
             in case traverse (`M.lookup` solved) params of
                  Just args -> TNamed name args
                  Nothing -> TVariant [(label, go held) | (label, held) <- cases]
      TVariant cases -> TVariant [(label, go held) | (label, held) <- cases]
      TRecord fields -> TRecord [(label, go held) | (label, held) <- fields]
      TArray held -> TArray (go held)
      TNamed name args -> TNamed name (map go args)
      other -> other
    declaring label =
      case [ (name, params, cases)
           | (name, (params, TVariant cases)) <- M.toList table,
             label `elem` map fst cases
           ] of
        (found : _) -> Just found
        [] -> Nothing
    sameSet a b = all (`elem` b) a && all (`elem` a) b
    -- What a declared payload says each parameter is, read off the payload
    -- this variant has.
    solve cases known (label, declaredPayload) = case lookup label cases of
      Just actual -> match known declaredPayload (go actual)
      Nothing -> known
    match known declared actual = case (declared, actual) of
      (TVar param, _) -> M.insertWith (\_ old -> old) param actual known
      (TNamed a as, TNamed b bs) | a == b -> foldl (\k (x, y) -> match k x y) known (zip as bs)
      (TRecord xs, TRecord ys) -> foldl (\k ((_, x), (_, y)) -> match k x y) known (zip xs ys)
      (TArray x, TArray y) -> match known x y
      _ -> known

roundUp :: Int -> Int -> Int
roundUp to n = ((n + to - 1) `div` to) * to

-- | The canonical ABI stops flattening after this many words and spills to
-- memory instead: the parameter is written down the way a result is, and
-- the call takes where.
maxFlatParams :: Int
maxFlatParams = 16

-- | Whether a parameter of this type goes through memory.
spills :: TypeTable -> Ty -> Bool
spills table ty = flatWidth table ty > maxFlatParams

-- | How many core parameters a parameter of this type takes: its words, or
-- one pointer when it spills.
paramWords :: TypeTable -> Ty -> Int
paramWords table ty = if spills table ty then 1 else flatWidth table ty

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
    -- A name is seen with its arguments: option<scene> holding an
    -- option<item> is two types, and neither mentions itself.
    go seen ty = case ty of
      TNamed name args
        | (name, args) `S.member` seen -> False
        | otherwise -> case expand table name args of
            -- A declared variant crosses as a WIT variant, so long as every
            -- payload can, and no case that holds a variant of its own has a
            -- word the cases join into another type. That variant's words
            -- are one block, and one of them cannot be converted alone.
            Just (TVariant cases) ->
              all (go (S.insert (name, args) seen) . snd) cases
                && not (any (\(_, payload) -> holdsVariant payload && converted payload) cases)
              where
                joined = drop 1 (flatTypes table (TVariant cases))
                converted payload = or (zipWith (/=) (flatTypes table payload) joined)
            Just inner -> go (S.insert (name, args) seen) inner
            Nothing -> False
      TUnit -> True
      TInt -> True
      TBool -> True
      TString -> True
      TChar -> True
      TFloat -> True
      TInt64 -> True
      TRecord fields ->
        all (go seen . snd) fields
      -- A variant nothing declares has no name for WIT to give it, and an
      -- open one has no set of cases at all.
      TVariant _ -> False
      -- An array is a WIT list: a pointer and a length, with its values one
      -- after another in memory. A record in one is in memory, so it is not
      -- flattened and its width does not count.
      TArray held -> go seen held || inMemory seen held
      TConstrained inner _ -> go seen inner
      TVar _ -> False
      TApply {} -> False
      TFun {} -> False
    holdsVariant ty = case ty of
      TNamed name args
        | Just _ <- witCases table ty -> True
        | otherwise -> maybe False holdsVariant (expand table name args)
      TRecord fields -> any (holdsVariant . snd) fields
      _ -> False
    -- A record too wide to flatten can still be written into memory.
    inMemory seen = \case
      TRecord fields -> all (\(_, ty) -> go seen ty || inMemory seen ty) fields
      TNamed name args
        | (name, args) `S.member` seen -> False
        | otherwise -> maybe False (inMemory (S.insert (name, args) seen)) (expand table name args)
      _ -> False
