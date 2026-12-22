{-# LANGUAGE OverloadedStrings #-}

-- | The defunctionalised machine, written as a WasmGC module.
--
-- This is a transcription. Every block of "Compiler.Machine.Types" becomes
-- one Wasm function. A block of one argument has the @$Code@ type, and one
-- of @n@ arguments the @$Code<n>@ type, so a block can @return_call_ref@
-- another and the native stack never grows. The registers
-- a block reads are its parameters, its locals are Wasm locals, and its
-- environment is a GC array read by index.
--
-- Effects and operations get a small integer each, so the handler search
-- compares an @i32@ and never a string.
--
-- The operations the program does not handle become imports. That set is the
-- effect row the typechecker already worked out, which is the same list
-- phase 6 turns into a WIT world.
module Compiler.Wasm.Emit
  ( Host (..),
    Hosting (..),
    Wat,
    Answer,
    answerOf,
    wasiAnswers,
    emitModule,
    hostOperations,
  )
where

import Compiler.Machine.Rep (Rep (..), recordLabels, repOf)
import Compiler.Machine.Rep qualified as Rep
import Compiler.Machine.Share (shareBlocks)
import Compiler.Machine.Types
import Compiler.Typecheck (toSurface)
import Compiler.Typecheck.Types (Type (..))
import Compiler.Types
import Compiler.Wasm.Abi (Flat (..), alignOf, boundaryTy, crosses, discriminantSize, fieldOffsets, flatName, flatTypes, flatWidth, nameVariants, nodeName, paramTypes, payloadOffset, pooled, poolsIn, sizeOf, spills, witCases, withNodes)
import Compiler.Wasm.Host (memory, returnArea, wasi)
import Compiler.Wasm.Runtime (helpers, types)
import Compiler.Wasm.Wit (functionName, interfaceName, packageName)
import Data.ByteString qualified as BS
import Data.ByteString.Builder (Builder)
import Data.ByteString.Builder qualified as B
import Data.Foldable (toList)
import Data.List (elemIndex, nub, sort)
import Data.Map qualified as M
import Data.Maybe (fromMaybe, isNothing, listToMaybe)
import Data.Set qualified as S
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding qualified as TE
import GHC.Float (castDoubleToWord64)

-- | A piece of the module's text.
--
-- The module is millions of characters for a program of a few hundred
-- functions, so it is built without copying: a 'String' made with '<>' is
-- copied again at every level it is joined at.
type Wat = Builder

int :: Int -> Wat
int = B.intDec

unlinesB :: [Wat] -> Wat
unlinesB = foldMap (<> "\n")

unwordsB :: [Wat] -> Wat
unwordsB [] = mempty
unwordsB (first : rest) = first <> foldMap (" " <>) rest

-- | Every operation of every declared effect, in a fixed order.
--
-- The index is the operation's runtime number. Numbering all of them, not
-- only the unhandled ones, keeps the number stable whatever a program
-- happens to handle.
allOperations :: [EffectDecl] -> [(Effect, Operation)]
allOperations decls =
  [(edName decl, opName sig) | decl <- decls, sig <- edOps decl]

-- | The operations that reach the host, with the number each one answers to.
hostOperations :: MachineProgram -> [(Int, Effect, Operation)]
hostOperations program =
  [ (index, effect, operation)
  | (index, (effect, operation)) <- zip [0 ..] (allOperations (mpDecls program))
  ]

effectNumbers :: [EffectDecl] -> M.Map Effect Int
effectNumbers decls = M.fromList (zip (nub (map edName decls)) [0 ..])

operationNumbers :: [EffectDecl] -> M.Map Operation Int
operationNumbers decls =
  M.fromList (zip (map snd (allOperations decls)) [0 ..])

-------------------------------------------------------------------------------
-- the module
-------------------------------------------------------------------------------

-- | Where an unhandled operation goes.
--
-- 'Wasi' keeps the module self-contained: it writes a decimal line to
-- standard output and needs no host beyond WASI. That is what the test suite
-- runs on every case.
--
-- 'Component' makes each unhandled operation a real import, named the way
-- the component model names it. Nothing else can be performed unhandled,
-- because the effect row says so.
data Host
  = Wasi
  | -- | The imports, and what the host and the program pass each other
    -- when the program answers a 'Compiler.Types.stepType'.
    --
    -- Then the module exports @start@ and @resume@ in place of @run@, and
    -- the host owns the loop: between two calls no program code runs. See
    -- 'stepEntry'.
    Component [Import] (Maybe Hosting)
  deriving (Eq)

-- | A program that answers @Step<o, i, a>@: what it gives the host each
-- time, @o@, and what the host answers, @i@.
data Hosting = Hosting {hostOut :: Ty, hostIn :: Ty}
  deriving (Eq, Show)

-- | What the exported @run@ hands back, as a surface type.
--
-- 'Nothing' when nothing can: a function has no shape at a boundary.
answerOf :: TypeTable -> Type -> Maybe Answer
answerOf table answerType = case nameVariants table <$> toSurface answerType of
  Just ty | crosses table ty -> Just ty
  _ -> Nothing

-- | The type of the answer, which decides the export's shape.
type Answer = Ty

-- | Whether the WASI module can say what the answer was.
--
-- It has no way to write a record down as text, and no reason to: it is a
-- module, not a component, so there is no world to say @-> rec-x-y@ in. A
-- component carries a record answer properly, and "ComponentSpec" checks
-- that it does.
wasiAnswers :: TypeTable -> Answer -> Bool
wasiAnswers table = go
  where
    go ty = case ty of
      TNamed name args -> maybe False go (expand table name args)
      TUnit -> True
      TInt -> True
      TBool -> True
      TString -> True
      _ -> False

emitModule :: Host -> Answer -> MachineProgram -> Wat
emitModule host answer original =
  unlinesB $
    ["(module"]
      <> [hostSection host program]
      <> [B.stringUtf8 types]
      <> [arityTypes program]
      <> [literalGlobals program]
      <> [declareFuncs]
      <> [stringTable program]
      <> [clauseTable program tables]
      -- After the clauses, which define $noEnv: a global's value can only
      -- read a global defined before it.
      <> [staticTable program]
      <> [B.stringUtf8 helpers]
      <> [listFunctions tables host answer program]
      <> map (emitBlock tables program) (M.toList (mpBlocks program))
      <> [hostDispatch tables host program]
      <> [outside]
      <> [entryFor tables host answer program]
      <> [")"]
  where
    -- The same code made in several places is one block, so one function.
    -- See "Compiler.Machine.Share". A type that mentions itself crosses as
    -- a pool of nodes, so the table has a node type for each. See
    -- 'withNodes'.
    program = (shareBlocks original) {mpTypes = withNodes (mpTypes original)}
    -- Built once here, and shared by every block.
    tables = tablesOf program
    -- ref.func needs the function declared, or the module does not validate.
    declareFuncs =
      "  (elem declare func "
        <> unwordsB (map blockName (M.keys (mpBlocks program)))
        <> ")"

-- | Where an operation that nothing in the program handles goes: to
-- '$host', which calls the import and hands its answer to the
-- continuation.
outside :: Wat
outside =
  unlinesB
    [ "  (func $outside (param $op i32) (param $arg (ref eq)) (param $k (ref null $Frame))",
      "        (result (ref eq))",
      "    (return_call $ret (call $host (local.get $op) (local.get $arg)) (local.get $k)))"
    ]

-- | The exports: @run@, or @start@ and @resume@ when the program answers a
-- 'Compiler.Types.stepType'.
entryFor :: Tables -> Host -> Answer -> MachineProgram -> Wat
entryFor tables host answer program = case host of
  Component _ (Just hosting) -> stepEntry tables program hosting
  _ -> entry tables host answer program

-- | @start@ runs the program to its answer, a @Step@. @Waiting@ keeps
-- @resume@ and gives the host @some(out)@. @Done@ gives it @none@, and
-- then there is nothing to resume. @resume@ applies the function kept to
-- what the host answers, and answers the same way.
--
-- What an answer put in linear memory stays there until the next
-- @resume@, which the host calls only after it has read it. That call takes
-- the heap back to where it was before that answer, once its own argument
-- has been read, so a program can go round for ever.
stepEntry :: Tables -> MachineProgram -> Hosting -> Wat
stepEntry tables program (Hosting out back) =
  unlinesB $
    [ "  (global $resume (mut (ref null eq)) (ref.null eq))",
      "  (global $outMark (mut i32) (i32.const 0))",
      "",
      "  (func (export \"start\")" <> resultOf program answer,
      "    (local $answer (ref eq)) (local $at i32)",
      "    (global.set $heap (i32.const 1024))",
      "    (local.set $answer",
      "      (call " <> blockName (mpEntry program),
      "        " <> boxed 0,
      "        (ref.null eq) (ref.null eq)",
      "        (array.new_fixed $Env 0) (ref.null $Frame)))"
    ]
      <> leaving
      <> ["    )", ""]
      <> [ "  (func (export \"resume\")" <> params <> resultOf program answer,
           "    (local $answer (ref eq)) (local $at i32) (local $value (ref eq))",
           "    (if (ref.is_null (global.get $resume)) (then (unreachable)))",
           "    (local.set $value " <> lifted <> ")",
           "    (global.set $heap (global.get $outMark))",
           "    (local.set $answer (call $apply (ref.as_non_null (global.get $resume)) (local.get $value) (ref.null $Frame)))"
         ]
      <> leaving
      <> ["    )"]
  where
    answer = TNamed (TyName "Option") [out]
    tag name = "(ref.i31 (i32.const " <> int (labelNumber tables (Label name)) <> "))"
    -- Where Waiting keeps out and resume: straight after the tag when the
    -- case is laid out flat, or in the record it carries.
    yieldedField name = case M.lookup (Label "Waiting") (tFlat tables) of
      Just names
        | Just at <- lookup (Label name) (zip names [1 :: Int ..]) ->
            "(array.get $Variant (ref.cast (ref $Variant) (local.get $answer)) (i32.const " <> int at <> "))"
      _ ->
        "(array.get $Record (ref.cast (ref $Record) (array.get $Variant (ref.cast (ref $Variant) (local.get $answer)) (i32.const 1))) (i32.const "
          <> (if name == "out" then "0" else "1")
          <> "))"
    leaving =
      [ "    (if (i32.eq " <> tagOf "(local.get $answer)" <> " (i32.const " <> int (labelNumber tables (Label "Waiting")) <> "))",
        "      (then",
        "        (global.set $resume " <> yieldedField "resume" <> ")",
        "        (local.set $answer (array.new_fixed $Variant 2 " <> tag "Some" <> " " <> yieldedField "out" <> ")))",
        "      (else",
        "        (global.set $resume (ref.null eq))",
        "        (local.set $answer (array.new_fixed $Variant 2 " <> tag "None" <> " (ref.i31 (i32.const 0))))))",
        "    (global.set $outMark (global.get $heap))"
      ]
        <> lowerAnswer tables program answer "(local.get $answer)"
    types' = mpTypes program
    params = foldMap (\flat -> " (param " <> B.string7 (flatName flat) <> ")") (paramTypes types' (boundaryTy types' back))
    -- What the operation answers, as the import's answer would be read: a
    -- value that spills arrives as a pointer to it, one word as itself, and
    -- a list or a string as its pointer and length, which is how memory
    -- holds it too.
    lifted
      | not (null (poolsIn types' back)) = error "stepEntry: an answer that holds a type that mentions itself"
      | spills types' (boundaryTy types' back) = loadFrom tables program back "(local.get 0)"
      | otherwise = case flatWidth types' (boundaryTy types' back) of
          0 -> boxed 0
          1
            | Just _ <- witCases types' back ->
                "(block (result (ref eq)) (i32.store (i32.const "
                  <> int returnArea
                  <> ") (local.get 0)) "
                  <> loadFrom tables program back ("(i32.const " <> int returnArea <> ")")
                  <> ")"
          1 -> boxAs program back "(local.get 0)"
          2
            | isListLike (boundaryTy types' back) ->
                "(block (result (ref eq)) (i32.store (i32.const "
                  <> int returnArea
                  <> ") (local.get 0)) (i32.store (i32.const "
                  <> int (returnArea + 4)
                  <> ") (local.get 1)) "
                  <> loadFrom tables program back ("(i32.const " <> int returnArea <> ")")
                  <> ")"
          _ -> error "stepEntry: an answer of several words that is not a list or a string"
    isListLike = \case
      TArray _ -> True
      TString -> True
      _ -> False

-- | The result a value of this type leaves an export with.
resultOf :: MachineProgram -> Ty -> Wat
resultOf program ty = case flatTypes (mpTypes program) crossing of
  [] -> ""
  [one] | isNothing (witCases (mpTypes program) crossing) -> " (result " <> B.string7 (flatName one) <> ")"
  _ -> " (result i32)"
  where
    crossing = boundaryTy (mpTypes program) ty

-- | Leave an export with a value, the way a component answers. A value of
-- more than one word goes through memory, and the export answers where.
lowerAnswer :: Tables -> MachineProgram -> Ty -> Wat -> [Wat]
lowerAnswer tables program ty value = case ty of
  TUnit -> []
  _
    | not (null (poolsIn (mpTypes program) ty)) ->
        [ "    (call $resetPools)",
          "    (local.set $at (call $realloc (i32.const " <> int (sizeOf (mpTypes program) crossing) <> ")))",
          "    " <> storePooled tables program ty value "(local.get $at)",
          "    (local.get $at)"
        ]
  _
    | Just _ <- witCases (mpTypes program) ty ->
        if flatWidth (mpTypes program) ty > 1
          then throughMemory
          else ["   " <> flatten tables program ty value]
  TString -> throughMemory
  TRecord _ -> throughMemory
  TArray _ -> throughMemory
  _ -> ["    " <> unboxAs program ty value]
  where
    crossing = boundaryTy (mpTypes program) ty
    throughMemory =
      [ "    (local.set $at (call $realloc (i32.const " <> int (sizeOf (mpTypes program) crossing) <> ")))",
        "    " <> storeInto tables program ty value "(local.get $at)",
        "    (local.get $at)"
      ]

-- | The entry point.
--
-- It hands the machine a unit and then answers in whatever way the boundary
-- can carry. A string leaves as a pointer to eight bytes holding where its
-- own bytes start and how many there are, which is what the canonical ABI
-- asks an export for.
entry :: Tables -> Host -> Answer -> MachineProgram -> Wat
entry tables host answer program =
  unlinesB $
    [ "  (func (export \"run\")" <> result,
      "    (local $answer (ref eq))",
      "    (local $at i32) (local $len i32)",
      "    (local.set $answer",
      "      (call " <> blockName (mpEntry program),
      "        " <> boxed 0,
      "        (ref.null eq) (ref.null eq)",
      "        (array.new_fixed $Env 0) (ref.null $Frame)))"
    ]
      <> body
      <> ["    )"]
  where
    -- The WASI module is nobody's component, so it always answers with a
    -- number and prints a string instead of handing one over.
    result
      | host == Wasi = " (result i32)"
      | otherwise = case flatTypes (mpTypes program) crossing of
          [] -> ""
          -- One word comes straight back, whatever it is.
          [one] | isNothing (witCases (mpTypes program) crossing) -> " (result " <> B.string7 (flatName one) <> ")"
          _ -> " (result i32)"
    crossing = boundaryTy (mpTypes program) answer
    body = case (host, answer) of
      (Wasi, TString) ->
        ["    (call $printString (local.get $answer))", "    (i32.const 0)"]
      (Wasi, _) -> ["    " <> unboxAs program answer "(local.get $answer)"]
      (_, TUnit) -> []
      -- An answer that holds a type that mentions itself is a tuple of it
      -- and its pools, which goes through memory.
      (_, ty)
        | not (null (poolsIn (mpTypes program) ty)) ->
            [ "    (call $resetPools)",
              "    (local.set $at (call $realloc (i32.const " <> int (sizeOf (mpTypes program) crossing) <> ")))",
              "    " <> storePooled tables program ty "(local.get $answer)" "(local.get $at)",
              "    (local.get $at)"
            ]
      -- A variant of one word, such as an enum, comes straight back. A
      -- wider one goes through memory, the way a record does.
      (_, ty)
        | Just _ <- witCases (mpTypes program) ty ->
            if flatWidth (mpTypes program) ty > 1
              then throughMemory ty
              else ["   " <> flatten tables program ty "(local.get $answer)"]
      (_, TString) ->
        [ "    (local.set $at (call $realloc (i32.const " <> int (sizeOf (mpTypes program) TString) <> ")))",
          "    " <> storeInto tables program TString "(local.get $answer)" "(local.get $at)",
          "    (local.get $at)"
        ]
      -- A record or a list is wider than one word, so it goes through
      -- memory: write it down and hand back where.
      (_, wide@(TRecord _)) -> throughMemory wide
      (_, wide@(TArray _)) -> throughMemory wide
      (_, _) -> ["    " <> unboxAs program answer "(local.get $answer)"]
    throughMemory wide =
      [ "    (local.set $at (call $realloc (i32.const " <> int (sizeOf (mpTypes program) wide) <> ")))",
        "    " <> storeInto tables program wide "(local.get $answer)" "(local.get $at)",
        "    (local.get $at)"
      ]

-------------------------------------------------------------------------------
-- laying a value out
-------------------------------------------------------------------------------

-- | The words a value flattens to, as WAT operands.
--
-- A record becomes its fields, in order, and a string becomes a pointer and
-- a length. Nothing here touches memory: this is the parameter side.
flatten :: Tables -> MachineProgram -> Ty -> Wat -> Wat
flatten tables program ty value = foldMap ((" " <>) . snd) (flattenWords tables program ty value)

-- | The same, each word with its core type.
flattenWords :: Tables -> MachineProgram -> Ty -> Wat -> [(Flat, Wat)]
flattenWords tables program ty value = case ty of
  -- A type that mentions itself is an index: its node goes into its pool.
  TNamed name args
    | pooled table name -> [(FlatI32, "(call " <> lowerNode program name args <> " " <> value <> ")")]
  -- The discriminant, then the case's own words, then zeros up to the width
  -- of the widest case. Which case it is is only known when it runs, so
  -- each case is a branch that gives every word. A word whose type the
  -- cases join is converted to the joined type.
  _
    | Just cases <- witCases table ty,
      flats <- flatTypes table ty ->
        [ ( FlatI32,
            byCase
              tables
              cases
              value
              (" (result" <> foldMap ((" " <>) . B.string7 . flatName) flats <> ")")
              ( \index label payload ->
                  let words' = case payloadIn tables program label payload value of
                        PayloadFields fields -> concat [flattenWords tables program fieldType at | (_, fieldType, at) <- fields]
                        PayloadValue inner -> flattenWords tables program payload inner
                   in " (i32.const "
                        <> int index
                        <> ")"
                        <> foldMap ((" " <>) . uncurry joinWord) (zip (drop 1 flats) (map Just words' <> repeat Nothing))
              )
          )
        ]
          -- The block leaves every word, so the first entry stands for all
          -- and the rest only say their types. A variant that would need one
          -- of these converted does not cross: see 'crosses'.
          <> map (\flat -> (flat, "")) (drop 1 flats)
  TNamed name args ->
    maybe [] (\inner -> flattenWords tables program inner value) (expand (mpTypes program) name args)
  TUnit -> []
  TString -> [(FlatI32, "(call $lowerString " <> value <> ")"), (FlatI32, "(global.get $lastLen)")]
  -- A list's values are written into memory, and it flattens to where and
  -- how many, the way a string does.
  TArray held -> [(FlatI32, "(call " <> lowerList program held <> " " <> value <> ")"), (FlatI32, "(global.get $lastLen)")]
  TRecord fields ->
    concat
      [ flattenWords tables program fieldType (fieldOf tables name value)
      | (name, fieldType) <- fields
      ]
  _ -> [(flatOf (scalarOf program ty), unboxAs program ty value)]
  where
    table = mpTypes program
    flatOf = \case
      TFloat -> FlatF64
      TInt64 -> FlatI64
      _ -> FlatI32
    -- A case's word at a position the cases join, or a zero where the case
    -- has none.
    joinWord to = \case
      Nothing -> "(" <> B.string7 (flatName to) <> ".const 0)"
      Just (from, word)
        | from == to -> word
        | FlatI32 <- from -> "(i64.extend_i32_u " <> word <> ")"
        | FlatF64 <- from -> "(i64.reinterpret_f64 " <> word <> ")"
        | otherwise -> word

-- | Write a value into linear memory at an address. This is the result side.
storeInto :: Tables -> MachineProgram -> Ty -> Wat -> Wat -> Wat
storeInto tables program ty value at = case ty of
  -- An index into a pool. Writing the node can grow a pool and move it,
  -- and @at@ can be in that pool, so the index comes first and @at@ after.
  TNamed name args
    | pooled table name -> "(call $storeAfter (call " <> lowerNode program name args <> " " <> value <> ") " <> at <> ")"
  -- The discriminant at the start, and the case's payload where every
  -- case's payload starts.
  _
    | Just cases <- witCases table ty ->
        let payloadAt = "(i32.add " <> at <> " (i32.const " <> int (payloadOffset table cases) <> "))"
            store = case discriminantSize cases of
              1 -> "i32.store8"
              2 -> "i32.store16"
              _ -> "i32.store"
         in byCase
              tables
              cases
              value
              ""
              ( \index label payload ->
                  " ("
                    <> store
                    <> " "
                    <> at
                    <> " (i32.const "
                    <> int index
                    <> "))"
                    <> case payloadIn tables program label payload value of
                      PayloadFields fields ->
                        mconcat
                          [ storeInto tables program fieldType inner ("(i32.add " <> payloadAt <> " (i32.const " <> int offset <> "))")
                          | ((_, fieldType, inner), (_, _, offset)) <- zip fields (fieldOffsets table [(l, t) | (l, t, _) <- fields])
                          ]
                      PayloadValue inner -> storeInto tables program payload inner payloadAt
              )
  -- A bool is one byte in memory.
  _ | TBool <- scalarOf program ty -> "(i32.store8 " <> at <> " " <> unboxAs program ty value <> ")"
  _ | TFloat <- scalarOf program ty -> "(f64.store " <> at <> " " <> unboxAs program ty value <> ")"
  _ | TInt64 <- scalarOf program ty -> "(i64.store " <> at <> " " <> unboxAs program ty value <> ")"
  TNamed name args ->
    maybe
      ""
      (\inner -> storeInto tables program inner value at)
      (expand (mpTypes program) name args)
  TUnit -> ""
  TString ->
    "(i32.store "
      <> at
      <> " (call $lowerString "
      <> value
      <> "))"
      <> "(i32.store (i32.add "
      <> at
      <> " (i32.const 4)) (global.get $lastLen))"
  -- The same for a list, whose items can be in a pool.
  TArray held ->
    "(call $storeAfter (call "
      <> lowerList program held
      <> " "
      <> value
      <> ") "
      <> at
      <> ")"
      <> "(i32.store (i32.add "
      <> at
      <> " (i32.const 4)) (global.get $lastLen))"
  TRecord fields ->
    mconcat
      [ storeInto
          tables
          program
          fieldType
          (fieldOf tables name value)
          ("(i32.add " <> at <> " (i32.const " <> int offset <> "))")
      | (name, fieldType, offset) <- fieldOffsets (mpTypes program) fields
      ]
  _ -> "(i32.store " <> at <> " " <> unboxAs program ty value <> ")"
  where
    table = mpTypes program

-- | Read a value back out of linear memory at an address.
loadFrom :: Tables -> MachineProgram -> Ty -> Wat -> Wat
loadFrom tables program ty at = case ty of
  -- An index into a pool, and the node there is built.
  TNamed name args
    | pooled table name -> "(call " <> liftNode program name args <> " (i32.load " <> at <> "))"
  -- The discriminant says which case, and the case is built the way the
  -- program builds one: a flat case holds its record's values after the
  -- tag, and any other case holds its payload there.
  _
    | Just cases <- witCases table ty ->
        let payloadAt = "(i32.add " <> at <> " (i32.const " <> int (payloadOffset table cases) <> "))"
            discriminant = case discriminantSize cases of
              1 -> "(i32.load8_u " <> at <> ")"
              2 -> "(i32.load16_u " <> at <> ")"
              _ -> "(i32.load " <> at <> ")"
            go [] = "(unreachable)"
            go ((index, (label, payload)) : rest) =
              "(if (result (ref eq)) (i32.eq "
                <> discriminant
                <> " (i32.const "
                <> int index
                <> ")) (then "
                <> build label payload
                <> ") (else "
                <> go rest
                <> "))"
            tag label = "(ref.i31 (i32.const " <> int (labelNumber tables label) <> "))"
            build label payload = case (M.lookup label (tFlat tables), resolved program payload) of
              (Just names, TRecord fields) ->
                let offsets = fieldOffsets table fields
                    field name =
                      fromMaybe "(unreachable)" . listToMaybe $
                        [ loadFrom tables program fieldType ("(i32.add " <> payloadAt <> " (i32.const " <> int offset <> "))")
                        | (found, fieldType, offset) <- offsets,
                          found == name
                        ]
                 in "(array.new_fixed $Variant "
                      <> int (1 + length names)
                      <> " "
                      <> tag label
                      <> foldMap ((" " <>) . field) names
                      <> ")"
              _ -> "(array.new_fixed $Variant 2 " <> tag label <> " " <> loadFrom tables program payload payloadAt <> ")"
         in go (zip [0 :: Int ..] cases)
  _ | TBool <- scalarOf program ty -> boxAs program ty ("(i32.load8_u " <> at <> ")")
  _ | TFloat <- scalarOf program ty -> boxAs program ty ("(f64.load " <> at <> ")")
  _ | TInt64 <- scalarOf program ty -> boxAs program ty ("(i64.load " <> at <> ")")
  TNamed name args ->
    maybe
      "(unreachable)"
      (\inner -> loadFrom tables program inner at)
      (expand (mpTypes program) name args)
  TUnit -> boxed 0
  TString ->
    "(call $fromMemory (i32.load "
      <> at
      <> ") (i32.load (i32.add "
      <> at
      <> " (i32.const 4))))"
  TArray held ->
    "(call "
      <> liftList program held
      <> " (i32.load "
      <> at
      <> ") (i32.load (i32.add "
      <> at
      <> " (i32.const 4))))"
  -- A record holds its fields in label order wherever it came from, so the
  -- host's order is only where to read them.
  TRecord fields ->
    record tables . sortFields $
      [ ( name,
          loadFrom
            tables
            program
            fieldType
            ("(i32.add " <> at <> " (i32.const " <> int offset <> "))")
        )
      | (name, fieldType, offset) <- fieldOffsets (mpTypes program) fields
      ]
  _ -> boxAs program ty ("(i32.load " <> at <> ")")
  where
    table = mpTypes program

-- | How a case's payload is reached, given the variant value.
data Payload
  = -- | A flat case holds its record's values straight after the tag, in
    -- the order of 'flatCases'. These are the record's fields in its own
    -- order, each with its type and how to read it.
    PayloadFields [(Label, Ty, Wat)]
  | -- | Any other case holds one value after the tag.
    PayloadValue Wat

payloadIn :: Tables -> MachineProgram -> Label -> Ty -> Wat -> Payload
payloadIn tables program label payload value =
  case (M.lookup label (tFlat tables), resolved program payload) of
    (Just names, TRecord fields) ->
      PayloadFields
        [ (name, fieldType, element (1 + fromMaybe 0 (elemIndex name names)))
        | (name, fieldType) <- fields
        ]
    _ -> PayloadValue (payloadOf value)
  where
    element index =
      "(array.get $Variant (ref.cast (ref $Variant) " <> value <> ") (i32.const " <> int index <> "))"

-- | One branch for each case of a variant value, chosen by its tag, and
-- numbered the way WIT numbers the cases. @result@ is the branches' block
-- type, or nothing when they leave nothing.
byCase :: Tables -> [(Label, Ty)] -> Wat -> Wat -> (Int -> Label -> Ty -> Wat) -> Wat
byCase tables cases value result branch = go (zip [0 ..] cases)
  where
    go [] = "(unreachable)"
    go ((index, (label, payload)) : rest) =
      "(if"
        <> result
        <> " (i32.eq "
        <> tagOf value
        <> " (i32.const "
        <> int (labelNumber tables label)
        <> ")) (then"
        <> branch index label payload
        <> ") (else "
        <> go rest
        <> "))"

-- | A type with every declared name looked up, until one that is not a
-- name appears.
resolved :: MachineProgram -> Ty -> Ty
resolved = scalarOf

-- | The function that writes a list of this type into memory, and the one
-- that reads one back. Each is named by the type of what the list holds,
-- so whoever calls one needs nothing but the type.
lowerList :: MachineProgram -> Ty -> Wat
lowerList program held = "$lowerList_" <> B.stringUtf8 (spelled program held)

liftList :: MachineProgram -> Ty -> Wat
liftList program held = "$liftList_" <> B.stringUtf8 (spelled program held)

-- | A type as part of a WAT name, with every declared name looked up.
spelled :: MachineProgram -> Ty -> String
spelled program = \case
  TNamed name@(TyName named) args
    | pooled (mpTypes program) name ->
        "idx<" <> T.unpack named <> concatMap (\arg -> "." <> spelled program arg) args <> ">"
  ty
    | Just cases <- witCases (mpTypes program) ty ->
        "var<" <> concatMap (\(Label name, held) -> T.unpack name <> ":" <> spelled program held <> ".") cases <> ">"
  TNamed name args -> maybe "unit" (spelled program) (expand (mpTypes program) name args)
  TInt -> "s32"
  TBool -> "bool"
  TString -> "string"
  TChar -> "char"
  TFloat -> "f64"
  TInt64 -> "s64"
  TArray held -> "list<" <> spelled program held <> ">"
  TRecord fields ->
    "rec<" <> concatMap (\(Label name, ty) -> T.unpack name <> ":" <> spelled program ty <> ".") fields <> ">"
  _ -> "unit"

-- | The two functions for every type a list at the boundary holds: the ones
-- the imports take and give, the answer, and a list inside any of those.
--
-- A list is written by a loop, so it cannot be written in place the way a
-- record is. The heap that holds it is put back after each call to an
-- import, with everything else the call wrote.
listFunctions :: Tables -> Host -> Answer -> MachineProgram -> Wat
listFunctions _ Wasi _ _ = ""
listFunctions tables (Component imported hosting) answer program =
  unlinesB
    ( concatMap pair (nubOn (spelled program) (concatMap held (crossing <> nodes)))
        <> concatMap (poolFunctions tables program) pools
        <> resetPools
    )
  where
    crossing =
      answer
        : concat [[TNamed (TyName "Option") [out], back] | Hosting out back <- maybe [] pure hosting]
          <> concat [[opParam sig, opResult sig] | (_, _, _, sig) <- importedOperations imported program]
    -- Every type that mentions itself that crosses, and the node of each,
    -- whose lists need writing as well.
    pools = nubOn (\(name, args) -> spelled program (TNamed name args)) (concatMap (poolsIn (mpTypes program)) crossing)
    nodes = [TNamed (nodeName name) args | (name, args) <- pools]
    resetPools
      | null pools = []
      | otherwise =
          ["  (func $resetPools"]
            <> concat
              [ [ "    (global.set " <> poolGlobal "Most" program name args <> " (select (global.get " <> poolGlobal "Len" program name args <> ") (global.get " <> poolGlobal "Most" program name args <> ") (i32.gt_u (global.get " <> poolGlobal "Len" program name args <> ") (global.get " <> poolGlobal "Most" program name args <> "))))",
                  "    (global.set " <> poolGlobal "Base" program name args <> " (i32.const 0))",
                  "    (global.set " <> poolGlobal "Len" program name args <> " (i32.const 0))",
                  "    (global.set " <> poolGlobal "Cap" program name args <> " (i32.const 0))"
                ]
              | (name, args) <- pools
              ]
            <> ["  )"]
    held = \case
      TNamed name _ | pooled (mpTypes program) name -> []
      ty | Just cases <- witCases (mpTypes program) ty -> concatMap (held . snd) cases
      TNamed name args -> maybe [] held (expand (mpTypes program) name args)
      TArray inner -> held inner <> [inner]
      TRecord fields -> concatMap (held . snd) fields
      _ -> []
    nubOn :: (a -> String) -> [a] -> [a]
    nubOn key = M.elems . M.fromList . map (\ty -> (key ty, ty))
    pair ty =
      let size = sizeOf (mpTypes program) ty
          at index = "(i32.add (local.get $at) (i32.mul " <> index <> " (i32.const " <> int size <> ")))"
       in [ "  (func " <> lowerList program ty <> " (param $xs (ref eq)) (result i32)",
            "    (local $a (ref $Array)) (local $i i32) (local $n i32) (local $at i32)",
            "    (local.set $a (ref.cast (ref $Array) (local.get $xs)))",
            "    (local.set $n (struct.get $Array $len (local.get $a)))",
            "    (local.set $at (call $cabi_realloc (i32.const 0) (i32.const 0) (i32.const "
              <> int (alignOf (mpTypes program) ty)
              <> ") (i32.mul (local.get $n) (i32.const "
              <> int size
              <> "))))",
            "    (block $done (loop $each",
            "      (br_if $done (i32.ge_u (local.get $i) (local.get $n)))",
            "      " <> storeInto tables program ty "(array.get $Items (struct.get $Array $items (local.get $a)) (local.get $i))" (at "(local.get $i)"),
            "      (local.set $i (i32.add (local.get $i) (i32.const 1)))",
            "      (br $each)))",
            -- Last, because writing a string inside sets it too.
            "    (global.set $lastLen (local.get $n))",
            "    (local.get $at))",
            "  (func " <> liftList program ty <> " (param $at i32) (param $n i32) (result (ref eq))",
            "    (local $out (ref $Items)) (local $i i32)",
            "    (if (i32.eqz (local.get $n)) (then (return (call $newArray (array.new_fixed $Items 0) (i32.const 0)))))",
            "    (local.set $out (array.new $Items " <> loadFrom tables program ty "(local.get $at)" <> " (local.get $n)))",
            "    (local.set $i (i32.const 1))",
            "    (block $done (loop $each",
            "      (br_if $done (i32.ge_u (local.get $i) (local.get $n)))",
            "      (array.set $Items (local.get $out) (local.get $i) " <> loadFrom tables program ty (at "(local.get $i)") <> ")",
            "      (local.set $i (i32.add (local.get $i) (i32.const 1)))",
            "      (br $each)))",
            "    (call $newArray (local.get $out) (local.get $n)))"
          ]

-- | The functions and globals of the pool of a type that mentions itself.
--
-- A pool is where a type's nodes go on their way out, one after another,
-- and where the host's nodes are on their way in. 'Compiler.Wasm.Abi' says
-- what crosses.
--
-- A node takes its slot first and is written there, so it comes before
-- its children and a value's root is its first node. Writing a child can
-- grow the pool, which moves it, so every write reads where the pool is
-- again (see 'storeInto'). A pool starts as big as the biggest one before,
-- so a view the same size as the last one never grows it.
poolFunctions :: Tables -> MachineProgram -> (TyName, [Ty]) -> [Wat]
poolFunctions tables program (name, args) =
  [ "  (global " <> global "Base" <> " (mut i32) (i32.const 0))",
    "  (global " <> global "Len" <> " (mut i32) (i32.const 0))",
    "  (global " <> global "Cap" <> " (mut i32) (i32.const 0))",
    "  (global " <> global "Most" <> " (mut i32) (i32.const 16))",
    "  (func " <> lowerNode program name args <> " (param $node (ref eq)) (result i32)",
    "    (local $i i32) (local $new i32)",
    "    (local.set $i (global.get " <> global "Len" <> "))",
    -- Full: twice the room, or the most nodes it held before to start with.
    "    (if (i32.eq (local.get $i) (global.get " <> global "Cap" <> ")) (then",
    "      (global.set " <> global "Cap" <> " (select (global.get " <> global "Most" <> ") (i32.shl (local.get $i) (i32.const 1)) (i32.eqz (local.get $i))))",
    "      (local.set $new (call $cabi_realloc (i32.const 0) (i32.const 0) (i32.const " <> int align <> ") (i32.mul (global.get " <> global "Cap" <> ") (i32.const " <> int size <> "))))",
    "      (memory.copy (local.get $new) (global.get " <> global "Base" <> ") (i32.mul (local.get $i) (i32.const " <> int size <> ")))",
    "      (global.set " <> global "Base" <> " (local.get $new))))",
    "    (global.set " <> global "Len" <> " (i32.add (local.get $i) (i32.const 1)))",
    "    " <> storeInto tables program node "(local.get $node)" (slot "(local.get $i)"),
    "    (local.get $i))",
    -- An index the host gave that is past the end is a trap, not a read
    -- of whatever is there.
    "  (func " <> liftNode program name args <> " (param $i i32) (result (ref eq))",
    "    (if (i32.ge_u (local.get $i) (global.get " <> global "Len" <> ")) (then (unreachable)))",
    "    " <> loadFrom tables program node (slot "(local.get $i)") <> ")"
  ]
  where
    node = TNamed (nodeName name) args
    size = sizeOf (mpTypes program) node
    align = alignOf (mpTypes program) node
    global part = poolGlobal part program name args
    slot index = "(i32.add (global.get " <> global "Base" <> ") (i32.mul " <> index <> " (i32.const " <> int size <> ")))"

-- | The function that puts a value's node into its pool and gives its
-- index, and the one that builds the value at an index.
lowerNode :: MachineProgram -> TyName -> [Ty] -> Wat
lowerNode program name args = "$lowerNode_" <> B.stringUtf8 (spelled program (TNamed name args))

liftNode :: MachineProgram -> TyName -> [Ty] -> Wat
liftNode program name args = "$liftNode_" <> B.stringUtf8 (spelled program (TNamed name args))

-- | Where a pool starts, how many nodes it has, and how many it has room
-- for.
poolGlobal :: Wat -> MachineProgram -> TyName -> [Ty] -> Wat
poolGlobal part program name args = "$pool" <> part <> "_" <> B.stringUtf8 (spelled program (TNamed name args))

-- | Write a value that holds types that mention themselves, as the tuple
-- 'boundaryTy' makes: the value first, which fills the pools, and then
-- where each pool is and how many nodes it has.
storePooled :: Tables -> MachineProgram -> Ty -> Wat -> Wat -> Wat
storePooled tables program ty value at = case tupleOffsets program ty of
  (start : offsets) ->
    storeInto tables program ty value (offset start)
      <> mconcat
        [ "(i32.store "
            <> offset at'
            <> " (global.get "
            <> poolGlobal "Base" program name args
            <> "))(i32.store "
            <> offset (at' + 4)
            <> " (global.get "
            <> poolGlobal "Len" program name args
            <> "))"
        | ((name, args), at') <- zip (poolsIn (mpTypes program) ty) offsets
        ]
  [] -> ""
  where
    offset n = "(i32.add " <> at <> " (i32.const " <> int n <> "))"

-- | Read the same back: where each pool is first, then the value, whose
-- nodes are read out of them.
loadPooled :: Tables -> MachineProgram -> Ty -> Wat -> Wat
loadPooled tables program ty at = case tupleOffsets program ty of
  (start : offsets) ->
    "(block (result (ref eq))"
      <> mconcat
        [ " (global.set "
            <> poolGlobal "Base" program name args
            <> " (i32.load "
            <> offset at'
            <> ")) (global.set "
            <> poolGlobal "Len" program name args
            <> " (i32.load "
            <> offset (at' + 4)
            <> "))"
        | ((name, args), at') <- zip (poolsIn (mpTypes program) ty) offsets
        ]
      <> " "
      <> loadFrom tables program ty (offset start)
      <> ")"
  [] -> "(unreachable)"
  where
    offset n = "(i32.add " <> at <> " (i32.const " <> int n <> "))"

-- | The same as words: the value's, then a pointer and a length for each
-- pool. Operands are read left to right, so the pools are full by then.
flattenPooled :: Tables -> MachineProgram -> Ty -> Wat -> Wat
flattenPooled tables program ty value =
  flatten tables program ty value
    <> mconcat
      [ " (global.get " <> poolGlobal "Base" program name args <> ") (global.get " <> poolGlobal "Len" program name args <> ")"
      | (name, args) <- poolsIn (mpTypes program) ty
      ]

-- | Where each part of the tuple 'boundaryTy' makes starts.
tupleOffsets :: MachineProgram -> Ty -> [Int]
tupleOffsets program ty = case boundaryTy (mpTypes program) ty of
  TRecord fields -> [at | (_, _, at) <- fieldOffsets (mpTypes program) fields]
  _ -> []

tagOf :: Wat -> Wat
tagOf value =
  "(i31.get_u (ref.cast (ref i31) (array.get $Variant (ref.cast (ref $Variant) "
    <> value
    <> ") (i32.const 0))))"

-- | The local a match keeps its subject in, cast to a variant once, for a
-- body whose matches read it. See 'BMatch' in 'emitBody'.
variantLocal :: Wat -> [Wat]
variantLocal body
  | "(local.get $v)" `BS.isInfixOf` BS.toStrict (B.toLazyByteString body) = ["    (local $v (ref $Variant))"]
  | otherwise = []

-- | What a case that is not laid out flat carries: the one element after
-- the tag.
payloadOf :: Wat -> Wat
payloadOf value =
  "(array.get $Variant (ref.cast (ref $Variant) " <> value <> ") (i32.const 1))"

-- | The cases declared to carry a closed record, with that record's labels
-- in order. A variant of one of these holds the record's values straight
-- after its tag, and there is no record.
--
-- It goes by the declaration, not by the type at hand: @Some x@ in code that
-- does not know what @x@ is has to be laid out the same way as the @Some@ a
-- match on an @option<{ x : int }>@ takes apart.
flatCases :: MachineProgram -> M.Map Label [Label]
flatCases program =
  M.fromList
    [ (label, sort (map fst fields))
    | (_, body) <- M.elems table,
      TVariant cases <- [shape body],
      (label, payload) <- cases,
      TRecord fields <- [shape payload]
    ]
  where
    table = mpTypes program
    shape = \case
      TNamed name args | Just inner <- expand table name args -> shape inner
      other -> other

-- | What every block looks up, numbered once for the module.
--
-- Each of these is a walk over the whole program. A block used to ask for
-- the walk again for every field it read and every record it built, which
-- made writing the module grow with the square of the program.
data Tables = Tables
  { tLabels :: M.Map Label Int,
    tStrings :: M.Map Text Int,
    tShapes :: M.Map [Label] Int,
    tFlat :: M.Map Label [Label],
    tEffects :: M.Map Effect Int,
    tOperations :: M.Map Operation Int,
    tClauseSets :: M.Map ClauseSet Int
  }

tablesOf :: MachineProgram -> Tables
tablesOf program =
  Tables
    { tLabels = numbered (labels program),
      tStrings = numbered (stringLiterals program),
      tShapes = numbered (recordShapes program),
      tFlat = flatCases program,
      tEffects = effectNumbers (mpDecls program),
      tOperations = operationNumbers (mpDecls program),
      tClauseSets = numbered (clauseSets program)
    }
  where
    -- Each list has no repeats, so a position is a number.
    numbered :: (Ord k) => [k] -> M.Map k Int
    numbered keys = M.fromList (zip keys [0 ..])

-- | One field of a record value.
fieldOf :: Tables -> Label -> Wat -> Wat
fieldOf tables name value =
  "(call $field " <> value <> " (i32.const " <> int (labelNumber tables name) <> "))"

-- | What the module needs from outside itself.
hostSection :: Host -> MachineProgram -> Wat
-- An import has to come before a memory, so the order here is not free.
hostSection Wasi _ = B.stringUtf8 (wasi <> memory)
hostSection (Component imported _) program =
  unlinesB
    [ "  (import \""
        <> B.stringUtf8 packageName
        <> "/"
        <> B.stringUtf8 (maybe "" interfaceName (declOf effect))
        <> "\" \""
        <> B.stringUtf8 (functionName operation)
        <> "\" (func $imp"
        <> int number
        <> signature sig
        <> "))"
    | (number, effect, operation, sig) <- importedOperations imported program
    ]
    <> B.stringUtf8 memory
  where
    declOf effect = listToMaybe [decl | decl <- mpDecls program, edName decl == effect]
    -- The canonical ABI carries a string as a pointer and a length, so one
    -- parameter becomes two. A result too wide for one value comes back
    -- through a pointer the caller supplies, so it is a parameter as well.
    signature sig =
      foldMap (\flat -> " (param " <> B.string7 (flatName flat) <> ")") (paramTypes (mpTypes program) (boundaryTy (mpTypes program) (opParam sig)))
        <> case flatTypes (mpTypes program) (boundaryTy (mpTypes program) (opResult sig)) of
          [] -> ""
          [one] -> " (result " <> B.string7 (flatName one) <> ")"
          _ -> " (param i32)"

-- | Send an unhandled operation to the host, by its number.
hostDispatch :: Tables -> Host -> MachineProgram -> Wat
hostDispatch tables host program =
  unlinesB $
    ["  (func $host (param $op i32) (param $arg (ref eq)) (result (ref eq))"]
      <> locals host
      <> foldMap (call host) (hostOperations program)
      <> [end host]
  where
    -- Under WASI the host knows an operation by the name its file gave it,
    -- so the part linking added is dropped first.
    call Wasi (number, effect, Operation op)
      | baseName op /= op = call Wasi (number, effect, Operation (baseName op))
    -- Under WASI the host knows one operation. Any other writes a marker
    -- line and traps, so the runner can name it.
    call Wasi (number, _, Operation "print") =
      [ "    (if (i32.eq (local.get $op) (i32.const " <> int number <> ")) (then",
        "      (call $print " <> unboxInt "(local.get $arg)" <> ")",
        "      (return " <> boxed 0 <> ")))"
      ]
    call Wasi (number, _, Operation "print_string") =
      [ "    (if (i32.eq (local.get $op) (i32.const " <> int number <> ")) (then",
        "      (call $printString (local.get $arg))",
        "      (return " <> boxed 0 <> ")))"
      ]
    -- The host reads nothing and says so, so an operation that answers with
    -- a string has somewhere to come from.
    call Wasi (number, _, Operation "discard") =
      [ "    (if (i32.eq (local.get $op) (i32.const " <> int number <> ")) (then",
        "      (return " <> boxed 0 <> ")))"
      ]
    call Wasi (number, _, Operation "read_string") =
      [ "    (if (i32.eq (local.get $op) (i32.const " <> int number <> ")) (then",
        "      (return (call $fromMemory (i32.const 0) (i32.const 0)))))"
      ]
    call Wasi (number, _, Operation "read_int") =
      [ "    (if (i32.eq (local.get $op) (i32.const " <> int number <> ")) (then",
        "      (return " <> boxed 0 <> ")))"
      ]
    call Wasi _ = []
    -- In a component every operation that can arrive here is an import, so
    -- nothing else is reachable.
    call (Component imported _) (number, effect, operation) = case signatureOf imported program effect operation of
      Nothing -> []
      -- What the call put in linear memory is dead once the answer is a
      -- value again: the host read the argument during the call, and an
      -- answer it wrote there has been copied out. So the heap goes back
      -- to where it was, and a program can cross as often as it likes.
      Just sig ->
        [ "    (if (i32.eq (local.get $op) (i32.const " <> int number <> ")) (then",
          "      (local.set $mark (global.get $heap))"
        ]
          <> ["      (call $resetPools)" | not (null (poolsIn (mpTypes program) (opParam sig)))]
          <> [ "      (local.set $answer " <> importCall number sig <> ")",
               "      (global.set $heap (local.get $mark))",
               "      (return (ref.as_non_null (local.get $answer)))))"
             ]
    locals Wasi = []
    locals Component {} = ["    (local $mark i32) (local $answer (ref null eq)) (local $at i32)"]
    end Wasi = "    (call $unhandled (local.get $op))\n    (unreachable))"
    end Component {} = "    (unreachable))"
    -- Three shapes of answer: a number comes straight back, a string comes
    -- back through the return area, and unit comes back as nothing.
    -- Three shapes of answer. One word comes straight back. Anything wider
    -- is written into the return area, so the call runs first and the value
    -- is read out of memory afterwards. Unit is nothing at all.
    importCall number sig
      -- A tuple of the value and its pools is always wider than a word.
      | not (null (poolsIn (mpTypes program) (opResult sig))) =
          "(block (result (ref eq)) "
            <> callImport number sig
            <> " "
            <> loadPooled tables program (opResult sig) ("(i32.const " <> int returnArea <> ")")
            <> ")"
      | otherwise = importCallPlain number sig
    importCallPlain number sig = case flatWidth (mpTypes program) (opResult sig) of
      0 ->
        "(block (result (ref eq)) "
          <> callImport number sig
          <> " "
          <> boxed 0
          <> ")"
      -- A variant of one word is its discriminant. 'loadFrom' already
      -- knows how to make a variant of one, so the word goes into the
      -- return area first.
      1
        | Just _ <- witCases (mpTypes program) (opResult sig) ->
            "(block (result (ref eq)) (i32.store (i32.const "
              <> int returnArea
              <> ") "
              <> callImport number sig
              <> ") "
              <> loadFrom tables program (opResult sig) ("(i32.const " <> int returnArea <> ")")
              <> ")"
      1 -> boxAs program (opResult sig) (callImport number sig)
      _ ->
        "(block (result (ref eq)) "
          <> callImport number sig
          <> " "
          <> loadFrom tables program (opResult sig) ("(i32.const " <> int returnArea <> ")")
          <> ")"
    -- A string argument is copied out of the GC heap first. That copy is the
    -- whole cost of the boundary, and there is no instruction that skips it.
    callImport number sig =
      "(call $imp"
        <> int number
        <> argument (opParam sig)
        <> mconcat
          [" (i32.const " <> int returnArea <> ")" | flatWidth (mpTypes program) (boundaryTy (mpTypes program) (opResult sig)) > 1]
        <> ")"
    -- An argument wider than the ABI flattens is written into memory, the
    -- way a result is, and the call takes where.
    argument ty
      | spills (mpTypes program) (boundaryTy (mpTypes program) ty) =
          " (block (result i32) (local.set $at (call $realloc (i32.const "
            <> int (sizeOf (mpTypes program) (boundaryTy (mpTypes program) ty))
            <> "))) "
            <> ( if pooledHere ty
                   then storePooled tables program ty "(local.get $arg)" "(local.get $at)"
                   else storeInto tables program ty "(local.get $arg)" "(local.get $at)"
               )
            <> " (local.get $at))"
      | pooledHere ty = flattenPooled tables program ty "(local.get $arg)"
      | otherwise = flatten tables program ty "(local.get $arg)"
    pooledHere ty = not (null (poolsIn (mpTypes program) ty))

importedOperations ::
  [Import] -> MachineProgram -> [(Int, Effect, Operation, OpSig)]
importedOperations imported program =
  [ (number, effect, operation, sig)
  | (number, effect, operation) <- hostOperations program,
    effect `elem` map fst imported,
    Just sig <- [signatureOf imported program effect operation]
  ]

-- | The signature the host has to honour, with the effect's arguments
-- already put in. 'importedOps' is what does that.
signatureOf :: [Import] -> MachineProgram -> Effect -> Operation -> Maybe OpSig
signatureOf imported program effect operation =
  case [ sig
       | one@(label, _) <- imported,
         label == effect,
         sig <- importedOps (mpDecls program) one,
         opName sig == operation
       ] of
    (sig : _) -> Just sig
    [] -> Nothing

blockName :: BlockId -> Wat
blockName (BlockId n) = "$b" <> int n

-- | A block's code as a value, which a closure, a return frame and a handler
-- hold.
--
-- It is read from a table and not made with @ref.func@ where it is used.
-- wasmtime makes each @ref.func@ a call into its runtime with a hash lookup,
-- and a closure or a return frame is made for nearly every call, so that was
-- most of a native tick. A table is read in place. A global for each block
-- would be read in place too, but wasmtime looks at every global each time
-- it collects, and there are hundreds.
codeRef :: BlockId -> Wat
codeRef blockId = "(ref.func " <> blockName blockId <> ")"

-- | How many arguments a closure's code takes.
arityOf :: MachineProgram -> BlockId -> Int
arityOf program blockId = maybe 1 ((1 +) . length . bArgs) (M.lookup blockId (mpBlocks program))

-- | The closure type and the code type for a count of arguments. One
-- argument is @$Closure@ and @$Code@, as frames and clauses use.
closureType, codeType :: Int -> Wat
closureType 1 = "$Closure"
closureType n = "$Closure" <> int n
codeType 1 = "$Code"
codeType n = "$Code" <> int n

-- | The code and closure types for each count of arguments over two that
-- the program uses, by a closure or by a call. The runtime has two's.
arityTypes :: MachineProgram -> Wat
arityTypes program =
  unlinesB
    [ "  (type "
        <> codeType n
        <> " (func (param (ref eq)) (param (ref null eq)) (param (ref null eq)) (param (ref $Env)) (param (ref null $Frame))"
        <> mconcat (replicate (n - 1) " (param (ref eq))")
        <> " (result (ref eq))))\n  (type "
        <> closureType n
        <> " (sub $Value (struct (field $code (ref "
        <> codeType n
        <> ")) (field $env (ref $Env)))))"
    | n <- S.toList counts,
      n > 2
    ]
  where
    counts =
      S.fromList [1 + length (bArgs block) | block <- M.elems (mpBlocks program), isNothing (bDirect block)]
        <> S.fromList (foldMap (tails . bBody) (M.elems (mpBlocks program)))
    tails body = case body of
      BTail _ args -> [length args]
      BClosure _ _ _ rest -> tails rest
      BPrim _ _ _ rest -> tails rest
      BRecord _ _ rest -> tails rest
      BField _ _ _ rest -> tails rest
      BVariant _ _ _ rest -> tails rest
      BMatch _ arms -> foldMap (\(_, _, chosen) -> tails chosen) arms
      BIf _ this that -> tails this <> tails that
      BPush _ _ rest -> tails rest
      BMark _ rest -> tails rest
      BPureCall _ _ _ _ _ rest -> tails rest
      BJoin _ bound _ rest -> tails bound <> tails rest
      _ -> []

-- | The closures that capture nothing, each built once, by the number of
-- its block. Building one is a constant expression, so it is an immutable
-- global's value, and a closure made where the code runs is one read.
staticTable :: MachineProgram -> Wat
staticTable program =
  unlinesB
    [ "  (global $c"
        <> int n
        <> " (ref "
        <> closureType (arityOf program blockId)
        <> ") (struct.new "
        <> closureType (arityOf program blockId)
        <> " (ref.func "
        <> blockName blockId
        <> ") (global.get $noEnv)))"
    | blockId@(BlockId n) <- nub (foldMap (ofBody . bBody) (M.elems (mpBlocks program)))
    ]
  where
    ofBody body = case body of
      BClosure blockId [] _ rest -> blockId : ofBody rest
      BClosure _ _ _ rest -> ofBody rest
      BPrim _ _ _ rest -> ofBody rest
      BRecord _ _ rest -> ofBody rest
      BField _ _ _ rest -> ofBody rest
      BVariant _ _ _ rest -> ofBody rest
      BMatch _ arms -> foldMap (\(_, _, chosen) -> ofBody chosen) arms
      BIf _ this that -> ofBody this <> ofBody that
      BPush _ _ rest -> ofBody rest
      BMark _ rest -> ofBody rest
      BPureCall _ _ _ _ _ rest -> ofBody rest
      BJoin _ bound _ rest -> ofBody bound <> ofBody rest
      _ -> []

-------------------------------------------------------------------------------
-- string literals
-------------------------------------------------------------------------------

-- | Every distinct string the program mentions, in a fixed order.
--
-- A literal becomes a passive data segment, and @array.new_data@ copies it
-- into a fresh GC array each time it is evaluated.
stringLiterals :: MachineProgram -> [Text]
stringLiterals program = nub [text | OLit (LString text) <- allOperands program]

-- | Every operand of every block, in a fixed order.
allOperands :: MachineProgram -> [Operand]
allOperands program = foldMap (ofBody . bBody) (M.elems (mpBlocks program))
  where
    ofBody body = case body of
      BPrim _ given _ rest -> foldMap ofOperand given <> ofBody rest
      BRecord fields _ rest -> foldMap (ofOperand . snd) fields <> ofBody rest
      BField source _ _ rest -> ofOperand source <> ofBody rest
      BVariant _ payload _ rest -> ofOperand payload <> ofBody rest
      BMatch subject arms ->
        ofOperand subject <> foldMap (\(_, _, chosen) -> ofBody chosen) arms
      BClosure _ captures _ rest -> foldMap ofOperand captures <> ofBody rest
      BIf condition this that ->
        ofOperand condition <> ofBody this <> ofBody that
      BReturn value -> ofOperand value
      BTail fn args -> foldMap ofOperand (fn : args)
      BCall _ fn args -> foldMap ofOperand (fn : args)
      BPerform _ _ arg -> ofOperand arg
      BPush _ captures rest -> foldMap ofOperand captures <> ofBody rest
      BMark handler rest -> ofHandler handler <> ofBody rest
      BPureCall _ fn args _ (_, captures) rest ->
        foldMap ofOperand (fn : args <> captures) <> ofBody rest
      BJoin _ bound (_, captures) rest ->
        ofBody bound <> foldMap ofOperand captures <> ofBody rest
      BJump value -> ofOperand value
      BHold _ value next -> foldMap ofOperand [value, next]
    ofHandler handler =
      foldMap ofOperand (toList (mhState handler))
        <> foldMap ofOperand (snd (mhReturn handler))
        <> foldMap (\(_, _, captures) -> foldMap ofOperand captures) (mhClauses handler)
    ofOperand = pure

-- | One immutable global for every number the program mentions that is too
-- big for an i31. Every other literal is an i31, which is not an allocation.
--
-- Every record shape gets one too. A record's labels never change, so every
-- record of one shape can share them.
literalGlobals :: MachineProgram -> Wat
literalGlobals program =
  unlinesB $
    [ "  (global $n" <> int n <> " (ref $Num) (struct.new $Num (i32.const " <> int n <> ")))"
    | n <- numberLiterals program
    ]
      <> [ "  (global $shape" <> int index <> " (ref $Labels) " <> labelArray tables names <> ")"
         | (index, names) <- zip [(0 :: Int) ..] (recordShapes program)
         ]
  where
    tables = tablesOf program

numberLiterals :: MachineProgram -> [Int]
numberLiterals program =
  nub
    [ n
    | OLit lit <- allOperands program,
      not (isString lit),
      let n = scalar lit,
      not (fitsI31 n)
    ]
  where
    isString (LString _) = True
    isString _ = False

-- | The labels of every record a block builds, in a fixed order.
--
-- A flat case's labels are one too, because taking its payload out as a
-- value builds a record of that shape.
recordShapes :: MachineProgram -> [[Label]]
recordShapes program =
  nub (foldMap (ofBody . bBody) (M.elems (mpBlocks program)) <> M.elems (flatCases program))
  where
    ofBody body = case body of
      BPrim _ _ _ rest -> ofBody rest
      BClosure _ _ _ rest -> ofBody rest
      BRecord fields _ rest -> map fst fields : ofBody rest
      BField _ _ _ rest -> ofBody rest
      BVariant _ _ _ rest -> ofBody rest
      BMatch _ arms -> foldMap (\(_, _, chosen) -> ofBody chosen) arms
      BIf _ this that -> ofBody this <> ofBody that
      BPush _ _ rest -> ofBody rest
      BMark _ rest -> ofBody rest
      BPureCall _ _ _ _ _ rest -> ofBody rest
      BJoin _ bound _ rest -> ofBody bound <> ofBody rest
      _ -> []

-- | A number the program mentions, as a value. One too big for an i31 is in
-- 'numberLiterals', so it has a global.
boxed :: Int -> Wat
boxed n
  | fitsI31 n = "(ref.i31 (i32.const " <> int n <> "))"
  | otherwise = "(global.get $n" <> int n <> ")"

-- | Whether a signed number fits in 31 bits. @$boxInt@ asks the same.
fitsI31 :: Int -> Bool
fitsI31 n = n >= -(2 ^ (30 :: Int)) && n < 2 ^ (30 :: Int)

-- | Every string literal, built once when the module starts, by its number.
-- A string is never written to, so every use can share the one value. Its
-- bytes are a constant expression, so it is an immutable global's value. A
-- read is a @global.get@: from a table it was a bounds check and a null
-- check as well.
--
-- A literal longer than 'fixedLimit' bytes cannot be one constant
-- expression: V8 refuses an @array.new_fixed@ of more than 10,000 values.
-- Its bytes are a passive data segment, and the module's start function
-- copies them into its global with @array.new_data@, so the global is
-- mutable and a read checks it is not null.
stringTable :: MachineProgram -> Wat
stringTable program =
  unlinesB $
    concat
      [ if BS.length bytes > fixedLimit
          then
            [ "  (global $s" <> int index <> " (mut (ref null $Str)) (ref.null $Str))",
              "  (data $d" <> int index <> " \"" <> foldMap hexByte (BS.unpack bytes) <> "\")"
            ]
          else
            [ "  (global $s"
                <> int index
                <> " (ref $Str) "
                <> str ("(array.new_fixed $Bytes " <> int (BS.length bytes) <> foldMap (\byte -> " (i32.const " <> int (fromIntegral byte) <> ")") (BS.unpack bytes) <> ")") bytes
                <> ")"
            ]
      | (index, bytes) <- literals
      ]
      <> case [(index, bytes) | (index, bytes) <- literals, BS.length bytes > fixedLimit] of
        [] -> []
        long ->
          ["  (func $longLiterals"]
            <> [ "    (global.set $s"
                   <> int index
                   <> " "
                   <> str ("(array.new_data $Bytes $d" <> int index <> " (i32.const 0) (i32.const " <> int (BS.length bytes) <> "))") bytes
                   <> ")"
               | (index, bytes) <- long
               ]
            <> ["  )", "  (start $longLiterals)"]
  where
    literals = zip [(0 :: Int) ..] (map TE.encodeUtf8 (stringLiterals program))
    -- A string of these bytes: a non-ASCII one keeps a cursor.
    str array bytes =
      "(struct.new $Str "
        <> array
        <> " (i32.const 0) (i32.const "
        <> int (BS.length bytes)
        <> (if BS.all (< 128) bytes then ") (ref.null $Cursor)" else ") (struct.new $Cursor (i32.const 0) (i32.const 0))")
        <> " (ref.null $Room))"
    hexByte byte =
      let (high, low) = fromIntegral byte `divMod` (16 :: Int)
       in B.char7 '\\' <> B.char7 (hexDigit high) <> B.char7 (hexDigit low)
    hexDigit n = "0123456789abcdef" !! n

-- | The most values one @array.new_fixed@ may have: V8 refuses more.
fixedLimit :: Int
fixedLimit = 10000

-- | A literal too long for one @array.new_fixed@. See 'stringTable'.
longLiteral :: Text -> Bool
longLiteral text = BS.length (TE.encodeUtf8 text) > fixedLimit

-------------------------------------------------------------------------------
-- handlers that capture nothing
-------------------------------------------------------------------------------

-- | A handler's clauses, when none of them captures anything: each one's
-- operation, its code, and how a perform runs it. See 'clauseMode'.
type ClauseSet = [(Operation, BlockId, Int)]

-- | Every such set of clauses the program installs, in a fixed order.
clauseSets :: MachineProgram -> [ClauseSet]
clauseSets program = nub [set | handler <- foldMap (ofBody . bBody) (M.elems (mpBlocks program)), Just set <- [clauseSet program handler]]
  where
    ofBody body = case body of
      BMark handler rest -> handler : ofBody rest
      BClosure _ _ _ rest -> ofBody rest
      BPrim _ _ _ rest -> ofBody rest
      BRecord _ _ rest -> ofBody rest
      BField _ _ _ rest -> ofBody rest
      BVariant _ _ _ rest -> ofBody rest
      BMatch _ arms -> foldMap (\(_, _, chosen) -> ofBody chosen) arms
      BIf _ this that -> ofBody this <> ofBody that
      BPush _ _ rest -> ofBody rest
      BPureCall _ _ _ _ _ rest -> ofBody rest
      BJoin _ bound _ rest -> ofBody bound <> ofBody rest
      _ -> []

clauseSet :: MachineProgram -> MHandler -> Maybe ClauseSet
clauseSet program handler
  | all (\(_, _, captures) -> null captures) (mhClauses handler) =
      Just [(operation, blockId, clauseMode program handler operation blockId) | (operation, blockId, _) <- mhClauses handler]
  | otherwise = Nothing

-- | How a perform runs a clause, as @$Clause@'s @$inplace@ field says it:
-- 1 in place, 2 with no continuation because its body never reads one,
-- and 0 with one captured.
clauseMode :: MachineProgram -> MHandler -> Operation -> BlockId -> Int
clauseMode program handler operation blockId
  | operation `elem` mhInPlace handler = 1
  | Just block <- M.lookup blockId (mpBlocks program),
    OCont `notElem` bodyOperands (bBody block) =
      2
  | otherwise = 0

-- | The numbers of the cases the program builds with nothing in them. The
-- module builds each one once, as a global, when it starts.
nullaryCases :: MachineProgram -> Tables -> [Int]
nullaryCases program tables =
  S.toList $
    S.fromList
      [ labelNumber tables name
      | block <- M.elems (mpBlocks program),
        BVariant name (OLit LUnit) _ _ <- everyBody (bBody block),
        M.notMember name (tFlat tables)
      ]
  where
    everyBody body = body : foldMap everyBody (bodies body)

-- | The clauses of a handler that captures nothing are the same every time
-- it is installed, so the module builds them once when it starts, the way
-- it builds a closure that captures nothing. One empty environment serves
-- every closure and clause that has nothing in it: nothing changes an
-- environment once it is built.
clauseTable :: MachineProgram -> Tables -> Wat
clauseTable program tables =
  unlinesB $
    ["  (global $noEnv (ref $Env) (array.new_fixed $Env 0))"]
      <> [ "  (global $case"
             <> int number
             <> " (ref eq) (array.new_fixed $Variant 2 (ref.i31 (i32.const "
             <> int number
             <> ")) (ref.i31 (i32.const 0))))"
         | number <- nullaryCases program tables
         ]
      <> ["  (table $clauseSets " <> int (length sets) <> " (ref null $Clauses))" | not (null sets)]
      <> [ "  (elem (table $clauseSets) (i32.const "
             <> int index
             <> ") (ref $Clauses) (array.new_fixed $Clauses "
             <> int (length set)
             <> foldMap clause set
             <> "))"
         | (index, set) <- zip [(0 :: Int) ..] sets
         ]
  where
    sets = clauseSets program
    clause (operation, blockId, mode) =
      " (struct.new $Clause (i32.const "
        <> int (operationNumber tables operation)
        <> ") (ref.func "
        <> blockName blockId
        <> ") (global.get $noEnv) (i32.const "
        <> int mode
        <> "))"

-------------------------------------------------------------------------------
-- blocks
-------------------------------------------------------------------------------

emitBlock :: Tables -> MachineProgram -> (BlockId, Block) -> Wat
emitBlock tables program (blockId, block) =
  unlinesB $
    [ "  ;; " <> B.stringUtf8 (bName block),
      "  (func " <> blockName blockId <> typeUse,
      "    (param $param " <> paramType (bParam block) <> ") (param $self (ref null eq))",
      "    (param $cont (ref null eq)) (param $env (ref $Env))",
      "    (param $k (ref null $Frame))"
    ]
      <> [ "    (param $a" <> int index <> " " <> paramType ty <> ")"
         | (index, ty) <- zip [0 :: Int ..] (bArgs block)
         ]
      <> ["    (result (ref eq))"]
      -- Every slot has room for a value and a plain number, and for a plain
      -- float in a block that makes one. Only one is used.
      <> [ "    (local $l" <> int index <> " (ref eq)) (local $r" <> int index <> " i32)" <> wideLocals index
         | index <- [0 .. localCount (bBody block) - 1]
         ]
      <> variantLocal body
      <> [body]
      <> ["    (unreachable))"]
      <> maybe [] native (nativeOf program blockId)
  where
    body = emitBody (Scope program tables block [] Nothing Nothing) 4 (bBody block)
    -- The direct-style worker, when the function can have one. It is the
    -- same body with no continuation: an answer is returned, as a plain
    -- number when it is an int or a bool.
    native result =
      [ "  ;; native " <> B.stringUtf8 (bName block),
        "  (func " <> nativeName blockId,
        "    (param $param " <> paramType (bParam block) <> ") (param $self (ref null eq))",
        -- How many bytes of Wasm stack the pure calls under way may be
        -- using, this one included. A parameter costs nothing to read, and
        -- the global would be a load and a store on every call.
        "    (param $env (ref $Env)) (param $depth i32)"
      ]
        <> [ "    (param $a" <> int index <> " " <> paramType ty <> ")"
           | (index, ty) <- zip [0 :: Int ..] (bArgs block)
           ]
        <> ["    (result " <> wasmType result <> ")", "    (local $saved i32)"]
        <> [ "    (local $l" <> int index <> " (ref eq)) (local $r" <> int index <> " i32)" <> wideLocals index
           | index <- [0 .. localCount (bBody block) - 1]
           ]
        <> variantLocal nativeBody
        <> [nativeBody]
        <> ["    (unreachable))"]
      where
        nativeBody = emitBody (Scope program tables block [] (Just result) Nothing) 4 (bBody block)
    -- A closure's code, a frame's or a clause's has the type every block of
    -- its count of arguments shares, so a call can reach it through the
    -- closure. An entry for direct calls is only ever called by name, so its
    -- type is whatever its parameters make it.
    typeUse
      | isNothing (bDirect block) = " (type " <> codeType (1 + length (bArgs block)) <> ")"
      | otherwise = ""
    -- The worker half of worker/wrapper: an entry that takes every argument
    -- takes a number as a number. The closure's own entry is the wrapper.
    paramType ty = maybe "(ref eq)" wasmType (rawParam program block ty)
    wideLocals index =
      mconcat
        [ " (local " <> plainLocal r index <> " " <> wasmType r <> ")"
        | r <- [RFloat, RInt64],
          holdsPlain r program (bBody block)
        ]

-- | What a body can see while it is written out.
data Scope = Scope
  { scProgram :: MachineProgram,
    -- | What the whole program mentions, numbered once for the module.
    scTables :: Tables,
    scBlock :: Block,
    -- | Every local laid down so far, in order: its type, and whether it is
    -- a plain number in @$r@ rather than a value in @$l@.
    scLocals :: [(Type, Held)],
    -- | 'Nothing' in a block of the machine, which hands its answer to a
    -- continuation. In a direct-style worker, what it returns instead: a
    -- plain number for 'RInt' and 'RBool', and a value for anything else.
    scNative :: Maybe Rep,
    -- | The innermost join a 'BJump' goes to: its label, and whether it takes
    -- a plain number or a value.
    scJoin :: Maybe (Wat, Rep)
  }

-- | The direct-style worker of a function, and what it answers, when it can
-- have one.
--
-- It needs the entry that takes every argument, a function that can perform
-- nothing a handler outside it would serve, and a body that never needs a
-- continuation: no frame to push, no mark, no perform, no call of a value.
-- Then nothing in it can ever be captured, so it can run on the Wasm stack
-- from start to finish and return.
nativeOf :: MachineProgram -> BlockId -> Maybe Rep
nativeOf program blockId = do
  block <- M.lookup blockId (mpBlocks program)
  direct <- bDirect block
  if dPure direct && frameFree (bBody block)
    then Just (asReturned (repOf (mpTypes program) (dResult direct)))
    else Nothing
  where
    asReturned = plainOrRef
    frameFree = \case
      BPrim _ _ _ rest -> frameFree rest
      BClosure _ _ _ rest -> frameFree rest
      BRecord _ _ rest -> frameFree rest
      BField _ _ _ rest -> frameFree rest
      BVariant _ _ _ rest -> frameFree rest
      BMatch _ arms -> all (\(_, _, chosen) -> frameFree chosen) arms
      BIf _ this that -> frameFree this && frameFree that
      BReturn _ -> True
      BCall {} -> True
      BPureCall _ _ _ _ _ rest -> frameFree rest
      BJoin _ bound _ rest -> frameFree bound && frameFree rest
      BJump _ -> True
      BHold {} -> False
      BTail {} -> False
      BPerform {} -> False
      BPush {} -> False
      BMark {} -> False

nativeName :: BlockId -> Wat
nativeName (BlockId n) = "$n" <> int n

wasmType :: Rep -> Wat
wasmType = \case
  RInt -> "i32"
  RBool -> "i32"
  RFloat -> "f64"
  RInt64 -> "i64"
  _ -> "(ref eq)"

-- | A rep that can be held plain, or 'RRef' for one held as a value.
plainOrRef :: Rep -> Rep
plainOrRef = \case
  RInt -> RInt
  RBool -> RBool
  RFloat -> RFloat
  RInt64 -> RInt64
  _ -> RRef

-- | The local of a slot that holds a plain value of this rep.
plainLocal :: Rep -> Int -> Wat
plainLocal r slot = prefix <> int slot
  where
    prefix = case r of
      RFloat -> "$f"
      RInt64 -> "$w"
      _ -> "$r"

-- | A value, as what a worker of this kind returns.
fromValue :: Rep -> Wat -> Wat
fromValue = \case
  RInt -> unboxInt
  RBool -> unboxBool
  RFloat -> \value -> "(call $unboxFloat " <> value <> ")"
  RInt64 -> \value -> "(call $unboxInt64 " <> value <> ")"
  _ -> id

-- | The index the next local gets.
nextSlot :: Scope -> Int
nextSlot = length . scLocals

-- | How a local holds what it holds.
data Held
  = -- | A value, in @$l@.
    HValue
  | -- | A plain number, in @$r@.
    HRaw
  | -- | The payload of a flat case: @$l@ holds the whole variant, and the
    -- record's values follow its tag, in the order of these labels.
    HView [Label]
  | -- | A record nothing has built, because all that reads it is the flat
    -- variant it goes into. These are its fields.
    HPending [(Label, Operand)]
  | -- | What @char_at@ answered, never built as an option: in @$r@, the
    -- character's number, or -1 for none. Only a match reads it. See
    -- 'onlyMatched'.
    HCharCode
  | -- | What @get@ answered, never built as an option: in @$r@, 1 when the
    -- index was in the array and 0 when not, and in @$l@ the value. Only a
    -- match reads it. See 'onlyMatched'.
    HArrayElem

bindSlot :: Type -> Bool -> Scope -> Scope
bindSlot ty raw = bindHeld ty (if raw then HRaw else HValue)

bindHeld :: Type -> Held -> Scope -> Scope
bindHeld ty held scope = scope {scLocals = scLocals scope <> [(ty, held)]}

heldAt :: Scope -> Int -> Maybe Held
heldAt scope index = snd <$> listToMaybe (drop index (scLocals scope))

-- | What the typechecker said an operand holds. A block's continuation and
-- the closure running it are not values anything compares, so they have no
-- type here.
operandType :: Scope -> Operand -> Maybe Type
operandType scope = \case
  OLit lit -> Just (litType lit)
  OParam -> Just (bParam (scBlock scope))
  OEnv index -> listToMaybe (drop index (bEnv (scBlock scope)))
  OLocal index -> fst <$> listToMaybe (drop index (scLocals scope))
  OArg index -> listToMaybe (drop index (bArgs (scBlock scope)))
  OState -> Nothing
  OCode _ -> Nothing
  OSelf -> Nothing
  OCont -> Nothing
  where
    litType = \case
      LInt _ -> TypeInt
      LBool _ -> TypeBool
      LString _ -> TypeString
      LChar _ -> TypeChar
      LFloat _ -> TypeFloat
      LInt64 _ -> TypeInt64
      LUnit -> TypeUnit

operandRep :: Scope -> Operand -> Rep
operandRep scope =
  maybe RAny (repOf (mpTypes (scProgram scope))) . operandType scope

-- | Whether an operand is held as a plain number, of what, and where.
--
-- A local is one when a primitive made it. A parameter is one in an entry
-- that takes every argument, when its type is an int or a bool: that entry
-- is only ever called by name, so its caller knows to hand it a number.
rawAt :: Scope -> Operand -> Maybe (Rep, Wat)
rawAt scope = \case
  OLocal index -> case listToMaybe (drop index (scLocals scope)) of
    Just (ty, HRaw) -> let r = repOf (mpTypes program) ty in Just (r, plainLocal r index)
    _ -> Nothing
  OParam -> (\r -> (r, "$param")) <$> rawParam program block (bParam block)
  OArg index ->
    listToMaybe (drop index (bArgs block)) >>= \ty ->
      (\r -> (r, "$a" <> int index)) <$> rawParam program block ty
  _ -> Nothing
  where
    program = scProgram scope
    block = scBlock scope

-- | Whether a parameter of this type, in this block, is a plain number.
-- Only an entry that takes every argument has any: every other block is
-- entered through '$apply' or '$ret', which hand it a value.
rawParam :: MachineProgram -> Block -> Type -> Maybe Rep
rawParam program block ty
  | isNothing (bDirect block) = Nothing
  | otherwise = case plainOrRef (repOf (mpTypes program) ty) of
      RRef -> Nothing
      r -> Just r

-- | How many locals the block lays down. Both arms of a branch start from
-- the same count, so the widest arm decides.
localCount :: Body -> Int
localCount = go 0
  where
    go n body = case body of
      BPrim _ _ _ rest -> go (n + 1) rest
      BClosure _ _ _ rest -> go (n + 1) rest
      BRecord _ _ rest -> go (n + 1) rest
      BField _ _ _ rest -> go (n + 1) rest
      BVariant _ _ _ rest -> go (n + 1) rest
      BMatch _ arms -> maximum (n + 1 : map (\(_, _, chosen) -> go (n + 1) chosen) arms)
      BIf _ this that -> max (go n this) (go n that)
      BPush _ _ rest -> go n rest
      BMark _ rest -> go n rest
      BPureCall _ _ _ _ _ rest -> go (n + 1) rest
      -- The bound half's locals are dead once it has answered, so the rest
      -- starts again from the join's own.
      BJoin _ bound _ rest -> max (go n bound) (go (n + 1) rest)
      _ -> n

-- | Both arms of a branch start from the same scope, because only one of
-- them runs.
--
-- A primitive that answers an int or a bool keeps it as a plain number, so
-- the next primitive reads it with nothing to take apart. It becomes a value
-- only where one is needed. A field or a payload arrives as a value, so it
-- stays one.
emitBody :: Scope -> Int -> Body -> Wat
emitBody scope indent body = case body of
  -- @match char_at s i with { Some c -> .., None -> .. }@ needs no option
  -- when all that reads it are matches. @$charCode@ answers the character's
  -- number, or -1 when there is none, and each match tests that. Nothing
  -- else can see that the option was never built.
  BPrim PCharAt [string, at] ty rest
    | onlyMatched slot rest ->
        line ("(local.set $r" <> int slot <> " (call $charCode " <> operand scope string <> " " <> intOperand scope at <> "))")
          <> emitBody (bindHeld ty HCharCode scope) indent rest
  -- The same for @match get xs i with { Some v -> .., None -> .. }@.
  -- @$arrayElem@ answers whether there was a value, and the value.
  BPrim PGet [xs, at] ty rest
    | onlyMatched slot rest ->
        line ("(call $arrayElem " <> operand scope xs <> " " <> intOperand scope at <> ")")
          <> line ("(local.set $l" <> int slot <> ")")
          <> line ("(local.set $r" <> int slot <> ")")
          <> emitBody (bindHeld ty HArrayElem scope) indent rest
  -- An Int64 answer is a plain i64, boxed only where a value is needed.
  BPrim op operands ty rest
    | Just wat <- int64Arithmetic scope op operands ->
        line ("(local.set $w" <> int slot <> " " <> wat <> ")")
          <> emitBody (bindSlot ty True scope) indent rest
  -- A float answer is a plain f64, boxed only where a value is needed.
  BPrim op operands ty rest
    | Just wat <- floatArithmetic scope op operands ->
        line ("(local.set $f" <> int slot <> " " <> wat <> ")")
          <> emitBody (bindSlot ty True scope) indent rest
  BPrim op operands ty rest
    | answersNumber op ->
        line ("(local.set $r" <> int slot <> " " <> numberPrim scope op operands <> ")")
          <> emitBody (bindSlot ty True scope) indent rest
    | otherwise ->
        line (setLocal (valuePrim scope op operands))
          <> emitBody (bindSlot ty False scope) indent rest
  BClosure blockId captures ty rest ->
    line (setLocal (closure blockId captures))
      <> emitBody (bindSlot ty False scope) indent rest
  -- A record read only as the payload of a flat variant is never built:
  -- its fields go straight into the variant.
  BRecord fields ty rest
    | onlyFlatPayload tables slot rest -> emitBody (bindHeld ty (HPending fields) scope) indent rest
    | otherwise ->
        line (setLocal (sharedRecord tables [(name, operand scope v) | (name, v) <- fields]))
          <> emitBody (bindSlot ty False scope) indent rest
  -- A closed record's type says where the field is. An open one does not,
  -- so the labels are searched.
  BField source name ty rest ->
    line (setLocal (fieldRead scope source name))
      <> emitBody (bindSlot ty False scope) indent rest
  -- A case that carries nothing is the same every time, so the module
  -- builds it once. See 'nullaryCases'.
  BVariant name (OLit LUnit) ty rest
    | M.notMember name (tFlat tables) ->
        line (setLocal ("(global.get $case" <> int (labelNumber tables name) <> ")"))
          <> emitBody (bindSlot ty False scope) indent rest
  BVariant name payload ty rest ->
    line
      ( setLocal
          ( "(array.new_fixed $Variant "
              <> int (1 + length carried)
              <> " (ref.i31 (i32.const "
              <> int (labelNumber tables name)
              <> "))"
              <> foldMap (" " <>) carried
              <> ")"
          )
      )
      <> emitBody (bindSlot ty False scope) indent rest
    where
      carried = case M.lookup name (tFlat tables) of
        Just names -> [fieldRead scope payload field | field <- names]
        Nothing -> [operand scope payload]
  BMatch (OLocal subject) arms
    | Just HArrayElem <- heldAt scope subject ->
        foldMap elemArm arms <> line "(unreachable)"
    where
      found = "(local.get $r" <> int subject <> ")"
      elemArm (name, ty, chosen)
        | name == Label "Some" =
            line ("(if " <> found <> " (then")
              <> line ("  " <> setLocal ("(local.get $l" <> int subject <> ")"))
              <> emitBody (bindSlot ty False scope) (indent + 2) chosen
              <> line "  (unreachable)))"
        | otherwise =
            line ("(if (i32.eqz " <> found <> ") (then")
              <> line ("  " <> setLocal "(ref.i31 (i32.const 0))")
              <> emitBody (bindSlot ty False scope) (indent + 2) chosen
              <> line "  (unreachable)))"
  -- A flat case's payload is the variant itself, read past its tag. Any
  -- other case's is the one element after the tag.
  BMatch (OLocal subject) arms
    | Just HCharCode <- heldAt scope subject ->
        foldMap charArm arms <> line "(unreachable)"
    where
      code = "(local.get $r" <> int subject <> ")"
      charArm (name, ty, chosen)
        | name == Label "Some" =
            line ("(if (i32.ge_s " <> code <> " (i32.const 0)) (then")
              <> line ("  (local.set $r" <> int slot <> " " <> code <> ")")
              <> emitBody (bindSlot ty True scope) (indent + 2) chosen
              <> line "  (unreachable)))"
        | otherwise =
            line ("(if (i32.lt_s " <> code <> " (i32.const 0)) (then")
              <> line ("  " <> setLocal "(ref.i31 (i32.const 0))")
              <> emitBody (bindSlot ty False scope) (indent + 2) chosen
              <> line "  (unreachable)))"
  -- The tag is read once, into the number half of the slot the arm binds:
  -- the arm puts its payload in the value half, and nothing else in it
  -- writes that slot. Read again for each arm, it was two casts, a bounds
  -- check and an i31 read for every case tried.
  --
  -- The subject is cast to a variant once too, into $v, and each arm reads
  -- its payload from there. Only one arm runs, and it ends the block, so a
  -- match inside it setting $v again cannot reach the arms after it.
  BMatch subject arms ->
    line ("(local.set $v (ref.cast (ref $Variant) " <> operand scope subject <> "))")
      <> line ("(local.set $r" <> int slot <> " (i31.get_u (ref.cast (ref i31) (array.get $Variant (local.get $v) (i32.const 0)))))")
      <> foldMap (arm ("(local.get $r" <> int slot <> ")")) arms
      <> line "(unreachable)"
    where
      arm tag (name, ty, chosen) =
        line ("(if (i32.eq " <> tag <> " (i32.const " <> int (labelNumber tables name) <> ")) (then")
          <> case M.lookup name (tFlat tables) of
            Just names ->
              line ("  " <> setLocal (operand scope subject))
                <> emitBody (bindHeld ty (HView names) scope) (indent + 2) chosen
            Nothing ->
              line ("  " <> setLocal "(array.get $Variant (local.get $v) (i32.const 1))")
                <> emitBody (bindSlot ty False scope) (indent + 2) chosen
          <> line "  (unreachable)))"
  BIf condition this that ->
    line ("(if " <> boolOperand scope condition)
      <> line "  (then"
      <> emitBody scope (indent + 4) this
      <> line "    (unreachable))"
      <> line "  (else"
      <> emitBody scope (indent + 4) that
      <> line "    (unreachable)))"
  BReturn value -> case scNative scope of
    Nothing -> line ("(return_call $ret " <> operand scope value <> " (local.get $k))")
    Just result -> line ("(return " <> asResult result value <> ")")
  -- A call of a function nothing knows. One of one or two arguments may be
  -- a continuation, so the runtime looks. One of more is a closure.
  BTail fn [arg] ->
    line
      ( "(return_call $apply "
          <> operand scope fn
          <> " "
          <> operand scope arg
          <> " (local.get $k))"
      )
  BTail fn [arg, next] ->
    line
      ( "(return_call $apply2 "
          <> operand scope fn
          <> " "
          <> operand scope arg
          <> " "
          <> operand scope next
          <> " (local.get $k))"
      )
  BTail fn (arg : rest) ->
    let n = 1 + length rest
        cast = "(ref.cast (ref " <> closureType n <> ") " <> operand scope fn <> ")"
     in line
          ( "(return_call_ref "
              <> codeType n
              <> " "
              <> operand scope arg
              <> " "
              <> operand scope fn
              <> " (ref.null eq) (struct.get "
              <> closureType n
              <> " $env "
              <> cast
              <> ") (local.get $k)"
              <> mconcat [" " <> operand scope given | given <- rest]
              <> " (struct.get "
              <> closureType n
              <> " $code "
              <> cast
              <> "))"
          )
  BTail _ [] -> line "(unreachable)"
  -- The callee is known, so this is a direct call and not one through
  -- '$apply'. It reads its environment from the closure, which is also its
  -- self.
  BCall blockId fn args -> case scNative scope of
    Nothing -> line (directCall blockId fn args "(return_call" "(local.get $k)")
    -- A worker answers what its tail call answers. Another worker that
    -- answers the same way is a tail call too; anything else is called with
    -- an empty continuation, which it is safe to give a pure callee.
    Just result
      | nativeOf program blockId == Just result ->
          line (nativeCall blockId fn args "(return_call" "(local.get $depth)")
      | otherwise ->
          line ("(return " <> fromValue result (directCall blockId fn args "(call" "(ref.null $Frame)") <> ")")
  BPerform effect operation arg ->
    line
      ( "(return_call $perform (i32.const "
          <> int (effectNumber tables effect)
          <> ") (i32.const "
          <> int (operationNumber tables operation)
          <> ") "
          <> operand scope arg
          <> " (local.get $k))"
      )
  -- A push replaces the continuation this block holds. The old one becomes
  -- the new frame's tail, so nothing is lost.
  BPush blockId captures rest ->
    line
      ( "(local.set $k (struct.new $Return (i32.const 0) (local.get $k) (call $nearest (local.get $k)) "
          <> codeRef blockId
          <> " "
          <> env captures
          <> "))"
      )
      <> emitBody scope indent rest
  BMark handler rest ->
    line ("(local.set $k " <> mark scope handler <> ")")
      <> emitBody scope indent rest
  -- The bound half runs inside a block that answers the join's value, and a
  -- jump is a branch out of it. Every other way out of the bound half has
  -- already pushed the frame and left the function. A join of an int or a
  -- bool hands over a plain number.
  BJoin ty bound _ rest ->
    line ("(local.set " <> target <> " (block " <> label <> " (result " <> wasmType joinRep <> ")")
      <> emitBody scope {scJoin = Just (label, joinRep)} (indent + 2) bound
      <> line "  (unreachable)))"
      <> emitBody (bindSlot ty raw scope) indent rest
    where
      label = "$j" <> int slot
      joinRep = plainOrRef (repOf (mpTypes program) ty)
      raw = joinRep /= RRef
      target = if raw then plainLocal joinRep slot else "$l" <> int slot
  BHold effect value next ->
    line
      ( "(return_call $hold (i32.const "
          <> int (effectNumber tables effect)
          <> ") "
          <> operand scope value
          <> " "
          <> operand scope next
          <> " (local.get $k))"
      )
  BJump value -> case scJoin scope of
    Just (label, r) -> line ("(br " <> label <> " " <> asJoined r value <> ")")
    Nothing -> line "(unreachable)"
  -- On the Wasm stack while there is room, which is nearly always: the call
  -- comes straight back with the answer and the rest runs here. A callee
  -- that cannot perform cannot be captured across, so an empty continuation
  -- is all it needs, and '$ret' on an empty one returns. Past the limit the
  -- frame block runs the rest instead, and the call goes in tail position
  -- the way any other does, so a deep recursion is as deep as the heap.
  -- In a worker there is no heap road, because there is no continuation to
  -- hang a frame on. Past the budget it calls the machine's entry with an
  -- empty one instead: that is one more Wasm frame, and every call under it
  -- takes the heap, so the stack still stops growing.
  --
  -- The machine reads the depth from the global, so a call into it sets the
  -- global from the parameter first and puts back what was there after.
  BPureCall blockId fn args ty _ rest
    | Just _ <- scNative scope ->
        ( case nativeOf program blockId of
            Just _ ->
              line ("(local.set " <> target <> " (if (result " <> wasmType calleeRep <> ") " <> withinBudget)
                <> line ("  (then " <> nativeCall blockId fn args "(call" deeper <> ")")
                <> line ("  (else " <> viaMachine <> ")))")
            Nothing -> line ("(local.set " <> target <> " (block (result (ref eq)) " <> viaMachine <> "))")
        )
          <> emitBody (bindSlot ty raw scope) indent rest
    where
      calleeRep = fromMaybe RRef (nativeOf program blockId)
      raw = calleeRep /= RRef
      target = if raw then plainLocal calleeRep slot else "$l" <> int slot
      cost = maybe 0 (frameCost program) (M.lookup blockId (mpBlocks program))
      deeper = "(i32.add (local.get $depth) (i32.const " <> int cost <> "))"
      withinBudget = "(i32.lt_u (local.get $depth) (i32.const " <> int (stackBudget - cost) <> "))"
      viaMachine =
        "(local.set $saved (global.get $depth)) (global.set $depth "
          <> deeper
          <> ") "
          <> fromValue calleeRep (directCall blockId fn args "(call" "(ref.null $Frame)")
          <> " (global.set $depth (local.get $saved))"
  BPureCall blockId fn args ty (frame, captures) rest ->
    line ("(if (i32.lt_u (global.get $depth) (i32.const " <> int (stackBudget - cost) <> "))")
      <> line "  (then"
      <> counted (line ("    (local.set " <> target <> " " <> callee <> ")"))
      <> emitBody (bindSlot ty raw scope) (indent + 4) rest
      <> line "    (unreachable))"
      <> line "  (else"
      <> line
        ( "    (local.set $k (struct.new $Return (i32.const 0) (local.get $k) (call $nearest (local.get $k)) "
            <> codeRef frame
            <> " "
            <> env captures
            <> "))"
        )
      <> line ("    " <> directCall blockId fn args "(return_call" "(local.get $k)")
      <> line "    (unreachable)))"
    where
      cost = maybe 0 (frameCost program) (M.lookup blockId (mpBlocks program))
      deeper = "(i32.add (global.get $depth) (i32.const " <> int cost <> "))"
      -- A callee with a worker hands back a plain number when it can, and
      -- is told its depth. The machine's entry reads the global, so that is
      -- counted around it.
      (callee, raw, target) = case nativeOf program blockId of
        Just r
          | r /= RRef -> (nativeCall blockId fn args "(call" deeper, True, plainLocal r slot)
          | otherwise -> (nativeCall blockId fn args "(call" deeper, False, "$l" <> int slot)
        Nothing -> (directCall blockId fn args "(call" "(ref.null $Frame)", False, "$l" <> int slot)
      counted inner = case nativeOf program blockId of
        Just _ -> inner
        Nothing ->
          line ("    (global.set $depth " <> deeper <> ")")
            <> inner
            <> line ("    (global.set $depth (i32.sub (global.get $depth) (i32.const " <> int cost <> ")))")
  where
    program = scProgram scope
    tables = scTables scope
    slot = nextSlot scope
    line text = B.string7 (replicate indent ' ') <> text <> "\n"
    setLocal value = "(local.set $l" <> int slot <> " " <> value <> ")"
    -- A closure that captures nothing is the same every time, so it is
    -- built once, when the module starts. See 'staticTable'.
    closure (BlockId n) [] = "(global.get $c" <> int n <> ")"
    closure blockId captures =
      "(struct.new " <> closureType (arityOf program blockId) <> " " <> codeRef blockId <> " " <> env captures <> ")"
    env = valueArray scope
    -- A call of an entry that takes every argument. The callee says which
    -- of its parameters are numbers.
    directCall blockId fn args how continuation = case (args, M.lookup blockId (mpBlocks program)) of
      (first : rest, Just callee) ->
        how
          <> " "
          <> blockName blockId
          <> " "
          <> argument callee (bParam callee) first
          <> " "
          <> operand scope fn
          <> " (ref.null eq) "
          <> closureEnv callee fn
          <> " "
          <> continuation
          <> mconcat [" " <> argument callee ty given | (ty, given) <- zip (bArgs callee) rest]
          <> ")"
      _ -> "(unreachable)"
    -- A call of a direct-style worker: no continuation, and no cont.
    nativeCall blockId fn args how depth = case (args, M.lookup blockId (mpBlocks program)) of
      (first : rest, Just callee) ->
        how
          <> " "
          <> nativeName blockId
          <> " "
          <> argument callee (bParam callee) first
          <> " "
          <> operand scope fn
          <> " "
          <> closureEnv callee fn
          <> " "
          <> depth
          <> mconcat [" " <> argument callee ty given | (ty, given) <- zip (bArgs callee) rest]
          <> ")"
      _ -> "(unreachable)"
    -- The environment a closure holds. A block's own closure holds the one
    -- the block was entered with, so a call of itself passes that on.
    closureEnv callee = \case
      OSelf -> "(local.get $env)"
      -- Every member of a group holds the environment this block holds.
      OCode _ -> "(local.get $env)"
      fn ->
        let ty = closureType (1 + length (bArgs callee))
         in "(struct.get " <> ty <> " $env (ref.cast (ref " <> ty <> ") " <> operand scope fn <> "))"
    asJoined = plainOperand scope
    asResult = plainOperand scope
    argument callee ty given = plainOperand scope (fromMaybe RRef (rawParam program callee ty)) given

-- | One field of a record value.
--
-- A flat payload holds it in the variant, past the tag. A record nothing has
-- built holds it as an operand. A closed record holds it at its place in
-- label order, after the labels.
fieldRead :: Scope -> Operand -> Label -> Wat
fieldRead scope source name = case source of
  OLocal index
    | Just (HView names) <- heldAt scope index,
      Just at <- elemIndex name names ->
        "(array.get $Variant (ref.cast (ref $Variant) (local.get $l"
          <> int index
          <> ")) (i32.const "
          <> int (at + 1)
          <> "))"
    | Just (HPending fields) <- heldAt scope index,
      Just field <- lookup name fields ->
        operand scope field
  _ -> case operandType scope source >>= recordLabels (mpTypes program) >>= elemIndex name of
    Just index ->
      "(array.get $Record (ref.cast (ref $Record) "
        <> operand scope source
        <> ") (i32.const "
        <> int (index + 1)
        <> "))"
    Nothing ->
      "(call $field " <> operand scope source <> " (i32.const " <> int (labelNumber tables name) <> "))"
  where
    program = scProgram scope
    tables = scTables scope

-- | Whether the record about to go into a slot is read once, and that once
-- as the payload of a flat case. Then it does not have to exist.
onlyFlatPayload :: Tables -> Int -> Body -> Bool
onlyFlatPayload tables slot body =
  length (filter (== OLocal slot) (bodyOperands body)) == 1
    && flatPayloads body == 1
  where
    flat = tFlat tables
    flatPayloads :: Body -> Int
    flatPayloads = \case
      BVariant name (OLocal index) _ rest
        | index == slot, M.member name flat -> 1 + flatPayloads rest
      other -> sum (map flatPayloads (bodies other))

-- | Whether a local is read only as what a match takes apart, and so need
-- not be built. The arms of those matches may not read it either.
onlyMatched :: Int -> Body -> Bool
onlyMatched slot body =
  length (filter (== OLocal slot) (bodyOperands body)) == matches body
  where
    matches = \case
      BMatch (OLocal index) arms
        | index == slot -> 1 + sum [matches chosen | (name, _, chosen) <- arms, name `elem` [Label "Some", Label "None"]]
      other -> sum (map matches (bodies other))

-- | Every operand a body reads, its handlers', frames' and joins' included.
bodyOperands :: Body -> [Operand]
bodyOperands body = here <> foldMap bodyOperands (bodies body)
  where
    here = case body of
      BPrim _ operands _ _ -> operands
      BClosure _ captures _ _ -> captures
      BRecord fields _ _ -> map snd fields
      BField source _ _ _ -> [source]
      BVariant _ payload _ _ -> [payload]
      BMatch subject _ -> [subject]
      BIf condition _ _ -> [condition]
      BReturn value -> [value]
      BTail fn args -> fn : args
      BCall _ fn args -> fn : args
      BPerform _ _ arg -> [arg]
      BPush _ captures _ -> captures
      BMark handler _ ->
        toList (mhState handler)
          <> snd (mhReturn handler)
          <> mconcat [captures | (_, _, captures) <- mhClauses handler]
      BPureCall _ fn args _ (_, captures) _ -> fn : args <> captures
      BJoin _ _ (_, captures) _ -> captures
      BJump value -> [value]
      BHold _ value next -> [value, next]

-- | The bodies directly inside one.
bodies :: Body -> [Body]
bodies = \case
  BPrim _ _ _ rest -> [rest]
  BClosure _ _ _ rest -> [rest]
  BRecord _ _ rest -> [rest]
  BField _ _ _ rest -> [rest]
  BVariant _ _ _ rest -> [rest]
  BMatch _ arms -> [arm | (_, _, arm) <- arms]
  BIf _ this that -> [this, that]
  BPush _ _ rest -> [rest]
  BMark _ rest -> [rest]
  BPureCall _ _ _ _ _ rest -> [rest]
  BJoin _ bound _ rest -> [bound, rest]
  _ -> []

-- | How many bytes of Wasm stack pure calls may use before one takes the
-- heap instead. The smallest stack an engine here gives is half a megabyte,
-- and this is half of that.
stackBudget :: Int
stackBudget = 256 * 1024

-- | What one activation of a block costs on the Wasm stack, at most. An
-- engine keeps every local and parameter in a slot of its own, and more
-- than one slot when it spills, so this is generous on purpose: running out
-- of stack ends the program, and taking the heap early only costs time.
frameCost :: MachineProgram -> Block -> Int
frameCost program block =
  64 + 16 * (slots * localCount (bBody block) + 5 + length (bArgs block))
  where
    slots = 2 + length (filter (\r -> holdsPlain r program (bBody block)) [RFloat, RInt64])

-- | Whether a body lays down a plain float, or a plain Int64: arithmetic,
-- or a join or a worker call that answers one. Only such a block has the
-- @$f@ or @$w@ locals.
holdsPlain :: Rep -> MachineProgram -> Body -> Bool
holdsPlain wanted program = go
  where
    float ty = repOf (mpTypes program) ty == wanted
    go = \case
      BPrim _ _ ty rest -> float ty || go rest
      BClosure _ _ _ rest -> go rest
      BRecord _ _ rest -> go rest
      BField _ _ _ rest -> go rest
      BVariant _ _ _ rest -> go rest
      BMatch _ arms -> any (\(_, _, chosen) -> go chosen) arms
      BIf _ this that -> go this || go that
      BPush _ _ rest -> go rest
      BMark _ rest -> go rest
      BPureCall _ _ _ ty _ rest -> float ty || go rest
      BJoin ty bound _ rest -> float ty || go bound || go rest
      _ -> False

-- | The values an environment holds, as one fixed array.
valueArray :: Scope -> [Operand] -> Wat
valueArray _ [] = "(global.get $noEnv)"
-- Every value of this block's own environment, in its order, is that
-- environment: nothing changes one once it is built.
valueArray scope captures
  | captures == map OEnv [0 .. length (bEnv (scBlock scope)) - 1] = "(local.get $env)"
valueArray scope captures =
  "(array.new_fixed $Env "
    <> int (length captures)
    <> foldMap ((" " <>) . operand scope) captures
    <> ")"

-- | A record is one array: its labels, as numbers, and then its values.
--
-- This one makes its own labels. It is for a record that arrives from the
-- host, whose shape comes from a signature and not from a block.
record :: Tables -> [(Label, Wat)] -> Wat
record tables fields = recordWith (labelArray tables (map fst fields)) fields

-- | A record a block builds. Its shape is in 'recordShapes', so its labels
-- are a global.
sharedRecord :: Tables -> [(Label, Wat)] -> Wat
sharedRecord tables fields =
  case M.lookup (map fst fields) (tShapes tables) of
    Just index -> recordWith ("(global.get $shape" <> int index <> ")") fields
    Nothing -> record tables fields

recordWith :: Wat -> [(Label, Wat)] -> Wat
recordWith labelsValue fields =
  "(array.new_fixed $Record "
    <> int (1 + length fields)
    <> " "
    <> labelsValue
    <> foldMap ((" " <>) . snd) fields
    <> ")"

labelArray :: Tables -> [Label] -> Wat
labelArray tables names =
  "(array.new_fixed $Labels "
    <> int (length names)
    <> foldMap (\name -> " (i32.const " <> int (labelNumber tables name) <> ")") names
    <> ")"

-- | Every label the program mentions gets a number, so a lookup compares an
-- @i32@ and never a string.
labelNumber :: Tables -> Label -> Int
labelNumber tables name = M.findWithDefault (-1) name (tLabels tables)

labels :: MachineProgram -> [Label]
labels program = nub (foldMap (ofBody . bBody) (M.elems (mpBlocks program)) <> declared)
  where
    -- A case can arrive from the host without the program ever building
    -- it, so every declared case has a number.
    declared = [label | (_, TVariant cases) <- M.elems (mpTypes program), (label, _) <- cases]
    ofBody body = case body of
      -- get builds an option, so both of its cases need a number.
      BPrim PGet _ _ rest -> Label "Some" : Label "None" : ofBody rest
      -- So do to_int, char_at and from_code.
      BPrim PToInt _ _ rest -> Label "Some" : Label "None" : ofBody rest
      BPrim PCharAt _ _ rest -> Label "Some" : Label "None" : ofBody rest
      BPrim PFromCode _ _ rest -> Label "Some" : Label "None" : ofBody rest
      BPrim PParseFloat _ _ rest -> Label "Some" : Label "None" : ofBody rest
      BPrim PParseInt64 _ _ rest -> Label "Some" : Label "None" : ofBody rest
      BPrim _ _ _ rest -> ofBody rest
      BClosure _ _ _ rest -> ofBody rest
      BRecord fields _ rest -> map fst fields <> ofBody rest
      BField _ name _ rest -> name : ofBody rest
      BVariant name _ _ rest -> name : ofBody rest
      BMatch _ arms -> foldMap (\(name, _, chosen) -> name : ofBody chosen) arms
      BIf _ this that -> ofBody this <> ofBody that
      BPush _ _ rest -> ofBody rest
      BMark _ rest -> ofBody rest
      BPureCall _ _ _ _ _ rest -> ofBody rest
      BJoin _ bound _ rest -> ofBody bound <> ofBody rest
      _ -> []

-- | @+@, @-@, @*@ or @/@ of two floats, and @to_float@, as a plain @f64@.
floatArithmetic :: Scope -> PrimOp -> [Operand] -> Maybe Wat
floatArithmetic scope op = \case
  [left, right]
    | RFloat <- operandRep scope left,
      Just instruction <- lookup op [(PAdd, "f64.add"), (PSub, "f64.sub"), (PMul, "f64.mul"), (PDiv, "f64.div")] ->
        Just ("(" <> instruction <> " " <> floatOperand scope left <> " " <> floatOperand scope right <> ")")
  [n]
    | op == PToFloat,
      RInt64 <- operandRep scope n ->
        Just ("(f64.convert_i64_s " <> int64Operand scope n <> ")")
    | op == PToFloat -> Just ("(f64.convert_i32_s " <> intOperand scope n <> ")")
  _ -> Nothing

-- | @+@, @-@, @*@, @/@ and @%@ of two Int64s, and the conversions that
-- answer one, as a plain @i64@.
int64Arithmetic :: Scope -> PrimOp -> [Operand] -> Maybe Wat
int64Arithmetic scope op = \case
  [left, right]
    | RInt64 <- operandRep scope left,
      Just instruction <- lookup op [(PAdd, "i64.add"), (PSub, "i64.sub"), (PMul, "i64.mul"), (PDiv, "call $divide64"), (PMod, "call $remainder64")] ->
        Just ("(" <> instruction <> " " <> int64Operand scope left <> " " <> int64Operand scope right <> ")")
  [n] | op == PToInt64 -> Just ("(i64.extend_i32_s " <> intOperand scope n <> ")")
  [x] | op == PTruncate64 -> Just ("(i64.trunc_sat_f64_s " <> floatOperand scope x <> ")")
  _ -> Nothing

-- | An Int64 operand as the @i64@ inside it.
int64Operand :: Scope -> Operand -> Wat
int64Operand scope = \case
  OLit (LInt64 n) -> "(i64.const " <> B.string7 (show n) <> ")"
  other | Just (RInt64, name) <- rawAt scope other -> "(local.get " <> name <> ")"
  other -> "(call $unboxInt64 " <> operand scope other <> ")"

-- | A float operand as the @f64@ inside it. A literal is never boxed, and a
-- local that is already a plain float is read as it is.
floatOperand :: Scope -> Operand -> Wat
floatOperand scope = \case
  OLit (LFloat x) -> floatConst x
  other | Just (RFloat, name) <- rawAt scope other -> "(local.get " <> name <> ")"
  other -> "(call $unboxFloat " <> operand scope other <> ")"

-- | An operand in the form a plain local of this rep holds.
plainOperand :: Scope -> Rep -> Operand -> Wat
plainOperand scope = \case
  RInt -> intOperand scope
  RBool -> boolOperand scope
  RFloat -> floatOperand scope
  RInt64 -> int64Operand scope
  _ -> operand scope

-- | A float, bit for bit, so no decimal text has to round on the way.
floatConst :: Double -> Wat
floatConst x = "(f64.reinterpret_i64 (i64.const " <> int (fromIntegral (castDoubleToWord64 x)) <> "))"

-- | Whether a primitive answers a plain number: an int or a bool.
answersNumber :: PrimOp -> Bool
answersNumber = \case
  PToFloat -> False
  PShowFloat -> False
  PToInt64 -> False
  PTruncate64 -> False
  PShowInt64 -> False
  PConcat -> False
  PTake -> False
  PDrop -> False
  PShowChar -> False
  PSize -> True
  op -> not (isValuePrim op)

-- | A primitive that answers an int or a bool, as an @i32@.
--
-- @==@ looks at the type of what it compares. Two numbers are one
-- instruction and two strings are a byte walk. Only a record or a variant
-- still needs '$same' to walk it. @!=@ is the same, the other way round.
numberPrim :: Scope -> PrimOp -> [Operand] -> Wat
numberPrim scope op given = case (op, given) of
  (PEq, [left, right]) -> equal left right
  (PNotEq, [left, right]) -> "(i32.eqz " <> equal left right <> ")"
  -- i32.div_s traps on a zero divisor, and the language answers zero, so the
  -- divisor is tested first.
  (PDiv, [left, right]) ->
    "(call $divide " <> intOperand scope left <> " " <> intOperand scope right <> ")"
  -- i32.rem_s traps on a zero divisor too.
  (PMod, [left, right]) ->
    "(call $remainder " <> intOperand scope left <> " " <> intOperand scope right <> ")"
  -- not takes one operand, so it does not reach the pair below.
  (PNot, [only]) -> "(i32.eqz " <> boolOperand scope only <> ")"
  -- Toward zero, and past the int range is its nearest end, NaN 0.
  (PTruncate, [x]) -> "(i32.trunc_sat_f64_s " <> floatOperand scope x <> ")"
  -- Two floats are compared as floats. A NaN is less than nothing.
  (_, [left, right])
    | RFloat <- operandRep scope left,
      Just instruction <- lookup op [(PLess, "f64.lt"), (PGreater, "f64.gt"), (PLessEq, "f64.le"), (PGreaterEq, "f64.ge")] ->
        "(" <> instruction <> " " <> floatOperand scope left <> " " <> floatOperand scope right <> ")"
  (_, [left, right])
    | RInt64 <- operandRep scope left,
      Just instruction <- lookup op [(PLess, "i64.lt_s"), (PGreater, "i64.gt_s"), (PLessEq, "i64.le_s"), (PGreaterEq, "i64.ge_s")] ->
        "(" <> instruction <> " " <> int64Operand scope left <> " " <> int64Operand scope right <> ")"
  (PWrapInt, [n]) -> "(i32.wrap_i64 " <> int64Operand scope n <> ")"
  -- A character is held as its number, so its number is itself.
  (PCode, [c]) -> intOperand scope c
  -- A character count is not a byte count, so this is a scan and not
  -- @array.len@. See '$charLength'.
  (PLength, [string]) -> "(call $charLength " <> operand scope string <> ")"
  (PSize, [xs]) -> "(struct.get $Array $len (ref.cast (ref $Array) " <> operand scope xs <> "))"
  (_, [left, right]) ->
    "(" <> primInstruction op <> " " <> intOperand scope left <> " " <> intOperand scope right <> ")"
  _ -> "(unreachable)"
  where
    equal left right = case operandRep scope left of
      RInt -> "(i32.eq " <> intOperand scope left <> " " <> intOperand scope right <> ")"
      RBool -> "(i32.eq " <> boolOperand scope left <> " " <> boolOperand scope right <> ")"
      -- There is one unit, so two of them are always equal.
      RUnit -> "(i32.const 1)"
      RString -> "(call $bytesEqual " <> operand scope left <> " " <> operand scope right <> ")"
      RFloat -> "(f64.eq " <> floatOperand scope left <> " " <> floatOperand scope right <> ")"
      RInt64 -> "(i64.eq " <> int64Operand scope left <> " " <> int64Operand scope right <> ")"
      _
        | Just ty <- operandType scope left,
          Just fields <- recordLabels (mpTypes (scProgram scope)) ty,
          not (null fields),
          length fields <= 8 ->
            fieldsEqual left right ty fields
      _ -> "(call $same " <> operand scope left <> " " <> operand scope right <> ")"
    -- A closed record's type says where each field is and what it holds, so
    -- two of them are compared field by field, each the way its type says,
    -- and the first that differs ends it. '$same' would test what each field
    -- is before it compared it.
    fieldsEqual left right ty fields = case map fieldEqual fields of
      [] -> "(i32.const 1)"
      tests -> foldr1 (\test rest -> "(if (result i32) " <> test <> " (then " <> rest <> ") (else (i32.const 0)))") tests
      where
        fieldEqual label =
          let a = fieldRead scope left label
              b = fieldRead scope right label
           in case Rep.fieldType (mpTypes (scProgram scope)) ty label of
                Just RInt -> "(i32.eq (call $unboxInt " <> a <> ") (call $unboxInt " <> b <> "))"
                Just RBool -> "(ref.eq " <> a <> " " <> b <> ")"
                Just RUnit -> "(i32.const 1)"
                Just RString -> "(call $bytesEqual " <> a <> " " <> b <> ")"
                Just RFloat -> "(f64.eq (call $unboxFloat " <> a <> ") (call $unboxFloat " <> b <> "))"
                _ -> "(call $same " <> a <> " " <> b <> ")"

-- | A primitive that answers a string. Each one is a call, because each one
-- touches a GC array.
valuePrim :: Scope -> PrimOp -> [Operand] -> Wat
valuePrim scope op given = case (op, given) of
  (PConcat, [left, right]) -> "(call $concat " <> operand scope left <> " " <> operand scope right <> ")"
  (PTake, [string, n]) -> "(call $takeChars " <> operand scope string <> " " <> intOperand scope n <> ")"
  (PDrop, [string, n]) -> "(call $dropChars " <> operand scope string <> " " <> intOperand scope n <> ")"
  -- An array is a view of a GC array of values, and a literal holds every
  -- one of its slots. See @$Array@.
  (PArray, values) ->
    "(call $newArray (array.new_fixed $Items "
      <> int (length values)
      <> foldMap ((" " <>) . operand scope) values
      <> ") (i32.const "
      <> int (length values)
      <> "))"
  -- @get@ answers an option, so it is given the two tags to build one with.
  (PGet, [xs, i]) ->
    "(call $arrayGet "
      <> operand scope xs
      <> " "
      <> intOperand scope i
      <> " (i32.const "
      <> int (labelNumber (scTables scope) (Label "Some"))
      <> ") (i32.const "
      <> int (labelNumber (scTables scope) (Label "None"))
      <> "))"
  -- @char_at@ and @from_code@ answer an option too.
  (PCharAt, [string, i]) ->
    "(call $charAt "
      <> operand scope string
      <> " "
      <> intOperand scope i
      <> " (i32.const "
      <> int (labelNumber (scTables scope) (Label "Some"))
      <> ") (i32.const "
      <> int (labelNumber (scTables scope) (Label "None"))
      <> "))"
  (PFromCode, [n]) ->
    "(call $fromCode "
      <> intOperand scope n
      <> " (i32.const "
      <> int (labelNumber (scTables scope) (Label "Some"))
      <> ") (i32.const "
      <> int (labelNumber (scTables scope) (Label "None"))
      <> "))"
  (PShowChar, [c]) -> "(call $showChar " <> intOperand scope c <> ")"
  (PToFloat, [n]) -> "(struct.new $Flt (f64.convert_i32_s " <> intOperand scope n <> "))"
  (PShowFloat, [x]) -> "(call $showFloat " <> floatOperand scope x <> ")"
  (PShowInt64, [n]) -> "(call $showInt64 " <> int64Operand scope n <> ")"
  (PParseInt64, [string]) ->
    "(call $parseInt64 "
      <> operand scope string
      <> " (i32.const "
      <> int (labelNumber (scTables scope) (Label "Some"))
      <> ") (i32.const "
      <> int (labelNumber (scTables scope) (Label "None"))
      <> "))"
  (PParseFloat, [string]) ->
    "(call $parseFloat "
      <> operand scope string
      <> " (i32.const "
      <> int (labelNumber (scTables scope) (Label "Some"))
      <> ") (i32.const "
      <> int (labelNumber (scTables scope) (Label "None"))
      <> "))"
  -- @to_int@ answers an option too.
  (PToInt, [string]) ->
    "(call $toInt "
      <> operand scope string
      <> " (i32.const "
      <> int (labelNumber (scTables scope) (Label "Some"))
      <> ") (i32.const "
      <> int (labelNumber (scTables scope) (Label "None"))
      <> "))"
  (PSet, [xs, i, v]) -> "(call $arraySet " <> operand scope xs <> " " <> intOperand scope i <> " " <> operand scope v <> ")"
  (PPush, [xs, v]) -> "(call $arrayPush " <> operand scope xs <> " " <> operand scope v <> ")"
  (PSlice, [xs, from, to]) ->
    "(call $arraySlice " <> operand scope xs <> " " <> intOperand scope from <> " " <> intOperand scope to <> ")"
  (PAppend, [xs, ys]) -> "(call $arrayAppend " <> operand scope xs <> " " <> operand scope ys <> ")"
  (PRepeat, [n, v]) -> "(call $arrayRepeat " <> intOperand scope n <> " " <> operand scope v <> ")"
  _ -> "(unreachable)"

-- | Where a block finds a value, as an expression.
--
-- A string literal needs the program, because it becomes a copy of a data
-- segment and the segment is named by its position. A local that is a plain
-- number becomes a value here, where a value is needed.
operand :: Scope -> Operand -> Wat
operand scope = \case
  OLit (LString text) ->
    case M.lookup text (tStrings (scTables scope)) of
      Just index
        | longLiteral text -> "(ref.as_non_null (global.get $s" <> int index <> "))"
        | otherwise -> "(global.get $s" <> int index <> ")"
      Nothing -> "(unreachable)"
  OLit (LFloat x) -> "(struct.new $Flt " <> floatConst x <> ")"
  OLit (LInt64 n) -> "(struct.new $I64 (i64.const " <> B.string7 (show n) <> "))"
  OLit lit -> boxed (scalar lit)
  other | Just (r, name) <- rawAt scope other -> case r of
    RInt -> "(call $boxInt (local.get " <> name <> "))"
    RFloat -> "(struct.new $Flt (local.get " <> name <> "))"
    RInt64 -> "(struct.new $I64 (local.get " <> name <> "))"
    _ -> "(ref.i31 (local.get " <> name <> "))"
  -- A flat payload or a record nothing built, wanted as a value after all:
  -- it is built here.
  OLocal index
    | Just (HView names) <- heldAt scope index ->
        sharedRecord (scTables scope) [(name, fieldRead scope (OLocal index) name) | name <- names]
    | Just (HPending fields) <- heldAt scope index ->
        sharedRecord (scTables scope) [(name, operand scope field) | (name, field) <- fields]
  OParam -> "(local.get $param)"
  OSelf -> "(ref.as_non_null (local.get $self))"
  -- A member of a recursive group. Every member takes the same environment,
  -- so this is the one this block already holds.
  OCode blockId ->
    "(struct.new "
      <> closureType (arityOf (scProgram scope) blockId)
      <> " "
      <> codeRef blockId
      <> " (local.get $env))"
  OCont -> "(ref.as_non_null (local.get $cont))"
  OEnv index -> "(array.get $Env (local.get $env) (i32.const " <> int index <> "))"
  OLocal index -> "(local.get $l" <> int index <> ")"
  OArg index -> "(local.get $a" <> int index <> ")"
  -- A clause and a return clause are no closure, so what the handler holds
  -- comes where their self would. See '$ret' and '$perform'.
  OState -> "(ref.as_non_null (local.get $self))"

-- | Every scalar is one @i32@. false is 0 and unit is 0, because the
-- typechecker already proved which of the three a value is.
scalar :: Lit -> Int
scalar = \case
  LInt n -> n
  LBool True -> 1
  LBool False -> 0
  LString _ -> 0
  LChar c -> fromEnum c
  -- Never an i32: see 'floatOperand'.
  LFloat _ -> 0
  LInt64 _ -> 0
  LUnit -> 0

-- | An int operand as the @i32@ inside it. A literal is never boxed, and a
-- local that is already a plain number is read as it is.
intOperand :: Scope -> Operand -> Wat
intOperand scope = \case
  OLit lit -> "(i32.const " <> int (scalar lit) <> ")"
  other | Just (_, name) <- rawAt scope other -> "(local.get " <> name <> ")"
  other -> unboxInt (operand scope other)

-- | A bool operand as an @i32@ that is 0 or 1.
boolOperand :: Scope -> Operand -> Wat
boolOperand scope = \case
  OLit lit -> "(i32.const " <> int (scalar lit) <> ")"
  other | Just (_, name) <- rawAt scope other -> "(local.get " <> name <> ")"
  other -> unboxBool (operand scope other)

-- | An int is an i31 or a @$Num@, so taking one apart is a test.
unboxInt :: Wat -> Wat
unboxInt value = "(call $unboxInt " <> value <> ")"

-- | A bool and a unit are always an i31.
unboxBool :: Wat -> Wat
unboxBool value = "(i31.get_u (ref.cast (ref i31) " <> value <> "))"

-- | A scalar of a known surface type, as an @i32@. The boundary is where
-- types are surface types, so this is what the boundary uses.
unboxAs :: MachineProgram -> Ty -> Wat -> Wat
unboxAs program ty value = case scalarOf program ty of
  TInt -> unboxInt value
  -- A character is held as its number.
  TChar -> unboxInt value
  TFloat -> "(call $unboxFloat " <> value <> ")"
  TInt64 -> "(call $unboxInt64 " <> value <> ")"
  _ -> unboxBool value

-- | The other direction: an @i32@ of a known surface type, as a value.
boxAs :: MachineProgram -> Ty -> Wat -> Wat
boxAs program ty value = case scalarOf program ty of
  TInt -> "(call $boxInt " <> value <> ")"
  TChar -> "(call $boxInt " <> value <> ")"
  TFloat -> "(struct.new $Flt " <> value <> ")"
  TInt64 -> "(struct.new $I64 " <> value <> ")"
  _ -> "(ref.i31 " <> value <> ")"

-- | Look under declared names until a type that is not one appears.
scalarOf :: MachineProgram -> Ty -> Ty
scalarOf program = \case
  TNamed name args
    | Just inner <- expand (mpTypes program) name args -> scalarOf program inner
  other -> other

primInstruction :: PrimOp -> Wat
primInstruction = \case
  PAdd -> "i32.add"
  PSub -> "i32.sub"
  PMul -> "i32.mul"
  PLess -> "i32.lt_s"
  PGreater -> "i32.gt_s"
  PLessEq -> "i32.le_s"
  PGreaterEq -> "i32.ge_s"
  PNot -> "i32.eqz"
  -- Every one of these is a call, not an instruction. See 'prim'.
  PCharAt -> "unreachable"
  PCode -> "unreachable"
  PFromCode -> "unreachable"
  PShowChar -> "unreachable"
  PToFloat -> "unreachable"
  PTruncate -> "unreachable"
  PParseFloat -> "unreachable"
  PShowFloat -> "unreachable"
  PToInt64 -> "unreachable"
  PWrapInt -> "unreachable"
  PParseInt64 -> "unreachable"
  PShowInt64 -> "unreachable"
  PTruncate64 -> "unreachable"
  PDiv -> "unreachable"
  PMod -> "unreachable"
  PEq -> "unreachable"
  PNotEq -> "unreachable"
  PConcat -> "unreachable"
  PLength -> "unreachable"
  PTake -> "unreachable"
  PDrop -> "unreachable"
  PArray -> "unreachable"
  PSize -> "unreachable"
  PGet -> "unreachable"
  PSet -> "unreachable"
  PPush -> "unreachable"
  PSlice -> "unreachable"
  PAppend -> "unreachable"
  PRepeat -> "unreachable"
  PToInt -> "unreachable"

mark :: Scope -> MHandler -> Wat
mark scope handler =
  "(struct.new $Mark (i32.const 1) (local.get $k) (call $nearest (local.get $k)) (i32.const "
    <> int (effectNumber tables (mhEffect handler))
    <> ") "
    <> codeRef returnBlock
    <> " "
    <> envOf returnCaptures
    <> " "
    <> clauses
    <> " "
    <> maybe "(ref.null eq)" (operand scope) (mhState handler)
    <> " (i32.const 0))"
  where
    (returnBlock, returnCaptures) = mhReturn handler
    clauses = case clauseSet (scProgram scope) handler >>= (`M.lookup` tClauseSets tables) of
      Just index -> "(ref.as_non_null (table.get $clauseSets (i32.const " <> int index <> ")))"
      Nothing ->
        "(array.new_fixed $Clauses "
          <> int (length (mhClauses handler))
          <> foldMap clause (mhClauses handler)
          <> ")"
    clause (operation, blockId, captures) =
      " (struct.new $Clause (i32.const "
        <> int (operationNumber tables operation)
        <> ") "
        <> codeRef blockId
        <> " "
        <> envOf captures
        <> " (i32.const "
        <> int (clauseMode (scProgram scope) handler operation blockId)
        <> ")"
        <> ")"
    tables = scTables scope
    envOf = valueArray scope

effectNumber :: Tables -> Effect -> Int
effectNumber tables effect = M.findWithDefault (-1) effect (tEffects tables)

operationNumber :: Tables -> Operation -> Int
operationNumber tables operation = M.findWithDefault (-1) operation (tOperations tables)
