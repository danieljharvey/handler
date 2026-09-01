-- | The defunctionalised machine, written as a WasmGC module.
--
-- This is a transcription. Every block of "Compiler.Machine.Types" becomes
-- one Wasm function of the single @$Code@ type, so any block can
-- @return_call_ref@ any other and the native stack never grows. The registers
-- a block reads are its parameters, its locals are Wasm locals, and its
-- environment is a GC array read by index.
--
-- Effects and operations get a small integer each, so the handler search
-- compares an @i32@ and never a string.
--
-- The operations the program does not handle become imports. That set is the
-- effect row the typechecker already worked out, which is the same list
-- phase 6 turns into a WIT world.
module Compiler.Wasm.Emit (Host (..), emitModule, hostOperations) where

import Compiler.Machine.Types
import Compiler.Types
import Compiler.Wasm.Host (wasi)
import Compiler.Wasm.Runtime (helpers, types)
import Compiler.Wasm.Wit (functionName, interfaceName, packageName)
import Data.List (nub)
import Data.Map qualified as M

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
  | Component [Effect]

emitModule :: Host -> MachineProgram -> String
emitModule host program =
  unlines $
    ["(module"]
      <> [hostSection host program]
      <> [types]
      <> [declareFuncs]
      <> [helpers]
      <> map (emitBlock program) (M.toList (mpBlocks program))
      <> [hostDispatch host program]
      <> [entry program]
      <> [")"]
  where
    -- ref.func needs the function declared, or the module does not validate.
    declareFuncs =
      "  (elem declare func "
        <> unwords (map blockName (M.keys (mpBlocks program)))
        <> ")"

-- | The entry point. It hands the machine a unit and unboxes the answer, so
-- the boundary carries an @s32@ and nothing else.
entry :: MachineProgram -> String
entry program =
  unlines
    [ "  (func (export \"run\") (result i32)",
      "    (local $answer (ref $Value))",
      "    (local.set $answer",
      "      (call " <> blockName (mpEntry program),
      "        (struct.new $Num (i32.const 0))",
      "        (ref.null $Value) (ref.null $Value)",
      "        (array.new_fixed $Env 0) (ref.null $Frame)))",
      -- A function or a captured continuation cannot cross the boundary. The
      -- runner knows the entry point's type, so it renders those itself.
      "    (if (i32.eqz (ref.test (ref $Num) (local.get $answer)))",
      "      (then (return (i32.const 0))))",
      "    " <> unbox "(local.get $answer)" <> ")"
    ]

-- | What the module needs from outside itself.
hostSection :: Host -> MachineProgram -> String
hostSection Wasi _ = wasi
hostSection (Component imported) program =
  unlines
    [ "  (import \""
        <> packageName
        <> "/"
        <> interfaceName effect
        <> "\" \""
        <> functionName operation
        <> "\" (func $imp"
        <> show number
        <> signature sig
        <> "))"
    | (number, effect, operation, sig) <- importedOperations imported program
    ]
  where
    signature sig =
      concat
        [ " (param i32)" | carries (opParam sig)
        ]
        <> concat [" (result i32)" | carries (opResult sig)]

-- | Send an unhandled operation to the host, by its number.
hostDispatch :: Host -> MachineProgram -> String
hostDispatch host program =
  unlines $
    ["  (func $host (param $op i32) (param $arg (ref $Value)) (result (ref $Value))"]
      <> concatMap (call host) (hostOperations program)
      <> [end host]
  where
    -- Under WASI the host knows one operation. Any other writes a marker
    -- line and traps, so the runner can name it.
    call Wasi (number, _, Operation "print") =
      [ "    (if (i32.eq (local.get $op) (i32.const " <> show number <> ")) (then",
        "      (call $print " <> unbox "(local.get $arg)" <> ")",
        "      (return (struct.new $Num (i32.const 0)))))"
      ]
    call Wasi _ = []
    -- In a component every operation that can arrive here is an import, so
    -- nothing else is reachable.
    call (Component imported) (number, effect, operation) =
      case signatureOf imported program effect operation of
        Nothing -> []
        Just sig ->
          [ "    (if (i32.eq (local.get $op) (i32.const " <> show number <> ")) (then",
            "      (return " <> importCall number sig <> ")))"
          ]
    end Wasi = "    (call $unhandled (local.get $op))\n    (unreachable))"
    end Component {} = "    (unreachable))"
    importCall number sig
      | carries (opResult sig) = "(struct.new $Num " <> callImport number sig <> ")"
      | otherwise = "(struct.new $Num (block (result i32) " <> callImport number sig <> " (i32.const 0)))"
    callImport number sig =
      "(call $imp"
        <> show number
        <> concat [" " <> unbox "(local.get $arg)" | carries (opParam sig)]
        <> ")"

-- | Whether a boundary type is carried as a number. Unit is not.
carries :: Ty -> Bool
carries TUnit = False
carries _ = True

importedOperations ::
  [Effect] -> MachineProgram -> [(Int, Effect, Operation, OpSig)]
importedOperations imported program =
  [ (number, effect, operation, sig)
  | (number, effect, operation) <- hostOperations program,
    effect `elem` imported,
    Just sig <- [signatureOf imported program effect operation]
  ]

signatureOf :: [Effect] -> MachineProgram -> Effect -> Operation -> Maybe OpSig
signatureOf imported program effect operation =
  case [ sig
       | decl <- mpDecls program,
         edName decl == effect,
         edName decl `elem` imported,
         sig <- edOps decl,
         opName sig == operation
       ] of
    (sig : _) -> Just sig
    [] -> Nothing

blockName :: BlockId -> String
blockName (BlockId n) = "$b" <> show n

-------------------------------------------------------------------------------
-- blocks
-------------------------------------------------------------------------------

emitBlock :: MachineProgram -> (BlockId, Block) -> String
emitBlock program (blockId, block) =
  unlines $
    [ "  ;; " <> bName block,
      "  (func " <> blockName blockId <> " (type $Code)",
      "    (param $param (ref $Value)) (param $self (ref null $Value))",
      "    (param $cont (ref null $Value)) (param $env (ref $Env))",
      "    (param $k (ref null $Frame))",
      "    (result (ref $Value))"
    ]
      <> [ "    (local $l" <> show index <> " (ref null $Value))"
         | index <- [0 .. localCount (bBody block) - 1]
         ]
      <> [emitBody program 4 0 (bBody block)]
      <> ["    (unreachable))"]

-- | How many locals the block lays down. Both arms of a branch start from
-- the same count, so the widest arm decides.
localCount :: Body -> Int
localCount = go 0
  where
    go n body = case body of
      BPrim _ _ rest -> go (n + 1) rest
      BClosure _ _ rest -> go (n + 1) rest
      BIf _ this that -> max (go n this) (go n that)
      BPush _ _ rest -> go n rest
      BMark _ rest -> go n rest
      _ -> n

-- | @slot@ is the index the next local gets. Both arms of a branch start
-- from the same one, because only one of them runs.
emitBody :: MachineProgram -> Int -> Int -> Body -> String
emitBody program indent slot body = case body of
  BPrim op operands rest ->
    line (setLocal slot (box (prim op operands)))
      <> emitBody program indent (slot + 1) rest
  BClosure blockId captures rest ->
    line (setLocal slot (closure blockId captures))
      <> emitBody program indent (slot + 1) rest
  BIf condition this that ->
    line ("(if " <> unbox (operand condition))
      <> line "  (then"
      <> emitBody program (indent + 4) slot this
      <> line "    (unreachable))"
      <> line "  (else"
      <> emitBody program (indent + 4) slot that
      <> line "    (unreachable)))"
  BReturn value ->
    line ("(return_call $ret " <> operand value <> " (local.get $k))")
  BTail fn arg ->
    line
      ( "(return_call $apply "
          <> operand fn
          <> " "
          <> operand arg
          <> " (local.get $k))"
      )
  BPerform effect operation arg ->
    line
      ( "(return_call $perform (i32.const "
          <> show (effectNumber program effect)
          <> ") (i32.const "
          <> show (operationNumber program operation)
          <> ") "
          <> operand arg
          <> " (local.get $k))"
      )
  -- A push replaces the continuation this block holds. The old one becomes
  -- the new frame's tail, so nothing is lost.
  BPush blockId captures rest ->
    line
      ( "(local.set $k (struct.new $Return (i32.const 0) (local.get $k) (ref.func "
          <> blockName blockId
          <> ") "
          <> env captures
          <> "))"
      )
      <> emitBody program indent slot rest
  BMark handler rest ->
    line ("(local.set $k " <> mark program handler <> ")")
      <> emitBody program indent slot rest
  where
    line text = replicate indent ' ' <> text <> "\n"
    setLocal index value = "(local.set $l" <> show index <> " " <> value <> ")"
    box value = "(struct.new $Num " <> value <> ")"
    prim op operands = case map operand operands of
      [left, right] ->
        "(" <> primInstruction op <> " " <> unbox left <> " " <> unbox right <> ")"
      _ -> "(unreachable)"
    closure blockId captures =
      "(struct.new $Closure (ref.func " <> blockName blockId <> ") " <> env captures <> ")"
    env captures =
      "(array.new_fixed $Env "
        <> show (length captures)
        <> concatMap ((" " <>) . operand) captures
        <> ")"

operand :: Operand -> String
operand = \case
  OLit lit -> "(struct.new $Num (i32.const " <> show (scalar lit) <> "))"
  OParam -> "(local.get $param)"
  OSelf -> "(ref.as_non_null (local.get $self))"
  OCont -> "(ref.as_non_null (local.get $cont))"
  OEnv index -> "(array.get $Env (local.get $env) (i32.const " <> show index <> "))"
  OLocal index -> "(ref.as_non_null (local.get $l" <> show index <> "))"

-- | Every scalar is one @i32@. false is 0 and unit is 0, because the
-- typechecker already proved which of the three a value is.
scalar :: Lit -> Int
scalar = \case
  LInt n -> n
  LBool True -> 1
  LBool False -> 0
  LUnit -> 0

unbox :: String -> String
unbox value = "(struct.get $Num $v (ref.cast (ref $Num) " <> value <> "))"

primInstruction :: PrimOp -> String
primInstruction = \case
  PAdd -> "i32.add"
  PSub -> "i32.sub"
  PMul -> "i32.mul"
  PEq -> "i32.eq"
  PLess -> "i32.lt_s"
  PGreater -> "i32.gt_s"

mark :: MachineProgram -> MHandler -> String
mark program handler =
  "(struct.new $Mark (i32.const 1) (local.get $k) (i32.const "
    <> show (effectNumber program (mhEffect handler))
    <> ") (ref.func "
    <> blockName returnBlock
    <> ") "
    <> envOf returnCaptures
    <> " (array.new_fixed $Clauses "
    <> show (length (mhClauses handler))
    <> concatMap clause (mhClauses handler)
    <> "))"
  where
    (returnBlock, returnCaptures) = mhReturn handler
    clause (operation, blockId, captures) =
      " (struct.new $Clause (i32.const "
        <> show (operationNumber program operation)
        <> ") (ref.func "
        <> blockName blockId
        <> ") "
        <> envOf captures
        <> ")"
    envOf captures =
      "(array.new_fixed $Env "
        <> show (length captures)
        <> concatMap ((" " <>) . operand) captures
        <> ")"

effectNumber :: MachineProgram -> Effect -> Int
effectNumber program effect =
  M.findWithDefault (-1) effect (effectNumbers (mpDecls program))

operationNumber :: MachineProgram -> Operation -> Int
operationNumber program operation =
  M.findWithDefault (-1) operation (operationNumbers (mpDecls program))
