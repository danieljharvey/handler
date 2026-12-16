-- | The defunctionalised machine: one program, one flat list of code blocks.
--
-- Three things are gone by the time a program reaches here.
--
-- 1. Nested functions. Every code block is top level, named by a 'BlockId'.
-- 2. The runtime name lookup. A block reaches a captured value by position,
--    'OEnv', and a value it bound itself by position, 'OLocal'. The layout is
--    fixed when the block is built.
-- 3. The fixed frame set. A frame is a block plus the values it saved, so the
--    variants are generated for the program instead of being the two that
--    "Compiler.Core.Eval" has.
--
-- A closure and a frame have the same shape: a block, and a vector of values
-- for its environment. Entering either binds one incoming value to 'OParam'.
module Compiler.Machine.Types
  ( BlockId (..),
    Operand (..),
    Body (..),
    Block (..),
    Direct (..),
    MHandler (..),
    MachineProgram (..),
    bEnvSize,
    renderMachineProgram,
  )
where

import Compiler.Typecheck.Types (Type)
import Compiler.Types
  ( Effect (..),
    EffectDecl,
    Label (..),
    Lit,
    Operation (..),
    PrimOp,
    TypeTable,
  )
import Data.List (intercalate)
import Data.Map qualified as M
import Data.Text qualified as T

newtype BlockId = BlockId Int
  deriving newtype (Eq, Ord, Show)

-- | Where a block finds a value. Every one of these is a fixed offset or a
-- register, never a name to look up.
data Operand
  = OLit Lit
  | -- | The value this block was entered with.
    OParam
  | -- | The continuation, in a handler clause. No other block has one.
    OCont
  | -- | The closure running this block, so a recursive function can call
    -- itself without capturing itself.
    OSelf
  | -- | A closure over that block, holding this block's environment.
    --
    -- Every block of a recursive group takes the same environment, so one
    -- member reaches another by naming its code. Nothing captures anything,
    -- so a group of functions that call each other needs no cycle.
    OCode BlockId
  | -- | The block's captured environment, by position.
    OEnv Int
  | -- | A value this block bound earlier, by position.
    OLocal Int
  | -- | One of the arguments after the first, in a block that takes several.
    -- The first is still 'OParam'.
    OArg Int
  | -- | What the handler holds now, in one of its clauses or its return
    -- clause.
    OState
  deriving (Eq, Ord, Show)

-- | A handler as the compiler laid it out. The blocks are top level; each
-- operand list says what to capture when the mark is pushed.
data MHandler = MHandler
  { mhEffect :: Effect,
    -- | What the handler holds first, if it holds anything.
    mhState :: Maybe Operand,
    mhReturn :: (BlockId, [Operand]),
    mhClauses :: [(Operation, BlockId, [Operand])],
    -- | The operations whose clause runs where the perform is, with the
    -- perform's own continuation and nothing captured. See
    -- "Compiler.Core.Resume".
    mhInPlace :: [Operation]
  }
  deriving (Eq, Ord, Show)

-- | The body of a block. The first five bind a local and carry on. The rest
-- are the ends: either the block hands a value to the continuation, or it
-- jumps somewhere with the continuation it has.
--
-- Everything that binds a local says the type of what it binds, so a local's
-- type is found where the local is made. It cannot be a list on the block:
-- two arms of a match lay down the same local, and their payloads can have
-- different types.
data Body
  = -- | Bind the next local to the result of a primitive.
    BPrim PrimOp [Operand] Type Body
  | -- | Bind the next local to a new closure over those values.
    BClosure BlockId [Operand] Type Body
  | -- | Bind the next local to a record. The fields arrive in label order.
    BRecord [(Label, Operand)] Type Body
  | -- | Bind the next local to one field of a record.
    BField Operand Label Type Body
  | -- | Bind the next local to a new variant value.
    BVariant Label Operand Type Body
  | -- | Every arm binds the payload as its next local, so they all start
    -- from the same place, the way both halves of an @if@ do. The type is
    -- the payload's.
    BMatch Operand [(Label, Type, Body)]
  | BIf Operand Body Body
  | -- | Hand the value to the current continuation.
    BReturn Operand
  | -- | A call in tail position. It needs no frame.
    BTail Operand [Operand]
  | -- | A call in tail position of a function whose code is known, with
    -- every argument it takes. The block is that function's entry for all of
    -- them at once, and the operand is its closure, which the block reads its
    -- environment from.
    BCall BlockId Operand [Operand]
  | -- | A perform in tail position.
    BPerform Effect Operation Operand
  | -- | Bind the next local to what a direct call answers, when the callee can
    -- perform nothing a handler outside it would serve. Nothing can capture
    -- across such a call, so it may run on the Wasm stack and come straight
    -- back, and the rest carries on in this block.
    --
    -- The Wasm stack is small and a heap frame is not, so a backend may take
    -- the other road instead: push the frame block with its captures, and
    -- make the call in tail position. That block runs the same rest.
    BPureCall BlockId Operand [Operand] Type (BlockId, [Operand]) Body
  | -- | Bind the next local to what the first body answers, then run the
    -- rest here. The first body hands its answer over with 'BJump' wherever
    -- it can. Where it cannot, because it calls, performs or pushes, it
    -- pushes the frame block first, with its captures, and that block runs
    -- the same rest. A join point, in GHC's words.
    BJoin Type Body (BlockId, [Operand]) Body
  | -- | Hand the value to the innermost 'BJoin'.
    BJump Operand
  | -- | The end of a clause run in place, of a handler that holds a value:
    -- the first handler for the effect on the way out holds the second
    -- operand from now on, and the first goes to the continuation.
    BHold Effect Operand Operand
  | -- | Push a frame, then carry on. The frame's block will be entered with
    -- whatever the rest produces.
    BPush BlockId [Operand] Body
  | -- | Push a handler mark, then carry on.
    BMark MHandler Body
  deriving (Eq, Ord, Show)

data Block = Block
  { -- | For reading a dump. It takes no part in anything.
    bName :: String,
    -- | What 'OParam' holds. The entry block is entered with a unit.
    bParam :: Type,
    -- | What each 'OArg' holds: the parameters after the first, of a
    -- closure's block or of an entry that takes every argument. A frame or a
    -- clause has none.
    bArgs :: [Type],
    -- | Whether this is such a block. It is only ever entered by a 'BCall',
    -- never through a closure or a frame, so its signature is its own. A
    -- function of one argument has one with no 'OArg' at all.
    bDirect :: Maybe Direct,
    -- | What each 'OEnv' slot holds, in order.
    bEnv :: [Type],
    bBody :: Body
  }
  deriving (Eq, Ord, Show)

-- | What an entry that takes every argument knows about its function.
data Direct = Direct
  { -- | What the function answers.
    dResult :: Type,
    -- | Whether it can perform nothing a handler outside it would serve.
    dPure :: Bool
  }
  deriving (Eq, Ord, Show)

bEnvSize :: Block -> Int
bEnvSize = length . bEnv

data MachineProgram = MachineProgram
  { mpBlocks :: M.Map BlockId Block,
    mpEntry :: BlockId,
    -- | What each declared type stands for. The layout rules need it, and a
    -- name is a reference now rather than a shape.
    mpTypes :: TypeTable,
    -- | The declarations ride along, because phase 6 turns them into the WIT
    -- interfaces.
    mpDecls :: [EffectDecl]
  }
  deriving (Eq, Ord, Show)

-------------------------------------------------------------------------------
-- dumps
-------------------------------------------------------------------------------

renderMachineProgram :: MachineProgram -> String
renderMachineProgram program =
  unlines
    [ header blockId block <> "\n" <> renderBody 2 (bBody block)
    | (blockId, block) <- M.toList (mpBlocks program)
    ]
  where
    header blockId block =
      show blockId
        <> " "
        <> bName block
        <> " env["
        <> show (bEnvSize block)
        <> "]"
        <> entry blockId
    entry blockId
      | blockId == mpEntry program = "  -- entry"
      | otherwise = ""

renderBody :: Int -> Body -> String
renderBody indent body = case body of
  BPrim op operands _ rest ->
    line (show op <> " " <> unwords (map renderOperand operands)) <> next rest
  BClosure blockId captures _ rest ->
    line ("closure " <> show blockId <> " " <> renderCaptures captures) <> next rest
  BRecord fields _ rest ->
    line
      ( "record {"
          <> intercalate ", " [T.unpack name <> " = " <> renderOperand v | (Label name, v) <- fields]
          <> "}"
      )
      <> next rest
  BField record (Label name) _ rest ->
    line ("field " <> renderOperand record <> "." <> T.unpack name) <> next rest
  BVariant (Label name) payload _ rest ->
    line ("variant " <> T.unpack name <> " " <> renderOperand payload) <> next rest
  BMatch subject arms ->
    line ("match " <> renderOperand subject)
      <> concatMap arm arms
    where
      arm (Label name, _, armBody) =
        line ("case " <> T.unpack name) <> renderBody (indent + 2) armBody
  BIf condition this that ->
    line ("if " <> renderOperand condition)
      <> renderBody (indent + 2) this
      <> line "else"
      <> renderBody (indent + 2) that
  BReturn operand -> line ("return " <> renderOperand operand)
  BTail fn args -> line ("tail " <> renderOperand fn <> concatMap ((" " <>) . renderOperand) args)
  BCall blockId fn args ->
    line ("call " <> show blockId <> " " <> renderOperand fn <> " " <> unwords (map renderOperand args))
  BJoin _ bound (frame, captures) rest ->
    line ("join, or push " <> show frame <> " " <> renderCaptures captures)
      <> renderBody (indent + 2) bound
      <> line "then"
      <> next rest
  BJump value -> line ("jump " <> renderOperand value)
  BHold (Effect effect) value held ->
    line ("hold " <> T.unpack effect <> " " <> renderOperand held <> " and return " <> renderOperand value)
  BPureCall blockId fn args _ (frame, captures) rest ->
    line
      ( "pure call "
          <> show blockId
          <> " "
          <> renderOperand fn
          <> " "
          <> unwords (map renderOperand args)
          <> " or push "
          <> show frame
          <> " "
          <> renderCaptures captures
      )
      <> next rest
  BPerform (Effect effect) (Operation operation) arg ->
    line ("perform " <> T.unpack effect <> "." <> T.unpack operation <> " " <> renderOperand arg)
  BPush blockId captures rest ->
    line ("push " <> show blockId <> " " <> renderCaptures captures) <> next rest
  BMark handler rest ->
    line ("mark " <> show (mhEffect handler) <> " " <> renderHandler handler)
      <> next rest
  where
    line text = replicate indent ' ' <> text <> "\n"
    next = renderBody indent

renderHandler :: MHandler -> String
renderHandler handler =
  maybe "" (\held -> "holding " <> renderOperand held <> " ") (mhState handler)
    <> "return="
    <> renderTarget (mhReturn handler)
    <> " "
    <> unwords clauses
  where
    clauses =
      [ T.unpack operation <> "=" <> renderTarget (blockId, captures)
      | (Operation operation, blockId, captures) <- mhClauses handler
      ]
    renderTarget (blockId, captures) = show blockId <> renderCaptures captures

renderCaptures :: [Operand] -> String
renderCaptures captures = "[" <> intercalate ", " (map renderOperand captures) <> "]"

renderOperand :: Operand -> String
renderOperand = \case
  OLit lit -> show lit
  OParam -> "param"
  OCont -> "cont"
  OSelf -> "self"
  OCode (BlockId blockId) -> "code " <> show blockId
  OEnv index -> "env" <> show index
  OLocal index -> "local" <> show index
  OArg index -> "arg" <> show index
  OState -> "state"
