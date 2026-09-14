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
    MHandler (..),
    MachineProgram (..),
    renderMachineProgram,
  )
where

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
  deriving (Eq, Ord, Show)

-- | A handler as the compiler laid it out. The blocks are top level; each
-- operand list says what to capture when the mark is pushed.
data MHandler = MHandler
  { mhEffect :: Effect,
    mhReturn :: (BlockId, [Operand]),
    mhClauses :: [(Operation, BlockId, [Operand])]
  }
  deriving (Eq, Ord, Show)

-- | The body of a block. The first three bind a local and carry on. The rest
-- are the ends: either the block hands a value to the continuation, or it
-- jumps somewhere with the continuation it has.
data Body
  = -- | Bind the next local to the result of a primitive.
    BPrim PrimOp [Operand] Body
  | -- | Bind the next local to a new closure over those values.
    BClosure BlockId [Operand] Body
  | -- | Bind the next local to a record. The fields arrive in label order.
    BRecord [(Label, Operand)] Body
  | -- | Bind the next local to one field of a record.
    BField Operand Label Body
  | -- | Bind the next local to a new variant value.
    BVariant Label Operand Body
  | -- | Every arm binds the payload as its next local, so they all start
    -- from the same place, the way both halves of an @if@ do.
    BMatch Operand [(Label, Body)]
  | BIf Operand Body Body
  | -- | Hand the value to the current continuation.
    BReturn Operand
  | -- | A call in tail position. It needs no frame.
    BTail Operand Operand
  | -- | A perform in tail position.
    BPerform Effect Operation Operand
  | -- | Push a frame, then carry on. The frame's block will be entered with
    -- whatever the rest produces.
    BPush BlockId [Operand] Body
  | -- | Push a handler mark, then carry on.
    BMark MHandler Body
  deriving (Eq, Ord, Show)

data Block = Block
  { -- | For reading a dump. It takes no part in anything.
    bName :: String,
    bEnvSize :: Int,
    bBody :: Body
  }
  deriving (Eq, Ord, Show)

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
  BPrim op operands rest ->
    line (show op <> " " <> unwords (map renderOperand operands)) <> next rest
  BClosure blockId captures rest ->
    line ("closure " <> show blockId <> " " <> renderCaptures captures) <> next rest
  BRecord fields rest ->
    line
      ( "record {"
          <> intercalate ", " [name <> " = " <> renderOperand v | (Label name, v) <- fields]
          <> "}"
      )
      <> next rest
  BField record (Label name) rest ->
    line ("field " <> renderOperand record <> "." <> name) <> next rest
  BVariant (Label name) payload rest ->
    line ("variant " <> name <> " " <> renderOperand payload) <> next rest
  BMatch subject arms ->
    line ("match " <> renderOperand subject)
      <> concatMap arm arms
    where
      arm (Label name, armBody) =
        line ("case " <> name) <> renderBody (indent + 2) armBody
  BIf condition this that ->
    line ("if " <> renderOperand condition)
      <> renderBody (indent + 2) this
      <> line "else"
      <> renderBody (indent + 2) that
  BReturn operand -> line ("return " <> renderOperand operand)
  BTail fn arg -> line ("tail " <> renderOperand fn <> " " <> renderOperand arg)
  BPerform (Effect effect) (Operation operation) arg ->
    line ("perform " <> effect <> "." <> operation <> " " <> renderOperand arg)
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
  "return=" <> renderTarget (mhReturn handler) <> " " <> unwords clauses
  where
    clauses =
      [ operation <> "=" <> renderTarget (blockId, captures)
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
