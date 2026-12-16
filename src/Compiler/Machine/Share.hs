-- | One block for each piece of code, however many times it was made.
--
-- Lowering makes a block for each closure and each frame it meets, and the
-- optimiser can leave the same code in several places: a copy of a
-- function that is inlined at many calls, or the frame after the same call
-- in each copy. Each of those blocks became its own Wasm function, and the
-- engine compiled every one.
--
-- Two blocks that are the same but for their name do the same thing, so
-- every reference to one can go to the other. Making one reference the
-- same can make the blocks that hold it the same too, so it goes round
-- until nothing changes.
module Compiler.Machine.Share (shareBlocks) where

import Compiler.Machine.Types
import Data.Map qualified as M

shareBlocks :: MachineProgram -> MachineProgram
shareBlocks program
  | M.null renames = program
  | otherwise =
      shareBlocks
        program
          { mpBlocks = M.map (renameBlock renames) (M.withoutKeys (mpBlocks program) (M.keysSet renames)),
            mpEntry = rename renames (mpEntry program)
          }
  where
    -- The first of each group of blocks that are the same is kept.
    groups = M.fromListWith (flip (<>)) [(block {bName = ""}, [blockId]) | (blockId, block) <- M.toList (mpBlocks program)]
    renames = M.fromList [(other, kept) | kept : others <- M.elems groups, other <- others]

rename :: M.Map BlockId BlockId -> BlockId -> BlockId
rename renames blockId = M.findWithDefault blockId blockId renames

renameBlock :: M.Map BlockId BlockId -> Block -> Block
renameBlock renames block = block {bBody = body (bBody block)}
  where
    to = rename renames
    operand = \case
      OCode blockId -> OCode (to blockId)
      other -> other
    operands = map operand
    frame (blockId, captured) = (to blockId, operands captured)
    handler h =
      h
        { mhState = operand <$> mhState h,
          mhReturn = frame (mhReturn h),
          mhClauses = [(operation, to blockId, operands captured) | (operation, blockId, captured) <- mhClauses h]
        }
    body = \case
      BPrim op args ty rest -> BPrim op (operands args) ty (body rest)
      BClosure blockId captured ty rest -> BClosure (to blockId) (operands captured) ty (body rest)
      BRecord fields ty rest -> BRecord [(label, operand value) | (label, value) <- fields] ty (body rest)
      BField source label ty rest -> BField (operand source) label ty (body rest)
      BVariant label payload ty rest -> BVariant label (operand payload) ty (body rest)
      BMatch subject arms -> BMatch (operand subject) [(label, ty, body chosen) | (label, ty, chosen) <- arms]
      BIf condition this that -> BIf (operand condition) (body this) (body that)
      BReturn value -> BReturn (operand value)
      BTail fn args -> BTail (operand fn) (map operand args)
      BCall blockId fn args -> BCall (to blockId) (operand fn) (operands args)
      BPerform effect operation arg -> BPerform effect operation (operand arg)
      BPureCall blockId fn args ty after rest -> BPureCall (to blockId) (operand fn) (operands args) ty (frame after) (body rest)
      BJoin ty bound after rest -> BJoin ty (body bound) (frame after) (body rest)
      BJump value -> BJump (operand value)
      BHold effect value next -> BHold effect (operand value) (operand next)
      BPush blockId captured rest -> BPush (to blockId) (operands captured) (body rest)
      BMark h rest -> BMark (handler h) (body rest)
