-- | Core to the defunctionalised machine.
--
-- The roadmap calls for three passes. They are one walk here, because each
-- one asks the same question at the same place: what does this piece of code
-- need from outside itself?
--
-- * __Closure conversion.__ A lambda becomes a block plus the list of values
--   to capture. 'Compiler.Core.Free' answers what to capture, and the list
--   order fixes the layout, so a captured value is reached by position.
-- * __Lambda lifting.__ A block is stored in one flat map as it is built, so
--   nothing nests.
-- * __CPS and defunctionalisation.__ A @let@ whose bound expression is a
--   call, a perform or a handle turns into a frame: the rest of the block
--   becomes its own block, and the values it still needs become that block's
--   environment. The frame variants are therefore made for the program.
--
-- A block ends in one of four ways: it returns a value to the continuation,
-- it tail calls, it performs, or it pushes something and carries on. Nothing
-- is left half-evaluated, because Core is already in A-normal form.
module Compiler.Machine.Lower
  ( lowerMachine,
    MachineError (..),
    renderMachineError,
  )
where

import Compiler.Core.Free (freeVars, freeVarsOfGroup, freeVarsOfLambda)
import Compiler.Core.Types
import Compiler.Machine.Types
import Compiler.Types (Label, Operation)
import Control.Monad.Except (ExceptT, runExceptT, throwError)
import Control.Monad.State.Strict (State, gets, modify', runState)
import Data.Map qualified as M
import Data.Set qualified as S

-- | How the block being built reaches each name it can see.
data Ctx = Ctx
  { ctxNames :: M.Map Name Operand,
    ctxNextLocal :: Int
  }

-- | Lowering runs after the typechecker and after Core, so this means a bug
-- in this file.
newtype MachineError = NameNotReachable Name
  deriving (Eq, Ord, Show)

renderMachineError :: MachineError -> String
renderMachineError (NameNotReachable name) =
  "internal error: " <> show name <> " is not reachable from its block"

data Build = Build
  { buildNext :: Int,
    buildBlocks :: M.Map BlockId Block
  }

newtype Lower a = Lower (ExceptT MachineError (State Build) a)
  deriving newtype (Functor, Applicative, Monad)

lowerMachine :: CoreProgram a -> Either MachineError MachineProgram
lowerMachine program =
  case run (lowerBody (Ctx mempty 0) (cpBody program) >>= emit "main" 0) of
    (Left err, _) -> Left err
    (Right entry, build) ->
      Right
        MachineProgram
          { mpBlocks = buildBlocks build,
            mpEntry = entry,
            mpTypes = cpTypes program,
            mpDecls = cpDecls program
          }
  where
    run (Lower action) = runState (runExceptT action) (Build 0 mempty)

-- | Store a finished block and hand back its name.
emit :: String -> Int -> Body -> Lower BlockId
emit name envSize body = do
  blockId <- reserve
  emitAt blockId name envSize body
  pure blockId

-- | Take the next block name without building anything for it yet.
--
-- A recursive group needs this: every block of it names the others, so the
-- names have to exist before any of the bodies is built.
reserve :: Lower BlockId
reserve = Lower $ do
  next <- gets buildNext
  modify' $ \build -> build {buildNext = next + 1}
  pure (BlockId next)

-- | Store a finished block under a name already taken.
emitAt :: BlockId -> String -> Int -> Body -> Lower ()
emitAt blockId name envSize body = Lower $ do
  let block = Block {bName = name, bEnvSize = envSize, bBody = body}
  modify' $ \build -> build {buildBlocks = M.insert blockId block (buildBlocks build)}

-------------------------------------------------------------------------------
-- blocks
-------------------------------------------------------------------------------

-- | Build a block, and say what the block being built now must hand it.
--
-- @captured@ is what the new block reads from outside, in the order that
-- fixes its environment layout. @extra@ is what it reaches without an
-- environment: its parameter, its continuation, or itself.
buildBlock ::
  Ctx ->
  String ->
  [Name] ->
  M.Map Name Operand ->
  Core a ->
  Lower (BlockId, [Operand])
buildBlock ctx name captured extra body = do
  captures <- traverse (nameOperand ctx) captured
  let inner =
        Ctx
          { ctxNames = M.union extra (M.fromList (zip captured (map OEnv [0 ..]))),
            ctxNextLocal = 0
          }
  lowered <- lowerBody inner body
  blockId <- emit name (length captured) lowered
  pure (blockId, captures)

-- | The block of a lambda.
makeClosure :: Ctx -> Name -> Core a -> Lower (BlockId, [Operand])
makeClosure ctx param lambdaBody =
  buildBlock
    ctx
    ("lam_" <> nameHint param)
    (S.toList (freeVarsOfLambda param lambdaBody))
    (M.singleton param OParam)
    lambdaBody

-- | The blocks of a recursive group, and the one environment they share.
--
-- Every block takes the same captured values, so a member reaches another by
-- naming its code and handing it the environment it already holds. A member
-- reaches itself through 'OSelf', which is the same closure without building
-- one. So nothing captures a name of the group, and a group of functions
-- that call each other has no cycle in it.
--
-- The names are taken before any body is built, because each body names the
-- others.
makeGroup :: Ctx -> [(Name, Name, Core a)] -> Lower ([BlockId], [Operand])
makeGroup ctx group = do
  blockIds <- traverse (const reserve) group
  captures <- traverse (nameOperand ctx) captured
  let siblings = M.fromList (zip names (map OCode blockIds))
  mapM_ (one siblings) (zip blockIds group)
  pure (blockIds, captures)
  where
    names = [name | (name, _, _) <- group]
    captured = S.toList (freeVarsOfGroup group)
    one siblings (blockId, (name, param, lambdaBody)) = do
      let inner =
            Ctx
              { ctxNames =
                  M.unions
                    [ M.singleton param OParam,
                      M.singleton name OSelf,
                      siblings,
                      M.fromList (zip captured (map OEnv [0 ..]))
                    ],
                ctxNextLocal = 0
              }
      lowered <- lowerBody inner lambdaBody
      emitAt blockId ("rec_" <> nameHint name) (length captured) lowered

-- | The block that runs after a call comes back. Its parameter is the value
-- the call produced, and its environment is what the rest of the code still
-- needs.
makeFrame :: Ctx -> Name -> Core a -> Lower (BlockId, [Operand])
makeFrame ctx name rest =
  buildBlock
    ctx
    ("k_" <> nameHint name)
    (S.toList (S.delete name (freeVars rest)))
    (M.singleton name OParam)
    rest

lowerHandler :: Ctx -> CoreHandler (Core a) -> Lower MHandler
lowerHandler ctx handler = do
  mhReturn <- uncurry (makeFrame ctx) (chReturn handler)
  mhClauses <- traverse (lowerClause ctx) (chClauses handler)
  pure MHandler {mhEffect = chEffect handler, mhReturn, mhClauses}

-- | A clause is entered with two values, so its continuation is 'OCont' and
-- neither of the two is in its environment.
lowerClause ::
  Ctx -> CoreClause (Core a) -> Lower (Operation, BlockId, [Operand])
lowerClause ctx clause = do
  (blockId, captures) <-
    buildBlock
      ctx
      ("op_" <> nameHint (ccParam clause))
      (S.toList free)
      extra
      (ccBody clause)
  pure (ccOperation clause, blockId, captures)
  where
    free =
      S.delete (ccParam clause) $
        S.delete (ccContinuation clause) (freeVars (ccBody clause))
    extra =
      M.fromList [(ccParam clause, OParam), (ccContinuation clause, OCont)]

-------------------------------------------------------------------------------
-- bodies
-------------------------------------------------------------------------------

-- | Lower a term whose value goes to the current continuation.
lowerBody :: Ctx -> Core a -> Lower Body
lowerBody ctx (Core _ core) = case core of
  CAtom atom -> BReturn <$> atomOperand ctx atom
  CPrim op atoms -> do
    operands <- traverse (atomOperand ctx) atoms
    pure (BPrim op operands (BReturn (OLocal (ctxNextLocal ctx))))
  CLam param lambdaBody -> do
    (blockId, captures) <- makeClosure ctx param lambdaBody
    pure (BClosure blockId captures (BReturn (OLocal (ctxNextLocal ctx))))
  -- One closure per member, each over the same captured values. They are
  -- built one after another, and none of them reads another, so the order
  -- does not matter.
  CLetRec group letBody -> do
    (blockIds, captures) <- makeGroup ctx group
    let bound = foldl (flip bindLocal) ctx [name | (name, _, _) <- group]
    rest <- lowerBody bound letBody
    pure (foldr (\blockId -> BClosure blockId captures) rest blockIds)
  CApp fn arg -> BTail <$> atomOperand ctx fn <*> atomOperand ctx arg
  CPerform effect operation arg ->
    BPerform effect operation <$> atomOperand ctx arg
  CRecord fields -> do
    operands <- traverse (\(name, atom) -> (,) name <$> atomOperand ctx atom) fields
    pure (BRecord operands (BReturn (OLocal (ctxNextLocal ctx))))
  CField record name -> do
    operand <- atomOperand ctx record
    pure (BField operand name (BReturn (OLocal (ctxNextLocal ctx))))
  CVariant name payload -> do
    operand <- atomOperand ctx payload
    pure (BVariant name operand (BReturn (OLocal (ctxNextLocal ctx))))
  CMatch subject arms -> do
    operand <- atomOperand ctx subject
    BMatch operand <$> traverse (lowerArm ctx) arms
  CIf condition this that ->
    BIf
      <$> atomOperand ctx condition
      <*> lowerBody ctx this
      <*> lowerBody ctx that
  CHandle handleBody handler -> do
    mhandler <- lowerHandler ctx handler
    BMark mhandler <$> lowerBody ctx handleBody
  CLet name bound rest -> lowerLet ctx name bound rest

-- | One arm. Its payload is the next local, so every arm starts from the
-- same place.
lowerArm :: Ctx -> (Label, Name, Core a) -> Lower (Label, Body)
lowerArm ctx (name, bound, body) =
  (,) name <$> lowerBody (bindLocal bound ctx) body

-- | A binding that needs no frame is done in place. Everything else splits
-- the block in two.
lowerLet :: Ctx -> Name -> Core a -> Core a -> Lower Body
lowerLet ctx name bound rest = case coreBody bound of
  -- An atom needs no local at all. The name is another way to say the same
  -- operand.
  CAtom atom -> do
    operand <- atomOperand ctx atom
    lowerBody ctx {ctxNames = M.insert name operand (ctxNames ctx)} rest
  CPrim op atoms -> do
    operands <- traverse (atomOperand ctx) atoms
    BPrim op operands <$> lowerBody (bindLocal name ctx) rest
  CRecord fields -> do
    operands <- traverse (\(field, atom) -> (,) field <$> atomOperand ctx atom) fields
    BRecord operands <$> lowerBody (bindLocal name ctx) rest
  CField record field -> do
    operand <- atomOperand ctx record
    BField operand field <$> lowerBody (bindLocal name ctx) rest
  CVariant field payload -> do
    operand <- atomOperand ctx payload
    BVariant field operand <$> lowerBody (bindLocal name ctx) rest
  CLam param lambdaBody -> do
    (blockId, captures) <- makeClosure ctx param lambdaBody
    BClosure blockId captures <$> lowerBody (bindLocal name ctx) rest
  -- The rest becomes a block of its own, and the call runs in tail position
  -- with that block waiting for it.
  _ -> do
    (blockId, captures) <- makeFrame ctx name rest
    BPush blockId captures <$> lowerBody ctx bound

-------------------------------------------------------------------------------
-- operands
-------------------------------------------------------------------------------

bindLocal :: Name -> Ctx -> Ctx
bindLocal name ctx =
  Ctx
    { ctxNames = M.insert name (OLocal (ctxNextLocal ctx)) (ctxNames ctx),
      ctxNextLocal = ctxNextLocal ctx + 1
    }

atomOperand :: Ctx -> Atom -> Lower Operand
atomOperand _ (ALit lit) = pure (OLit lit)
atomOperand ctx (AVar name) = nameOperand ctx name

nameOperand :: Ctx -> Name -> Lower Operand
nameOperand ctx name = case M.lookup name (ctxNames ctx) of
  Just operand -> pure operand
  Nothing -> Lower (throwError (NameNotReachable name))
