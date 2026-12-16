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

import Compiler.Core.Arity (called, pureFunctions)
import Compiler.Core.Free (freeVars, freeVarsOfGroup, freeVarsOfLambda)
import Compiler.Core.Optimise (optimise)
import Compiler.Core.Types
import Compiler.Machine.Types
import Compiler.Typecheck.Types (Type (..))
import Compiler.Types (Label, Operation)
import Control.Monad.Except (ExceptT, runExceptT, throwError)
import Control.Monad.State.Strict (State, gets, modify', runState)
import Data.Foldable (traverse_)
import Data.Map qualified as M
import Data.Maybe (listToMaybe)
import Data.Set qualified as S

-- | How the block being built reaches each name it can see.
data Ctx = Ctx
  { ctxNames :: M.Map Name Operand,
    ctxNextLocal :: Int,
    -- | Whether this block only runs when the Wasm stack was too deep: the
    -- frame block of a pure call. See 'makeFrame'.
    ctxOverflow :: Bool
  }

-- | Lowering runs after the typechecker and after Core, so this means a bug
-- in this file.
data MachineError
  = NameNotReachable Name
  | -- | A call with every argument names a function that has no entry for
    -- them. "Compiler.Core.Arity" and this file disagree about arity.
    NoDirectEntry Name
  | -- | A lambda with no parameters, which nothing makes.
    NoParameters
  deriving (Eq, Ord, Show)

renderMachineError :: MachineError -> String
renderMachineError = \case
  NameNotReachable name ->
    "internal error: " <> show name <> " is not reachable from its block"
  NoDirectEntry name ->
    "internal error: " <> show name <> " is called with every argument but has no entry for that"
  NoParameters ->
    "internal error: a lambda takes no parameters"

data Build = Build
  { buildNext :: Int,
    buildBlocks :: M.Map BlockId Block,
    -- | The entry that takes every argument, of each function that has one.
    buildEntries :: M.Map Name BlockId,
    -- | The functions that need one. Read only.
    buildCalled :: S.Set Name,
    -- | The functions a call may run on the Wasm stack. Read only.
    buildPure :: S.Set Name,
    -- | The frame block that runs the rest after each let, by the let's
    -- name. A pure call writes its rest twice, once in place and once as
    -- this block, and every copy shares it, so the copies do not multiply.
    buildFrames :: M.Map Name BlockId,
    -- | The same for a closure's block, by its parameter.
    buildClosures :: M.Map Name BlockId
  }

newtype Lower a = Lower (ExceptT MachineError (State Build) a)
  deriving newtype (Functor, Applicative, Monad)

-- | "Compiler.Core.Optimise" runs first, so the Core that comes in is the
-- Core the Core machine runs, and the oracle is not moved by it.
lowerMachine :: CoreProgram Ann -> Either MachineError MachineProgram
lowerMachine original =
  case run (lowerBody (Ctx mempty 0 False) (cpBody program) >>= emit "main" [TypeUnit] []) of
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
    program = optimise original
    run (Lower action) =
      runState
        (runExceptT action)
        (Build 0 mempty mempty (called (cpBody program)) (pureFunctions (cpBody program)) mempty mempty)

-- | Store a finished block and hand back its name.
emit :: String -> [Type] -> [Type] -> Body -> Lower BlockId
emit name params env body = do
  blockId <- reserve
  let (param, args) = case params of
        first : rest -> (first, rest)
        [] -> (TypeUnit, [])
  store blockId Block {bName = name, bParam = param, bArgs = args, bDirect = Nothing, bEnv = env, bBody = body}
  pure blockId

-- | Where a block finds each of its parameters: the first is 'OParam' and
-- the rest are 'OArg'.
paramOperands :: [Name] -> M.Map Name Operand
paramOperands params = M.fromList (zip params (OParam : map OArg [0 ..]))

-- | Take the next block name without building anything for it yet.
--
-- A recursive group needs this: every block of it names the others, so the
-- names have to exist before any of the bodies is built. So does an entry
-- that takes every argument, which a recursive call inside the body names.
reserve :: Lower BlockId
reserve = Lower $ do
  next <- gets buildNext
  modify' (\build -> build {buildNext = next + 1})
  pure (BlockId next)

-- | Store a finished block under a name already taken.
store :: BlockId -> Block -> Lower ()
store blockId block =
  Lower (modify' (\build -> build {buildBlocks = M.insert blockId block (buildBlocks build)}))

-------------------------------------------------------------------------------
-- entries that take every argument
-------------------------------------------------------------------------------

-- | Give a function an entry for every argument, if anything calls it that
-- way. The name is fixed now, before the function's own body is lowered,
-- because a recursive call inside it needs to name it.
--
-- A second copy of the same definition finds its entry already there, and
-- builds nothing.
reserveDirect :: Name -> Lower (Maybe BlockId)
reserveDirect fn = do
  needed <- Lower (gets (S.member fn . buildCalled))
  already <- Lower (gets (M.member fn . buildEntries))
  if needed && not already
    then do
      blockId <- reserve
      Lower (modify' (\build -> build {buildEntries = M.insert fn blockId (buildEntries build)}))
      pure (Just blockId)
    else pure Nothing

-- | The entry itself. The first argument is 'OParam' and the rest are
-- 'OArg'. It reads the same environment the function's closure holds, in the
-- same order, because a caller hands it that closure and nothing else.
--
-- @extra@ is what the function reaches without its environment: itself, and
-- in a recursive group the other members, the way their closures do.
buildDirect :: M.Map Name Operand -> [Name] -> Name -> [Name] -> Core Ann -> BlockId -> Lower ()
buildDirect extra captured fn params inner blockId = do
  let names =
        M.unions
          [ paramOperands params,
            extra,
            M.fromList (zip captured (map OEnv [0 ..]))
          ]
  isPure <- Lower (gets (S.member fn . buildPure))
  body <- lowerBody (Ctx names 0 False) inner
  store
    blockId
    Block
      { bName = "all_" <> nameHint fn,
        bParam = maybe TypeUnit nameType (listToMaybe params),
        bArgs = map nameType (drop 1 params),
        bDirect = Just (Direct (annType (coreAnn inner)) isPure),
        bEnv = map nameType captured,
        bBody = body
      }

-------------------------------------------------------------------------------
-- blocks
-------------------------------------------------------------------------------

-- | Build a block, and say what the block being built now must hand it.
--
-- @captured@ is what the new block reads from outside, in the order that
-- fixes its environment layout. @extra@ is what it reaches without an
-- environment: its parameters, its continuation, or itself. @params@ are
-- the names its parameters are bound to.
buildBlock ::
  Bool ->
  Ctx ->
  String ->
  [Name] ->
  [Name] ->
  M.Map Name Operand ->
  Core Ann ->
  Lower (BlockId, [Operand])
buildBlock overflow ctx name params captured extra body = do
  captures <- traverse (nameOperand ctx) captured
  let inner =
        Ctx
          { ctxNames = M.union extra (M.fromList (zip captured (map OEnv [0 ..]))),
            ctxNextLocal = 0,
            ctxOverflow = overflow
          }
  lowered <- lowerBody inner body
  blockId <- emit name (map nameType params) (map nameType captured) lowered
  pure (blockId, captures)

-- | The block of a lambda.
--
-- Like a frame block, it is built once however many copies of the code that
-- makes the closure there are.
-- It takes every parameter at once. The first names the block, since names
-- are unique.
makeClosure :: Ctx -> [Name] -> Core Ann -> Lower (BlockId, [Operand])
makeClosure _ [] _ = Lower (throwError NoParameters)
makeClosure ctx params@(key : _) lambdaBody = do
  existing <- Lower (gets (M.lookup key . buildClosures))
  case existing of
    Just blockId -> (,) blockId <$> traverse (nameOperand ctx) free
    Nothing -> do
      made@(blockId, _) <- buildBlock False ctx ("lam_" <> nameHint key) params free (paramOperands params) lambdaBody
      Lower (modify' (\build -> build {buildClosures = M.insert key blockId (buildClosures build)}))
      pure made
  where
    free = S.toList (freeVarsOfLambda params lambdaBody)

-- | The blocks of a recursive group, and the one environment they share.
--
-- Every block takes the same captured values, so a member reaches another by
-- naming its code and handing it the environment it already holds. A member
-- reaches itself through 'OSelf', which is the same closure without building
-- one. So nothing captures a name of the group, and a group of functions
-- that call each other has no cycle in it.
--
-- The names are taken before any body is built, because each body names the
-- others. A member that a call gives every argument gets that entry too, in
-- the same environment. A group written twice, once in place, is built once.
makeGroup :: Ctx -> [(Name, [Name], Core Ann)] -> Lower ([BlockId], [Operand])
makeGroup ctx group = do
  captures <- traverse (nameOperand ctx) captured
  existing <- Lower (gets (\build -> traverse (\name -> M.lookup name (buildClosures build)) names))
  case existing of
    Just blockIds -> pure (blockIds, captures)
    Nothing -> do
      directs <- traverse reserveDirect names
      blockIds <- traverse (const reserve) group
      Lower (modify' (\build -> build {buildClosures = M.union (M.fromList (zip names blockIds)) (buildClosures build)}))
      let siblings = M.fromList (zip names (map OCode blockIds))
      mapM_ (one siblings) (zip blockIds group)
      sequence_
        [ buildDirect (M.insert name OSelf siblings) captured name params lambdaBody direct
        | (Just direct, (name, params, lambdaBody)) <- zip directs group
        ]
      pure (blockIds, captures)
  where
    names = [name | (name, _, _) <- group]
    captured = S.toList (freeVarsOfGroup group)
    one siblings (blockId, (name, params, lambdaBody)) = do
      let inner =
            Ctx
              { ctxNames =
                  M.unions
                    [ paramOperands params,
                      M.singleton name OSelf,
                      siblings,
                      M.fromList (zip captured (map OEnv [0 ..]))
                    ],
                ctxNextLocal = 0,
                ctxOverflow = False
              }
      lowered <- lowerBody inner lambdaBody
      store
        blockId
        Block
          { bName = "rec_" <> nameHint name,
            bParam = maybe TypeUnit nameType (listToMaybe params),
            bArgs = map nameType (drop 1 params),
            bDirect = Nothing,
            bEnv = map nameType captured,
            bBody = lowered
          }

-- | The block that runs after a call comes back. Its parameter is the value
-- the call produced, and its environment is what the rest of the code still
-- needs.
--
-- One rest can be reached from more than one place, once a pure call writes
-- it in place as well. The block is built the first time and only the
-- captures are worked out after that: the block's layout depends on the
-- names it reads, not on where they come from.
-- | The block that runs the rest once the name is bound: a frame.
--
-- The frame of a pure call is only entered when the Wasm stack was too deep
-- for the call to come straight back, which is rare. So inside it, a pure
-- call takes the heap road and nothing else, and the rest is written once,
-- in that call's own frame, rather than in place as well. Written in place,
-- every frame of a run of pure calls held the whole of the run after it,
-- and the code grew with the square of the run. Every other frame is the
-- road a perform or an impure call always comes back by, so it keeps both.
--
-- A name is bound once, so its frame is one kind or the other, whichever
-- asks for it first.
makeFrame :: Bool -> Ctx -> Name -> Core Ann -> Lower (BlockId, [Operand])
makeFrame overflow ctx name rest = do
  existing <- Lower (gets (M.lookup name . buildFrames))
  case existing of
    Just blockId -> (,) blockId <$> traverse (nameOperand ctx) captured
    Nothing -> do
      made@(blockId, _) <-
        buildBlock overflow ctx ("k_" <> nameHint name) [name] captured (M.singleton name OParam) rest
      Lower (modify' (\build -> build {buildFrames = M.insert name blockId (buildFrames build)}))
      pure made
  where
    captured = S.toList (S.delete name (freeVars rest))

-- | What a handler holds is read as 'OState' in its clauses and its return
-- clause, so none of them captures it.
lowerHandler :: Ctx -> CoreHandler (Core Ann) -> Lower MHandler
lowerHandler ctx handler = do
  mhState <- traverse (atomOperand ctx . snd) (chState handler)
  mhReturn <- case chState handler of
    Nothing -> uncurry (makeFrame False ctx) (chReturn handler)
    Just (held, _) ->
      let (name, rest) = chReturn handler
       in buildBlock
            False
            ctx
            ("k_" <> nameHint name)
            [name]
            (S.toList (S.delete held (S.delete name (freeVars rest))))
            (M.fromList [(name, OParam), (held, OState)])
            rest
  mhClauses <- traverse (lowerClause ctx (fst <$> chState handler)) (chClauses handler)
  pure
    MHandler
      { mhEffect = chEffect handler,
        mhState,
        mhReturn,
        mhClauses,
        mhInPlace = [ccOperation clause | clause <- chClauses handler, ccInPlace clause]
      }

-- | A clause is entered with two values, so its continuation is 'OCont' and
-- neither of the two is in its environment.
lowerClause ::
  Ctx -> Maybe Name -> CoreClause (Core Ann) -> Lower (Operation, BlockId, [Operand])
lowerClause ctx held clause = do
  (blockId, captures) <-
    buildBlock
      False
      ctx
      ("op_" <> nameHint (ccParam clause))
      [ccParam clause]
      (S.toList free)
      extra
      (ccBody clause)
  pure (ccOperation clause, blockId, captures)
  where
    free =
      maybe id S.delete held $
        S.delete (ccParam clause) $
          S.delete (ccContinuation clause) (freeVars (ccBody clause))
    extra =
      M.fromList ([(ccParam clause, OParam), (ccContinuation clause, OCont)] <> [(name, OState) | Just name <- [held]])

-------------------------------------------------------------------------------
-- bodies
-------------------------------------------------------------------------------

-- | Lower a term whose value goes to the current continuation.
--
-- A term that is not an atom is bound to a local and then returned. That
-- local has no name in Core, so its type is the type of the term.
lowerBody :: Ctx -> Core Ann -> Lower Body
lowerBody ctx (Core ann core) = case core of
  CAtom atom -> BReturn <$> atomOperand ctx atom
  CPrim op atoms -> do
    operands <- traverse (atomOperand ctx) atoms
    pure (BPrim op operands (annType ann) returned)
  CLam params lambdaBody -> do
    (blockId, captures) <- makeClosure ctx params lambdaBody
    pure (BClosure blockId captures (annType ann) returned)
  -- One closure per member, each over the same captured values. They are
  -- built one after another, and none of them reads another, so the order
  -- does not matter.
  CLetRec group letBody -> do
    (blockIds, captures) <- makeGroup ctx group
    let names = [name | (name, _, _) <- group]
        bound = foldl (flip bindLocal) ctx names
    rest <- lowerBody bound letBody
    pure (foldr (\(blockId, name) -> BClosure blockId captures (nameType name)) rest (zip blockIds names))
  CApp fn args -> BTail <$> atomOperand ctx fn <*> traverse (atomOperand ctx) args
  CCall fn args -> do
    direct <- Lower (gets (M.lookup fn . buildEntries))
    case direct of
      Nothing -> Lower (throwError (NoDirectEntry fn))
      Just blockId -> BCall blockId <$> nameOperand ctx fn <*> traverse (atomOperand ctx) args
  CPerform effect operation arg ->
    BPerform effect operation <$> atomOperand ctx arg
  CAnswerHolding effect value next ->
    BHold effect <$> atomOperand ctx value <*> atomOperand ctx next
  CRecord fields -> do
    operands <- traverse (\(name, atom) -> (,) name <$> atomOperand ctx atom) fields
    pure (BRecord operands (annType ann) returned)
  CField record name -> do
    operand <- atomOperand ctx record
    pure (BField operand name (annType ann) returned)
  CVariant name payload -> do
    operand <- atomOperand ctx payload
    pure (BVariant name operand (annType ann) returned)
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
  where
    returned = BReturn (OLocal (ctxNextLocal ctx))

-- | One arm. Its payload is the next local, so every arm starts from the
-- same place.
lowerArm :: Ctx -> (Label, Name, Core Ann) -> Lower (Label, Type, Body)
lowerArm ctx (name, bound, body) =
  (,,) name (nameType bound) <$> lowerBody (bindLocal bound ctx) body

-- | A binding that needs no frame is done in place. Everything else splits
-- the block in two.
lowerLet :: Ctx -> Name -> Core Ann -> Core Ann -> Lower Body
lowerLet ctx name bound rest = case coreBody bound of
  -- An atom needs no local at all. The name is another way to say the same
  -- operand.
  CAtom atom -> do
    operand <- atomOperand ctx atom
    lowerBody ctx {ctxNames = M.insert name operand (ctxNames ctx)} rest
  CPrim op atoms -> do
    operands <- traverse (atomOperand ctx) atoms
    BPrim op operands (nameType name) <$> lowerBody (bindLocal name ctx) rest
  CRecord fields -> do
    operands <- traverse (\(field, atom) -> (,) field <$> atomOperand ctx atom) fields
    BRecord operands (nameType name) <$> lowerBody (bindLocal name ctx) rest
  CField record field -> do
    operand <- atomOperand ctx record
    BField operand field (nameType name) <$> lowerBody (bindLocal name ctx) rest
  CVariant field payload -> do
    operand <- atomOperand ctx payload
    BVariant field operand (nameType name) <$> lowerBody (bindLocal name ctx) rest
  CLam params lambdaBody -> do
    direct <- reserveDirect name
    (blockId, captures) <- makeClosure ctx params lambdaBody
    traverse_ (buildDirect mempty (S.toList (freeVarsOfLambda params lambdaBody)) name params lambdaBody) direct
    BClosure blockId captures (nameType name) <$> lowerBody (bindLocal name ctx) rest
  -- A call that cannot perform may come straight back, so the rest is
  -- written in place as well as in its own block.
  CCall fn args -> do
    isPure <- Lower (gets (S.member fn . buildPure))
    direct <- Lower (gets (M.lookup fn . buildEntries))
    case (isPure, direct) of
      -- Already on the heap road: the call pushes its frame, which is a
      -- pure call's frame too.
      (True, Just _) | ctxOverflow ctx -> pushFrameWith True ctx name bound rest
      (True, Just blockId) -> do
        frame <- makeFrame True ctx name rest
        fnOperand <- nameOperand ctx fn
        operands <- traverse (atomOperand ctx) args
        BPureCall blockId fnOperand operands (nameType name) frame
          <$> lowerBody (bindLocal name ctx) rest
      _ -> pushFrame ctx name bound rest
  -- The rest becomes a block of its own, and the call runs in tail position
  -- with that block waiting for it.
  _ -> pushFrame ctx name bound rest

-- | Run the bound half, then the rest.
--
-- Where the bound half can answer without leaving the block, it jumps to the
-- rest, which is written in place. Everywhere else it pushes a frame for the
-- rest first, as it always did. If there is nowhere it can jump from, there
-- is no join, and the rest is only the frame block.
pushFrame :: Ctx -> Name -> Core Ann -> Core Ann -> Lower Body
pushFrame = pushFrameWith False

-- | In a block that only runs when the stack was too deep, the rest is not
-- written in place: the frame is pushed and the bound half returns to it, as
-- it always did. That keeps such a block to what it runs before its next
-- call. See 'makeFrame'.
--
-- Anywhere else the bound half is turned into a join first, to see whether
-- the frame is ever needed on the ordinary road. When the only way the bound
-- half leaves without jumping is a call to a known pure function, the call
-- comes straight back and jumps, and the frame is only for when the stack is
-- too deep. Then it is built that way.
pushFrameWith :: Bool -> Ctx -> Name -> Core Ann -> Core Ann -> Lower Body
pushFrameWith overflow ctx name bound rest
  | overflow || ctxOverflow ctx = do
      (blockId, captures) <- makeFrame True ctx name rest
      lowered <- lowerBody ctx bound
      pure (BPush blockId captures lowered)
  | otherwise = do
      lowered <- lowerBody ctx bound
      pure' <- pureEntries
      let ty = nameType name
          start = ctxNextLocal ctx
          trial = toJoin pure' ty start (BlockId (-1), []) lowered
          onlyDeep = jumps trial && not (pushesFrame (BlockId (-1)) trial)
      frame@(blockId, captures) <- makeFrame onlyDeep ctx name rest
      let joined = toJoin pure' ty start frame lowered
      if jumps joined
        then BJoin ty joined frame <$> lowerBody (bindLocal name ctx) rest
        else pure (BPush blockId captures lowered)

-- | The entries of every function that can perform nothing a handler outside
-- it would serve.
pureEntries :: Lower (S.Set BlockId)
pureEntries = Lower $ do
  build <- gets id
  pure (S.fromList [blockId | (fn, blockId) <- M.toList (buildEntries build), fn `S.member` buildPure build])

-- | Whether a body pushes this frame anywhere.
pushesFrame :: BlockId -> Body -> Bool
pushesFrame frame = \case
  BPush blockId _ rest -> blockId == frame || pushesFrame frame rest
  BPrim _ _ _ rest -> pushesFrame frame rest
  BClosure _ _ _ rest -> pushesFrame frame rest
  BRecord _ _ rest -> pushesFrame frame rest
  BField _ _ _ rest -> pushesFrame frame rest
  BVariant _ _ _ rest -> pushesFrame frame rest
  BIf _ this that -> pushesFrame frame this || pushesFrame frame that
  BMatch _ arms -> any (\(_, _, arm) -> pushesFrame frame arm) arms
  -- A pure call pushes its frame only when the stack is too deep.
  BPureCall _ _ _ _ _ rest -> pushesFrame frame rest
  _ -> False

-- | A body whose answer goes to a join. An answer is a jump. Anything that
-- leaves the block first pushes the frame, so it finds the rest waiting.
--
-- A join inside one leaves the block too: its own frame has to sit on top of
-- this one, so this one is pushed first.
--
-- A call in tail position to a known pure function comes straight back, so
-- it binds the next local and jumps with it. When the stack is too deep it
-- pushes this join's own frame and calls in tail position, and the frame is
-- where the answer goes, so that road is right too. n is how many locals are
-- bound by here, so the jump names the local the call binds.
toJoin :: S.Set BlockId -> Type -> Int -> (BlockId, [Operand]) -> Body -> Body
toJoin pure' joinType n frame@(blockId, captures) body = case body of
  BReturn value -> BJump value
  BCall callee fn args
    | callee `S.member` pure' -> BPureCall callee fn args joinType frame (BJump (OLocal n))
  BPrim op operands ty rest -> BPrim op operands ty (next rest)
  BClosure closure closureCaptures ty rest -> BClosure closure closureCaptures ty (next rest)
  BRecord fields ty rest -> BRecord fields ty (next rest)
  BField record label ty rest -> BField record label ty (next rest)
  BVariant label payload ty rest -> BVariant label payload ty (next rest)
  BIf condition this that -> BIf condition (here this) (here that)
  BMatch subject arms -> BMatch subject [(label, ty, next arm) | (label, ty, arm) <- arms]
  other -> BPush blockId captures other
  where
    here = toJoin pure' joinType n frame
    next = toJoin pure' joinType (n + 1) frame

-- | Whether a body jumps to its join anywhere.
jumps :: Body -> Bool
jumps = \case
  BJump _ -> True
  BPrim _ _ _ rest -> jumps rest
  BClosure _ _ _ rest -> jumps rest
  BRecord _ _ rest -> jumps rest
  BField _ _ _ rest -> jumps rest
  BVariant _ _ _ rest -> jumps rest
  BIf _ this that -> jumps this || jumps that
  BMatch _ arms -> any (\(_, _, arm) -> jumps arm) arms
  BPureCall _ _ _ _ _ rest -> jumps rest
  _ -> False

-------------------------------------------------------------------------------
-- operands
-------------------------------------------------------------------------------

bindLocal :: Name -> Ctx -> Ctx
bindLocal name ctx =
  ctx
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
