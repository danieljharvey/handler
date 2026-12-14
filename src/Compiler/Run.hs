-- | Run a source file, from text to a rendered outcome.
--
-- The golden test suite is the only caller. It compares the rendered outcome
-- with a recorded file, so the format here is what a test author reads and
-- writes by hand. Keep it stable.
module Compiler.Run
  ( Outcome (..),
    RunError (..),
    run,
    Input (..),
    single,
    entrySource,
    runCached,
    Kept (..),
    emptyKept,
    runKept,
    runTests,
    preparedTests,
    preparedTestsCached,
    preparedSuite,
    preparedSuiteCached,
    preparedBenches,
    runViaCore,
    runViaOptimisedCore,
    runViaMachine,
    render,
    frontEnd,
    renderValue,
    renderCoreValue,
    renderMachineValue,
    renderRunError,
  )
where

import Compiler
  ( Env (..),
    EvalError (..),
    State (..),
    Step (..),
    renderValue,
    stepsPrintWriter,
  )
import Compiler.Core.Eval
  ( CoreEnv (..),
    CoreState (..),
    CoreStep (..),
    CoreValue (..),
    coreStepsPrintWriter,
  )
import Compiler.Core.Lower (LowerError, lowerProgram, renderLowerError)
import Compiler.Core.Optimise (optimise)
import Compiler.Core.Types (CoreProgram, cpBody)
import Compiler.Load (Files, Linked (..), LoadError (..), Visit, joinedSource, linkAnyCached, linkCached, linkEntryKept, renderLoadError)
import Compiler.Machine.Eval
  ( MState,
    MStep (..),
    MValue (..),
    entryState,
    machineStepsPrintWriter,
  )
import Compiler.Machine.Lower (MachineError, lowerMachine, renderMachineError)
import Compiler.Machine.Types (MachineProgram)
import Compiler.Test (Prepared, TestError, TestRun, prepareBenches, prepareTests, renderTestError, runTest)
import Compiler.Typecheck
  ( CacheStats (..),
    TypeCache,
    emptyTypeCache,
    renderTypeError,
    typecheckCached,
    typecheckCachedWith,
    unionTypeCache,
  )
import Compiler.Typecheck.Types (Type, TypeError, Typed (..))
import Compiler.Types
  ( Effect (..),
    Identifier (..),
    Import,
    Label (..),
    Operation (..),
    Program (..),
    Span,
    baseName,
  )
import Data.Foldable (toList)
import Data.List (intercalate)
import Data.Map qualified as M
import Data.Text (Text)
import Data.Text qualified as T
import Parser (ParseError, renderParseError)

-- | What running a source file produced.
--
-- The value is already rendered, so an 'Outcome' belongs to neither machine
-- and the two can be compared.
data Outcome
  = -- | The lines the host printed, in order, and the final value.
    Succeeded [String] String
  | Failed RunError

-- | Every way a source file can fail to produce a value.
data RunError
  = ParseFailed ParseError
  | -- | An import was wrong, or a file it reads was.
    LoadFailed LoadError
  | -- | A test would not typecheck, or uses what it cannot have.
    TestFailed TestError
  | TypeFailed TypeError
  | LowerFailed LowerError
  | MachineFailed MachineError
  | -- | The program performed an operation that no handler serves, and that
    -- the host does not supply either.
    Unhandled Effect Operation
  | EvalFailed (EvalError Span)
  | -- | The machine stopped without finishing. 'stepsPrintWriter' loops until
    -- it cannot, so this cannot happen. The case keeps the match total.
    Internal String

-- | What a build reads: the path of the file it starts from, and the text
-- of every file it may import.
data Input = Input
  { inputEntry :: FilePath,
    inputFiles :: Files
  }

-- | One file that imports nothing, the way every program used to be.
single :: Text -> Input
single source = Input "input.hnd" (M.singleton "input.hnd" source)

-- | The text a message about the build is rendered against: the file it
-- starts from, then every file it reads, so a message about a library's
-- code points into the library. See 'Compiler.Types.joinSources'. It is
-- not a program, so nothing parses or prints it.
entrySource :: Input -> Text
entrySource input = joinedSource (inputFiles input) (inputEntry input)

-- | Every file of the build as one program, or what is wrong with them,
-- and the cache with what typechecking the libraries added to it.
linked :: TypeCache -> Input -> Either Outcome (Program Span, TypeCache)
linked cache input = loadOutcome (linkCached cache (inputFiles input) (inputEntry input))

loadOutcome :: Either LoadError a -> Either Outcome a
loadOutcome = \case
  Left (EntryFailed err) -> Left (Failed (ParseFailed err))
  Left err -> Left (Failed (LoadFailed err))
  Right done -> Right done

-- | Parse the source, typecheck it, then run it with the host print handler
-- installed.
run :: Input -> Outcome
run = checked evaluate

-- | 'run', taking what it can of the typecheck from a cache, and giving the
-- cache back for the next run. A program that does not parse leaves the
-- cache as it was, so one bad keystroke does not empty it.
--
-- The counts are of every unit the build reached. A library's units are
-- checked when it is linked, so the check of the whole program finds them
-- in the cache. Each of those is a unit checked, not one found.
runCached :: TypeCache -> Input -> (Outcome, TypeCache, Maybe CacheStats)
runCached cache input =
  let (outcome, Kept cache' _, stats) = runKept (Kept cache mempty) input
   in (outcome, cache', stats)

-- | What one run keeps for the next: the type cache, and each library as
-- the run visited it. A library that has not changed, and nothing it reads
-- has, is then not parsed, resolved or checked again.
data Kept = Kept TypeCache (M.Map FilePath Visit)

emptyKept :: Kept
emptyKept = Kept emptyTypeCache mempty

-- | 'runCached', keeping each library as well as the type cache.
runKept :: Kept -> Input -> (Outcome, Kept, Maybe CacheStats)
runKept kept@(Kept cache visits) input = case loadOutcome (linkEntryKept visits cache (inputFiles input) (inputEntry input)) of
  Left failed -> (failed, kept, Nothing)
  Right (done, fromLibraries) ->
    let program = linkedProgram done
        linking = linkedStats done
        -- Each library value is taken as its file's check left it. Its
        -- entry is in what the libraries used, which the next run needs.
        (result, checkedWhole, whole, _) = typecheckCachedWith (linkedChecked done) fromLibraries program
        cache' = unionTypeCache checkedWhole (linkedUsed done)
        misses = cacheMisses whole + cacheMisses linking
        stats = CacheStats (max 0 (cacheHits whole + cacheMisses whole - misses)) misses
        kept' = Kept cache' (linkedVisits done)
     in case result of
          Left err -> (Failed (TypeFailed err), kept', Just stats)
          Right (typed, _, _) -> case prepareTests cache' program of
            Left err -> (Failed (TestFailed err), kept', Just stats)
            Right _ -> (evaluate typed, kept', Just stats)

-- | The same, but lowered to Core and run by the Core machine.
--
-- The two must agree on every program. @test/CoreSpec.hs@ checks that on the
-- whole case corpus.
runViaCore :: Input -> Outcome
runViaCore = checked $ \program -> case lowerProgram program of
  Left err -> Failed (LowerFailed err)
  Right core -> evaluateCore core

-- | The same, after "Compiler.Core.Optimise". Its passes move work around,
-- so the Core machine has to agree with itself across them.
runViaOptimisedCore :: Input -> Outcome
runViaOptimisedCore = checked $ \program -> case lowerProgram program of
  Left err -> Failed (LowerFailed err)
  Right core -> evaluateCore (optimise core)

-- | The same, but taken all the way to the defunctionalised machine.
--
-- All three must agree on every program. The case suite checks that.
runViaMachine :: Input -> Outcome
runViaMachine = checked $ \program -> case lowerProgram program of
  Left err -> Failed (LowerFailed err)
  Right core -> case lowerMachine core of
    Left err -> Failed (MachineFailed err)
    Right machine -> case entryState machine of
      Left message -> Failed (Internal message)
      Right start -> evaluateMachine machine start

-- | Everything before the machine, which they all share.
checked :: (Program Typed -> Outcome) -> Input -> Outcome
checked continue input =
  either id (\(program, _, _) -> continue program) (frontEnd input)

-- | Parse and typecheck.
--
-- 'Left' is the outcome to report as it stands. 'Right' is the program, the
-- type of its entry point, and the effects it does not handle.
--
-- A back end needs the type when it can carry only an @i32@ across its
-- boundary, and the effects when it has to declare them as imports.
frontEnd :: Input -> Either Outcome (Program Typed, Type, [Import])
frontEnd input = do
  (program, cache) <- linked emptyTypeCache input
  case typecheckCached cache program of
    (Left err, _, _) -> Left (Failed (TypeFailed err))
    -- Every build checks the tests, so one that no longer typechecks is
    -- found by the next build and not by the next run of them.
    (Right typed, cache', _) -> case prepareTests cache' program of
      Left err -> Left (Failed (TestFailed err))
      Right _ -> Right typed

-- | Check the tests and run every one, in the order the file has them.
runTests :: Input -> Either Outcome [TestRun]
runTests input = map runTest <$> preparedTests input

-- | Check the tests, and make each ready to run.
--
-- A library file has tests too, and no expression to run, so this links a
-- file whichever it is.
preparedTests :: Input -> Either Outcome [Prepared]
preparedTests = fst . preparedTestsCached emptyTypeCache

-- | The same, from a cache and giving it back, so the files of a folder
-- check each library they share once between them.
preparedTestsCached :: TypeCache -> Input -> (Either Outcome [Prepared], TypeCache)
preparedTestsCached cache input =
  let (suite, cache') = preparedSuiteCached cache input in (fmap snd suite, cache')

-- | The tests ready to run, with the program they are in, which running
-- them as Wasm builds a module from.
preparedSuite :: Input -> Either Outcome (Program Span, [Prepared])
preparedSuite = fst . preparedSuiteCached emptyTypeCache

preparedSuiteCached :: TypeCache -> Input -> (Either Outcome (Program Span, [Prepared]), TypeCache)
preparedSuiteCached = preparedWith prepareTests

-- | The benches ready to time, with the program they are in. Every test is
-- checked too, the way every build checks them.
preparedBenches :: Input -> Either Outcome (Program Span, [Prepared])
preparedBenches = fst . preparedWith prepareBenches emptyTypeCache

preparedWith ::
  (TypeCache -> Program Span -> Either TestError [Prepared]) ->
  TypeCache ->
  Input ->
  (Either Outcome (Program Span, [Prepared]), TypeCache)
preparedWith prepareSome cache input =
  case loadOutcome (linkAnyCached cache (inputFiles input) (inputEntry input)) of
    Left failed -> (Left failed, cache)
    Right (program, fromLibraries) -> case typecheckCached fromLibraries program of
      (Left err, cache', _) -> (Left (Failed (TypeFailed err)), cache')
      (Right _, cache', _) -> case prepareSome cache' program of
        Left err -> (Left (Failed (TestFailed err)), cache')
        Right prepared -> (Right (program, prepared), cache')

-- | The reference machine reads the tree as the parser made it, so it sees
-- only the spans.
evaluate :: Program Typed -> Outcome
evaluate program =
  case stepsPrintWriter (Eval (typedSpan <$> pBody program) (Env mempty) []) of
    (printed, Done value) -> Succeeded printed (renderValue value)
    (_, Blocked _ effect operation _ _) -> Failed (Unhandled effect operation)
    (_, Stuck err) -> Failed (EvalFailed err)
    (_, More _) -> Failed (Internal "the machine did not finish")

evaluateCore :: CoreProgram a -> Outcome
evaluateCore program =
  case coreStepsPrintWriter (CoreEval (cpBody program) (CoreEnv mempty) []) of
    (printed, CoreDone value) -> Succeeded printed (renderCoreValue value)
    (_, CoreBlocked effect operation _ _) -> Failed (Unhandled effect operation)
    (_, CoreStuck message) -> Failed (Internal message)
    (_, CoreMore _) -> Failed (Internal "the Core machine did not finish")

evaluateMachine :: MachineProgram -> MState -> Outcome
evaluateMachine program start =
  case machineStepsPrintWriter program start of
    (printed, MDone value) -> Succeeded printed (renderMachineValue value)
    (_, MBlocked effect operation _ _) -> Failed (Unhandled effect operation)
    (_, MStuck message) -> Failed (Internal message)
    (_, MMore _) -> Failed (Internal "the defunctionalised machine did not finish")

-------------------------------------------------------------------------------
-- rendering
-------------------------------------------------------------------------------

-- | The text of a recorded case file.
--
-- A success is one line per printed line, prefixed with @print:@, then the
-- final value on its own. A failure is the error alone. The result always
-- ends in exactly one newline.
render :: Text -> Outcome -> String
render _ (Succeeded printed value) =
  unlines (map ("print: " <>) printed <> [value])
render source (Failed err) =
  trimEnd (renderRunError source err) <> "\n"

-- | The same shapes, from the other machine. The two must line up, because
-- an answer is compared as text.
renderCoreValue :: CoreValue a -> String
renderCoreValue (CVLit lit) = show lit
renderCoreValue CVClosure {} = "<function>"
renderCoreValue CVRecClosure {} = "<function>"
renderCoreValue (CVVariant (Label name) payload) =
  T.unpack (baseName name) <> " " <> renderCoreValue payload
renderCoreValue (CVRecord fields) =
  "{"
    <> intercalate ", " [T.unpack name <> ": " <> renderCoreValue v | (Label name, v) <- fields]
    <> "}"
renderCoreValue (CVArray values) = "[" <> intercalate ", " (map renderCoreValue (toList values)) <> "]"
renderCoreValue (CVCont _) = "<continuation>"
renderCoreValue CVResume {} = "<continuation>"

renderMachineValue :: MValue -> String
renderMachineValue (MLit lit) = show lit
renderMachineValue MClosure {} = "<function>"
renderMachineValue (MVariant (Label name) payload) =
  T.unpack (baseName name) <> " " <> renderMachineValue payload
renderMachineValue (MRecord fields) =
  "{"
    <> intercalate ", " [T.unpack name <> ": " <> renderMachineValue v | (Label name, v) <- fields]
    <> "}"
renderMachineValue (MArray values) = "[" <> intercalate ", " (map renderMachineValue (toList values)) <> "]"
renderMachineValue (MCont _) = "<continuation>"
renderMachineValue MResume {} = "<continuation>"

renderRunError :: Text -> RunError -> String
renderRunError source = \case
  ParseFailed err -> renderParseError source err
  LoadFailed err -> renderLoadError source err
  TestFailed err -> renderTestError source err
  TypeFailed err -> renderTypeError source err
  LowerFailed err -> renderLowerError source err
  MachineFailed err -> renderMachineError err
  Unhandled (Effect effect) (Operation operation) ->
    "no handler for " <> T.unpack (baseName operation) <> ", an operation of " <> T.unpack (baseName effect)
  EvalFailed (VarNotFound (Identifier identifier)) ->
    "the variable " <> T.unpack identifier <> " is not in scope"
  EvalFailed (ExpectedFunctionValue value) ->
    "cannot apply " <> renderValue value <> ", it is not a function"
  EvalFailed (ExpectedIntValue value) ->
    "cannot use " <> renderValue value <> " as an int"
  EvalFailed (ExpectedBoolValue value) ->
    "cannot use " <> renderValue value <> " as a bool"
  EvalFailed (ExpectedRecordValue value) ->
    "cannot read a field of " <> renderValue value <> ", it is not a record"
  EvalFailed (ExpectedVariantValue value) ->
    "cannot match on " <> renderValue value <> ", it is not a variant"
  EvalFailed UnexpandedSpread ->
    "internal error: a spread reached the machine, and the typechecker builds every one out"
  Internal message -> "internal error: " <> message

-- | Megaparsec ends its report with a newline. Drop it, so 'render' decides.
trimEnd :: String -> String
trimEnd = T.unpack . T.dropWhileEnd (== '\n') . T.pack
