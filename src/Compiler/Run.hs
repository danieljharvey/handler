-- | Run a source file, from text to a rendered outcome.
--
-- The golden test suite is the only caller. It compares the rendered outcome
-- with a recorded file, so the format here is what a test author reads and
-- writes by hand. Keep it stable.
module Compiler.Run
  ( Outcome (..),
    RunError (..),
    run,
    runCached,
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
    Value (..),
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
import Compiler.Machine.Eval
  ( MState,
    MStep (..),
    MValue (..),
    entryState,
    machineStepsPrintWriter,
  )
import Compiler.Machine.Lower (MachineError, lowerMachine, renderMachineError)
import Compiler.Machine.Types (MachineProgram)
import Compiler.Typecheck
  ( CacheStats,
    TypeCache,
    renderTypeError,
    typecheckCached,
    typecheckTyped,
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
  )
import Data.List (intercalate)
import Data.Text (Text)
import Data.Text qualified as T
import Parser (ParseError, parseProgram, renderParseError)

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

-- | Parse the source, typecheck it, then run it with the host print handler
-- installed.
run :: Text -> Outcome
run = checked evaluate

-- | 'run', taking what it can of the typecheck from a cache, and giving the
-- cache back for the next run. A program that does not parse leaves the
-- cache as it was, so one bad keystroke does not empty it.
runCached :: TypeCache -> Text -> (Outcome, TypeCache, Maybe CacheStats)
runCached cache source = case parseProgram source of
  Left err -> (Failed (ParseFailed err), cache, Nothing)
  Right program ->
    let (result, cache', stats) = typecheckCached cache program
     in case result of
          Left err -> (Failed (TypeFailed err), cache', Just stats)
          Right (typed, _, _) -> (evaluate typed, cache', Just stats)

-- | The same, but lowered to Core and run by the Core machine.
--
-- The two must agree on every program. @test/CoreSpec.hs@ checks that on the
-- whole case corpus.
runViaCore :: Text -> Outcome
runViaCore = checked $ \program -> case lowerProgram program of
  Left err -> Failed (LowerFailed err)
  Right core -> evaluateCore core

-- | The same, after "Compiler.Core.Optimise". Its passes move work around,
-- so the Core machine has to agree with itself across them.
runViaOptimisedCore :: Text -> Outcome
runViaOptimisedCore = checked $ \program -> case lowerProgram program of
  Left err -> Failed (LowerFailed err)
  Right core -> evaluateCore (optimise core)

-- | The same, but taken all the way to the defunctionalised machine.
--
-- All three must agree on every program. The case suite checks that.
runViaMachine :: Text -> Outcome
runViaMachine = checked $ \program -> case lowerProgram program of
  Left err -> Failed (LowerFailed err)
  Right core -> case lowerMachine core of
    Left err -> Failed (MachineFailed err)
    Right machine -> case entryState machine of
      Left message -> Failed (Internal message)
      Right start -> evaluateMachine machine start

-- | Everything before the machine, which they all share.
checked :: (Program Typed -> Outcome) -> Text -> Outcome
checked continue source =
  either id (\(program, _, _) -> continue program) (frontEnd source)

-- | Parse and typecheck.
--
-- 'Left' is the outcome to report as it stands. 'Right' is the program, the
-- type of its entry point, and the effects it does not handle.
--
-- A back end needs the type when it can carry only an @i32@ across its
-- boundary, and the effects when it has to declare them as imports.
frontEnd :: Text -> Either Outcome (Program Typed, Type, [Import])
frontEnd source = case parseProgram source of
  Left err -> Left (Failed (ParseFailed err))
  Right program -> case typecheckTyped program of
    Left err -> Left (Failed (TypeFailed err))
    Right typed -> Right typed

-- | The reference machine reads the tree as the parser made it, so it sees
-- only the spans.
evaluate :: Program Typed -> Outcome
evaluate program =
  case stepsPrintWriter (Eval (typedSpan <$> pBody program) (Env mempty) []) of
    (printed, Done value) -> Succeeded printed (renderValue value)
    (_, Blocked effect operation _ _) -> Failed (Unhandled effect operation)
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

renderValue :: Value a -> String
renderValue (VLit lit) = show lit
renderValue VClosure {} = "<function>"
renderValue VRecClosure {} = "<function>"
renderValue (VVariant (Label name) payload) = name <> " " <> renderValue payload
renderValue (VRecord fields) =
  "{" <> intercalate ", " [name <> ": " <> renderValue v | (Label name, v) <- fields] <> "}"
renderValue (VCont _) = "<continuation>"
renderValue VResume {} = "<continuation>"

-- | The same shapes, from the other machine. The two must line up, because
-- an answer is compared as text.
renderCoreValue :: CoreValue a -> String
renderCoreValue (CVLit lit) = show lit
renderCoreValue CVClosure {} = "<function>"
renderCoreValue CVRecClosure {} = "<function>"
renderCoreValue (CVVariant (Label name) payload) =
  name <> " " <> renderCoreValue payload
renderCoreValue (CVRecord fields) =
  "{"
    <> intercalate ", " [name <> ": " <> renderCoreValue v | (Label name, v) <- fields]
    <> "}"
renderCoreValue (CVCont _) = "<continuation>"
renderCoreValue CVResume {} = "<continuation>"

renderMachineValue :: MValue -> String
renderMachineValue (MLit lit) = show lit
renderMachineValue MClosure {} = "<function>"
renderMachineValue (MVariant (Label name) payload) =
  name <> " " <> renderMachineValue payload
renderMachineValue (MRecord fields) =
  "{"
    <> intercalate ", " [name <> ": " <> renderMachineValue v | (Label name, v) <- fields]
    <> "}"
renderMachineValue (MCont _) = "<continuation>"
renderMachineValue MResume {} = "<continuation>"

renderRunError :: Text -> RunError -> String
renderRunError source = \case
  ParseFailed err -> renderParseError source err
  TypeFailed err -> renderTypeError source err
  LowerFailed err -> renderLowerError source err
  MachineFailed err -> renderMachineError err
  Unhandled (Effect effect) (Operation operation) ->
    "no handler for " <> operation <> ", an operation of " <> effect
  EvalFailed (VarNotFound (Identifier identifier)) ->
    "the variable " <> identifier <> " is not in scope"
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
  Internal message -> "internal error: " <> message

-- | Megaparsec ends its report with a newline. Drop it, so 'render' decides.
trimEnd :: String -> String
trimEnd = T.unpack . T.dropWhileEnd (== '\n') . T.pack
