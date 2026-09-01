-- | Run a source file, from text to a rendered outcome.
--
-- The golden test suite is the only caller. It compares the rendered outcome
-- with a recorded file, so the format here is what a test author reads and
-- writes by hand. Keep it stable.
module Compiler.Run
  ( Outcome (..),
    RunError (..),
    run,
    render,
    renderValue,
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
import Compiler.Typecheck (renderTypeError, typecheck)
import Compiler.Typecheck.Types (TypeError)
import Compiler.Types
  ( Effect (..),
    Identifier (..),
    Operation (..),
    Program (..),
    Span,
  )
import Data.Text (Text)
import Data.Text qualified as T
import Parser (ParseError, parseProgram, renderParseError)

-- | What running a source file produced.
data Outcome
  = -- | The lines the host printed, in order, and the final value.
    Succeeded [String] (Value Span)
  | Failed RunError

-- | Every way a source file can fail to produce a value.
data RunError
  = ParseFailed ParseError
  | TypeFailed TypeError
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
run source =
  case parseProgram source of
    Left err -> Failed (ParseFailed err)
    Right program -> case typecheck program of
      Left err -> Failed (TypeFailed err)
      Right _ -> evaluate program

evaluate :: Program Span -> Outcome
evaluate program =
  case stepsPrintWriter (Eval (pBody program) (Env mempty) []) of
    (printed, Done value) -> Succeeded printed value
    (_, Blocked effect operation _ _) -> Failed (Unhandled effect operation)
    (_, Stuck err) -> Failed (EvalFailed err)
    (_, More _) -> Failed (Internal "the machine did not finish")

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
  unlines (map ("print: " <>) printed <> [renderValue value])
render source (Failed err) =
  trimEnd (renderRunError source err) <> "\n"

renderValue :: Value a -> String
renderValue (VLit lit) = show lit
renderValue VClosure {} = "<function>"
renderValue VRecClosure {} = "<function>"
renderValue (VCont _) = "<continuation>"

renderRunError :: Text -> RunError -> String
renderRunError source = \case
  ParseFailed err -> renderParseError source err
  TypeFailed err -> renderTypeError source err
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
  Internal message -> "internal error: " <> message

-- | Megaparsec ends its report with a newline. Drop it, so 'render' decides.
trimEnd :: String -> String
trimEnd = T.unpack . T.dropWhileEnd (== '\n') . T.pack
