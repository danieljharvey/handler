-- | Run a program through the WasmGC back end.
--
-- The compiler emits text, so this assembles it with @wasm-tools@ and runs
-- it with @wasmtime@. Both come from @flake.nix@. Whatever wasmtime is on
-- @PATH@ may be too old: version 24 answers @not implemented: GC operators
-- not yet implemented@, so 'wasmTooOld' says so instead of letting the suite
-- fail in a way nobody can read.
--
-- The module talks to the host over WASI. A @print@ writes a decimal line to
-- standard output, and the exported @run@ hands back its answer, which
-- @wasmtime --invoke@ prints after them. So standard output is every printed
-- line, then the answer. An operation with no handler writes a line starting
-- with @!@ and traps.
module WasmSpec (runViaWasm, wasmTooOld) where

import Compiler.Core.Lower (lowerProgram)
import Compiler.Machine.Lower (lowerMachine)
import Compiler.Run (Outcome (..), RunError (..), frontEnd)
import Compiler.Typecheck.Types (Type (..))
import Compiler.Types (Effect, Operation)
import Compiler.Wasm.Emit (Host (..), answerOf, emitModule, hostOperations, wasiAnswers)
import Control.Exception (SomeException, try)
import Data.List (isPrefixOf)
import Data.Text (Text)
import System.Exit (ExitCode (..))
import System.FilePath ((</>))
import System.IO.Temp (withSystemTempDirectory)
import System.Process (readProcessWithExitCode)
import Text.Read (readMaybe)

-- | 'Nothing' when the tools are good enough, otherwise why they are not.
--
-- WasmGC landed in wasmtime well after version 24, so the major number is
-- the whole check.
wasmTooOld :: IO (Maybe String)
wasmTooOld = do
  tools <- version "wasm-tools"
  engine <- version "wasmtime"
  pure $ case (tools, engine) of
    (Nothing, _) -> Just "wasm-tools is not on PATH. Run inside `nix develop`."
    (_, Nothing) -> Just "wasmtime is not on PATH. Run inside `nix develop`."
    (_, Just major)
      | major < 30 ->
          Just
            ( "wasmtime "
                <> show major
                <> " has no WasmGC. Run inside `nix develop`, which pins 47."
            )
    _ -> Nothing
  where
    version :: String -> IO (Maybe Int)
    version tool = do
      result <- try (readProcessWithExitCode tool ["--version"] "")
      pure $ case result :: Either SomeException (ExitCode, String, String) of
        Left _ -> Nothing
        Right (_, out, _) -> case words out of
          [] -> Nothing
          spelled -> readMaybe (takeWhile (/= '.') (last spelled))

-- | 'Nothing' when wasm cannot answer for this program at all, because its
-- answer is something the boundary cannot carry.
runViaWasm :: Text -> IO (Maybe Outcome)
runViaWasm source = case frontEnd source of
  Left outcome -> pure (Just outcome)
  Right (program, answerType, _) -> case answerOf answerType of
    Just answer | not (wasiAnswers answer) -> pure Nothing
    Nothing -> pure Nothing
    Just answer -> case lowerProgram program of
      Left err -> pure (Just (Failed (LowerFailed err)))
      Right core -> case lowerMachine core of
        Left err -> pure (Just (Failed (MachineFailed err)))
        Right machine ->
          Just
            <$> execute
              answerType
              (hostOperations machine)
              (emitModule Wasi answer machine)

execute :: Type -> [(Int, Effect, Operation)] -> String -> IO Outcome
execute answerType operations wat = withSystemTempDirectory "handler" $ \dir -> do
  let watPath = dir </> "program.wat"
      wasmPath = dir </> "program.wasm"
  writeFile watPath wat
  (assembled, _, assembleError) <-
    readProcessWithExitCode "wasm-tools" ["parse", watPath, "-o", wasmPath] ""
  case assembled of
    ExitFailure _ -> pure (Failed (Internal ("wasm-tools: " <> assembleError)))
    ExitSuccess -> do
      (code, out, runError) <-
        readProcessWithExitCode "wasmtime" ["run", "--invoke", "run", wasmPath] ""
      pure (interpret answerType operations code out runError)

-- | Read what the module wrote.
--
-- The last line is the answer, unless it is the marker that says an
-- operation reached no handler.
interpret ::
  Type -> [(Int, Effect, Operation)] -> ExitCode -> String -> String -> Outcome
interpret answerType operations code out runError = case reverse (lines out) of
  (final : earlier) -> case marker final of
    Just number -> unhandled number
    Nothing
      | code /= ExitSuccess -> failed
      | otherwise -> case readMaybe final of
          Just answer -> case renderAnswer answerType (reverse earlier) answer of
            Just (shown, spoken) -> Succeeded spoken shown
            Nothing -> Failed (Internal "the answer cannot cross the boundary")
          Nothing -> Failed (Internal ("could not read the answer: " <> final))
  [] -> failed
  where
    failed = Failed (Internal ("wasmtime: " <> trimmed runError))
    marker line
      | "!" `isPrefixOf` line = readMaybe (drop 1 line)
      | otherwise = Nothing
    unhandled number =
      case [(effect, operation) | (n, effect, operation) <- operations, n == number] of
        ((effect, operation) : _) -> Failed (Unhandled effect operation)
        [] -> Failed (Internal ("operation " <> show number <> " reached no handler"))
    trimmed = unwords . take 12 . words

-- | The WASI module answers with a number, so the entry point's type says
-- what the number means. A string is not a number: the module printed it,
-- and the line before the number is what it said.
renderAnswer :: Type -> [String] -> Int -> Maybe (String, [String])
renderAnswer answerType printed n = case answerType of
  TypeInt -> Just (show n, printed)
  TypeBool -> Just (if n /= 0 then "true" else "false", printed)
  TypeUnit -> Just ("()", printed)
  TypeString -> case reverse printed of
    (spoken : earlier) -> Just (show spoken, reverse earlier)
    [] -> Nothing
  _ -> Nothing
