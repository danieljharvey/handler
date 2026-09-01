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
module WasmSpec (runViaWasm, wasmTooOld, renderAnswer) where

import Compiler.Core.Lower (lowerProgram)
import Compiler.Machine.Lower (lowerMachine)
import Compiler.Run (Outcome (..), RunError (..), frontEnd)
import Compiler.Typecheck.Types (Type (..))
import Compiler.Types (Effect, Operation)
import Compiler.Wasm.Emit (Host (..), emitModule, hostOperations)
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

runViaWasm :: Text -> IO Outcome
runViaWasm source = case frontEnd source of
  Left outcome -> pure outcome
  Right (program, answerType, _) -> case lowerProgram program of
    Left err -> pure (Failed (LowerFailed err))
    Right core -> case lowerMachine core of
      Left err -> pure (Failed (MachineFailed err))
      Right machine ->
        execute answerType (hostOperations machine) (emitModule Wasi machine)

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
          Just answer -> Succeeded (reverse earlier) (renderAnswer answerType answer)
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

-- | Only an @i32@ crosses the boundary, so the entry point's type says what
-- the number means.
--
-- A bare type variable means nothing ever looked at the value, so the number
-- is as good an answer as any.
renderAnswer :: Type -> Int -> String
renderAnswer answerType n = case answerType of
  TypeInt -> show n
  TypeBool -> if n /= 0 then "true" else "false"
  TypeUnit -> "()"
  TypeFun {} -> "<function>"
  TypeVar _ -> show n
