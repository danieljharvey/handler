-- | The command line.
--
-- > compiler <file.hnd>                 print the self-contained WASI module
-- > compiler --run <file.hnd>           run it on the reference machine
-- > compiler --watch <file.hnd>         run it again every time it changes
-- > compiler --format <file.hnd>        print the program as source again
-- > compiler --units <file.hnd>         print each unit and its hash
-- > compiler --component <dir> <file>   write the pieces a component needs
--
-- The second form writes @\<dir>/core.wat@ and @\<dir>/wit/program.wit@. Turn
-- them into a component with:
--
-- > wasm-tools parse core.wat -o core.wasm
-- > wasm-tools component embed wit --world program core.wasm -o embedded.wasm
-- > wasm-tools component new embedded.wasm -o component.wasm
module Main (main) where

import Compiler.Core.Lower (lowerProgram)
import Compiler.Machine.Lower (lowerMachine)
import Compiler.Machine.Types (MachineProgram)
import Compiler.Print (printProgram)
import Compiler.Run (render, run, runCached)
import Compiler.Typecheck
  ( CacheStats (..),
    emptyTypeCache,
    renderTypeError,
    typecheckTyped,
  )
import Compiler.Typecheck.Types (Type)
import Compiler.Types
  ( Effect (..),
    Identifier (..),
    Import,
    Program,
    Span,
    TyName (..),
    exprAnn,
    pBody,
    pDecls,
    pTypes,
    renderPosition,
    typeTable,
  )
import Compiler.Unit
  ( Ref (..),
    Unit (..),
    UnitBody (..),
    Units (..),
    renderHash,
    splitUnits,
    unitDefines,
    unitHashes,
  )
import Compiler.Wasm.Emit (Host (..), answerOf, emitModule, wasiAnswers)
import Compiler.Wasm.Wit (renderWitError, witWorld)
import Control.Concurrent (threadDelay)
import Control.Exception (SomeException, try)
import Data.Map qualified as M
import Data.Text (Text)
import Data.Text.IO qualified as TIO
import Parser (parseProgram, renderParseError)
import System.Directory (createDirectoryIfMissing)
import System.Environment (getArgs)
import System.Exit (die)
import System.FilePath ((</>))
import System.IO (hFlush, hIsTerminalDevice, stdout)

main :: IO ()
main = do
  args <- getArgs
  case args of
    [path] ->
      compile path $ \_ (_, answerType, program) machine ->
        case answerOf (typeTable (pTypes program)) answerType of
          Just answer
            | wasiAnswers (typeTable (pTypes program)) answer ->
                putStr (emitModule Wasi answer machine)
          Just _ ->
            die "this module cannot say what the answer was. Build a component."
          Nothing -> die "the program answers with something wasm cannot carry"
    ["--run", path] -> do
      source <- TIO.readFile path
      putStr (render source (run source))
    ["--watch", path] -> watch path
    -- Comments are not in the tree, so this drops them. See "Compiler.Print".
    ["--format", path] -> do
      source <- TIO.readFile path
      case parseProgram source of
        Left err -> die (renderParseError source err)
        Right program -> putStr (printProgram source program)
    ["--units", path] -> do
      source <- TIO.readFile path
      case parseProgram source of
        Left err -> die (renderParseError source err)
        Right program -> putStr (showUnits program)
    ["--component", dir, path] -> compile path (componentPieces dir)
    _ ->
      die
        "usage: compiler [--run | --watch | --format | --units | --component <dir>] <file.hnd>"

-- | One line for each unit: the start of its hash, what it binds, and what
-- it names. The entry point is last.
showUnits :: Program a -> String
showUnits program =
  unlines $
    zipWith line hashes (unitList units)
      <> [short entryHash <> "  entry" <> names (unitEntryUses units)]
  where
    units = splitUnits program
    (hashes, entryHash) = unitHashes units
    short = take 12 . renderHash
    line hash unit =
      short hash
        <> "  "
        <> unwords (kind (unitBody unit) : map refName (unitDefines (unitBody unit)))
        <> names (unitUses unit)
    kind = \case
      UnitTypes _ -> "type"
      UnitEffect _ -> "effect"
      UnitValue {} -> "let"
      UnitGroup _ -> "let rec"
    names uses
      | M.null uses = ""
      | otherwise = "  uses " <> unwords (map refName (M.keys uses))
    refName = \case
      RefValue (Identifier name) -> name
      RefType (TyName name) -> name
      RefEffect (Effect name) -> name

-- | Run the file now, then run it again every time the text changes.
--
-- The file is read every 200ms and compared with the text that ran last.
-- That needs nothing outside base, and one small file costs nothing.
--
-- The text is compared, not the modification time, for two reasons. An
-- editor writes a file in more than one step, so a read can land on a
-- half-written file, and the writes that follow can carry the same time. A
-- save that changes nothing also runs nothing.
watch :: FilePath -> IO ()
watch path = do
  clear <- clearer
  let step previous cache = do
        threadDelay 200_000
        current <- readSource path
        if current == previous
          then step previous cache
          else do
            clear
            cache' <- report cache current
            step current cache'
      -- The typecheck cache goes from one run to the next, so a unit nothing
      -- changed is not checked again.
      report cache source = do
        result <- case source of
          Nothing -> do
            putStrLn ("-- " <> path)
            putStrLn "there is no file to read there"
            pure cache
          Just text -> do
            -- A bad edit must not end the loop, and neither must a
            -- compiler that gives up on one. Report it and wait.
            let (outcome, cache', stats) = runCached cache text
            putStrLn ("-- " <> path <> maybe "" counted stats)
            printed <- try' (putStr (render text outcome))
            either (putStrLn . show) pure printed
            pure (either (const cache) (const cache') printed)
        hFlush stdout
        pure result
      counted stats =
        "  ("
          <> show (cacheHits stats)
          <> " units from the cache, "
          <> show (cacheMisses stats)
          <> " checked)"
  first <- readSource path
  cache <- report emptyTypeCache first
  step first cache

-- | The text of the file, or 'Nothing' while there is nothing to read.
--
-- A missing file is one reason to read nothing. A file being written is
-- another, and 'watch' must survive both.
readSource :: FilePath -> IO (Maybe Text)
readSource path = either (const Nothing) Just <$> try' (TIO.readFile path)

-- | 'try' at the one type both callers here need.
try' :: IO a -> IO (Either SomeException a)
try' = try

-- | Clear the screen before each run, but only on a terminal.
--
-- Redirected output keeps every run, because there is nobody watching the
-- one on the screen.
clearer :: IO (IO ())
clearer = do
  terminal <- hIsTerminalDevice stdout
  pure (if terminal then putStr "\ESC[2J\ESC[H" else pure ())

-- | Read, parse, typecheck and lower, then hand the pieces on.
--
-- The effect row of the entry point is what the world is built from, so it
-- travels with the program.
compile ::
  FilePath ->
  (Text -> ([Import], Type, Program Span) -> MachineProgram -> IO ()) ->
  IO ()
compile path use = do
  source <- TIO.readFile path
  program <- orDie (renderParseError source) (parseProgram source)
  (typed, answerType, imports) <-
    orDie (renderTypeError source) (typecheckTyped program)
  core <- orDie show (lowerProgram typed)
  machine <- orDie show (lowerMachine core)
  use source (imports, answerType, program) machine
  where
    orDie report = either (die . report) pure

-- | Write the core module and the world beside each other.
componentPieces ::
  FilePath -> Text -> ([Import], Type, Program Span) -> MachineProgram -> IO ()
componentPieces dir source (imports, answerType, program) machine = do
  world <-
    either (die . renderWitError (renderPosition source)) pure $
      witWorld
        (exprAnn (pBody program))
        answerType
        (pTypes program)
        (pDecls program)
        imports
  answer <-
    maybe (die "the program answers with something wasm cannot carry") pure $
      answerOf (typeTable (pTypes program)) answerType
  createDirectoryIfMissing True (dir </> "wit")
  writeFile (dir </> "wit" </> "program.wit") world
  writeFile (dir </> "core.wat") (emitModule (Component imports) answer machine)
