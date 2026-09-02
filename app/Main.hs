-- | The command line.
--
-- > compiler <file.hnd>                 print the self-contained WASI module
-- > compiler --run <file.hnd>           run it on the reference machine
-- > compiler --format <file.hnd>        print the program as source again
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
import Compiler.Run (render, run)
import Compiler.Typecheck (renderTypeError, typecheck)
import Compiler.Typecheck.Types (Type)
import Compiler.Types
  ( Effect,
    Program,
    Span,
    exprAnn,
    pBody,
    pDecls,
    pTypes,
    renderPosition,
    typeTable,
  )
import Compiler.Wasm.Emit (Host (..), answerOf, emitModule, wasiAnswers)
import Compiler.Wasm.Wit (renderWitError, witWorld)
import Data.Text (Text)
import Data.Text.IO qualified as TIO
import Parser (parseProgram, renderParseError)
import System.Directory (createDirectoryIfMissing)
import System.Environment (getArgs)
import System.Exit (die)
import System.FilePath ((</>))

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
    -- Comments are not in the tree, so this drops them. See "Compiler.Print".
    ["--format", path] -> do
      source <- TIO.readFile path
      case parseProgram source of
        Left err -> die (renderParseError source err)
        Right program -> putStr (printProgram source program)
    ["--component", dir, path] -> compile path (componentPieces dir)
    _ ->
      die "usage: compiler [--run | --format | --component <dir>] <file.hnd>"

-- | Read, parse, typecheck and lower, then hand the pieces on.
--
-- The effect row of the entry point is what the world is built from, so it
-- travels with the program.
compile ::
  FilePath ->
  (Text -> ([Effect], Type, Program Span) -> MachineProgram -> IO ()) ->
  IO ()
compile path use = do
  source <- TIO.readFile path
  program <- orDie (renderParseError source) (parseProgram source)
  (answerType, imports) <- orDie (renderTypeError source) (typecheck program)
  core <- orDie show (lowerProgram program)
  machine <- orDie show (lowerMachine core)
  use source (imports, answerType, program) machine
  where
    orDie report = either (die . report) pure

-- | Write the core module and the world beside each other.
componentPieces ::
  FilePath -> Text -> ([Effect], Type, Program Span) -> MachineProgram -> IO ()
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
