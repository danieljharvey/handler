-- | Compile one source file to a WasmGC module and print it.
--
-- @compiler path.hnd@. This is the debugging window on the back end: the
-- text it prints is what @wasm-tools@ assembles and @wasmtime@ runs.
module Main (main) where

import Compiler.Core.Lower (lowerProgram)
import Compiler.Machine.Lower (lowerMachine)
import Compiler.Wasm.Emit (emitModule)
import Data.Text.IO qualified as TIO
import Parser (parseProgram, renderParseError)
import System.Environment (getArgs)
import System.Exit (die)

main :: IO ()
main = do
  args <- getArgs
  case args of
    [path] -> compile path
    _ -> die "usage: compiler <file.hnd>"

compile :: FilePath -> IO ()
compile path = do
  source <- TIO.readFile path
  case parseProgram source of
    Left err -> die (renderParseError source err)
    Right program -> case lowerProgram program of
      Left err -> die (show err)
      Right core -> case lowerMachine core of
        Left err -> die (show err)
        Right machine -> putStr (emitModule machine)
