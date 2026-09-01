-- | Phase 6: the component and its WIT world.
--
-- Every passing case is turned into a component and run. Each check is a
-- claim the roadmap makes.
--
-- * __The world is the effect row.__ An effect the program handles itself
--   never appears. One it leaves alone becomes an imported interface. The
--   world is recorded beside the case as @world.wit@, so a change to it is a
--   diff somebody reads.
-- * __The component is real.__ It validates, and @wasm-tools component
--   targets@ says it conforms to that exact world, signatures and all.
-- * __It runs.__ A component with no imports runs on its own. One with
--   imports is composed with a host that does nothing but exist, which is
--   enough to show the import is satisfiable and the program runs through it.
--
-- The answer is compared, not the printed lines. The host here throws those
-- away, and the WASI machine in "GoldenSpec" checks them on every case.
module ComponentSpec (componentTests) where

import Compiler.Core.Lower (lowerProgram)
import Compiler.Machine.Lower (lowerMachine)
import Compiler.Run (Outcome (..), frontEnd, render, run)
import Compiler.Typecheck.Types (Type)
import Compiler.Types (Effect, OpSig (..), Ty (..), pDecls)
import Compiler.Wasm.Emit (Host (..), emitModule)
import Compiler.Wasm.Wit
  ( functionName,
    interfaceName,
    packageName,
    renderWitError,
    witImports,
    witInterfaces,
    witWorld,
  )
import Data.ByteString qualified as BS
import Data.List (sort)
import Data.Maybe (catMaybes)
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding qualified as TE
import Golden (goldenCase)
import System.Directory (createDirectoryIfMissing, doesFileExist, listDirectory)
import System.Exit (ExitCode (..))
import System.FilePath ((</>))
import System.IO.Temp (withSystemTempDirectory)
import System.Process (readProcessWithExitCode)
import Test.Tasty
import Test.Tasty.HUnit
import Text.Read (readMaybe)
import WasmSpec (renderAnswer, wasmTooOld)

passingDir :: FilePath
passingDir = "test" </> "cases" </> "passing"

componentTests :: IO TestTree
componentTests = do
  tooOld <- wasmTooOld
  case tooOld of
    Just why -> pure (testGroup "Components" [testCase why (pure ())])
    Nothing -> do
      entries <- sort <$> listDirectory passingDir
      cases <- traverse one entries
      pure (testGroup "Components" (catMaybes cases))

one :: FilePath -> IO (Maybe TestTree)
one caseName = do
  present <- doesFileExist inputPath
  pure $
    if present
      then
        Just $
          testGroup
            caseName
            [ goldenCase "world" worldPath (Just . TE.encodeUtf8 . T.pack <$> world),
              testCase "runs" $ do
                source <- readUtf8 inputPath
                answer <- component source
                answer @?= reference source
            ]
      else Nothing
  where
    inputPath = passingDir </> caseName </> "input.hnd"
    worldPath = passingDir </> caseName </> "world.wit"
    world = worldOf <$> readUtf8 inputPath

readUtf8 :: FilePath -> IO Text
readUtf8 path = TE.decodeUtf8 <$> BS.readFile path

-- | The world the compiler writes for this program.
worldOf :: Text -> String
worldOf source = case frontEnd source of
  Left _ -> "the program does not typecheck\n"
  Right (program, _, imports) ->
    either (\err -> renderWitError (const "") err <> "\n") id $
      witWorld (pDecls program) imports

-- | The reference machine's answer, without the printed lines.
reference :: Text -> Either String String
reference source = case run source of
  Succeeded _ value -> Right value
  failed -> Left (render source failed)

-------------------------------------------------------------------------------
-- building
-------------------------------------------------------------------------------

component :: Text -> IO (Either String String)
component source = case frontEnd source of
  Left outcome -> pure (Left (render source outcome))
  Right (program, answerType, imports) ->
    case (lowerProgram program, witWorld (pDecls program) imports) of
      (Left err, _) -> pure (Left (show err))
      (_, Left err) -> pure (Left (show err))
      (Right core, Right world) -> case lowerMachine core of
        Left err -> pure (Left (show err))
        Right machine ->
          withSystemTempDirectory "component" $ \dir -> do
            createDirectoryIfMissing True (dir </> "wit")
            writeFile (dir </> "wit" </> "program.wit") world
            writeFile (dir </> "core.wat") (emitModule (Component imports) machine)
            let needed = witImports (pDecls program) imports
            case witInterfaces (pDecls program) imports of
              Left err -> pure (Left (show err))
              Right interfaces -> build dir answerType needed interfaces

build ::
  FilePath ->
  Type ->
  [(Effect, [OpSig])] ->
  String ->
  IO (Either String String)
build dir answerType needed interfaces =
  runSteps
    [ ("assemble", ["parse", dir </> "core.wat", "-o", dir </> "core.wasm"]),
      ( "embed",
        [ "component",
          "embed",
          dir </> "wit",
          "--world",
          "program",
          dir </> "core.wasm",
          "-o",
          dir </> "embedded.wasm"
        ]
      ),
      ( "encode",
        ["component", "new", dir </> "embedded.wasm", "-o", dir </> "component.wasm"]
      ),
      ("validate", ["validate", "--features=all", dir </> "component.wasm"])
    ]
    `andThen` checkWorld dir
    `andThen` link dir needed interfaces
    `andThen` invoke dir answerType

-- | The component must conform to the world the compiler wrote.
--
-- @component targets@ checks the whole shape, so a wrong signature is caught
-- and not only a wrong name.
checkWorld :: FilePath -> IO (Either String ())
checkWorld dir =
  runSteps
    [ ( "conform",
        ["component", "targets", dir </> "wit", "--world", "program", dir </> "component.wasm"]
      )
    ]

-- | Give every imported interface a host that does nothing, then compose.
--
-- Nothing needs a body. An operation that gives a value gives zero, and the
-- only imported operations in the corpus give unit.
link :: FilePath -> [(Effect, [OpSig])] -> String -> IO (Either String ())
link _ [] _ = pure (Right ())
link dir needed interfaces = do
  createDirectoryIfMissing True (dir </> "hostwit" </> "deps")
  -- The same interface text the compiler wrote, so the host cannot drift.
  writeFile (dir </> "hostwit" </> "deps" </> "program.wit") interfaces
  writeFile (dir </> "hostwit" </> "host.wit") (hostWorld needed)
  writeFile (dir </> "host.wat") (hostModule needed)
  runSteps
    [ ("assemble the host", ["parse", dir </> "host.wat", "-o", dir </> "host.wasm"]),
      ( "embed the host",
        [ "component",
          "embed",
          dir </> "hostwit",
          "--world",
          "host",
          dir </> "host.wasm",
          "-o",
          dir </> "hostembedded.wasm"
        ]
      ),
      ( "encode the host",
        [ "component",
          "new",
          dir </> "hostembedded.wasm",
          "-o",
          dir </> "hostcomponent.wasm"
        ]
      ),
      ( "compose",
        [ "compose",
          dir </> "component.wasm",
          "-d",
          dir </> "hostcomponent.wasm",
          "-o",
          dir </> "linked.wasm"
        ]
      )
    ]

invoke :: FilePath -> Type -> IO (Either String String)
invoke dir answerType = do
  linked <- doesFileExist (dir </> "linked.wasm")
  let target = if linked then dir </> "linked.wasm" else dir </> "component.wasm"
  (code, out, err) <-
    readProcessWithExitCode "wasmtime" ["run", "--invoke", "run()", target] ""
  pure $ case (code, readMaybe (lastLine out)) of
    (ExitSuccess, Just n) -> Right (renderAnswer answerType n)
    _ -> Left ("wasmtime: " <> unwords (take 12 (words (out <> " " <> err))))
  where
    lastLine text = case reverse (lines text) of
      (final : _) -> final
      [] -> ""

-------------------------------------------------------------------------------
-- the host that does nothing
-------------------------------------------------------------------------------

hostWorld :: [(Effect, [OpSig])] -> String
hostWorld needed =
  unlines $
    ["package handler:host;", "", "world host {"]
      <> [ "  export " <> packageName <> "/" <> interfaceName effect <> ";"
         | (effect, _) <- needed
         ]
      <> ["}"]

-- | A host that does nothing but exist.
--
-- It still needs a memory and a @cabi_realloc@, because the side that
-- __receives__ a string has to find room for it. The side that sends one
-- does not: our component writes the bytes into its own memory and hands
-- over a pointer.
hostModule :: [(Effect, [OpSig])] -> String
hostModule needed =
  unlines $
    [ "(module",
      "  (memory (export \"memory\") 1)",
      "  (func (export \"cabi_realloc\")",
      "    (param i32 i32 i32 i32) (result i32) (i32.const 256))"
    ]
      <> [ "  (func (export \""
             <> packageName
             <> "/"
             <> interfaceName effect
             <> "#"
             <> functionName (opName sig)
             <> "\")"
             <> concat (replicate (flatWidth (opParam sig)) " (param i32)")
             <> concat (replicate (flatWidth (opResult sig)) " (result i32)")
             <> concat (replicate (flatWidth (opResult sig)) " (i32.const 0)")
             <> ")"
         | (effect, ops) <- needed,
           sig <- ops
         ]
      <> [")"]

-- | How many @i32@ values a boundary type flattens to. A string is two: a
-- pointer into linear memory and a length.
flatWidth :: Ty -> Int
flatWidth TUnit = 0
flatWidth TString = 2
flatWidth _ = 1

-------------------------------------------------------------------------------
-- running the tools
-------------------------------------------------------------------------------

wasmTools :: [String] -> IO (ExitCode, String, String)
wasmTools args = readProcessWithExitCode "wasm-tools" args ""

runSteps :: [(String, [String])] -> IO (Either String ())
runSteps [] = pure (Right ())
runSteps ((what, args) : rest) = do
  (code, _, err) <- wasmTools args
  case code of
    ExitFailure _ -> pure (Left (what <> ": " <> unwords (take 20 (words err))))
    ExitSuccess -> runSteps rest

andThen :: IO (Either String a) -> IO (Either String b) -> IO (Either String b)
andThen first second = do
  result <- first
  case result of
    Left err -> pure (Left err)
    Right _ -> second
