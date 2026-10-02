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
import Compiler.Typecheck.Types (Typed (..))
import Compiler.Types
  ( Effect,
    OpSig (..),
    Ty (..),
    TypeTable,
    exprAnn,
    pBody,
    pDecls,
    pTypes,
    typeTable,
  )
import Compiler.Wasm.Abi (flatWidth)
import Compiler.Wasm.Emit (Host (..), answerOf, emitModule)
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
import WasmSpec (wasmTooOld)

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
                -- A program the boundary cannot carry has no component at
                -- all. The recorded world says why, so it does not go quiet.
                if buildable source
                  then do
                    answer <- component source
                    answer @?= reference source
                  else pure ()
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
  Right (program, resultType, imports) ->
    either (\err -> renderWitError (const "") err <> "\n") id $
      witWorld
        (typedSpan (exprAnn (pBody program)))
        resultType
        (pTypes program)
        (pDecls program)
        imports

-- | Whether there is a component to build at all.
--
-- The answer has to cross, and so does every payload the world mentions.
buildable :: Text -> Bool
buildable source = case frontEnd source of
  Left _ -> False
  Right (program, ty, imports) ->
    case answerOf (typeTable (pTypes program)) ty of
      Nothing -> False
      Just _ ->
        case witWorld
          (typedSpan (exprAnn (pBody program)))
          ty
          (pTypes program)
          (pDecls program)
          imports of
          Left _ -> False
          Right _ -> True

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
  Right (program, resultType, imports) ->
    case ( lowerProgram program,
           witWorld
             (typedSpan (exprAnn (pBody program)))
             resultType
             (pTypes program)
             (pDecls program)
             imports
         ) of
      (Left err, _) -> pure (Left (show err))
      (_, Left err) -> pure (Left (show err))
      (Right core, Right world) -> case ( lowerMachine core,
                                          answerOf (typeTable (pTypes program)) resultType
                                        ) of
        (Left err, _) -> pure (Left (show err))
        (_, Nothing) -> pure (Left "the answer cannot cross the boundary")
        (Right machine, Just answer) ->
          withSystemTempDirectory "component" $ \dir -> do
            createDirectoryIfMissing True (dir </> "wit")
            writeFile (dir </> "wit" </> "program.wit") world
            writeFile
              (dir </> "core.wat")
              (emitModule (Component imports) answer machine)
            let needed = witImports (pDecls program) imports
            case witInterfaces (pTypes program) (pDecls program) imports of
              Left err -> pure (Left (show err))
              Right interfaces ->
                build dir (typeTable (pTypes program)) needed interfaces

build ::
  FilePath ->
  TypeTable ->
  [(Effect, [OpSig])] ->
  String ->
  IO (Either String String)
build dir table needed interfaces =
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
    `andThen` link dir table needed interfaces
    `andThen` invoke dir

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
link ::
  FilePath -> TypeTable -> [(Effect, [OpSig])] -> String -> IO (Either String ())
link _ _ [] _ = pure (Right ())
link dir table needed interfaces = do
  createDirectoryIfMissing True (dir </> "hostwit" </> "deps")
  -- The same interface text the compiler wrote, so the host cannot drift.
  writeFile (dir </> "hostwit" </> "deps" </> "program.wit") interfaces
  writeFile (dir </> "hostwit" </> "host.wit") (hostWorld needed)
  writeFile (dir </> "host.wat") (hostModule table needed)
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

-- | Run it and take what it said.
--
-- The component answers with the real value now, so there is nothing to
-- reconstruct: @wasmtime@ prints @3@, @true@, @()@ or a quoted string, which
-- is what the reference machine renders too.
invoke :: FilePath -> IO (Either String String)
invoke dir = do
  linked <- doesFileExist (dir </> "linked.wasm")
  let target = if linked then dir </> "linked.wasm" else dir </> "component.wasm"
  (code, out, err) <-
    readProcessWithExitCode "wasmtime" ["run", "--invoke", "run()", target] ""
  pure $ case code of
    ExitSuccess -> Right (lastLine out)
    _ -> Left ("wasmtime: " <> unwords (take 12 (words (out <> " " <> err))))
  where
    lastLine text = case reverse (lines text) of
      (final : _) -> final
      [] -> "()"

----------------------------------------------------------------------------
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
hostModule :: TypeTable -> [(Effect, [OpSig])] -> String
hostModule table needed =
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
             <> concat (replicate (flatWidth table (opParam sig)) " (param i32)")
             <> answers table (opResult sig)
             <> ")"
         | (effect, ops) <- needed,
           sig <- ops
         ]
      <> [")"]

-- | What the stub answers with.
--
-- The two directions are not the same shape. An __import__ that answers with
-- a string takes a pointer to write into, but an __export__ hands back a
-- pointer to eight bytes it wrote itself. This is the export side, so the
-- stub returns a pointer to an empty string.
answers :: TypeTable -> Ty -> String
answers table ty = case flatWidth table ty of
  0 -> ""
  1 -> " (result i32) (i32.const 0)"
  _ ->
    " (result i32)"
      <> " (i32.store (i32.const 256) (i32.const 0))"
      <> " (i32.store (i32.const 260) (i32.const 0))"
      <> " (i32.const 256)"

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
