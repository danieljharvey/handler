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
import Compiler.Run (Input, Outcome (..), entrySource, frontEnd, render, run, single)
import Compiler.Typecheck (stepParts)
import Compiler.Typecheck.Types (Typed (..))
import Compiler.Types
  ( Label (..),
    OpSig (..),
    Ty (..),
    TypeTable,
    exprAnn,
    pBody,
    pDecls,
    pTypes,
    readFloat,
    showFloat,
    typeTable,
  )
import Compiler.Wasm.Abi (boundaryTy, flatName, flatTypes, paramTypes, withNodes)
import Compiler.Wasm.Emit (Host (..), Hosting (..), answerOf, emitModule)
import Compiler.Wasm.Wit
  ( functionName,
    packageName,
    renderWitError,
    witImports,
    witInterfaces,
    witWorld,
  )
import Compiler.Wasm.Wit qualified as Wit
import Data.ByteString.Builder qualified as B
import Data.Char (isAsciiLower, isAsciiUpper, isDigit)
import Data.List (intercalate, isPrefixOf, sort, sortOn)
import Data.Maybe (catMaybes)
import Data.Text qualified as T
import Data.Text.Encoding qualified as TE
import Golden (goldenCase, readCase)
import System.Directory (createDirectoryIfMissing, doesFileExist, listDirectory)
import System.Exit (ExitCode (..))
import System.FilePath ((</>))
import System.IO.Temp (withSystemTempDirectory)
import System.Process (readProcessWithExitCode)
import Test.Tasty
import Test.Tasty.HUnit
import Text.ParserCombinators.ReadP qualified as P
import WasmSpec (wasmTooOld)

passingDir :: FilePath
passingDir = "test" </> "cases" </> "passing"

componentTests :: IO TestTree
componentTests = do
  tooOld <- wasmTooOld
  case tooOld of
    Just why -> pure (testGroup "Components" [testCase why (pure ()), witNames])
    Nothing -> do
      entries <- sort <$> listDirectory passingDir
      cases <- traverse one entries
      pure (testGroup "Components" (catMaybes cases <> [fromTheHost, hostLoop, witNames]))

-- | An effect from another file is named after the file, and the name must
-- be a WIT identifier: words of lower case letters and digits, each
-- starting with a letter, one hyphen between two.
witNames :: TestTree
witNames =
  testGroup
    "WIT names of imported effects"
    [ testCase "a relative path" $ Wit.fileQualified (Just "lib/io.hnd") "cli" @?= "lib-io-cli",
      testCase "a folder above the entry" $ Wit.fileQualified (Just "../shared/io.hnd") "cli" @?= "up-shared-io-cli",
      testCase "an absolute path has no word for its root" $
        Wit.fileQualified (Just "/Users/Me/Git/app/lib/io.hnd") "cli" @?= "users-me-git-app-lib-io-cli",
      testCase "an underscore, a dot and a space each end a word, and a word starts with a letter" $
        Wit.fileQualified (Just "my_lib/v1.2/a b.hnd") "cli" @?= "my-lib-v1-f2-a-b-cli",
      testCase "a word that starts with a digit" $ Wit.fileQualified (Just "2024/io.hnd") "cli" @?= "f2024-io-cli",
      testCase "the entry's own effect" $ Wit.fileQualified Nothing "cli" @?= "cli"
    ]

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
                input <- readCase (passingDir </> caseName)
                -- A program the boundary cannot carry has no component at
                -- all. The recorded world says why, so it does not go quiet.
                if buildable input
                  then do
                    answer <- component input
                    -- WIT writes a field's underscore as a hyphen, and
                    -- wasmtime prints the WIT name.
                    fmap answerShape answer @?= fmap answerShape (reference input)
                  else pure ()
            ]
      else Nothing
  where
    inputPath = passingDir </> caseName </> "input.hnd"
    worldPath = passingDir </> caseName </> "world.wit"
    world = worldOf <$> readCase (passingDir </> caseName)

-- | The world the compiler writes for this program.
worldOf :: Input -> String
worldOf input = case frontEnd input of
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
buildable :: Input -> Bool
buildable input = case frontEnd input of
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
reference :: Input -> Either String String
reference input = case run input of
  Succeeded _ value -> Right value
  failed -> Left (render (entrySource input) failed)

-------------------------------------------------------------------------------
-- building
-------------------------------------------------------------------------------

component :: Input -> IO (Either String String)
component = componentWith Nothing

-- | The same, with a host written by hand in place of the one that does
-- nothing. It is the functions of a core module, and 'link' puts the memory
-- and the allocator around them.
componentWith :: Maybe [String] -> Input -> IO (Either String String)
componentWith = componentCalling "run()"

-- | The same, run with this invocation: @run()@, or @start()@ or
-- @resume(..)@ for a program that answers a Step.
componentCalling :: String -> Maybe [String] -> Input -> IO (Either String String)
componentCalling invocation host input = case frontEnd input of
  Left outcome -> pure (Left (render (entrySource input) outcome))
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
                                          maybe (answerOf (typeTable (pTypes program)) resultType) (const (Just TUnit)) hosting
                                        ) of
        (Left err, _) -> pure (Left (show err))
        (_, Nothing) -> pure (Left "the answer cannot cross the boundary")
        (Right machine, Just answer) ->
          withSystemTempDirectory "component" $ \dir -> do
            createDirectoryIfMissing True (dir </> "wit")
            writeFile (dir </> "wit" </> "program.wit") world
            B.writeFile
              (dir </> "core.wat")
              (emitModule (Component imports hosting) answer machine)
            let needed = witImports (pDecls program) imports
            case witInterfaces (pTypes program) (pDecls program) imports of
              Left err -> pure (Left (show err))
              Right interfaces ->
                build invocation host dir (typeTable (pTypes program)) needed interfaces
    where
      hosting = (\(out, back) -> Hosting out back) <$> stepParts resultType

build ::
  String ->
  Maybe [String] ->
  FilePath ->
  TypeTable ->
  [(String, [OpSig])] ->
  String ->
  IO (Either String String)
build invocation host dir table needed interfaces =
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
    `andThen` link host dir table needed interfaces
    `andThen` invoke invocation dir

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

-- | Give every imported interface a host that does nothing, then plug it in.
--
-- wac does the plugging. @wasm-tools compose@ did, until a world declared a
-- type: the component imports that type, and compose took it for an
-- instance it had to find.
--
-- Nothing needs a body. An operation that gives a value gives zero, and the
-- only imported operations in the corpus give unit.
link ::
  Maybe [String] -> FilePath -> TypeTable -> [(String, [OpSig])] -> String -> IO (Either String ())
link _ _ _ [] _ = pure (Right ())
link host dir table needed interfaces = do
  createDirectoryIfMissing True (dir </> "hostwit" </> "deps")
  -- The same interface text the compiler wrote, so the host cannot drift.
  writeFile (dir </> "hostwit" </> "deps" </> "program.wit") interfaces
  writeFile (dir </> "hostwit" </> "host.wit") (hostWorld needed)
  writeFile (dir </> "host.wat") (maybe (hostModule table needed) handWritten host)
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
      )
    ]
    `andThen` runTool
      "wac"
      ( "plug",
        [ dir </> "component.wasm",
          "--plug",
          dir </> "hostcomponent.wasm",
          "-o",
          dir </> "linked.wasm"
        ]
      )

-- | An answer with every underscore a hyphen, the way WIT spells a name.
witSpelling :: String -> String
witSpelling = map (\c -> if c == '_' then '-' else c)

-- | An answer as a tree both sides can be compared by.
--
-- The reference machine writes a case as @Box {width: 3}@ and @None ()@.
-- wasmtime writes WIT's form, @box({width: 3})@ and @none@, and a record's
-- fields in the order WIT declared them. Both are read into one shape, with
-- a record's fields in label order. Text that is neither is compared as it
-- is, with WIT's spelling of a name.
answerShape :: String -> Either String Shape
answerShape text = case [shape | (shape, "") <- P.readP_to_S (value <* P.skipSpaces) text] of
  (shape : _) -> Right shape
  [] -> Left (witSpelling text)
  where
    value = P.skipSpaces *> (P.choice [string, list, record, unit, written, wave, number, atom])
    string = do
      _ <- P.char '"'
      body <- P.many (escaped P.+++ (pure <$> P.satisfy (`notElem` ['"', '\\'])))
      _ <- P.char '"'
      pure (ShapeAtom ("\"" <> concat body <> "\""))
    escaped = (\a b -> [a, b]) <$> P.char '\\' <*> P.get
    list = ShapeList <$> P.between (P.char '[') (P.skipSpaces *> P.char ']') (P.sepBy value (P.skipSpaces *> P.char ','))
    -- WAVE leaves out a field that is none, so neither side keeps one.
    record =
      ShapeRecord . sortOn fst . filter ((/= ShapeCase "none" Nothing) . snd)
        <$> P.between (P.char '{') (P.skipSpaces *> P.char '}') (P.sepBy field (P.skipSpaces *> P.char ','))
    field = do
      P.skipSpaces
      name <- P.munch1 (\c -> isAsciiLower c || isAsciiUpper c || isDigit c || c == '_' || c == '-')
      _ <- P.char ':'
      held <- value
      pure (witSpelling name, held)
    unit = ShapeAtom "()" <$ P.string "()"
    -- @Box {width: 3}@, and @Gone ()@ for a case that carries nothing.
    written = do
      first <- P.satisfy isAsciiUpper
      rest <- P.munch (\c -> isAsciiLower c || isAsciiUpper c || isDigit c || c == '_')
      held <- value
      pure (ShapeCase (filter (/= '%') (Wit.caseName (Label (T.pack (first : rest))))) (if held == ShapeAtom "()" then Nothing else Just held))
    -- @box({width: 3})@, and @gone@.
    wave = do
      name <- P.munch1 (\c -> isAsciiLower c || isDigit c || c == '-')
      if name `elem` ["true", "false", "nan", "inf"] || any (\c -> isDigit c || c == '-') (take 1 name) then P.pfail else pure ()
      held <- P.option Nothing (Just <$> P.between (P.char '(') (P.char ')') value)
      pure (ShapeCase name held)
    -- A number is read as a float on both sides, because wasmtime writes an
    -- f64 in plain decimal, @4@ and @0.000...5@, where the reference machine
    -- writes @4.0@ and @5e-324@. An int reads the same either way.
    number = do
      numeral <- P.munch1 (\c -> isDigit c || c `elem` ("-+.eE" :: String) || isAsciiLower c || isAsciiUpper c)
      case numeral of
        _ | numeral `elem` ["nan", "NaN"] -> pure (ShapeAtom "NaN")
        _ | numeral `elem` ["inf", "Infinity"] -> pure (ShapeAtom "Infinity")
        _ | numeral `elem` ["-inf", "-Infinity"] -> pure (ShapeAtom "-Infinity")
        _ -> maybe P.pfail (pure . ShapeAtom . showFloat) (readFloat (T.pack numeral))
    atom = ShapeAtom <$> P.munch1 isAsciiLower

-- | What 'answerShape' reads.
data Shape
  = ShapeAtom String
  | ShapeList [Shape]
  | ShapeRecord [(String, Shape)]
  | ShapeCase String (Maybe Shape)
  deriving (Eq, Show)

-------------------------------------------------------------------------------
-- the host owns the loop
-------------------------------------------------------------------------------

-- | A program that answers a Step is driven by its host: the component
-- exports @start@ and @resume@, each answering @option<o>@. wasmtime makes
-- one call a run, so these check @start@ and a @resume@ with nothing kept;
-- the gui hosts call @resume@ again and again.
hostLoop :: TestTree
hostLoop =
  testGroup
    "The host owns the loop"
    [ testCase "the world exports start and resume" $
        worldLines counting
          @?= Right
            [ "  export start: func() -> option<s32>;",
              "  export resume: func(answer: s32) -> option<s32>;"
            ],
      testCase "start runs to the first Waiting and answers its out" $ do
        answer <- componentCalling "start()" Nothing (single (T.pack counting))
        answer @?= Right "some(42)",
      testCase "an out that goes through memory" $ do
        answer <- componentCalling "start()" Nothing (single (T.pack asking))
        answer @?= Right "some(\"what is 6 times 7?\")",
      testCase "a program that is Done at once answers none" $ do
        answer <- componentCalling "start()" Nothing (single (T.pack ending))
        answer @?= Right "none",
      testCase "resume with nothing kept traps" $ do
        answer <- componentCalling "resume(1)" Nothing (single (T.pack counting))
        assertBool "a trap" (either (const True) (const False) answer)
    ]
  where
    counting =
      unlines
        [ "let rec go n: Int -> Step<Int, Int, Unit> = Waiting { out: n, resume: \\m -> go (n + m) }",
          "let main = go 42"
        ]
    asking =
      unlines
        [ "let ask q: String -> Step<String, Int, Bool> = Waiting { out: q, resume: \\n -> Done (n == 42) }",
          "let main = ask \"what is 6 times 7?\""
        ]
    ending = "let end u: Unit -> Step<Int, Int, Int> = Done 1\nlet main = end ()\n"

-- | The world's lines that are not types.
worldLines :: String -> Either String [String]
worldLines source = case frontEnd (single (T.pack source)) of
  Left _ -> Left "the program does not typecheck"
  Right (program, resultType, imports) ->
    either (Left . show) (Right . filter (\line -> any (`isPrefixOf` line) ["  export", "  import"]) . lines) $
      witWorld (typedSpan (exprAnn (pBody program))) resultType (pTypes program) (pDecls program) imports

-------------------------------------------------------------------------------
-- variants the host answers with
-------------------------------------------------------------------------------

-- | A variant that comes back from the host, and one that goes to it.
--
-- The reference machine has no host that answers with a variant, so these
-- run against a host written by hand, and the answer is what that host
-- makes the program say. wasmtime lifts and lowers by the canonical ABI, so
-- a layout of ours that disagrees gives a different answer, or does not run.
fromTheHost :: TestTree
fromTheHost =
  testGroup
    "Variants and the host"
    [ testCase "a case with a record comes back laid out flat" $ do
        answer <-
          componentWith
            (Just [pollClick, lightGreen, peekSome])
            (single (T.pack eventProgram))
        answer @?= Right "234",
      testCase "an enum comes back as one word" $ do
        answer <- componentWith (Just [pollQuiet, lightGreen, peekNone]) (single (T.pack eventProgram))
        answer @?= Right "199",
      testCase "an argument wider than sixteen words goes in memory" $ do
        answer <- componentWith (Just [sumWide]) (single (T.pack wideProgram))
        answer @?= Right "153",
      testCase "a variant goes to the host flattened" $ do
        answer <- componentWith (Just [measure]) (single (T.pack measureProgram))
        answer @?= Right "384",
      testCase "a float and an int in one variant go to the host as an i64" $ do
        answer <- componentWith (Just [scale]) (single (T.pack scaleProgram))
        answer @?= Right "325",
      testCase "an Int64 goes to the host as an i64 and comes back as one" $ do
        answer <- componentWith (Just [widen]) (single (T.pack widenProgram))
        answer @?= Right "true",
      testCase "a tree goes to the host as a pool, each node before its children" $ do
        answer <- componentWith (Just [walk, total]) (single (T.pack totalProgram))
        answer @?= Right "50345",
      testCase "a tree that grows its pool while a node is written goes to the host" $ do
        answer <- componentWith (Just [leaves, sumOf]) (single (T.pack bigProgram))
        answer @?= Right "12706112",
      testCase "a tree comes back from the host as a pool" $ do
        answer <- componentWith (Just [grow]) (single (T.pack growProgram))
        answer @?= Right "34",
      testCase "a tree is the answer as a pool" $ do
        answer <- componentWith Nothing (single (T.pack (treeType <> "let main = Node { left: Leaf 1, right: Node { left: Leaf 2, right: Leaf 3 } }")))
        answer @?= Right "(0, [node({left: 1, right: 2}), leaf(1), node({left: 3, right: 4}), leaf(2), leaf(3)])"
    ]
  where
    treeType = "type Tree = < Leaf: Int, Node: { left: Tree, right: Tree } >\n"
    totalProgram =
      treeType
        <> "effect pool { total: Tree -> Int }\n"
        <> "let main = perform total (Node { left: Node { left: Leaf 3, right: Leaf 4 }, right: Leaf 5 })"
    -- tree-node is leaf(0) or node(1): the discriminant is one byte, and
    -- the payload starts at 4, a leaf's number or a node's left then right.
    -- So a node is twelve bytes. The host walks from the root, a leaf is its
    -- number, and a node is its left times ten and its right. The root is
    -- first, at 0, then the node of 3 and 4, 3, 4, and 5: five nodes, so
    -- 50000 + 0 + 345.
    walk =
      unlines
        [ "  (func $walk (param $i i32) (param $base i32) (result i32)",
          "    (local $at i32)",
          "    (local.set $at (i32.add (local.get $base) (i32.mul (local.get $i) (i32.const 12))))",
          "    (if (result i32) (i32.eqz (i32.load8_u (local.get $at)))",
          "      (then (i32.load (i32.add (local.get $at) (i32.const 4))))",
          "      (else (i32.add",
          "        (i32.mul (call $walk (i32.load (i32.add (local.get $at) (i32.const 4))) (local.get $base)) (i32.const 10))",
          "        (call $walk (i32.load (i32.add (local.get $at) (i32.const 8))) (local.get $base))))))"
        ]
    -- The root, then where the pool is and how many nodes it has.
    total =
      export
        "pool"
        "total"
        "(param i32 i32 i32) (result i32)"
        "(i32.add (i32.add (i32.mul (local.get 2) (i32.const 10000)) (i32.mul (local.get 0) (i32.const 1000))) (call $walk (local.get 0) (local.get 1)))"
    -- A tree six deep: 127 nodes, so the pool grows from 16 to 32, 64 and
    -- 128 while the nodes above are still being written. The leaves are
    -- 64 to 127, which add up to 6112.
    bigProgram =
      treeType
        <> "effect pool { sum: Tree -> Int }\n"
        <> "let rec make d k: Int -> Int -> Tree = if d == 0 then Leaf k else Node { left: make (d - 1) (k * 2), right: make (d - 1) (k * 2 + 1) }\n"
        <> "let main = perform sum (make 6 1)"
    leaves =
      unlines
        [ "  (func $leaves (param $i i32) (param $base i32) (result i32)",
          "    (local $at i32)",
          "    (local.set $at (i32.add (local.get $base) (i32.mul (local.get $i) (i32.const 12))))",
          "    (if (result i32) (i32.eqz (i32.load8_u (local.get $at)))",
          "      (then (i32.load (i32.add (local.get $at) (i32.const 4))))",
          "      (else (i32.add",
          "        (call $leaves (i32.load (i32.add (local.get $at) (i32.const 4))) (local.get $base))",
          "        (call $leaves (i32.load (i32.add (local.get $at) (i32.const 8))) (local.get $base))))))"
        ]
    -- How many nodes, times 100000, and the leaves added up.
    sumOf =
      export
        "pool"
        "sum"
        "(param i32 i32 i32) (result i32)"
        "(i32.add (i32.mul (local.get 2) (i32.const 100000)) (call $leaves (local.get 0) (local.get 1)))"
    growProgram =
      treeType
        <> "effect pool { grow: Unit -> Tree }\n"
        <> "let rec f t: Tree -> Int = match t with { Leaf n -> n, Node n -> f n.left * 10 + f n.right }\n"
        <> "let main = f (perform grow ())"
    -- Three nodes at 512: leaf 3, leaf 4, and a node of those two. The
    -- tuple at 300 is the root, 2, then where the nodes are and how many.
    grow =
      export
        "pool"
        "grow"
        "(result i32)"
        ( "(i32.store8 (i32.const 512) (i32.const 0)) (i32.store (i32.const 516) (i32.const 3))"
            <> " (i32.store8 (i32.const 524) (i32.const 0)) (i32.store (i32.const 528) (i32.const 4))"
            <> " (i32.store8 (i32.const 536) (i32.const 1)) (i32.store (i32.const 540) (i32.const 0)) (i32.store (i32.const 544) (i32.const 1))"
            <> " (i32.store (i32.const 300) (i32.const 2)) (i32.store (i32.const 304) (i32.const 512)) (i32.store (i32.const 308) (i32.const 3))"
            <> " (i32.const 300)"
        )
    eventProgram =
      unlines
        [ "type Event = < Key: String, Click: { x: Int, y: Int }, Quiet >",
          "type Light = < Red, Amber, Green >",
          "effect input { poll: Unit -> Event, signal: Unit -> Light, peek: Unit -> Option<Int> }",
          "let main =",
          "  (",
          "    let colour = match perform signal () with { Red -> 0, Amber -> 100, Green -> 200 };",
          "    let peeked = match perform peek () with { Some n -> n, None -> 0 - 1 };",
          "    match perform poll () with {",
          "      Click { x, y } -> x * 10 + y + colour + peeked - 7,",
          "      Key k -> length k,",
          "      Quiet -> colour + peeked",
          "    }",
          "  )"
        ]
    -- event is key(0), click(1), quiet(2). The discriminant is one byte and
    -- the payload starts at 4, where a click's x is, with y after it.
    pollClick =
      export
        "input"
        "poll"
        "(result i32)"
        "(i32.store8 (i32.const 256) (i32.const 1)) (i32.store (i32.const 260) (i32.const 3)) (i32.store (i32.const 264) (i32.const 4)) (i32.const 256)"
    pollQuiet =
      export "input" "poll" "(result i32)" "(i32.store8 (i32.const 256) (i32.const 2)) (i32.const 256)"
    -- An enum of three is one word: green is 2.
    lightGreen = export "input" "signal" "(result i32)" "(i32.const 2)"
    -- option<s32> is none(0), some(1), with the payload at 4.
    peekSome =
      export
        "input"
        "peek"
        "(result i32)"
        "(i32.store8 (i32.const 272) (i32.const 1)) (i32.store (i32.const 276) (i32.const 7)) (i32.const 272)"
    peekNone = export "input" "peek" "(result i32)" "(i32.store8 (i32.const 272) (i32.const 0)) (i32.const 272)"
    -- Seventeen fields, one more than the ABI flattens, so the record is
    -- written into the host's memory and the host is handed where.
    fields = ["f" <> show n | n <- [1 .. 17 :: Int]]
    wideProgram =
      unlines
        [ "effect wide { total: { " <> intercalate ", " [f <> ": Int" | f <- fields] <> " } -> Int }",
          "let main = perform total { " <> intercalate ", " [f <> ": " <> show n | (f, n) <- zip fields [1 :: Int ..]] <> " }"
        ]
    -- The fields in WIT's order, which is the record's: f1, f10, f11 .. f17,
    -- f2 .. f9. Their sum does not care, which is the point: 1 to 17 is 153.
    sumWide =
      export
        "wide"
        "total"
        "(param i32) (result i32)"
        (foldr (\offset rest -> "(i32.add (i32.load (i32.add (local.get 0) (i32.const " <> show offset <> "))) " <> rest <> ")") "(i32.const 0)" [0, 4 .. 64 :: Int])
    measureProgram =
      unlines
        [ "type Shape = < Box: { width: Int, height: Int }, Dot: Int, Gone >",
          "effect ruler { measure: Shape -> Int }",
          "let main = perform measure (Box { width: 3, height: 4 }) + perform measure (Dot 5) + perform measure Gone"
        ]
    -- shape flattens to its discriminant and two words. box(0) gives width
    -- then height, dot(1) its number and a zero. So box 3 4 is 34, dot 5 is
    -- 150 and gone is 200.
    measure =
      export
        "ruler"
        "measure"
        "(param i32 i32 i32) (result i32)"
        "(i32.add (i32.mul (local.get 0) (i32.const 100)) (i32.add (i32.mul (local.get 1) (i32.const 10)) (local.get 2)))"
    scaleProgram =
      unlines
        [ "type Size = < Across: Float, Count: Int >",
          "effect ruler { scale: Size -> Float }",
          "let main = truncate (perform scale (Across 2.5) + perform scale (Count 3))"
        ]
    -- size flattens to its discriminant and one i64: across(0) holds its
    -- f64's bits, count(1) its s32 zero-extended. The host answers an f64:
    -- across 2.5 is 25, count 3 is 300.
    scale =
      export
        "ruler"
        "scale"
        "(param i32 i64) (result f64)"
        "(if (result f64) (i32.eqz (local.get 0)) (then (f64.mul (f64.reinterpret_i64 (local.get 1)) (f64.const 10))) (else (f64.mul (f64.convert_i64_u (local.get 1)) (f64.const 100))))"
    widenProgram =
      unlines
        [ "type Size = < Small: Int, Large: Int64 >",
          "effect ruler { widen: Size -> Int64 }",
          "let main = perform widen (Large 9000000000) + perform widen (Small 3) == 9000000300"
        ]
    -- size flattens to its discriminant and one i64: small(0) holds its s32
    -- zero-extended, large(1) its s64. The host gives large back as it is
    -- and small times 100.
    widen =
      export
        "ruler"
        "widen"
        "(param i32 i64) (result i64)"
        "(if (result i64) (i32.eqz (local.get 0)) (then (i64.mul (local.get 1) (i64.const 100))) (else (local.get 1)))"
    export interface operation signature body =
      "  (func (export \"" <> packageName <> "/" <> interface <> "#" <> operation <> "\") " <> signature <> " " <> body <> ")"

-- | Run it and take what it said.
--
-- The component answers with the real value now, so there is nothing to
-- reconstruct: @wasmtime@ prints @3@, @true@, @()@ or a quoted string, which
-- is what the reference machine renders too.
invoke :: String -> FilePath -> IO (Either String String)
invoke invocation dir = do
  linked <- doesFileExist (dir </> "linked.wasm")
  let target = if linked then dir </> "linked.wasm" else dir </> "component.wasm"
  (code, out, err) <-
    readProcessWithExitCode "wasmtime" ["run", "--invoke", invocation, target] ""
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

hostWorld :: [(String, [OpSig])] -> String
hostWorld needed =
  unlines $
    ["package handler:host;", "", "world host {"]
      <> [ "  export " <> packageName <> "/" <> Wit.escaped interface <> ";"
         | (interface, _) <- needed
         ]
      <> ["}"]

-- | A host with these functions, and the memory and allocator every host
-- needs.
handWritten :: [String] -> String
handWritten functions = unlines (init (lines (hostModule mempty [])) <> functions <> [")"])

-- | A host that does nothing but exist.
--
-- It still needs a memory and a @cabi_realloc@, because the side that
-- __receives__ a string has to find room for it. The side that sends one
-- does not: our component writes the bytes into its own memory and hands
-- over a pointer.
--
-- A type that mentions itself crosses as a tuple of it and its pools, as
-- 'boundaryTy' says, so that is what the host takes and gives.
hostModule :: TypeTable -> [(String, [OpSig])] -> String
hostModule plain needed =
  unlines $
    [ "(module",
      "  (memory (export \"memory\") 1)",
      -- Everything goes at 256, because nothing here reads it. A string
      -- bigger than what is left of the page still needs room, so the
      -- memory grows to fit.
      "  (func (export \"cabi_realloc\")",
      "    (param i32 i32 i32 i32) (result i32)",
      "    (local $end i32)",
      "    (local.set $end (i32.add (i32.const 256) (local.get 3)))",
      "    (if (i32.gt_u (local.get $end) (i32.shl (memory.size) (i32.const 16)))",
      "      (then (drop (memory.grow (i32.sub",
      "        (i32.shr_u (i32.add (local.get $end) (i32.const 65535)) (i32.const 16))",
      "        (memory.size))))))",
      "    (i32.const 256))"
    ]
      <> [ "  (func (export \""
             <> packageName
             <> "/"
             <> interface
             <> "#"
             <> functionName (opName sig)
             <> "\")"
             <> concatMap (\flat -> " (param " <> flatName flat <> ")") (paramTypes table (boundaryTy table (opParam sig)))
             <> answers table (boundaryTy table (opResult sig))
             <> ")"
         | (interface, ops) <- needed,
           sig <- ops
         ]
      <> [")"]
  where
    table = withNodes plain

-- | What the stub answers with.
--
-- The two directions are not the same shape. An __import__ that answers with
-- a string takes a pointer to write into, but an __export__ hands back a
-- pointer to eight bytes it wrote itself. This is the export side, so the
-- stub returns a pointer to an empty string.
answers :: TypeTable -> Ty -> String
answers table ty = case flatTypes table ty of
  [] -> ""
  [flat] -> " (result " <> flatName flat <> ") (" <> flatName flat <> ".const 0)"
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

-- | One step run by another tool, the way 'runSteps' runs wasm-tools.
runTool :: String -> (String, [String]) -> IO (Either String ())
runTool tool (what, args) = do
  (code, _, err) <- readProcessWithExitCode tool (what : args) ""
  pure $ case code of
    ExitFailure _ -> Left (tool <> " " <> what <> ": " <> unwords (take 20 (words err)))
    ExitSuccess -> Right ()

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
