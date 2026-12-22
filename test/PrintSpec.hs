-- | The printer, checked against the case files.
--
-- Every case file is what "Compiler.Print" prints for it. That keeps the
-- corpus in one layout, and it also means the printer is exercised by every
-- program in the suite rather than by examples written for it.
--
-- Run @just format@ when this fails. It rewrites the files.
module PrintSpec (printTests, formatted) where

import Compiler.Load (Files, parseFile)
import Compiler.Print (printProgram)
import Compiler.Run (Input (..))
import Compiler.Types (Program, Span)
import Data.List (sort)
import Data.Map qualified as M
import Data.Maybe (catMaybes)
import Data.Text qualified as T
import Golden (readCase)
import System.Directory (doesFileExist, listDirectory)
import System.FilePath ((</>))
import Test.Tasty
import Test.Tasty.HUnit

casesDir :: FilePath
casesDir = "test" </> "cases"

printTests :: IO TestTree
printTests = do
  groups <- traverse group ["passing", "failing"]
  pure (testGroup "Printing" (groups <> [examples]))

-- | What the printer does to a file that is not in its layout yet. A case
-- file is in it already, so it cannot show this.
examples :: TestTree
examples =
  testGroup
    "Rewritten"
    [ testCase "an else that gives () is left out" $
        "let f a = if a then g 1 else ()\nlet main = f true\n"
          `printsAs` "let f a = if a then g 1\n\nlet main = f true\n",
      testCase "a then that ends in an if with no else is bracketed before an else" $
        "let f a b = if a then (if b then g 1 else ()) else g 2\nlet main = f true\n"
          `printsAs` "let f a b = if a then (if b then g 1) else g 2\n\nlet main = f true\n",
      testCase "an else goes with the nearest if, so nothing is bracketed" $
        "let f a b = if a then (if b then g 1 else g 2)\nlet main = f true\n"
          `printsAs` "let f a b = if a then if b then g 1 else g 2\n\nlet main = f true\n",
      testCase "a long if with no else breaks after then" $
        "let f a = if a then a_function_with_a_long_name 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 else ()\nlet main = f true\n"
          `printsAs` "let f a =\n  if a then\n    a_function_with_a_long_name 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18\n\nlet main = f true\n",
      testCase "a nullary case in a pattern loses its brackets" $
        "type Item = < Broom, Mop >\nlet f v = match v with { Some (Broom) -> 1, Some m -> 2, None -> 0 }\nlet main = f None\n"
          `printsAs` "type Item = < Broom, Mop >\n\nlet f v = match v with { Some Broom -> 1, Some m -> 2, None -> 0 }\n\nlet main = f None\n",
      testCase "a comment after a '\"' character is kept" $
        unlines
          [ "let quote c = c == '\"'",
            "",
            "-- After a quote character.",
            "let dash c = c == '-' || c == '\\''",
            "",
            "-- After a dash and an escaped quote.",
            "let f x' = x'",
            "",
            "-- After a name with a quote in it.",
            "let s = \"text\"",
            "",
            "let main = quote 'a'"
          ]
          `printsAs` unlines
            [ "let quote c = c == '\"'",
              "",
              "-- After a quote character.",
              "let dash c = c == '-' || c == '\\''",
              "",
              "-- After a dash and an escaped quote.",
              "let f x' = x'",
              "",
              "-- After a name with a quote in it.",
              "let s = \"text\"",
              "",
              "let main = quote 'a'"
            ],
      testCase "a comment above an and stays above it" $
        unlines
          [ "-- f and g.",
            "let rec f n = if n == 0 then 0 else g (n - 1)",
            "",
            "-- A comment on g.",
            "and g n =",
            "  (",
            "    let m = n;",
            "    f m",
            "  )",
            "",
            "let main = f 1"
          ]
          `printsAs` unlines
            [ "-- f and g.",
              "let rec f n = if n == 0 then 0 else g (n - 1)",
              "",
              "-- A comment on g.",
              "and g n = (let m = n; f m)",
              "",
              "let main = f 1"
            ],
      testCase "a comment in a record type stays above its field, and breaks the type" $
        unlines
          [ "-- A count.",
            "type Count = { -- the flag",
            "  flag: Bool, n: Int -- how many",
            "  -- nothing after",
            "}",
            "let main = Count { flag: true, n: 1 }"
          ]
          `printsAs` unlines
            [ "-- A count.",
              "type Count =",
              "  -- the flag",
              "  { flag: Bool",
              "  , n: Int -- how many",
              "  -- nothing after",
              "  }",
              "",
              "let main = Count { flag: true, n: 1 }"
            ],
      testCase "a comment in a variant type stays above its case" $
        "type Verb = < Look,\n-- on foot\n\n-- walk\nWalk >\nlet main = Look\n"
          `printsAs` "type Verb =\n  < Look\n  -- on foot\n\n  -- walk\n  , Walk\n  >\n\nlet main = Look\n",
      testCase "one blank line between things at the top, and none between imports" $
        unlines
          [ "import \"./a.hnd\" (x)",
            "",
            "",
            "import \"./b.hnd\" (y)",
            "let a = x",
            "-- about b",
            "let b = (let c = 1; let d = 2; c + d)",
            "test \"t\" = a == 1",
            "let main = a + b + y"
          ]
          `printsAs` unlines
            [ "import \"./a.hnd\" (x)",
              "import \"./b.hnd\" (y)",
              "",
              "let a = x",
              "",
              "-- about b",
              "let b = (let c = 1; let d = 2; c + d)",
              "",
              "test \"t\" = a == 1",
              "",
              "let main = a + b + y"
            ]
    ]
  where
    printsAs source expected = do
      let files = M.fromList [("input.hnd", T.pack source), ("a.hnd", T.pack "export let x = 1\n"), ("b.hnd", T.pack "export let y = 2\n")]
      case parseFile files "input.hnd" of
        Left _ -> assertFailure "does not parse"
        Right program -> do
          let printed = printProgram (T.pack source) program
          printed @?= expected
          -- What it printed is in the layout, and prints the same again.
          case parseFile (M.insert "input.hnd" (T.pack printed) files) "input.hnd" of
            Left _ -> assertFailure "what the printer wrote does not parse"
            Right again -> formatted "input.hnd" (M.insert "input.hnd" (T.pack printed) files) "input.hnd" again

group :: FilePath -> IO TestTree
group name = do
  let dir = casesDir </> name
  entries <- sort <$> listDirectory dir
  cases <- traverse (one dir) entries
  pure (testGroup name (catMaybes cases))

one :: FilePath -> FilePath -> IO (Maybe TestTree)
one dir caseName = do
  let path = dir </> caseName </> "input.hnd"
  hasInput <- doesFileExist path
  if hasInput
    then do
      input <- readCase (dir </> caseName)
      let files = inputFiles input
      pure . Just $
        testGroup caseName [testCase file (check (dir </> caseName) files file) | file <- M.keys files]
    else pure Nothing

-- | Every file of a case, a library as much as the file a build starts from.
-- A file is read with the files it imports, because what it imports says
-- how its body parses.
--
-- A case that does not parse has no tree to print, so it is left alone.
check :: FilePath -> Files -> FilePath -> Assertion
check dir files file = case parseFile files file of
  Left _ -> pure ()
  Right program -> formatted (dir </> file) files file program

-- | A file is what the printer prints for it, and printing that again gives
-- the same text. The path is what a message calls the file.
formatted :: FilePath -> Files -> FilePath -> Program Span -> Assertion
formatted path files file program = do
  let source = M.findWithDefault mempty file files
      printed = printProgram source program
  assertEqual (path <> " is not formatted. Run `just format`.") (T.unpack source) printed
  case parseFile (M.insert file (T.pack printed) files) file of
    Left _ -> assertFailure (path <> ": what the printer wrote does not parse")
    Right again ->
      assertEqual
        (path <> ": printing twice gives something else")
        printed
        (printProgram (T.pack printed) again)
