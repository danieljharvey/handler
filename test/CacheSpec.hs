{-# LANGUAGE OverloadedStrings #-}

-- | The build cache: what its key notices, and that a result comes back.
module CacheSpec (cacheTests) where

import Compiler.Cache (buildKey, cached, openCache)
import Compiler.Load (link)
import Compiler.Run (Input (..), Outcome (..), RunError (..), emptyKept, runCached, runKept)
import Compiler.Test (Check (..), TestRun (..), Verdict (..), prepareTests, resultKey, runTest, runTestCached)
import Compiler.Typecheck (CacheStats (..), emptyTypeCache)
import Compiler.Types (Program, Span)
import Compiler.Unit (UnitHash)
import Data.ByteString.Lazy qualified as L
import Data.IORef (modifyIORef, newIORef, readIORef)
import Data.Map qualified as M
import Data.Text (Text)
import Data.Text qualified as T
import System.Environment (setEnv, unsetEnv)
import System.IO.Temp (withSystemTempDirectory)
import Test.Tasty
import Test.Tasty.HUnit

cacheTests :: TestTree
cacheTests =
  testGroup
    "Build cache"
    [ testCase "a comment or a blank line keeps the key" $
        assertEqual "key" (key program) (key ("-- above\n\n" <> program <> "-- below\n")),
      testCase "an edit to the code changes the key" $
        assertBool "key" (key program /= key (T.replace "x * 2" "x * 3" program)),
      testCase "what was asked for is part of the key" $
        assertBool "key" (buildKey "compiler" "wasi" (linked program) /= buildKey "compiler" "component core" (linked program)),
      testCase "the folder of an imported effect is part of the key" $
        assertBool "key" (buildKey "compiler" "wasi" (effectFrom "./lib/io.hnd") /= buildKey "compiler" "wasi" (effectFrom "./other/io.hnd")),
      testCase "another compiler has other keys" $
        assertBool "key" (buildKey "compiler" "wasi" (linked program) /= buildKey "another" "wasi" (linked program)),
      testCase "a result is made once and then found" $
        withSystemTempDirectory "cache" $ \dir -> do
          setEnv "HANDLER_CACHE" dir
          cache <- openCache
          unsetEnv "HANDLER_CACHE"
          made <- newIORef (0 :: Int)
          let make = modifyIORef made (+ 1) >> pure ("the module" :: L.ByteString)
              k = key program
          first <- cached cache k make
          second <- cached cache k make
          assertEqual "first" "the module" first
          assertEqual "second" "the module" second
          readIORef made >>= assertEqual "made" 1,
      testCase "a test's key ignores what it does not reach" $
        case (testKeys tested, testKeys (T.replace "x + 1" "x + 2" tested)) of
          ([double, next], [double', next']) -> do
            assertEqual "double does not reach next" double double'
            assertBool "next does" (next /= next')
          _ -> assertFailure "two tests",
      testCase "a test's key follows what it reaches" $
        case (testKeys tested, testKeys (T.replace "x * 2" "x * 3" tested)) of
          ([double, next], [double', next']) -> do
            assertBool "double" (double /= double')
            assertEqual "next" next next'
          _ -> assertFailure "two tests",
      testCase "a test moved down its file keeps its key" $
        assertEqual "key" (testKeys tested) (testKeys ("-- above\n\n" <> tested)),
      testCase "a passing test is kept, and a failing one is not" $
        withSystemTempDirectory "cache" $ \dir -> do
          setEnv "HANDLER_CACHE" dir
          cache <- openCache
          unsetEnv "HANDLER_CACHE"
          let ready source = either (error . show) id (prepareTests emptyTypeCache (linked source))
              runTwice source = do
                _ <- traverse (runTestCached cache "compiler") (ready source)
                map snd <$> traverse (runTestCached cache "compiler") (ready source)
          passing <- runTwice tested
          assertEqual "found" [True, True] passing
          failing <- runTwice (T.replace "want: 4" "want: 5" tested)
          assertEqual "found" [False, True] failing,
      -- The property fails only for a number of a billion or more, which
      -- the first hundred cases do not make. Each run checks a hundred new
      -- ones, so a later run finds it, and every run after that starts
      -- with it.
      testCase "each run of a property checks new cases, and a failure comes back first" $
        withSystemTempDirectory "cache" $ \dir -> do
          setEnv "HANDLER_CACHE" dir
          cache <- openCache
          unsetEnv "HANDLER_CACHE"
          let ready = either (error . show) id (prepareTests emptyTypeCache (linked rare))
              once = map fst <$> traverse (runTestCached cache "compiler") ready
          runs <- concat <$> traverse (const once) [1 :: Int .. 8]
          let outcomes = map passedRun runs
          assertBool "the first run passes" (take 1 outcomes == [True])
          assertBool "a later run fails" (False `elem` outcomes)
          assertBool "and every run after it" (not (or (dropWhile id outcomes)))
          assertEqual "the smallest" [[("a", "1000000000")]] (take 1 (map runArguments (filter (not . passedRun) runs))),
      testCase "a pure run of a property starts from the first case every time" $
        let ready = either (error . show) id (prepareTests emptyTypeCache (linked rare))
         in assertBool "passes" (all (passedRun . runTest) ready && all (passedRun . runTest) ready),
      -- Checking what a file imports gave back a cache with only the
      -- library's units, so a file that imported anything lost its own
      -- from one build to the next, and watch mode checked all of it on
      -- every edit.
      testCase "a file that imports keeps its own units from one build to the next" $
        let input = Input "input.hnd" (M.fromList [("input.hnd", importer), ("lib.hnd", library)])
            (_, cache, _) = runCached emptyTypeCache input
            (_, _, again) = runCached cache input
            edited = input {inputFiles = M.insert "input.hnd" ("-- a comment\n" <> importer) (inputFiles input)}
            (_, _, afterComment) = runCached cache edited
         in do
              assertEqual "the same file again" (Just 0) (cacheMisses <$> again)
              assertEqual "a comment added" (Just 0) (cacheMisses <$> afterComment),
      -- A library's units are checked when it is linked, and the check of
      -- the whole program found them in the cache after that. So a build
      -- with nothing cached said most of its units came from the cache.
      testCase "a build with nothing cached checks every unit, the libraries' too" $
        let input = Input "input.hnd" (M.fromList [("input.hnd", importer), ("lib.hnd", library)])
            (_, _, stats) = runCached emptyTypeCache input
         in do
              assertEqual "from the cache" (Just 0) (cacheHits <$> stats)
              assertBool "checked" (maybe False ((> 0) . cacheMisses) stats),
      -- A library's value was named after its unit's hash, which is of
      -- everything below it. So an edit to its body renamed it, and every
      -- unit that named it was checked again.
      testCase "an edit to a library's body checks only that unit" $
        let input = Input "input.hnd" (M.fromList [("input.hnd", importer), ("lib.hnd", library)])
            (_, cache, _) = runCached emptyTypeCache input
            edited = input {inputFiles = M.insert "lib.hnd" (T.replace "x * 2" "x + x" library) (inputFiles input)}
            (_, _, stats) = runCached cache edited
         in assertEqual "checked" (Just 1) (cacheMisses <$> stats),
      -- A library that imports another was given the other's units of the
      -- instances every program has, as if they were imported. So its own
      -- had other keys, and each build checked them again.
      testCase "a library that imports another checks nothing the second time" $
        let input =
              Input
                "input.hnd"
                ( M.fromList
                    [ ("input.hnd", "import \"./b.hnd\" (four)\nlet main = four 2\n"),
                      ("b.hnd", "import \"./lib.hnd\" (twice)\nexport let four x = twice (twice x)\n"),
                      ("lib.hnd", library)
                    ]
                )
            (_, cache, _) = runCached emptyTypeCache input
            (_, _, again) = runCached cache input
         in assertEqual "checked" (Just 0) (cacheMisses <$> again),
      -- A library a run keeps is taken as it is while nothing it reads
      -- changes. Each edit here changes something a file above reads, and
      -- the file above has to see it.
      testCase "a kept library sees a change to the type of what it imports" $
        let files = M.fromList [("input.hnd", "import \"./b.hnd\" (four)\nlet main = four 2 + 1\n"), ("b.hnd", "import \"./lib.hnd\" (twice)\nexport let four x = twice (twice x)\n"), ("lib.hnd", library)]
            input = Input "input.hnd" files
            (_, kept, _) = runKept emptyKept input
            edited = input {inputFiles = M.insert "lib.hnd" "export let twice x = \"no\"\n" files}
            (outcome, _, _) = runKept kept edited
         in assertBool "fails" (failedToCheck outcome),
      testCase "a kept library sees a change to the type of what it passes on" $
        let files =
              M.fromList
                [ ("input.hnd", "import \"./c.hnd\" (four)\nlet main = four 2\n"),
                  ("c.hnd", "import \"./b.hnd\" (twice)\nexport let four x = twice x + 1\n"),
                  ("b.hnd", "export import \"./lib.hnd\" (twice)\n"),
                  ("lib.hnd", library)
                ]
            input = Input "input.hnd" files
            (_, kept, _) = runKept emptyKept input
            edited = input {inputFiles = M.insert "lib.hnd" "export let twice x = \"no\"\n" files}
            (outcome, _, _) = runKept kept edited
         in assertBool "c.hnd fails to check" (failedToLink outcome),
      testCase "a kept library gives the answer of its new body" $
        let files = M.fromList [("input.hnd", "import \"./b.hnd\" (four)\nlet main = four 2\n"), ("b.hnd", "import \"./lib.hnd\" (twice)\nexport let four x = twice (twice x)\n"), ("lib.hnd", library)]
            input = Input "input.hnd" files
            (first, kept, _) = runKept emptyKept input
            edited = input {inputFiles = M.insert "lib.hnd" "export let twice x = x * 3\n" files}
            (second, _, again) = runKept kept edited
         in do
              assertEqual "before" (Just "8") (answerOf first)
              assertEqual "after" (Just "18") (answerOf second)
              assertEqual "checked" (Just 1) (cacheMisses <$> again),
      testCase "a property's key follows what it reaches" $
        assertBool "key" (testKeys rare /= testKeys (T.replace "1000000000" "999" rare))
    ]
  where
    key = buildKey "compiler" "wasi" . linked

program :: Text
program = "let double x = x * 2\nlet main = double 4\n"

-- | Two tests, each of which reaches one binding.
tested :: Text
tested =
  "let double x = x * 2\n"
    <> "let next x = x + 1\n"
    <> "test \"double\" = perform equal { title: \"four\", got: double 2, want: 4 }\n"
    <> "test \"next\" = perform equal { title: \"one\", got: next 0, want: 1 }\n"
    <> "let main = 1\n"

-- | A file that imports another, and has bindings of its own.
importer :: Text
importer =
  "import \"./lib.hnd\" (twice)\n"
    <> "let four = twice 2\n"
    <> "let eight = twice four\n"
    <> "let main = eight\n"

library :: Text
library = "export let twice x = x * 2\n"

-- | A property that fails only for a big number.
rare :: Text
rare = "property \"under a billion\" a: Int -> Unit = perform check { title: \"small\", ok: a < 1000000000 }\nlet main = 1\n"

failedToCheck :: Outcome -> Bool
failedToCheck = \case
  Failed (TypeFailed _) -> True
  _ -> False

-- | A library that would not check fails the link, before the program
-- runs. One kept from before it changed would check, and the program would
-- fail when it ran instead.
failedToLink :: Outcome -> Bool
failedToLink = \case
  Failed (LoadFailed _) -> True
  _ -> False

answerOf :: Outcome -> Maybe String
answerOf = \case
  Succeeded _ answer -> Just answer
  Failed _ -> Nothing

passedRun :: TestRun -> Bool
passedRun run = all (\c -> case checkVerdict c of Pass -> True; Fail _ -> False) (runChecks run)

testKeys :: Text -> [UnitHash]
testKeys source =
  map (resultKey "compiler") (either (error . show) id (prepareTests emptyTypeCache (linked source)))

-- | A program whose effect comes from a file at path.
effectFrom :: FilePath -> Program Span
effectFrom path =
  either (error . show) id $
    link
      ( M.fromList
          [ ("input.hnd", "import \"" <> T.pack path <> "\" (io)\nlet main = (perform say \"hi\"; 0)\n"),
            (drop 2 path, "export effect io { say: String -> Unit }\n")
          ]
      )
      "input.hnd"

linked :: Text -> Program Span
linked source = either (error . show) id (link (M.singleton "input.hnd" source) "input.hnd")
