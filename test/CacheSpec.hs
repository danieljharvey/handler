{-# LANGUAGE OverloadedStrings #-}

-- | The build cache: what its key notices, and that a result comes back.
module CacheSpec (cacheTests) where

import Compiler.Cache (buildKey, cached, openCache)
import Compiler.Load (link)
import Compiler.Test (prepareTests, resultKey, runTestCached)
import Compiler.Typecheck (emptyTypeCache)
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
          assertEqual "found" [False, True] failing
    ]
  where
    key = buildKey "compiler" "wasi" . linked

program :: Text
program = "let double x = x * 2;\ndouble 4\n"

-- | Two tests, each of which reaches one binding.
tested :: Text
tested =
  "let double x = x * 2;\n"
    <> "let next x = x + 1;\n"
    <> "test \"double\" = perform equal { title: \"four\", got: double 2, want: 4 };\n"
    <> "test \"next\" = perform equal { title: \"one\", got: next 0, want: 1 };\n"
    <> "1\n"

testKeys :: Text -> [UnitHash]
testKeys source =
  map (resultKey "compiler") (either (error . show) id (prepareTests emptyTypeCache (linked source)))

linked :: Text -> Program Span
linked source = either (error . show) id (link (M.singleton "input.hnd" source) "input.hnd")
