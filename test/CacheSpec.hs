{-# LANGUAGE OverloadedStrings #-}

-- | The build cache: what its key notices, and that a result comes back.
module CacheSpec (cacheTests) where

import Compiler.Cache (buildKey, cached, openCache)
import Compiler.Load (link)
import Compiler.Types (Program, Span)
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
          readIORef made >>= assertEqual "made" 1
    ]
  where
    key = buildKey "compiler" "wasi" . linked

program :: Text
program = "let double x = x * 2;\ndouble 4\n"

linked :: Text -> Program Span
linked source = either (error . show) id (link (M.singleton "input.hnd" source) "input.hnd")
