{-# LANGUAGE OverloadedStrings #-}

-- | Every error in a file, the way an editor gets them. See
-- "Compiler.Diagnose".
module DiagnoseSpec (diagnoseTests) where

import Compiler.Diagnose (Diagnostic (..), diagnose)
import Compiler.Typecheck (emptyTypeCache)
import Compiler.Types (renderPositionIn)
import Data.List (isInfixOf)
import Data.Map qualified as M
import Data.Text (Text)
import Test.Tasty
import Test.Tasty.HUnit

diagnoseTests :: TestTree
diagnoseTests =
  testGroup
    "Every error in a file"
    [ testCase "three syntax errors are three errors" $ do
        let found = places threeBroken
        assertEqual "where" ["input.hnd:3:1", "input.hnd:5:20", "input.hnd:7:16"] (map fst found),
      testCase "a skipped binding's uses say nothing" $ do
        let found = places threeBroken
        assertBool "no use of a skipped name is reported" (not (any (("not in scope" `isInfixOf`) . snd) found)),
      testCase "every unit's type error, not only the first" $ do
        let found = places typeErrors
        assertEqual "where" ["input.hnd:1:17", "input.hnd:3:18", "input.hnd:7:42"] (map fst found),
      testCase "a use of a unit that failed says nothing" $ do
        let found = places typeErrors
        assertEqual "three, and none for uses_wrong" 3 (length found),
      testCase "a file with nothing wrong has nothing to say" $
        assertEqual "none" [] (places "let double x = x * 2;\ndouble 4\n")
    ]

-- | Each error as the CLI's --check writes its place, with its message.
places :: Text -> [(String, String)]
places source =
  [ (renderPositionIn "input.hnd" source at, message)
  | Diagnostic at message <- fst (diagnose emptyTypeCache (M.singleton "input.hnd" source) "input.hnd")
  ]

-- | A missing ;, an operator with nothing after it, and a let with no =.
-- Each of the three bindings after them uses one that was skipped.
threeBroken :: Text
threeBroken =
  "let double x = x * 2\n"
    <> "\n"
    <> "let triple x = x * 3;\n"
    <> "\n"
    <> "let broken y = (y +;\n"
    <> "\n"
    <> "let missing z z;\n"
    <> "\n"
    <> "let a = double 1;\n"
    <> "let b = broken 2;\n"
    <> "let c = missing 3;\n"
    <> "triple 1\n"

-- | Three bindings of the wrong type, and one that uses the first of them.
typeErrors :: Text
typeErrors =
  "let wrong = 1 + true;\n"
    <> "\n"
    <> "let also_wrong = \"a\" + 1;\n"
    <> "\n"
    <> "let uses_wrong = wrong + 1;\n"
    <> "\n"
    <> "test \"a check of an int\" = perform check { title: \"t\", ok: 1 };\n"
    <> "0\n"
