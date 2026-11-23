{-# LANGUAGE OverloadedStrings #-}

-- | Every error in a file, the way an editor gets them. See
-- "Compiler.Diagnose".
module DiagnoseSpec (diagnoseTests) where

import Compiler.Diagnose (Diagnostic (..), analyse, diagnose, typeAt)
import Compiler.Typecheck (emptyTypeCache)
import Compiler.Types (renderPositionIn)
import Data.List (isInfixOf)
import Data.Map qualified as M
import Data.Text (Text)
import Data.Text qualified as T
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
        assertEqual "none" [] (places "let double x = x * 2;\ndouble 4\n"),
      testCase "the type of what is under the cursor" $ do
        let at prefix = typeIn hovered (fst (T.breakOn prefix hovered) <> prefix)
        assertEqual "a binding's name, with no effect row" (Just "double: Int -> Int") (at "let dou")
        assertEqual "a use of a parameter" (Just "Int") (at "let double x = x")
        assertEqual "a string" (Just "String") (at "let greet name = \"hel")
        assertEqual "a generic binding" (Just "first: a -> b -> a") (at "let fir")
        assertEqual "a perform, not the lambda round it" (Just "Unit") (at "let say s = perf")
        assertEqual "an effect it performs is kept" (Just "say: String -{console}-> Unit") (at "let sa"),
      testCase "a type declaration, and a parameter in the head of a binding" $ do
        let source =
              "type Colour = < Red, Green >\n\n"
                <> "let name c = match c with { Red -> \"red\", Green -> \"green\" };\n\n"
                <> "let rec count n acc = if n == 0 then acc else count (n - 1) (acc + 1);\n\n"
                <> "0\n"
            at prefix = typeIn source (fst (T.breakOn prefix source) <> prefix)
        assertEqual "the type's name" (Just "type Colour = < Red, Green >") (at "type C")
        assertEqual "the binding's name" (Just "name: Colour -> String") (at "let na")
        assertEqual "its parameter" (Just "Colour") (at "let name c")
        assertEqual "a recursive binding's second parameter" (Just "Int") (at "let rec count n ac")
        assertEqual "its first" (Just "Int") (at "let rec count n"),
      testCase "a case in an arm, and a type's name in a signature or a declaration" $ do
        let source =
              "type Colour = < Red, Green >\n\n"
                <> "type Box = < Full: Int, Empty >\n\n"
                <> "type Wrap<a> = < Wrap: a >\n\n"
                <> "type Pair = { left: Colour, right: Colour }\n\n"
                <> "let name c: Colour -> String = match c with { Red -> \"red\", Green -> \"green\" };\n\n"
                <> "let full = Full 3;\n\n"
                <> "0\n"
            at prefix = typeIn source (fst (T.breakOn prefix source) <> prefix)
        assertEqual "a case in an arm" (Just "Red: Colour") (at "{ Re")
        assertEqual "a case with a payload" (Just "Full: Int -> Box") (at "= Fu")
        assertEqual "a generic case" (Just "Wrap: a -> Wrap<a>") (at "< Wra")
        assertEqual "a type in a signature" (Just "type Colour = < Red, Green >") (at "c: Colo")
        assertEqual "a type inside another declaration" (Just "type Colour = < Red, Green >") (at "left: Colo")
        assertEqual "the declared name itself" (Just "type Pair = { left: Colour, right: Colour }") (at "type Pa"),
      testCase "a binding with a constraint, and a use of it" $ do
        let source =
              "class Describe a { describe: a -> String }\n\n"
                <> "instance Describe Bool { describe b = \"yes\" }\n\n"
                <> "let say x = describe x;\n\n"
                <> "let twice b = say b ++ say b;\n\n"
                <> "say true\n"
            at prefix = typeIn source (fst (T.breakOn prefix source) <> prefix)
        assertEqual "the binding's name says what it needs" (Just "say: a -> String where Describe a") (at "let sa")
        assertEqual "a use, with no dictionary in sight" (Just "Bool -> String") (at "\nsa")
        assertEqual "a method, with none either" (Just "a -> String") (at "= describ"),
      testCase "a type next to an error, and none for what did not check" $ do
        let at = typeIn ("let broken = 1 + true;\n" <> "let fine = 2;\n" <> "0\n")
        assertEqual "the binding that checked" (Just "fine: Int") (at "let broken = 1 + true;\nlet fi")
        assertEqual "the one that did not" Nothing (at "let bro")
    ]

-- | The type at the end of a prefix of the source: the cursor goes where
-- the prefix stops.
typeIn :: Text -> Text -> Maybe String
typeIn source prefix =
  typeAt (fst (analyse emptyTypeCache (M.singleton "input.hnd" source) "input.hnd")) (T.length prefix)

hovered :: Text
hovered =
  "effect console { print: String -> Unit }\n"
    <> "let double x = x * 2;\n"
    <> "let greet name = \"hello \" ++ name;\n"
    <> "let first a b = a;\n"
    <> "let say s = perform print s;\n"
    <> "0\n"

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
