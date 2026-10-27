{-# LANGUAGE OverloadedStrings #-}

-- | Units, and that their hashes only change when they should.
--
-- A hash that changes when nothing it stands for did is a cache that never
-- hits, and nothing else would notice. So two properties run over every case
-- file: moving the whole program down the file changes no hash, and adding
-- an unrelated unit at the head of the block changes none of the others.
module UnitSpec (unitTests) where

import Compiler.Types (Effect (..), Expr (..), Identifier (..), Program (..), Span (..))
import Compiler.Unit
import Data.ByteString qualified as BS
import Data.List (sort, (\\))
import Data.Map qualified as M
import Data.Maybe (catMaybes)
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding qualified as TE
import Parser (parseProgram)
import System.Directory (doesFileExist, listDirectory)
import System.FilePath ((</>))
import Test.Tasty
import Test.Tasty.HUnit

unitTests :: IO TestTree
unitTests = do
  corpus <- traverse group ["passing", "failing"]
  pure (testGroup "Units" (examples : corpus))

-------------------------------------------------------------------------------
-- every case file
-------------------------------------------------------------------------------

group :: FilePath -> IO TestTree
group name = do
  let dir = "test" </> "cases" </> name
  entries <- sort <$> listDirectory dir
  cases <- traverse (one dir) entries
  pure (testGroup name (catMaybes cases))

one :: FilePath -> FilePath -> IO (Maybe TestTree)
one dir caseName = do
  let path = dir </> caseName </> "input.hnd"
  hasInput <- doesFileExist path
  if not hasInput
    then pure Nothing
    else do
      source <- TE.decodeUtf8 <$> BS.readFile path
      pure $ case parseProgram source of
        -- A case that does not parse has no units.
        Left _ -> Nothing
        Right program ->
          Just $
            testGroup
              caseName
              [ testCase "moved down the file" (moved source program),
                testCase "an unrelated unit added" (added source program)
              ]

moved :: Text -> Program Span -> Assertion
moved source program =
  assertEqual
    "a hash changed when only the spans did"
    (hashesOf program)
    (hashesOf (parsed ("\n\n-- above everything\n" <> source)))

-- | The new unit goes where the block starts, so it is the first value unit
-- and every unit after it moves one place along.
added :: Text -> Program Span -> Assertion
added source program = do
  let bytes = TE.encodeUtf8 source
      at = spanStart (exprAnn (pBody program))
      (before, after) = BS.splitAt at bytes
      edited =
        TE.decodeUtf8 (before <> "let unrelated_to_this_test u = u;\n" <> after)
      (oldUnits, oldEntry) = hashesOf program
      (newUnits, newEntry) = hashesOf (parsed edited)
  assertEqual "the entry point's hash changed" oldEntry newEntry
  assertEqual "one more unit" (length oldUnits + 1) (length newUnits)
  assertEqual "another unit's hash changed" [] (oldUnits \\ newUnits)

-------------------------------------------------------------------------------
-- written for this
-------------------------------------------------------------------------------

examples :: TestTree
examples =
  testGroup
    "Examples"
    [ testCase "an edit changes the unit and what names it, and nothing else" $ do
        let program body =
              "let double x = "
                <> body
                <> ";\nlet quad x = double (double x);\nlet other x = x;\nquad 1"
            (before, entryBefore) = hashesOf (parsed (program "x * 2"))
            (after, entryAfter) = hashesOf (parsed (program "x + x"))
        assertEqual "units" 3 (length before)
        assertBool "double" (before !! 0 /= after !! 0)
        assertBool "quad names double" (before !! 1 /= after !! 1)
        assertEqual "other names nothing that changed" (before !! 2) (after !! 2)
        assertBool "the entry point names quad" (entryBefore /= entryAfter),
      testCase "a name reaches the binding in scope where it is used" $ do
        let program second =
              "let f x = 1;\nlet g x = f x;\nlet f x = " <> second <> ";\ng 0"
            (before, _) = hashesOf (parsed (program "2"))
            (after, _) = hashesOf (parsed (program "3"))
        assertEqual "g names the first f" (before !! 1) (after !! 1),
      testCase "types that mention each other are one unit" $ do
        let units =
              unitList . splitUnits . parsed $
                "type tree = < Leaf, Node: forest >\n"
                  <> "type forest = < Empty, More: { first: tree, rest: forest } >\n"
                  <> "type alone = { x: int }\n"
                  <> "1"
        assertEqual
          "two units"
          [2, 1]
          [length decls | Unit (UnitTypes decls) _ <- units],
      testCase "a statement that runs something ends the units" $ do
        let units =
              splitUnits . parsed $
                "effect writer { print: int -> unit }\n"
                  <> "let a = 1 + 2;\n"
                  <> "perform print a;\n"
                  <> "let b x = x;\n"
                  <> "b 1"
        assertEqual
          "the effect and a"
          [[RefEffect (Effect "writer")], [RefValue (Identifier "a")]]
          (map (unitDefines . unitBody) (unitList units)),
      testCase "a name a clause binds is not a use" $ do
        let units =
              unitList . splitUnits . parsed $
                "effect ask { ask: unit -> int }\n"
                  <> "let k = 1;\n"
                  <> "let h u = handle perform ask () with ask { ask x k -> k 2 };\n"
                  <> "h ()"
        assertEqual
          "h names ask and not k"
          [RefEffect (Effect "ask")]
          (concatMap (M.keys . unitUses) (drop 2 units))
    ]

parsed :: Text -> Program Span
parsed source = case parseProgram source of
  Left err -> error ("does not parse: " <> show err <> "\n" <> T.unpack source)
  Right program -> program

hashesOf :: Program a -> ([UnitHash], UnitHash)
hashesOf = unitHashes . splitUnits
