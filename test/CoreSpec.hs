{-# LANGUAGE OverloadedStrings #-}

-- | Tests for the Core modules that a case file cannot show.
--
-- Whether Core evaluates a program the same way the reference machine does
-- is checked by every case, in "GoldenSpec". What is left is the
-- free-variable set, which no program can print, and how much code the
-- simplifier leaves, which no program's answer shows.
module CoreSpec (freeVarTests, joinPointTests) where

import Compiler.Core.Free (freeVars, freeVarsOfGroup, freeVarsOfLambda)
import Compiler.Core.Lower (lowerProgram)
import Compiler.Core.Simplify (simplify)
import Compiler.Core.Types
import Compiler.Typecheck (typecheckTyped)
import Data.List (sort)
import Data.Set qualified as S
import Data.Text (Text)
import Data.Text qualified as T
import Parser (parseProgram)
import Test.Tasty
import Test.Tasty.HUnit

-------------------------------------------------------------------------------
-- free variables
-------------------------------------------------------------------------------

-- | Phase 4 turns a lambda into @MkClosure code_id [free vars]@, so the set
-- has to be right before that pass is written.
freeVarTests :: TestTree
freeVarTests =
  testGroup
    "Free variables"
    [ testCase "A closed term has none" $
        freeIn "(\\x -> x) 1" @?= [],
      testCase "A lambda does not capture its own parameter" $
        capturedBy "\\x -> x" @?= [],
      testCase "A lambda captures what it uses from outside" $
        capturedBy "let y = 1; \\x -> y" @?= ["y"],
      testCase "A let binder is not free in its own body" $
        freeIn "let a = 1; a" @?= [],
      testCase "A recursive function does not capture its own name" $
        capturedBy "let rec f x = f x; f" @?= [],
      testCase "A recursive function still captures the rest" $
        capturedBy "let y = 1; let rec f x = f y; f" @?= ["y"],
      testCase "A group captures neither of its own names" $
        capturedBy "let rec even n = odd n and odd n = even n; even" @?= [],
      testCase "A group captures what both bodies need" $
        capturedBy "let y = 1; let rec even n = odd y and odd n = even n; even"
          @?= ["y"]
    ]

-------------------------------------------------------------------------------
-- join points
-------------------------------------------------------------------------------

-- | A match on a branch goes into each way out of the branch. Its arms are
-- shared, not copied into each one.
joinPointTests :: TestTree
joinPointTests =
  testGroup
    "Join points"
    [ testCase "A match pushed into three ways out keeps one copy of its arm" $
        copiesOf "reported: " (failing <> "\\n -> match check n with { Ok v -> \"fine\", Err why -> \"reported: \" ++ why ++ \" (\" ++ why ++ \")\" }")
          @?= Right 1,
      testCase "A copy of a function that holds a join point keeps one copy of the arm" $
        copiesOf "reported: " (failing <> "let report n = match check n with { Ok v -> \"fine\", Err why -> \"reported: \" ++ why ++ \" (\" ++ why ++ \")\" };\n\\m -> report m")
          @?= Right 1
    ]
  where
    failing =
      "let check n = if n == 0 then Err \"zero\" else if n == 1 then Err \"one\" else if n == 2 then Err \"two\" else Ok n;\n"

-- | How many times the simplified program holds the string literal.
copiesOf :: Text -> Text -> Either String Int
copiesOf literal source = case parseProgram source of
  Left err -> Left ("parse error: " <> show err)
  Right parsed -> case typecheckTyped parsed of
    Left err -> Left ("type error: " <> show err)
    Right (program, _, _) -> case lowerProgram program of
      Left err -> Left ("lowering error: " <> show err)
      Right core -> Right (T.count literal (T.pack (show (cpBody (simplify core)))))

-- | The free names of the whole program.
freeIn :: Text -> [String]
freeIn = hints freeVars

-- | The names the first function in the program has to capture.
capturedBy :: Text -> [String]
capturedBy = hints (\core -> maybe mempty id (captured core))

captured :: Core a -> Maybe (S.Set Name)
captured (Core _ body) = case body of
  CLam params lambdaBody -> Just (freeVarsOfLambda params lambdaBody)
  -- The instances every program has come first, and are not the program's.
  CLetRec group letBody | any (\(name, _, _) -> '@' `elem` nameHint name) group -> captured letBody
  CLet name _ letBody | '@' `elem` nameHint name -> captured letBody
  CLetRec group letBody -> Just (freeVarsOfGroup group) `orElse` captured letBody
  CLet _ bound letBody -> captured bound `orElse` captured letBody
  CIf _ this that -> captured this `orElse` captured that
  CHandle handleBody _ -> captured handleBody
  _ -> Nothing
  where
    orElse (Just a) _ = Just a
    orElse Nothing b = b

hints :: (Core Ann -> S.Set Name) -> Text -> [String]
hints f source = case parseProgram source of
  Left err -> ["parse error: " <> show err]
  Right parsed -> case typecheckTyped parsed of
    Left err -> ["type error: " <> show err]
    Right (program, _, _) -> case lowerProgram program of
      Left err -> ["lowering error: " <> show err]
      Right core -> sort (map nameHint (S.toList (f (cpBody core))))
