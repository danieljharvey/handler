{-# LANGUAGE OverloadedStrings #-}

-- | Tests for the Core modules that a case file cannot show.
--
-- Whether Core evaluates a program the same way the reference machine does
-- is checked by every case, in "GoldenSpec". What is left is the
-- free-variable set, which no program can print.
module CoreSpec (freeVarTests) where

import Compiler.Core.Free (freeVars, freeVarsOfLambda, freeVarsOfRecursive)
import Compiler.Core.Lower (lowerProgram)
import Compiler.Core.Types
import Compiler.Typecheck (typecheckTyped)
import Data.List (sort)
import Data.Set qualified as S
import Data.Text (Text)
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
        capturedBy "let y = 1; let rec f x = f y; f" @?= ["y"]
    ]

-- | The free names of the whole program.
freeIn :: Text -> [String]
freeIn = hints freeVars

-- | The names the first function in the program has to capture.
capturedBy :: Text -> [String]
capturedBy = hints (\core -> maybe mempty id (captured core))

captured :: Core a -> Maybe (S.Set Name)
captured (Core _ body) = case body of
  CLam param lambdaBody -> Just (freeVarsOfLambda param lambdaBody)
  CLetRec self param lambdaBody letBody ->
    Just (freeVarsOfRecursive self param lambdaBody) `orElse` captured letBody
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
