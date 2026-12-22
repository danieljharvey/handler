{-# LANGUAGE OverloadedStrings #-}

-- | Tests for the Core modules that a case file cannot show.
--
-- Whether Core evaluates a program the same way the reference machine does
-- is checked by every case, in "GoldenSpec". What is left is the
-- free-variable set, which no program can print, and how much code the
-- simplifier leaves, which no program's answer shows.
module CoreSpec (freeVarTests, joinPointTests, deadBranchTests) where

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
        freeIn "let main = (\\x -> x) 1" @?= [],
      testCase "A lambda does not capture its own parameter" $
        capturedBy "let main = \\x -> x" @?= [],
      testCase "A lambda captures what it uses from outside" $
        capturedBy "let y = 1\nlet main = \\x -> y" @?= ["y"],
      testCase "A let binder is not free in its own body" $
        freeIn "let a = 1\nlet main = a" @?= [],
      testCase "A recursive function does not capture its own name" $
        capturedBy "let rec f x = f x\nlet main = f" @?= [],
      testCase "A recursive function still captures the rest" $
        capturedBy "let y = 1\nlet rec f x = f y\nlet main = f" @?= ["y"],
      testCase "A group captures neither of its own names" $
        capturedBy "let rec even n = odd n and odd n = even n\nlet main = even" @?= [],
      testCase "A group captures what both bodies need" $
        capturedBy "let y = 1\nlet rec even n = odd y and odd n = even n\nlet main = even"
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
        copiesOf "reported: " (failing <> "let main = \\n -> match check n with { Ok v -> \"fine\", Err why -> \"reported: \" ++ why ++ \" (\" ++ why ++ \")\" }")
          @?= Right 1,
      testCase "A copy of a function that holds a join point keeps one copy of the arm" $
        copiesOf "reported: " (failing <> "let report n = match check n with { Ok v -> \"fine\", Err why -> \"reported: \" ++ why ++ \" (\" ++ why ++ \")\" }\nlet main = \\m -> report m")
          @?= Right 1
    ]
  where
    failing =
      "let check n = if n == 0 then Err \"zero\" else if n == 1 then Err \"one\" else if n == 2 then Err \"two\" else Ok n\n"

-------------------------------------------------------------------------------
-- dead branches
-------------------------------------------------------------------------------

-- | A setting compared with a case picks its branch at compile time, so the
-- other branch, and the function only it calls, is gone.
deadBranchTests :: TestTree
deadBranchTests =
  testGroup
    "Dead branches"
    [ testCase "== on a known case drops the other branch" $
        both "if mode == Mobile then mobile n else desktop n" @?= Right (1, 0),
      testCase "!= on a known case drops the other branch" $
        both "if mode != Mobile then desktop n else mobile n" @?= Right (1, 0),
      testCase "A match on a known case drops the other arm" $
        both "match mode with { Mobile -> mobile n, Desktop -> desktop n, Sized s -> desktop n, Phone p -> desktop n }" @?= Right (1, 0),
      testCase "A case with a known payload compares by the payload" $
        both "if Sized { width: 3 } == Sized { width: 3 } then mobile n else desktop n" @?= Right (1, 0),
      testCase "A nested pattern on a known case drops the other arms" $
        both "match phone with { Phone IOS -> mobile n, Phone Android -> desktop n, Mobile -> desktop n, Desktop -> desktop n, Sized s -> desktop n }" @?= Right (1, 0),
      testCase "== on a known nested case drops the other branch" $
        both "if phone == Phone IOS then mobile n else desktop n" @?= Right (1, 0),
      testCase "== on a different nested case drops the first branch" $
        both "if phone == Phone Android then desktop n else mobile n" @?= Right (1, 0),
      testCase "A setting not known at compile time keeps both branches" $
        copiesIn "let main = \\m -> if m == Mobile then mobile \"x\" else desktop \"x\"" @?= Right (1, 1)
    ]
  where
    both chosen = copiesIn ("let main = \\n -> " <> chosen)
    copiesIn rest = do
      let source = settings <> rest
      (,) <$> copiesOf "MOBILE" source <*> copiesOf "DESKTOP" source
    -- Each function is too big to copy into its one call, so it is only gone
    -- when nothing calls it.
    settings =
      T.unlines
        [ "type Os = < IOS, Android >",
          "type Mode = < Mobile, Desktop, Sized: { width: Int }, Phone: Os >",
          "let mobile = \\u -> \"MOBILE\" ++ u ++ u ++ u ++ u ++ u ++ u ++ u ++ u ++ u ++ u",
          "let desktop = \\u -> \"DESKTOP\" ++ u ++ u ++ u ++ u ++ u ++ u ++ u ++ u ++ u ++ u",
          "let mode: Mode = Mobile",
          "let phone: Mode = Phone IOS"
        ]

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
