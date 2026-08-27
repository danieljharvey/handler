{-# LANGUAGE OverloadedStrings #-}

module TestMain (main) where

import Compiler
  ( Clause (..),
    Effect (..),
    EffectDecl (..),
    Env (..),
    Expr (..),
    Handler (..),
    Identifier (..),
    Lit (..),
    OpSig (..),
    Operation (..),
    Program (..),
    State (..),
    Step (..),
    Ty (..),
    Value (..),
    steps,
    stepsPrintWriter,
  )
import Data.Text (Text)
import Data.Text qualified as T
import Parser (parseExpr, parseProgram)
import Test.Tasty
import Test.Tasty.HUnit

main :: IO ()
main = defaultMain tests

tests :: TestTree
tests =
  testGroup
    "Tests"
    [ parserTests,
      declarationTests,
      resolveTests,
      evalTests,
      deepHandlerTests,
      returnClauseTests
    ]

-- | Declarations that the evaluation tests share. Keeping each effect small
-- means a handler needs one clause. See 'consoleDecl' for the group case.
decls :: Text
decls =
  "effect reader { read : unit -> int } \
  \effect writer { print : int -> unit } "

-- | An effect with more than one operation. A handler must cover both.
consoleDecl :: Text
consoleDecl =
  "effect console { print_int : int -> unit; read_int : unit -> int } "

-- | Check that the input parses to the expected expression.
parsesTo :: Text -> Expr -> Assertion
parsesTo input expected = parseExpr input @?= Right expected

-- | Parse with the shared declarations in front.
parsesWithDeclsTo :: Text -> Expr -> Assertion
parsesWithDeclsTo input = parsesTo (decls <> input)

-- | Evaluate the input, then compare it with the expected value.
evaluatesToValue :: Text -> Value -> Assertion
evaluatesToValue input expectedValue =
  evaluatesToStep input (Done expectedValue)

-- | Evaluate the input, then compare it with the expected step.
evaluatesToStep :: Text -> Step -> Assertion
evaluatesToStep input expectedStep = do
  inputExpr <- parseOrFail (decls <> input)
  let state = Eval inputExpr (Env mempty) []
  steps state @?= expectedStep

evaluatesToStepPrinter :: Text -> [String] -> Step -> Assertion
evaluatesToStepPrinter input expectedPrint expectedStep = do
  inputExpr <- parseOrFail (decls <> input)
  let state = Eval inputExpr (Env mempty) []
  stepsPrintWriter state @?= (expectedPrint, expectedStep)

parseOrFail :: Text -> IO Expr
parseOrFail input =
  case parseExpr input of
    Left err -> assertFailure ("could not parse " <> T.unpack input <> "\n" <> err)
    Right expr -> pure expr

isLeft :: Either a b -> Bool
isLeft = either (const True) (const False)

parserTests :: TestTree
parserTests =
  testGroup
    "Parser"
    [ testCase "Int literal" $
        "10" `parsesTo` Lit (LInt 10),
      testCase "Unit literal" $
        "()" `parsesTo` Lit LUnit,
      testCase "Variable" $
        "x" `parsesTo` Var (Identifier "x"),
      testCase "Lambda" $
        "\\x -> x" `parsesTo` Lambda (Identifier "x") (Var (Identifier "x")),
      testCase "Application" $
        "(\\x -> x) 10"
          `parsesTo` App (Lambda (Identifier "x") (Var (Identifier "x"))) (Lit (LInt 10)),
      testCase "Application goes to the left" $
        "f 1 2"
          `parsesTo` App (App (Var (Identifier "f")) (Lit (LInt 1))) (Lit (LInt 2)),
      testCase "Let" $
        "let x = 1 in x"
          `parsesTo` Let (Identifier "x") (Lit (LInt 1)) (Var (Identifier "x")),
      testCase "Perform names an operation and resolves its effect" $
        "perform read ()"
          `parsesWithDeclsTo` Perform (Effect "reader") (Operation "read") (Lit LUnit),
      testCase "Handle" $
        "handle perform read () with reader { read x k -> k 42 }"
          `parsesWithDeclsTo` Handle
            (Perform (Effect "reader") (Operation "read") (Lit LUnit))
            Handler
              { hEffect = Effect "reader",
                hReturn = Nothing,
                hClauses =
                  [ Clause
                      { cOperation = Operation "read",
                        cParam = Identifier "x",
                        cContinuation = Identifier "k",
                        cBody = App (Var (Identifier "k")) (Lit (LInt 42))
                      }
                  ]
              },
      testCase "A handler takes a return clause" $
        "handle 1 with reader { return r -> r; read x k -> k 42 }"
          `parsesWithDeclsTo` Handle
            (Lit (LInt 1))
            Handler
              { hEffect = Effect "reader",
                hReturn = Just (Identifier "r", Var (Identifier "r")),
                hClauses =
                  [ Clause
                      { cOperation = Operation "read",
                        cParam = Identifier "x",
                        cContinuation = Identifier "k",
                        cBody = App (Var (Identifier "k")) (Lit (LInt 42))
                      }
                  ]
              },
      testCase "Clauses need a separator" $
        assertBool "two clauses with no semicolon must fail" $
          isLeft
            ( parseExpr
                ( consoleDecl
                    <> "handle 1 with console { print_int i k -> k () read_int u k -> k 1 }"
                )
            ),
      testCase "A comment is not code" $
        "1 -- this is ignored" `parsesTo` Lit (LInt 1),
      testCase "A keyword is not a name" $
        assertBool "let alone must fail" (isLeft (parseExpr "let"))
    ]

declarationTests :: TestTree
declarationTests =
  testGroup
    "Declarations"
    [ testCase "An effect declares a group of operations" $
        fmap pDecls (parseProgram (consoleDecl <> "1"))
          @?= Right
            [ EffectDecl
                { edName = Effect "console",
                  edOps =
                    [ OpSig
                        { opName = Operation "print_int",
                          opParam = TInt,
                          opResult = TUnit
                        },
                      OpSig
                        { opName = Operation "read_int",
                          opParam = TUnit,
                          opResult = TInt
                        }
                    ]
                }
            ],
      testCase "A signature takes a type variable" $
        fmap
          (map opResult . edOps . head . pDecls)
          (parseProgram "effect abort { fail : unit -> a } 1")
          @?= Right [TVar "a"],
      testCase "A signature arrow goes to the right" $
        fmap
          (map opResult . edOps . head . pDecls)
          (parseProgram "effect f { g : int -> int -> unit } 1")
          @?= Right [TFun TInt TUnit],
      testCase "A trailing semicolon is allowed" $
        assertBool "trailing ; must parse" $
          not (isLeft (parseProgram "effect reader { read : unit -> int; } 1"))
    ]

resolveTests :: TestTree
resolveTests =
  testGroup
    "Resolve"
    [ testCase "An undeclared operation is rejected" $
        assertBool "unknown operation must fail" $
          isLeft (parseExpr "perform nope ()"),
      testCase "An undeclared effect is rejected" $
        assertBool "unknown effect must fail" $
          isLeft (parseExpr (decls <> "handle 1 with nope { read x k -> k 1 }")),
      testCase "A handler must cover every operation" $
        assertBool "missing clause must fail" $
          isLeft
            ( parseExpr
                (consoleDecl <> "handle 1 with console { print_int i k -> k () }")
            ),
      testCase "A handler must not add an operation" $
        assertBool "extra clause must fail" $
          isLeft
            ( parseExpr
                (decls <> "handle 1 with reader { read x k -> k 1; print i k -> k () }")
            ),
      testCase "An operation name is unique across effects" $
        assertBool "duplicate operation must fail" $
          isLeft
            ( parseExpr
                "effect a { dup : unit -> int } effect b { dup : unit -> int } 1"
            ),
      testCase "An effect name is unique" $
        assertBool "duplicate effect must fail" $
          isLeft
            ( parseExpr
                "effect a { one : unit -> int } effect a { two : unit -> int } 1"
            ),
      testCase "A handler covering two operations is accepted" $
        assertBool "full clause set must parse" $
          not
            ( isLeft
                ( parseExpr
                    ( consoleDecl
                        <> "handle 1 with console { print_int i k -> k (); read_int u k -> k 1 }"
                    )
                )
            )
    ]

evalTests :: TestTree
evalTests =
  testGroup
    "Eval"
    [ testCase "Literals do nothing" $
        "10" `evaluatesToValue` VLit (LInt 10),
      testCase "Run a function" $
        "(\\x -> x) 10" `evaluatesToValue` VLit (LInt 10),
      testCase "Use a let" $
        "let a = 10 in 10" `evaluatesToValue` VLit (LInt 10),
      testCase "Use a handle" $
        "handle perform read () with reader { read x k -> k 42 }"
          `evaluatesToValue` VLit (LInt 42),
      testCase "print is blocked" $
        "perform print 42"
          `evaluatesToStep` Blocked (Effect "writer") (Operation "print") (VLit (LInt 42)) [],
      testCase "print is supplied by a higher power" $
        evaluatesToStepPrinter "perform print 42" ["42"] $
          Done (VLit LUnit)
    ]

-- | Handlers are deep. A resume reinstalls the handler, so one handler serves
-- every perform in the body.
deepHandlerTests :: TestTree
deepHandlerTests =
  testGroup
    "Deep handlers"
    [ testCase "Two performs in a row reach the same handler" $
        "handle (let a = perform read () in let b = perform read () in b) \
        \with reader { read x k -> k 42 }"
          `evaluatesToValue` VLit (LInt 42),
      testCase "A resume reinstalls the handler, not the one around it" $
        evaluatesToStepPrinter
          "handle (let a = perform read () in let b = perform read () in perform print b) \
          \with reader { read x k -> (handle k 1 with reader { read y k2 -> k2 2 }) }"
          ["1"]
          (Done (VLit LUnit)),
      testCase "The innermost handler wins" $
        "handle (handle perform read () with reader { read x k -> k 1 }) \
        \with reader { read y k2 -> k2 2 }"
          `evaluatesToValue` VLit (LInt 1),
      testCase "An inner handler forwards by performing again" $
        "handle (handle perform read () with reader { read x k -> k (perform read ()) }) \
        \with reader { read y k2 -> k2 2 }"
          `evaluatesToValue` VLit (LInt 2)
    ]

-- | NOT IMPLEMENTED YET. These fail on purpose.
--
-- The machine ignores hReturn at Compiler.hs:105. Make these pass by
-- evaluating the return clause when the FMark pops.
returnClauseTests :: TestTree
returnClauseTests =
  testGroup
    "Return clauses (not implemented yet)"
    [ testCase "A return clause runs when the body performs nothing" $
        "handle 1 with reader { return r -> 99; read x k -> k x }"
          `evaluatesToValue` VLit (LInt 99),
      testCase "A return clause runs after a resume" $
        "handle (perform read ()) with reader { return r -> 7; read x k -> k 42 }"
          `evaluatesToValue` VLit (LInt 7),
      testCase "A return clause sees the handler's own environment" $
        "let z = 5 in handle 1 with reader { return r -> z; read x k -> k x }"
          `evaluatesToValue` VLit (LInt 5),
      testCase "A return clause may change the answer type" $
        "handle (perform read ()) with reader { return r -> (); read x k -> k 42 }"
          `evaluatesToValue` VLit LUnit
    ]
