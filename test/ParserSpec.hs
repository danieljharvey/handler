{-# LANGUAGE OverloadedStrings #-}

-- | The parser, the spans it records, and the name checks in resolve.
module ParserSpec
  ( parserTests,
    spanTests,
    declarationTests,
    resolveTests,
    errorSpanTests,
  )
where

import Compiler.Types
  ( Clause (..),
    Effect (..),
    EffectDecl (..),
    Expr (..),
    ExprF (..),
    Handler (..),
    Identifier (..),
    Lit (..),
    OpSig (..),
    Operation (..),
    Program (..),
    Span (..),
    Ty (..),
    TyVar (..),
  )
import Data.Text (Text)
import Helpers (consoleDecl, decls)
import Parser
  ( ParseError (..),
    ResolveError (..),
    parseExpr,
    parseProgram,
    renderParseError,
  )
import Test.Tasty
import Test.Tasty.HUnit

-- | Build a node with no annotation. Tests compare trees, not spans.
e :: ExprF (Expr ()) -> Expr ()
e = Expr ()

-- | Throw the spans away, so an expected tree stays readable.
stripSpans :: Expr a -> Expr ()
stripSpans = fmap (const ())

-- | Check that the input parses to the expected expression.
parsesTo :: Text -> Expr () -> Assertion
parsesTo input expected = fmap stripSpans (parseExpr input) @?= Right expected

-- | Parse with the shared declarations in front.
parsesWithDeclsTo :: Text -> Expr () -> Assertion
parsesWithDeclsTo input = parsesTo (decls <> input)

isLeft :: Either a b -> Bool
isLeft = either (const True) (const False)

-- | The input must fail resolution with exactly this error.
failsWith :: (Show a) => Either ParseError a -> ResolveError -> Assertion
failsWith actual expected = case actual of
  Left (Resolve err) -> err @?= expected
  Left (Syntax message) -> assertFailure ("syntax error: " <> message)
  Right ok -> assertFailure ("expected a failure, got " <> show ok)

parserTests :: TestTree
parserTests =
  testGroup
    "Parser"
    [ testCase "Int literal" $
        "10" `parsesTo` e (Lit (LInt 10)),
      testCase "Unit literal" $
        "()" `parsesTo` e (Lit LUnit),
      testCase "Variable" $
        "x" `parsesTo` e (Var (Identifier "x")),
      testCase "Lambda" $
        "\\x -> x"
          `parsesTo` e (Lambda (Identifier "x") (e (Var (Identifier "x")))),
      testCase "Application" $
        "(\\x -> x) 10"
          `parsesTo` e
            ( App
                (e (Lambda (Identifier "x") (e (Var (Identifier "x")))))
                (e (Lit (LInt 10)))
            ),
      testCase "Application goes to the left" $
        "f 1 2"
          `parsesTo` e
            ( App
                (e (App (e (Var (Identifier "f"))) (e (Lit (LInt 1)))))
                (e (Lit (LInt 2)))
            ),
      testCase "Let" $
        "let x = 1 in x"
          `parsesTo` e
            ( Let
                (Identifier "x")
                (e (Lit (LInt 1)))
                (e (Var (Identifier "x")))
            ),
      testCase "Perform names an operation and resolves its effect" $
        "perform read ()"
          `parsesWithDeclsTo` e
            (Perform (Effect "reader") (Operation "read") (e (Lit LUnit))),
      testCase "Handle" $
        "handle perform read () with reader { read x k -> k 42 }"
          `parsesWithDeclsTo` e
            ( Handle
                (e (Perform (Effect "reader") (Operation "read") (e (Lit LUnit))))
                Handler
                  { hEffect = Effect "reader",
                    hReturn = Nothing,
                    hClauses =
                      [ Clause
                          { cOperation = Operation "read",
                            cParam = Identifier "x",
                            cContinuation = Identifier "k",
                            cBody =
                              e (App (e (Var (Identifier "k"))) (e (Lit (LInt 42))))
                          }
                      ]
                  }
            ),
      testCase "A handler takes a return clause" $
        "handle 1 with reader { return r -> r; read x k -> k 42 }"
          `parsesWithDeclsTo` e
            ( Handle
                (e (Lit (LInt 1)))
                Handler
                  { hEffect = Effect "reader",
                    hReturn = Just (Identifier "r", e (Var (Identifier "r"))),
                    hClauses =
                      [ Clause
                          { cOperation = Operation "read",
                            cParam = Identifier "x",
                            cContinuation = Identifier "k",
                            cBody =
                              e (App (e (Var (Identifier "k"))) (e (Lit (LInt 42))))
                          }
                      ]
                  }
            ),
      testCase "Clauses need a separator" $
        assertBool "two clauses with no semicolon must fail" $
          isLeft
            ( parseExpr
                ( consoleDecl
                    <> "handle 1 with console { print_int i k -> k () read_int u k -> k 1 }"
                )
            ),
      testCase "A comment is not code" $
        "1 -- this is ignored" `parsesTo` e (Lit (LInt 1)),
      testCase "A keyword is not a name" $
        assertBool "let alone must fail" (isLeft (parseExpr "let"))
    ]

-- | Every node carries the range of the input it came from. The end offset
-- is where the next token starts, so it takes in trailing whitespace.
spanTests :: TestTree
spanTests =
  testGroup
    "Spans"
    [ testCase "A literal spans its own text" $
        fmap exprAnn (parseExpr "10") @?= Right (Span 0 2),
      testCase "Leading whitespace is not part of the span" $
        fmap exprAnn (parseExpr "  10") @?= Right (Span 2 4),
      testCase "An application spans from the function to the argument" $
        fmap exprAnn (parseExpr "f 1") @?= Right (Span 0 3),
      testCase "The argument of an application has its own span" $
        fmap (fmap exprAnn . appArgument) (parseExpr "f 1")
          @?= Right (Just (Span 2 3)),
      testCase "Brackets are part of the span" $
        fmap exprAnn (parseExpr "(1)") @?= Right (Span 0 3),
      testCase "A let spans the whole binding" $
        fmap exprAnn (parseExpr "let x = 1 in x") @?= Right (Span 0 14)
    ]
  where
    appArgument (Expr _ (App _ arg)) = Just arg
    appArgument _ = Nothing

declarationTests :: TestTree
declarationTests =
  testGroup
    "Declarations"
    [ testCase "An effect declares a group of operations" $
        fmap (map edName . pDecls) (parseProgram (consoleDecl <> "1"))
          @?= Right [Effect "console"],
      testCase "Every operation of the group is kept, in order" $
        fmap (map opName . allOps) (parseProgram (consoleDecl <> "1"))
          @?= Right [Operation "print_int", Operation "read_int"],
      testCase "An operation keeps its parameter and result types" $
        fmap
          (map (\o -> (opParam o, opResult o)) . allOps)
          (parseProgram (consoleDecl <> "1"))
          @?= Right [(TInt, TUnit), (TUnit, TInt)],
      testCase "A declaration carries a span" $
        fmap (map edSpan . pDecls) (parseProgram (consoleDecl <> "1"))
          @?= Right [Span 0 67],
      testCase "An operation signature carries a span" $
        fmap (map opSpan . allOps) (parseProgram (consoleDecl <> "1"))
          @?= Right [Span 17 40, Span 42 65],
      testCase "A signature takes a type variable" $
        fmap
          resultTypes
          (parseProgram "effect abort { fail : unit -> a } 1")
          @?= Right [TVar (TyVar "a")],
      testCase "A signature arrow goes to the right" $
        fmap
          resultTypes
          (parseProgram "effect f { g : int -> int -> unit } 1")
          @?= Right [TFun TInt TUnit],
      testCase "A trailing semicolon is allowed" $
        assertBool "trailing ; must parse" $
          not (isLeft (parseProgram "effect reader { read : unit -> int; } 1"))
    ]
  where
    allOps program = [o | d <- pDecls program, o <- edOps d]
    resultTypes = map opResult . allOps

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

-- | A resolve error points at the input. A handler carries no span of its
-- own, so its errors point at the whole handle expression, and a clause
-- error points at the clause body.
errorSpanTests :: TestTree
errorSpanTests =
  testGroup
    "Error spans"
    [ testCase "An undeclared operation points at the perform" $
        parseExpr "perform nope ()"
          `failsWith` UnknownOperation (Span 0 15) (Operation "nope"),
      testCase "A duplicate effect points at the second declaration" $
        parseExpr "effect a { one : unit -> int } effect a { two : unit -> int } 1"
          `failsWith` DuplicateEffect (Span 31 62) (Effect "a"),
      testCase "A duplicate operation points at the second signature" $
        parseExpr "effect a { dup : unit -> int } effect b { dup : unit -> int } 1"
          `failsWith` DuplicateOperation (Span 42 60) (Operation "dup"),
      testCase "An undeclared effect points at the handle" $
        parseExpr (consoleDecl <> "handle 1 with nope { print_int i k -> k () }")
          `failsWith` UnknownEffect (Span 67 111) (Effect "nope"),
      testCase "A missing clause points at the handle" $
        parseExpr (consoleDecl <> "handle 1 with console { print_int i k -> k () }")
          `failsWith` MissingClause
            (Span 67 114)
            (Effect "console")
            (Operation "read_int"),
      testCase "An extra clause points at the clause body" $
        parseExpr
          ( consoleDecl
              <> "handle 1 with console { print_int i k -> k (); \
                 \read_int u k -> k 1; extra x k -> k 1 }"
          )
          `failsWith` ClauseNotInEffect
            (Span 148 152)
            (Effect "console")
            (Operation "extra"),
      testCase "An error renders with a line and a column" $
        renderParseError
          "effect a {\n  b : unit -> int\n}\nperform nope ()"
          (Resolve (UnknownOperation (Span 31 46) (Operation "nope")))
          @?= "input:4:1: no effect declares the operation nope"
    ]
