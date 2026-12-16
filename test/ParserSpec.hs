{-# LANGUAGE OverloadedStrings #-}

-- | The tree the parser builds, and the spans it records.
--
-- Only what a source file cannot show lives here. Whether a program is
-- accepted, and what error it gives when it is not, is a case file under
-- @test/cases@.
module ParserSpec
  ( parserTests,
    spanTests,
    declarationTests,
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
    Label (..),
    Lit (..),
    OpSig (..),
    Operation (..),
    PrimOp (..),
    Program (..),
    RecBinding (..),
    Span (..),
    Ty (..),
    TyVar (..),
    testEffect,
  )
import Data.Text (Text)
import Parser (ParseError (..), parseExpr, parseProgram, resolveSpan)
import Test.Tasty
import Test.Tasty.HUnit

-- | Declarations these tests share. A program needs an effect declared
-- before it can perform one.
decls :: Text
decls =
  "effect reader { read : Unit -> Int } \
  \effect writer { print : Int -> Unit } "

-- | An effect with more than one operation.
consoleDecl :: Text
consoleDecl =
  "effect console { print_int : Int -> Unit, read_int : Unit -> Int } "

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

-- | Where the else of an if is.
elseSpan :: Expr Span -> Maybe Span
elseSpan (Expr _ (If _ _ that)) = Just (exprAnn that)
elseSpan _ = Nothing

parserTests :: TestTree
parserTests =
  testGroup
    "Parser"
    [ testCase "Int literal" $
        "10" `parsesTo` e (Lit (LInt 10)),
      testCase "A field written before a spread still replaces its field" $
        "{ x: 1, ...r }"
          `parsesTo` e (Spread (e (Var (Identifier "r"))) [(Label "x", e (Lit (LInt 1)))]),
      testCase "A negative literal starts an expression" $
        "-10" `parsesTo` e (Lit (LInt (-10))),
      testCase "A minus after an operand takes away" $
        "x -1" `parsesTo` e (Prim PSub [e (Var (Identifier "x")), e (Lit (LInt 1))]),
      testCase "A negative argument is in brackets" $
        "f (-1)" `parsesTo` e (App (e (Var (Identifier "f"))) [e (Lit (LInt (-1)))]),
      testCase "An if with no else gives ()" $
        "if a then b"
          `parsesTo` e (If (e (Var (Identifier "a"))) (e (Var (Identifier "b"))) (e (Lit LUnit))),
      testCase "An else goes with the nearest if" $
        "if a then if b then x else y"
          `parsesTo` e
            ( If
                (e (Var (Identifier "a")))
                (e (If (e (Var (Identifier "b"))) (e (Var (Identifier "x"))) (e (Var (Identifier "y")))))
                (e (Lit LUnit))
            ),
      testCase "The () an if with no else gives is empty, where its then ends" $
        fmap elseSpan (parseExpr "if a then b ") @?= Right (Just (Span 12 12)),
      testCase "Unit literal" $
        "()" `parsesTo` e (Lit LUnit),
      testCase "Variable" $
        "x" `parsesTo` e (Var (Identifier "x")),
      testCase "Lambda" $
        "\\x -> x"
          `parsesTo` e (Lambda [(Identifier "x", Nothing)] (e (Var (Identifier "x")))),
      testCase "A lambda takes every parameter at once" $
        "\\x y -> x"
          `parsesTo` e (Lambda [(Identifier "x", Nothing), (Identifier "y", Nothing)] (e (Var (Identifier "x")))),
      testCase "Application" $
        "(\\x -> x) 10"
          `parsesTo` e
            ( App
                (e (Lambda [(Identifier "x", Nothing)] (e (Var (Identifier "x")))))
                [e (Lit (LInt 10))]
            ),
      testCase "An application gives every argument at once" $
        "f 1 2"
          `parsesTo` e
            ( App
                (e (Var (Identifier "f")))
                [e (Lit (LInt 1)), e (Lit (LInt 2))]
            ),
      testCase "A bracketed application is applied again" $
        "(f 1) 2"
          `parsesTo` e
            ( App
                (e (App (e (Var (Identifier "f"))) [e (Lit (LInt 1))]))
                [e (Lit (LInt 2))]
            ),
      testCase "Let" $
        "let x = 1; x"
          `parsesTo` e
            ( Let
                (Identifier "x")
                Nothing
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
                    hState = Nothing,
                    hReturn = Nothing,
                    hClauses =
                      [ Clause
                          { cOperation = Operation "read",
                            cParam = Identifier "x",
                            cContinuation = Identifier "k",
                            cBody =
                              e (App (e (Var (Identifier "k"))) [e (Lit (LInt 42))])
                          }
                      ]
                  }
            ),
      testCase "A recursive binding names its parameter" $
        "let rec f x = x; f"
          `parsesTo` e
            ( LetRec
                [ RecBinding
                    { rbName = Identifier "f",
                      rbSignature = Nothing,
                      rbParams = [Identifier "x"],
                      rbBody = e (Var (Identifier "x"))
                    }
                ]
                (e (Var (Identifier "f")))
            ),
      testCase "A recursive binding takes every parameter at once" $
        "let rec f x y = y; f"
          `parsesTo` e
            ( LetRec
                [ RecBinding
                    { rbName = Identifier "f",
                      rbSignature = Nothing,
                      rbParams = [Identifier "x", Identifier "y"],
                      rbBody = e (Var (Identifier "y"))
                    }
                ]
                (e (Var (Identifier "f")))
            ),
      testCase "and joins a group of recursive bindings" $
        "let rec f x = g x and g y = y; f"
          `parsesTo` e
            ( LetRec
                [ RecBinding
                    { rbName = Identifier "f",
                      rbSignature = Nothing,
                      rbParams = [Identifier "x"],
                      rbBody =
                        e (App (e (Var (Identifier "g"))) [e (Var (Identifier "x"))])
                    },
                  RecBinding
                    { rbName = Identifier "g",
                      rbSignature = Nothing,
                      rbParams = [Identifier "y"],
                      rbBody = e (Var (Identifier "y"))
                    }
                ]
                (e (Var (Identifier "f")))
            ),
      testCase "A handler takes a return clause" $
        "handle 1 with reader { return r -> r, read x k -> k 42 }"
          `parsesWithDeclsTo` e
            ( Handle
                (e (Lit (LInt 1)))
                Handler
                  { hEffect = Effect "reader",
                    hState = Nothing,
                    hReturn = Just (Identifier "r", e (Var (Identifier "r"))),
                    hClauses =
                      [ Clause
                          { cOperation = Operation "read",
                            cParam = Identifier "x",
                            cContinuation = Identifier "k",
                            cBody =
                              e (App (e (Var (Identifier "k"))) [e (Lit (LInt 42))])
                          }
                      ]
                  }
            )
    ]

-- | Every node carries the range of the input it came from. The end offset
-- is where the next token starts, so it takes in trailing whitespace.
--
-- A rendered error names the start of a span only, so a case file cannot
-- show any of this.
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
        fmap exprAnn (parseExpr "let x = 1; x") @?= Right (Span 0 12),
      testCase "A resolve error spans the perform that raised it" $
        spanOfFailure (parseExpr "perform nope ()") @?= Just (Span 0 15),
      testCase "A clause error spans the clause body" $
        spanOfFailure
          ( parseExpr
              ( consoleDecl
                  <> "handle 1 with console { print_int i k -> k (), \
                     \read_int u k -> k 1, extra x k -> k 1 }"
              )
          )
          @?= Just (Span 148 152)
    ]
  where
    appArgument (Expr _ (App _ [arg])) = Just arg
    appArgument _ = Nothing
    spanOfFailure (Left (Resolve err)) = Just (resolveSpan err)
    spanOfFailure _ = Nothing

-- | A declaration is data the machine never sees, so a case file cannot show
-- what the parser made of it.
declarationTests :: TestTree
declarationTests =
  testGroup
    "Declarations"
    [ testCase "An effect declares a group of operations" $
        fmap (map edName . declared) (parseProgram (consoleDecl <> "1"))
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
        fmap (map edSpan . declared) (parseProgram (consoleDecl <> "1"))
          @?= Right [Span 0 67],
      testCase "An operation signature carries a span" $
        fmap (map opSpan . allOps) (parseProgram (consoleDecl <> "1"))
          @?= Right [Span 17 40, Span 42 65],
      testCase "A signature takes a type variable" $
        fmap
          resultTypes
          (parseProgram "effect abort { fail : Unit -> a } 1")
          @?= Right [TVar (TyVar "a")],
      testCase "A signature arrow goes to the right" $
        fmap
          resultTypes
          (parseProgram "effect f { g : Int -> Int -> Unit } 1")
          @?= Right [TFun [TInt] TUnit]
    ]
  where
    allOps program = [o | d <- declared program, o <- edOps d]
    resultTypes = map opResult . allOps

-- | What the file declares, without the effect every program has.
declared :: Program a -> [EffectDecl]
declared = filter (/= testEffect) . pDecls
