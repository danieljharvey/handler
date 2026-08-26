module Main (main) where

import Compiler (Effect (..), Expr (..), Handler (..), Identifier (..), Lit (..), eval)
import Test.Tasty
import Test.Tasty.HUnit

main :: IO ()
main = defaultMain tests

tests :: TestTree
tests = testGroup "Tests" [unitTests]

unitTests :: TestTree
unitTests =
  testGroup
    "Eval"
    [ testCase "Literals do nothing" $
        let ten = Lit (LInt 10)
         in eval ten @?= Right ten,
      testCase "Run a function" $
        let ten = Lit (LInt 10)
            fn = Lambda (Identifier "x") (Var (Identifier "x"))
            expr = App fn ten
         in eval expr @?= Right ten,
      testCase "Use a handle" $
        let fourtyTwo = Lit (LInt 42)

            perform :: Expr
            perform = Perform (Effect "read") unit
              where
                unit :: Expr
                unit = Lit LUnit

            -- handle perform read () with read x k -> k 42
            handle :: Expr
            handle = Handle perform handler
              where
                handler = Handler {hEffect, hParam, hContinuation, hBody}
                hEffect = Effect "read"
                hParam = Identifier "x"
                hContinuation = Identifier "k"
                hBody = App (Var (Identifier "k")) (Lit (LInt 42))
         in eval handle @?= Right fourtyTwo
    ]
