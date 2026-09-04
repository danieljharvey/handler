{-# LANGUAGE OverloadedStrings #-}

module UnifySpec (unifyTests) where

import Compiler.Typecheck.Types
import Compiler.Typecheck.Unify
import Compiler.Types (Effect (..), Span (..))
import Test.Tasty
import Test.Tasty.HUnit

-- | Unification errors need a span, but which one does not matter here.
noSpan :: Span
noSpan = Span 0 0

io, writer, reader :: Effect
io = Effect "io"
writer = Effect "writer"
reader = Effect "reader"

-- | The labels of a row, in order, and whether it is still open.
--
-- Comparing this instead of the row itself keeps a test from depending on
-- which number a fresh variable happened to get.
rowShape :: Row -> ([Effect], Bool)
rowShape RowEmpty = ([], False)
rowShape (RowVar _) = ([], True)
rowShape (RowExtend label _ rest) =
  let (labels, open) = rowShape rest in (label : labels, open)

-- | Run an action and report the shape of the row it produces.
shapeOf :: Infer Row -> Either TypeError ([Effect], Bool)
shapeOf action = rowShape <$> runInfer mempty action

unifyTests :: TestTree
unifyTests = testGroup "Unify" [typeTests, rowTests, rewriteTests]

typeTests :: TestTree
typeTests =
  testGroup
    "Types"
    [ testCase "A base type unifies with itself" $
        runInfer mempty (unify noSpan TypeInt TypeInt) @?= Right (),
      testCase "Two different base types do not unify" $
        runInfer mempty (unify noSpan TypeInt TypeUnit)
          @?= Left (TypeMismatch noSpan TypeInt TypeUnit),
      testCase "A variable takes the type it meets" $
        runInfer
          mempty
          ( do
              a <- freshType
              unify noSpan a TypeInt
              zonkType a
          )
          @?= Right TypeInt,
      testCase "A variable unifies with itself" $
        runInfer mempty (freshType >>= \a -> unify noSpan a a) @?= Right (),
      testCase "A solved variable keeps its first answer" $
        runInfer
          mempty
          ( do
              a <- freshType
              unify noSpan a TypeInt
              unify noSpan a TypeUnit
          )
          @?= Left (TypeMismatch noSpan TypeInt TypeUnit),
      testCase "An arrow unifies part by part" $
        runInfer
          mempty
          ( do
              a <- freshType
              row <- freshRow
              unify noSpan (TypeFun a row TypeUnit) (TypeFun TypeInt RowEmpty TypeUnit)
              zonkType a
          )
          @?= Right TypeInt,
      testCase "The occurs check stops an infinite type" $
        runInfer
          mempty
          ( do
              a <- freshType
              row <- freshRow
              unify noSpan a (TypeFun a row TypeUnit)
          )
          @?= Left
            ( OccursCheck
                noSpan
                (TypeVarId 0)
                (TypeFun (TypeVar (TypeVarId 0)) (RowVar (RowVarId 1)) TypeUnit)
            )
    ]

rowTests :: TestTree
rowTests =
  testGroup
    "Rows"
    [ testCase "Two empty rows unify" $
        runInfer mempty (unifyRow noSpan RowEmpty RowEmpty) @?= Right (),
      testCase "Two closed rows with the same label unify" $
        runInfer mempty (unifyRow noSpan (RowExtend io [] RowEmpty) (RowExtend io [] RowEmpty))
          @?= Right (),
      testCase "A closed row cannot grow a label" $
        runInfer mempty (unifyRow noSpan (RowExtend io [] RowEmpty) (RowExtend writer [] RowEmpty))
          @?= Left (MissingLabel noSpan io RowEmpty),
      testCase "Two open rows merge their labels" $
        shapeOf
          ( do
              left <- RowExtend io [] <$> freshRow
              right <- RowExtend writer [] <$> freshRow
              unifyRow noSpan left right
              zonkRow left
          )
          @?= Right ([io, writer], True),
      testCase "Merging is visible from either side" $
        shapeOf
          ( do
              left <- RowExtend io [] <$> freshRow
              right <- RowExtend writer [] <$> freshRow
              unifyRow noSpan left right
              zonkRow right
          )
          @?= Right ([writer, io], True),
      testCase "A row variable takes the whole row" $
        shapeOf
          ( do
              open <- freshRow
              unifyRow noSpan open (RowExtend io [] (RowExtend writer [] RowEmpty))
              zonkRow open
          )
          @?= Right ([io, writer], False),
      testCase "A duplicate label is kept, not collapsed" $
        shapeOf
          ( do
              left <- RowExtend reader [] <$> (RowExtend reader [] <$> freshRow)
              right <- RowExtend reader [] <$> freshRow
              unifyRow noSpan left right
              zonkRow right
          )
          @?= Right ([reader, reader], True),
      testCase "The occurs check stops an infinite row" $
        runInfer
          mempty
          ( do
              var <- freshRowVar
              unifyRow noSpan (RowVar var) (RowExtend io [] (RowVar var))
          )
          @?= Left
            (RowOccursCheck noSpan (RowVarId 0) (RowExtend io [] (RowVar (RowVarId 0))))
    ]

rewriteTests :: TestTree
rewriteTests =
  testGroup
    "Rewrite"
    [ testCase "A label at the head leaves the rest behind" $
        shapeOf (rewriteRow noSpan io [] (RowExtend io [] (RowExtend writer [] RowEmpty)))
          @?= Right ([writer], False),
      testCase "A label further in keeps the labels before it" $
        shapeOf (rewriteRow noSpan writer [] (RowExtend io [] (RowExtend writer [] RowEmpty)))
          @?= Right ([io], False),
      testCase "An open tail grows to take the label" $
        shapeOf
          ( do
              open <- freshRow
              _ <- rewriteRow noSpan io [] open
              zonkRow open
          )
          @?= Right ([io], True),
      testCase "An empty row has no label to give" $
        runInfer mempty (rewriteRow noSpan io [] RowEmpty)
          @?= Left (MissingLabel noSpan io RowEmpty),
      testCase "Only one copy of a duplicate label is removed" $
        shapeOf
          (rewriteRow noSpan reader [] (RowExtend reader [] (RowExtend reader [] RowEmpty)))
          @?= Right ([reader], False)
    ]
