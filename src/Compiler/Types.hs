{-# LANGUAGE DeriveTraversable #-}
{-# LANGUAGE OverloadedStrings #-}

-- | The syntax tree, its annotations, and the declarations around it.
--
-- Nothing here knows about evaluation. "Compiler" holds the machine, and the
-- parser depends on this module alone.
module Compiler.Types
  ( Span (..),
    mergeSpan,
    renderPosition,
    Expr (..),
    ExprF (..),
    Handler (..),
    Clause (..),
    EffectDecl (..),
    OpSig (..),
    Program (..),
    Ty (..),
    TyVar (..),
    Effect (..),
    Operation (..),
    Identifier (..),
    Lit (..),
  )
where

import Data.Text (Text)
import Data.Text qualified as T

-------------------------------------------------------------------------------
-- annotations
-------------------------------------------------------------------------------

-- | A range of the input, as byte offsets.
--
-- @spanEnd@ is where the next token starts, so it includes any whitespace and
-- comments that follow the node. Use @spanStart@ to point at an error.
data Span = Span
  { spanStart :: Int,
    spanEnd :: Int
  }
  deriving (Eq, Ord, Show)

-- | The span from the start of the first to the end of the second.
mergeSpan :: Span -> Span -> Span
mergeSpan (Span start _) (Span _ end) = Span start end

-- | Point at the start of a span, as @input:\<line>:\<column>@.
--
-- Every error a user sees starts with this, so there is one of it.
renderPosition :: Text -> Span -> String
renderPosition source (Span start _) =
  "input:" <> show line <> ":" <> show column
  where
    prefix = T.take start source
    line = T.count "\n" prefix + 1
    column = T.length (T.takeWhileEnd (/= '\n') prefix) + 1

-------------------------------------------------------------------------------
-- syntax
-------------------------------------------------------------------------------

-- | One layer of the syntax tree. The recursion is in the parameter, so
-- Functor, Foldable and Traversable give you the generic walks.
data ExprF e
  = Var Identifier
  | Lit Lit
  | Lambda Identifier e
  | App e e
  | Let Identifier e e
  | -- | The effect label is resolved from the declarations, so the machine
    -- never needs a signature environment. The parser fills it in.
    Perform Effect Operation e
  | Handle e (Handler e)
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

-- | A tree with one annotation on every node. @Expr Span@ comes out of the
-- parser. @Expr ()@ is the same tree with the annotations thrown away.
data Expr a = Expr
  { exprAnn :: a,
    exprBody :: ExprF (Expr a)
  }
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

-- | One handler serves a whole effect. It supplies a clause for every
-- operation the effect declares, and an optional return clause.
data Handler e = Handler
  { hEffect :: Effect,
    hReturn :: Maybe (Identifier, e),
    hClauses :: [Clause e]
  }
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

-- | One operation of a handler. @cContinuation@ is bound to the captured
-- continuation, so the clause body decides whether and how often to resume.
data Clause e = Clause
  { cOperation :: Operation,
    cParam :: Identifier,
    cContinuation :: Identifier,
    cBody :: e
  }
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

-- | An effect is a named group of operations, the way a typeclass is a named
-- group of methods. Rows will track the group, not the operation.
-- | Declarations carry their own span, because a name clash between two of
-- them has no expression to point at.
data EffectDecl = EffectDecl
  { edSpan :: Span,
    edName :: Effect,
    edOps :: [OpSig]
  }
  deriving (Eq, Ord, Show)

data OpSig = OpSig
  { opSpan :: Span,
    opName :: Operation,
    opParam :: Ty,
    opResult :: Ty
  }
  deriving (Eq, Ord, Show)

-- | Declarations, then one expression to run.
data Program a = Program
  { pDecls :: [EffectDecl],
    pBody :: Expr a
  }
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

-- | The machine ignores these. They are here so the parser is written once.
-- Phase 2 adds an effect row to TFun and a proper type variable.
data Ty
  = TInt
  | TUnit
  | TVar TyVar
  | TFun Ty Ty
  deriving (Eq, Ord, Show)

-- | The effect label. Handlers match on this.
newtype Effect = Effect String
  deriving newtype (Eq, Ord, Show)

-- | One operation within an effect. @perform@ names this.
newtype Operation = Operation String
  deriving newtype (Eq, Ord, Show)

-- | The name of a type variable in a signature.
newtype TyVar = TyVar String
  deriving newtype (Eq, Ord, Show)

newtype Identifier = Identifier String
  deriving newtype (Eq, Ord, Show)

data Lit
  = LInt Int
  | LUnit
  deriving (Eq, Ord)

instance Show Lit where
  show (LInt i) = show i
  show LUnit = "()"
