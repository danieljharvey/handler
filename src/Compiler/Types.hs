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
    Arm (..),
    EffectDecl (..),
    OpSig (..),
    TypeDecl (..),
    Program (..),
    Ty (..),
    TyVar (..),
    TyName (..),
    TypeTable,
    typeTable,
    Effect (..),
    Operation (..),
    Identifier (..),
    Label (..),
    sortFields,
    Lit (..),
    PrimOp (..),
    primOperandType,
    primResultType,
    applyPrim,
    printedForm,
    isHostPrint,
    hostReads,
    isHostDiscard,
  )
where

import Data.List (sortOn)
import Data.Map qualified as M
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
  | -- | @{ x = 1, y = 2 }@. The fields stay in the order they were written,
    -- so their effects run left to right.
    Record [(Label, e)]
  | -- | @r.x@
    Field e Label
  | -- | @Ok 1@. Which variant it belongs to is looked up from the name, the
    -- way @perform@ looks up its effect.
    Variant Label e
  | -- | @match e with { Ok x -> ...; Err s -> ... }@. Every case of the
    -- variant has an arm, and no others.
    Match e [Arm e]
  | Let Identifier e e
  | -- | @let rec name param = lambda body in let body@.
    --
    -- A recursive binding is always a function. There is no syntax for a
    -- recursive value, because the machine cannot build one without a
    -- mutable environment.
    LetRec Identifier Identifier e e
  | -- | A binary operator. Both operands are ints.
    Prim PrimOp e e
  | -- | The condition is a bool, and the two branches share one type.
    If e e e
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

-- | One arm of a @match@. The payload is bound to @armBind@.
data Arm e = Arm
  { armCase :: Label,
    armBind :: Identifier,
    armBody :: e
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

-- | @type point = { x : int, y : int }@
--
-- An alias, not a new type. It stands for what it names everywhere, and the
-- typechecker never sees it. Its one job is to give a shape a name, which is
-- what WIT wants and what a reader wants.
data TypeDecl = TypeDecl
  { tdSpan :: Span,
    tdName :: TyName,
    tdType :: Ty
  }
  deriving (Eq, Ord, Show)

-- | The name of a type alias.
newtype TyName = TyName String
  deriving newtype (Eq, Ord, Show)

-- | What every declared name stands for.
type TypeTable = M.Map TyName Ty

typeTable :: [TypeDecl] -> TypeTable
typeTable types = M.fromList [(tdName t, tdType t) | t <- types]

-- | Declarations, then one expression to run.
data Program a = Program
  { pTypes :: [TypeDecl],
    pDecls :: [EffectDecl],
    pBody :: Expr a
  }
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

-- | The type of an operation's parameter or result, as written in a
-- signature. "Compiler.Typecheck" turns one of these into the type it infers
-- in, which also carries an effect row on every arrow.
data Ty
  = TInt
  | TBool
  | TString
  | -- | @{ x : int, y : string }@. Closed: there is no row variable yet, so
    -- a record type names every field it has.
    TRecord [(Label, Ty)]
  | -- | @< Ok : int, Err : string >@. Closed, like a record: a variant type
    -- names every case it has. A case whose payload is @unit@ carries
    -- nothing.
    TVariant [(Label, Ty)]
  | -- | A declared type, by name.
    --
    -- A reference, not the shape itself, so a type may mention itself and
    -- stay a finite tree. What the name stands for is in the program's
    -- 'TypeTable'.
    TNamed TyName
  | TUnit
  | TVar TyVar
  | TFun Ty Ty
  deriving (Eq, Ord, Show)

-- | The built-in binary operators.
--
-- Every one takes two ints, except @++@ which takes two strings and @==@
-- which takes two of any one scalar type. Division is missing on purpose: it
-- needs an answer for a zero divisor, and that is a decision, not an
-- operator.
data PrimOp
  = PAdd
  | PSub
  | PMul
  | -- | @==@. It compares an int, a bool, a string or a unit. Not a record,
    -- a variant or a function.
    PEq
  | PLess
  | PGreater
  | -- | @++@. The one operator that does not take two ints.
    PConcat
  deriving (Eq, Ord, Show)

-- | What an operator takes, when one type is the answer.
--
-- @==@ has no answer here. It compares two values of any one scalar type,
-- and the typechecker decides which where the comparison is written.
primOperandType :: PrimOp -> Maybe Ty
primOperandType = \case
  PConcat -> Just TString
  PEq -> Nothing
  _ -> Just TInt

-- | What an operator gives back. The arithmetic ones give an int, the
-- comparisons a bool.
primResultType :: PrimOp -> Ty
primResultType = \case
  PAdd -> TInt
  PSub -> TInt
  PMul -> TInt
  PEq -> TBool
  PLess -> TBool
  PGreater -> TBool
  PConcat -> TString

-- | The effect label. Handlers match on this.
newtype Effect = Effect String
  deriving newtype (Eq, Ord, Show)

-- | One operation within an effect. @perform@ names this.
newtype Operation = Operation String
  deriving newtype (Eq, Ord, Show)

-- | The name of one field of a record.
newtype Label = Label String
  deriving newtype (Eq, Ord, Show)

-- | Fields in label order.
--
-- Two records with the same fields are the same record however they were
-- written, so everything that compares or lays out fields sorts them first.
sortFields :: [(Label, a)] -> [(Label, a)]
sortFields = sortOn fst

-- | The name of a type variable in a signature.
newtype TyVar = TyVar String
  deriving newtype (Eq, Ord, Show)

newtype Identifier = Identifier String
  deriving newtype (Eq, Ord, Show)

data Lit
  = LInt Int
  | LBool Bool
  | LString String
  | LUnit
  deriving (Eq, Ord)

instance Show Lit where
  show (LInt i) = show i
  show (LBool True) = "true"
  show (LBool False) = "false"
  show (LString text) = show text
  show LUnit = "()"

-- | The operations the built-in host implements.
--
-- Everything else that goes unhandled is an error under the test host and an
-- import in a component. One list, so all four machines agree.
isHostPrint :: Operation -> Bool
isHostPrint (Operation name) = name `elem` ["print", "print_string"]

-- | The host takes a value and does nothing with it.
--
-- It exists so a payload shape can be tested without inventing a use for it.
-- A record argument has to go somewhere to be flattened, and this is where.
isHostDiscard :: Operation -> Bool
isHostDiscard (Operation name) = name == "discard"

-- | What the host answers a read with.
--
-- It reads nothing, so every answer is the empty one of its kind. These
-- exist so an operation that __answers__ with something has somewhere to
-- come from. Every machine gives the same answer, so they still agree.
hostReads :: Operation -> Maybe Lit
hostReads (Operation name) = case name of
  "read_string" -> Just (LString "")
  "read_int" -> Just (LInt 0)
  _ -> Nothing

-- | What a host writes when a program prints this value.
--
-- A string prints as its own text. Everything else prints as it is written
-- in the source, which is what 'Show' already gives.
printedForm :: Lit -> String
printedForm (LString text) = text
printedForm other = show other

-- | Run an operator on two values.
--
-- One definition, because three machines run these and they have to agree.
-- 'Nothing' means an operand of the wrong shape, which the typechecker rules
-- out, so only a machine has to stay total.
applyPrim :: PrimOp -> Lit -> Lit -> Maybe Lit
applyPrim PConcat (LString a) (LString b) = Just (LString (a <> b))
-- Any two scalars of one type, so this comes before the int case.
applyPrim PEq a b = Just (LBool (a == b))
applyPrim op (LInt a) (LInt b) = Just $ case op of
  PAdd -> LInt (a + b)
  PSub -> LInt (a - b)
  PMul -> LInt (a * b)
  PLess -> LBool (a < b)
  PGreater -> LBool (a > b)
  PConcat -> LInt (a + b)
applyPrim _ _ _ = Nothing
