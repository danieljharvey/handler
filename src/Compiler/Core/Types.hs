{-# LANGUAGE DeriveTraversable #-}

-- | The Core intermediate language.
--
-- Core is A-normal form: every operand is an atom, and every intermediate
-- result gets a name. That is what removes three of the machine's five
-- frames. @FArg@ and @FFun@ exist only to hold a half-evaluated application,
-- and @FPerform@ only to hold an effect while its argument evaluates. With
-- atomic operands there is nothing to hold, so a Core machine needs only a
-- let frame and a handler mark.
--
-- Every binder carries the type the typechecker gave it, and so does every
-- node, so code generation can ask what a value is.
module Compiler.Core.Types
  ( Name (..),
    Ann (..),
    Atom (..),
    Core (..),
    CoreF (..),
    CoreHandler (..),
    CoreClause (..),
    CoreProgram (..),
  )
where

import Compiler.Typecheck.Types (Type)
import Compiler.Types (Effect, EffectDecl, Label, Lit, Operation, PrimOp, Span, TypeTable)

-- | A name with a unique. Shadowing is gone by the time Core is built, so
-- two names are equal exactly when their uniques match.
--
-- @nameHint@ is for reading a dump and for error messages. It never takes
-- part in comparison, and neither does @nameType@.
--
-- @nameType@ is what the typechecker said the name holds, with the final
-- substitution applied. A type variable in it means a value of any type.
data Name = Name
  { nameUnique :: Int,
    nameHint :: String,
    nameType :: Type
  }

instance Eq Name where
  a == b = nameUnique a == nameUnique b

instance Ord Name where
  compare a b = compare (nameUnique a) (nameUnique b)

instance Show Name where
  show (Name unique hint _) = hint <> "_" <> show unique

-- | Where a node came from, and what it evaluates to.
data Ann = Ann
  { annSpan :: Span,
    annType :: Type
  }
  deriving (Eq, Ord, Show)

-- | No work, no effects, no allocation. Every operand in Core is one of
-- these.
data Atom
  = ALit Lit
  | AVar Name
  deriving (Eq, Ord, Show)

data CoreF e
  = -- | Hand back an atom.
    CAtom Atom
  | -- | A lambda allocates, so it is not an atom. It takes every parameter
    -- at once; there is at least one.
    CLam [Name] e
  | -- | The only sequencing form. Every intermediate result gets a name.
    CLet Name e e
  | -- | A group of functions that can call each other, each as a name, its
    -- parameters and its body. A group of one can call itself.
    --
    -- Closure conversion in phase 4 turns these into ordinary closures over
    -- one shared environment, each of which knows the code block of every
    -- other. No closure holds another, so there is no cycle to tie.
    CLetRec [(Name, [Name], e)] e
  | -- | A call with every argument the function takes.
    CApp Atom [Atom]
  | -- | A call of a function whose definition is known, by its name, with
    -- every argument. "Compiler.Core.Arity" makes these; lowering never
    -- does.
    CCall Name [Atom]
  | CPrim PrimOp [Atom]
  | -- | The fields are in label order by the time they get here, so nothing
    -- downstream has to sort them.
    CRecord [(Label, Atom)]
  | CField Atom Label
  | CVariant Label Atom
  | -- | Each arm binds the payload to its own name.
    CMatch Atom [(Label, Name, e)]
  | -- | The condition is an atom, so nothing is left half-evaluated when the
    -- branch is taken.
    CIf Atom e e
  | CPerform Effect Operation Atom
  | -- | The end of a clause of a handler that holds a value, run in place:
    -- answer the first atom, and leave the handler serving the effect
    -- holding the second. "Compiler.Core.Resume" makes these.
    CAnswerHolding Effect Atom Atom
  | CHandle e (CoreHandler e)
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

data Core a = Core
  { coreAnn :: a,
    coreBody :: CoreF (Core a)
  }
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

-- | The return clause is no longer optional. An absent one in the surface
-- syntax elaborates to @return x -> x@. Removing that Maybe is one of the
-- jobs Core exists for.
data CoreHandler e = CoreHandler
  { chEffect :: Effect,
    -- | What the handler holds first, already worked out, and the name every
    -- clause and the return clause see it under.
    chState :: Maybe (Name, Atom),
    chReturn :: (Name, e),
    chClauses :: [CoreClause e]
  }
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

data CoreClause e = CoreClause
  { ccOperation :: Operation,
    ccParam :: Name,
    ccContinuation :: Name,
    ccBody :: e,
    -- | The clause runs where the perform is, with the perform's own
    -- continuation, and nothing is captured. Its body no longer names the
    -- continuation: where it resumed, it now answers.
    -- "Compiler.Core.Resume" sets this; lowering never does.
    ccInPlace :: Bool
  }
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

-- | The declarations ride along, because phase 6 turns them into the WIT
-- interfaces.
data CoreProgram a = CoreProgram
  { cpTypes :: TypeTable,
    cpDecls :: [EffectDecl],
    cpBody :: Core a
  }
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)
