-- | The types the typechecker works in, and the monad it runs in.
--
-- These are not the surface types from "Compiler.Types". A signature says
-- @int -> unit@; inference needs an arrow that also carries an effect row,
-- plus variables it can solve for. 'Compiler.Typecheck.fromSurface' converts
-- one into the other.
module Compiler.Typecheck.Types
  ( -- * types and rows
    Type (..),
    Row (..),
    TypeVarId (..),
    RowVarId (..),
    Scheme (..),

    -- * what inference leaves behind
    Typed (..),
    zonkTyped,

    -- * substitution
    Subst (..),
    applyType,
    applyRow,
    applyScheme,
    singleType,
    singleRow,

    -- * errors
    TypeError (..),

    -- * the monad
    Infer,
    InferState (..),
    Pending (..),
    Use (..),
    Takes,
    addPending,
    takePending,
    putPending,
    registerPending,
    claimPending,
    recordReduced,
    takeReduced,
    recordVia,
    takeVia,
    pendingById,
    NumberUse (..),
    NumberClass (..),
    markIntegral,
    isIntegralVar,
    trying,
    addNumberUse,
    takeNumberUses,
    putNumberUses,
    takeClaimed,
    recordTakes,
    takeTakes,
    runInfer,
    runInferFrom,
    throwType,
    catchType,
    freshType,
    freshRow,
    freshTypeVar,
    freshRowVar,
    currentSubst,
    declaredType,
    fromSurface,
    fromMethod,
    fromRows,
    fromDeclared,
    hiddenRows,
    splitRows,
    applyTo,
    arrayName,
    splitApplied,
    unfold,
    extendSubst,
    zonkType,
    zonkRow,
  )
where

import Compiler.Types
import Control.Monad (replicateM)
import Control.Monad.Except (ExceptT, catchError, runExceptT, throwError)
import Control.Monad.State.Strict (State, StateT, evalState, evalStateT, get, gets, lift, modify', put)
import Data.Map qualified as M
import Data.Maybe (fromMaybe)
import Data.Set qualified as S
import Data.Text (Text)
import Data.Text qualified as T

-------------------------------------------------------------------------------
-- types and rows
-------------------------------------------------------------------------------

-- | A variable the solver can fill in with a type.
newtype TypeVarId = TypeVarId Int
  deriving newtype (Eq, Ord, Show)

-- | A variable the solver can fill in with a row. Kept apart from
-- 'TypeVarId' so unification cannot confuse the two.
newtype RowVarId = RowVarId Int
  deriving newtype (Eq, Ord, Show)

data Type
  = TypeVar TypeVarId
  | -- | A type nothing may choose. It equals itself and nothing else, so no
    -- substitution reaches it and no scheme generalises it.
    --
    -- A handler clause sees an operation's own variable as one. In
    -- @fail: unit -> a@ the perform picks @a@, so the clause has to work for
    -- every @a@, and @k 5@ would choose one. The name is what the
    -- declaration wrote, kept for messages; the id is what tells two apart.
    TypeRigid TyVar TypeVarId
  | TypeInt
  | TypeBool
  | TypeString
  | TypeChar
  | TypeFloat
  | TypeInt64
  | -- | A record. The fields are kept in label order, so two records with
    -- the same fields are the same type however they were written.
    --
    -- 'Nothing' is closed, which is what a written record and a declared
    -- record type give. 'Just' is an open tail that can still grow fields,
    -- which is what reading a field off something unknown gives. That is what
    -- lets @\r -> r.x@ have the type @{ x : a | b } -> a@.
    --
    -- The tail works exactly as 'TypeVariant''s does, and
    -- 'Compiler.Typecheck.Unify.unifyRowed' is the one rule for both.
    TypeRecord [(Label, Type)] (Maybe TypeVarId)
  | -- | A variant. Cases in label order, for the same reason a record's
    -- fields are.
    --
    -- 'Nothing' is closed, which is what a declared variant gives: the
    -- constructor names it, so every case is known. 'Just' is an open tail
    -- that can still grow cases, which is what a constructor nothing
    -- declares gives. Two open ones join, and a @match@ closes the result.
    --
    -- The tail is an ordinary type variable, so nothing new has to be
    -- substituted, generalised or occurs-checked. It is sound because a tail
    -- appears in this one position and nowhere else, so no rule can ever bind
    -- it to anything but a variant.
    TypeVariant [(Label, Type)] (Maybe TypeVarId)
  | -- | A declared type, by name, with its type arguments. Two names are
    -- the same type only when they are the same name and their arguments
    -- agree, which is what makes a type that mentions itself terminate: the
    -- comparison stops at the name.
    TypeNamed TyName [Type]
  | -- | A variable applied to arguments: @f<a>@, where @f@ stands for a
    -- type that still takes them, such as @List@. The head is a variable,
    -- or what one was renamed to. Once it is solved to a name,
    -- 'applyType' puts the arguments after the name's own, so @f<a>@ with
    -- @f := List@ is @List<a>@. See 'applyTo'.
    TypeApply Type [Type]
  | -- | @array<a>@. See 'Compiler.Types.TArray'.
    TypeArray Type
  | TypeUnit
  | -- | @a -{row}-> b@. The row is what one application may perform, not
    -- what evaluating the function value performs. A lambda value is pure.
    TypeFun [Type] Row Type
  | -- | A row where a type goes: a hidden argument of a declared type, which
    -- is where the effects of one of its arrows are kept. It comes after
    -- the arguments a program writes. See 'Compiler.Types.Layout'.
    TypeRow Row
  deriving (Eq, Ord, Show)

-- | A scoped-label row. Duplicates are meaningful: @<read, read | r>@ is not
-- @<read | r>@. That is what lets an inner handler forward to an outer one.
--
-- A label carries the effect's type arguments, so @<error<string> | r>@ is a
-- row and @error<string>@ and @error<int>@ are the same label at different
-- arguments. Matching is by label, and the arguments are unified where the
-- label is found. See 'Compiler.Typecheck.Unify.rewriteRow'.
data Row
  = RowEmpty
  | RowVar RowVarId
  | RowExtend Effect [Type] Row
  deriving (Eq, Ord, Show)

-- | Generalise over both namespaces. Only literals, variables and lambdas are
-- eligible, which is the syntactic value restriction.
data Scheme = Scheme
  { schemeTypeVars :: [TypeVarId],
    schemeRowVars :: [RowVarId],
    schemeType :: Type,
    -- | @Show a =>@: a class and the variable it is for, one for each
    -- dictionary the binding takes, in the order it takes them. Each
    -- variable is one of 'schemeTypeVars'.
    schemeConstraints :: [(TyName, TypeVarId)]
  }
  deriving (Eq, Ord, Show)

-------------------------------------------------------------------------------
-- what inference leaves behind
-------------------------------------------------------------------------------

-- | What the typechecker learnt about one node. The tree it hands back has
-- one of these on every node, so nothing after it has to infer anything.
data Typed = Typed
  { typedSpan :: Span,
    typedType :: Type,
    -- | The types of the names this node binds, in the order it binds them.
    -- A lambda binds its parameter, a let its name, a recursive let the
    -- function and then its parameter, and a match one payload for each
    -- arm. A handle binds the return clause's name first, even when there is
    -- no return clause, then a parameter and a continuation for each clause.
    --
    -- A name of a type that is still a variable stands for a value of any
    -- type. That is a generalised let, or a parameter nothing constrains.
    typedBinders :: [Type]
  }
  deriving (Eq, Ord, Show)

-- | Apply the final substitution, once inference is over.
zonkTyped :: Subst -> Typed -> Typed
zonkTyped subst typed =
  typed
    { typedType = applyType subst (typedType typed),
      typedBinders = map (applyType subst) (typedBinders typed)
    }

-------------------------------------------------------------------------------
-- substitution
-------------------------------------------------------------------------------

data Subst = Subst
  { substTypes :: M.Map TypeVarId Type,
    substRows :: M.Map RowVarId Row
  }
  deriving (Eq, Ord, Show)

-- | @a <> b@ applies @b@ first, then @a@.
instance Semigroup Subst where
  a <> b =
    Subst
      { substTypes =
          M.union (M.map (applyType a) (substTypes b)) (substTypes a),
        substRows =
          M.union (M.map (applyRow a) (substRows b)) (substRows a)
      }

instance Monoid Subst where
  mempty = Subst mempty mempty

singleType :: TypeVarId -> Type -> Subst
singleType var ty = Subst (M.singleton var ty) mempty

singleRow :: RowVarId -> Row -> Subst
singleRow var row = Subst mempty (M.singleton var row)

applyType :: Subst -> Type -> Type
applyType subst = go
  where
    go (TypeVar var) = maybe (TypeVar var) (applyType subst) (M.lookup var (substTypes subst))
    go rigid@TypeRigid {} = rigid
    go TypeInt = TypeInt
    go TypeBool = TypeBool
    go TypeString = TypeString
    go TypeChar = TypeChar
    go TypeFloat = TypeFloat
    go TypeInt64 = TypeInt64
    go (TypeRecord fields tailVar) =
      let applied = [(name, go ty) | (name, ty) <- fields]
       in case tailVar >>= solvedTail of
            Just (TypeRecord more deeper) ->
              applyType subst (TypeRecord (sortFields (applied <> more)) deeper)
            -- A tail renamed rather than solved, which is what instantiating
            -- a scheme does. Without this a generalised tail would be shared
            -- by every use instead of fresh at each one.
            Just (TypeVar renamed) -> TypeRecord applied (Just renamed)
            -- A tail solved to a name says the whole record is that type:
            -- an open record met a declared one, and the fields in front
            -- are already its fields. See 'Compiler.Typecheck.Unify.unify'.
            Just named@TypeNamed {} -> go named
            _ -> TypeRecord applied tailVar
    -- A solved tail brings its own cases, so they join these and the whole
    -- thing is applied again. That is what collapses a chain of tails.
    go (TypeVariant cases tailVar) =
      let applied = [(name, go ty) | (name, ty) <- cases]
       in case tailVar >>= solvedTail of
            Just (TypeVariant more deeper) ->
              applyType subst (TypeVariant (sortFields (applied <> more)) deeper)
            -- A tail renamed rather than solved, which is what instantiating
            -- a scheme does. Without this a generalised tail would be shared
            -- by every use instead of fresh at each one.
            Just (TypeVar renamed) -> TypeVariant applied (Just renamed)
            -- The same as a record's: the variant is that declared type.
            Just named@TypeNamed {} -> go named
            -- Nothing else can be in a tail, so leave it as it is.
            _ -> TypeVariant applied tailVar
    go (TypeNamed name args) = TypeNamed name (map go args)
    go (TypeApply held args) = applyTo (go held) (map go args)
    go (TypeArray held) = TypeArray (go held)
    go TypeUnit = TypeUnit
    go (TypeFun from row to) = TypeFun (map go from) (applyRow subst row) (go to)
    go (TypeRow row) = TypeRow (applyRow subst row)
    -- What a tail is bound to, past every variable that only renames it. A
    -- triangular substitution can rename a tail more than once, so a rename
    -- is followed until it reaches a solution or a variable that has none.
    solvedTail var = case M.lookup var (substTypes subst) of
      Just (TypeVar next) -> Just (fromMaybe (TypeVar next) (solvedTail next))
      other -> other

-- | A type that still takes arguments, given them. A name takes them after
-- its own, which is what lets @f := Result<e>@ make @f<a>@ a
-- @Result<e, a>@. Anything else stays an application.
applyTo :: Type -> [Type] -> Type
applyTo held [] = held
-- Array is not a declared name, so given its argument it is an array again.
applyTo (TypeNamed name []) [one] | name == arrayName = TypeArray one
applyTo (TypeNamed name args) more =
  let (written, rows) = splitRows args in TypeNamed name (written <> more <> rows)
applyTo (TypeApply held args) more = TypeApply held (args <> more)
applyTo held more = TypeApply held more

-- | A name's arguments: the ones a program writes, and the hidden rows
-- after them.
splitRows :: [Type] -> ([Type], [Type])
splitRows args =
  let rows = reverse (takeWhile isRow (reverse args))
   in (take (length args - length rows) args, rows)
  where
    isRow TypeRow {} = True
    isRow _ = False

-- | @Array@ with its argument left off, which is what a class over a type
-- that takes one, such as @Functor@, has for an array: a name, so it can
-- stand where @List@ does.
arrayName :: TyName
arrayName = TyName (T.pack "Array")

-- | A type as something applied to its last @n@ arguments, and those
-- arguments: @List<Int>@ at one is @List@ and @[Int]@. 'Nothing' when it
-- does not have that many.
splitApplied :: Int -> Type -> Maybe (Type, [Type])
splitApplied n = \case
  TypeArray held | n == 1 -> Just (TypeNamed arrayName [], [held])
  TypeNamed name args
    | (written, rows) <- splitRows args,
      length written >= n ->
        Just (TypeNamed name (take (length written - n) written <> rows), drop (length written - n) written)
  TypeApply held args | length args >= n -> Just (applyTo held (take (length args - n) args), drop (length args - n) args)
  _ -> Nothing

applyRow :: Subst -> Row -> Row
applyRow subst = go
  where
    go RowEmpty = RowEmpty
    go (RowVar var) = maybe (RowVar var) (applyRow subst) (M.lookup var (substRows subst))
    go (RowExtend label args rest) =
      RowExtend label (map (applyType subst) args) (go rest)

-- | A quantified variable is not free, so the substitution must not reach it.
applyScheme :: Subst -> Scheme -> Scheme
applyScheme subst scheme =
  scheme {schemeType = applyType narrowed (schemeType scheme)}
  where
    narrowed =
      Subst
        { substTypes = foldr M.delete (substTypes subst) (schemeTypeVars scheme),
          substRows = foldr M.delete (substRows subst) (schemeRowVars scheme)
        }

-------------------------------------------------------------------------------
-- errors
-------------------------------------------------------------------------------

-- | Every error carries the span of the node that raised it, so a message can
-- point at the input the way 'Parser.renderParseError' does.
data TypeError
  = TypeMismatch Span Type Type
  | -- | A call that gives a function of known arity another number of
    -- arguments: how many it takes, how many are given, and its type.
    WrongArgumentCount Span Int Int Type
  | RowMismatch Span Row Row
  | OccursCheck Span TypeVarId Type
  | RowOccursCheck Span RowVarId Row
  | -- | A closed row cannot grow, so the label can never appear.
    MissingLabel Span Effect Row
  | -- | Unifying these rows would bind one tail twice.
    RecursiveRow Span Row Row
  | UnboundVariable Span Identifier
  | -- | The record has no such field. Records are closed, so this is known.
    NoSuchField Span Label Type
  | -- | A spread's record is still open once inference is over, so which
    -- fields it copies is not known.
    SpreadNotKnown Span Type
  | -- | The thing before the dot is not a record.
    NotARecord Span Label Type
  | -- | The thing being matched is not a variant.
    NotAVariant Span Type
  | -- | A record type's constructor with something other than the record
    -- written after it. @Coord { x: 1, y: 2 }@ names every field, and
    -- @Coord r@ would have to say which record @r@ is.
    RecordNotWritten Span TyName
  | -- | A closed shape where a declared record or variant is wanted. The
    -- first type is the name, and the second the shape. A declared type is
    -- nominal, so @{ x: 1, y: 2 }@ is not a @Coord@.
    ShapeIsNotNamed Span Type Type
  | -- | A record type built by its name without a field it declares.
    MissingField Span Type Label
  | -- | An @if@ with no @else@ whose @then@ gives something other than
    -- @()@, which is what the missing @else@ gives.
    IfWithoutElse Span Type
  | -- | A field's default that is not what the field holds: the record
    -- type, the field, what the field holds, and what the default is.
    DefaultMismatch Span TyName Label Type Type
  | -- | @==@ compares two scalars, and it has to know which where it is
    -- written. A record, a variant, a function and a type still unknown are
    -- all rejected here.
    NotComparable Span Type
  | -- | The same for the test effect's @equal@, which compares its two
    -- values the way @==@ does.
    EqualNotComparable Span Type
  | -- | The parser's resolve pass rejects this already.
    UnknownCase Span Label
  | UnknownType Span TyName
  | -- | The parser's resolve pass rejects this already, so it should not
    -- arise. The case keeps the lookup total.
    UnknownOperation Span Operation
  | -- | An effect at the entry point must be monomorphic, because the host
    -- cannot make a value of unknown type.
    PolymorphicBoundaryEffect Span Effect
  | -- | A binding of a file that performs where it is bound, and is not
    -- main: what it binds, its name, and an effect it performs. A function
    -- runs nothing until it is called, so only main and functions may.
    TopLevelPerforms Span Identifier Effect
  | -- | A binding said a variable where its body needs one type. The
    -- variable is what the signature wrote, and the type is what the body
    -- needs in its place.
    SignatureTooGeneral Span TyVar Type
  | -- | A variable of a signature is tied to something else: to another
    -- variable of the same signature, or to a type the scope around it
    -- already fixed. Either way the binding is not as general as it says.
    SignatureVariableTied Span TyVar
  | -- | An operation's own variable left the clause that sees it as rigid:
    -- in what the handle answers, in what it performs, or in a type from
    -- outside. Out there it would be one type, and inside it is any type.
    RigidEscapes Span TyVar
  | -- | A method used where its class's parameter is still not known, so
    -- nothing says which instance it means.
    MethodNeedsKnownType Span Identifier Type
  | -- | A method used at a type no instance in scope is for.
    NoInstance Span TyName Identifier Type
  | -- | An instance's method that performs. A use of a method has the
    -- class's type, which says nothing about effects, so the effect would
    -- go nowhere.
    MethodPerforms Span Identifier Row
  | -- | A recursive group with a constraint at a type one of its bindings'
    -- own type does not mention.
    AmbiguousConstraint Span TyName
  | -- | A binding whose signature does not write a constraint its body
    -- needs: its name, the class, and the variable as the signature wrote
    -- it.
    SignatureMissesConstraint Span Identifier TyName TyVar
  deriving (Eq, Ord, Show)

-------------------------------------------------------------------------------
-- the monad
-------------------------------------------------------------------------------

data InferState = InferState
  { -- | One counter for both namespaces. The ids never meet.
    isNextVar :: Int,
    isSubst :: Subst,
    -- | What each declared name stands for. Read only: unification needs it
    -- to see under a name.
    isTypes :: TypeTable,
    -- | The uses of a method, or of a binding with a constraint, whose
    -- instance is not chosen yet. See 'Pending'.
    isPending :: [Pending],
    -- | The uses a binding's own dictionary serves, each with the name of
    -- that dictionary's parameter.
    isClaimed :: [(Pending, Identifier)],
    -- | The uses an instance serves, each with that instance's binding and
    -- the uses its context needs, which serve the dictionaries it is given.
    isReduced :: M.Map Int (Identifier, [Int]),
    -- | Every use kept in this run, by its number, whatever became of it.
    isEvery :: M.Map Int Pending,
    -- | A dictionary a binding has through another it takes: the parameter
    -- it is read from, that parameter's class, and the superclasses from
    -- there to it, a field each.
    isVia :: M.Map Identifier (Identifier, TyName, [TyName]),
    -- | The dictionaries each binding with a constraint takes.
    isTakes :: Takes,
    -- | The uses of @+@, @<@ and the rest whose type was not known where
    -- they were written: an int or a float, or for @<@ also a character.
    -- See 'NumberUse'.
    isNumbers :: [NumberUse],
    -- | The variables that can only be an @Int@ or an @Int64@: a
    -- whole-number literal's, and any variable one has been made equal to.
    -- Unifying one with any other type fails at once, as if it were an
    -- @Int@.
    isIntegral :: S.Set TypeVarId,
    -- | Where each declared type's hidden rows go. Read only.
    isLayouts :: M.Map TyName Layout
  }

-- | A use of an operator that takes two ints or two floats, kept until its
-- type is known. A binding that would generalise the type makes it an int
-- instead, so @let twice x = x + x@ is a function of ints, and @x + 0.5@
-- anywhere in it would have made it one of floats.
data NumberUse = NumberUse
  { numberSpan :: Span,
    -- | Which types the use takes.
    numberClass :: NumberClass,
    numberType :: Type
  }

-- | What a number use takes.
data NumberClass
  = -- | @<@ and the rest: an int, an @Int64@, a float or a character.
    NumberOrders
  | -- | @+@, @-@, @*@ and @/@: an int, an @Int64@ or a float.
    NumberArithmetic
  | -- | A whole-number literal and @%@: an int or an @Int64@.
    NumberIntegral
  deriving (Eq)

-- | Say a variable can only be an @Int@ or an @Int64@.
markIntegral :: TypeVarId -> Infer ()
markIntegral var = Infer (modify' (\state -> state {isIntegral = S.insert var (isIntegral state)}))

isIntegralVar :: TypeVarId -> Infer Bool
isIntegralVar var = Infer (gets (S.member var . isIntegral))

-- | Run a check, and put everything back as it was when it fails.
trying :: Infer () -> Infer Bool
trying (Infer action) = Infer $ do
  saved <- get
  catchError (True <$ action) (\_ -> False <$ put saved)

-- | Keep a number use.
addNumberUse :: NumberUse -> Infer ()
addNumberUse use = Infer (modify' (\state -> state {isNumbers = use : isNumbers state}))

-- | The number uses kept so far, and none after.
takeNumberUses :: Infer [NumberUse]
takeNumberUses = Infer $ do
  kept <- gets isNumbers
  modify' (\state -> state {isNumbers = []})
  pure (reverse kept)

-- | Put back the number uses still kept.
putNumberUses :: [NumberUse] -> Infer ()
putNumberUses kept = Infer (modify' (\state -> state {isNumbers = reverse kept <> isNumbers state}))

-- | The dictionaries each binding with a constraint takes, by its name and
-- the span of what it binds: each parameter's name, and the class and the
-- variable it is for.
type Takes = M.Map (Identifier, Span) [(Identifier, TyName, TypeVarId)]

-- | A use that needs an instance, kept until its type is as known as it
-- will be.
--
-- A binding that generalises the type claims the use: its own dictionary
-- serves it. Otherwise, where the typed tree is made, the type is looked
-- up, and the instance for it serves it: one that was in scope where the
-- use was written.
data Pending = Pending
  { pendingId :: Int,
    pendingSpan :: Span,
    pendingUse :: Use,
    pendingClass :: TyName,
    -- | What the class's parameter is at this use.
    pendingType :: Type,
    -- | What each instance gives this use, by the type the instance is
    -- for: its binding of the method, or its dictionary. See
    -- 'instanceHead'.
    pendingInstances :: M.Map Text Identifier,
    -- | Which of those are in scope at the use.
    pendingInScope :: S.Set Identifier
  }

-- | What a use needs an instance for.
data Use
  = -- | A method, used by name.
    UseMethod Identifier
  | -- | The dictionary a binding with constraints, by its name, takes in
    -- this place.
    UseArgument Identifier Int
  | -- | A dictionary an instance's context needs, to serve a use of the
    -- name written.
    UseContext Identifier
  | -- | @==@ or @!=@ at a type not known where it is written: an @Eq@.
    UseCompare
  | -- | The test effect's @equal@, which compares the way @==@ does.
    UseEqual
  | -- | A superclass's dictionary, in an instance's dictionary, by the
    -- name the parser wrote there.
    UseSuper Identifier
  | -- | The dictionary a method's own constraint needs, at a use of the
    -- method, by the constraint's place: traverse's @Applicative f@.
    UseOwn Identifier Int
  deriving (Eq, Show)

-- | Keep a use, with a number of its own.
addPending :: (Int -> Pending) -> Infer Int
addPending make = do
  n <- nextVar
  let p = make n
  Infer (modify' (\state -> state {isPending = p : isPending state, isEvery = M.insert n p (isEvery state)}))
  pure n

-- | Number a use and remember it, without keeping it: the caller says what
-- becomes of it.
registerPending :: (Int -> Pending) -> Infer Pending
registerPending make = do
  n <- nextVar
  let p = make n
  Infer (modify' (\state -> state {isEvery = M.insert n p (isEvery state)}))
  pure p

-- | Put back the uses still kept, in the order they were met.
putPending :: [Pending] -> Infer ()
putPending kept = Infer (modify' (\state -> state {isPending = reverse kept}))

-- | Say an instance serves a use, and which uses serve its context.
recordReduced :: Int -> Identifier -> [Int] -> Infer ()
recordReduced n held subs = Infer (modify' (\state -> state {isReduced = M.insert n (held, subs) (isReduced state)}))

-- | What an instance serves so far, and none after.
takeReduced :: Infer (M.Map Int (Identifier, [Int]))
takeReduced = Infer $ do
  reduced <- gets isReduced
  modify' (\state -> state {isReduced = mempty})
  pure reduced

-- | Say a dictionary is read from another a binding takes.
recordVia :: Identifier -> (Identifier, TyName, [TyName]) -> Infer ()
recordVia name via = Infer (modify' (\state -> state {isVia = M.insert name via (isVia state)}))

-- | What is read from another dictionary so far, and none after.
takeVia :: Infer (M.Map Identifier (Identifier, TyName, [TyName]))
takeVia = Infer $ do
  via <- gets isVia
  modify' (\state -> state {isVia = mempty})
  pure via

-- | A use kept in this run, by its number.
pendingById :: Int -> Infer (Maybe Pending)
pendingById n = Infer (gets (M.lookup n . isEvery))

-- | Every kept use whose type is one of these variables, which a binding is
-- about to quantify. Each class and variable gets one dictionary, and the
-- uses it serves are claimed by it. What comes back is each dictionary, in
-- the order the uses first met it.
claimPending :: S.Set TypeVarId -> Infer [(Identifier, TyName, TypeVarId)]
claimPending vars = do
  kept <- Infer (gets isPending)
  zonked <- traverse (\p -> (,) p <$> zonkType (pendingType p)) (reverse kept)
  let mine = [(p, (pendingClass p, v)) | (p, TypeVar v) <- zonked, v `S.member` vars]
      keys = nubOrd (map snd mine)
  named <- traverse (\key -> (,) key . Identifier . T.pack . ("$dict" <>) . show <$> nextVar) keys
  let byKey = M.fromList named
      claimed = [(p, byKey M.! key) | (p, key) <- mine]
      taken = S.fromList (map (pendingId . fst) claimed)
  Infer $
    modify'
      ( \state ->
          state
            { isPending = filter (\p -> not (pendingId p `S.member` taken)) (isPending state),
              isClaimed = claimed <> isClaimed state
            }
      )
  pure [(name, cls, v) | ((cls, v), name) <- named]
  where
    nubOrd = go S.empty
      where
        go _ [] = []
        go seen (x : xs)
          | x `S.member` seen = go seen xs
          | otherwise = x : go (S.insert x seen) xs

-- | The uses claimed so far, and none after.
takeClaimed :: Infer [(Pending, Identifier)]
takeClaimed = Infer $ do
  claimed <- gets isClaimed
  modify' (\state -> state {isClaimed = []})
  pure claimed

-- | Say which dictionaries a binding takes.
recordTakes :: (Identifier, Span) -> [(Identifier, TyName, TypeVarId)] -> Infer ()
recordTakes key params =
  Infer (modify' (\state -> state {isTakes = M.insert key params (isTakes state)}))

-- | What every binding takes, so far, and none after.
takeTakes :: Infer Takes
takeTakes = Infer $ do
  taken <- gets isTakes
  modify' (\state -> state {isTakes = mempty})
  pure taken

-- | The uses kept so far, in the order they were met, and none after.
takePending :: Infer [Pending]
takePending = Infer $ do
  kept <- gets isPending
  modify' (\state -> state {isPending = []})
  pure (reverse kept)

newtype Infer a = Infer (ExceptT TypeError (State InferState) a)
  deriving newtype (Functor, Applicative, Monad)

runInfer :: TypeTable -> Infer a -> Either TypeError a
runInfer = runInferFrom 0

-- | The same, with the counter starting here. A scheme that comes from
-- another run keeps its own numbers, so a run that reads one has to start
-- past them: a fresh variable with a quantified one's number would be
-- renamed to itself for ever.
runInferFrom :: Int -> TypeTable -> Infer a -> Either TypeError a
runInferFrom start table (Infer action) =
  evalState (runExceptT action) (InferState start mempty table [] [] mempty mempty mempty mempty [] mempty (rowLayouts table))

-- | What a name stands for, as a surface type.
declaredType :: TyName -> Infer (Maybe ([TyVar], Ty))
declaredType name = Infer (gets (M.lookup name . isTypes))

-- | Throw an error. A whole-number literal whose type nothing settled is
-- an int by then, so a message names it as one.
throwType :: TypeError -> Infer a
throwType err = Infer $ do
  state <- get
  let ints = Subst (M.fromSet (const TypeInt) (isIntegral state)) mempty
      shown = applyType ints . applyType (isSubst state)
  throwError (mapErrorTypes shown err)

-- | Every type an error holds.
mapErrorTypes :: (Type -> Type) -> TypeError -> TypeError
mapErrorTypes f = \case
  TypeMismatch s a b -> TypeMismatch s (f a) (f b)
  WrongArgumentCount s wanted given t -> WrongArgumentCount s wanted given (f t)
  OccursCheck s v t -> OccursCheck s v (f t)
  NoSuchField s l t -> NoSuchField s l (f t)
  SpreadNotKnown s t -> SpreadNotKnown s (f t)
  NotARecord s l t -> NotARecord s l (f t)
  NotAVariant s t -> NotAVariant s (f t)
  ShapeIsNotNamed s a b -> ShapeIsNotNamed s (f a) (f b)
  MissingField s t l -> MissingField s (f t) l
  IfWithoutElse s t -> IfWithoutElse s (f t)
  DefaultMismatch s n l a b -> DefaultMismatch s n l (f a) (f b)
  NotComparable s t -> NotComparable s (f t)
  EqualNotComparable s t -> EqualNotComparable s (f t)
  SignatureTooGeneral s v t -> SignatureTooGeneral s v (f t)
  MethodNeedsKnownType s i t -> MethodNeedsKnownType s i (f t)
  NoInstance s c i t -> NoInstance s c i (f t)
  other -> other

-- | Run the handler on an error the action throws, to say it another way.
catchType :: Infer a -> (TypeError -> Infer a) -> Infer a
catchType (Infer action) handler = Infer (catchError action (\err -> let Infer handled = handler err in handled))

nextVar :: Infer Int
nextVar = Infer $ do
  n <- gets isNextVar
  modify' (\state -> state {isNextVar = n + 1})
  pure n

freshTypeVar :: Infer TypeVarId
freshTypeVar = TypeVarId <$> nextVar

freshRowVar :: Infer RowVarId
freshRowVar = RowVarId <$> nextVar

freshType :: Infer Type
freshType = TypeVar <$> freshTypeVar

-- | Give a pure term a fresh open tail, never 'RowEmpty'.
--
-- Two closed rows cannot merge, so @<io>@ would fail to unify with
-- @<writer>@ and sequencing two effects would break. Close the leftover tails
-- once, at the top level.
freshRow :: Infer Row
freshRow = RowVar <$> freshRowVar

currentSubst :: Infer Subst
currentSubst = Infer (gets isSubst)

-- | Add bindings to the substitution as they are.
--
-- The substitution is triangular: a binding's type can name a variable
-- bound after it, and 'applyType' follows each one it finds. Composing with
-- '<>' instead applies every new binding to every old one, so a block with n
-- bindings cost n squared, and a large one was most of a build.
extendSubst :: Subst -> Infer ()
extendSubst new =
  Infer
    ( modify'
        ( \state ->
            let old = isSubst state
             in state
                  { isSubst =
                      Subst
                        (M.union (substTypes new) (substTypes old))
                        (M.union (substRows new) (substRows old))
                  }
        )
    )

-- | Turn a signature into an inference type.
--
-- A signature carries no effect annotation, so an arrow inside one gets a
-- fresh open row. A declared name stays a name: unfolding it here would not
-- stop for a type that mentions itself.
fromSurface :: M.Map TyVar Type -> Ty -> Infer Type
fromSurface = fromSurfaceWith freshRow

-- | A method's type, the way its class writes it: every arrow in it has the
-- same row, fresh each time.
--
-- An instance's method performs nothing of its own (see
-- 'Compiler.Typecheck.pureMethod'), so whatever it performs comes from a
-- function it was given. A use of the method sees only the class's
-- signature, not the instance, so the signature has to say where those
-- effects go. One row for every arrow says they can happen at any
-- application, which is true of every instance. A fresh row per arrow, as
-- 'fromSurface' gives, would let @map (\\x -> perform say x) xs@ perform
-- nothing.
fromMethod :: M.Map TyVar Type -> Ty -> Infer Type
fromMethod assign written = do
  row <- freshRow
  fromSurfaceWith (pure row) assign written

-- A name in a signature takes its hidden rows from @arrowRow@ too, as its
-- arrows would if they were written out.
fromSurfaceWith :: Infer Row -> M.Map TyVar Type -> Ty -> Infer Type
fromSurfaceWith arrowRow =
  fromSurfaceVia freshType arrowRow (\name -> hiddenRows name >>= flip replicateM arrowRow)

-- | How many hidden rows a declared name takes.
hiddenRows :: TyName -> Infer Int
hiddenRows name = Infer (gets (maybe 0 lyTotal . M.lookup name . isLayouts))

-- | Types written in a declaration whose arrows take their rows from a
-- list, in order: the body of a type in @group@, or an effect's
-- operations with no group. A name of the group takes the whole list
-- @every@, and any other name the next rows it needs. See
-- 'Compiler.Types.Layout'.
fromRows :: S.Set TyName -> [Row] -> [Row] -> M.Map TyVar Type -> [Ty] -> Infer [Type]
fromRows group every start assign tys =
  evalStateT (traverse (fromSurfaceVia (lift freshType) next named assign) tys) start
  where
    next :: StateT [Row] Infer Row
    next = do
      rows <- get
      case rows of
        (row : rest) -> put rest >> pure row
        [] -> lift freshRow
    named name
      | S.member name group = pure every
      | otherwise = lift (hiddenRows name) >>= flip replicateM next

fromSurfaceVia :: (Monad m) => m Type -> m Row -> (TyName -> m [Row]) -> M.Map TyVar Type -> Ty -> m Type
fromSurfaceVia fresh arrowRow named assign = go
  where
    go = \case
      -- What the constraints say is the typechecker's to check, not the type's.
      TConstrained ty _ -> go ty
      TInt -> pure TypeInt
      TBool -> pure TypeBool
      TString -> pure TypeString
      TChar -> pure TypeChar
      TFloat -> pure TypeFloat
      TInt64 -> pure TypeInt64
      TRecord fields ->
        -- A written record type names every field it has, so it is closed.
        (\built -> TypeRecord (sortFields built) Nothing)
          <$> traverse (\(name, ty) -> (,) name <$> go ty) fields
      -- A written variant type names every case it has, so it is closed.
      TVariant cases ->
        (\built -> TypeVariant (sortFields built) Nothing)
          <$> traverse (\(name, ty) -> (,) name <$> go ty) cases
      TNamed name args -> do
        written <- traverse go args
        rows <- named name
        pure (TypeNamed name (written <> map TypeRow rows))
      TArray held -> TypeArray <$> go held
      TUnit -> pure TypeUnit
      TVar name -> maybe fresh pure (M.lookup name assign)
      TApply name args -> do
        held <- maybe fresh pure (M.lookup name assign)
        applyTo held <$> traverse go args
      TFun from to -> TypeFun <$> traverse go from <*> arrowRow <*> go to

-- | What a name stands for, as an inference type, with its arguments put in
-- for its parameters.
--
-- The arguments are already inference types, so they go straight into the
-- assignment 'fromSurface' reads. A parameter with no argument gets a fresh
-- variable, the same as any other free name in a signature.
unfold :: TyName -> [Type] -> Infer (Maybe Type)
unfold name args = do
  found <- declaredType name
  case found of
    Just (_, body) -> do
      typed <- fromDeclared name args [body]
      pure $ case typed of
        (ty : _) -> Just ty
        [] -> Nothing
    Nothing -> pure Nothing

-- | Types written inside the declaration of @name@, such as a case's
-- payload or a record's field, with the arguments of one use of it put in.
-- Their arrows take that use's hidden rows, so every use agrees on what a
-- function in it performs. See 'Compiler.Types.Layout'.
fromDeclared :: TyName -> [Type] -> [Ty] -> Infer [Type]
fromDeclared name args tys = do
  found <- declaredType name
  layout <- Infer (gets (M.lookup name . isLayouts))
  let params = maybe [] fst found
      (written, given) = splitRows args
      assign = M.fromList (zip (filter (not . isHiddenRow) params) written)
  case layout of
    Just (Layout group offset total) | total > 0 -> do
      rows <-
        if length given == total
          then pure [row | TypeRow row <- given]
          else replicateM total freshRow
      fromRows group rows (drop offset rows) assign tys
    _ -> traverse (fromSurface assign) tys

-- | Apply everything solved so far.
zonkType :: Type -> Infer Type
zonkType ty = flip applyType ty <$> currentSubst

zonkRow :: Row -> Infer Row
zonkRow row = flip applyRow row <$> currentSubst
