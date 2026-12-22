{-# LANGUAGE OverloadedStrings #-}

module Parser
  ( parseProgram,
    parseSyntax,
    Known (..),
    knownOf,
    parseImports,
    resolve,
    parseExpr,
    ParseError (..),
    ResolveError (..),
    resolveSpan,
    resolveMessage,
    renderParseError,
    builtinClasses,
    builtinInstances,
    withoutBuiltins,
  )
where

import Compiler.Print (comments)
import Compiler.Report (Colour (Plain), report, reportAt)
import Compiler.Types
  ( Arm (..),
    ClassDecl (..),
    Clause (..),
    Effect (..),
    EffectDecl (..),
    Expr (..),
    ExprF (..),
    Handler (..),
    Identifier (..),
    ImportDecl (..),
    ImportItem (..),
    ImportKind (..),
    InstanceDecl (..),
    Label (..),
    Lit (..),
    MemberComments (..),
    MethodSig (..),
    OpSig (..),
    Operation (..),
    PrimOp (..),
    Program (..),
    RecBinding (..),
    Span (..),
    TestDecl (..),
    TestKind (..),
    Ty (..),
    TyName (..),
    TyVar (..),
    TypeDecl (..),
    TypeDocs (..),
    TypeTable,
    baseName,
    builtinFunctions,
    builtinTypes,
    constructors,
    eqClass,
    expand,
    instanceBinding,
    instanceDictionary,
    isValue,
    mergeSpan,
    noDocs,
    ordClass,
    ordInstances,
    ownConstraints,
    preludeOffset,
    primOperandTypes,
    readFloat,
    substituteTy,
    superLabel,
    superName,
    testEffect,
    wildcardCase,
  )
import Compiler.Unit (freeVars, renameExpr, shiftMadeUp)
import Control.Monad (unless, when)
import Control.Monad.State (State, evalState, get, modify, put)
import Data.Char (digitToInt, isAlphaNum, isSpace)
import Data.Either (lefts, rights)
import Data.Foldable (toList, traverse_)
import Data.List (intercalate, nub, sortOn)
import Data.List.NonEmpty qualified as NE
import Data.Map qualified as M
import Data.Maybe (fromMaybe, listToMaybe, mapMaybe)
import Data.Set qualified as S
import Data.Text (Text)
import Data.Text qualified as T
import Text.Megaparsec hiding (Label, ParseError, State, label)
import Text.Megaparsec qualified as M
import Text.Megaparsec.Char
import Text.Megaparsec.Char.Lexer qualified as L

-- | The parser reads the declarations before the body, so it can carry what
-- they said. The state holds the cases that carry a unit, because those are
-- the constructors that take no argument, and the variant each case belongs
-- to, which is what says whether a match has an arm for every value.
type Parser = ParsecT Hint Text (State Known)

-- | What the parser knows of the cases in scope.
data Known = Known
  { -- | The cases that carry a unit, by the names the file uses.
    knownNullary :: S.Set Label,
    -- | Each case, by the name the file uses: the name the whole program
    -- knows it by, and every case of its variant by those names.
    knownVariants :: M.Map Label (Label, [Label]),
    -- | The cases that carry a unit, by the names the whole program knows
    -- them by.
    knownBare :: S.Set Label
  }

instance Semigroup Known where
  Known a b c <> Known a' b' c' = Known (a <> a') (b <> b') (c <> c')

instance Monoid Known where
  mempty = Known mempty mempty mempty

-- | What declarations say about their cases, where the file declares them.
knownOf :: [TypeDecl] -> Known
knownOf types =
  Known
    (nullaryCases types)
    (M.fromList [(c, (c, map fst cases)) | TypeDecl {tdType = TVariant cases} <- types, (c, _) <- cases])
    (nullaryCases types)

-- | A failure the parser raises itself, where megaparsec\'s own answer would
-- name the token and not the mistake.
data Hint
  = -- | A @let@ where a block cannot go. See 'letNotHere'.
    LetNeedsBrackets
  | -- | A message about this many characters from where it is raised, such
    -- as a whole match that has no arm for a value.
    Spanned Int String
  deriving (Eq, Ord, Show)

-- | The first line is the message and the rest go under it as notes, the
-- same shape 'syntaxError' reads out of megaparsec.
--
-- 'errorComponentLen' is what underlines the whole @let@ and not one letter
-- of it.
instance ShowErrorComponent Hint where
  showErrorComponent LetNeedsBrackets =
    unlines
      [ "a let needs brackets here",
        "A block is the whole program, what brackets hold, a match arm body"
          <> " or a handler clause body. Anywhere else the ; would be read as"
          <> " the separator of the block outside, so nothing would say where"
          <> " this block ends.",
        "Brackets say it: (let x = 1; x)"
      ]
  showErrorComponent (Spanned _ message) = message
  errorComponentLen LetNeedsBrackets = 3
  errorComponentLen (Spanned width _) = max 1 width

data ParseError
  = -- | The input is not a program. The span is what the parser stopped on,
    -- the first string is the message, and the rest go under it.
    Syntax Span String [String]
  | -- | The input parses but a name does not line up.
    Resolve ResolveError
  deriving (Eq, Ord, Show)

-- | Every one of these becomes a typechecker error once phase 2 lands, so
-- they carry a span from the start.
data ResolveError
  = DuplicateEffect Span Effect
  | DuplicateOperation Span Operation
  | UnknownOperation Span Operation
  | UnknownEffect Span Effect
  | MissingClause Span Effect Operation
  | ClauseNotInEffect Span Effect Operation
  | DuplicateClause Span Effect Operation
  | DuplicateType Span TyName
  | -- | Two variant types with a case of the same name. A constructor has to
    -- say which variant it belongs to on its own.
    DuplicateCase Span Label
  | -- | A record type with the name of a case. Its name is its constructor,
    -- so @Found { .. }@ could build either.
    RecordNamesACase Span TyName
  | UnknownCase Span Label
  | MissingArm Span Label
  | ArmNotInVariant Span Label
  | DuplicateArm Span Label
  | -- | A @_@ arm in a match whose cases no type declares, so nothing says
    -- which cases are left.
    WildcardUndeclared Span
  | -- | A case inside a pattern whose variant no type declares, so nothing
    -- says which values the arms after it get.
    CaseInPatternUndeclared Span
  | -- | A type alias that stands for itself, directly or through others.
    RecursiveType Span TyName
  | -- | A type no terminating program can produce a value of.
    UninhabitedType Span TyName
  | -- | @list<int>@ where nothing declares @list@.
    UnknownTypeName Span TyName
  | -- | @list<int, string>@ where @list@ takes one parameter. The numbers
    -- are how many it takes and how many were written.
    TypeArity Span TyName Int Int
  | -- | A file with imports was parsed on its own, with no files to read.
    ImportsNeedFiles Span
  | -- | A name the test effect has. Every program has that effect.
    ReservedName Span Text
  | -- | A type with the name of a built-in one, or a case with a name the
    -- built-in @option@ has.
    BuiltInName Span Text
  | -- | Two classes, or two methods of classes, with one name.
    DuplicateMethod Span Identifier
  | -- | A method whose type does not say where the class's parameter goes,
    -- so no use of it could say which instance it means.
    MethodMissesParameter Span TyName Identifier
  | -- | @instance Show Coord@ where no class @Show@ is declared.
    UnknownClass Span TyName
  | -- | A method with a constraint on its class's own variable:
    -- @class Sorted a { sort: List<a> -> List<a> where Ord a }@.
    MethodConstrainsItsClass Span TyName TyVar
  | -- | One type gives a variable different numbers of type arguments:
    -- @f<a> -> f@.
    VariableArity Span TyVar
  | -- | A constraint on a variable the type gives a different number of
    -- type arguments than the class's does: @Functor a@ with @a -> a@. The
    -- numbers are what the class gives and what the type does.
    ConstraintArity Span TyName TyVar Int Int
  | -- | A variable with type arguments where only a binding or a method
    -- may write one: in a type's or an operation's declaration.
    AppliedVariable Span TyVar
  | -- | @list<Int>@, where @List@ is declared: a type written in lower
    -- case, the old way.
    LowercaseType Span Text
  | -- | An instance whose type does not leave off as many type arguments
    -- as its class's variable takes. The number is the class's.
    InstanceArity Span TyName Ty Int
  | -- | An instance for a type that is not a built-in one or a declared
    -- record or variant, with a variable for each parameter.
    InstanceType Span TyName Ty
  | -- | An instance for a name that only stands for another type. It would
    -- be an instance for what the name stands for.
    InstanceForAlias Span TyName TyName
  | -- | Two instances of one class for one type.
    DuplicateInstance Span TyName Ty
  | -- | An instance every program has, written again: @Functor Option@.
    BuiltInInstance Span TyName Ty
  | -- | An instance without a method its class has.
    InstanceMissingMethod Span TyName Identifier
  | -- | An instance with a method its class does not have, or with one twice.
    InstanceExtraMethod Span TyName Identifier
  | -- | A signature's constraint on a variable its type does not have.
    ConstraintNotInType Span TyName TyVar
  | -- | A class that is its own superclass, directly or through others.
    SuperclassCycle Span TyName
  | -- | A field's default that names a value: a binding, or a built-in
    -- function. It would mean something else in another file.
    DefaultNamesValue Span Identifier
  | -- | A field's default that runs something, such as a call.
    DefaultNotValue Span Label
  deriving (Eq, Ord, Show)

-- | Where to point at in the input.
resolveSpan :: ResolveError -> Span
resolveSpan = \case
  DuplicateEffect s _ -> s
  DuplicateOperation s _ -> s
  UnknownOperation s _ -> s
  UnknownEffect s _ -> s
  MissingClause s _ _ -> s
  ClauseNotInEffect s _ _ -> s
  DuplicateClause s _ _ -> s
  DuplicateType s _ -> s
  DuplicateCase s _ -> s
  RecordNamesACase s _ -> s
  UnknownCase s _ -> s
  MissingArm s _ -> s
  ArmNotInVariant s _ -> s
  DuplicateArm s _ -> s
  WildcardUndeclared s -> s
  CaseInPatternUndeclared s -> s
  RecursiveType s _ -> s
  UninhabitedType s _ -> s
  UnknownTypeName s _ -> s
  TypeArity s _ _ _ -> s
  ImportsNeedFiles s -> s
  ReservedName s _ -> s
  BuiltInName s _ -> s
  DuplicateMethod s _ -> s
  MethodMissesParameter s _ _ -> s
  VariableArity s _ -> s
  MethodConstrainsItsClass s _ _ -> s
  ConstraintArity s _ _ _ _ -> s
  AppliedVariable s _ -> s
  LowercaseType s _ -> s
  InstanceArity s _ _ _ -> s
  UnknownClass s _ -> s
  InstanceType s _ _ -> s
  InstanceForAlias s _ _ -> s
  DuplicateInstance s _ _ -> s
  BuiltInInstance s _ _ -> s
  InstanceMissingMethod s _ _ -> s
  InstanceExtraMethod s _ _ -> s
  ConstraintNotInType s _ _ -> s
  SuperclassCycle s _ -> s
  DefaultNamesValue s _ -> s
  DefaultNotValue s _ -> s

resolveMessage :: ResolveError -> String
resolveMessage = \case
  DuplicateEffect _ (Effect e) -> "the effect " <> named e <> " is declared twice"
  DuplicateOperation _ (Operation o) -> "the operation " <> named o <> " is declared twice"
  UnknownOperation _ (Operation o) -> "no effect declares the operation " <> named o
  UnknownEffect _ (Effect e) -> "no effect named " <> named e <> " is declared"
  MissingClause _ (Effect e) (Operation o) ->
    "the handler for " <> named e <> " has no clause for " <> named o
  ClauseNotInEffect _ (Effect e) (Operation o) ->
    "the effect " <> named e <> " has no operation " <> named o
  DuplicateClause _ (Effect e) (Operation o) ->
    "the handler for " <> named e <> " has two clauses for " <> named o
  DuplicateType _ (TyName t) -> "the type " <> named t <> " is declared twice"
  DuplicateCase _ (Label c) -> "the case " <> named c <> " is declared twice"
  RecordNamesACase _ (TyName t) ->
    "the record type " <> named t <> " has the name of a case, so " <> named t <> " { .. } could build either"
  UnknownCase _ (Label c) -> "no variant declares the case " <> named c
  MissingArm _ (Label c) -> "the match has no arm for " <> named c
  ArmNotInVariant _ (Label c) -> "the variant has no case " <> named c
  DuplicateArm _ (Label c) -> "the match has two arms for " <> named c
  WildcardUndeclared _ -> "_ stands for the cases the match does not name, and no type declares these cases, so nothing says which are left"
  CaseInPatternUndeclared _ -> "a case in a pattern needs a type that declares its cases, so the arms after it know what is left"
  RecursiveType _ (TyName t) -> "the type " <> named t <> " stands for itself"
  UninhabitedType _ (TyName t) ->
    "nothing can be a "
      <> named t
      <> ". Every way of building one needs another first."
      <> " A variant with a case that stops, or a field behind a function,"
      <> " gives it somewhere to end"
  UnknownTypeName _ (TyName t) -> "no type named " <> named t <> " is declared"
  ImportsNeedFiles _ -> "this file imports another, so it has to be read with the files it imports"
  ReservedName _ n -> T.unpack n <> " is part of the effect test, which every program has"
  BuiltInName _ n
    | n `elem` ["Option", "Step", "Array", "Int", "Bool", "String", "Unit"] -> T.unpack n <> " is built in, so a program may not declare it"
    | n == "Eq" -> "Eq is built in: every type == can compare has it, and nothing declares it or an instance of it"
    | n `elem` ["Ord", "Functor", "Foldable", "Applicative", "Traversable"] -> T.unpack n <> " is built in, so a program may not declare it, only write instances of it"
    | n == "Ordering" -> "Ordering is built in, so a program may not declare it"
    | n `elem` ["Less", "Equal", "Greater"] -> T.unpack n <> " is a case of Ordering, which is built in"
    | n `elem` ["Some", "None"] -> T.unpack n <> " is a case of Option, which is built in"
    | n `elem` ["Done", "Waiting"] -> T.unpack n <> " is a case of Step, which is built in"
    -- What is left is a method with a built-in function's name.
    | otherwise -> T.unpack n <> " is a built-in function, so a method may not take its name"
  TypeArity _ (TyName t) wanted given ->
    named t
      <> " takes "
      <> howMany wanted "type argument"
      <> ", not "
      <> show given
  DuplicateMethod _ (Identifier m) -> "the method " <> named m <> " is declared twice"
  MethodMissesParameter _ (TyName c) (Identifier m) ->
    "the type of "
      <> named m
      <> " does not mention the parameter of "
      <> named c
      <> ", so no use of it could say which instance it means"
  UnknownClass _ (TyName c) -> "no class named " <> named c <> " is declared"
  MethodConstrainsItsClass _ (TyName c) (TyVar v) ->
    "a method's constraints are on its own variables, and "
      <> named v
      <> " is its class's: say "
      <> named c
      <> " "
      <> named v
      <> " after the class's where, as a class above it"
  VariableArity _ (TyVar v) ->
    "the type variable " <> named v <> " has a different number of type arguments in two places"
  ConstraintArity _ (TyName c) (TyVar v) wanted given ->
    named c
      <> " is for a type that takes "
      <> howMany wanted "type argument"
      <> ", and "
      <> named v
      <> " takes "
      <> show given
      <> " here"
  AppliedVariable _ (TyVar v) ->
    "only the type of a binding or a method can give the type variable " <> named v <> " type arguments"
  LowercaseType _ spelled ->
    "a type's name starts with a capital letter: " <> T.unpack (capitalised spelled) <> ", not " <> T.unpack spelled
  InstanceArity _ (TyName c) ty wanted ->
    "an instance of "
      <> named c
      <> " is for a type with its last "
      <> howMany wanted "type argument"
      <> " left off, and "
      <> spellTy ty
      <> " does not leave off that many"
  InstanceType _ (TyName c) ty ->
    "an instance of "
      <> named c
      <> " is for a built-in type, or a declared record or variant with a variable for each parameter, not "
      <> spellTy ty
  InstanceForAlias _ (TyName c) (TyName t) ->
    named t <> " only stands for another type, so an instance of " <> named c <> " for it would be one for that type"
  DuplicateInstance _ (TyName c) ty -> "there are two instances of " <> named c <> " for " <> spellTy ty
  BuiltInInstance _ (TyName c) ty -> spellTy ty <> " has an instance of " <> named c <> " already: every program has it"
  InstanceMissingMethod _ (TyName c) (Identifier m) -> "the instance of " <> named c <> " has no " <> named m
  InstanceExtraMethod _ (TyName c) (Identifier m) -> named c <> " has no method " <> named m <> " for this instance to give, or the instance gives it twice"
  SuperclassCycle _ (TyName c) -> "the class " <> named c <> " is its own superclass, through the ones it names"
  DefaultNamesValue _ (Identifier n) ->
    "a field's default can name only cases and its own parameters, not "
      <> named n
      <> ". It is copied to every record that leaves the field out, so it cannot use what is in scope where it is written"
  DefaultNotValue _ (Label f) ->
    "the default of "
      <> named f
      <> " has to be a value: a literal, a case, an array, a record or a lambda. It is copied to every record that leaves "
      <> named f
      <> " out, and runs nothing"
  ConstraintNotInType _ (TyName c) (TyVar v) ->
    named c <> " " <> T.unpack v <> " is about " <> T.unpack v <> ", and the type has no " <> T.unpack v
  where
    -- What a person wrote, without what linking added.
    named = T.unpack . baseName
    howMany 1 thing = "1 " <> thing
    howMany n thing = show n <> " " <> thing <> "s"

-- | The variables a written type mentions.
surfaceTyVars :: Ty -> S.Set TyVar
surfaceTyVars = \case
  TVar v -> S.singleton v
  TApply v args -> S.insert v (foldMap surfaceTyVars args)
  TNamed _ args -> foldMap surfaceTyVars args
  TArray held -> surfaceTyVars held
  TFun from to -> foldMap surfaceTyVars from <> surfaceTyVars to
  TRecord fields -> foldMap (surfaceTyVars . snd) fields
  TVariant cases -> foldMap (surfaceTyVars . snd) cases
  TConstrained ty constraints -> surfaceTyVars ty <> S.fromList (map snd constraints)
  _ -> mempty

-- | A type the way a source writes it, for a message.
spellTy :: Ty -> String
spellTy = \case
  TInt -> "Int"
  TBool -> "Bool"
  TString -> "String"
  TChar -> "Char"
  TFloat -> "Float"
  TInt64 -> "Int64"
  TUnit -> "Unit"
  TVar (TyVar v) -> T.unpack v
  TApply (TyVar v) args -> T.unpack v <> "<" <> intercalate ", " (map spellTy args) <> ">"
  TNamed (TyName n) [] -> T.unpack (baseName n)
  TNamed (TyName n) args -> T.unpack (baseName n) <> "<" <> intercalate ", " (map spellTy args) <> ">"
  TArray held -> "Array<" <> spellTy held <> ">"
  TFun from to -> "(" <> intercalate " -> " (map spellTy (from <> [to])) <> ")"
  TRecord fields -> "{ " <> intercalate ", " [T.unpack l <> ": " <> spellTy t | (Label l, t) <- fields] <> " }"
  TVariant cases -> "< " <> intercalate ", " [T.unpack l <> ": " <> spellTy t | (Label l, t) <- cases] <> " >"
  TConstrained ty constraints ->
    spellTy ty <> " where " <> intercalate ", " [T.unpack (baseName c) <> " " <> T.unpack v | (TyName c, TyVar v) <- constraints]

-- | Render an error against the input it came from. See "Compiler.Report".
renderParseError :: Text -> ParseError -> String
renderParseError source = \case
  Syntax at message notes -> report Plain source message [(at, "")] notes
  Resolve err -> reportAt Plain source (resolveSpan err) (resolveMessage err)

-- | Megaparsec\'s answer, as a span and the lines that go with it.
--
-- Only the first error is kept. Megaparsec reports the furthest it got, and
-- the ones after it are the same failure read a different way.
--
-- The span covers the token it stopped on, so a message underlines the word
-- and not one character of it. At the end of the input there is no token,
-- and \'Compiler.Report\' widens an empty span to one column.
syntaxError :: M.ParseErrorBundle Text Hint -> ParseError
syntaxError bundle = Syntax (Span at (at + width)) message notes
  where
    first = NE.head (M.bundleErrors bundle)
    at = M.errorOffset first
    width = case first of
      M.TrivialError _ (Just (M.Tokens found)) _ -> NE.length found
      M.FancyError _ fancy -> maximum (0 : map fancyWidth (S.toList fancy))
      _ -> 0
    fancyWidth = \case
      M.ErrorCustom hint -> errorComponentLen hint
      _ -> 0
    said = lines (M.parseErrorTextPretty first)
    (message, notes) = case said of
      (top : rest) -> (top, filter (not . null) rest)
      [] -> ("the input is not a program", [])

-- | Parse a whole program: the declarations, then one block.
--
-- This also resolves each @perform@ to the effect that declares its
-- operation, and checks the names. See 'resolve'. Move that into its own
-- pass when the typechecker arrives.
parseProgram :: Text -> Either ParseError (Program Span)
parseProgram input = do
  program <- parseSyntax mempty input
  case pImports program of
    (first : _) -> Left (Resolve (ImportsNeedFiles (idSpan first)))
    [] -> either (Left . Resolve) Right (resolve program)

-- | Parse a file and check nothing about its names.
--
-- The set is the cases with no payload that the file imports, under the
-- names it imports them as. A constructor in it takes no argument, the way
-- one the file declares does, so the parser has to know before it reads the
-- body. "Compiler.Load" reads the imports first to find out.
--
-- A type may come after the block has started. Its cases are known from
-- where it is written, so a case with no payload used above it would have
-- read the atom after it as its payload. When a type comes late, the file
-- is read again, knowing every type's cases from the start.
--
-- A match above a late type needs its cases too, to say whether it has an
-- arm for every value, and a file that does not parse is not read again. So
-- every line that starts with @type@ is read for its declaration first.
parseSyntax :: Known -> Text -> Either ParseError (Program Span)
parseSyntax imported input = do
  first <- once (imported <> ahead)
  let late = [t | t <- pTypes first, spanStart (tdSpan t) > spanStart (exprAnn (pBody first))]
  program <- if null late then pure first else once (imported <> ahead <> knownOf (pTypes first))
  maybe (Right program) Left (looseExpression input program)
  where
    builtin = knownOf builtinTypes
    once known =
      case evalState (runParserT (spaceConsumer *> programParser <* eof) "input" input) (builtin <> known) of
        Left err -> Left (syntaxError err)
        Right program -> Right program {pTypes = [t {tdDocs = (tdDocs t) {docsOwn = docAbove (spanStart (tdSpan t))}} | t <- pTypes program]}
    -- The @--@ lines right above a type, with nothing else on the line
    -- @type@ is on but @export@, and no blank line between.
    docAbove at = case reverse (T.splitOn "\n" (T.take at input)) of
      (partial : above)
        | T.strip partial `elem` ["", "export"] -> reverse (map T.strip (takeWhile (("--" `T.isPrefixOf`) . T.stripStart) above))
      _ -> []
    ahead =
      knownOf
        [ t
        | line <- T.splitOn "\n" input,
          Just declared <- [T.stripPrefix "type " line *> Just line <|> (T.stripPrefix "export " line >>= \rest -> T.stripPrefix "type " rest *> Just rest)],
          Right t <- [evalState (runParserT (typeDeclParser <* many anySingle) "input" (lineAndAfter line declared)) (builtin <> imported)]
        ]
    -- The declaration may go over several lines, so it is read from where
    -- its line starts to the end of the file. A type written with @export@
    -- is read from its @type@.
    lineAndAfter line declared = T.drop (T.length line - T.length declared) (snd (T.breakOn line input))

-- | An expression a binding of the file took in, that starts at the left
-- edge of a line.
--
-- A declaration ends where the next one starts, and an expression may go
-- over several lines, so @let x = f@ and then @g 1@ on the next line reads
-- as @let x = f g 1@. A file holds declarations only, and a line that
-- starts at the left edge starts one, so an expression there is one that
-- was meant to stand alone. The layout 'Compiler.Print' gives never puts
-- one there.
looseExpression :: Text -> Program Span -> Maybe ParseError
looseExpression input program =
  case sortOn spanStart [s | (from, e) <- declared, s <- toList e, spanStart s > from, spanEnd s > spanStart s, atEdge (spanStart s)] of
    [] -> Nothing
    (first : _) ->
      let widest = maximum [spanEnd s | (_, e) <- declared, s <- toList e, spanStart s == spanStart first]
       in Just (Syntax (Span (spanStart first) widest) "a file holds only declarations, and a line that starts at the left edge starts one, so this expression goes in a binding: what a program runs is let main = .." [])
  where
    -- A span with nothing in it is where the parser put something that
    -- was not written, such as the () of an if with no else, and it may
    -- start the next line.
    --
    -- What each binding and test binds, and where it starts. A name with
    -- an @\@@ is one the parser made for an instance, which is not
    -- written where its span says.
    declared = chain (pBody program) <> [(spanStart (testSpan t), testBody t) | t <- pTests program]
    chain (Expr at body) = case body of
      Let (Identifier held) _ bound rest
        | T.elem '@' held -> chain rest
        | otherwise -> (spanStart at, bound) : chain rest
      LetRec group rest ->
        [(spanStart at, rbBody b) | b <- group, not (T.elem '@' (identifierText (rbName b)))] <> chain rest
      _ -> []
    identifierText (Identifier n) = n
    -- Where each line that has something at its left edge starts.
    edges =
      S.fromList
        [ at
        | (at, line) <- zip (scanl (\n l -> n + T.length l + 1) 0 ls) ls,
          at > 0,
          Just (c, _) <- [T.uncons line],
          not (isSpace c)
        ]
    ls = T.splitOn "\n" input
    atEdge at = S.member at edges

-- | The imports at the top of a file, and nothing after them.
parseImports :: Text -> Either ParseError [ImportDecl]
parseImports input =
  case evalState (runParserT (spaceConsumer *> many importParser) "input" input) mempty of
    Left err -> Left (syntaxError err)
    Right imports -> Right imports

-- | The classes every program has, and their instances for the built-in
-- types, written the way a program writes them. 'builtinClasses' and
-- 'builtinInstances' read it once.
--
-- Eq and Ord are made in "Compiler.Types", because Ord's instances need
-- nothing this text could not say but came first. These four are written
-- here because an instance for an array is a loop.
--
-- An array is built in halves, joined, so a map over one copies each value
-- about log n times and not n times, the way the egg's arrays always were.
preludeSource :: Text
preludeSource =
  T.unlines
    [ "class Functor f { map: (a -> b) -> f<a> -> f<b> }",
      "class Foldable t {",
      "  fold_left: (b -> a -> b) -> b -> t<a> -> b,",
      "  fold_right: (a -> b -> b) -> b -> t<a> -> b",
      "}",
      "class Applicative f where Functor f { pure: a -> f<a>, apply: f<a -> b> -> f<a> -> f<b> }",
      "class Traversable t where Functor t, Foldable t {",
      "  traverse: (a -> f<b>) -> t<a> -> f<t<b>> where Applicative f",
      "}",
      "instance Functor Option {",
      "  map f o = match o with { Some x -> Some (f x), None -> None }",
      "}",
      "instance Foldable Option {",
      "  fold_left f start o = match o with { Some x -> f start x, None -> start },",
      "  fold_right f start o = match o with { Some x -> f x start, None -> start }",
      "}",
      "instance Applicative Option {",
      "  pure x = Some x,",
      "  apply of ox = match of with { Some f -> map f ox, None -> None }",
      "}",
      "instance Traversable Option {",
      "  traverse f o = match o with { Some x -> map (\\y -> Some y) (f x), None -> pure None }",
      "}",
      "instance Functor Array {",
      "  map f xs = (",
      "    let rec build low high =",
      "      if high - low == 0 then []",
      "      else if high - low == 1 then match get xs low with { Some x -> [f x], None -> [] }",
      "      else (let middle = low + (high - low) / 2; append (build low middle) (build middle high));",
      "    build 0 (size xs)",
      "  )",
      "}",
      "instance Foldable Array {",
      "  fold_left f start xs = (",
      "    let rec go i acc =",
      "      if i == size xs then acc",
      "      else go (i + 1) (match get xs i with { Some x -> f acc x, None -> acc });",
      "    go 0 start",
      "  ),",
      "  fold_right f start xs = (",
      "    let rec go i acc =",
      "      if i < 0 then acc",
      "      else go (i - 1) (match get xs i with { Some x -> f x acc, None -> acc });",
      "    go (size xs - 1) start",
      "  )",
      "}",
      "instance Traversable Array {",
      "  traverse f xs = (",
      "    let rec build low high =",
      "      if high - low == 0 then pure []",
      "      else if high - low == 1 then",
      "        match get xs low with { Some x -> map (\\y -> [y]) (f x), None -> pure [] }",
      "      else (",
      "        let middle = low + (high - low) / 2;",
      "        apply (map (\\a -> \\b -> append a b) (build low middle)) (build middle high)",
      "      );",
      "    build 0 (size xs)",
      "  )",
      "}"
    ]

-- | 'preludeSource' read: its classes, and its instances, each with the
-- bindings that are it, to go at the top of a block the way Ord's do.
--
-- A span in it would point into a file that is not there, so each one is
-- moved to before the start of any file: below zero, where nothing is
-- shown and the cache does not move it. Each still has a place of its own,
-- because the dictionary pass tells two uses of a method apart by where
-- they are. The two nodes of each instance that hold the rest of the block
-- have the rest's span.
prelude :: ([ClassDecl], [(InstanceDecl, Expr Span -> Expr Span)])
prelude = case parseSyntax mempty preludeSource of
  Left err -> error ("the prelude does not parse: " <> show err)
  Right program ->
    ( [c {cdSpan = nowhere, cdMethods = [m {msSpan = nowhere} | m <- cdMethods c]} | c <- pClasses program],
      zip [i {inSpan = nowhere} | i <- pInstances program] (pieces (renameExpr (shiftMadeUp under) (fmap below (pBody program))))
    )
  where
    nowhere = Span 0 0
    -- The names the parser made up from a place move with it.
    under = preludeOffset
    below (Span from to) = Span (from + under) (to + under)
    -- Each instance is a group of its methods and then its dictionary.
    pieces = \case
      Expr _ (LetRec group (Expr _ (Let dictionary said record rest))) ->
        (\after -> Expr (exprAnn after) (LetRec group (Expr (exprAnn after) (Let dictionary said record after)))) : pieces rest
      _ -> []

-- | Every class every program has.
builtinClasses :: [ClassDecl]
builtinClasses = [eqClass, ordClass] <> fst prelude

-- | Every instance every program has, each with the bindings that are it.
builtinInstances :: [(InstanceDecl, Expr Span -> Expr Span)]
builtinInstances = ordInstances <> snd prelude

-- | A block without the instances every program has at its top: what a
-- program wrote.
withoutBuiltins :: Expr a -> Expr a
withoutBuiltins e = case exprBody e of
  LetRec group rest | any ((`elem` builtinNames) . rbName) group -> withoutBuiltins rest
  Let held _ _ rest | held `elem` builtinNames -> withoutBuiltins rest
  _ -> e
  where
    builtinNames = [held | (i, _) <- builtinInstances, held <- inDictionary i : map snd (inMethods i)]

-- | Parse declarations and then one block, the way brackets hold one: its
-- statements split by @;@. A file holds declarations only, so this is not
-- a file. A @perform@ cannot resolve without a declaration, so this rejects
-- one that has none.
parseExpr :: Text -> Either ParseError (Expr Span)
parseExpr input = do
  program <- case evalState (runParserT (spaceConsumer *> declaredBlock <* eof) "input" input) (knownOf builtinTypes) of
    Left err -> Left (syntaxError err)
    Right program -> Right program
  withoutBuiltins . pBody <$> either (Left . Resolve) Right (resolve program)
  where
    declaredBlock = do
      declared <- many (Left <$> typeDeclParser <|> Right . Left <$> effectDeclParser <|> Right . Right <$> classDeclParser)
      let types = lefts declared
      modify (<> knownOf types)
      body <- blockParser
      pure
        Program
          { pImports = [],
            pTypes = types,
            pDecls = lefts (rights declared),
            pClasses = rights (rights declared),
            pInstances = [],
            pBody = body,
            pExports = [],
            pTests = [],
            pEntry = True
          }

-------------------------------------------------------------------------------
-- lexer
-------------------------------------------------------------------------------

spaceConsumer :: Parser ()
spaceConsumer =
  L.space space1 (L.skipLineComment "--") (L.skipBlockComment "{-" "-}")

lexeme :: Parser a -> Parser a
lexeme = L.lexeme spaceConsumer

symbol :: Text -> Parser Text
symbol = L.symbol spaceConsumer

-- | Words that cannot be an identifier.
keywords :: [Text]
keywords =
  [ "let",
    "import",
    "export",
    "test",
    "property",
    "bench",
    "in",
    "handle",
    "with",
    "perform",
    "effect",
    "return",
    "rec",
    "and",
    "type",
    "class",
    "instance",
    "where",
    "match",
    "if",
    "then",
    "else",
    "true",
    "false",
    "not",
    "length",
    "take",
    "drop"
  ]

identifierChar :: Parser Char
identifierChar = alphaNumChar <|> char '_' <|> char '\''

-- | Match one keyword. A longer word that starts with it does not match.
keyword :: Text -> Parser ()
keyword word = lexeme (try (string word *> notFollowedBy identifierChar))

-- | Match a name that is not a keyword.
--
-- A name starts in lower case or with an underscore. A capital starts a
-- constructor instead, which is what tells @Ok 1@ from an application.
name :: Parser Text
name = lexeme (try (nameParser >>= reject))
  where
    nameParser = T.cons <$> (lowerChar <|> char '_') <*> takeWhileP Nothing isTail
    isTail c = isAlphaNumChar c || c == '_' || c == '\''
    isAlphaNumChar c = c `elem` (['a' .. 'z'] <> ['A' .. 'Z'] <> ['0' .. '9'])
    reject word
      | word `elem` keywords = fail ("keyword " <> T.unpack word <> " is not a name")
      | otherwise = pure word

identifier :: Parser Identifier
identifier = Identifier <$> name

-- | @Ok@. A constructor, told from a name by its first letter.
constructor :: Parser Label
constructor =
  lexeme (Label <$> (T.cons <$> upperChar <*> takeWhileP Nothing isTail))
  where
    isTail c = c `elem` (['a' .. 'z'] <> ['A' .. 'Z'] <> ['0' .. '9'] <> "_'")

effect :: Parser Effect
effect = Effect <$> name

operation :: Parser Operation
operation = Operation <$> name

integer :: Parser Int
integer = lexeme (wholeNumber 9223372036854775807)

-- | Digits, up to a bound. A number past it is an error and not a number
-- that wrapped: the widest a literal can be is an Int64.
wholeNumber :: Integer -> Parser Int
wholeNumber bound = do
  n <- L.decimal
  if n > bound then fail "a number past 64 bits" else pure (fromInteger n)

-- | @-42@: a minus with a number straight after it, and no space between.
--
-- Only where an expression starts, which is the first thing an application
-- reads. An argument cannot be one, so @n -1@ is still @n@ take away one,
-- and a negative argument is written @f (-1)@.
negativeInteger :: Parser Int
negativeInteger = negate <$> (try (char '-' <* lookAhead digitChar) *> lexeme (wholeNumber 9223372036854775808))

-- | @1.5@, @0.25@, @1e3@ or @2.5E-7@: digits with a fraction, an exponent
-- or both. Digits alone are an int. The text is read the way @parse_float@
-- reads it, so a literal and a parsed float with the same digits are the
-- same float.
--
-- Hidden from what an error says is expected: a float starts the way an int
-- does, and the int's "integer" already says so.
floatLiteral :: Parser Double
floatLiteral = hidden . lexeme . try $ do
  whole <- some digitChar
  fraction <- optional (try ((:) <$> char '.' <*> some digitChar))
  power <- optional . try $ do
    e <- char 'e' <|> char 'E'
    sign <- optional (char '+' <|> char '-')
    digits <- some digitChar
    pure (e : maybe "" pure sign <> digits)
  case (fraction, power) of
    (Nothing, Nothing) -> empty
    _ -> maybe empty pure (readFloat (T.pack (whole <> fromMaybe "" fraction <> fromMaybe "" power)))

-- | @-1.5@, the way 'negativeInteger' reads @-42@.
negativeFloat :: Parser Double
negativeFloat = negate <$> (try (char '-' <* lookAhead digitChar) *> floatLiteral)

-- | @"text"@, with the usual escapes. 'L.charLiteral' reads one character of
-- Haskell-style source, which is what @\n@ and @\"@ need.
stringLiteral :: Parser String
stringLiteral = lexeme (char '"' *> manyTill literalCharacter (char '"'))

-- | @'a'@: one character, with the escapes a string has. An identifier
-- may hold @'@ only after its first character, so nothing else starts so.
characterLiteral :: Parser Char
characterLiteral = lexeme (char '\'' *> literalCharacter <* char '\'')

-- | One character of a literal: @\u{e9}@, one to six hex digits that name
-- a code point, or what 'L.charLiteral' reads. A surrogate, or a value past
-- @10FFFF@, is no character, so it is refused where it is written.
literalCharacter :: Parser Char
literalCharacter = codePoint <|> L.charLiteral
  where
    codePoint = do
      _ <- try (string "\\u{")
      digits <- some hexDigitChar <?> "the hex digits of a code point"
      _ <- char '}' <?> "} after at most six hex digits"
      let value = foldl (\n d -> n * 16 + toInteger (digitToInt d)) 0 digits
      if length digits > 6 || value > 0x10FFFF
        then fail ("\\u{" <> digits <> "} is past 10FFFF, the last code point")
        else
          if value >= 0xD800 && value <= 0xDFFF
            then fail ("\\u{" <> digits <> "} is a surrogate, which is half of a UTF-16 pair and no character")
            else pure (toEnum (fromInteger value))

-------------------------------------------------------------------------------
-- spans
-------------------------------------------------------------------------------

-- | Record the input range that one node covers.
--
-- The end offset is taken after the trailing whitespace, so it is where the
-- next token starts. That is good enough to point at an error and costs
-- nothing to collect.
spanned :: Parser (ExprF (Expr Span)) -> Parser (Expr Span)
spanned parser = do
  start <- getOffset
  body <- parser
  end <- getOffset
  pure (Expr (Span start end) body)

-------------------------------------------------------------------------------
-- types
-------------------------------------------------------------------------------

-- | @Int -> Unit@. The arrow goes to the right.
--
-- A type's name starts with a capital letter, the built-in ones too, and a
-- type variable starts in lower case. So the spelling says which a name is,
-- and nothing has to ask what is declared.
-- | A binding's signature: a type, and the constraints it needs after
-- @where@, each a class and a variable: @a -> String where Describe a@.
signatureParser :: Parser Ty
signatureParser = do
  ty <- typeParser
  -- A comma after a constraint may start the next method of a class, so a
  -- constraint after a comma is tried and given back if it is not one.
  constraints <- option [] (keyword "where" *> ((:) <$> constraintParser <*> many (try (symbol "," *> constraintParser))))
  pure (if null constraints then ty else TConstrained ty constraints)
  where
    constraintParser = do
      at <- getOffset
      cls <- TyName <$> typeName at
      var <- typeParamParser
      pure (cls, var)

-- | @A -> B -> C@ is one function of two parameters. A function that
-- answers a function writes the answer in brackets: @A -> (B -> C)@.
typeParser :: Parser Ty
typeParser = atomTypeParser >>= arrowsAfter

-- | The arrows after a type's first part, if there are any: @A -> B -> C@
-- is a function of two arguments, and @A -> (B -> C)@ one of one argument
-- that answers a function.
arrowsAfter :: Ty -> Parser Ty
arrowsAfter first = do
  rest <- many (symbol "->" *> atomTypeParser)
  pure $ case rest of
    [] -> first
    _ -> TFun (first : init rest) (last rest)

atomTypeParser :: Parser Ty
atomTypeParser =
  choice
    [ between (symbol "(") (symbol ")") typeParser,
      TRecord <$> braces (fieldTypeParser `sepEndBy` symbol ","),
      TVariant <$> angles (caseTypeParser `sepEndBy` symbol ","),
      appliedType
    ]
  where
    -- @List<Int>@. Angles after a name are its arguments, and angles at the
    -- start of a type are a variant, so the two never read the same way.
    appliedType =
      typeVariable <|> do
        Label spelled <- constructor
        args <- option [] (angles (typeParser `sepEndBy1` symbol ","))
        pure (toType spelled args)
    toType "Int" [] = TInt
    toType "Bool" [] = TBool
    toType "String" [] = TString
    toType "Char" [] = TChar
    toType "Float" [] = TFloat
    toType "Int64" [] = TInt64
    toType "Unit" [] = TUnit
    toType "Array" [held] = TArray held
    toType other args = TNamed (TyName other) args
    -- A variable with angles after it is given type arguments: @f<a>@,
    -- where @f@ stands for a type that takes them.
    typeVariable = do
      spelled <- name
      args <- option [] (angles (typeParser `sepEndBy1` symbol ","))
      pure (if null args then TVar (TyVar spelled) else TApply (TyVar spelled) args)

-- | A name with its first letter a capital, for a message about a type
-- written in lower case.
capitalised :: Text -> Text
capitalised = T.concat . map (\part -> T.toUpper (T.take 1 part) <> T.drop 1 part) . T.splitOn "_"

angles :: Parser a -> Parser a
angles = between (symbol "<") (symbol ">")

-- | @Ok : int@, one case of a variant type, or @Nil@ for one that carries
-- nothing.
--
-- A case with no payload carries a unit, and @: unit@ is what it means. The
-- arm that reads it already needs no pattern, so this is the same shorthand
-- at the other end.
caseTypeParser :: Parser (Label, Ty)
caseTypeParser = do
  held <- constructor
  ty <- option TUnit (symbol ":" *> typeParser)
  pure (held, ty)

-- | @x : int@, one field of a record type.
fieldTypeParser :: Parser (Label, Ty)
fieldTypeParser = do
  field <- (,) <$> fieldLabel <* symbol ":" <*> typeParser
  at <- getOffset
  defaulted <- optional (lookAhead (operatorSymbol "="))
  case defaulted of
    Just () -> failAt at defaultsOnlyHere
    Nothing -> pure field

fieldLabel :: Parser Label
fieldLabel = Label <$> name

-- | What goes between a field label and what it holds.
--
-- @:@ everywhere: in a record type, in a record value, and in a field
-- pattern. So @:@ says a label holds this, and @=@ binds a name and does
-- nothing else.
fieldSeparator :: Parser ()
fieldSeparator = () <$ symbol ":"

-------------------------------------------------------------------------------
-- declarations
-------------------------------------------------------------------------------

-- | The declarations a file holds, and nothing else.
--
-- A type and an effect are told apart by the keyword each starts with, so
-- neither has to come first. The two lists keep the order the source gave
-- them, and 'Compiler.Print' puts them back where they were.
--
-- A file that binds @main@ is a program, and @main@ is what it runs. Its
-- block ends with @main@, written nowhere, so nothing after the parser has
-- to know where the value came from. A file that binds no @main@ is a
-- library, and its block ends with a @()@ written nowhere.
programParser :: Parser (Program Span)
programParser = do
  imports <- many importParser
  marked <- many (exportable (Left <$> typeDeclParser <|> Right . Left <$> effectDeclParser <|> Right . Right <$> classDeclParser))
  let declared = map fst marked
      types = lefts declared
  imported <- get
  put (imported <> knownOf types)
  (block, items) <- topBlockParser
  let entry = bindsMain block
      body = if entry then endWithMain block else block
  pure
    Program
      { pImports = imports,
        pTypes = types <> [t | TopType t <- items],
        pDecls = lefts (rights declared) <> [e | TopEffect e <- items],
        pClasses = rights (rights declared) <> [c | TopClass c <- items],
        pInstances = [i | TopInstance i <- items],
        pBody = body,
        pExports = [at | (_, Just at) <- marked] <> [at | TopExport at <- items],
        pTests = [t | TopTest t <- items],
        pEntry = entry
      }
  where
    -- A declaration before the block, with @export@ in front or not. The
    -- word is read only when a declaration follows it, so @export let@
    -- is left for the block.
    exportable p = do
      exported <- option False (True <$ try (keyword "export" <* lookAhead (keyword "type" <|> keyword "effect" <|> keyword "class")))
      at <- getOffset
      x <- p
      endOfDeclaration
      pure (x, if exported then Just at else Nothing)
    main = Identifier "main"
    bindsMain (Expr _ body) = case body of
      Let held _ _ rest -> held == main || bindsMain rest
      LetRec group rest -> any ((== main) . rbName) group || bindsMain rest
      _ -> False
    -- The @()@ 'topBlockParser' put at the end becomes @main@, with the same
    -- empty span, so the printer still writes nothing there.
    endWithMain (Expr at body) = Expr at $ case body of
      Let held said bound rest -> Let held said bound (endWithMain rest)
      LetRec group rest -> LetRec group (endWithMain rest)
      Lit LUnit -> Var main
      other -> other

-- | A declaration ends where the next one starts, so nothing follows it.
-- A @;@ splits the statements of a block, and a file is not a block.
endOfDeclaration :: Parser ()
endOfDeclaration = do
  at <- getOffset
  -- Hidden, so an error after a declaration does not say a ; would do.
  found <- optional (hidden (symbol ";"))
  case found of
    Just _ -> failAt at "a declaration needs no ;: a ; only splits the statements of a block"
    Nothing -> pure ()

-- | @import "./list.hnd" (list, Cons, Nil, length as size)@
--
-- @as@ is a word only here, so a program can still bind a name @as@. A name
-- and what it is called here are the same kind of name: a constructor
-- stays a constructor.
--
-- A lower case name may say which namespace it means, with the keyword that
-- declares that kind of name: @type list@, @effect state@, @perform get@ or
-- @let size@.
importParser :: Parser ImportDecl
importParser = do
  start <- getOffset
  exported <- option False (True <$ try (keyword "export" <* lookAhead (keyword "import")))
  keyword "import"
  pathStart <- getOffset
  path <- stringLiteral
  pathEnd <- getOffset
  items <- parensList itemParser
  end <- getOffset
  endOfDeclaration
  pure (ImportDecl (Span start end) path (Span pathStart pathEnd) items exported)
  where
    parensList item = between (symbol "(") (symbol ")") (item `sepEndBy` symbol ",")
    itemParser = do
      start <- getOffset
      (kind, written, same) <-
        choice
          [ (\(Label l) -> (Nothing, l, (\(Label a) -> a) <$> constructor)) <$> constructor,
            -- A type's name is capitalised, so @type Point@ names one.
            (\(Label l) -> (Just KindType, l, (\(Label a) -> a) <$> constructor)) <$> (try (keyword "type" *> lookAhead upperChar) *> constructor),
            (\k n -> (k, n, name)) <$> optional kindParser <*> name
          ]
      alias <- optional (keyword "as" *> same)
      end <- getOffset
      pure (ImportItem (Span start end) kind written alias)
    kindParser =
      choice
        [ KindType <$ keyword "type",
          KindEffect <$ keyword "effect",
          KindOperation <$ keyword "perform",
          KindValue <$ keyword "let"
        ]

-- | The cases a declaration gives a unit payload.
--
-- A constructor in that set takes no argument, so @unify TyInt ty@ applies
-- @unify@ to two things rather than making a @TyInt@ that carries @ty@. Every
-- other constructor takes the atom after it, which is what a case nothing
-- declares needs.
nullaryCases :: [TypeDecl] -> S.Set Label
nullaryCases types =
  S.fromList
    [ held
    | TypeDecl {tdType = TVariant cases} <- types,
      (held, TUnit) <- cases
    ]

-- | @type point = { x : int, y : int }@, or @type list<a> = ..@.
--
-- A parameter is a lower case name, the same lexical class the body reads it
-- as. Angles are the same brackets a variant type uses, and there is no
-- ambiguity: these come after the name being declared.
typeDeclParser :: Parser TypeDecl
typeDeclParser = do
  start <- getOffset
  source <- getInput
  keyword "type"
  at <- getOffset
  tdName <- TyName <$> typeName at
  tdParams <- option [] (angles (typeParamParser `sepEndBy1` symbol ","))
  _ <- symbol "="
  (tdType, tdDefaults, inList) <- declaredBody
  end <- getOffset
  let tdDocs = case inList of
        Just (members, closing) -> memberComments (T.take (closing - start) source) [(member, from - start) | (member, from) <- members]
        Nothing -> noDocs
  pure TypeDecl {tdSpan = Span start end, tdName, tdParams, tdType, tdDefaults, tdDocs, tdFile = Nothing}
  where
    -- A record the declaration writes at its top may give a field a
    -- default: @look: String = ""@. A record inside another type may not,
    -- and 'fieldTypeParser' says so.
    --
    -- A record or a variant at the top also keeps where each of its fields
    -- or cases starts, and where its bracket closes, for the comments
    -- between them.
    declaredBody = do
      at <- getOffset
      written <- optional (listed "{" "}" defaultedField)
      case written of
        Nothing -> do
          cases <- optional (listed "<" ">" placedCase)
          case cases of
            Nothing -> (,[],Nothing) <$> typeParser
            Just (placed, closing) -> do
              let variant = TVariant [held | (_, held) <- placed]
                  members = [(member, from) | (from, (Label member, _)) <- placed]
              whole <- arrowsAfter variant
              pure $ case whole of
                TFun {} -> (whole, [], Nothing)
                _ -> (variant, [], Just (members, closing))
        Just (fields, closing) -> do
          let record = TRecord [(label, ty) | (_, label, ty, _) <- fields]
              defaults = [(label, value) | (_, label, _, Just value) <- fields]
              members = [(member, from) | (from, Label member, _, _) <- fields]
          whole <- arrowsAfter record
          case whole of
            TFun {}
              | null defaults -> pure (whole, [], Nothing)
              | otherwise -> failAt at defaultsOnlyHere
            _ -> pure (record, defaults, Just (members, closing))
    listed open close one = do
      _ <- symbol open
      entries <- one `sepEndBy` symbol ","
      closing <- getOffset
      _ <- symbol close
      pure (entries, closing)
    placedCase = (,) <$> getOffset <*> caseTypeParser
    defaultedField = do
      from <- getOffset
      label <- fieldLabel
      _ <- symbol ":"
      ty <- typeParser
      value <- optional (operatorSymbol "=" *> exprParser)
      pure (from, label, ty, value)

-- | The comments of a declared record's fields or a variant's cases, from
-- the text of the declaration up to its closing bracket, and where each
-- field or case starts in it.
--
-- A comment on a line of its own goes with the field after it, so one
-- between @type T =@ and @{ first@ is the first field's, and one after the
-- last field stays at the closing bracket. A comment after something on
-- its line goes with the field that line is in.
memberComments :: Text -> [(Text, Int)] -> TypeDocs
memberComments segment members =
  TypeDocs
    { docsOwn = [],
      docsMembers =
        [ (member, MemberComments (lead i from) (ending i))
        | (i, (member, from)) <- zip [0 :: Int ..] members
        ],
      docsClosing = laid (T.length segment) [c | (c, Nothing, Nothing) <- placed],
      docsLength = T.length segment
    }
  where
    starts = map snd members
    placed =
      [ (c, owner, endOf)
      | c@(at, _) <- comments segment,
        let endOfLine = not (T.all (\ch -> ch == ' ' || ch == '\t') (T.takeWhileEnd (/= '\n') (T.take at segment))),
        let before = [i | (i, from) <- zip [0 ..] starts, from < at],
        let after = [i | (i, from) <- zip [0 ..] starts, from > at],
        let endOf = if endOfLine && not (null before) then Just (last before) else Nothing,
        let owner = if endOf == Nothing then listToMaybe after else Nothing
      ]
    mine i = [c | (c, Just j, _) <- placed, j == i]
    -- The comments in front of a field, with a blank line where the source
    -- had one. A blank line before the first field's first comment is
    -- dropped: that one starts the list.
    lead i from = (if i == 0 then dropWhile T.null else id) (laid from (mine i))
    laid from cs =
      concat [["" | blankBefore at] <> [T.pack text] | (at, text) <- cs]
        <> ["" | blankBefore from, not (null cs) || from < T.length segment]
    ending i = case [T.pack text | ((_, text), _, Just j) <- placed, j == i] of
      [] -> Nothing
      found -> Just (T.unwords found)
    -- Whether a blank line is right before this offset, past the comma or
    -- bracket in front of a field.
    blankBefore at =
      let text = T.dropWhileEnd (\ch -> ch == ' ' || ch == '\t') (T.take at segment)
          text' = case T.unsnoc text of
            Just (rest, ch) | ch `elem` [',', '{', '<'] -> rest
            _ -> text
       in T.count "\n" (T.takeWhileEnd (\ch -> ch == ' ' || ch == '\t' || ch == '\n' || ch == '\r') text') >= 2

-- | Where a field's default may go, for a message about one written
-- anywhere else.
defaultsOnlyHere :: String
defaultsOnlyHere = "only a field of the record a type declaration names can have a default: type Thing = { look: String = \"\" }"

typeParamParser :: Parser TyVar
typeParamParser = TyVar <$> name

-- | The name a type declaration gives: it starts with a capital.
typeName :: Int -> Parser Text
typeName at =
  (\(Label n) -> n)
    <$> constructor <|> do
      spelled <- name
      failAt at ("a type's name starts with a capital letter: type " <> T.unpack (capitalised spelled) <> ", not type " <> T.unpack spelled)

-- | @effect console { print_int : int -> unit, read : unit -> int }@, or
-- @effect error<e> { throw : e -> a }@ with parameters.
--
-- A parameter becomes an argument the effect row carries, the same way a
-- type's parameter becomes an argument of its name.
--
-- The separator is a comma, the one every other list in the language uses.
-- A semicolon separates the statements of a block and nothing else.
effectDeclParser :: Parser EffectDecl
effectDeclParser = do
  start <- getOffset
  keyword "effect"
  edName <- effect
  edParams <- option [] (angles (typeParamParser `sepEndBy1` symbol ","))
  edOps <- braces (opSigParser `sepEndBy1` symbol ",")
  end <- getOffset
  pure EffectDecl {edSpan = Span start end, edName, edParams, edOps, edFile = Nothing}

-- | @class Show a { show: a -> String }@. Its methods are listed the way an
-- effect's operations are, and its name is a type's.
classDeclParser :: Parser ClassDecl
classDeclParser = do
  start <- getOffset
  keyword "class"
  at <- getOffset
  cdName <- TyName <$> typeName at
  cdParam <- typeParamParser
  cdSupers <- option [] (keyword "where" *> (superParser cdParam `sepBy1` symbol ","))
  cdMethods <- braces (methodSigParser `sepEndBy1` symbol ",")
  end <- getOffset
  pure ClassDecl {cdSpan = Span start end, cdName, cdParam, cdSupers, cdMethods, cdFile = Nothing}
  where
    -- A superclass is about the class's own parameter.
    superParser param = do
      at <- getOffset
      cls <- TyName <$> typeName at
      v <- typeParamParser
      if v == param
        then pure cls
        else failAt at "a superclass is about the class's own parameter"
    methodSigParser = do
      from <- getOffset
      msName <- identifier
      _ <- symbol ":"
      -- A method may have constraints of its own, on its own variables:
      -- traverse's Applicative f.
      msType <- signatureParser
      to <- getOffset
      pure MethodSig {msSpan = Span from to, msName, msType}

-- | @instance Show Coord { show c = .. }@, as the list that says what it is
-- and the @let rec@ group its methods are. Each method is written the way a
-- binding is, with at least one parameter, because a group binds functions.
-- Its signature comes from the class, in 'resolve'.
instanceParser :: Parser (InstanceDecl, Expr Span -> ExprF (Expr Span))
instanceParser = do
  start <- getOffset
  keyword "instance"
  at <- getOffset
  inClass <- TyName <$> typeName at
  inType <- atomTypeParser
  inContext <- option [] (keyword "where" *> (constraintParser `sepBy1` symbol ","))
  methods <- braces (method inType `sepEndBy1` symbol ",")
  end <- getOffset
  -- The dictionary is a record of the methods, bound after them.
  let dictionary = instanceDictionary inClass inType
      whole = Span start end
      record = Expr whole (Record [(Label m, Expr whole (Var (rbName b))) | (Identifier m, b) <- methods])
  pure
    ( InstanceDecl {inSpan = whole, inClass, inType, inContext, inMethods = [(m, rbName b) | (m, b) <- methods], inDictionary = dictionary},
      \rest -> LetRec (map snd methods) (Expr (Span end (spanEnd (exprAnn rest))) (Let dictionary Nothing record rest))
    )
  where
    constraintParser = do
      at <- getOffset
      cls <- TyName <$> typeName at
      var <- typeParamParser
      pure (cls, var)
    method ty = do
      held <- identifier
      rbParams <- some identifier
      _ <- symbol "="
      rbBody <- exprParser
      pure (held, RecBinding {rbName = instanceBinding held ty, rbSignature = Nothing, rbParams, rbBody})

opSigParser :: Parser OpSig
opSigParser = do
  start <- getOffset
  opName <- operation
  _ <- symbol ":"
  opParam <- atomTypeParser
  _ <- symbol "->"
  opResult <- typeParser
  end <- getOffset
  pure OpSig {opSpan = Span start end, opName, opParam, opResult}

braces :: Parser a -> Parser a
braces = between (symbol "{") (symbol "}")

-------------------------------------------------------------------------------
-- expressions
-------------------------------------------------------------------------------

-- | An expression. A binding is not one: see 'blockParser'.
--
-- The first three take the rest of the input as their body, so they cannot
-- be an operand. Write brackets around one to put it in an expression.
exprParser :: Parser (Expr Span)
exprParser =
  choice
    [ letNotHere,
      lambdaParser,
      handleParser,
      matchParser,
      ifParser,
      orParser
    ]

-- | @match e with { Ok x -> this, Err s -> that }@, or a match on a value:
-- @match n with { 0 -> "none", 1 -> "one", other -> "many" }@.
--
-- The first arm settles which of the two it is, and every other arm has to
-- agree. A match on a value is an @if@ chain over @==@ by the time anything
-- else sees it, so 'Match' in the tree is always a match on a variant.
matchParser :: Parser (Expr Span)
matchParser = do
  start <- getOffset
  keyword "match"
  subject <- exprParser
  keyword "with"
  arms <- braces (rawArmParser `sepEndBy1` symbol ",")
  end <- getOffset
  buildMatch (Span start end) subject arms

-- | One arm, before the kind of the match is settled. Each carries the
-- offset it starts at, so a complaint points at the arm and not at the
-- brace.
data RawArm
  = -- | @Ok x -> body@, or @Ok { left: 0 } -> body@. The pattern is kept
    -- whole, because several arms may name one case and the group is what
    -- becomes a single 'Arm'.
    CaseArm Int Label (Maybe Pattern) (Expr Span)
  | -- | @0 -> body@. The literal is an expression, because it becomes the
    -- right hand side of an @==@.
    LiteralArm Int (Expr Span) (Expr Span)
  | -- | @other -> body@. This one matches whatever is left.
    DefaultArm Int Pattern (Expr Span)

rawArmOffset :: RawArm -> Int
rawArmOffset = \case
  CaseArm offset _ _ _ -> offset
  LiteralArm offset _ _ -> offset
  DefaultArm offset _ _ -> offset

rawArmParser :: Parser RawArm
rawArmParser = do
  offset <- getOffset
  choice
    [ caseArmParser offset,
      do
        literal <- literalPatternParser
        _ <- symbol "->"
        LiteralArm offset literal <$> blockParser,
      do
        pattern <- patternParser
        _ <- symbol "->"
        DefaultArm offset pattern <$> blockParser
    ]

-- | @Ok x -> body@, @Ok { left, right } -> body@, @Ok { left: 0 } -> body@,
-- or @Nil -> body@.
--
-- The payload pattern is optional, because a case that carries a unit has
-- nothing worth naming.
caseArmParser :: Int -> Parser RawArm
caseArmParser offset = do
  armCase <- constructor
  payload <- optional patternParser
  _ <- symbol "->"
  CaseArm offset armCase payload <$> blockParser

-- | Turn the arms into a tree, or say why they are not a match.
buildMatch :: Span -> Expr Span -> [RawArm] -> Parser (Expr Span)
buildMatch ann subject arms = do
  known <- get
  case traverse (armPat known) arms of
    -- Every case the arms name is declared, so the arms can be checked
    -- against every value the subject could be. A @_@ goes last.
    Just pats@(PCon {} : _)
      | all isCaseArm (init arms) -> do
          sequence_
            [ failOver (rawArmOffset arm) (spanEnd (exprAnn (rawArmBody arm))) "this arm can never run: the arms above take every value it could"
            | (i, arm) <- zip [0 ..] arms,
              not (useful (siblingsIn known) [[p] | p <- take i pats] [pats !! i])
            ]
          case missingValue (siblingsIn known) [[p] | p <- pats] 1 of
            Just [w] -> failOver (spanStart ann) (spanEnd ann) ("this match has no arm for " <> renderWitness known w)
            _ -> pure ()
          checkedMatch ann subject arms
    _ -> uncheckedMatch ann subject arms

-- | The arms of a match as patterns, when every case they name is declared.
rawArmBody :: RawArm -> Expr Span
rawArmBody = \case
  CaseArm _ _ _ body -> body
  LiteralArm _ _ body -> body
  DefaultArm _ _ body -> body

-- | Complain about everything from one offset to another, which has already
-- gone past.
failOver :: Int -> Int -> String -> Parser a
failOver from to message = do
  setOffset from
  customFailure (Spanned (to - from) message)

isCaseArm :: RawArm -> Bool
isCaseArm = \case
  CaseArm {} -> True
  _ -> False

armPat :: Known -> RawArm -> Maybe Pat
armPat known = \case
  CaseArm _ c payload _ -> PCon <$> canonical known c <*> maybe (Just PAny) (patOf known) payload
  DefaultArm _ (PName _ (Identifier "_")) _ -> Just PAny
  _ -> Nothing

-- | A match whose cases are declared, checked already: no arm is never run,
-- and some arm takes every value. So the last arm for a case may test, and
-- what it does not take is a value nothing can be.
checkedMatch :: Span -> Expr Span -> [RawArm] -> Parser (Expr Span)
checkedMatch ann subject arms = case last arms of
  DefaultArm _ _ body -> do
    let named = caseArms (Just body) (init arms)
    pure (Expr ann (Match subject (named <> [Arm wildcardCase (Identifier "_") body])))
  _ -> pure (Expr ann (Match subject (caseArms Nothing arms)))
  where
    caseArms fallback raw =
      [ oneCase (withFallback fallback group)
      | group <- groupByCase [(offset, held, payload, body) | CaseArm offset held payload body <- raw]
      ]
    withFallback (Just body) (armCase, entries)
      | (offset, _, payload, _) <- last entries,
        maybe False refutable payload =
          (armCase, entries <> [(offset, armCase, Nothing, body)])
    withFallback _ group = group
    oneCase (armCase, entries) =
      let held = bindFor ann entries
          final = last entries
          ending = case final of
            (_, _, Just p, _) | refutable p -> armStep held final (never ann)
            _ -> armTaken held final
       in Arm {armCase, armBind = held, armBody = foldr (armStep held) ending (init entries)}

-- | Where a match's arms leave nothing: a function that calls itself. The
-- checks say no value gets here, and it has every type, so the arm it ends
-- has the type the others have.
never :: Span -> Expr Span
never ann =
  Expr ann (LetRec [RecBinding loop Nothing [unit] (at (App (at (Var loop)) [at (Var unit)]))] (at (App (at (Var loop)) [at (Lit LUnit)])))
  where
    at = Expr ann
    loop = madeUp "never" ann
    unit = madeUp "neverunit" ann

-- | The cases in the order they were first written, each with its arms in
-- the order they were written.
groupByCase :: [(Int, Label, Maybe Pattern, Expr Span)] -> [(Label, [(Int, Label, Maybe Pattern, Expr Span)])]
groupByCase entries =
  [ (held, [entry | entry@(_, c, _, _) <- entries, c == held])
  | held <- foldr keep [] [c | (_, c, _, _) <- entries]
  ]
  where
    keep c seen = if c `elem` seen then seen else c : seen

-- | One arm that binds a plain name keeps it, so a match written the way it
-- always was lowers the way it always did. Anything else needs a name of
-- its own for the arms of the case to share.
bindFor :: Span -> [(Int, Label, Maybe Pattern, Expr Span)] -> Identifier
bindFor _ [(_, _, Just (PName _ held), _)] = held
bindFor _ ((offset, _, _, _) : _) = generated (Span offset offset)
bindFor ann [] = generated ann

-- | An arm that tests runs its body only when every test holds, and hands
-- what is left to the arms after it.
--
-- The pattern binds around the @if@ and not inside it, because a test
-- reads what the pattern bound. The arms after it sit in the same
-- bindings, and each one binds its own names again.
armStep :: Identifier -> (Int, Label, Maybe Pattern, Expr Span) -> Expr Span -> Expr Span
armStep held entry@(_, _, payload, body) rest = case payload of
  -- A case in the pattern is a match inside a match, and each match
  -- that fails goes on to the arms after this one. Those arms are a
  -- function of a unit, so they are written once however many places
  -- can fail.
  Just p
    | holdsCase p ->
        let at = patternSpan p
            miss = madeUp "else" at
         in Expr
              at
              ( Let
                  miss
                  Nothing
                  (Expr at (Lambda [(madeUp "unit" at, Nothing)] rest))
                  (tryPattern miss held p body)
              )
  Just p
    | Just condition <- patternTests (Expr (patternSpan p) (Var held)) p ->
        bindPattern
          (Expr (patternSpan p) (Var held))
          p
          (Expr (patternSpan p) (If condition body rest))
  _ -> armTaken held entry

-- | One arm's body, with everything its pattern names bound around it. An
-- arm that binds the name the case already uses needs nothing.
armTaken :: Identifier -> (Int, Label, Maybe Pattern, Expr Span) -> Expr Span
armTaken held (_, _, payload, body) = case payload of
  Just (PName _ h) | h == held -> body
  Just p -> bindPattern (Expr (patternSpan p) (Var held)) p body
  Nothing -> body

-------------------------------------------------------------------------------
-- which values a match's arms take
-------------------------------------------------------------------------------

-- $coverage
--
-- Whether a match has an arm for every value, and whether every arm can
-- run, is the matrix check of Maranget's "Warnings for pattern matching".
-- A row is the patterns of one arm and a column one place in the value.
-- A case carries one payload, so taking a case apart puts its payload
-- where it was, and a record puts its fields there.

-- | A pattern as the check sees it.
data Pat
  = PAny
  | PCon Label Pat
  | PLiteral Lit
  | PRecord [(Label, Pat)]

-- | A value no arm takes, to name in a message.
data Witness
  = WAny
  | WCon Label Witness
  | WLiteral Lit
  | WRecord [(Label, Witness)]

-- | The name the whole program knows a case by, when it is declared.
canonical :: Known -> Label -> Maybe Label
canonical known c = fst <$> M.lookup c (knownVariants known)

-- | Every case of the variant a case belongs to.
siblingsIn :: Known -> Label -> Maybe [Label]
siblingsIn known c = M.lookup c table
  where
    table = M.fromList [(own, every) | (own, every) <- M.elems (knownVariants known)]

patOf :: Known -> Pattern -> Maybe Pat
patOf known = \case
  PName _ _ -> Just PAny
  PLit _ (Expr _ (Lit LUnit)) -> Just PAny
  PLit _ (Expr _ (Lit l)) -> Just (PLiteral l)
  PLit _ _ -> Just PAny
  PFields _ fields -> PRecord <$> traverse (\(f, p) -> (,) f <$> patOf known p) fields
  PCase _ c payload _ -> PCon <$> canonical known c <*> maybe (Just PAny) (patOf known) payload

-- | Rows taken apart at a case: each row for that case, with its payload in
-- front, and each row that takes anything there.
specialiseCase :: Label -> [[Pat]] -> [[Pat]]
specialiseCase c = mapMaybe $ \case
  PCon c' p : rest | c' == c -> Just (p : rest)
  PAny : rest -> Just (PAny : rest)
  _ -> Nothing

specialiseLiteral :: Lit -> [[Pat]] -> [[Pat]]
specialiseLiteral l = mapMaybe $ \case
  PLiteral l' : rest | l' == l -> Just rest
  PAny : rest -> Just rest
  _ -> Nothing

specialiseRecord :: [Label] -> [[Pat]] -> [[Pat]]
specialiseRecord labels = mapMaybe $ \case
  PRecord fields : rest -> Just ([fromMaybe PAny (lookup f fields) | f <- labels] <> rest)
  PAny : rest -> Just (map (const PAny) labels <> rest)
  _ -> Nothing

-- | The rows that take anything in the first place, without it.
defaultRows :: [[Pat]] -> [[Pat]]
defaultRows = mapMaybe $ \case
  PAny : rest -> Just rest
  _ -> Nothing

-- | What the rows' first places hold: the cases, the literals and the
-- record fields.
heads :: [[Pat]] -> ([Label], [Lit], [Label])
heads rows =
  ( nub [c | PCon c _ : _ <- rows],
    nub [l | PLiteral l : _ <- rows],
    nub [f | PRecord fields : _ <- rows, (f, _) <- fields]
  )

-- | Every value the first place can hold, when the rows name all of them.
complete :: (Label -> Maybe [Label]) -> [Label] -> [Lit] -> Maybe (Either [Label] [Bool])
complete siblings cases literals = case cases of
  (c : _) | Just every <- siblings c, all (`elem` cases) every -> Just (Left every)
  _
    | LBool True `elem` literals, LBool False `elem` literals -> Just (Right [True, False])
    | otherwise -> Nothing

-- | Whether a row takes a value the rows above it do not.
useful :: (Label -> Maybe [Label]) -> [[Pat]] -> [Pat] -> Bool
useful siblings rows = \case
  [] -> null rows
  PCon c p : rest -> useful siblings (specialiseCase c rows) (p : rest)
  PLiteral l : rest -> useful siblings (specialiseLiteral l rows) rest
  PRecord fields : rest ->
    let (_, _, inRows) = heads rows
        labels = nub (map fst fields <> inRows)
     in useful siblings (specialiseRecord labels rows) ([fromMaybe PAny (lookup f fields) | f <- labels] <> rest)
  PAny : rest ->
    let (cases, literals, labels) = heads rows
     in if not (null labels)
          then useful siblings (specialiseRecord labels rows) (map (const PAny) labels <> rest)
          else case complete siblings cases literals of
            Just (Left every) -> any (\c -> useful siblings (specialiseCase c rows) (PAny : rest)) every
            Just (Right bools) -> any (\b -> useful siblings (specialiseLiteral (LBool b) rows) rest) bools
            Nothing -> useful siblings (defaultRows rows) rest

-- | A value of this many places that no row takes, if there is one.
missingValue :: (Label -> Maybe [Label]) -> [[Pat]] -> Int -> Maybe [Witness]
missingValue siblings rows width
  | width == 0 = if null rows then Just [] else Nothing
  | not (null labels) = do
      found <- missingValue siblings (specialiseRecord labels rows) (length labels + width - 1)
      let (fields, rest) = splitAt (length labels) found
      Just (WRecord (zip labels fields) : rest)
  | otherwise = case complete siblings cases literals of
      Just (Left every) ->
        listToMaybe
          [ WCon c inner : rest
          | c <- every,
            Just (inner : rest) <- [missingValue siblings (specialiseCase c rows) width]
          ]
      Just (Right bools) ->
        listToMaybe
          [ WLiteral (LBool b) : rest
          | b <- bools,
            Just rest <- [missingValue siblings (specialiseLiteral (LBool b) rows) (width - 1)]
          ]
      Nothing -> do
        rest <- missingValue siblings (defaultRows rows) (width - 1)
        let first = case cases of
              (c : _)
                | Just every <- siblings c,
                  (left : _) <- [d | d <- every, d `notElem` cases] ->
                    WCon left WAny
              _
                | [LBool b] <- literals -> WLiteral (LBool (not b))
                | otherwise -> WAny
        Just (first : rest)
  where
    (cases, literals, labels) = heads rows

-- | A value no arm takes, the way a pattern writes it.
renderWitness :: Known -> Witness -> String
renderWitness known = go
  where
    go = \case
      WAny -> "_"
      WCon c WAny | S.member c (knownBare known) -> spelled c
      WCon c inner -> spelled c <> " " <> inside inner
      WLiteral l -> show l
      WRecord fields -> case [(f, w) | (f, w) <- fields, not (isAny w)] of
        [] -> "_"
        written -> "{ " <> intercalate ", " [spelled f <> ": " <> go w | (f, w) <- written] <> " }"
    inside w = case w of
      WCon c WAny | S.member c (knownBare known) -> go w
      WCon {} -> "(" <> go w <> ")"
      _ -> go w
    isAny = \case
      WAny -> True
      _ -> False
    spelled (Label l) = T.unpack (baseName l)

-- | A match whose cases are not all declared, or a match on a value. The
-- last arm for a case has to take every value of it, because nothing says
-- what else the case could hold.
uncheckedMatch :: Span -> Expr Span -> [RawArm] -> Parser (Expr Span)
uncheckedMatch ann subject arms = case arms of
  (CaseArm {} : _)
    -- @_@ last stands for every case the arms before it do not name. The
    -- resolve pass knows the declaration, so it is what makes those arms.
    | DefaultArm offset pattern body <- last arms -> case pattern of
        PName _ (Identifier "_") -> do
          named <- caseArmsOf (Just body) (init arms)
          pure (Expr ann (Match subject (named <> [Arm wildcardCase (Identifier "_") body])))
        _ ->
          failAt
            offset
            "the last arm of a match on cases may be _, for the cases it does not name, and it binds nothing"
    | otherwise -> Expr ann . Match subject <$> caseArmsOf Nothing arms
  _ -> valueMatch (init arms) (last arms)
  where
    -- Several arms may name one case, and the group becomes one 'Arm' whose
    -- body tries each pattern in turn. So a case still has exactly one arm by
    -- the time anything else looks, which is what the check that every case
    -- has an arm and the machine both read.
    --
    -- When the match ends in @_@, a case whose arms all test goes on to the
    -- body of the @_@ for what they leave, as though it were written as the
    -- case's last arm. It is the same expression, spans and all, which is
    -- how 'Compiler.Print' knows not to write it out.
    caseArmsOf fallback raw = do
      grouped <- traverse onlyCase raw
      traverse (oneCase . withFallback fallback) (groupByCase grouped)

    withFallback (Just body) (armCase, entries)
      | (offset, _, payload, _) <- last entries,
        maybe False refutable payload =
          (armCase, entries <> [(offset, armCase, Nothing, body)])
    withFallback _ group = group

    onlyCase (CaseArm offset held payload body) = pure (offset, held, payload, body)
    onlyCase other = mixed (rawArmOffset other)

    -- One case. The arms before the last have to test something, or nothing
    -- after them could run, and the last has to test nothing, or the case
    -- would have values no arm matches.
    oneCase (armCase, entries) = do
      let (earlier, final) = (init entries, last entries)
      traverse_ mustTest earlier
      mustNotTest final
      let held = bindFor ann entries
      pure
        Arm
          { armCase,
            armBind = held,
            armBody = foldr (armStep held) (armTaken held final) earlier
          }

    mustTest (offset, _, payload, _)
      | maybe False refutable payload = pure ()
      | otherwise =
          failAt
            offset
            "this arm takes every value of its case, so nothing after it can run"

    mustNotTest (offset, _, payload, _)
      | maybe False refutable payload =
          failAt
            offset
            "the last arm for a case has to take every value of it, so it cannot test one"
      | otherwise = pure ()

    -- A case in a pattern needs an arm after it for what it does not
    -- match, and the last arm of a match on a value has none.
    noCase offset pattern
      | holdsCase pattern =
          failAt
            offset
            "a case in a pattern can only be in an arm that names a case, with an arm for the same case after it"
      | otherwise = pure ()

    mixed offset =
      failAt
        offset
        "a match takes arms of one kind: every arm names a case, or every arm is a value"

    -- Everything before the last arm is a test, and the last arm takes what
    -- is left. A literal cannot do that, and a binding after one can never
    -- run.
    valueMatch earlier final = do
      tests <- traverse onlyLiteral earlier
      case final of
        CaseArm offset _ _ _ -> mixed offset
        LiteralArm offset literal body
          -- true and false are every bool, so those two arms need no third.
          | [(first, firstBody)] <- tests,
            bothBools first literal -> do
              let held = generated (exprAnn subject)
              pure
                ( Expr
                    ann
                    ( Let
                        held
                        Nothing
                        subject
                        (test held (first, firstBody) body)
                    )
                )
          | otherwise ->
              failAt
                offset
                "the last arm of a match on a value has to bind a name, because a literal does not cover every value"
        DefaultArm offset pattern body -> do
          noCase offset pattern
          let held = generated (exprAnn subject)
              rest = bindPattern (Expr (exprAnn subject) (Var held)) pattern body
          pure (Expr ann (Let held Nothing subject (foldr (test held) rest tests)))

    onlyLiteral (LiteralArm _ literal body) = pure (literal, body)
    onlyLiteral (CaseArm offset _ _ _) = mixed offset
    onlyLiteral (DefaultArm offset _ _) =
      failAt offset "this arm takes every value, so nothing after it can run"

    bothBools left right = case (exprBody left, exprBody right) of
      (Lit (LBool a), Lit (LBool b)) -> a /= b
      _ -> False

    test held (literal, body) rest =
      let mark = exprAnn literal
          same = Expr mark (Prim PEq [Expr mark (Var held), literal])
       in Expr mark (If same body rest)

-- | A literal an arm may test. These are the values @==@ compares.
literalPatternParser :: Parser (Expr Span)
literalPatternParser =
  choice
    [ spanned (Lit . LInt <$> integer),
      spanned (Lit . LInt <$> negativeInteger),
      spanned (Lit . LString . T.pack <$> stringLiteral),
      spanned (Lit . LChar <$> characterLiteral),
      spanned (Lit (LBool True) <$ keyword "true"),
      spanned (Lit (LBool False) <$ keyword "false"),
      try (spanned (Lit LUnit <$ (symbol "(" *> symbol ")")))
    ]

-- | Complain about the input at an offset that has already gone past.
failAt :: Int -> String -> Parser a
failAt offset message = do
  setOffset offset
  fail message

-------------------------------------------------------------------------------
-- patterns
-------------------------------------------------------------------------------

-- | What an arm may bind.
--
-- A name and a record always match. A literal and a case may fail, which is
-- what makes an arm a test rather than a binding.
data Pattern
  = PName Span Identifier
  | -- | @{ head, tail }@, or @{ head: h }@ to name it something else.
    PFields Span [(Label, Pattern)]
  | -- | @0@, @"x"@, @true@ or @()@.
    PLit Span (Expr Span)
  | -- | @Lit 0@ inside a pattern, as in @Add { left: Lit 0 }@. The payload
    -- is optional, because a case that carries a unit has nothing to name.
    -- The flag says its type declares it with no payload, so it may stand
    -- without brackets after another case.
    PCase Span Label (Maybe Pattern) Bool

patternSpan :: Pattern -> Span
patternSpan = \case
  PName ann _ -> ann
  PFields ann _ -> ann
  PLit ann _ -> ann
  PCase ann _ _ _ -> ann

-- | Whether a pattern can fail. One that cannot takes every value its case
-- holds, so nothing after it in that case could ever run.
--
-- A case is refutable even when its variant has only that one case. The
-- parser does not know the variant, and an arm after it costs nothing.
refutable :: Pattern -> Bool
refutable = \case
  PName _ _ -> False
  PLit _ _ -> True
  PFields _ fields -> any (refutable . snd) fields
  PCase {} -> True

-- | Whether a case is anywhere in a pattern. Such a pattern needs a match
-- inside a match, so it is desugared by 'tryPattern' and not by an @if@.
holdsCase :: Pattern -> Bool
holdsCase = \case
  PName _ _ -> False
  PLit _ _ -> False
  PFields _ fields -> any (holdsCase . snd) fields
  PCase {} -> True

-- | The name a pattern is reached by. One that names itself keeps its name,
-- and everything else gets one, so a test and the binding it reads agree.
binderOf :: Pattern -> Identifier
binderOf = \case
  PName _ held -> held
  other -> generated (patternSpan other)

-- | What has to hold for a pattern to match, or 'Nothing' when it always
-- does.
--
-- Every part of a pattern is bound before the tests run, so a test reads a
-- name and not a field. That is what keeps the fields of a pattern in the
-- order they were written: the bindings are the record of that order, and
-- 'Compiler.Print' reads them back.
patternTests :: Expr Span -> Pattern -> Maybe (Expr Span)
patternTests subject = conjoin . walk subject
  where
    walk at = \case
      PName _ _ -> []
      PLit ann literal -> [Expr ann (Prim PEq [at, literal])]
      PFields _ fields ->
        concat [walk (reach inner) inner | (_, inner) <- fields]
      -- 'tryPattern' holds every pattern with a case in it.
      PCase {} -> []
    reach inner = Expr (patternSpan inner) (Var (binderOf inner))
    -- @a && b@, which is an @if@ the way the parser writes one.
    conjoin [] = Nothing
    conjoin [only] = Just only
    conjoin (first : rest) =
      Just (shortCircuit first (False, fromMaybe first (conjoin rest)))

-- | A pattern that needs no brackets after a case name: a name, a literal,
-- a record, or any pattern in brackets.
patternParser :: Parser Pattern
patternParser =
  choice
    [ do
        start <- getOffset
        literal <- literalPatternParser
        end <- getOffset
        pure (PLit (Span start end) literal),
      do
        start <- getOffset
        held <- identifier
        end <- getOffset
        pure (PName (Span start end) held),
      do
        start <- getOffset
        fields <- braces (fieldPatternParser `sepEndBy1` symbol ",")
        end <- getOffset
        pure (PFields (Span start end) fields),
      nullaryCasePattern,
      between (symbol "(") (symbol ")") innerPatternParser
    ]
  where
    -- A case its type declares with no payload needs no brackets: in
    -- @Use None@ it cannot take an argument. One that carries something
    -- does, or @Use Some t@ would read as two arguments.
    nullaryCasePattern = do
      start <- getOffset
      held@(Label spelled) <- constructor
      end <- getOffset
      nullary <- S.member held . knownNullary <$> get
      if nullary
        then pure (PCase (Span start end) held Nothing True)
        else failAt start ("a case that carries something goes in brackets here: (" <> T.unpack spelled <> " ..)")

-- | A pattern where a case may stand without brackets: the pattern of a
-- field, and what brackets hold. @Lit 0@ is a case and its payload.
innerPatternParser :: Parser Pattern
innerPatternParser = casePatternParser <|> patternParser

-- | @Lit 0@, @Cons { head, tail }@ or @Nil@ inside a pattern.
casePatternParser :: Parser Pattern
casePatternParser = do
  start <- getOffset
  held <- constructor
  payload <- optional patternParser
  end <- getOffset
  nullary <- S.member held . knownNullary <$> get
  pure (PCase (Span start end) held payload nullary)

-- | @x@ binds the field to its own name. @x = p@ binds it to a pattern.
fieldPatternParser :: Parser (Label, Pattern)
fieldPatternParser = do
  start <- getOffset
  field@(Label spelled) <- fieldLabel
  end <- getOffset
  pattern <- optional (fieldSeparator *> innerPatternParser)
  pure (field, fromMaybe (PName (Span start end) (Identifier spelled)) pattern)

-- | Run the body when the pattern matches the name, and call the arms after
-- it when it does not. A pattern that holds a case is desugared this way.
--
-- A record binds all of its fields first and then tries each of them in
-- turn, so the bindings keep the order the fields were written in, the way
-- 'bindPattern' does. A literal is an @if@, and a case is a match with an
-- arm for it and a made-up @_@ arm for the rest. Every way to fail calls
-- @miss@ with a unit, and 'Compiler.Print' reads the pattern back from that
-- shape.
tryPattern :: Identifier -> Identifier -> Pattern -> Expr Span -> Expr Span
tryPattern miss held pattern success = case pattern of
  -- The pattern above bound the name already.
  PName _ _ -> success
  PLit ann literal ->
    Expr ann (If (Expr ann (Prim PEq [Expr ann (Var held), literal])) success (missed ann))
  PFields ann fields ->
    foldr (bindField ann) (foldr tryField success fields) fields
  -- A case with no payload of its own names its made-up payload so,
  -- and 'Compiler.Print' writes it without brackets.
  PCase ann armCase payload nullary ->
    let bound = maybe (madeUp (if nullary then "nullary" else "payload") ann) binderOf payload
        inside = maybe success (\p -> tryPattern miss bound p success) payload
     in Expr
          ann
          ( Match
              (Expr ann (Var held))
              [ Arm {armCase, armBind = bound, armBody = inside},
                Arm {armCase = wildcardCase, armBind = madeUp "rest" ann, armBody = missed ann}
              ]
          )
  where
    missed ann = Expr ann (App (Expr ann (Var miss)) [Expr ann (Lit LUnit)])
    bindField ann (label, inner) rest =
      let mark = patternSpan inner
       in Expr ann (Let (binderOf inner) Nothing (Expr mark (Field (Expr mark (Var held)) label)) rest)
    tryField (_, inner) rest = tryPattern miss (binderOf inner) inner rest

-- | Bind everything a pattern reads, around the body.
--
-- The subject is a variable, so reading it once per field costs nothing.
--
-- Every field is bound, even one the pattern only tests, because the test
-- reads the name. So the bindings say which fields the pattern had and in
-- what order, whether they were named or tested.
bindPattern :: Expr Span -> Pattern -> Expr Span -> Expr Span
bindPattern subject pattern body = case pattern of
  PName ann held -> Expr ann (Let held Nothing subject body)
  -- The subject is already a name, and that is what the test reads.
  PLit _ _ -> body
  -- 'tryPattern' holds every pattern with a case in it.
  PCase {} -> body
  PFields ann fields -> foldr one body fields
    where
      one (label, inner) rest =
        let mark = patternSpan inner
            field = Expr mark (Field subject label)
            held = binderOf inner
            inside = case inner of
              PFields {} -> bindPattern (Expr mark (Var held)) inner rest
              _ -> rest
         in Expr ann (Let held Nothing field inside)

-- | A name for something the source did not name.
--
-- @$@ is not an identifier character, so this cannot be a name a program
-- already uses. The offset makes it unique, because two patterns cannot
-- start in the same place.
generated :: Span -> Identifier
generated (Span start _) = Identifier ("$" <> T.pack (show start))

-- | A made-up name with a word after the offset, for a second name made at
-- the same place. 'Compiler.Unit' keeps what follows the number.
madeUp :: Text -> Span -> Identifier
madeUp word (Span start _) = Identifier ("$" <> T.pack (show start) <> word)

-- | @if cond then this else that@, or @if cond then this@, which gives @()@
-- when the condition is false.
--
-- An @else@ goes with the nearest @if@ that has none, so
-- @if a then if b then x else y@ reads @if b then x else y@ as the branch.
--
-- The @()@ nothing wrote has an empty span where the branch ends, which is
-- how the typechecker knows there was no @else@.
ifParser :: Parser (Expr Span)
ifParser = spanned $ do
  keyword "if"
  condition <- exprParser
  keyword "then"
  this <- exprParser
  let end = spanEnd (exprAnn this)
  that <- option (Expr (Span end end) (Lit LUnit)) (keyword "else" *> exprParser)
  pure (If condition this that)

-- | A @let@ that is not the start of a block.
--
-- 'blockParser' reads a binding before it reads an expression, and a @let@
-- commits as soon as its keyword is read. So a @let@ that reaches here is
-- one in an expression position: the body of a lambda, what a binding is
-- bound to, the body of a @handle@, or a branch of an @if@.
--
-- Megaparsec would say the next word is not a name, which points past the
-- mistake at the name the @let@ was going to bind. This says what to do.
--
-- The keyword is read and not looked at, so the failure is a consuming one
-- and 'choice' stops here. Left unconsumed, every other branch would run
-- and 'name' would get further than this does, which is the error that
-- would then be kept.
letNotHere :: Parser a
letNotHere = do
  start <- getOffset
  keyword "let"
  setOffset start
  fancyFailure (S.singleton (M.ErrorCustom LetNeedsBrackets))

-- | @\\x -> body@, @\\x y -> body@, or with types: @\\x: T -> body@ for one
-- parameter, @\\(x: T) y -> body@ for several.
--
-- A lambda takes every parameter it names at once. @\\x -> \\y -> body@ is
-- a lambda of one parameter that answers another lambda.
lambdaParser :: Parser (Expr Span)
lambdaParser = spanned $ do
  _ <- symbol "\\"
  params <- typedOne <|> some param
  _ <- symbol "->"
  Lambda params <$> exprParser
  where
    -- A type with an arrow in it goes in brackets, or its arrow would be
    -- read as the lambda's: @\\f: (Int -> Int) -> f 1@.
    typedOne = try $ do
      arg <- identifier
      said <- symbol ":" *> atomTypeParser
      pure [(arg, Just said)]
    param =
      ((,Nothing) <$> identifier)
        <|> try (between (symbol "(") (symbol ")") ((,) <$> identifier <*> (Just <$> (symbol ":" *> typeParser))))

-------------------------------------------------------------------------------
-- blocks
-------------------------------------------------------------------------------

-- | A block: any number of bindings separated by @;@, then the expression
-- they are for.
--
-- > let x = 1;
-- > let rec count n = if n == 0 then 0 else 1 + count (n - 1);
-- > count x
--
-- An expression before a @;@ is a binding too, to a name nothing reads.
--
-- A block is the whole program, what brackets hold, and the body of a match
-- arm or a handler clause. It is nowhere else, so @let f x = e; rest@ reads
-- one way only: @rest@ is not part of @e@.
blockParser :: Parser (Expr Span)
blockParser = fst <$> blockParserWith False

-- | The block a file is: declarations only, each ending where the next
-- starts, with no @;@ between them and no expression at the end. What it
-- stops with is a @()@ with nothing written under it, which
-- 'programParser' makes @main@ in a program.
--
-- It is also the one block a test may be in, and the tests come back beside
-- it rather than in it.
topBlockParser :: Parser (Expr Span, [TopItem])
topBlockParser = ((,[]) <$> libraryEnd) <|> blockParserWith True

-- | What the block a file is gives back beside its expression: its tests,
-- and the types and effects declared after it started.
data TopItem
  = TopTest (TestDecl Span)
  | TopType TypeDecl
  | TopEffect EffectDecl
  | TopClass ClassDecl
  | TopInstance InstanceDecl
  | -- | A statement written with @export@ starts here, after the word.
    TopExport Int

libraryEnd :: Parser (Expr Span)
libraryEnd = do
  at <- getOffset
  eof
  pure (Expr (Span at at) (Lit LUnit))

blockParserWith :: Bool -> Parser (Expr Span, [TopItem])
blockParserWith top = do
  start <- getOffset
  choice ((if top then [test, declared, instance' start, exported, binding start, loose] else [testNotHere, declaredNotHere, exportNotHere, binding start, plain start]))
  where
    rest
      | top = ((,[]) <$> libraryEnd) <|> (stray *> blockParserWith top)
      | otherwise = blockParserWith top

    -- What comes after a declaration starts the next one. A character that
    -- starts no declaration and no expression is reported alone, before a
    -- keyword is tried, or the error would show as many characters as the
    -- longest keyword has.
    stray = do
      c <- lookAhead anySingle
      unless (isAlphaNum c || c `elem` ("_([{\"'\\-" :: String)) $
        M.failure (Just (M.Tokens (c NE.:| []))) (S.singleton (M.Label ('a' NE.:| " declaration")))

    test = do
      decl <- testParser
      endOfDeclaration
      (body, items) <- rest
      pure (body, TopTest decl : items)

    -- A type or an effect may come between bindings, the way it may above
    -- them. A type's cases are known from here on.
    declared = do
      item <- TopType <$> typeDeclParser <|> TopEffect <$> effectDeclParser <|> TopClass <$> classDeclParser
      endOfDeclaration
      case item of
        TopType t -> modify (<> knownOf [t])
        _ -> pure ()
      (body, items) <- rest
      pure (body, item : items)

    -- An instance is its methods' group, where it is written, and nothing
    -- separates it from what comes next, the way nothing does a type.
    instance' start = do
      (decl, build) <- instanceParser
      endOfDeclaration
      (body, items) <- rest
      pure (wrap start build body, TopInstance decl : items)

    -- @export@ goes in front of what a file gives the files that import
    -- it: a binding, a type, an effect or a class.
    exported = do
      keyword "export"
      at <- getOffset
      (body, items) <- declared <|> binding at <|> failAt at "export goes in front of a let, a type, an effect or a class"
      pure (body, TopExport at : items)

    exportNotHere = do
      at <- getOffset
      keyword "export"
      failAt at "export goes in front of a statement of the block a file is, not inside an expression"

    declaredNotHere = do
      at <- getOffset
      keyword "type" <|> keyword "effect" <|> keyword "class" <|> keyword "instance"
      failAt at "a type, an effect, a class or an instance is declared in the block a file is, not inside an expression"

    -- A test anywhere else would see values that only exist while the
    -- program runs.
    testNotHere = do
      at <- getOffset
      keyword "test" <|> keyword "property" <|> keyword "bench"
      failAt at "a test goes in the block a file is, where it sees only the bindings above it"

    -- A @let@ commits as soon as its keyword is read, so a missing @;@ is
    -- reported where it is missing. In the block a file is, a @let@ is a
    -- declaration, and takes none.
    binding start = do
      build <- letBindingParser
      if top then endOfDeclaration else () <$ symbol ";"
      (body, tests) <- rest
      pure (wrap start build body, tests)

    -- A file holds declarations only. An expression that does something
    -- goes in a binding: what a program runs is its @main@. The expression
    -- is read first, so one that does not parse says what is wrong with it.
    loose = do
      at <- getOffset
      _ <- lookAhead exprParser
      failAt at "a file holds only declarations, so this expression goes in a binding: what a program runs is let main = .."

    -- An expression before a @;@ binds a name nothing reads. That is what
    -- makes @perform print 1; 2@ a block of two statements.
    plain start = do
      first <- exprParser
      option (first, []) $ do
        _ <- symbol ";"
        (body, tests) <- rest
        pure (wrap start (Let (Identifier "_") Nothing first) body, tests)

    -- A binding covers itself and everything after it.
    wrap start build body =
      Expr (Span start (spanEnd (exprAnn body))) (build body)

-- | @test "title" = body@, or @property "title" a b = body@. The body is
-- one expression, so one that binds needs brackets, the way a binding's
-- does.
--
-- A property names its parameters and may say their types the way a
-- binding does. @property "t" a b: int -> int -> unit = body@ is the
-- binding @let property: int -> int -> unit = \\a -> \\b -> body@ and then
-- @property@. See 'TestKind'.
--
-- A bench is a property with one parameter, its size: @bench "t" n = body@
-- is @let bench = \\n -> body; bench@.
testParser :: Parser (TestDecl Span)
testParser = do
  start <- getOffset
  kind <- (Example <$ keyword "test") <|> (Property 0 <$ keyword "property") <|> (Bench <$ keyword "bench")
  title <- stringLiteral
  case kind of
    Example -> do
      _ <- symbol "="
      body <- exprParser
      end <- getOffset
      pure (TestDecl (Span start end) title Example body)
    Property _ -> function start title "property" (some identifier) (Property . length)
    Bench -> function start title "bench" ((: []) <$> identifier) (const Bench)
  where
    -- Its parameters, its signature and its body, bound to its keyword,
    -- which no program can name.
    function start title word parameters kindOf = do
      params <- parameters
      signature <- optional (symbol ":" *> signatureParser)
      _ <- symbol "="
      body <- exprParser
      end <- getOffset
      let at = Span start end
          lambda = Expr (exprAnn body) (Lambda [(param, Nothing) | param <- params] body)
          named = Identifier word
          bound = Expr at (Let named signature lambda (Expr at (Var named)))
      pure (TestDecl at title (kindOf params) bound)

-- | @let x = e@, @let f x y = e@, or @let rec f x y = e@. Each one may say
-- what it binds: @let f x : int -> int = e@.
--
-- A recursive binding names its parameters, so it can only be a function.
-- That is the whole restriction: there is no syntax for a recursive value.
--
-- The signature is the type of the name being bound, whichever way the
-- binding was written. @let f x : int -> int = x + 1@ and
-- @let f : int -> int = \\x -> x + 1@ are the same binding, so the parameters
-- a binding names do not change what its signature says.
letBindingParser :: Parser (Expr Span -> ExprF (Expr Span))
letBindingParser = do
  keyword "let"
  recursive <- optional (keyword "rec")
  case recursive of
    Nothing -> do
      var <- identifier
      params <- many identifier
      signature <- optional (symbol ":" *> signatureParser)
      _ <- symbol "="
      bound <- exprParser
      pure (Let var signature (if null params then bound else nested params bound))
    Just () -> do
      first <- recBindingParser
      group <- many (keyword "and" *> recBindingParser)
      pure (LetRec (first : group))
  where
    -- @let f x y = e@ is @let f = \x y -> e@. A made-up lambda takes the
    -- span of the body it wraps.
    nested params body = Expr (exprAnn body) (Lambda [(param, Nothing) | param <- params] body)

    -- @f x y : t = e@, one binding of a @let rec@ group. It takes every
    -- parameter it names at once.
    recBindingParser = do
      rbName <- identifier
      rbParams <- some identifier
      rbSignature <- optional (symbol ":" *> signatureParser)
      _ <- symbol "="
      rbBody <- exprParser
      pure RecBinding {rbName, rbSignature, rbParams, rbBody}

-- | @handle expr with console { return x -> x, print_int i k -> k () }@
--
-- The effect label is parsed here. The clause set is checked in 'resolve'.
handleParser :: Parser (Expr Span)
handleParser = spanned $ do
  keyword "handle"
  body <- exprParser
  keyword "with"
  Handle body <$> handlerParser

-- | @state(s = 0) { .. }@ holds a value, and @console { .. }@ does not.
handlerParser :: Parser (Handler (Expr Span))
handlerParser = do
  hEffect <- effect
  hState <- optional held
  parts <- braces (clausePartParser `sepEndBy1` symbol ",")
  let hReturn = listToMaybeOne [r | ReturnPart r <- parts]
      hClauses = [c | ClausePart c <- parts]
  pure Handler {hEffect, hState, hReturn, hClauses}
  where
    held = between (symbol "(") (symbol ")") $ do
      holder <- identifier
      _ <- symbol "="
      (,) holder <$> exprParser
    listToMaybeOne [x] = Just x
    listToMaybeOne _ = Nothing

data ClausePart
  = ReturnPart (Identifier, Expr Span)
  | ClausePart (Clause (Expr Span))

-- | Clauses need the @,@ separator. Without it 'applicationParser' runs
-- @some atomParser@ into the next clause name and then fails on its arrow.
--
-- The separator is a comma and not a semicolon, because a clause body is a
-- block and a block already uses @;@.
clausePartParser :: Parser ClausePart
clausePartParser = choice [returnPartParser, opPartParser]

-- | @return x -> body@
returnPartParser :: Parser ClausePart
returnPartParser = do
  keyword "return"
  var <- identifier
  _ <- symbol "->"
  body <- blockParser
  pure (ReturnPart (var, body))

-- | @print_int i k -> body@
opPartParser :: Parser ClausePart
opPartParser = do
  cOperation <- operation
  cParam <- identifier
  cContinuation <- identifier
  _ <- symbol "->"
  cBody <- blockParser
  pure (ClausePart Clause {cOperation, cParam, cContinuation, cBody})

-- | @perform print_int atom@. The label is filled in by 'resolve'.
performParser :: Parser (Expr Span)
performParser = spanned $ do
  keyword "perform"
  Perform (Effect "") <$> operation <*> atomParser

-- | @length s@, @take s n@ and @drop s n@.
--
-- A string is built with @++@ and taken apart with these three. Each one is
-- a keyword rather than a name, the way @perform@ is, so no machine needs a
-- value for it and no program can bind it.
--
-- Each takes atoms, so @take s n ++ rest@ reads the way an application does.
stringPrimParser :: Parser (Expr Span)
stringPrimParser =
  choice
    [ spanned (keyword "not" *> (one PNot <$> atomParser)),
      spanned (keyword "length" *> (one PLength <$> atomParser)),
      spanned (keyword "take" *> (two PTake <$> atomParser <*> atomParser)),
      spanned (keyword "drop" *> (two PDrop <$> atomParser <*> atomParser))
    ]
  where
    one op operand = Prim op [operand]
    two op left right = Prim op [left, right]

-- | @a || b@, which is @if a then true else b@.
--
-- @&&@ and @||@ stop at the first operand when that settles the answer, and
-- an operand here may perform, so neither one can be an operator that takes
-- two values. Each becomes an @if@ instead, and the printer reads it back.
orParser :: Parser (Expr Span)
orParser = do
  first <- andParser
  rest <- many (operatorSymbol "||" *> andParser)
  pure (foldl shortCircuit first [(True, right) | right <- rest])

-- | @a && b@, which is @if a then b else false@.
andParser :: Parser (Expr Span)
andParser = do
  first <- comparisonParser
  rest <- many (operatorSymbol "&&" *> comparisonParser)
  pure (foldl shortCircuit first [(False, right) | right <- rest])

-- | The @if@ one of these turns into. @taken@ says which branch the operand
-- on the right goes in: @||@ answers true without it, and @&&@ answers false.
shortCircuit :: Expr Span -> (Bool, Expr Span) -> Expr Span
shortCircuit left (taken, right) =
  Expr ann (If left this that)
  where
    ann = mergeSpan (exprAnn left) (exprAnn right)
    settled = Expr (exprAnn left) (Lit (LBool taken))
    (this, that) = if taken then (settled, right) else (right, settled)

-- | Comparison does not chain. @a < b < c@ is not an expression, because
-- @a < b@ is a bool and @<@ takes two ints.
comparisonParser :: Parser (Expr Span)
comparisonParser = do
  left <- additiveParser
  option left (binary left <$> comparisonOp <*> additiveParser)

additiveParser :: Parser (Expr Span)
additiveParser = leftAssociative multiplicativeParser additiveOp

multiplicativeParser :: Parser (Expr Span)
multiplicativeParser = leftAssociative applicationParser multiplicativeOp

-- | One or more operands, folded to the left.
leftAssociative :: Parser (Expr Span) -> Parser PrimOp -> Parser (Expr Span)
leftAssociative operand operator = do
  first <- operand
  rest <- many ((,) <$> operator <*> operand)
  pure (foldl step first rest)
  where
    step left (op, right) = binary left op right

binary :: Expr Span -> PrimOp -> Expr Span -> Expr Span
binary left op right =
  Expr (mergeSpan (exprAnn left) (exprAnn right)) (Prim op [left, right])

-- | @<=@ and @>=@ come first, or @<@ takes the first half of one.
comparisonOp :: Parser PrimOp
comparisonOp =
  choice
    [ PEq <$ operatorSymbol "==",
      PNotEq <$ operatorSymbol "!=",
      PLessEq <$ operatorSymbol "<=",
      PGreaterEq <$ operatorSymbol ">=",
      PLess <$ operatorSymbol "<",
      PGreater <$ operatorSymbol ">"
    ]

-- | @++@ has to be tried before @+@, or the first half is taken alone.
additiveOp :: Parser PrimOp
additiveOp =
  choice
    [ PConcat <$ operatorSymbol "++",
      PAdd <$ operatorSymbol "+",
      PSub <$ operatorSymbol "-"
    ]

multiplicativeOp :: Parser PrimOp
multiplicativeOp =
  choice [PMul <$ operatorSymbol "*", PDiv <$ operatorSymbol "/", PMod <$ operatorSymbol "%"]

-- | Match an operator, and not a longer one that starts with it. Without
-- this, @-@ takes the first half of an arrow.
operatorSymbol :: Text -> Parser ()
operatorSymbol op =
  lexeme (try (string op *> notFollowedBy (oneOf ("=<>-+*/&|" :: String))))

-- | One or more atoms: the function, then every argument it takes. The App
-- node spans from the start of the function to the end of the last
-- argument.
applicationParser :: Parser (Expr Span)
applicationParser = do
  first <- try (spanned (Lit . LFloat <$> negativeFloat)) <|> spanned (Lit . LInt <$> negativeInteger) <|> atomParser
  args <- many atomParser
  pure $ case args of
    [] -> first
    _ -> Expr (mergeSpan (exprAnn first) (exprAnn (last args))) (App first args)

-- | An atom, then any number of @.field@ suffixes.
--
-- The dot binds tighter than application, so @f r.x@ applies @f@ to @r.x@.
-- No space is allowed before the dot, which is what keeps it out of the way
-- of everything else.
atomParser :: Parser (Expr Span)
atomParser = do
  start <- getOffset
  first <- headParser
  labels <- many (try (char '.') *> fieldLabel)
  end <- getOffset
  pure (foldl (\record field -> Expr (Span start end) (Field record field)) first labels)

headParser :: Parser (Expr Span)
headParser =
  choice
    [ parensParser,
      recordParser,
      spanned arrayParser,
      spanned (variantParser),
      performParser,
      stringPrimParser,
      spanned (Lit . LFloat <$> floatLiteral),
      spanned (Lit . LInt <$> integer),
      spanned (Lit . LString . T.pack <$> stringLiteral),
      spanned (Lit . LChar <$> characterLiteral),
      spanned (Lit (LBool True) <$ keyword "true"),
      spanned (Lit (LBool False) <$ keyword "false"),
      spanned (Var <$> identifier)
    ]

-- | @[1, 2, 3]@, or @[]@. The values run left to right, the way an
-- operator's operands do, because an array is an operator with as many
-- operands as it has values.
arrayParser :: Parser (ExprF (Expr Span))
arrayParser = Prim PArray <$> between (symbol "[") (symbol "]") (exprParser `sepEndBy` symbol ",")

-- | @Ok 1@, or @Nil@ for a case that carries nothing.
--
-- A case a declaration gives a unit payload takes no argument at all, so the
-- atom after it belongs to whatever application it is part of. A case
-- nothing declares has no declared payload to read, so it takes the atom
-- after it if there is one.
variantParser :: Parser (ExprF (Expr Span))
variantParser = do
  at <- getOffset
  made <- constructor
  nullary <- S.member made . knownNullary <$> get
  payload <- if nullary then pure Nothing else optional atomParser
  pure (Variant made (fromMaybe (Expr (Span at at) (Lit LUnit)) payload))

-- | @{ x = 1, y = 2 }@
--
-- @{ ...g, food: f }@ spreads another record into this one. One spread may
-- go anywhere among the fields, and a field written always takes the place
-- of the one the spread brings, wherever it is written.
recordParser :: Parser (Expr Span)
recordParser = do
  start <- getOffset
  entries <- braces (entryParser `sepEndBy` symbol ",")
  end <- getOffset
  let fields = [field | Right field <- entries]
  case [base | Left base <- entries] of
    [] -> pure (Expr (Span start end) (Record fields))
    [base] -> pure (Expr (Span start end) (Spread base fields))
    _ -> failAt start "a record can spread one other record, and this spreads more"
  where
    entryParser =
      (Left <$> (symbol "..." *> exprParser))
        <|> (Right <$> ((,) <$> fieldLabel <* fieldSeparator <*> exprParser))

-- | @()@ is the unit literal. @(block)@ groups a block, and the span widens
-- to take in the brackets.
parensParser :: Parser (Expr Span)
parensParser = do
  start <- getOffset
  _ <- symbol "("
  inner <- optional blockParser
  _ <- symbol ")"
  end <- getOffset
  pure $ case inner of
    Nothing -> Expr (Span start end) (Lit LUnit)
    -- A block keeps the start of its first statement, because a comment
    -- after the opening bracket belongs there and a comment finds a
    -- statement by its offset. Anything else takes in the brackets, which is
    -- what an error wants to underline.
    Just expr
      | binds (exprBody expr) -> expr {exprAnn = Span (spanStart (exprAnn expr)) end}
      | otherwise -> expr {exprAnn = Span start end}
  where
    binds = \case
      Let {} -> True
      LetRec {} -> True
      _ -> False

-------------------------------------------------------------------------------
-- resolve
-------------------------------------------------------------------------------

-- | Fill in the effect label on every @perform@, then check the names.
--
-- These are name checks, not type checks, so they land before the
-- typechecker. Every one of them becomes a typechecker error later.
--
-- A handler and a clause carry no span of their own. A handler error points
-- at the whole @handle@ expression, and a clause error points at the clause
-- body.
resolve :: Program Span -> Either ResolveError (Program Span)
resolve program = do
  -- The test effect is every program's, and nothing the program declares
  -- may take a name it has.
  traverse_
    (\d -> Left (ReservedName (edSpan d) (unEffect (edName d))))
    [d | d <- written, edName d == edName testEffect]
  traverse_
    (\o -> Left (ReservedName (opSpan o) (unOperation (opName o))))
    [o | d <- written, o <- edOps d, opName o `elem` map opName (edOps testEffect)]
  -- So is Option, and nothing the program declares may take its name or
  -- the name of one of its cases. Nor the name of a built-in type, which a
  -- signature would read as the built-in one.
  traverse_
    (\t -> Left (BuiltInName (tdSpan t) (unTyName (tdName t))))
    [t | t <- ownTypes, tdName t `elem` (map tdName builtinTypes <> map TyName ["Array", "Int", "Bool", "String", "Unit"])]
  traverse_
    (\(t, Label c) -> Left (BuiltInName (tdSpan t) c))
    [(t, c) | t <- ownTypes, TVariant cases <- [tdType t], (c, _) <- cases, c `elem` builtinCases]
  table <- declaredTypes types
  let named =
        [ t {tdType = maybe (tdType t) snd (M.lookup (tdName t) table)}
        | t <- types
        ]
  cases <- uniqueCases named
  effects <- uniqueEffects
  operations <- uniqueOperations
  checked <- traverse (resolveDefaults table cases effects operations) named
  -- A default may build a record that leaves out a field with a default of
  -- its own, so the defaults are filled in too.
  let defaults = M.fromList [(c, tdDefaults t) | t <- checked, not (null (tdDefaults t)), TRecord _ <- [tdType t], (c, _) <- constructors t]
      typed =
        [ t {tdDefaults = [(f, fillDefaults defaults (S.fromList (map fst (constructors t))) e) | (f, e) <- tdDefaults t]}
        | t <- checked
        ]
  let referred = map (referDecl table) decls
  mapM_
    (uncurry (checkArities table))
    [ (opSpan sig, ty)
    | d <- referred,
      sig <- edOps d,
      ty <- [opParam sig, opResult sig]
    ]
  -- A type's parameters and an effect's take no type arguments.
  traverse_
    (\(at, v) -> Left (AppliedVariable at v))
    ( [(tdSpan t, v) | t <- types, Just v <- [appliedVariable (tdType t)]]
        <> [(opSpan sig, v) | d <- referred, sig <- edOps d, Just v <- [appliedVariable (TFun [opParam sig] (opResult sig))]]
    )
  classes <- resolveClasses table
  -- A built-in type's instance of a built-in class is every program's, so
  -- one a program writes is a second. Linking can bring the built-in ones
  -- in, which have no span.
  traverse_
    (\i -> Left (BuiltInInstance (inSpan i) (inClass i) (inType i)))
    [ i
    | i <- pInstances program,
      inSpan i /= Span 0 0,
      inDictionary i `elem` map (inDictionary . fst) builtinInstances
    ]
  (signatures, supers) <- resolveInstances table classes
  -- The instances every program has go at the top of its block.
  let withBuiltins = foldr snd body missingBuiltins
  body' <- fillDefaults defaults mempty . builtins mempty <$> go table cases effects operations (withSignatures signatures supers withBuiltins)
  tests <-
    traverse
      (\t -> (\b -> t {testBody = fillDefaults defaults mempty (builtins (boundAbove (testSpan t)) b)}) <$> go table cases effects operations (testBody t))
      (pTests program)
  pure program {pTypes = typed, pDecls = referred, pClasses = classes, pInstances = instancesAll, pBody = body', pTests = tests}
  where
    -- A test sees the bindings of the block above it, so a name one of
    -- those binds hides a built-in function there.
    boundAbove at = S.fromList [n | (start, n) <- topBindings body, start < spanStart at]
    -- What the file declares, and option after it.
    ownTypes = filter (`notElem` builtinTypes) (pTypes program)
    types = ownTypes <> builtinTypes
    builtinCases = [c | decl <- builtinTypes, TVariant cases <- [tdType decl], (c, _) <- cases]
    -- The instances every program has, unless linking put them here already.
    missingBuiltins = [one | one@(decl, _) <- builtinInstances, inDictionary decl `notElem` map inDictionary (pInstances program)]
    instancesAll = pInstances program <> map fst missingBuiltins
    unTyName (TyName t) = t
    body = pBody program
    -- What the file declares, and the effect every program has after it.
    -- After, so the numbers the declared operations get do not move.
    written = filter (/= testEffect) (pDecls program)
    decls = written <> [testEffect]
    unEffect (Effect e) = e
    unOperation (Operation o) = o
    -- A signature that mentions a declared type refers to it by name.
    referDecl table decl =
      decl
        { edOps =
            [ sig
                { opParam = refer table (bound decl) (opParam sig),
                  opResult = refer table (bound decl) (opResult sig)
                }
            | sig <- edOps decl
            ]
        }
    bound decl = S.fromList (edParams decl)

    -- A class's name is a type's, and its methods are names every file
    -- that imports it can use, so neither may be taken twice. A method's
    -- type has to say where the parameter goes, or a use could not say
    -- which instance it means.
    resolveClasses table = do
      -- Eq is every program's, and nothing may declare it.
      traverse_ (\c -> Left (BuiltInName (cdSpan c) "Eq")) [c | c <- pClasses program, cdName c == cdName eqClass, c /= eqClass]
      -- Nor any other class every program has.
      traverse_
        (\c -> Left (BuiltInName (cdSpan c) (unTyName (cdName c))))
        [c | c <- pClasses program, cdName c `elem` map cdName (drop 1 builtinClasses), c `notElem` builtinClasses]
      let classes = filter (`notElem` builtinClasses) (pClasses program) <> builtinClasses
          isType n = M.member n table || n `elem` map TyName ["Array", "Int", "Bool", "String", "Unit"]
      traverse_ (\c -> Left (DuplicateType (cdSpan c) (cdName c))) [c | c <- classes, isType (cdName c)]
      traverse_ (\c -> Left (DuplicateType (cdSpan c) (cdName c))) (firstDuplicate cdName classes)
      let methods = [m | c <- classes, m <- cdMethods c]
      traverse_ (\m -> Left (DuplicateMethod (msSpan m) (msName m))) (firstDuplicate msName methods)
      traverse_
        (\m -> Left (BuiltInName (msSpan m) ((\(Identifier n) -> n) (msName m))))
        [m | m <- methods, M.member (msName m) builtinFunctions]
      -- A superclass is a class, and a class comes after its superclasses,
      -- so a unit that names one is after it. A class cannot be its own.
      let names = S.fromList (map cdName classes)
      traverse_ (\(c, sup) -> Left (UnknownClass (cdSpan c) sup)) [(c, sup) | c <- classes, sup <- cdSupers c, not (S.member sup names)]
      ordered <- inOrder [] classes
      traverse
        ( \c -> do
            methods' <- traverse (method table c) (cdMethods c)
            -- Every method gives the class's variable as many type arguments.
            let counts = M.findWithDefault mempty (cdParam c) (M.unionsWith (<>) (map (applications . msType) methods'))
            when (S.size counts > 1) (Left (VariableArity (cdSpan c) (cdParam c)))
            pure c {cdMethods = methods'}
        )
        ordered
    -- Each constraint names a class, and a variable the type has, which
    -- takes as many type arguments as the class's does.
    checkConstraints ann = \case
      TConstrained inner constraints -> do
        let classes = S.fromList (map cdName (builtinClasses <> pClasses program))
        traverse_ (\(c, _) -> Left (UnknownClass ann c)) [one | one@(c, _) <- constraints, not (S.member c classes)]
        traverse_
          (\(c, v) -> Left (ConstraintNotInType ann c v))
          [one | one@(_, v) <- constraints, not (S.member v (surfaceTyVars inner))]
        let arities = M.fromList [(cdName c, classArity c) | c <- builtinClasses <> pClasses program]
            given = applications inner
        traverse_
          (\(c, v, wanted, got) -> Left (ConstraintArity ann c v wanted got))
          [ (c, v, wanted, got)
          | (c, v) <- constraints,
            let wanted = M.findWithDefault 0 c arities,
            got <- S.toList (M.findWithDefault mempty v given),
            got /= wanted
          ]
      _ -> pure ()

    inOrder done [] = pure (reverse done)
    inOrder done waiting = case [c | c <- waiting, all (`elem` map cdName done) (cdSupers c)] of
      [] -> Left (SuperclassCycle (cdSpan (head' waiting)) (cdName (head' waiting)))
      ready -> inOrder (reverse ready <> done) [c | c <- waiting, c `notElem` ready]
    head' = \case
      (c : _) -> c
      [] -> eqClass
    method table c m = do
      let ty = refer table (S.singleton (cdParam c)) (msType m)
      checkAritiesFor (S.fromList (cdParam c : map snd (ownConstraints ty))) table (msSpan m) ty
      checkConstraints (msSpan m) ty
      -- A method's own constraints are on its own variables. The class's
      -- is the class's to say, as a superclass.
      case ty of
        TConstrained _ constraints ->
          traverse_ (\(cls, v) -> Left (MethodConstrainsItsClass (msSpan m) cls v)) [one | one@(_, v) <- constraints, v == cdParam c]
        _ -> pure ()
      unless (cdParam c `S.member` surfaceTyVars ty) $
        Left (MethodMissesParameter (msSpan m) (cdName c) (msName m))
      pure m {msType = ty}

    -- Each instance's class, the type it is for, and its methods are
    -- checked, and each method's binding gets the class's type for it with
    -- the instance's type in place of the parameter. That is the
    -- signature its group is checked against.
    resolveInstances table classes = do
      let byName = M.fromList [(cdName c, c) | c <- classes]
      checked <- traverse (instanceOf table byName) instancesAll
      case firstDuplicate fst [((inClass i, instanceBinding (Identifier "") (inType i)), i) | (i, _) <- checked] of
        Just (_, i) -> Left (DuplicateInstance (inSpan i) (inClass i) (inType i))
        Nothing -> pure ()
      let supers = M.fromList [(inDictionary i, maybe [] cdSupers (M.lookup (inClass i) byName)) | (i, _) <- checked]
      pure (M.fromList (concatMap snd checked), supers)
    instanceOf table byName i = do
      -- Every type == can walk has Eq already.
      when (inClass i == cdName eqClass) (Left (BuiltInName (inSpan i) "Eq"))
      c <- maybe (Left (UnknownClass (inSpan i) (inClass i))) Right (M.lookup (inClass i) byName)
      let ty = refer table mempty (inType i)
          vars = [v | TVar v <- argsOf ty]
          argsOf = \case
            TNamed _ args -> args
            TArray held -> [held]
            _ -> []
      case ty of
        TInt -> pure ()
        TBool -> pure ()
        TString -> pure ()
        TChar -> pure ()
        TFloat -> pure ()
        TInt64 -> pure ()
        TUnit -> pure ()
        TArray (TVar _) -> pure ()
        -- Array with its argument left off, for a class like Functor.
        TNamed (TyName "Array") [] -> pure ()
        TNamed n args
          | length vars == length args,
            length (nub vars) == length vars,
            Just (_, shape) <- M.lookup n table ->
              case shape of
                TRecord _ -> pure ()
                TVariant _ -> pure ()
                TNamed other _ -> Left (InstanceForAlias (inSpan i) (inClass i) other)
                _ -> Left (InstanceForAlias (inSpan i) (inClass i) n)
        _ -> Left (InstanceType (inSpan i) (inClass i) ty)
      -- A class whose variable takes type arguments is for a type with that
      -- many of its last ones left off: Functor List, not Functor List<a>.
      let leftOff = classArity c
      if leftOff == 0
        then checkArities table (inSpan i) ty
        else case ty of
          TNamed (TyName "Array") [] | leftOff == 1 -> pure ()
          TNamed n args
            | Just (params, _) <- M.lookup n table,
              length params - length args == leftOff ->
                mapM_ (checkArities table (inSpan i)) args
          _ -> Left (InstanceArity (inSpan i) (inClass i) ty leftOff)
      -- The context is about the type's own variables, and names classes.
      traverse_ (\(cls, _) -> Left (UnknownClass (inSpan i) cls)) [one | one@(cls, _) <- inContext i, not (M.member cls byName)]
      traverse_ (\(cls, v) -> Left (ConstraintNotInType (inSpan i) cls v)) [one | one@(_, v) <- inContext i, v `notElem` vars]
      let given = map fst (inMethods i)
          wanted = map msName (cdMethods c)
      traverse_ (Left . InstanceMissingMethod (inSpan i) (inClass i)) [m | m <- wanted, m `notElem` given]
      traverse_ (Left . InstanceExtraMethod (inSpan i) (inClass i)) [m | m <- given, m `notElem` wanted]
      traverse_ (Left . InstanceExtraMethod (inSpan i) (inClass i) . fst) (firstDuplicate fst (inMethods i))
      -- Each method has the class's type for it, and needs what the
      -- instance does. So does the dictionary, a record of the methods,
      -- so every use gives it what it needs in the order the context says.
      -- It holds a dictionary for each superclass too, at the same type.
      -- A method's own constraints come after the instance's, which is
      -- the order a use gives their dictionaries in.
      let needs t = case t of
            TConstrained inner own -> TConstrained inner (inContext i <> own)
            _ | null (inContext i) -> t
            _ -> TConstrained t (inContext i)
          methodType m = substituteTy (M.singleton (cdParam c) ty) (msType m)
      pure
        ( i {inType = ty},
          (inDictionary i, needs (dictionaryTy byName (cdName c) ty))
            : [ (held, needs (methodType m))
              | (methodName, held) <- inMethods i,
                m <- cdMethods c,
                msName m == methodName
              ]
        )
    -- A class's dictionary at a type, as a written type: a field for each
    -- method, by its name as written, and one for each superclass's.
    dictionaryTy byName cls ty = case M.lookup cls byName of
      -- Eq's is == at the type: it is compared there, and nothing reads it.
      _ | cls == cdName eqClass -> TFun [ty, ty] TBool
      Nothing -> TRecord []
      Just c ->
        TRecord
          ( sortOn
              fst
              ( [(plainLabel (msName m), substituteTy (M.singleton (cdParam c) ty) (msType m)) | m <- cdMethods c]
                  <> [(superLabel sup, dictionaryTy byName sup ty) | sup <- cdSupers c]
              )
          )
    plainLabel (Identifier n) = Label (baseName n)

    -- A library is resolved again where a file imports it, and its
    -- dictionaries have their fields from the first time.
    withSupers supers held value@(Expr at inner) = case (M.lookup held supers, inner) of
      (Just these@(_ : _), Record fields) ->
        Expr at (Record (fields <> [(superLabel sup, superField at sup) | sup <- these, superLabel sup `notElem` map fst fields]))
      _ -> value

    -- Eq's field is == at the instance's type, which is what checks the type
    -- is one == can walk. Any other's is the class's dictionary there.
    superField at sup
      | sup == cdName eqClass =
          let x = Identifier "$x"
              y = Identifier "$y"
           in Expr at (Lambda [(x, Nothing), (y, Nothing)] (Expr at (Prim PEq [Expr at (Var x), Expr at (Var y)])))
      | otherwise = Expr at (Var (superName sup))

    -- The signatures go on the groups the instances are, which are in the
    -- file's own block.
    --
    -- An instance's dictionary gets a field for each superclass's, which
    -- names the class: the typechecker serves it the way it serves a use.
    withSignatures signatures supers = spine
      where
        spine (Expr ann expr) = Expr ann $ case expr of
          Let held said value rest ->
            Let held (maybe said Just (M.lookup held signatures)) (withSupers supers held value) (spine rest)
          LetRec group rest ->
            LetRec
              [b {rbSignature = maybe (rbSignature b) Just (M.lookup (rbName b) signatures)} | b <- group]
              (spine rest)
          other -> other

    -- Every name a signature mentions that is declared is a reference to that
    -- declaration, unless a parameter of the effect hides it. A name nothing
    -- declares stays a variable, which is how @unbound : string -> a@ says
    -- "any type".
    refer table held ty = case ty of
      TVar (TyVar spelled)
        | TyVar spelled `S.member` held -> ty
        | M.member (TyName spelled) table -> TNamed (TyName spelled) []
      TNamed found args -> TNamed found (map (refer table held) args)
      TFun from to -> TFun (map (refer table held) from) (refer table held to)
      TArray inner -> TArray (refer table held inner)
      TApply v args -> TApply v (map (refer table held) args)
      TRecord fields -> TRecord [(f, refer table held t) | (f, t) <- fields]
      TVariant cases -> TVariant [(c, refer table held t) | (c, t) <- cases]
      TConstrained inner constraints -> TConstrained (refer table held inner) constraints
      other -> other

    -- A constructor says which variant it belongs to on its own, the way an
    -- operation says which effect it belongs to. So a case name is used by
    -- one variant and no other.
    --
    -- A record type's name is its constructor, so it is in the same
    -- namespace, and a case may not have it. Only the cases go in the map,
    -- because only a variant has arms.
    uniqueCases named = do
      case [t | t <- named, TRecord _ <- [tdType t], Label (unTyName (tdName t)) `elem` map fst (allCases named)] of
        (t : _) -> Left (RecordNamesACase (tdSpan t) (tdName t))
        [] -> pure ()
      case firstDuplicate fst (allCases named) of
        Just (repeated, _) -> Left (DuplicateCase (spanOf named repeated) repeated)
        Nothing -> Right (M.fromList (allCases named))
    allCases named =
      [ (name', map fst variantCases)
      | TypeDecl {tdType = TVariant variantCases} <- named,
        (name', _) <- variantCases
      ]
    spanOf named wanted =
      case [ at
           | TypeDecl {tdSpan = at, tdType = TVariant variantCases} <- named,
             wanted `elem` map fst variantCases
           ] of
        (at : _) -> at
        [] -> Span 0 0

    uniqueEffects =
      case firstDuplicate edName decls of
        Just decl -> Left (DuplicateEffect (edSpan decl) (edName decl))
        Nothing ->
          Right (M.fromList [(edName d, map opName (edOps d)) | d <- decls])

    uniqueOperations =
      case firstDuplicate opName [o | d <- decls, o <- edOps d] of
        Just sig -> Left (DuplicateOperation (opSpan sig) (opName sig))
        Nothing ->
          Right (M.fromList [(opName o, edName d) | d <- decls, o <- edOps d])

    -- A default is resolved where its type is declared, and has to be a
    -- value that names no binding, so it means the same in every file it
    -- is copied to.
    resolveDefaults table cases effects operations t = do
      defaults <-
        traverse
          ( \(f, e) -> do
              e' <- go table cases effects operations e
              case firstFree (freeVars e') e' of
                Just (at, n) -> Left (DefaultNamesValue at n)
                Nothing -> pure ()
              unless (isValue e') (Left (DefaultNotValue (exprAnn e') f))
              pure (f, e')
          )
          (tdDefaults t)
      pure t {tdDefaults = defaults}
    firstFree free e = case [(at, n) | (at, n) <- usedNames e, S.member n free] of
      (found : _) -> Just found
      [] -> Nothing
    usedNames (Expr at body') = case body' of
      Var n -> [(at, n)]
      other -> foldMap usedNames other

    go table cases effects operations = walk
      where
        walk (Expr ann body') = Expr ann <$> walkF ann body'

        -- A binding covers everything after it, so a complaint about its
        -- signature would underline the rest of the program. This is the
        -- part before the value, which is where the signature is written.
        upTo ann value = Span (spanStart ann) (spanStart (exprAnn value))

        -- A signature names the types it mentions, the same way an
        -- operation's does, and every name it uses has to be declared with
        -- the arguments it was written with.
        signature ann ty = do
          let referred = refer table mempty ty
          checkAritiesFor (S.fromList (map snd (ownConstraints referred))) table ann referred
          checkConstraints ann referred
          pure referred

        -- A case nothing declares is not an error now: the typechecker gives
        -- it an open variant, and two such sites join. A typo still fails,
        -- but where the types meet rather than here.
        walkF _ (Variant made payload) = Variant made <$> walk payload
        walkF ann (Let held said value letBody) =
          Let held
            <$> traverse (signature (upTo ann value)) said
            <*> walk value
            <*> walk letBody
        walkF ann (Lambda params lambdaBody) =
          Lambda
            <$> traverse (\(param, said) -> (,) param <$> traverse (signature (upTo ann lambdaBody)) said) params
            <*> walk lambdaBody
        walkF ann (LetRec group letBody) =
          LetRec <$> traverse recBinding group <*> walk letBody
          where
            recBinding b = do
              said <- traverse (signature (upTo ann (rbBody b))) (rbSignature b)
              walked <- walk (rbBody b)
              pure b {rbSignature = said, rbBody = walked}
        walkF ann (Match subject arms) = do
          arms' <- coverRest cases arms
          checkArms ann cases arms'
          Match <$> walk subject <*> traverse (traverse walk) arms'
        walkF ann (Perform _ op arg) =
          case M.lookup op operations of
            Nothing -> Left (UnknownOperation ann op)
            Just found -> Perform found op <$> walk arg
        walkF ann (Handle inner handler) = do
          checkHandler ann effects handler
          Handle <$> walk inner <*> traverse walk handler
        walkF _ other = traverse walk other

-- | Every record built by its type's name gets the fields it leaves out
-- that have a default, after the ones it writes, so they run after them.
--
-- A default is filled in inside another default too, but not inside one of
-- its own type's, which would never end. The set holds the types whose
-- defaults are being filled in.
--
-- A default filled in is where the record is built: every node of it has
-- the record's span, and every name the parser made up in it is numbered
-- from there. So a unit that builds one has the same key wherever the type
-- is, the way it would if the field were written.
fillDefaults :: M.Map Label [(Label, Expr Span)] -> S.Set Label -> Expr Span -> Expr Span
fillDefaults defaults = fill
  where
    fill making (Expr ann body) = Expr ann $ case body of
      Variant made (Expr at (Record fields))
        | Just given <- M.lookup made defaults,
          not (S.member made making) ->
            Variant
              made
              ( Expr
                  at
                  ( Record
                      ( [(f, fill making e) | (f, e) <- fields]
                          <> [(f, fill (S.insert made making) (here at e)) | (f, e) <- given, f `notElem` map fst fields]
                      )
                  )
              )
      other -> fmap (fill making) other
    here at e = renameExpr (madeHere at (madeNames e)) (at <$ e)
    madeHere at names (Identifier n) = case lookup n (zip names [0 :: Int ..]) of
      Just k -> Identifier ("$" <> T.pack (show (spanStart at)) <> "default" <> T.pack (show k))
      Nothing -> Identifier n
    madeNames e = nub [n | Identifier n <- S.toList (boundIn e), "$" `T.isPrefixOf` n]
    boundIn (Expr _ body) = case body of
      Lambda params inner -> S.fromList (map fst params) <> boundIn inner
      Let x _ value rest -> S.insert x (boundIn value <> boundIn rest)
      LetRec group rest -> S.fromList (concat [rbName b : rbParams b | b <- group]) <> foldMap (boundIn . rbBody) group <> boundIn rest
      Match subject arms -> boundIn subject <> foldMap (\arm -> S.insert (armBind arm) (boundIn (armBody arm))) arms
      Handle inner handler ->
        boundIn inner
          <> foldMap (\(x, e) -> S.insert x (boundIn e)) (hState handler)
          <> foldMap (\(x, e) -> S.insert x (boundIn e)) (hReturn handler)
          <> foldMap (\c -> S.fromList [cParam c, cContinuation c] <> boundIn (cBody c)) (hClauses handler)
      other -> foldMap boundIn other

-- | A name the program does not bind, that is a built-in function, becomes
-- that function: a lambda for each operand, around the operator.
--
-- So a built-in function is a value like any other, and @map (get xs) indexes@
-- needs nothing new: it is a function waiting for its index. A binding of the same name hides one, the way it hides
-- any name, so a program that already used the name is not changed.
builtins :: S.Set Identifier -> Expr Span -> Expr Span
builtins bound (Expr ann body) = Expr ann $ case body of
  Var v
    | not (S.member v bound),
      Just op <- M.lookup v builtinFunctions ->
        builtinFunction op
  Lambda params inner -> Lambda params (builtins (bound <> S.fromList (map fst params)) inner)
  Let x said value rest -> Let x said (go value) (builtins (S.insert x bound) rest)
  LetRec group rest ->
    let inner = bound <> S.fromList (map rbName group)
     in LetRec
          [b {rbBody = builtins (inner <> S.fromList (rbParams b)) (rbBody b)} | b <- group]
          (builtins inner rest)
  Match subject arms ->
    Match (go subject) [arm {armBody = builtins (S.insert (armBind arm) bound) (armBody arm)} | arm <- arms]
  Handle inner handler -> Handle (go inner) (inHandler handler)
  other -> fmap go other
  where
    go = builtins bound
    -- What a handler holds is worked out outside it, and its name is in
    -- scope in every clause and in the return clause.
    inHandler handler =
      handler
        { hState = fmap go <$> hState handler,
          hReturn = (\(x, e) -> (x, builtins (S.insert x held) e)) <$> hReturn handler,
          hClauses =
            [ c {cBody = builtins (held <> S.fromList [cParam c, cContinuation c]) (cBody c)}
            | c <- hClauses handler
            ]
        }
      where
        held = maybe bound ((`S.insert` bound) . fst) (hState handler)
    builtinFunction op =
      let params = [Identifier ("operand" <> T.pack (show n)) | n <- [1 .. maybe 0 length (primOperandTypes op)]]
          at = Expr ann
          prim = at (Prim op (map (at . Var) params))
       in if null params then exprBody prim else Lambda [(x, Nothing) | x <- params] prim

-- | The names a block binds before its first statement that is not a
-- binding, each with where its binding starts.
topBindings :: Expr Span -> [(Int, Identifier)]
topBindings (Expr at body) = case body of
  Let x _ _ rest -> (spanStart at, x) : topBindings rest
  LetRec group rest -> [(spanStart at, rbName b) | b <- group] <> topBindings rest
  _ -> []

-- | Check the declared types and turn every mention of one into a reference.
--
-- A type may mention itself, so long as the mention is __guarded__: it sits
-- inside a record field or a variant case, where a value of it is a step
-- further in. @type list = < Cons : { tail : list } >@ is fine.
-- @type a = a@ is not, because it says nothing at all.
declaredTypes :: [TypeDecl] -> Either ResolveError TypeTable
declaredTypes types = do
  case firstDuplicate tdName types of
    Just decl -> Left (DuplicateType (tdSpan decl) (tdName decl))
    Nothing -> Right ()
  let table =
        M.fromList
          [ (tdName t, (tdParams t, referenced (S.fromList (tdParams t)) (tdType t)))
          | t <- types
          ]
  -- Arities first, so a name nothing declares says so rather than coming
  -- out as a type nothing can be.
  mapM_ (\t -> checkArities table (tdSpan t) (bodyOf table t)) types
  mapM_ (guarded table) types
  case [t | t <- types, tdName t `S.notMember` inhabited table] of
    (barren : _) -> Left (UninhabitedType (tdSpan barren) (tdName barren))
    [] -> Right table
  where
    declared = S.fromList (map tdName types)
    -- A name mentioned in a type is a reference to it, unless a parameter of
    -- the declaration hides it. A bare name becomes a reference with no
    -- arguments whatever its arity, so 'checkArities' is what says a
    -- parameterised type was written without them.
    referenced held ty = case ty of
      TVar (TyVar spelled)
        | TyVar spelled `S.member` held -> ty
        | TyName spelled `S.member` declared -> TNamed (TyName spelled) []
      TNamed found args -> TNamed found (map (referenced held) args)
      TFun from to -> TFun (map (referenced held) from) (referenced held to)
      TArray inner -> TArray (referenced held inner)
      TApply v args -> TApply v (map (referenced held) args)
      TRecord fields -> TRecord [(f, referenced held t) | (f, t) <- fields]
      TVariant cases -> TVariant [(c, referenced held t) | (c, t) <- cases]
      other -> other
    -- Follow names that are not behind a field or a case, putting each one's
    -- arguments in as it goes. Reaching the one we started from means the
    -- type stands for itself.
    --
    -- Putting the arguments in is what makes this right for a parameter.
    -- @type box<a> = a@ with @type t = box<t>@ is @t = t@, and only the
    -- substitution shows it.
    guarded table decl = walk mempty (tdName decl) (bodyOf table decl)
      where
        walk seen wanted ty = case ty of
          TNamed found args
            | found == wanted || found `S.member` seen ->
                Left (RecursiveType (tdSpan decl) (tdName decl))
            | otherwise -> case expand table found args of
                Just body -> walk (S.insert found seen) wanted body
                Nothing -> Right ()
          TFun from to -> mapM_ (walk seen wanted) from >> walk seen wanted to
          -- A field or a case guards what is inside it, and so does an
          -- array, which may be empty.
          TArray _ -> Right ()
          TRecord _ -> Right ()
          TVariant _ -> Right ()
          _ -> Right ()

-- | A declaration's body with every mention of a declared type turned into
-- a reference. That is the form every check below reads.
bodyOf :: TypeTable -> TypeDecl -> Ty
bodyOf table decl = maybe (tdType decl) snd (M.lookup (tdName decl) table)

-- | Every name a type mentions has to be declared, and with the number of
-- arguments it was written with.
--
-- A bare name that nothing declares stays a variable, which is how
-- @unbound : string -> a@ says "any type". A name with arguments can only be
-- a declared type, so this is where a wrong one is caught.
checkArities :: TypeTable -> Span -> Ty -> Either ResolveError ()
checkArities = checkAritiesFor mempty

-- | The same, where these variables are given arguments on purpose: a
-- class's, or one a constraint names. @t<a>@ with a type @T@ declared is
-- not @T@ written in lower case there.
checkAritiesFor :: S.Set TyVar -> TypeTable -> Span -> Ty -> Either ResolveError ()
checkAritiesFor meant table at whole = do
  go whole
  traverse_ (Left . VariableArity at) (mixedArity whole)
  where
    go ty = case ty of
      -- @list<Int>@ where @List@ is declared is a type written the old way,
      -- not a variable given an argument.
      TApply (TyVar spelled) args
        | not (S.member (TyVar spelled) meant),
          M.member (TyName (capitalised spelled)) table ->
            Left (LowercaseType at spelled)
        | otherwise -> mapM_ go args
      TNamed found args -> case M.lookup found table of
        Nothing -> Left (UnknownTypeName at found)
        Just (params, _)
          | length params /= length args ->
              Left (TypeArity at found (length params) (length args))
          | otherwise -> mapM_ go args
      TFun from to -> mapM_ go from >> go to
      TArray inner -> go inner
      TRecord fields -> mapM_ (go . snd) fields
      TVariant cases -> mapM_ (go . snd) cases
      TConstrained inner _ -> go inner
      _ -> Right ()

-- | How many type arguments each variable of a written type is given, at
-- each place it is written. A constraint's variable is not counted.
applications :: Ty -> M.Map TyVar (S.Set Int)
applications = \case
  TVar v -> M.singleton v (S.singleton 0)
  TApply v args -> M.unionsWith (<>) (M.singleton v (S.singleton (length args)) : map applications args)
  TNamed _ args -> M.unionsWith (<>) (map applications args)
  TArray held -> applications held
  TFun from to -> M.unionsWith (<>) (applications to : map applications from)
  TRecord fields -> M.unionsWith (<>) (map (applications . snd) fields)
  TVariant cases -> M.unionsWith (<>) (map (applications . snd) cases)
  TConstrained inner _ -> applications inner
  _ -> mempty

-- | A variable one type gives different numbers of type arguments.
mixedArity :: Ty -> Maybe TyVar
mixedArity ty = case [v | (v, counts) <- M.toList (applications ty), S.size counts > 1] of
  (v : _) -> Just v
  [] -> Nothing

-- | A variable written with type arguments.
appliedVariable :: Ty -> Maybe TyVar
appliedVariable ty = case [v | (v, counts) <- M.toList (applications ty), any (> 0) (S.toList counts)] of
  (v : _) -> Just v
  [] -> Nothing

-- | How many type arguments a class's variable takes: none for @Show@,
-- one for @Functor@. resolve checks that every method agrees.
classArity :: ClassDecl -> Int
classArity c =
  maybe 0 S.findMax (M.lookup (cdParam c) (M.unionsWith (<>) (map (applications . msType) (cdMethods c))))

-- | The types a terminating program can produce a value of.
--
-- A record needs every field, a variant needs one case, and a scalar is one
-- already. An arrow is always one: a closure is built without running its
-- body, so a function that never returns is still a value.
--
-- Start with nothing and keep adding, so a name only counts once something
-- else has shown it can be built.
inhabited :: TypeTable -> S.Set TyName
inhabited table = settle mempty
  where
    settle known =
      let next = S.fromList [found | (found, (_, ty)) <- M.toList table, ok known ty]
       in if next == known then known else settle next
    -- A parameter counts as a type a value exists for, and the arguments of
    -- a name are not looked at. Every type that can be written in a
    -- parameter's place is one a value exists for: a declared name is
    -- checked here, and a shape is inhabited or it is refused where it is
    -- written.
    ok known ty = case ty of
      TNamed found _ -> found `S.member` known
      TRecord fields -> all (ok known . snd) fields
      TVariant cases -> any (ok known . snd) cases
      TFun _ _ -> True
      -- An empty array is one, whatever it would hold.
      TArray _ -> True
      _ -> True

-- | A match must have an arm for every case of its variant, and no others.
--
-- Which variant is worked out from the first arm, since a case name belongs
-- to one variant.
checkArms ::
  Span -> M.Map Label [Label] -> [Arm (Expr Span)] -> Either ResolveError ()
checkArms ann cases arms = case arms of
  [] -> Right ()
  (first : _) -> case M.lookup (armCase first) cases of
    -- No declaration says what the whole variant is, so there is no set of
    -- cases to check against. Only two arms for one case is still wrong.
    Nothing -> case firstDuplicate armCase arms of
      Just arm -> Left (DuplicateArm (armSpan arm) (armCase arm))
      Nothing -> Right ()
    Just declared -> do
      case firstDuplicate armCase arms of
        Just arm -> Left (DuplicateArm (armSpan arm) (armCase arm))
        Nothing -> Right ()
      case [c | c <- declared, c `notElem` map armCase arms] of
        (c : _) -> Left (MissingArm ann c)
        [] -> Right ()
      case [arm | arm <- arms, armCase arm `notElem` declared] of
        (arm : _) -> Left (ArmNotInVariant (armSpan arm) (armCase arm))
        [] -> Right ()

-- | A @_@ arm becomes one arm for each case the match does not name, each
-- with the same body. The parser only lets @_@ be last, after a case.
coverRest :: M.Map Label [Label] -> [Arm (Expr Span)] -> Either ResolveError [Arm (Expr Span)]
coverRest cases arms = case break ((== wildcardCase) . armCase) arms of
  (named@(first : _), [wild]) -> case M.lookup (armCase first) cases of
    Nothing
      | madeUpArm wild -> Left (CaseInPatternUndeclared (armSpan wild))
      | otherwise -> Left (WildcardUndeclared (armSpan wild))
    Just declared -> case [c | c <- declared, c `notElem` map armCase named] of
      -- A case in a pattern whose variant has only that case always
      -- matches, so its made-up arm for the rest has nothing to do. A @_@
      -- the source wrote may still take what the arms for a case leave,
      -- which the parser has put in as that case's last arm, and it said
      -- already whether the @_@ can run at all.
      [] -> Right named
      rest -> Right (named <> [wild {armCase = c} | c <- rest])
  _ -> Right arms
  where
    -- A source @_@ binds @_@. The one 'tryPattern' makes binds a made-up
    -- name.
    madeUpArm wild = "$" `T.isPrefixOf` coerceName (armBind wild)
    coerceName (Identifier spelled) = spelled

-- | An arm has no span of its own, so point at its body.
armSpan :: Arm (Expr Span) -> Span
armSpan = exprAnn . armBody

-- | A handler must supply a clause for every operation of its effect, and no
-- others.
checkHandler ::
  Span -> M.Map Effect [Operation] -> Handler (Expr Span) -> Either ResolveError ()
checkHandler ann effects handler =
  case M.lookup effectName effects of
    Nothing -> Left (UnknownEffect ann effectName)
    Just declared -> do
      case firstDuplicate cOperation clauses of
        Just clause ->
          Left (DuplicateClause (clauseSpan clause) effectName (cOperation clause))
        Nothing -> Right ()
      case [o | o <- declared, o `notElem` supplied] of
        (o : _) -> Left (MissingClause ann effectName o)
        [] -> Right ()
      case [c | c <- clauses, cOperation c `notElem` declared] of
        (c : _) -> Left (ClauseNotInEffect (clauseSpan c) effectName (cOperation c))
        [] -> Right ()
  where
    effectName = hEffect handler
    clauses = hClauses handler
    supplied = map cOperation clauses

-- | A clause has no span of its own, so point at its body.
clauseSpan :: Clause (Expr Span) -> Span
clauseSpan = exprAnn . cBody

-- | The first element whose key was already seen.
firstDuplicate :: (Ord k) => (a -> k) -> [a] -> Maybe a
firstDuplicate key = go S.empty
  where
    go _ [] = Nothing
    go seen (x : xs)
      | key x `S.member` seen = Just x
      | otherwise = go (S.insert (key x) seen) xs
