{-# LANGUAGE OverloadedStrings #-}

-- | What is not wrong with a file, but is most likely a mistake: a binding,
-- a type or an import that nothing the file runs, tests or exports uses.
--
-- A warning stops nothing. The editor shows it beside the errors, and
-- @compiler --check@ prints it; @--strict@ makes it fail the command, the
-- way an error does.
--
-- __What is used.__ Something is used when what the file runs reaches it:
-- the expression at the end of its block, each test, what it exports, and
-- every declaration of an effect, a class or an instance. A use counts
-- only from something used, so a function that only an unused function
-- calls is unused too, and so is a type only its signature names. A
-- binding of a @let rec@ group that only its own body reads is not read.
--
-- A binding is still worked out when nothing reads it, unless it is a
-- value: a lambda, a name, a literal, or a record or a case of values. So
-- what an unused binding names counts as used when the binding calls or
-- performs, and not when it is a value. @let x = f 1;@ runs @f@ whether
-- or not anything reads @x@.
--
-- Only what the file reaches is reported: the bindings inside an unused
-- function go when it goes, so they say nothing.
--
-- __Bindings.__ A @let@ or @let rec@ binding that is not read. A name that
-- starts with @_@ says it is not meant to be read, so it is left alone, and
-- @let _ = e@ is how to run something for what it does. A parameter, the
-- name an arm or a clause binds, and the continuation of a clause are not
-- asked about: an arm or a clause has to bind one whether it reads it or
-- not.
--
-- __Types.__ A type the file declares, when nothing used names the type or
-- one of its cases. A type that only its own body names is not named.
--
-- __Imports.__ An item of an import, when nothing used names anything it
-- brings. An effect brings its operations and a class its methods, so
-- performing one is a use. An item of an @export import@ is passed on,
-- which is a use. See 'Compiler.Load.linkWritten'.
module Compiler.Warn
  ( Warning (..),
    warnings,
  )
where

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
    ImportItem (..),
    InstanceDecl (..),
    Label (..),
    MethodSig (..),
    OpSig (..),
    Operation (..),
    Program (..),
    RecBinding (..),
    Span (..),
    TestDecl (..),
    Ty (..),
    TyName (..),
    TyVar (..),
    TypeDecl (..),
    constructors,
    importedAs,
  )
import Data.Char (isAlphaNum)
import Data.List (sortOn)
import Data.Map qualified as M
import Data.Set qualified as S
import Data.Text (Text)
import Data.Text qualified as T

-- | Where it is, in characters from the start of the file, and what it
-- says.
data Warning = Warning
  { warningSpan :: Span,
    warningMessage :: String
  }
  deriving (Eq, Show)

-- | Every warning for one file, in the order they are in it: its text, its
-- tree as it was written, and each import item with whether it is written
-- @export import@ and the names of what it brings.
warnings :: Text -> Program Span -> [(ImportItem, Bool, [Text])] -> [Warning]
warnings source program imports =
  sortOn
    (spanStart . warningSpan)
    ( [ Warning (iiSpan it) (T.unpack (importedAs it) <> " is imported and never used")
      | (it, False, brought) <- imports,
        not (any (`S.member` named) brought)
      ]
        <> [ Warning (binderSpan source at name) (T.unpack name <> " is bound and never used. Call it _" <> T.unpack name <> " if that is on purpose")
           | (binder@(_, Identifier name), at) <- foundSeen found,
             not (S.member binder (foundRefs found))
           ]
        <> [ Warning (nameSpan source (tdSpan d) n) ("the type " <> T.unpack n <> " is declared and never used")
           | d@TypeDecl {tdName = TyName n} <- pTypes program,
             -- A type the parser has and the file did not write is at
             -- nowhere.
             spanEnd (tdSpan d) > spanStart (tdSpan d),
             not (S.member (spanStart (tdSpan d)) exported),
             not (S.member (tdName d) liveTypes)
           ]
    )
  where
    exported = S.fromList (pExports program)
    found = reach source program
    (liveTypes, named) = typesUsed program exported (foundNames found)

-- | A binding: where its @let@ starts, and its name. Each binding of a
-- @let rec@ group has the group's start.
type Binder = (Int, Identifier)

-- | What a walk of what is used finds.
data Found = Found
  { -- | The bindings it reads.
    foundRefs :: S.Set Binder,
    -- | Every name it writes that is not a binding of the file's: a type,
    -- a case, an effect, an operation, or a value that is imported or
    -- every program's.
    foundNames :: S.Set Text,
    -- | Each binding it passes that may be reported, with its span.
    foundSeen :: [(Binder, Span)]
  }

instance Semigroup Found where
  Found a b c <> Found a' b' c' = Found (a <> a') (b <> b') (c <> c')

instance Monoid Found where
  mempty = Found mempty mempty mempty

-- | One walk of a file: what it finds whatever is read, and, for each
-- binding whose value counts only once something reads it, what that
-- value finds.
data Walked = Walked Found (M.Map Binder Found)

instance Semigroup Walked where
  Walked a m <> Walked b n = Walked (a <> b) (M.unionWith (<>) m n)

instance Monoid Walked where
  mempty = Walked mempty M.empty

-- | What the file runs, tests and exports reaches, once nothing more is
-- reached. What an unread value names counts for nothing until something
-- reads the value. The file is walked once, and each value's findings are
-- kept under its binding, so reading a binding adds what its value finds
-- without walking the file again.
reach :: Text -> Program Span -> Found
reach source program =
  base <> foldMap (\b -> M.findWithDefault mempty b guarded) (S.toList live)
  where
    Walked base guarded = walkFile
    live = close S.empty (S.toList (foundRefs base))
    -- Each binding read, and each one its value reads, once.
    close seenSoFar = \case
      [] -> seenSoFar
      b : todo
        | S.member b seenSoFar -> close seenSoFar todo
        | otherwise -> close (S.insert b seenSoFar) (maybe [] (S.toList . foundRefs) (M.lookup b guarded) <> todo)

    exported = S.fromList (pExports program)

    walkFile =
      walk M.empty (pBody program)
        <> foldMap (\t -> walk (topsAbove (spanStart (testSpan t))) (testBody t)) (pTests program)

    -- The file's own bindings a test sees: those above it, the last of
    -- each name.
    topsAbove at = M.fromList [(n, Just binder) | binder@(start, n) <- tops (pBody program), start < at]
    tops (Expr at body) = case body of
      Let n _ _ rest -> (spanStart at, n) : tops rest
      LetRec group rest -> [(spanStart at, rbName b) | b <- group] <> tops rest
      _ -> []

    -- Each name in scope is a binding of the file's, or a parameter, which
    -- is Nothing. A name in none is imported or every program's.
    --
    -- A value that counts only once read goes under its binding: a value
    -- the file wrote with @let@ and may be warned about, that does nothing
    -- but build a value.
    walk :: M.Map Identifier (Maybe Binder) -> Expr Span -> Walked
    walk env (Expr at body) = case body of
      Var n@(Identifier v) -> case M.lookup n env of
        Just (Just binder) -> always mempty {foundRefs = S.singleton binder}
        Just Nothing -> mempty
        Nothing -> names [v]
      Lambda params inner -> walk (foldl (\acc (p, _) -> M.insert p Nothing acc) env params) inner
      Let n said bound rest ->
        let binder = (spanStart at, n)
            reported = reportable at n
            value = walk env bound <> foldMap (names . S.toList . tyNames) said
         in (if not reported || not (isValue bound) then value else under binder value)
              <> seen reported binder
              <> walk (M.insert n (Just binder) env) rest
      LetRec group rest ->
        let inner = foldr (\b -> M.insert (rbName b) (Just (spanStart at, rbName b))) env group
            one b =
              let binder = (spanStart at, rbName b)
                  reported = reportable at (rbName b)
                  value = walk (foldl (\acc p -> M.insert p Nothing acc) inner (rbParams b)) (rbBody b) <> foldMap (names . S.toList . tyNames) (rbSignature b)
               in (if not reported then value else under binder value)
                    <> seen reported binder
         in foldMap one group <> walk inner rest
      Match subject arms ->
        walk env subject
          <> names [c | Label c <- map armCase arms]
          <> foldMap (\arm -> walk (M.insert (armBind arm) Nothing env) (armBody arm)) arms
      Variant (Label c) payload -> names [c] <> walk env payload
      Perform (Effect e) (Operation o) arg -> names [e, o] <> walk env arg
      Handle handled handler ->
        let Effect e = hEffect handler
            held = maybe env (\(n, _) -> M.insert n Nothing env) (hState handler)
         in walk env handled
              <> names (e : [o | Operation o <- map cOperation (hClauses handler)])
              <> foldMap (walk env . snd) (hState handler)
              <> foldMap (\(n, returned) -> walk (M.insert n Nothing held) returned) (hReturn handler)
              <> foldMap (\c -> walk (M.insert (cParam c) Nothing (M.insert (cContinuation c) Nothing held)) (cBody c)) (hClauses handler)
      other -> foldMap (walk env) other
      where
        seen reported binder = if reported then always mempty {foundSeen = [(binder, at)]} else mempty

    always found = Walked found M.empty
    -- What a value finds, counted once its binding is read. What it finds
    -- under bindings of its own stays under those.
    under binder (Walked found inner) = Walked mempty (M.insertWith (<>) binder found inner)

    names ns = always mempty {foundNames = S.fromList ns}

    -- A binding the source wrote with @let@, under a name it can write
    -- that does not start with @_@, and not exported. The parser binds
    -- names of its own, for a pattern, a test or an instance, and those
    -- start with something else.
    reportable at (Identifier name) =
      written name
        && startsWithLet (spanStart at)
        && not (S.member (spanStart at) exported)

    written name = case T.uncons name of
      Just (c, _) -> c /= '_' && T.all nameChar name
      Nothing -> False

    startsWithLet at =
      let rest = T.drop at source
       in "let" `T.isPrefixOf` rest && maybe True (not . nameChar) (fmap fst (T.uncons (T.drop 3 rest)))

-- | Whether working out an expression does nothing but build a value, so
-- an unread binding of it runs nothing it names.
isValue :: Expr a -> Bool
isValue (Expr _ body) = case body of
  Lambda {} -> True
  Var _ -> True
  Lit _ -> True
  Record fields -> all (isValue . snd) fields
  Variant _ payload -> isValue payload
  Field record _ -> isValue record
  _ -> False

-- | The types a file uses, and every name it uses with them. A type is used
-- when a name used is its own or one of its cases, or it is exported, and
-- then what its declaration names is used too. Every effect, class and
-- instance is used.
typesUsed :: Program Span -> S.Set Int -> S.Set Text -> (S.Set TyName, S.Set Text)
typesUsed program exported fromCode = go S.empty (fromCode <> declared)
  where
    declared =
      S.unions
        ( [foldMap (\op -> tyNames (opParam op) <> tyNames (opResult op)) (edOps d) | d <- pDecls program]
            <> [ S.fromList [s | TyName s <- cdSupers d] <> foldMap (tyNames . msType) (cdMethods d)
               | d <- pClasses program
               ]
            <> [ S.fromList (typeName (inClass i) : [typeName c | (c, _) <- inContext i]) <> tyNames (inType i)
               | i <- pInstances program
               ]
        )
    go live named =
      let now =
            S.fromList
              [ tdName d
              | d@TypeDecl {tdName = TyName n} <- pTypes program,
                S.member (spanStart (tdSpan d)) exported
                  || any (`S.member` named) (n : [c | (Label c, _) <- constructors d])
              ]
          named' = named <> foldMap typeDeclNames [d | d <- pTypes program, S.member (tdName d) now]
       in if now == live && named' == named then (live, named) else go now named'
    typeName (TyName t) = t

-- | Every name a type's declaration writes: the types and cases in its
-- body, and what its defaults name. Its own name is not one, unless its
-- body names it again.
typeDeclNames :: TypeDecl -> S.Set Text
typeDeclNames d = tyNames (tdType d) <> foldMap (defaultNames . snd) (tdDefaults d)
  where
    -- A default names nothing but cases.
    defaultNames (Expr _ body) = case body of
      Variant (Label c) payload -> S.insert c (defaultNames payload)
      other -> foldMap defaultNames other

-- | Every type, case and class a written type names.
tyNames :: Ty -> S.Set Text
tyNames = \case
  TNamed (TyName n) args -> S.insert n (foldMap tyNames args)
  TVariant cases -> S.fromList [c | (Label c, _) <- cases] <> foldMap (tyNames . snd) cases
  TRecord fields -> foldMap (tyNames . snd) fields
  TFun from to -> foldMap tyNames from <> tyNames to
  TArray inner -> tyNames inner
  TApply _ args -> foldMap tyNames args
  TConstrained inner constraints -> S.fromList [c | (TyName c, _) <- constraints] <> tyNames inner
  -- Before a file is resolved, a type's name in a signature may still be
  -- a variable.
  TVar (TyVar v) -> S.singleton v
  _ -> S.empty

-- | Where a binding's name is written: the first time inside the span
-- that the word before it is @let@, @rec@ or @and@. A @let rec@ group's
-- span covers every binding of it, and one body may call the next before
-- its @and@.
binderSpan :: Text -> Span -> Text -> Span
binderSpan source at@(Span from to) name =
  case [s | s <- occurrences source at name, wordBefore (spanStart s) `elem` ["let", "rec", "and"]] of
    (s : _) -> s
    [] -> nameSpan source (Span from to) name
  where
    wordBefore i = T.takeWhileEnd nameChar (T.stripEnd (T.take i source))

-- | Each place inside a span where a name is written as a whole word.
occurrences :: Text -> Span -> Text -> [Span]
occurrences source (Span from to) name = go from
  where
    go i
      | i >= to = []
      | otherwise =
          let (before, after) = T.breakOn name (T.drop i source)
              at = i + T.length before
           in if T.null after || at >= to
                then []
                else
                  if boundary (at - 1) && boundary (at + T.length name)
                    then Span at (at + T.length name) : go (at + 1)
                    else go (at + 1)
    boundary i = i < 0 || maybe True (not . nameChar) (charAt i)
    charAt i = fmap fst (T.uncons (T.drop i source))

-- | Where a name is first written as a whole word inside a span, which is
-- where a declaration or a binding that starts the span names it: nothing
-- between its keyword and its name can be that word. The keyword, when
-- the name is not there.
nameSpan :: Text -> Span -> Text -> Span
nameSpan source at@(Span from _) name = case occurrences source at name of
  (s : _) -> s
  [] -> Span from (from + 3)

nameChar :: Char -> Bool
nameChar c = isAlphaNum c || c == '_' || c == '\''
