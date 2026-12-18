{-# LANGUAGE OverloadedStrings #-}

-- | What a property's arguments are made of, making them up, and making a
-- failing one smaller.
--
-- A property's parameter has a type the typechecker found. That type is a
-- 'Shape' here: the types a value can be made up for, with a declared type
-- kept by its name, so one that mentions itself is unfolded only as far as a
-- value goes. A shape is checked once, when the property is prepared, so
-- making up a value never meets a type it cannot make.
--
-- The values are the reference machine's, since that is what runs a test.
-- They come from a seed, so the same property gets the same arguments every
-- time it runs.
module Compiler.Property
  ( Shape,
    shapeOf,
    Seed,
    seedOf,
    Gen,
    runGen,
    arbitrary,
    shrinks,
    renderArgument,
    writtenAs,
    caseSize,
    countOf,
    listed,
  )
where

import Compiler (Value (..))
import Compiler.Typecheck.Types (Type (..), splitRows)
import Compiler.Types
import Control.Monad (replicateM, unless)
import Data.Bits (shiftR, xor)
import Data.ByteString qualified as BS
import Data.Foldable (toList)
import Data.List (intercalate, nub)
import Data.Map qualified as M
import Data.Sequence qualified as Seq
import Data.Set qualified as S
import Data.Text qualified as T
import Data.Word (Word64)

-- | A type a value can be made up for.
data Shape
  = SInt
  | SBool
  | SString
  | SChar
  | SFloat
  | SInt64
  | SUnit
  | -- | Fields in label order, the order a record value keeps them in.
    SRecord [(Label, Shape)]
  | SVariant [(Label, Shape)]
  | -- | A declared type and its arguments. What it stands for is found in
    -- the table when a value of it is made.
    SNamed TyName [Shape]
  | SArray Shape
  deriving (Eq, Ord, Show)

-- | The shape of a parameter's type, or why nothing can be made up for it.
--
-- A type that is still a variable is any type, and nothing is made up for
-- any type. A function cannot be compared, and an open record or variant
-- does not say what it holds. A declared type all of whose cases refer back
-- to it has no value that ends.
shapeOf :: TypeTable -> Type -> Either String Shape
shapeOf table ty = do
  shape <- go ty
  ends table shape
  pure shape
  where
    go = \case
      TypeInt -> Right SInt
      TypeBool -> Right SBool
      TypeString -> Right SString
      TypeChar -> Right SChar
      TypeFloat -> Right SFloat
      TypeInt64 -> Right SInt64
      TypeUnit -> Right SUnit
      TypeRecord fields Nothing -> SRecord . sortFields <$> traverse (traverse go) fields
      TypeRecord _ (Just _) -> Left "an open record, which does not say which fields it has"
      TypeVariant cases Nothing -> SVariant <$> traverse (traverse go) cases
      TypeVariant _ (Just _) -> Left "an open variant, which does not say which cases it has"
      -- The hidden rows say what a function in it performs, and a made-up
      -- value holds no function.
      TypeNamed name args -> SNamed name <$> traverse go (fst (splitRows args))
      TypeRow _ -> Left "an effect row, which is not a value"
      TypeArray inner -> SArray <$> go inner
      TypeFun {} -> Left "a function, and nothing can compare a made-up function"
      TypeVar _ -> Left "not known, and nothing is made up for any type. A signature says which type it means"
      TypeRigid _ _ -> Left "not known, and nothing is made up for any type. A signature says which type it means"
      TypeApply {} -> Left "not known, and nothing is made up for any type. A signature says which type it means"

-- | What a declared type stands for, with its arguments put in.
unfold :: TypeTable -> TyName -> [Shape] -> Either String Shape
unfold table name args = case M.lookup name table of
  Nothing -> Left ("the type " <> spellName name <> ", which is not declared")
  Just (params, body) -> fromTy (M.fromList (zip params args)) body
  where
    fromTy env = \case
      TConstrained inner _ -> fromTy env inner
      TInt -> Right SInt
      TBool -> Right SBool
      TString -> Right SString
      TChar -> Right SChar
      TFloat -> Right SFloat
      TInt64 -> Right SInt64
      TUnit -> Right SUnit
      TRecord fields -> SRecord . sortFields <$> traverse (traverse (fromTy env)) fields
      TVariant cases -> SVariant <$> traverse (traverse (fromTy env)) cases
      TNamed other more -> SNamed other <$> traverse (fromTy env) more
      TArray inner -> SArray <$> fromTy env inner
      TVar v -> maybe (Left ("the type " <> spellName name <> ", whose parameter is not given")) Right (M.lookup v env)
      TFun _ _ -> Left ("the type " <> spellName name <> ", which holds a function, and nothing can compare a made-up function")
      TApply _ _ -> Left ("the type " <> spellName name <> ", whose parameter takes arguments")

spellName :: TyName -> String
spellName (TyName n) = T.unpack (T.takeWhile (/= '#') n)

-- | Every declared type a shape reaches can be unfolded, and a variant
-- among them has a case that does not refer back to it, so a value ends.
ends :: TypeTable -> Shape -> Either String ()
ends table = go S.empty
  where
    go seen = \case
      SRecord fields -> mapM_ (go seen . snd) fields
      SVariant cases -> mapM_ (go seen . snd) cases
      SArray inner -> go seen inner
      SNamed name args
        | S.member (name, args) seen -> pure ()
        | otherwise -> do
            mapM_ (go seen) args
            body <- unfold table name args
            case body of
              SVariant cases ->
                unless (any (not . mentions name . snd) cases) $
                  Left ("the type " <> spellName name <> ", every case of which refers back to it, so no value of it ends")
              _ -> pure ()
            go (S.insert (name, args) seen) body
      _ -> pure ()

-- | Whether a shape names a declared type, anywhere but inside another
-- one's unfolding.
mentions :: TyName -> Shape -> Bool
mentions name = \case
  SNamed other args -> other == name || any (mentions name) args
  SRecord fields -> any (mentions name . snd) fields
  SVariant cases -> any (mentions name . snd) cases
  SArray inner -> mentions name inner
  _ -> False

-------------------------------------------------------------------------------
-- listing every value
-------------------------------------------------------------------------------

-- | How many values a shape has, or 'Nothing' when they are too many to
-- list: an int, a string, an array, and a type that refers back to itself.
countOf :: TypeTable -> Shape -> Maybe Integer
countOf table = go S.empty
  where
    go seen = \case
      SBool -> Just 2
      SUnit -> Just 1
      SInt -> Nothing
      SString -> Nothing
      SChar -> Nothing
      SFloat -> Nothing
      SInt64 -> Nothing
      SArray _ -> Nothing
      SRecord fields -> product <$> traverse (go seen . snd) fields
      SVariant cases -> sum <$> traverse (go seen . snd) cases
      SNamed name args
        | S.member (name, args) seen -> Nothing
        | otherwise -> either (const Nothing) (go (S.insert (name, args) seen)) (unfold table name args)

-- | Every value of a shape that 'countOf' counts, the smallest first: a
-- variant's cases in the order they were declared, and a record's values
-- with its first field changing slowest.
listed :: TypeTable -> Shape -> [Value a]
listed table = \case
  SBool -> [VLit (LBool False), VLit (LBool True)]
  SUnit -> [VLit LUnit]
  SRecord fields -> map VRecord (traverse (\(label, shape) -> map (label,) (listed table shape)) fields)
  SVariant cases -> [VVariant label v | (label, shape) <- cases, v <- listed table shape]
  SNamed name args -> either (const []) (listed table) (unfold table name args)
  _ -> []

-------------------------------------------------------------------------------
-- making values up
-------------------------------------------------------------------------------

-- | Where a run of made-up values starts.
newtype Seed = Seed Word64

-- | The seed of a property: the first eight bytes of the hash of its title.
seedOf :: BS.ByteString -> Seed
seedOf bytes = Seed (BS.foldl' (\n byte -> n * 256 + fromIntegral byte) 0 (BS.take 8 bytes))

-- | Something made up from a seed. SplitMix64: each step adds a constant
-- and mixes the sum, so every seed gives a different, even run of numbers.
newtype Gen a = Gen (Word64 -> (a, Word64))

instance Functor Gen where
  fmap f (Gen g) = Gen (\s -> let (a, s') = g s in (f a, s'))

instance Applicative Gen where
  pure a = Gen (\s -> (a, s))
  Gen f <*> Gen g = Gen (\s -> let (h, s') = f s; (a, s'') = g s' in (h a, s''))

instance Monad Gen where
  Gen g >>= f = Gen (\s -> let (a, s') = g s; Gen h = f a in h s')

runGen :: Gen a -> Seed -> (a, Seed)
runGen (Gen g) (Seed s) = let (a, s') = g s in (a, Seed s')

word :: Gen Word64
word = Gen $ \s ->
  let s' = s + 0x9e3779b97f4a7c15
      z1 = (s' `xor` (s' `shiftR` 30)) * 0xbf58476d1ce4e5b9
      z2 = (z1 `xor` (z1 `shiftR` 27)) * 0x94d049bb133111eb
   in (z2 `xor` (z2 `shiftR` 31), s')

-- | A whole number from @low@ to @high@, both included.
between :: Int -> Int -> Gen Int
between low high
  | high <= low = pure low
  | otherwise = (\w -> low + fromIntegral (w `mod` fromIntegral (high - low + 1))) <$> word

-- | One of a list that is not empty.
oneOf :: [a] -> Gen a
oneOf xs = (xs !!) <$> between 0 (length xs - 1)

-- | How big the values of case @n@ are. The size goes round from 0 to 99,
-- so every hundred cases has small ones as well as big ones.
caseSize :: Int -> Int
caseSize n = n `mod` 100

-- | A value of a shape, at a size. An int grows from zero towards the ends
-- of 32 bits as the size does, and is 0, 1 or -1 one time in ten. A string
-- grows longer, and from size 50 one character in four is not ASCII. A list
-- is a variant whose case refers back to its type: that case is chosen less
-- often as the size falls, and the value inside it is one size smaller, so
-- a list is never longer than the size.
arbitrary :: TypeTable -> Int -> Shape -> Gen (Value a)
arbitrary table size = \case
  SInt -> VLit . LInt <$> int
  SBool -> VLit . LBool <$> oneOf [False, True]
  SUnit -> pure (VLit LUnit)
  SString -> VLit . LString . T.pack <$> string
  SChar -> VLit . LChar <$> character
  -- Quarters, so a sum of a few is exact and an answer reads plainly.
  SFloat -> VLit . LFloat . (/ 4) . fromIntegral <$> int
  SInt64 -> VLit . LInt64 . fromIntegral <$> int
  SRecord fields -> VRecord <$> traverse (traverse (arbitrary table size)) fields
  SVariant cases -> do
    (label, payload) <- oneOf cases
    VVariant label <$> arbitrary table size payload
  SArray inner -> do
    n <- between 0 (size `div` 2)
    VArray . Seq.fromList <$> replicateM n (arbitrary table (size `div` 2) inner)
  SNamed name args -> case unfold table name args of
    Left _ -> pure (VLit LUnit)
    Right (SVariant cases) -> do
      let (back, base) = (filter (mentions name . snd) cases, filter (not . mentions name . snd) cases)
      roll <- between 0 (size + 1)
      if null base || (size > 0 && not (null back) && roll < size)
        then do
          (label, payload) <- oneOf (if null back then base else back)
          VVariant label <$> arbitrary table (size - 1) payload
        else do
          (label, payload) <- oneOf base
          VVariant label <$> arbitrary table size payload
    Right other -> arbitrary table size other
  where
    int = do
      edge <- between 0 9
      if edge == 0
        then oneOf [0, 1, -1]
        else do
          let bound = if size <= 0 then 0 else min 2147483647 (2 ^ min 31 (size * 31 `div` 99) :: Int)
          between (negate bound) bound
    string = do
      n <- between 0 (size `div` 4)
      replicateM n character
    -- Printable ASCII, and from size 50 one in four is not ASCII.
    character = do
      wide <- between 0 3
      if size >= 50 && wide == 0
        then oneOf "éλß中😀"
        else toEnum <$> between 32 126

-------------------------------------------------------------------------------
-- making a failing value smaller
-------------------------------------------------------------------------------

-- | Values a little smaller than this one, the smallest first. An int
-- moves towards zero, a string and an array get shorter, a record shrinks
-- one field at a time, and a variant moves to a case that does not refer
-- back to its type, or to a value of its own type inside it.
shrinks :: (Eq a) => TypeTable -> Shape -> Value a -> [Value a]
shrinks table shape value = case (shape, value) of
  -- Zero, then each step towards zero half the one before: n - n/2, n - n/4
  -- and on to n - 1. So a failure that needs n to be big is found again in
  -- a few runs for each bit, not one run for each number.
  (SInt, VLit (LInt n)) -> map (VLit . LInt) (nub (filter (/= n) ([0 | n /= 0] <> [negate n | n < 0] <> [n - i | i <- takeWhile (/= 0) (iterate (`quot` 2) n)])))
  (SBool, VLit (LBool True)) -> [VLit (LBool False)]
  (SChar, VLit (LChar c)) -> [VLit (LChar 'a') | c /= 'a']
  (SFloat, VLit (LFloat x)) -> [VLit (LFloat 0) | x /= 0]
  (SInt64, VLit (LInt64 n)) -> [VLit (LInt64 0) | n /= 0]
  (SString, VLit (LString s)) -> map (VLit . LString . T.pack) (shorter (T.unpack s) <> plainer (T.unpack s))
  (SRecord fields, VRecord held) ->
    [ VRecord (replaceAt i (label, smaller) held)
    | (i, (label, v)) <- zip [0 ..] held,
      Just fieldShape <- [lookup label fields],
      smaller <- shrinks table fieldShape v
    ]
  (SVariant cases, VVariant label payload) -> payloadShrinks cases label payload
  (SArray inner, VArray held) ->
    let xs = toList held
     in map (VArray . Seq.fromList) (shorter xs <> [replaceAt i smaller xs | (i, x) <- zip [0 ..] xs, smaller <- shrinks table inner x])
  (SNamed name args, VVariant label payload)
    | Right (SVariant cases) <- unfold table name args ->
        let base = [(l, p) | (l, p) <- cases, not (mentions name p)]
            simplest = [VVariant l (fst (runGen (arbitrary table 0 p) (Seed 0))) | (l, p) <- base]
            inside = maybe [] (\p -> ownInside name args p payload) (lookup label cases)
         in filter (not . same value) (nub' (simplest <> inside)) <> payloadShrinks cases label payload
  (SNamed name args, _) -> either (const []) (\other -> shrinks table other value) (unfold table name args)
  _ -> []
  where
    payloadShrinks cases label payload = case lookup label cases of
      Just p -> [VVariant label smaller | smaller <- shrinks table p payload]
      Nothing -> []
    -- Every value of the same declared type held inside a payload: a
    -- list's tail, a tree's branches.
    ownInside name args p v = case (p, v) of
      (SNamed other more, _) | other == name && more == args -> [v]
      (SRecord fields, VRecord held) -> concat [ownInside name args fs x | (label, x) <- held, Just fs <- [lookup label fields]]
      (SArray inner, VArray held) -> concatMap (ownInside name args inner) (toList held)
      _ -> []
    nub' = foldr (\x acc -> if any (same x) acc then acc else x : acc) []
    same a b = renderArgument a == renderArgument b
    shorter xs
      | null xs = []
      | otherwise = nub ([[]] <> concat [[take h xs, drop h xs] | let { h = length xs `div` 2 }, h > 0] <> [deleteAt i xs | i <- [0 .. length xs - 1]])
    plainer s = [replaceAt i 'a' s | (i, c) <- zip [0 ..] s, c /= 'a']
    replaceAt :: Int -> b -> [b] -> [b]
    replaceAt i x xs = take i xs <> [x] <> drop (i + 1) xs
    deleteAt :: Int -> [b] -> [b]
    deleteAt i xs = take i xs <> drop (i + 1) xs

-------------------------------------------------------------------------------
-- reports
-------------------------------------------------------------------------------

-- | A made-up argument, written as the expression that builds it.
--
-- The shape says what the value is, which the value cannot: a declared
-- record is built by its name, so a value of one is written
-- @Coord { x: 1, y: 2 }@ and not as the shape it stands for.
writtenAs :: TypeTable -> Shape -> Value a -> Expr Span
writtenAs table = go
  where
    node = Expr (Span 0 0)
    go shape value = case (shape, value) of
      (SNamed name args, _) -> case unfold table name args of
        Right inner@(SRecord _)
          | VRecord _ <- value -> node (Variant (constructorOf name) (go inner value))
        Right inner -> go inner value
        Left _ -> plain value
      (SRecord fields, VRecord held) ->
        node (Record [(label, maybe (plain v) (`go` v) (lookup label fields)) | (label, v) <- held])
      (SVariant cases, VVariant label payload) ->
        node (Variant label (maybe (plain payload) (`go` payload) (lookup label cases)))
      (SArray held, VArray values) -> node (Prim PArray (map (go held) (toList values)))
      _ -> plain value
    -- What a value says by itself, when no shape says more.
    plain = \case
      VLit lit -> node (Lit lit)
      VRecord fields -> node (Record [(label, plain v) | (label, v) <- fields])
      VVariant label payload -> node (Variant label (plain payload))
      VArray values -> node (Prim PArray (map plain (toList values)))
      _ -> node (Lit LUnit)
    constructorOf (TyName n) = Label n

-- | An argument the way a program would write it.
renderArgument :: Value a -> String
renderArgument = go False
  where
    go nested = \case
      VLit (LInt n)
        | n < 0 && nested -> "(" <> show n <> ")"
      VLit lit -> show lit
      VRecord [] -> "{}"
      VRecord fields -> "{ " <> intercalate ", " [T.unpack (plain name) <> ": " <> go False v | (Label name, v) <- fields] <> " }"
      VVariant (Label name) (VLit LUnit) -> T.unpack (plain name)
      VVariant (Label name) payload ->
        let written = T.unpack (plain name) <> " " <> go True payload
         in if nested then "(" <> written <> ")" else written
      VArray values -> "[" <> intercalate ", " (map (go False) (toList values)) <> "]"
      _ -> "<function>"
    plain = T.takeWhile (/= '#')
