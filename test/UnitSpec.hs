{-# LANGUAGE OverloadedStrings #-}

-- | Units, and that their hashes only change when they should.
--
-- A hash that changes when nothing it stands for did is a cache that never
-- hits, and nothing else would notice. So two properties run over every case
-- file: moving the whole program down the file changes no hash, and adding
-- an unrelated unit at the head of the block changes none of the others.
module UnitSpec (unitTests) where

import Compiler.Typecheck (CacheStats (..), emptyTypeCache, typecheckCached)
import Compiler.Types (Effect (..), Expr (..), Identifier (..), MemberComments (..), Program (..), Span (..), TyName (..), TypeDecl (..), TypeDocs (..))
import Compiler.Unit
import Data.ByteString qualified as BS
import Data.List (sort, (\\))
import Data.Map qualified as M
import Data.Maybe (catMaybes)
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding qualified as TE
import Parser (parseProgram)
import System.Directory (doesFileExist, listDirectory)
import System.FilePath ((</>))
import Test.Tasty
import Test.Tasty.HUnit

unitTests :: IO TestTree
unitTests = do
  corpus <- traverse group ["passing", "failing"]
  pure (testGroup "Units" (examples : corpus))

-------------------------------------------------------------------------------
-- every case file
-------------------------------------------------------------------------------

group :: FilePath -> IO TestTree
group name = do
  let dir = "test" </> "cases" </> name
  entries <- sort <$> listDirectory dir
  cases <- traverse (one dir) entries
  pure (testGroup name (catMaybes cases))

one :: FilePath -> FilePath -> IO (Maybe TestTree)
one dir caseName = do
  let path = dir </> caseName </> "input.hnd"
  hasInput <- doesFileExist path
  if not hasInput
    then pure Nothing
    else do
      source <- TE.decodeUtf8 <$> BS.readFile path
      pure $ case parseProgram source of
        -- A case that does not parse has no units.
        Left _ -> Nothing
        Right program ->
          Just $
            testGroup
              caseName
              [ testCase "moved down the file" (moved source program),
                testCase "an unrelated unit added" (added source program),
                testGroup
                  "typechecked from the cache"
                  [ testCase "again" (cachedAgain program),
                    testCase "moved down the file" (cachedMoved source program),
                    testCase "an unrelated unit added" (cachedAdded source program)
                  ]
              ]

-- | The whole program, further down the file.
movedDown :: Text -> Program Span
movedDown source = parsed ("\n\n-- above everything\n" <> source)

-- | A new unit where the block starts, so it is the first value unit and
-- every unit after it moves one place along.
withUnrelated :: Text -> Program Span -> Program Span
withUnrelated source program =
  let bytes = TE.encodeUtf8 source
      at = spanStart (exprAnn (pBody program))
      (front, back) = BS.splitAt at bytes
   in parsed (TE.decodeUtf8 (front <> "let unrelated_to_this_test u = u\n" <> back))

moved :: Text -> Program Span -> Assertion
moved source program =
  assertEqual
    "a hash changed when only the spans did"
    (hashesOf program)
    (hashesOf (movedDown source))

added :: Text -> Program Span -> Assertion
added source program = do
  let (oldUnits, oldEntry) = hashesOf program
      (newUnits, newEntry) = hashesOf (withUnrelated source program)
  assertEqual "the entry point's hash changed" oldEntry newEntry
  assertEqual "one more unit" (length oldUnits + 1) (length newUnits)
  assertEqual "another unit's hash changed" [] (oldUnits \\ newUnits)

-- | Every unit the first run checked comes from the cache the second time,
-- and the answer is the same in every detail.
cachedAgain :: Program Span -> Assertion
cachedAgain program = do
  let (cold, cache, stats) = typecheckCached emptyTypeCache program
      (warm, _, warmStats) = typecheckCached cache program
  assertEqual "a different answer from the cache" cold warm
  assertEqual "checked again" (CacheStats (cacheMisses stats) 0) warmStats

-- | A cache made before the move serves every unit after it, and the answer
-- is what checking the moved program from nothing gives.
cachedMoved :: Text -> Program Span -> Assertion
cachedMoved source program = do
  let (_, cache, stats) = typecheckCached emptyTypeCache program
      movedProgram = movedDown source
      (fresh, _, _) = typecheckCached emptyTypeCache movedProgram
      (warm, _, warmStats) = typecheckCached cache movedProgram
  assertEqual "a different answer from the cache" fresh warm
  assertEqual "checked again" (CacheStats (cacheMisses stats) 0) warmStats

-- | Only the new unit is checked.
cachedAdded :: Text -> Program Span -> Assertion
cachedAdded source program = do
  let (_, cache, stats) = typecheckCached emptyTypeCache program
      edited = withUnrelated source program
      (fresh, _, _) = typecheckCached emptyTypeCache edited
      (warm, _, warmStats) = typecheckCached cache edited
  assertEqual "a different answer from the cache" fresh warm
  assertEqual "checked again" (CacheStats (cacheMisses stats) 1) warmStats

-------------------------------------------------------------------------------
-- written for this
-------------------------------------------------------------------------------

examples :: TestTree
examples =
  testGroup
    "Examples"
    [ testCase "an edit changes the unit and what names it, and nothing else" $ do
        let program body =
              "let double x = "
                <> body
                <> "\nlet quad x = double (double x)\nlet other x = x\nlet main = quad 1"
            (old, entryBefore) = valuesOf (parsed (program "x * 2"))
            (new, entryAfter) = valuesOf (parsed (program "x + x"))
        assertEqual "units" 4 (length old)
        assertBool "double" (old !! 0 /= new !! 0)
        assertBool "quad names double" (old !! 1 /= new !! 1)
        assertEqual "other names nothing that changed" (old !! 2) (new !! 2)
        assertBool "main names quad" (old !! 3 /= new !! 3)
        assertBool "the entry point names main" (entryBefore /= entryAfter),
      testCase "a name reaches the binding in scope where it is used" $ do
        let program second =
              "let f x = 1\nlet g x = f x\nlet f x = " <> second <> "\nlet main = g 0"
            (old, _) = valuesOf (parsed (program "2"))
            (new, _) = valuesOf (parsed (program "3"))
        assertEqual "g names the first f" (old !! 1) (new !! 1),
      testCase "a field's default is part of its type's hash, and of what it names" $ do
        let program look =
              "type Look = < Plain, Fancy >\n"
                <> "type Thing = { id: Int, look: Look = "
                <> look
                <> " }\n"
                <> "type Other = { x: Int }\n"
            typeHashes source =
              let units = splitUnits (parsed source)
               in [ (map tdName decls, hash)
                  | (hash, Unit (UnitTypes decls) _) <- zip (fst (unitHashes units)) (unitList units)
                  ]
            before = typeHashes (program "Plain")
            later = typeHashes (program "Fancy")
            hashOf name = lookup [TyName name]
        assertBool "Thing changed" (hashOf "Thing" before /= hashOf "Thing" later)
        assertEqual "Look did not" (hashOf "Look" before) (hashOf "Look" later)
        assertEqual "Other did not" (hashOf "Other" before) (hashOf "Other" later)
        assertBool
          "Thing names Look, which its default builds"
          (or [M.member (RefType (TyName "Look")) uses | Unit (UnitTypes [decl]) uses <- unitList (splitUnits (parsed (program "Plain"))), tdName decl == TyName "Thing"]),
      testCase "a type's docs are kept, and are not part of any hash" $ do
        let program doc =
              "-- "
                <> doc
                <> "\n"
                <> "type Thing =\n  -- its id, "
                <> doc
                <> "\n  { id: Int\n  , look: String = \"\"\n  }\n"
                <> "let t = Thing { id: 1 }\n"
                <> "let main = t.id"
            docsOf source = [tdDocs d | d <- pTypes (parsed source), tdName d == TyName "Thing"]
        assertEqual
          "the docs"
          [(["-- A thing."], [("id", ["-- its id, A thing."]), ("look", [])])]
          [(docsOwn d, [(n, mcBefore c) | (n, c) <- docsMembers d]) | d <- docsOf (program "A thing.")]
        assertEqual "every hash" (hashesOf (parsed (program "A thing."))) (hashesOf (parsed (program "Something else, and longer."))),
      testCase "types that mention each other are one unit" $ do
        let units =
              unitList . splitUnits . parsed $
                "type Tree = < Leaf, Node: Forest >\n"
                  <> "type Forest = < Empty, More: { first: Tree, rest: Forest } >\n"
                  <> "type Alone = { x: Int }\n"
        -- The first three are Ordering, Option and Step, which every
        -- program has.
        assertEqual
          "Ordering, Option, Step, then the two groups"
          [1, 1, 1, 2, 1]
          [length decls | Unit (UnitTypes decls) _ <- units],
      testCase "a binding that runs something ends the units" $ do
        let units =
              splitUnits . parsed $
                "effect writer { print: Int -> Unit }\n"
                  <> "let a = 1 + 2\n"
                  <> "let printed = perform print a\n"
                  <> "let b x = x\n"
                  <> "let main = b 1"
        assertEqual
          "what every program has, the effects, and a"
          [ [RefType (TyName "Step")],
            [RefType (TyName "Ordering")],
            [RefType (TyName "Option")],
            [RefEffect (Effect "writer")],
            [RefEffect (Effect "test")],
            [RefType (TyName "Eq")],
            [RefType (TyName "Functor"), RefValue (Identifier "map")],
            [RefType (TyName "Foldable"), RefValue (Identifier "fold_left"), RefValue (Identifier "fold_right")],
            [RefType (TyName "Ord"), RefValue (Identifier "compare")],
            [RefType (TyName "Applicative"), RefValue (Identifier "pure"), RefValue (Identifier "apply")],
            [RefType (TyName "Traversable"), RefValue (Identifier "traverse")],
            [RefValue (Identifier "compare@Int")],
            [RefValue (Identifier "dict@Ord@Int")],
            [RefValue (Identifier "compare@Bool")],
            [RefValue (Identifier "dict@Ord@Bool")],
            [RefValue (Identifier "compare@Char")],
            [RefValue (Identifier "dict@Ord@Char")],
            [RefValue (Identifier "compare@Float")],
            [RefValue (Identifier "dict@Ord@Float")],
            [RefValue (Identifier "compare@Int64")],
            [RefValue (Identifier "dict@Ord@Int64")],
            [RefValue (Identifier "map@Option")],
            [RefValue (Identifier "dict@Functor@Option")],
            [RefValue (Identifier "fold_left@Option"), RefValue (Identifier "fold_right@Option")],
            [RefValue (Identifier "dict@Foldable@Option")],
            [RefValue (Identifier "pure@Option"), RefValue (Identifier "apply@Option")],
            [RefValue (Identifier "dict@Applicative@Option")],
            [RefValue (Identifier "traverse@Option")],
            [RefValue (Identifier "dict@Traversable@Option")],
            [RefValue (Identifier "map@Array")],
            [RefValue (Identifier "dict@Functor@Array")],
            [RefValue (Identifier "fold_left@Array"), RefValue (Identifier "fold_right@Array")],
            [RefValue (Identifier "dict@Foldable@Array")],
            [RefValue (Identifier "traverse@Array")],
            [RefValue (Identifier "dict@Traversable@Array")],
            [RefValue (Identifier "a")]
          ]
          (map (unitDefines . unitBody) (unitList units)),
      testCase "a name a clause binds is not a use" $ do
        let units =
              unitList . splitUnits . parsed $
                "effect ask { ask: Unit -> Int }\n"
                  <> "let k = 1\n"
                  <> "let h u = handle perform ask () with ask { ask x k -> k 2 }\n"
                  <> "let main = h ()"
        -- Every value unit uses every instance above it, which every
        -- program has, so only what h names besides those is asked about.
        assertEqual
          "h names ask and not k"
          [RefEffect (Effect "ask")]
          [ ref
          | unit <- units,
            RefValue (Identifier "h") `elem` unitDefines (unitBody unit),
            ref <- M.keys (unitUses unit),
            not (builtin ref)
          ],
      testCase "an edit that keeps a scheme checks nothing that names it" $ do
        let program body =
              "let double x = "
                <> body
                <> "\nlet quad x = double (double x)\nlet main = quad 1"
            (_, cache, _) = typecheckCached emptyTypeCache (parsed (program "x * 2"))
            (_, _, stats) = typecheckCached cache (parsed (program "x + x"))
        -- And the eighteen units of the instances every program has.
        assertEqual "double again, quad and main from the cache" (CacheStats 26 1) stats,
      testCase "an edit that changes a scheme checks what names it" $ do
        let program body =
              "let first a b = "
                <> body
                <> "\nlet pick x = first x 1\nlet main = pick 2"
            (_, cache, _) = typecheckCached emptyTypeCache (parsed (program "a"))
            (_, _, stats) = typecheckCached cache (parsed (program "b"))
        assertEqual "all three again, since main names pick, and the instances every program has from the cache" (CacheStats 24 3) stats
    ]

-- | What every program has: the built-in classes, Ordering, and their
-- instances. Only the parser makes a name with an @\@@.
builtin :: Ref -> Bool
builtin = \case
  RefValue (Identifier n) -> T.elem '@' n
  RefType (TyName n) -> n `elem` ["Eq", "Ord", "Ordering", "Functor", "Foldable", "Applicative", "Traversable"]
  _ -> False

parsed :: Text -> Program Span
parsed source = case parseProgram source of
  Left err -> error ("does not parse: " <> show err <> "\n" <> T.unpack source)
  Right program -> program

hashesOf :: Program a -> ([UnitHash], UnitHash)
hashesOf = unitHashes . splitUnits

-- | The same, for the bindings alone. Every program declares the test
-- effect, so counting from the first unit would count that.
valuesOf :: Program a -> ([UnitHash], UnitHash)
valuesOf program =
  ( [ hash
    | (hash, unit) <- zip hashes (unitList units),
      isValue (unitBody unit),
      not (any builtin (unitDefines (unitBody unit)))
    ],
    entry
  )
  where
    units = splitUnits program
    (hashes, entry) = unitHashes units
    isValue = \case
      UnitValue {} -> True
      UnitGroup _ -> True
      _ -> False
