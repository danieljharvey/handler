{-# LANGUAGE OverloadedStrings #-}

-- | Tests written beside the code: what each one may see, and running it.
--
-- A test is checked and run on its own. Its program is the bindings it
-- reaches, in the order the file has them, around its body. Each of those
-- runs nothing when it is bound, so building them is the same whenever it
-- happens, and nothing the file does when it runs is in a test.
--
-- The reference machine runs a test, and this module is the host that serves
-- the test effect: it keeps what each @check@ and @equal@ said and resumes
-- with @()@, so a failed check does not stop the ones after it.
module Compiler.Test
  ( TestError (..),
    Prepared,
    preparedTitle,
    Check (..),
    Verdict (..),
    TestRun (..),
    End (..),
    prepareTests,
    runTest,
    runTestCached,
    resultKey,
    stepBudget,
    renderTestError,
    renderRuns,
    renderRunsIn,
  )
where

import Compiler
  ( Env (..),
    State (..),
    Step (..),
    Value (..),
    compared,
    renderValue,
    step,
  )
import Compiler.Cache (Cache, lookupCache, storeCache)
import Compiler.Report (Colour (Plain), reportAt)
import Compiler.Typecheck (TypeCache, renderTypeError, typecheckOpenCached)
import Compiler.Typecheck.Types (TypeError, Typed (..))
import Compiler.Types
import Compiler.Unit (UnitHash, freeVars, hashText, performsNothingWritten, renderHash, splitUnits, unitHashes)
import Data.ByteString.Lazy.Char8 qualified as L8
import Data.Map qualified as M
import Data.Set qualified as S
import Data.Text (Text)
import Data.Text qualified as T
import Text.Read (readMaybe)

data TestError
  = TestType TypeError
  | -- | The test uses a binding that writes a @perform@ or a @handle@, so
    -- the test would have to run the program to have it. A binding that
    -- only calls is fine: the test's own check says if the call performs.
    TestUses Span String Identifier
  | -- | The test performs an effect other than the test effect, and nothing
    -- in it handles that effect.
    TestPerforms Span String Effect
  deriving (Show)

-- | A test, ready to run: its title, the block that runs it, and the hash
-- of that block.
--
-- The block is the bindings the test reaches around its body, so its hash
-- is the deep hash of the test: of its body and of everything it reaches,
-- however far down, and of every declaration any of it names.
data Prepared = Prepared String (Expr Span) UnitHash

-- | What a test is called, for a harness that names each test.
preparedTitle :: Prepared -> String
preparedTitle (Prepared title _ _) = title

-- | One binding at the head of the file's block.
data Head = Head
  { headStart :: Int,
    headNames :: [Identifier],
    -- | The names it reads and does not bind.
    headFree :: S.Set Identifier,
    -- | Whether it, and every binding before it, runs nothing when bound.
    headIsUnit :: Bool,
    headWrap :: Expr Span -> Expr Span
  }

-- | Every binding of the file's block, in order, until the expression it
-- ends in.
heads :: Expr Span -> [Head]
heads = go True
  where
    go units (Expr at body) = case body of
      Let name said bound rest ->
        let unit = units && performsNothingWritten bound
         in Head (spanStart at) [name] (freeVars bound) unit (\inner -> Expr at (Let name said bound inner))
              : go unit rest
      LetRec group rest ->
        let names = map rbName group
            free =
              foldMap (\b -> S.delete (rbParam b) (freeVars (rbBody b))) group
                `S.difference` S.fromList names
         in Head (spanStart at) names free units (\inner -> Expr at (LetRec group inner))
              : go units rest
      _ -> []

-- | Check every test of a program, and make each one ready to run.
--
-- The cache is what checking the program left. A test is checked a unit at
-- a time, so every binding it reaches is found there, and only its own body
-- is checked again.
prepareTests :: TypeCache -> Program Span -> Either TestError [Prepared]
prepareTests cache program = traverse (prepare cache program) (pTests program)

prepare :: TypeCache -> Program Span -> TestDecl Span -> Either TestError Prepared
prepare cache program test = do
  let all' = zip [0 :: Int ..] (heads (pBody program))
      -- What the file imports is above every test. Its bindings come first
      -- in the block, and only linking makes a name with a @#@, and their
      -- spans are in another file, so where they start says nothing here.
      imported h = all (\(Identifier n) -> T.elem '#' n) (headNames h)
      above = [one | one@(_, h) <- all', imported h || headStart h < spanStart (testSpan test)]
      -- The binding a name reaches from a place: the last one above it that
      -- binds the name.
      reaches place name =
        case [one | one@(index, h) <- all', index < place, name `elem` headNames h] of
          [] -> Nothing
          found -> Just (last found)
  reached <- reach reaches (length above) (S.toList (freeVars (testBody test))) mempty
  let body = foldr (\(_, h) inner -> headWrap h inner) (testBody test) (M.toAscList reached)
      alone = program {pBody = body, pTests = [], pEntry = True}
  -- What runs is what the typechecker built, which has no spread left in
  -- it, and not the tree as it was written.
  let (checked, _, _) = typecheckOpenCached cache alone
  (built, performed) <- either (Left . TestType) Right checked
  case filter (/= edName testEffect) performed of
    (other : _) -> Left (TestPerforms (testSpan test) (testTitle test) other)
    [] -> pure (Prepared (testTitle test) (typedSpan <$> built) (snd (unitHashes (splitUnits alone))))
  where
    -- Every binding the names reach, and every one those reach. A name
    -- that reaches nothing is left for the typechecker, which says it is
    -- not in scope.
    reach _ _ [] found = Right found
    reach reaches place (name : more) found = case reaches place name of
      Nothing -> reach reaches place more found
      Just (index, h)
        | not (headIsUnit h) -> Left (TestUses (testSpan test) (testTitle test) name)
        | M.member index found -> reach reaches place more found
        | otherwise -> do
            below <- reach reaches index (S.toList (headFree h)) (M.insert index h found)
            reach reaches place more below

-- | What one @check@ or @equal@ said.
data Check = Check
  { checkTitle :: String,
    checkAt :: Span,
    checkVerdict :: Verdict
  }

data Verdict
  = Pass
  | -- | What came and what was wanted, when @equal@ said it.
    Fail (Maybe (String, String))

data TestRun = TestRun
  { runTitle :: String,
    runChecks :: [Check],
    runEnd :: End
  }

data End
  = Finished
  | -- | It used up 'stepBudget'. Nothing in a row says a test ends.
    OutOfSteps
  | -- | The machine could not go on. A test that typechecks never does this.
    Stopped String

-- | How many steps a test may take.
stepBudget :: Int
stepBudget = 100000000

runTest :: Prepared -> TestRun
runTest (Prepared title body _) = go stepBudget [] (Eval body (Env mempty) [])
  where
    finish done = TestRun title (reverse done)
    go 0 done _ = finish done OutOfSteps
    go budget done state = case step state of
      More next -> go (budget - 1) done next
      Done _ -> finish done Finished
      Stuck err -> finish done (Stopped (show err))
      Blocked at _ (Operation operation) value k ->
        case checked operation value of
          Just one -> go (budget - 1) (one at : done) (Apply (VLit LUnit) k)
          Nothing -> finish done (Stopped ("the test performed " <> T.unpack operation))

    checked operation value = case (operation, value) of
      ("check", VRecord fields)
        | Just (VLit (LBool ok)) <- lookup (Label "ok") fields,
          Just named <- titleOf fields ->
            Just (\at -> Check named at (if ok then Pass else Fail Nothing))
      ("equal", VRecord fields)
        | Just got <- lookup (Label "got") fields,
          Just want <- lookup (Label "want") fields,
          Just named <- titleOf fields ->
            let same = case (compared got, compared want) of
                  (Right a, Right b) -> a == b
                  _ -> False
             in Just
                  ( \at ->
                      Check named at $
                        if same then Pass else Fail (Just (renderValue got, renderValue want))
                  )
      _ -> Nothing
    titleOf fields = case lookup (Label "title") fields of
      Just (VLit (LString named)) -> Just (T.unpack named)
      _ -> Nothing

-------------------------------------------------------------------------------
-- results kept
-------------------------------------------------------------------------------

-- | What a test's result is kept under: the compiler, the test's title, and
-- its deep hash. Spans are in none of these.
resultKey :: String -> Prepared -> UnitHash
resultKey compiler (Prepared title _ deep) =
  hashText (unlines ["test result", compiler, title, renderHash deep])

-- | Run a test, or find what it said the last time nothing it runs had
-- changed. The 'Bool' says whether it was found.
--
-- Only a test that finished with every check passed is kept. A pass is
-- reported without a place, so what is kept needs none, and a key without
-- spans finds it after any edit that moved the test. A failure is reported
-- with where the check is, which a moved test changes, so a failure runs
-- again. It is the test being worked on, so it would anyway.
runTestCached :: Cache -> String -> Prepared -> IO (TestRun, Bool)
runTestCached cache compiler prepared@(Prepared title _ _) = do
  found <- lookupCache cache key
  case found >>= readMaybe . L8.unpack of
    Just titles -> pure (TestRun title [Check named (Span 0 0) Pass | named <- titles] Finished, True)
    Nothing -> do
      let ran = runTest prepared
      case keepable ran of
        Just titles -> storeCache cache key (L8.pack (show titles))
        Nothing -> pure ()
      pure (ran, False)
  where
    key = resultKey compiler prepared
    -- 'show' writes a title as ASCII, escapes and all, so a byte is a
    -- character both ways.
    keepable run = case runEnd run of
      Finished | all passes (runChecks run) -> Just (map checkTitle (runChecks run) :: [String])
      _ -> Nothing
    passes c = case checkVerdict c of
      Pass -> True
      Fail _ -> False

-------------------------------------------------------------------------------
-- reports
-------------------------------------------------------------------------------

renderTestError :: Text -> TestError -> String
renderTestError source = \case
  TestType err -> renderTypeError source err
  TestUses at title (Identifier name) ->
    reportAt Plain source at $
      "the test \""
        <> title
        <> "\" uses "
        <> T.unpack name
        <> ", and binding "
        <> T.unpack name
        <> " performs or handles something where it is bound, so a test cannot have it"
  TestPerforms at title (Effect effect) ->
    reportAt Plain source at $
      "the test \""
        <> title
        <> "\" performs "
        <> T.unpack (baseName effect)
        <> ", and nothing in it handles that"

-- | One line for each check, and the values of an @equal@ that failed.
renderRuns :: Text -> [TestRun] -> String
renderRuns = renderRunsIn "input"

-- | The same, for a file called something else.
renderRunsIn :: String -> Text -> [TestRun] -> String
renderRunsIn file source = unlines . concatMap one
  where
    one run =
      concatMap (check (runTitle run)) (runChecks run)
        <> [ "nothing checked: " <> runTitle run
           | null (runChecks run),
             Finished <- [runEnd run]
           ]
        <> case runEnd run of
          Finished -> []
          OutOfSteps -> ["did not finish: " <> runTitle run <> ", after " <> show stepBudget <> " steps"]
          Stopped why -> ["stopped: " <> runTitle run <> ": " <> why]
    check title c = case checkVerdict c of
      Pass -> ["pass: " <> title <> " / " <> checkTitle c]
      Fail shown ->
        ("fail: " <> title <> " / " <> checkTitle c <> "   " <> renderPositionIn file source (checkAt c))
          : maybe [] (\(got, want) -> ["  got:  " <> got, "  want: " <> want]) shown
