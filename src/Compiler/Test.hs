{-# LANGUAGE OverloadedStrings #-}

-- | Tests written beside the code: what each one may see, and running it.
--
-- A property is a test that takes arguments, which are made up from their
-- types. See "Compiler.Property" for how, and "Property tests" in the
-- roadmap for how many cases a run checks and which.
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
    prepareBenches,
    benchModule,
    runBenchAt,
    runTest,
    runTestCached,
    runTestWith,
    runTestCachedWith,
    runTestsCachedWith,
    resultKey,
    stepBudget,
    newCases,
    renderTestError,
    testErrorSpan,
    testErrorMessage,
    prepareEachTest,
    renderRuns,
    renderRunsIn,
  )
where

import Compiler
  ( Env (..),
    Frame (..),
    State (..),
    Step (..),
    Value (..),
    compared,
    renderValue,
    step,
  )
import Compiler.Cache (Cache, lookupCache, storeCache)
import Compiler.Core.Lower (lowerProgram)
import Compiler.Machine.Lower (lowerMachine)
import Compiler.Property (Seed, Shape, arbitrary, caseSize, countOf, listed, renderArgument, runGen, seedOf, shapeOf, shrinks, writtenAs)
import Compiler.Report (Colour (Plain), reportAt)
import Compiler.Typecheck (TypeCache, emptyTypeCache, renderTypeAlone, renderTypeError, typeErrorMessage, typeErrorSpan, typecheckCached, typecheckOpenCached)
import Compiler.Typecheck.Types (Row (..), Type (..), TypeError, Typed (..))
import Compiler.Types
import Compiler.Unit (UnitHash, freeVars, hashText, performsNothingWritten, renderHash, splitUnits, unitHashes)
import Compiler.Wasm.Embedded (Ending (..), Event (..), runEmbedded)
import Compiler.Wasm.Emit (Host (Component), answerOf, emitModule)
import Control.Exception (evaluate)
import Crypto.Hash.SHA256 qualified as SHA256
import Data.ByteString qualified as BS
import Data.ByteString.Builder qualified as B
import Data.ByteString.Lazy qualified as L
import Data.ByteString.Lazy.Char8 qualified as L8
import Data.List (intercalate, nubBy)
import Data.Map qualified as M
import Data.Set qualified as S
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding qualified as TE
import Data.Word (Word64)
import Numeric (showHex)
import Parser (builtinInstances)
import System.Environment (lookupEnv)
import System.Timeout (timeout)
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
  | -- | Nothing can be made up for a property's parameter, and why.
    PropertyParameter Span String Identifier String
  | -- | A bench's size is not an int, and what it is.
    BenchSize Span String Identifier String
  deriving (Show)

-- | A test, ready to run: its title, the block that runs it, the hash of
-- that block, and for a property what its arguments are made of.
--
-- The block is the bindings the test reaches around its body, so its hash
-- is the deep hash of the test: of its body and of everything it reaches,
-- however far down, and of every declaration any of it names. A property's
-- block evaluates to its function.
data Prepared = Prepared String (Expr Span) UnitHash (Maybe Plan)

-- | A property's parameters, each with what its arguments are made of, the
-- declared types those name, and the seed its arguments come from.
data Plan = Plan [(Identifier, Shape)] TypeTable Seed

-- | What a test is called, for a harness that names each test.
preparedTitle :: Prepared -> String
preparedTitle (Prepared title _ _ _) = title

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
              foldMap (\b -> foldr S.delete (freeVars (rbBody b)) (rbParams b)) group
                `S.difference` S.fromList names
         in Head (spanStart at) names free units (\inner -> Expr at (LetRec group inner))
              : go units rest
      _ -> []

-- | Each test of a program on its own, so one that does not check does not
-- hide the others. An editor shows every one.
--
-- A bench is checked here too, so an editor shows its errors the way it
-- shows a test's.
prepareEachTest :: TypeCache -> Program Span -> [Either TestError Prepared]
prepareEachTest cache program = map (prepare cache program) (pTests program)

-- | Check every test of a program, and make each one ready to run.
--
-- The cache is what checking the program left. A test is checked a unit at
-- a time, so every binding it reaches is found there, and only its own body
-- is checked again.
--
-- Every bench is checked too, so a build refuses one that does not check
-- the way it refuses a test, but only the tests are given back.
prepareTests :: TypeCache -> Program Span -> Either TestError [Prepared]
prepareTests cache program = map snd . filter (not . isBench . fst) <$> prepareAll cache program

-- | Check every test and bench of a program, and give back the benches,
-- each ready to time. See "Compiler.Bench".
prepareBenches :: TypeCache -> Program Span -> Either TestError [Prepared]
prepareBenches cache program = map snd . filter (isBench . fst) <$> prepareAll cache program

prepareAll :: TypeCache -> Program Span -> Either TestError [(TestDecl Span, Prepared)]
prepareAll cache program = traverse (\t -> (,) t <$> prepare cache program t) (pTests program)

prepare :: TypeCache -> Program Span -> TestDecl Span -> Either TestError Prepared
prepare cache program test = do
  let all' = zip [0 :: Int ..] (heads (pBody program))
      -- What the file imports is above every test. Its bindings come first
      -- in the block, and only linking makes a name with a @#@, and their
      -- spans are in another file, so where they start says nothing here.
      imported h = all (\name@(Identifier n) -> T.elem '#' n || name `elem` everyProgramHas) (headNames h)
      above = [one | one@(_, h) <- all', imported h || isAbove h test]
      -- The binding a name reaches from a place: the last one above it that
      -- binds the name.
      reaches place name =
        case [one | one@(index, h) <- all', index < place, name `elem` headNames h] of
          [] -> Nothing
          found -> Just (last found)
  reached <- reach reaches (length above) (withInstances (S.toList (freeVars (testBody test)))) mempty
  -- A property's body is its function, bound with its signature, so the
  -- typechecker checks it the way it checks a binding. See 'TestKind'.
  let body = foldr (\(_, h) inner -> headWrap h inner) (testBody test) (M.toAscList reached)
      alone = program {pBody = body, pTests = [], pEntry = True}
  -- What runs is what the typechecker built, which has no spread left in
  -- it, and not the tree as it was written.
  let (checked, _, _) = typecheckOpenCached cache alone
  (built, performed) <- either (Left . TestType) Right checked
  let ty = typedType (exprAnn built)
  plan <- case testKind test of
    Example -> pure Nothing
    Property count -> Just <$> planOf (take count (arguments ty))
    Bench -> Nothing <$ sized (take 1 (arguments ty))
  -- What a function performs is on its arrows, and the harness applies it.
  let applied = case testKind test of
        Example -> []
        _ -> arrowEffects ty
  case filter (/= edName testEffect) (performed <> applied) of
    (other : _) -> Left (TestPerforms (testSpan test) (testTitle test) other)
    [] -> pure (Prepared (testTitle test) (typedSpan <$> built) (snd (unitHashes (splitUnits alone))) plan)
  where
    table = typeTable (pTypes program)
    params = case exprBody (testBody test) of
      Let _ _ bound _ -> fst (lambdas bound)
      _ -> []
    -- Each parameter's shape, from the arrows of the function's type.
    planOf types = do
      shapes <- traverse shaped (zip params types)
      pure (Plan (zip params shapes) table (seedOf (SHA256.hash (TE.encodeUtf8 (T.pack (testTitle test))))))
    -- A bench's size is an int, or a type that agrees with one, which a
    -- bench that never reads its size has.
    sized = \case
      [TypeInt] -> Right ()
      [TypeVar _] -> Right ()
      [other] | (name : _) <- params -> Left (BenchSize (testSpan test) (testTitle test) name (renderTypeAlone other))
      _ -> Right ()
    shaped (name, t) = either (Left . PropertyParameter (testSpan test) (testTitle test) name) Right (shapeOf table t)
    arguments = \case
      TypeFun from _ _ -> from
      _ -> []
    -- What calling the function may perform: every effect on its arrow.
    arrowEffects = \case
      TypeFun _ row _ -> rowEffects row
      _ -> []
    rowEffects = \case
      RowExtend e _ rest -> e : rowEffects rest
      _ -> []
    lambdas e = case exprBody e of
      Lambda bound inner | all (null . snd) bound -> (map fst bound, inner)
      _ -> ([], e)
    -- A method names no binding: which instance it means is only known once
    -- it is typechecked. So a name that is a method reaches every instance
    -- of it, the way a unit's uses do.
    --
    -- A binding with a constraint needs an instance's dictionary that no
    -- name names either, so every instance is reached.
    withInstances names = names <> instanceBindings
    instanceBindings = [held | i <- pInstances program, held <- inDictionary i : map snd (inMethods i)]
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
            below <- reach reaches index (withInstances (S.toList (headFree h))) (M.insert index h found)
            reach reaches place more below

-- | The bindings of the instances every program has, which are at the top
-- of every block, above every test.
everyProgramHas :: [Identifier]
everyProgramHas = [held | (i, _) <- builtinInstances, held <- inDictionary i : map snd (inMethods i)]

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
    runEnd :: End,
    -- | For a property that failed, the arguments of the smallest case that
    -- did, by parameter, the way a program would write them.
    runArguments :: [(String, String)],
    -- | For a property that makes up its cases, how many new ones this run
    -- checked. Such a property is never found in the cache, since each run
    -- goes further along its sequence, so this is what says it ran on
    -- purpose. A property that lists every case is kept whole, like a
    -- test, and has none.
    runNewCases :: Maybe Int
  }

data End
  = Finished
  | -- | It used up 'stepBudget'. Nothing in a row says a test ends.
    OutOfSteps
  | -- | The machine could not go on. A test that typechecks never does this.
    Stopped String

-- | How many steps a test may take. A property's case has as many.
stepBudget :: Int
stepBudget = 100000000

-- | How many new cases a property runs, unless asked for more.
newCases :: Int
newCases = 100

-- | How many cases a property may list every one of, at least. Asking for
-- more new cases than this raises it to that many.
listLimit :: Int -> Int
listLimit cases = max 1000 cases

-- | How many smaller cases a failing property may run, looking for the
-- smallest that fails.
shrinkRuns :: Int
shrinkRuns = 1000

runTest :: Prepared -> TestRun
runTest = runTestWith newCases

-- | Run a test. A property runs the first new cases of its sequence, or
-- every case when it lists them, so the answer is the same every time.
runTestWith :: Int -> Prepared -> TestRun
runTestWith cases prepared@(Prepared title body _ plan) = case plan of
  Nothing -> let (checks, end) = runCase body [] in TestRun title checks end [] Nothing
  Just p ->
    let (run, _) = runProperty cases prepared p S.empty Nothing
     in either (failed title p body) (passedAll title) run

-- | Run a bench at one size on the reference machine, which says where a
-- check that failed is and what it compared. The size is reported the way
-- a property's arguments are.
runBenchAt :: String -> Prepared -> Int -> TestRun
runBenchAt name (Prepared title body _ _) n =
  let (checks, end) = runCase body [VLit (LInt (fromIntegral n))]
   in TestRun title checks end [(name, show n)] Nothing

-- | The cases of a property: listed, or made up one after another.
data Sequence = Listed [[Value Span]] | Made [[Value Span]]

-- | Every case, in order. All of them when every parameter can be listed
-- and there are few enough. Otherwise the parameters that can be listed go
-- round in order, and the rest are made up from the seed, at a size that
-- goes round from 0 to 99.
sequenceOf :: Int -> Plan -> Sequence
sequenceOf cases (Plan params table seed)
  | Just counts <- traverse (countOf table) shapes,
    product counts <= fromIntegral (listLimit cases) =
      Listed (traverse (listed table) shapes)
  | otherwise = Made (go seed 0)
  where
    shapes = map snd params
    -- Which parameters go round, and every combination of them.
    listedAt =
      let each = [(i, shape) | (i, shape) <- zip [0 :: Int ..] shapes, Just _ <- [countOf table shape]]
       in if product [n | (_, shape) <- each, Just n <- [countOf table shape]] <= fromIntegral (listLimit cases) then each else []
    rounds = traverse (listed table . snd) listedAt
    go s n =
      let made = [shape | (i, shape) <- zip [0 ..] shapes, i `notElem` map fst listedAt]
          (values, next) = runGen (traverse (arbitrary table (caseSize n)) made) s
          fixed = M.fromList (zip (map fst listedAt) (rounds !! (n `mod` length rounds)))
          merge i made' = case M.lookup i fixed of
            Just v -> (v, made')
            Nothing -> case made' of
              (v : more) -> (v, more)
              [] -> (VLit LUnit, [])
          assemble i made' = if i >= length shapes then [] else let (v, rest) = merge i made' in v : assemble (i + 1) rest
       in assemble 0 values : go next (n + 1)

-- | What a case is kept by: its arguments, the way a program would write
-- them. Two cases that write the same are the same case.
caseKey :: [Value Span] -> String
caseKey args = hex (BS.take 8 (SHA256.hash (TE.encodeUtf8 (T.pack (intercalate "\0" (map renderArgument args))))))
  where
    hex = concatMap (\b -> let h = showHex b "" in if length h == 1 then '0' : h else h) . BS.unpack

-- | Run a property's cases. Every listed case, or the first new cases of its
-- sequence: one is new when its key is not among the kept ones, and not one
-- already run in this run. A failure seen before runs first.
--
-- It gives back the run, and the keys of the cases that passed in it with
-- the place in the sequence of the case that failed, if one did.
runProperty :: Int -> Prepared -> Plan -> S.Set String -> Maybe Int -> (Either ([Value Span], ([Check], End)) [([Check], End)], (S.Set String, Maybe Int))
runProperty cases (Prepared _ body _ _) _plan kept known = case sequenceOf cases _plan of
  Listed all' -> walk (zip [0 ..] all') (length all') S.empty
  Made made ->
    let first = case known of
          Just n | n >= 0 -> [(n, made !! n)]
          _ -> []
     in walk (first <> zip [0 ..] made) cases S.empty
  where
    walk _ 0 passed = (Right [], (passed, Nothing))
    walk [] _ passed = (Right [], (passed, Nothing))
    walk ((n, args) : more) left passed
      | S.member key passed || S.member key kept = walk more left passed
      | failing ran = (Left (args, ran), (passed, Just n))
      | otherwise =
          let (rest, end) = walk more (left - 1) (S.insert key passed)
           in (fmap (ran :) rest, end)
      where
        key = caseKey args
        ran = runCase body args

-- | The report of a property every case of which passed: each check once.
passedAll :: String -> [([Check], End)] -> TestRun
passedAll title ran = TestRun title (nubBy (\a b -> checkTitle a == checkTitle b) (concatMap fst ran)) Finished [] Nothing

-- | The report of a property that failed: the smallest case that still
-- fails, and its arguments.
failed :: String -> Plan -> Expr Span -> ([Value Span], ([Check], End)) -> TestRun
failed title (Plan params table _) body (args, ran) =
  let (smallest, (checks, end)) = smaller shrinkRuns args ran
   in TestRun title checks end [(spell name, renderArgument v) | ((name, _), v) <- zip params smallest] Nothing
  where
    shapes = map snd params
    spell (Identifier n) = T.unpack n
    -- The first smaller set of arguments that still fails, again and again,
    -- until none does or the runs are used up.
    smaller budget now result = go budget (candidates now)
      where
        go _ [] = (now, result)
        go left (next : more)
          | left <= 0 = (now, result)
          | failing tried = smaller (left - 1) next tried
          | otherwise = go (left - 1) more
          where
            tried = runCase body next
    candidates now =
      [ take i now <> [v] <> drop (i + 1) now
      | (i, (shape, arg)) <- zip [0 ..] (zip shapes now),
        v <- shrinks table shape arg
      ]

-- | Whether a case failed: a check said so, or it did not finish.
failing :: ([Check], End) -> Bool
failing (checks, end) = not (all passes checks) || not (finished end)
  where
    passes c = case checkVerdict c of
      Pass -> True
      Fail _ -> False
    finished = \case
      Finished -> True
      _ -> False

-- | Run a test's block, applied to these arguments, and what each check
-- said.
runCase :: Expr Span -> [Value Span] -> ([Check], End)
runCase body = go stepBudget [] (Eval body (Env mempty) [])
  where
    finish done end = (reverse done, end)
    go 0 done _ _ = finish done OutOfSteps
    go budget done state pending = case step state of
      More next -> go (budget - 1) done next pending
      -- The block is a function of every argument, given all at once.
      Done value -> case pending of
        [] -> finish done Finished
        _ -> go (budget - 1) done (Apply (last pending) [FArgs value (reverse (init pending)) (Env mempty) []]) []
      Stuck err -> finish done (Stopped (show err))
      Blocked at _ (Operation operation) value k ->
        case checked operation value of
          Just one -> go (budget - 1) (one at : done) (Apply (VLit LUnit) k) pending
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
resultKey compiler (Prepared title _ deep _) =
  hashText (unlines ["test result", compiler, title, renderHash deep])

-- | Where a property keeps something else under its deep hash: the cases
-- that passed, and the place of one that failed.
propertyKey :: String -> String -> Prepared -> UnitHash
propertyKey what compiler (Prepared title _ deep _) =
  hashText (unlines ["property " <> what, compiler, title, renderHash deep])

runTestCached :: Cache -> String -> Prepared -> IO (TestRun, Bool)
runTestCached = runTestCachedWith newCases

-- | Run a test, or find what it said the last time nothing it runs had
-- changed. The 'Bool' says whether it was found.
--
-- Only a test that finished with every check passed is kept. A pass is
-- reported without a place, so what is kept needs none, and a key without
-- spans finds it after any edit that moved the test. A failure is reported
-- with where the check is, which a moved test changes, so a failure runs
-- again. It is the test being worked on, so it would anyway.
--
-- A property that lists every case is kept the same way. One that makes
-- its cases up is never found: each run checks new cases, and keeps the key
-- of each that passed, and the place of one that failed, to run it first.
runTestCachedWith :: Int -> Cache -> String -> Prepared -> IO (TestRun, Bool)
runTestCachedWith cases cache compiler prepared@(Prepared title body _ plan) = case plan of
  Just p | Made _ <- sequenceOf cases p -> do
    keptCases <- maybe S.empty S.fromList . (>>= readMaybe . L8.unpack) <$> lookupCache cache passedKey
    known <- (>>= readMaybe . L8.unpack) <$> lookupCache cache failedKey
    let (run, (passed, failedAt)) = runProperty cases prepared p keptCases known
    storeCache cache passedKey (L8.pack (show (S.toList (S.union keptCases passed))))
    storeCache cache failedKey (L8.pack (show (maybe (-1) id failedAt :: Int)))
    pure (either (failed title p body) (\ran -> (passedAll title ran) {runNewCases = Just (length ran)}) run, False)
  _ -> do
    found <- lookupCache cache key
    case found >>= readMaybe . L8.unpack of
      Just titles -> pure (TestRun title [Check named (Span 0 0) Pass | named <- titles] Finished [] Nothing, True)
      Nothing -> do
        let ran = runTestWith cases prepared
        case keepable ran of
          Just titles -> storeCache cache key (L8.pack (show titles))
          Nothing -> pure ()
        pure (ran, False)
  where
    key = resultKey compiler prepared
    passedKey = propertyKey "passed" compiler prepared
    failedKey = propertyKey "failed" compiler prepared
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

-- | Where a test's error is, and what it says, with no source around it.
testErrorSpan :: TestError -> Span
testErrorSpan = \case
  TestType err -> typeErrorSpan err
  TestUses at _ _ -> at
  TestPerforms at _ _ -> at
  PropertyParameter at _ _ _ -> at
  BenchSize at _ _ _ -> at

testErrorMessage :: TestError -> String
testErrorMessage = \case
  TestType err -> typeErrorMessage err
  TestUses _ title (Identifier name) ->
    "the test \"" <> title <> "\" uses " <> T.unpack name <> ", which performs or handles something where it is bound, so a test cannot have it"
  TestPerforms _ title (Effect effect) ->
    "the test \"" <> title <> "\" performs " <> T.unpack (baseName effect) <> ", and nothing in it handles that"
  PropertyParameter _ title (Identifier name) why ->
    "the property \"" <> title <> "\" takes " <> T.unpack name <> ", and nothing can be made up for it: its type is " <> why
  BenchSize _ title (Identifier name) what ->
    benchSizeMessage title name what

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
  PropertyParameter at title (Identifier name) why ->
    reportAt Plain source at $
      "the property \""
        <> title
        <> "\" takes "
        <> T.unpack name
        <> ", and nothing can be made up for it: its type is "
        <> why
  BenchSize at title (Identifier name) what ->
    reportAt Plain source at (benchSizeMessage title name what)

benchSizeMessage :: String -> Text -> String -> String
benchSizeMessage title name what =
  "the bench \"" <> title <> "\" takes " <> T.unpack name <> ", which is its size and must be an Int, and its type is " <> what

-- | One line for each check, and the values of an @equal@ that failed.
renderRuns :: Text -> [TestRun] -> String
renderRuns = renderRunsIn "input"

-- | The same, for a file called something else.
renderRunsIn :: String -> Text -> [TestRun] -> String
renderRunsIn file source = unlines . concatMap one
  where
    one run =
      concatMap (check run) (runChecks run)
        <> [ "nothing checked: " <> runTitle run
           | null (runChecks run),
             Finished <- [runEnd run]
           ]
        <> case runEnd run of
          Finished -> []
          OutOfSteps -> ("did not finish: " <> runTitle run <> ", after " <> show stepBudget <> " steps") : with run
          Stopped why -> ("stopped: " <> runTitle run <> ": " <> why) : with run
    check run c = case checkVerdict c of
      Pass -> ["pass: " <> runTitle run <> " / " <> checkTitle c]
      Fail shown ->
        ("fail: " <> runTitle run <> " / " <> checkTitle c <> "   " <> renderPositionIn file source (checkAt c))
          : with run
            <> maybe [] (\(got, want) -> ["  got:  " <> got, "  want: " <> want]) shown
    -- The arguments a failed property was given.
    with run =
      ["  with " <> intercalate ", " [name <> " = " <> v | (name, v) <- runArguments run] | not (null (runArguments run))]

-------------------------------------------------------------------------------
-- tests on WasmGC
-------------------------------------------------------------------------------

-- | Run a file's tests, as WasmGC inside the compiler where it can, and on
-- the reference machine where it cannot. The answer is the same as
-- 'runTestCachedWith' gives for each test, in the same order.
--
-- Every test that is not found in the cache is built into one module, with
-- the file's bindings and each test where it is written, and that module
-- runs under the wasmtime the compiler links. A check that passed on Wasm
-- passed: every machine has to agree with the reference machine, and the
-- suite checks that they do. Anything else runs again on the reference
-- machine, which writes the report as it always has: a check that failed,
-- with where it is and what came and was wanted, a test that did not
-- finish, and a property's smallest failing case. So a failure costs what
-- it cost before, and a pass costs a Wasm run.
--
-- @HANDLER_WASM_TESTS=off@ runs every test on the reference machine.
--
-- Beside each test's result, and whether it was kept, comes how many tests
-- Wasm answered, and why it answered none or stopped part way, if it did.
runTestsCachedWith :: Int -> Cache -> String -> Program Span -> [Prepared] -> IO ([(TestRun, Bool)], Int, Maybe String)
runTestsCachedWith cases cache compiler whole prepared = do
  off <- (== Just "off") <$> lookupEnv "HANDLER_WASM_TESTS"
  if off || not (wasmable program)
    then do
      ran <- traverse (runTestCachedWith cases cache compiler) prepared
      pure (ran, 0, if off then Nothing else Just "the file handles the test effect, or declares an effect named harness")
    else do
      needs <- traverse need (zip (pTests program) prepared)
      let wanted = [(decl, work) | (decl, Right work) <- zip (pTests program) needs]
          slots = numbered wanted
      -- The build is pure, and a bug in the compiler can make it run on and
      -- on. The tests must not wait for it, so it has a time of its own, and
      -- a build that takes longer leaves every test to the reference
      -- machine.
      built <-
        if null wanted
          then pure (Left "nothing to build")
          else
            maybe (Left ("the module took more than " <> show (buildSeconds :: Int) <> " seconds to build")) id
              <$> timeout (buildSeconds * 1000000) (evaluate (forceBuilt (harnessModule program slots)))
      results <-
        if null wanted
          then pure Nothing
          else either (const (pure Nothing)) (fmap Just . flip runEmbedded wasmFuel) built
      answered <- traverse (answer results slots) (zip3 [0 :: Int ..] prepared needs)
      let note
            | null wanted = Nothing
            | otherwise = case (built, results) of
                (Left why, _) -> Just ("the module did not build: " <> why)
                (_, Just (_, Failed why)) -> Just why
                (_, Just (_, OutOfFuel)) -> Just "a test used up its fuel on Wasm, so it and the tests after it ran on the reference machine"
                (_, Just (_, Trapped)) -> Just "a test trapped on Wasm, so it and the tests after it ran on the reference machine"
                _ -> Nothing
      pure ([(run, from == Kept) | (run, from) <- answered], length [() | (_, Wasm) <- answered], note)
  where
    -- The benches are timed by "Compiler.Bench", and are not tests here.
    program = whole {pTests = filter (not . isBench) (pTests whole)}
    -- What a test needs: nothing, when its result is kept, or the work its
    -- module runs.
    need (_, p@(Prepared _ _ _ plan)) = do
      found <- lookupCache cache (resultKey compiler p)
      case (plan, found >>= readMaybe . L8.unpack) of
        (Nothing, Just titles) -> pure (Left (kept p titles))
        (Nothing, Nothing) -> pure (Right Once)
        (Just pl, kept') -> case sequenceOf cases pl of
          Listed all' -> pure (maybe (Right (Cases pl (zip [0 ..] all'))) (Left . kept p) kept')
          Made made -> do
            keptCases <- maybe S.empty S.fromList . (>>= readMaybe . L8.unpack) <$> lookupCache cache (propertyKey "passed" compiler p)
            known <- (>>= readMaybe . L8.unpack) <$> lookupCache cache (propertyKey "failed" compiler p)
            let first = case known of
                  Just n | n >= (0 :: Int) -> [(n, made !! n)]
                  _ -> []
            pure (Right (Cases pl (first <> fresh keptCases (zip [0 ..] made))))
    kept (Prepared title _ _ _) titles = TestRun title [Check named (Span 0 0) Pass | named <- titles] Finished [] Nothing
    -- The first new cases of a sequence: not kept, and not one already
    -- taken.
    fresh keptCases = go S.empty cases
      where
        go _ 0 _ = []
        go _ _ [] = []
        go seen left ((n, args) : more)
          | S.member key seen || S.member key keptCases = go seen left more
          | otherwise = (n, args) : go (S.insert key seen) (left - 1) more
          where
            key = caseKey args

    -- Each test's work, and the slots it fills: one for a test, and one for
    -- each case of a property.
    numbered wanted = go 0 wanted
      where
        go _ [] = []
        go next ((decl, work) : more) =
          let count = case work of
                Once -> 1
                Cases _ cs -> length cs
                Sized -> 0
           in (decl, work, [next .. next + count - 1]) : go (next + count) more

    -- What each test says, from the module's run.
    answer results slots (index, p@(Prepared title body _ plan), needed) = case needed of
      Left run -> pure (run, Kept)
      Right work -> case (results, lookupSlots index slots) of
        (Just (events, ending), Just mine) -> case (work, plan) of
          (Once, _)
            | [one] <- mine,
              Just checks <- passedSlot events ending one -> do
                let run = TestRun title [Check (T.unpack t) (Span 0 0) Pass | t <- checks] Finished [] Nothing
                storeCache cache (resultKey compiler p) (L8.pack (show (map checkTitle (runChecks run))))
                pure (run, Wasm)
          (Cases _ cs, Just pl@(Plan _ _ _)) -> property p pl body cs (map (passedSlot events ending) mine)
          _ -> reference p
        _ -> reference p
      where
        lookupSlots i _ = case [mine | (decl, _, mine) <- slots, Just i == position decl] of
          (mine : _) -> Just mine
          [] -> Nothing
        position decl = lookup (testSpan decl) (zip (map testSpan (pTests program)) [0 :: Int ..])
    reference p = (\(run, found) -> (run, if found then Kept else Reference)) <$> runTestCachedWith cases cache compiler p

    -- A property: every case that passed on Wasm passed. The first that did
    -- not runs on the reference machine, which shrinks it if it fails.
    property p@(Prepared title _ _ _) pl body cs said = case sequenceOf cases pl of
      Listed _
        | all isJust' said -> do
            let run = TestRun title (checksOf said) Finished [] Nothing
            storeCache cache (resultKey compiler p) (L8.pack (show (map checkTitle (runChecks run))))
            pure (run, Wasm)
        | otherwise -> reference p
      Made _ -> do
        keptCases <- maybe S.empty S.fromList . (>>= readMaybe . L8.unpack) <$> lookupCache cache (propertyKey "passed" compiler p)
        let passes = takeWhile (isJust' . snd) (zip cs said)
            passed = S.fromList [caseKey args | ((_, args), _) <- passes]
            store failedAt = do
              storeCache cache (propertyKey "passed" compiler p) (L8.pack (show (S.toList (S.union keptCases passed))))
              storeCache cache (propertyKey "failed" compiler p) (L8.pack (show (failedAt :: Int)))
        case drop (length passes) cs of
          [] -> do
            store (-1)
            pure (TestRun title (checksOf said) Finished [] (Just (length cs)), Wasm)
          ((n, args) : _) -> do
            let ran = runCase body args
            if failing ran
              then do
                store n
                pure (failed title pl body (args, ran), Reference)
              else do
                store (-1)
                reference p
    isJust' = \case
      Just _ -> True
      Nothing -> False
    checksOf said = nubBy (\a b -> checkTitle a == checkTitle b) [Check (T.unpack t) (Span 0 0) Pass | Just ts <- said, t <- ts]

-- | How long building the module may take before the tests go to the
-- reference machine. The platformer's game builds in under three.
buildSeconds :: Int
buildSeconds = 30

-- | A build, worked out to its last byte, so a timeout around it covers all
-- of the work.
forceBuilt :: Either String BS.ByteString -> Either String BS.ByteString
forceBuilt built = case built of
  Left why -> length why `seq` built
  Right bytes -> BS.length bytes `seq` built

-- | Where a test's answer came from.
data From = Kept | Wasm | Reference
  deriving (Eq)

-- | What the module runs for a test.
data Work
  = -- | A test's body, once.
    Once
  | -- | A property's function, once for each case, with its place in the
    -- sequence. The plan says what each argument is, so the module can
    -- write it.
    Cases Plan [(Int, [Value Span])]
  | -- | A bench's function, applied to each size the harness gives, until
    -- it gives one below zero.
    Sized

-- | How much fuel each test, and each case of a property, has on Wasm. A
-- test that runs out goes to the reference machine, which has a budget of
-- its own, so this is only how long Wasm tries first.
wasmFuel :: Word64
wasmFuel = 4000000000

-- | The titles of a slot's checks when every one passed and it ran to the
-- end: the next slot began, or the whole run finished.
passedSlot :: [Event] -> Ending -> Int -> Maybe [Text]
passedSlot events ending slot = case break (== Started slot) events of
  (_, Started _ : rest) ->
    let (mine, after) = break started rest
        ended = not (null after) || ending == Completed
        checks = [(ok, title) | Reported ok title <- mine]
     in if ended && all fst checks then Just (map snd checks) else Nothing
  _ -> Nothing
  where
    started = \case
      Started _ -> True
      _ -> False

-- | Whether a program's tests can be built for Wasm. Nothing may handle the
-- test effect, since its operations are rewritten, and nothing may take the
-- harness's name.
wasmable :: Program Span -> Bool
wasmable program =
  all (\d -> edName d /= edName harnessEffect) (pDecls program)
    && not (any handlesTest (pBody program : map testBody (pTests program)))
  where
    handlesTest (Expr _ body) = case body of
      Handle _ h | hEffect h == edName testEffect -> True
      other -> any handlesTest other

-- | The effect the module performs in place of the test effect. It has no
-- type parameter, so both of its operations can be imports: @equal@ cannot,
-- because what it compares can be any type.
--
-- A check is reported as one string, @1@ or @0@ and then its title. A
-- record would cross as its fields in an order the world decides, and a
-- string is always a pointer and a length.
harnessEffect :: EffectDecl
harnessEffect =
  EffectDecl
    { edSpan = Span 0 0,
      edName = Effect "harness",
      edParams = [],
      edOps =
        [ OpSig (Span 0 0) (Operation "start") TInt TUnit,
          OpSig (Span 0 0) (Operation "report") TString TUnit
        ],
      edFile = Nothing
    }

-- | The module that runs these tests: the file's bindings, up to the first
-- one that performs where it is bound, with each test run where it is
-- written, so it sees the bindings above it and no others. A test can only
-- reach those bindings, so nothing after them is needed.
--
-- Each slot begins with @start@. In a test, @check@ is @report@ of its
-- verdict and title, and @equal@ the same of whether the two are @==@. A property is bound once,
-- and applied to the arguments of each of its cases.
harnessModule :: Program Span -> [(TestDecl Span, Work, [Int])] -> Either String BS.ByteString
harnessModule program slots = harnessModuleWith harnessEffect program slots

-- | The module that times one bench: the file's bindings it can see, and
-- the bench applied to each size the harness asks for. See
-- "Compiler.Bench" and @cbits/wasm_bench.c@.
benchModule :: Program Span -> TestDecl Span -> Either String BS.ByteString
benchModule program bench
  | not (wasmable program) = Left "the file handles the test effect, or declares an effect named harness"
  | otherwise = harnessModuleWith benchEffect program {pTests = []} [(bench, Sized, [])]

-- | The harness effect a bench's module performs: a check is a report, as
-- in a test's, and @size@ says what to run the bench at next.
benchEffect :: EffectDecl
benchEffect =
  harnessEffect
    { edOps =
        [ OpSig (Span 0 0) (Operation "size") TInt TInt,
          OpSig (Span 0 0) (Operation "report") TString TUnit
        ]
    }

harnessModuleWith :: EffectDecl -> Program Span -> [(TestDecl Span, Work, [Int])] -> Either String BS.ByteString
harnessModuleWith effect program slots = do
  harness <- harnessProgram effect program slots
  let (checked, _, _) = typecheckCached emptyTypeCache harness
  (typed, answerType, imports) <- either (Left . show) Right checked
  core <- either (Left . show) Right (lowerProgram typed)
  machine <- either (Left . show) Right (lowerMachine core)
  answer <- maybe (Left "the harness answers with something wasm cannot carry") Right (answerOf (typeTable (pTypes harness)) answerType)
  pure (L.toStrict (B.toLazyByteString (emitModule (Component imports Nothing) answer machine)))

-- | Whether a binding is above a test. An instance's dictionary is made
-- where the statement after the instance starts, which is the test's own
-- start when the test comes next. No binding that is written in the file
-- starts where a test starts, so one that starts there is above it.
isAbove :: Head -> TestDecl Span -> Bool
isAbove h test = headStart h <= spanStart (testSpan test)

-- | The program the module is built from. See 'harnessModule'.
harnessProgram :: EffectDecl -> Program Span -> [(TestDecl Span, Work, [Int])] -> Either String (Program Span)
harnessProgram effect program slots = do
  -- A program's main is what it runs, and a test runs without it.
  let runs h = pEntry program && Identifier "main" `elem` headNames h
      prefix = takeWhile headIsUnit (filter (not . runs) (heads (pBody program)))
      -- Where a test goes: after every binding above it, as 'prepare'
      -- counts them.
      after decl = length (takeWhile (\h -> imported h || isAbove h decl) prefix)
      imported h = all (\name@(Identifier n) -> T.elem '#' n || name `elem` everyProgramHas) (headNames h)
      end = Expr (Span 0 0) (Lit (LInt 0))
      runnersAt i rest = foldr run rest [(decl, work, mine) | (decl, work, mine) <- slots, after decl == i]
      chain i hs = case hs of
        [] -> runnersAt i end
        (h : more) -> runnersAt i (headWrap h (chain (i + 1) more))
      harness =
        program
          { pBody = chain 0 prefix,
            pTests = [],
            pDecls = pDecls program <> [effect],
            pEntry = True
          }
  pure harness
  where
    at = Span 0 0
    node = Expr at
    -- Named with a keyword, which no file can bind, so the typechecker
    -- knows a test's run is not a binding of the file.
    andThen first rest = node (Let (Identifier "test") Nothing first rest)
    start n = node (Perform (edName harnessEffect) (Operation "start") (node (Lit (LInt n))))
    run (decl, work, mine) rest = case work of
      Once -> case mine of
        (n : _) -> andThen (start n) (andThen (rewrite (testBody decl)) rest)
        [] -> rest
      Cases (Plan params table _) cs ->
        let named = Identifier "property"
            apply args = node (App (node (Var named)) [writtenAs table shape a | (shape, a) <- zip (map snd params) args])
            one (n, (_, args)) more = andThen (start n) (andThen (apply args) more)
         in node (Let named Nothing (rewrite (testBody decl)) (foldr one rest (zip mine cs)))
      -- @let rec bench u = (let test = perform size 0; if test < 0 then ()
      -- else (bench_function test; bench ()))@, and then @bench ()@. Both
      -- names are keywords, so neither hides a binding of the program.
      Sized ->
        let named = Identifier "property"
            loop = Identifier "bench"
            size = Identifier "test"
            unit = node (Lit LUnit)
            asked = node (Perform (edName harnessEffect) (Operation "size") (node (Lit (LInt 0))))
            again =
              node
                ( Let
                    size
                    Nothing
                    asked
                    ( node
                        ( If
                            (node (Prim PLess [node (Var size), node (Lit (LInt 0))]))
                            unit
                            (andThen (node (App (node (Var named)) [node (Var size)])) (node (App (node (Var loop)) [unit])))
                        )
                    )
                )
         in node
              ( Let
                  named
                  Nothing
                  (rewrite (testBody decl))
                  (node (LetRec [RecBinding loop Nothing [Identifier "_"] again] (andThen (node (App (node (Var loop)) [unit])) rest)))
              )
    -- A check is a report of its verdict and title, and an equal is the
    -- same of whether the two are ==. The record is bound to test, which no
    -- program can name, since it is a keyword.
    rewrite (Expr a body) = case body of
      Perform e (Operation op) arg
        | e == edName testEffect,
          op == "check" || op == "equal" ->
            let r = Identifier "test"
                field l = Expr a (Field (Expr a (Var r)) (Label l))
                ok =
                  if op == "check"
                    then field "ok"
                    else Expr a (Prim PEq [field "got", field "want"])
                verdict = Expr a (If ok (Expr a (Lit (LString "1"))) (Expr a (Lit (LString "0"))))
                said = Expr a (Prim PConcat [verdict, field "title"])
             in Expr a (Let r Nothing (rewrite arg) (Expr a (Perform (edName harnessEffect) (Operation "report") said)))
      other -> Expr a (fmap rewrite other)
