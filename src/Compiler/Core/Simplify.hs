-- | Inlining, and what inlining leaves behind.
--
-- A call of a known function that is small, or called once, becomes a copy
-- of its body. The copy has fresh names, its parameter is the argument, and
-- its types are the ones at the call: a generic function called at @int@
-- has an @int@ body, so the machine can keep its numbers plain.
--
-- Then what is left is cleaned up, round after round, until a round
-- changes nothing:
--
-- * a @let@ of an atom is that atom wherever the name is used;
-- * a binding nothing reads goes, when building it can do nothing, and so
--   does a @let rec@ only its own bodies call;
-- * a @let@ inside the bound half of a @let@ comes first, so the rest can
--   see what it binds;
-- * a @match@ on a variant built where it can be seen takes its arm, a
--   field of a record built where it can be seen is that field, and an
--   @if@ on a literal is its branch;
-- * an operator on literals is its answer;
-- * an operator, or a field read, that is worked out again in sight of the
--   first is the first answer;
-- * a @match@ on a name bound to an @if@ or a @match@, which reads the name
--   and nothing else does, goes into each way out of it, when one of them
--   builds a variant the copy of the match can see. Each arm bigger than a
--   value is a join point the copies call, not a copy of its own.
--
-- Copying a body moves where it runs, not when: the call ran it there, and
-- so does the copy. A perform in it finds the same handler. Only a function
-- bound by a plain @let@ is copied, so nothing copies itself for ever.
module Compiler.Core.Simplify (simplify, Supply, runSupply, fresh, freshen, substitute) where

import Compiler.Core.Free (freeVars)
import Compiler.Core.Types
import Compiler.Typecheck.Types (Row (..), Subst (..), Type (..), applyTo, splitApplied)
import Compiler.Types (Compared (..), Label, Lit (..), PrimOp (..), applyPrim, isValuePrim, sortFields)
import Control.Monad.State.Strict (State, evalState, gets, modify)
import Data.Foldable (toList)
import Data.Graph (flattenSCC, stronglyConnComp)
import Data.Map qualified as M
import Data.Maybe (fromMaybe)
import Data.Set qualified as S

simplify :: CoreProgram Ann -> CoreProgram Ann
simplify program =
  program {cpBody = runSupply (cpBody program) (rounds (8 :: Int) (cpBody program))}
  where
    rounds 0 body = pure body
    rounds n body = do
      -- A name made by a copy in this round was not there to be counted,
      -- so it counts as read until the next round counts it.
      start <- gets next
      modify (\supplied -> supplied {spent = mempty})
      modify (\supplied -> supplied {dropping = mempty})
      walked <- walk mempty mempty (uses body) start True body
      dropped <- gets dropping
      let body' = fst (prune dropped walked)
      if body' == body then pure body else rounds (n - 1) body'

-- | Take out each @let@ of a name in @dropped@ that nothing after it reads,
-- and give back every name what is left reads. The inner ones go first, as
-- they did when each was checked as the walk left it. Every binder is
-- unique, so a name read nowhere in the rest is free nowhere in it.
--
-- It is one walk for the round. Checking at each @let@ walked the rest of
-- the program every time.
prune :: S.Set Name -> Core Ann -> (Core Ann, S.Set Name)
prune dropped
  | S.null dropped = \core -> (core, mempty)
  | otherwise = go
  where
    go (Core ann body) = case body of
      CLet name bound rest
        | S.member name dropped ->
            let (rest', restReads) = go rest
             in if S.member name restReads
                  then
                    let (bound', boundReads) = go bound
                     in (Core ann (CLet name bound' rest'), boundReads <> restReads)
                  else (rest', restReads)
      _ ->
        let inner = fmap go body
         in (Core ann (fmap fst inner), S.fromList (readsOf body) <> foldMap snd inner)

-- | A body no bigger than this is copied wherever it is called. One called
-- once is copied whatever its size, and the original goes.
small :: Int
small = 24

-- | Fresh names, and the functions called once that a round has copied.
type Supply = State Supplied

data Supplied = Supplied
  { next :: Int,
    -- | A function called once is copied once. Its one call can be inside
    -- something copied many times, and each copy of that would otherwise
    -- copy the function again.
    spent :: S.Set Name,
    -- | Functions copied at their one call, in the top-level chain, to go
    -- at the end of the round if nothing names them. See 'prune'.
    dropping :: S.Set Name,
    -- | The join points: the arms a match shares between the ways out of
    -- a branch it was pushed into, and every copy of one. A call of one is
    -- not copied unless it is the only call, because those copies are what
    -- a join point is there to stop. See 'joinArms'.
    joins :: S.Set Name
  }

-- | Run with names above every name a term has.
runSupply :: Core a -> Supply b -> b
runSupply core run = evalState run (Supplied (1 + highest core) mempty mempty mempty)

fresh :: Name -> Supply Name
fresh name = do
  unique <- gets next
  modify (\supplied -> supplied {next = unique + 1})
  pure name {nameUnique = unique}

highest :: Core a -> Int
highest core = maximum (0 : map nameUnique (binders core <> toList (freeVars core)))

-- | Every name a term binds.
binders :: Core a -> [Name]
binders (Core _ body) = here <> concatMap binders (toList body)
  where
    here = case body of
      CLam params _ -> params
      CLet name _ _ -> [name]
      CLetRec group _ -> concat [name : params | (name, params, _) <- group]
      CMatch _ arms -> [bound | (_, bound, _) <- arms]
      CHandle _ handler ->
        maybe [] (pure . fst) (chState handler)
          <> [fst (chReturn handler)]
          <> concat [[ccParam c, ccContinuation c] | c <- chClauses handler]
      _ -> []

-- | How many times each name is read.
uses :: Core a -> M.Map Name Int
uses (Core _ body) = M.unionsWith (+) (here : map uses (toList body))
  where
    here = M.fromListWith (+) [(name, 1) | name <- readsOf body]

-- | The names a node reads itself, not in the terms under it.
readsOf :: CoreF (Core a) -> [Name]
readsOf = read'
  where
    read' = \case
      CAtom atom -> atoms [atom]
      CApp fn args -> atoms (fn : args)
      CCall fn args -> fn : atoms args
      CPrim _ args -> atoms args
      CRecord fields -> atoms (map snd fields)
      CField record _ -> atoms [record]
      CVariant _ payload -> atoms [payload]
      CMatch subject _ -> atoms [subject]
      CIf condition _ _ -> atoms [condition]
      CPerform _ _ arg -> atoms [arg]
      CAnswerHolding _ value next -> atoms [value, next]
      CHandle _ handler -> atoms (map snd (toList (chState handler)))
      _ -> []
    atoms list = [name | AVar name <- list]

-- | What a name is known to be bound to: only things building which can
-- do nothing, so knowing them is safe wherever the name is in scope.
type Known = M.Map Name (Core Ann)

-- | The name that holds what each operator and field read worked out.
type Seen = M.Map (Core ()) Name

-- | @atTail@ says nothing reads what this gives back but the check of
-- whether a function copied at its one call can go: the rest of the
-- program's top-level chain of lets. There the check waits for the end of
-- the round, when 'prune' makes it for every such function in one walk.
-- Elsewhere a later rule reads the result, so the check is made at once.
walk :: Known -> Seen -> M.Map Name Int -> Int -> Bool -> Core Ann -> Supply (Core Ann)
walk known seen counts start atTail (Core ann body) = case body of
  CLet name bound rest -> do
    bound' <- walk known seen counts start False bound
    bind known seen name bound' rest
  CLetRec group rest
    -- A group only its own bodies call is never called.
    | all (\(name, _, _) -> nameUnique name < start && readCount name == M.findWithDefault 0 name inside) group -> walk known seen counts start atTail rest
    -- A group no body of which calls any of it is not recursive at all, so
    -- each function is a plain @let@, which a call can copy. An instance's
    -- methods are a group whether or not they call themselves, and this is
    -- what makes one that does not as cheap as a binding.
    | all (\(name, _, _) -> M.findWithDefault 0 name inside == 0) group ->
        walk known seen counts start atTail (foldr asLet rest group)
    -- Functions that do not call each other are groups of their own, each
    -- bound before the ones that call it. An instance's methods are one
    -- group, and fold_left alone in its group is one a call that gives it
    -- a known function can have a copy of.
    | (_ : _ : _) <- components ->
        walk known seen counts start atTail (foldr (\one after -> Core ann (CLetRec (flattenSCC one) after)) rest components)
    | otherwise -> do
        group' <- traverse (\(name, params, lambda) -> (,,) name params <$> walk known seen counts start False lambda) group
        -- A function alone in its group is known to the rest, so a call
        -- that gives it a known function can have a copy of its own.
        let known' = case group' of
              [one@(name, _, _)] -> M.insert name (Core ann (CLetRec [one] (Core ann (CAtom (ALit LUnit))))) known
              _ -> known
        Core ann . CLetRec group' <$> walk known' seen counts start atTail rest
  -- A recursive function given a known function at a parameter that every
  -- call of itself passes on unchanged: a copy of it without that
  -- parameter, the known function in its place, so each call of it in the
  -- copy is a known call.
  --
  -- A known record counts too. A record of functions is what a class's
  -- methods are when they are passed, and in the copy a field read off it
  -- is the function in that field, so its calls are known calls as well.
  --
  -- A function of that one parameter, such as one that takes a class's
  -- dictionary and answers a function, has the function it answers as its
  -- copy, and the call is that copy.
  CApp (AVar fn) args
    | Just (Core _ (CLetRec [(self, params, inner)] _)) <- M.lookup fn known,
      self == fn,
      length params == length args,
      length params > 1 || isLambda inner,
      ((slot, given) : _) <-
        [ (slot, given)
        | (slot, AVar given) <- zip [0 ..] args,
          Just (Core _ givenBody) <- [M.lookup given known],
          specialises givenBody,
          passesOn self slot params inner
        ],
      size inner <= large -> do
        let assign = instantiate (nameType fn) (map atomType args) (annType ann)
            param = params !! slot
            (kept, body') = case (without slot params, inner) of
              ([], Core _ (CLam answered answer)) -> (answered, answer)
              (rest, _) -> (rest, inner)
            copyType = case nameType fn of
              TypeFun [_] _ result -> applyOnce assign result
              TypeFun from row result -> applyOnce assign (TypeFun (without slot from) row result)
              other -> other
        copy <- fresh fn {nameType = copyType}
        lambda <- freshen (M.singleton param (AVar given)) assign (Core ann (CLam kept body'))
        case lambda of
          Core _ (CLam kept' inner') ->
            walk known seen counts start atTail $
              Core
                ann
                ( CLetRec
                    [(copy, kept', callsOf self slot copy inner')]
                    (Core ann (callTo copy (without slot args)))
                )
          _ -> pure (Core ann body)
  CApp (AVar fn) args
    | Just (Core _ (CLam params lambda)) <- M.lookup fn known,
      length params == length args -> do
        once <- gets (not . S.member fn . spent)
        -- A function given a known record of functions is copied up to the
        -- size a recursive one is, because in the copy each field it reads
        -- is a known function. That is a class's methods passed to it, and
        -- it makes the call cost what a call of the instance's own
        -- function does.
        let methods = or [specialises (CRecord fields) | AVar given <- args, Just (Core _ (CRecord fields)) <- [M.lookup given known]]
        joined <- gets (S.member fn . joins)
        if (size lambda <= small && not joined) || (readCount fn == 1 && once) || (methods && size lambda <= large && not joined)
          then do
            modify (\supplied -> supplied {spent = S.insert fn (spent supplied)})
            let assign = instantiate (nameType fn) (map atomType args) (annType ann)
            copy <- freshen (M.fromList (zip params args)) assign lambda
            walk known seen counts start atTail copy
          else Core ann <$> traverse (walk known seen counts start False) body
  CMatch (AVar subject) arms
    | Just (Core _ (CVariant label payload)) <- M.lookup subject known,
      ((_, bound, chosen) : _) <- [arm | arm@(armLabel, _, _) <- arms, armLabel == label] ->
        walk known seen counts start atTail (substitute (M.singleton bound payload) chosen)
  CField (AVar record) label
    | Just (Core _ (CRecord fields)) <- M.lookup record known,
      Just atom <- lookup label fields ->
        pure (Core ann (CAtom atom))
  CIf (ALit (LBool True)) this _ -> walk known seen counts start atTail this
  CIf (ALit (LBool False)) _ that -> walk known seen counts start atTail that
  CPrim op args
    | not (isValuePrim op),
      Just literals <- traverse literal args,
      Just answer <- applyPrim op (map ComparedLit literals) ->
        pure (Core ann (CAtom (ALit answer)))
  -- Two values the simplifier knows all of are equal or not already. A
  -- setting such as @let mode: Mode = Mobile@ read by @if mode == Mobile@
  -- picks its branch here, so the other branch, and what only it calls, is
  -- dropped, as it is for a match on the setting.
  CPrim op args
    | op == PEq || op == PNotEq,
      Just compared <- traverse (comparedIn known) args,
      Just answer <- applyPrim op compared ->
        pure (Core ann (CAtom (ALit answer)))
  _ -> Core ann <$> traverse (walk known seen counts start False) body
  where
    -- What a let does once its bound half is simplified.
    bind knownHere seenHere name bound' rest = case coreBody bound' of
      -- A name for an atom is that atom.
      CAtom atom -> walk knownHere seenHere counts start atTail (substitute (M.singleton name atom) rest)
      -- A binding inside the bound half comes first, so what it binds is
      -- known to the rest. It is simplified already, so only the rest is
      -- walked. See 'Compiler.Core.Optimise.flatten'.
      CLet inner first second -> do
        let knownThere = if worthKnowing first then M.insert inner first knownHere else knownHere
            seenThere = if worthReusing first then M.insert (() <$ first) inner seenHere else seenHere
        Core ann . CLet inner first <$> bind knownThere seenThere name second rest
      CLetRec group second -> do
        let knownThere = case group of
              [one@(self, _, _)] -> M.insert self (Core ann (CLetRec [one] (Core ann (CAtom (ALit LUnit))))) knownHere
              _ -> knownHere
        Core ann . CLetRec group <$> bind knownThere seenHere name second rest
      -- A match on a branch, read nowhere else, goes into each way out of
      -- the branch, where what it matches on can be seen.
      _
        | readCount name == 1,
          Just (matched, outer) <- matchOn name rest,
          size matched <= small,
          any isVariant (tails bound') -> do
            (shared, matched') <- joinArms (length (tails bound')) matched
            pushed <- intoTails name matched' bound'
            walk knownHere seenHere counts start atTail (foldr (\(j, lambda) after -> Core ann (CLet j lambda after)) (outer pushed) shared)
        -- A handler that answers a function of a state, applied straight
        -- away to the first one, holds the state instead.
        | readCount name == 1,
          CHandle handled handler <- coreBody bound',
          Just (applied, outer) <- appliedTo name rest,
          CApp _ [first] <- coreBody applied,
          Just held <- holding handler first ->
            walk knownHere seenHere counts start atTail (outer (Core (coreAnn applied) (CHandle handled held)))
        | readCount name == 0 && pure' bound' -> walk knownHere seenHere counts start atTail rest
        -- The same operator on the same operands is the answer it gave.
        | worthReusing bound',
          Just earlier <- M.lookup (() <$ bound') seenHere ->
            walk knownHere seenHere counts start atTail (substitute (M.singleton name (AVar earlier)) rest)
        | otherwise -> do
            let knownThere = if worthKnowing bound' then M.insert name bound' knownHere else knownHere
                seenThere = if worthReusing bound' then M.insert (() <$ bound') name seenHere else seenHere
            rest' <- walk knownThere seenThere counts start atTail rest
            -- Its one call is a copy now, so nothing else can need it, and
            -- a caller copied later would copy it too.
            --
            -- Unless a copy made in this round calls it as well. The count
            -- is from the start of the round, and a recursive function given
            -- this one has a copy that calls it, so one read can be several
            -- by now. Dropping it then left those calls naming nothing: the
            -- egg's switch_tiles, given to indexed_map, did that. So it goes
            -- only when nothing after it names it.
            copied <- gets (S.member name . spent)
            let goes = copied && readCount name == 1 && pure' bound'
            if goes && atTail
              then do
                modify (\supplied -> supplied {dropping = S.insert name (dropping supplied)})
                pure (Core ann (CLet name bound' rest'))
              else
                pure $
                  if goes && not (S.member name (freeVars rest'))
                    then rest'
                    else Core ann (CLet name bound' rest')
    inside = case body of
      CLetRec group _ -> M.unionsWith (+) [uses lambda | (_, _, lambda) <- group]
      _ -> mempty
    -- A group's functions by which call which, in the order a call needs:
    -- a function's group comes after the groups of those it calls.
    components = case body of
      CLetRec group _ ->
        let names = S.fromList [name | (name, _, _) <- group]
         in stronglyConnComp [(one, name, filter (`S.member` names) (M.keys (uses lambda))) | one@(name, _, lambda) <- group]
      _ -> []
    asLet (name, params, lambda) after =
      Core ann (CLet name (Core (Ann (annSpan (coreAnn lambda)) (nameType name)) (CLam params lambda)) after)
    readCount name
      | nameUnique name >= start = 2
      | otherwise = M.findWithDefault 0 name counts
    literal = \case
      ALit lit -> Just lit
      AVar _ -> Nothing

-- | The match on a name a let goes straight on to, and what to put in its
-- place: either all of what follows, or the bound half of the next let.
matchOn :: Name -> Core Ann -> Maybe (Core Ann, Core Ann -> Core Ann)
matchOn name rest = case coreBody rest of
  CMatch (AVar subject) _ | subject == name -> Just (rest, id)
  CLet next matched@(Core _ (CMatch (AVar subject) _)) after
    | subject == name -> Just (matched, \pushed -> Core (coreAnn rest) (CLet next pushed after))
  _ -> Nothing

-- | The application of a name a let goes straight on to, and what to put
-- in its place, the way 'matchOn' finds a match.
appliedTo :: Name -> Core Ann -> Maybe (Core Ann, Core Ann -> Core Ann)
appliedTo name rest = case coreBody rest of
  CApp (AVar fn) _ | fn == name -> Just (rest, id)
  CLet next applied@(Core _ (CApp (AVar fn) _)) after
    | fn == name -> Just (applied, \handled -> Core (coreAnn rest) (CLet next handled after))
  _ -> Nothing

-- | A handler whose clauses each answer a function of the state, given its
-- first state: the same handler holding the state, each clause the body
-- of its function.
--
-- That is the same program. Each function a clause answers is applied to
-- the state as soon as it is answered: to the first state by the call
-- that started the handler, and to the next one by the clause that
-- resumed, as @k v s@. A held handler runs the body then, with that state.
-- A held handler's @k@ takes the next state in the same call, @k v s@, so
-- each use of @k@ has to be @(k v) s@: a call of @k@ whose answer is called
-- with the state straight away. A clause that does anything else with
-- @k v@ keeps the handler as it was.
holding :: CoreHandler (Core Ann) -> Atom -> Maybe (CoreHandler (Core Ann))
holding handler first = case (chState handler, chReturn handler) of
  (Nothing, (result, Core _ (CLam [state] answer))) -> do
    clauses <- traverse (clause state) (chClauses handler)
    pure handler {chState = Just (state, first), chReturn = (result, answer), chClauses = clauses}
  _ -> Nothing
  where
    clause state one = case ccBody one of
      Core _ (CLam [param] body) -> do
        let k = ccContinuation one
            k' = case nameType k of
              TypeFun from _ (TypeFun next row answer) -> k {nameType = TypeFun (from <> next) row answer}
              other -> k {nameType = other}
        body' <- heldResumes k k' (substitute (M.singleton param (AVar state)) body)
        Just one {ccBody = body', ccContinuation = k'}
      _ -> Nothing

-- | A clause body with every @(k v) s@ made @k v s@, or 'Nothing' when
-- @k@ is used any other way.
heldResumes :: Name -> Name -> Core Ann -> Maybe (Core Ann)
heldResumes k k' = go
  where
    go core@(Core ann body) = case body of
      CLet t (Core _ (CApp (AVar fn) [v])) rest
        | fn == k,
          M.findWithDefault 0 t (uses rest) == 1 -> case coreBody rest of
            CApp (AVar t') [next] | t' == t -> Just (Core ann (CApp (AVar k') [v, next]))
            CLet u (Core boundAnn (CApp (AVar t') [next])) after
              | t' == t -> Core ann . CLet u (Core boundAnn (CApp (AVar k') [v, next])) <$> go after
            _ -> Nothing
      _
        | k `elem` readsOf body -> Nothing
        | otherwise -> Core ann <$> traverse go (coreBody core)

-- | Before a match goes into each way out of a branch, each of its arms
-- that does more than give back a value becomes a function, bound once
-- before the branch, and the arm calls it. That function is a join point.
--
-- Each way out gets a copy of the match, so without it each got a copy of
-- every arm. A decoder that can fail in twenty places, matched by a field
-- read that reports the failure, held twenty copies of the report, and
-- each copy became its own Wasm functions. With it, the copy in each way
-- out is a call, and where the way out builds a variant the match then
-- picks the call with that payload.
--
-- One way out has nothing to share, so it keeps the arms.
joinArms :: Int -> Core Ann -> Supply ([(Name, Core Ann)], Core Ann)
joinArms ways matched@(Core ann body) = case body of
  CMatch subject arms
    | ways > 1 -> do
        joined <- traverse arm arms
        pure (concatMap fst joined, Core ann (CMatch subject (map snd joined)))
  _ -> pure ([], matched)
  where
    arm (label, bound, chosen)
      | size chosen <= joinAbove = pure ([], (label, bound, chosen))
      | otherwise = do
          let resultType = annType (coreAnn chosen)
              fnType = TypeFun [nameType bound] RowEmpty resultType
          j <- fresh bound {nameHint = "join", nameType = fnType}
          param <- fresh bound
          let lambda = Core (coreAnn chosen) {annType = fnType} (CLam [param] (substitute (M.singleton bound (AVar param)) chosen))
              call = Core (coreAnn chosen) (CApp (AVar j) [AVar bound])
          modify (\supplied -> supplied {joins = S.insert j (joins supplied)})
          pure ([(j, lambda)], (label, bound, call))

-- | An arm no bigger than this is copied into each way out: a call of a
-- join point is no smaller.
joinAbove :: Int
joinAbove = 2

-- | Every way a branch can end.
tails :: Core a -> [Core a]
tails core@(Core _ body) = case body of
  CLet _ _ rest -> tails rest
  CLetRec _ rest -> tails rest
  CIf _ this that -> tails this <> tails that
  CMatch _ arms -> concat [tails chosen | (_, _, chosen) <- arms]
  _ -> [core]

isVariant :: Core a -> Bool
isVariant (Core _ body) = case body of
  CVariant _ _ -> True
  _ -> False

-- | Each way the branch ends, named and matched on by a copy of the match.
-- Everything on the way to an end now answers what the match answers.
intoTails :: Name -> Core Ann -> Core Ann -> Supply (Core Ann)
intoTails name matched = go
  where
    answer ann = ann {annType = annType (coreAnn matched)}
    go (Core ann body) = case body of
      CLet bound value rest -> Core (answer ann) . CLet bound value <$> go rest
      CLetRec group rest -> Core (answer ann) . CLetRec group <$> go rest
      CIf condition this that -> (\this' that' -> Core (answer ann) (CIf condition this' that')) <$> go this <*> go that
      CMatch subject arms ->
        Core (answer ann) . CMatch subject
          <$> traverse (\(label, bound, chosen) -> (,,) label bound <$> go chosen) arms
      _ -> do
        ended <- fresh name
        copy <- freshen (M.singleton name (AVar ended)) (Subst mempty mempty) matched
        pure (Core (answer ann) (CLet ended (Core ann body) copy))

-- | Whether building it can do nothing: no perform, no call, nothing that
-- could fail. Every operator is total, so an operator is one.
pure' :: Core a -> Bool
pure' (Core _ body) = case body of
  CAtom _ -> True
  CLam _ _ -> True
  CPrim _ _ -> True
  CRecord _ -> True
  CField _ _ -> True
  CVariant _ _ -> True
  _ -> False

-- | What is worth working out once, when it is asked for twice. Every
-- operator answers the same for the same operands, and nothing can change
-- an array, but building one again is no slower than finding the first.
worthReusing :: Core a -> Bool
worthReusing (Core _ body) = case body of
  CPrim op _ -> not (isValuePrim op) || op == PSize || op == PGet || op == PToInt
  CField _ _ -> True
  _ -> False

-- | An atom as 'applyPrim' compares it, when all of it is known: a literal,
-- or a variant or record built of what is known. An array or a function is
-- never known this way, so a comparison of one is left for the machine.
comparedIn :: Known -> Atom -> Maybe Compared
comparedIn known = \case
  ALit lit -> Just (ComparedLit lit)
  AVar name -> case coreBody <$> M.lookup name known of
    Just (CVariant label payload) -> ComparedVariant label <$> comparedIn known payload
    Just (CRecord fields) -> ComparedRecord <$> traverse (traverse (comparedIn known)) (sortFields fields)
    _ -> Nothing

-- | What is worth knowing a name is bound to.
worthKnowing :: Core a -> Bool
worthKnowing (Core _ body) = case body of
  CLam _ _ -> True
  CRecord _ -> True
  CVariant _ _ -> True
  _ -> False

-- | What a recursive function is copied for: a known function, or a known
-- record with a function in it.
specialises :: CoreF e -> Bool
specialises = \case
  CLam _ _ -> True
  CRecord fields -> not (null [() | (_, AVar _) <- fields])
  _ -> False

-- | A recursive function no bigger than this is copied for a known function
-- it is given.
large :: Int
large = 200

-- | Whether a function's body uses its own name only to call itself with
-- every argument, the one at this slot its own parameter there, so that
-- parameter is the same in every call.
passesOn :: Name -> Int -> [Name] -> Core a -> Bool
passesOn self slot params body = M.findWithDefault 0 self (uses body) == calls body
  where
    calls (Core _ inner) =
      ( case inner of
          CApp (AVar fn) args
            | fn == self,
              length args == length params,
              AVar arg <- args !! slot,
              arg == params !! slot ->
                1
          _ -> 0
      )
        + sum (map calls (toList inner))

-- | In a copy, each call of the function is a call of the copy, without the
-- argument at the slot.
callsOf :: Name -> Int -> Name -> Core a -> Core a
callsOf self slot copy (Core ann inner) = Core ann $ case inner of
  CApp (AVar fn) args | fn == self -> callTo copy (without slot args)
  other -> callsOf self slot copy <$> other

-- | A call of a copy with what is left of the arguments. With nothing left
-- the copy is the function the call answered, so the call is the copy.
callTo :: Name -> [Atom] -> CoreF (Core a)
callTo copy [] = CAtom (AVar copy)
callTo copy rest = CApp (AVar copy) rest

isLambda :: Core a -> Bool
isLambda (Core _ CLam {}) = True
isLambda _ = False

-- | A list without the element at a position.
without :: Int -> [a] -> [a]
without slot xs = take slot xs <> drop (slot + 1) xs

size :: Core a -> Int
size (Core _ body) = 1 + sum (map size (toList body))

atomType :: Atom -> Type
atomType = \case
  AVar name -> nameType name
  ALit lit -> case lit of
    LInt _ -> TypeInt
    LBool _ -> TypeBool
    LString _ -> TypeString
    LChar _ -> TypeChar
    LFloat _ -> TypeFloat
    LInt64 _ -> TypeInt64
    LUnit -> TypeUnit

-- | The type variables of a function's own type, as the call uses them:
-- each parameter is its argument's type, and its result the call's.
instantiate :: Type -> [Type] -> Type -> Subst
instantiate fnType argTypes resultType = Subst (go mempty pairs) mempty
  where
    pairs = case fnType of
      TypeFun params _ result -> zip params argTypes <> [(result, resultType)]
      _ -> []
    go assigned [] = assigned
    go assigned ((general, specific) : rest) = case (general, specific) of
      (TypeVar var, _)
        | M.member var assigned -> go assigned rest
        | specific == TypeVar var -> go assigned rest
        | otherwise -> go (M.insert var specific assigned) rest
      (TypeFun a _ b, TypeFun c _ d) | length a == length c -> go assigned (zip a c <> ((b, d) : rest))
      (TypeRecord xs _, TypeRecord ys _) -> go assigned (matching xs ys <> rest)
      (TypeVariant xs _, TypeVariant ys _) -> go assigned (matching xs ys <> rest)
      (TypeNamed a as, TypeNamed b bs) | a == b -> go assigned (zip as bs <> rest)
      (TypeArray a, TypeArray b) -> go assigned ((a, b) : rest)
      -- @f<a>@ at @List<Int>@ is @f@ at @List@ and @a@ at @Int@.
      (TypeApply f as, _)
        | Just (held, bs) <- splitApplied (length as) specific ->
            go assigned ((f, held) : zip as bs <> rest)
      _ -> go assigned rest
    matching :: [(Label, Type)] -> [(Label, Type)] -> [(Type, Type)]
    matching xs ys = [(x, y) | (label, x) <- xs, Just y <- [lookup label ys]]

-- | Put the types at a call in for a function's own type variables, all at
-- once, and nothing more.
--
-- 'Compiler.Typecheck.Types.applyType' applies a substitution again to
-- what it puts in, which is right for the typechecker's, solved one
-- variable at a time. This one is not that kind. A type at the call can
-- hold a variable with the same number as one of the function's own,
-- brought there by an earlier copy, and the two are different variables.
-- Applied again, @a@ for @list<a>@ goes on for ever: the type is built
-- lazily and never ends, and the first @==@ on it never answers. The
-- example that found it was @to_list (map (\e -> e.value) m)@ in a
-- function of @m@, applied to an array of records.
--
-- A record's or a variant's tail put in for still joins the fields or the
-- cases it brings, the way applyType joins them.
applyOnce :: Subst -> Type -> Type
applyOnce subst = go
  where
    assigned var = M.lookup var (substTypes subst)
    go = \case
      TypeVar var -> fromMaybe (TypeVar var) (assigned var)
      TypeRecord fields tailVar ->
        let applied = [(name, go ty) | (name, ty) <- fields]
         in case tailVar >>= assigned of
              Just (TypeRecord more deeper) -> TypeRecord (sortFields (applied <> more)) deeper
              Just (TypeVar renamed) -> TypeRecord applied (Just renamed)
              Just named@TypeNamed {} -> go named
              _ -> TypeRecord applied tailVar
      TypeVariant cases tailVar ->
        let applied = [(name, go ty) | (name, ty) <- cases]
         in case tailVar >>= assigned of
              Just (TypeVariant more deeper) -> TypeVariant (sortFields (applied <> more)) deeper
              Just (TypeVar renamed) -> TypeVariant applied (Just renamed)
              Just named@TypeNamed {} -> go named
              _ -> TypeVariant applied tailVar
      TypeNamed name args -> TypeNamed name (map go args)
      TypeArray held -> TypeArray (go held)
      TypeApply held args -> applyTo (go held) (map go args)
      TypeFun from row to -> TypeFun (map go from) (goRow row) (go to)
      other -> other
    goRow = \case
      RowExtend label args rest -> RowExtend label (map go args) (goRow rest)
      other -> other

-- | Put atoms in for names. Every name is unique, so nothing can capture.
substitute :: M.Map Name Atom -> Core a -> Core a
substitute assign (Core ann body) = Core ann $ case body of
  CAtom atom -> CAtom (atom' atom)
  CApp fn args -> CApp (atom' fn) (map atom' args)
  CCall fn args -> CCall (name' fn) (map atom' args)
  CPrim op args -> CPrim op (map atom' args)
  CRecord fields -> CRecord [(label, atom' atom) | (label, atom) <- fields]
  CField record label -> CField (atom' record) label
  CVariant label payload -> CVariant label (atom' payload)
  CMatch subject arms -> CMatch (atom' subject) [(label, bound, go chosen) | (label, bound, chosen) <- arms]
  CIf condition this that -> CIf (atom' condition) (go this) (go that)
  CPerform effect operation arg -> CPerform effect operation (atom' arg)
  CAnswerHolding effect value next -> CAnswerHolding effect (atom' value) (atom' next)
  CHandle inner handler ->
    CHandle (go inner) (fmap go handler) {chState = fmap atom' <$> chState handler}
  other -> go <$> other
  where
    go = substitute assign
    atom' = \case
      AVar name -> fromMaybe (AVar name) (M.lookup name assign)
      lit -> lit
    -- A called function is always a name, and only a name is put in for one.
    name' fn = case M.lookup fn assign of
      Just (AVar other) -> other
      _ -> fn

-- | A copy with a fresh name for everything it binds, the atoms put in for
-- the names given, and the types made specific.
freshen :: M.Map Name Atom -> Subst -> Core Ann -> Supply (Core Ann)
freshen given assign core = do
  renames <- M.fromList <$> traverse (\name -> (,) name <$> fresh (retype name)) (binders core)
  -- A copy of a join point is a join point too: copying a function that
  -- holds one must not let its calls be copied.
  joined <- gets joins
  let copiedJoins = S.fromList [copy | (name, copy) <- M.toList renames, S.member name joined]
  modify (\supplied -> supplied {joins = joins supplied <> copiedJoins})
  let renamed = M.map AVar renames <> M.map retypeAtom given
  pure (retypeAll renames (substitute renamed core))
  where
    retype name = name {nameType = applyOnce assign (nameType name)}
    retypeAtom = \case
      AVar name -> AVar name
      lit -> lit
    -- Binders are renamed by the map, and every annotation gets the types.
    retypeAll renames (Core ann body) =
      Core ann {annType = applyOnce assign (annType ann)} $ case body of
        CLam params inner -> CLam (map rename params) (retypeAll renames inner)
        CLet name bound rest -> CLet (rename name) (retypeAll renames bound) (retypeAll renames rest)
        CLetRec group rest ->
          CLetRec
            [(rename name, map rename params, retypeAll renames lambda) | (name, params, lambda) <- group]
            (retypeAll renames rest)
        CMatch subject arms ->
          CMatch subject [(label, rename bound, retypeAll renames chosen) | (label, bound, chosen) <- arms]
        CHandle inner handler ->
          CHandle
            (retypeAll renames inner)
            handler
              { chState = (\(name, atom) -> (rename name, atom)) <$> chState handler,
                chReturn = (\(name, ret) -> (rename name, retypeAll renames ret)) (chReturn handler),
                chClauses =
                  [ c
                      { ccParam = rename (ccParam c),
                        ccContinuation = rename (ccContinuation c),
                        ccBody = retypeAll renames (ccBody c)
                      }
                  | c <- chClauses handler
                  ]
              }
        other -> retypeAll renames <$> other
      where
        rename name = fromMaybe name (M.lookup name renames)
