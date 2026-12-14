-- | A record a function only takes apart is passed as its fields.
--
-- @let rec go n p = .. p.x .. p.y .. go (n - 1) { x: .., y: .. }@ builds a
-- record on every step only for the next step to read two fields from it.
-- When every call of a function gives it every argument, and it reads a
-- parameter only by its fields, or hands it on unchanged to itself in the
-- same place, the function can take those fields instead. Each call reads
-- them from what it would have passed, and the simplifier, run again
-- afterwards, sees a record built where it can be seen and never builds it.
--
-- That is the same program. Reading a field is pure and cannot fail, so
-- reading it at the call and not in the function changes nothing a program
-- can tell, and every name is unique, so the record means the same at the
-- call as where the field was read.
module Compiler.Core.Fields (passFields) where

import Compiler.Core.Simplify (Supply, fresh, runSupply)
import Compiler.Core.Types
import Compiler.Typecheck.Types (Row (..), Type (..))
import Compiler.Types (Label)
import Data.Foldable (toList)
import Data.List (nub)
import Data.Map qualified as M
import Data.Maybe (isJust)

-- | For each function that changes, a slot for each of its parameters: the
-- fields that stand in for it, or nothing when it stays as it is.
type Plan = M.Map Name [Maybe [(Label, Name)]]

passFields :: CoreProgram Ann -> CoreProgram Ann
passFields program = program {cpBody = runSupply body (planned >>= \chosen -> rewrite chosen (types chosen) mempty body)}
  where
    body = cpBody program
    planned = M.fromList . concat <$> traverse plan (groups body)
    -- How often each name is mentioned, and called, in the whole program:
    -- one walk, not two for each function.
    counted = countMentions body
    plan (fn, params, inner)
      | callsOnly counted fn,
        slots <- map (fieldsRead fn params inner) (zip [0 ..] params),
        any isJust slots = do
          named <- traverse (traverse (traverse (\(label, ty) -> (,) label <$> fresh (fieldName label ty)))) slots
          pure [(fn, named)]
      | otherwise = pure []
    fieldName label ty = Name 0 (labelHint label) ty
    types chosen = M.fromList [(fn, newType (nameType fn) slots) | (fn, slots) <- M.toList chosen]

labelHint :: Label -> String
labelHint = filter (/= '"') . show

-- | Every function a group binds, with its parameters and what is under
-- them.
groups :: Core Ann -> [(Name, [Name], Core Ann)]
groups (Core _ body) = here <> concatMap groups (toList body)
  where
    here = case body of
      CLetRec group _ -> [(fn, param : params, inner) | (fn, param, lambda) <- group, let (params, inner) = lambdas lambda]
      _ -> []

lambdas :: Core a -> ([Name], Core a)
lambdas (Core _ (CLam param inner)) = let (params, innermost) = lambdas inner in (param : params, innermost)
lambdas other = ([], other)

-- | For each name, how many times it is read, as an atom or as what a
-- call calls, and how many of those are calls.
countMentions :: Core a -> M.Map Name (Int, Int)
countMentions = go mempty
  where
    go counts (Core _ body) = foldl go (foldl add counts (here body)) (toList body)
    here body =
      [(name, (1, 0)) | AVar name <- atomsOf body] <> case body of
        CCall callee _ -> [(callee, (1, 1))]
        _ -> []
    add counts (name, (m, c)) = M.insertWith (\(m1, c1) (m2, c2) -> let m' = m1 + m2; c' = c1 + c2 in m' `seq` c' `seq` (m', c')) name (m, c) counts

-- | Whether every mention of a function is a call that gives it every
-- argument.
callsOnly :: M.Map Name (Int, Int) -> Name -> Bool
callsOnly counted fn = let (m, c) = M.findWithDefault (0, 0) fn counted in m == c

-- | How many times a name is read, as an atom or as what a call calls.
mentions :: Name -> Core a -> Int
mentions name (Core _ body) = here + sum (map (mentions name) (toList body))
  where
    here = length [() | AVar other <- atomsOf body, other == name] + case body of
      CCall callee _ | callee == name -> 1
      _ -> 0

atomsOf :: CoreF e -> [Atom]
atomsOf = \case
  CAtom atom -> [atom]
  CApp fn arg -> [fn, arg]
  CCall _ args -> args
  CPrim _ args -> args
  CRecord fields -> map snd fields
  CField record _ -> [record]
  CVariant _ payload -> [payload]
  CMatch subject _ -> [subject]
  CIf condition _ _ -> [condition]
  CPerform _ _ arg -> [arg]
  CAnswerHolding _ value next -> [value, next]
  CHandle _ handler -> map snd (toList (chState handler))
  _ -> []

-- | The fields a parameter is read by, with their types, when that is all
-- that is done with it.
fieldsRead :: Name -> [Name] -> Core Ann -> (Int, Name) -> Maybe [(Label, Type)]
fieldsRead fn params inner (slot, param)
  | mentions param inner == fieldReads + handedOn,
    not (null read') =
      Just read'
  | otherwise = Nothing
  where
    read' = nub (fields inner)
    fieldReads = length (fields inner)
    fields (Core ann body) =
      (case body of
        CField (AVar record) label | record == param -> [(label, annType ann)]
        _ -> [])
        <> concatMap fields (toList body)
    handedOn = passes inner
    passes (Core _ body) =
      (case body of
        CCall callee args
          | callee == fn, length args == length params ->
              length [() | (i, AVar arg) <- zip [0 ..] args, arg == param, i == slot]
        _ -> 0)
        + sum (map passes (toList body))

-- | The fields that stand in for a parameter that changed, inside its
-- function.
type Standing = M.Map Name [(Label, Atom)]

rewrite :: Plan -> M.Map Name Type -> Standing -> Core Ann -> Supply (Core Ann)
rewrite plan types standing (Core ann body) = case body of
  CLetRec group rest -> do
    group' <- traverse one group
    Core ann . CLetRec group' <$> rewrite plan types standing rest
  CField (AVar record) label
    | Just atom <- lookup label =<< M.lookup record standing -> pure (Core ann (CAtom atom))
  CCall fn args
    | Just slots <- M.lookup fn plan -> passing ann (retyped fn) standing (zip slots args)
  _ -> Core ann <$> traverse (rewrite plan types standing) body
  where
    retyped fn = maybe fn (\ty -> fn {nameType = ty}) (M.lookup fn types)
    one (fn, param, lambda) = case M.lookup fn plan of
      Nothing -> (,,) fn param <$> rewrite plan types standing lambda
      Just slots -> do
        let (params, inner) = lambdas lambda
            standing' =
              standing
                <> M.fromList [(p, [(label, AVar name) | (label, name) <- named]) | (p, Just named) <- zip (param : params) slots]
        inner' <- rewrite plan types standing' inner
        let params' = concat [maybe [p] (map snd) slot | (p, slot) <- zip (param : params) slots]
            (first, others) = case params' of
              p : ps -> (p, ps)
              [] -> (param, [])
            lambda' = foldr (\p acc -> Core (coreAnn lambda) {annType = TypeFun (nameType p) RowEmpty (annType (coreAnn acc))} (CLam p acc)) inner' others
        pure (retyped fn, first, lambda')

-- | A function's type with each parameter that changed in place of its
-- fields. The last of them has the arrow the parameter had, so the effects
-- of the call stay where they were.
newType :: Type -> [Maybe [(Label, Name)]] -> Type
newType ty [] = ty
newType (TypeFun from row to) (slot : slots) = case slot of
  Nothing -> TypeFun from row (newType to slots)
  Just named ->
    foldr
      (\(isLast, (_, name)) acc -> TypeFun (nameType name) (if isLast then row else RowEmpty) acc)
      (newType to slots)
      (zip (map (== length named) [1 ..]) named)
newType ty _ = ty

-- | A call that passes the fields of each record that changed, read at the
-- call just before it. A parameter handed on unchanged passes what stands
-- in for it.
passing :: Ann -> Name -> Standing -> [(Maybe [(Label, Name)], Atom)] -> Supply (Core Ann)
passing ann fn standing = go []
  where
    go args [] = pure (Core ann (CCall fn (reverse args)))
    go args ((Nothing, arg) : rest) = go (arg : args) rest
    go args ((Just named, arg) : rest) = case arg of
      AVar record
        | Just atoms <- M.lookup record standing,
          Just given <- traverse (\(label, _) -> lookup label atoms) named ->
            go (reverse given <> args) rest
      _ -> readAll args named arg rest
    readAll args [] _ rest = go args rest
    readAll args ((label, name) : more) arg rest = do
      read' <- fresh name
      after <- readAll (AVar read' : args) more arg rest
      pure (Core ann {annType = annType (coreAnn after)} (CLet read' (Core ann {annType = nameType name} (CField arg label)) after))
