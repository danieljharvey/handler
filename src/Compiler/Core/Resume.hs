-- | Clauses that resume as the last thing they do, run where the perform is.
--
-- A clause like @read u k -> k 1@ captures the continuation only to put it
-- straight back. When every way through the clause ends by resuming, and
-- nothing before that can perform, the capture is not needed: the clause can
-- run at the perform, with the perform's own continuation, and answer where
-- it would have resumed.
--
-- That is the same program. Resuming puts back the captured part of the
-- continuation on top of where the clause runs, which is under the handler,
-- so the whole continuation is exactly the perform's. The clause would run
-- outside its own handler, and in place it runs inside it, but only a
-- perform could tell the two apart, and the clause has none.
--
-- A clause that returns a function which resumes later, the way a handler
-- that threads state does, resumes inside a lambda and not as its last act.
-- It is left as it is.
--
-- A handler that holds a value resumes with @k v s@. In place, that answers
-- @v@ and leaves the handler holding @s@: 'CAnswerHolding'. The handler is
-- the first one for its effect on the way out, because a pure clause pushes
-- no handler of its own.
module Compiler.Core.Resume (resumeInPlace) where

import Compiler.Core.Arity (arities, pureFunctions, pureUnder)
import Compiler.Core.Free (freeVars)
import Compiler.Core.Types
import Data.Set qualified as S

resumeInPlace :: CoreProgram a -> CoreProgram a
resumeInPlace program = program {cpBody = go (cpBody program)}
  where
    body = cpBody program
    pure' = pureUnder (arities body) (pureFunctions body)
    go (Core ann term) = case term of
      CHandle handleBody handler ->
        Core ann (CHandle (go handleBody) (handler' handler))
      _ -> Core ann (go <$> term)
    -- A handler that holds a value resumes with two arguments, so its
    -- clauses end the other way.
    handler' handler =
      (go <$> handler)
        { chClauses = map (clause handler . fmap go) (chClauses handler)
        }
    clause handler one = case ending handler (ccContinuation one) (ccBody one) of
      Just rewritten -> one {ccBody = rewritten, ccInPlace = True}
      Nothing -> one
    ending handler k = case chState handler of
      Nothing -> tailResume k
      Just _ -> tailHeld (chEffect handler) k

    -- @k v s@ is @let t = k v in t s@, maybe with pure lets between. In
    -- place it answers @v@ and leaves the handler holding @s@.
    tailHeld effect k (Core ann term) = case term of
      CLet t bound rest
        | CApp (AVar k') value <- coreBody bound,
          k' == k,
          not (mentions k value),
          untouched k rest ->
            finish effect t value rest
      CLet name bound rest
        | untouched k bound, pure' bound -> Core ann . CLet name bound <$> tailHeld effect k rest
      CLetRec group rest
        | all (\(_, _, lambdaBody) -> untouched k lambdaBody) group -> Core ann . CLetRec group <$> tailHeld effect k rest
      CIf condition this that
        | not (mentions k condition) ->
            (\this' that' -> Core ann (CIf condition this' that'))
              <$> tailHeld effect k this
              <*> tailHeld effect k that
      CMatch subject arms
        | not (mentions k subject) ->
            Core ann . CMatch subject
              <$> traverse (\(label, bound, armBody) -> (,,) label bound <$> tailHeld effect k armBody) arms
      _ -> Nothing
    finish effect t value (Core ann term) = case term of
      CApp (AVar t') next
        | t' == t, not (mentions t next) -> Just (Core ann (CAnswerHolding effect value next))
      CLet name bound rest
        | untouched t bound, pure' bound -> Core ann . CLet name bound <$> finish effect t value rest
      _ -> Nothing

    -- The body with every resume turned into an answer, if every way
    -- through it ends in one and nothing else names the continuation.
    tailResume k (Core ann term) = case term of
      CApp (AVar k') value
        | k' == k, not (mentions k value) -> Just (Core ann (CAtom value))
      CLet name bound rest
        | untouched k bound, pure' bound -> Core ann . CLet name bound <$> tailResume k rest
      CLetRec group rest
        | all (\(_, _, lambdaBody) -> untouched k lambdaBody) group -> Core ann . CLetRec group <$> tailResume k rest
      CIf condition this that
        | not (mentions k condition) ->
            (\this' that' -> Core ann (CIf condition this' that'))
              <$> tailResume k this
              <*> tailResume k that
      CMatch subject arms
        | not (mentions k subject) ->
            Core ann . CMatch subject
              <$> traverse (\(label, bound, armBody) -> (,,) label bound <$> tailResume k armBody) arms
      _ -> Nothing

    untouched k core = not (S.member k (freeVars core))
    mentions k = \case
      AVar name -> name == k
      ALit _ -> False
