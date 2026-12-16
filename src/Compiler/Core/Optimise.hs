-- | The passes that run on Core before it becomes the machine.
--
-- Each one keeps what a program does and changes only what it costs. The
-- Core machine runs the result on every case, so a pass that changes an
-- answer fails there before it reaches the machine.
module Compiler.Core.Optimise (optimise, flatten) where

import Compiler.Core.Arity (saturate)
import Compiler.Core.Fields (passFields)
import Compiler.Core.Known (answerKnown)
import Compiler.Core.Resume (resumeInPlace)
import Compiler.Core.Simplify (simplify)
import Compiler.Core.Types

optimise :: CoreProgram Ann -> CoreProgram Ann
optimise program =
  known {cpBody = flatten (cpBody known)}
  where
    known = answerKnown (resumeInPlace fielded)
    -- Passing fields leaves records built where the simplifier can see them.
    fielded = simplify (passFields (saturate simplified {cpBody = flatten (cpBody simplified)}))
    simplified = simplify program

-- | Float a binding out of the bound half of a let.
--
-- A-normal form names every operand, so @f (n - 1)@ as an operand becomes
-- @let t = (let t0 = n - 1 in f t0) in ..@. The machine splits a block at a
-- let whose bound half is anything but a primitive, a record or another
-- simple thing, so that let pushes a frame even when all it holds is
-- arithmetic. Floated, it is @let t0 = n - 1 in let t = f t0 in ..@, and
-- only the call pushes one.
--
-- The order things run in does not change: the inner binding still runs
-- first and the rest still runs last. Every name is unique, so the rest
-- cannot mean something else by a name that is now in scope for it.
flatten :: Core a -> Core a
flatten (Core ann body) = case body of
  CLet name bound rest -> case flatten bound of
    Core _ (CLet inner first second) ->
      flatten (Core ann (CLet inner first (Core ann (CLet name second rest))))
    Core _ (CLetRec group second) ->
      Core ann (CLetRec [(self, params, flatten body') | (self, params, body') <- group] (flatten (Core ann (CLet name second rest))))
    bound' -> Core ann (CLet name bound' (flatten rest))
  _ -> Core ann (flatten <$> body)
