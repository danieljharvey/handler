-- | The WIT world, generated from the effects the program does not handle.
--
-- Phase 2 works out that set as the effect row of the entry point, and phase
-- 1 holds the signature of every operation. They meet here. One effect
-- becomes one interface, and one operation becomes one function in it.
--
-- Only @s32@ and unit cross the boundary, because the canonical ABI does not
-- carry GC references across. An effect whose signature needs more than that
-- cannot be an import, and 'witWorld' says so.
module Compiler.Wasm.Wit
  ( witWorld,
    WitError (..),
    renderWitError,
    witAnswer,
    recordName,
    recordsIn,
    witImports,
    witInterfaces,
    packageName,
    worldName,
    interfaceName,
    functionName,
  )
where

import Compiler.Typecheck (toSurface)
import Compiler.Typecheck.Types (Type)
import Compiler.Types
import Compiler.Wasm.Abi (crosses)
import Data.List (intercalate)

packageName :: String
packageName = "handler:program"

worldName :: String
worldName = "program"

-- | An operation the boundary cannot carry.
--
-- The typechecker already rejects a polymorphic effect at the entry point,
-- so what is left is a payload bigger than a number, such as a function.
data WitError
  = PayloadTooBig Span Effect Operation
  | -- | The program answers with something the boundary cannot carry, such
    -- as a function or a record.
    AnswerCannotCross Span
  deriving (Eq, Ord, Show)

renderWitError :: (Span -> String) -> WitError -> String
renderWitError position = \case
  PayloadTooBig ann (Effect effect) (Operation operation) ->
    position ann
      <> ": "
      <> operation
      <> " of "
      <> effect
      <> " cannot be an import, because only a number, a string or unit"
      <> " crosses the boundary"
  AnswerCannotCross ann ->
    position ann
      <> ": the program answers with something the boundary cannot carry."
      <> " Only a number, a bool, a string or unit can leave a component"

-- | What the exported @run@ answers with, as a WIT type.
--
-- 'Nothing' is unit, which is no result at all. A function cannot leave at
-- all, and saying so beats handing back a number that means nothing.
witAnswer :: Span -> Type -> Either WitError (Maybe String)
witAnswer ann answerType = case toSurface answerType of
  Just TUnit -> Right Nothing
  Just ty | crosses ty -> Right (Just (witType ty))
  _ -> Left (AnswerCannotCross ann)

-- | A type, as WIT writes it. A record is named, so it is named by where it
-- comes in 'recordsIn'.
witType :: Ty -> String
witType = \case
  TInt -> "s32"
  -- The ABI carries a bool as a number, but WIT has a name for it.
  TBool -> "bool"
  TString -> "string"
  TUnit -> "unit"
  TRecord fields -> recordName fields
  TVar (TyVar name) -> name
  TFun {} -> "unit"

-- | WIT names a record; we do not. So the name is its place in the list of
-- records a world uses, which is stable for one program and means nothing
-- outside it. A @type@ declaration gives it a real name instead.
recordName :: [(Label, Ty)] -> String
recordName fields =
  intercalate "-" ("rec" : [kebab name | (Label name, _) <- fields])

-- | Every record type reachable from these types, innermost first, without
-- repeats. A record has to be declared before whatever mentions it.
recordsIn :: [Ty] -> [[(Label, Ty)]]
recordsIn = foldl add []
  where
    add seen ty = case ty of
      TRecord fields ->
        let inner = foldl add seen (map snd fields)
         in if fields `elem` inner then inner else inner <> [fields]
      _ -> seen

-- | The interfaces the world imports, with the operations of each.
--
-- A host has to implement exactly these, so a test that builds one needs the
-- same list the world was written from.
witImports :: [EffectDecl] -> [Effect] -> [(Effect, [OpSig])]
witImports decls imports =
  [(edName decl, edOps decl) | decl <- decls, edName decl `elem` imports]

-- | The world for one program.
--
-- @imports@ is the entry point's effect row, so an effect the program handles
-- itself never appears.
witWorld :: Span -> Type -> [EffectDecl] -> [Effect] -> Either WitError String
witWorld ann answerType decls imports = do
  interfaces <- witInterfaces decls imports
  answer <- witAnswer ann answerType
  let answerRecords =
        concatMap renderRecord (recordsIn (maybe [] pure (toSurface answerType)))
  pure $
    interfaces
      <> unlines
        ( ["world " <> worldName <> " {"]
            <> map ("  " <>) answerRecords
            <> ["  import " <> interfaceName (edName decl) <> ";" | decl <- imported]
            <> ["  export run: func()" <> maybe "" (" -> " <>) answer <> ";", "}"]
        )
  where
    imported = [decl | decl <- decls, edName decl `elem` imports]

-- | The package and its interfaces, with no world.
--
-- A host that implements the interfaces needs exactly this, so there is one
-- of it and the two cannot drift apart.
witInterfaces :: [EffectDecl] -> [Effect] -> Either WitError String
witInterfaces decls imports = do
  interfaces <- traverse renderInterface imported
  pure (unlines (["package " <> packageName <> ";", ""] <> concat interfaces))
  where
    imported = [decl | decl <- decls, edName decl `elem` imports]

renderInterface :: EffectDecl -> Either WitError [String]
renderInterface decl = do
  functions <- traverse (renderFunction (edName decl)) (edOps decl)
  pure $
    ["interface " <> interfaceName (edName decl) <> " {"]
      <> map ("  " <>) (concatMap renderRecord (recordsIn (signatureTypes decl)))
      <> map ("  " <>) functions
      <> ["}", ""]
  where
    signatureTypes d = concat [[opParam sig, opResult sig] | sig <- edOps d]

-- | @record rec2-x-y- { x: s32, y: s32 }@
renderRecord :: [(Label, Ty)] -> [String]
renderRecord fields =
  [ "record "
      <> recordName fields
      <> " { "
      <> intercalate ", " [name <> ": " <> witType ty | (Label name, ty) <- fields]
      <> " }"
  ]

renderFunction :: Effect -> OpSig -> Either WitError String
renderFunction effect sig = do
  parameter <- boundary (opParam sig)
  result <- boundary (opResult sig)
  pure $
    functionName (opName sig)
      <> ": func("
      <> intercalate ", " ["v: " <> shown | Just shown <- [parameter]]
      <> ")"
      <> maybe "" (" -> " <>) result
      <> ";"
  where
    boundary ty
      | TUnit <- ty = Right Nothing
      | crosses ty = Right (Just (witType ty))
      | otherwise = Left (PayloadTooBig (opSpan sig) effect (opName sig))

-- | WIT names are kebab-case, so an underscore becomes a hyphen.
interfaceName :: Effect -> String
interfaceName (Effect effect) = kebab effect

functionName :: Operation -> String
functionName (Operation operation) = kebab operation

kebab :: String -> String
kebab = map (\c -> if c == '_' then '-' else c)
