{-# LANGUAGE OverloadedStrings #-}

-- | Every error in a file, the way an editor gets them. See
-- "Compiler.Diagnose".
module DiagnoseSpec (diagnoseTests) where

import Compiler.Diagnose (Analysis (..), Diagnostic (..), analyse, definitionAt, diagnose, hoverAt, typeAt)
import Compiler.Load (relabel)
import Compiler.Typecheck (emptyTypeCache)
import Compiler.Types (renderPositionIn)
import Data.List (isInfixOf)
import Data.Map qualified as M
import Data.Text (Text)
import Data.Text qualified as T
import Test.Tasty
import Test.Tasty.HUnit

diagnoseTests :: TestTree
diagnoseTests =
  testGroup
    "Every error in a file"
    [ testCase "a message names the entry file by its path, and nothing else" $ do
        let message = "[error]: x\n     ╭──▶ input@2:5-2:6\ninput:3:4: warning: y\nthe input:3 is fine\n"
        assertEqual
          "both forms"
          "[error]: x\n     ╭──▶ lib/app.hnd@2:5-2:6\nlib/app.hnd:3:4: warning: y\nthe input:3 is fine\n"
          (relabel "lib/app.hnd" message),
      testCase "three syntax errors are three errors" $ do
        let found = places threeBroken
        assertEqual "where" ["input.hnd:1:21", "input.hnd:5:20", "input.hnd:7:16"] (map fst found),
      testCase "a skipped binding's uses say nothing" $ do
        let found = places threeBroken
        assertBool "no use of a skipped name is reported" (not (any (("not in scope" `isInfixOf`) . snd) found)),
      testCase "every unit's type error, not only the first" $ do
        let found = places typeErrors
        assertEqual "where" ["input.hnd:1:17", "input.hnd:3:18", "input.hnd:7:42"] (map fst found),
      testCase "a use of a unit that failed says nothing" $ do
        let found = places typeErrors
        assertEqual "three, and none for uses_wrong" 3 (length found),
      testCase "a file with nothing wrong has nothing to say" $
        assertEqual "none" [] (places "let double x = x * 2\nlet main = double 4\n"),
      testCase "the type of what is under the cursor" $ do
        let at prefix = typeIn hovered (fst (T.breakOn prefix hovered) <> prefix)
        assertEqual "a binding's name, with no effect row" (Just "double: Int -> Int") (at "let dou")
        assertEqual "a use of a parameter" (Just "Int") (at "let double x = x")
        assertEqual "a string" (Just "String") (at "let greet name = \"hel")
        assertEqual "a generic binding" (Just "first: a -> b -> a") (at "let fir")
        assertEqual "a perform, not the lambda round it" (Just "Unit") (at "let say s = perf")
        assertEqual "an effect it performs is kept" (Just "say: String -{console}-> Unit") (at "let sa"),
      testCase "a type declaration, and a parameter in the head of a binding" $ do
        let source =
              "type Colour = < Red, Green >\n\n"
                <> "let name c = match c with { Red -> \"red\", Green -> \"green\" }\n\n"
                <> "let rec count n acc = if n == 0 then acc else count (n - 1) (acc + 1)\n\n"
                <> "let main = 0\n"
            at prefix = typeIn source (fst (T.breakOn prefix source) <> prefix)
        assertEqual "the type's name" (Just "type Colour = < Red, Green >") (at "type C")
        assertEqual "the binding's name" (Just "name: Colour -> String") (at "let na")
        assertEqual "its parameter" (Just "Colour") (at "let name c")
        assertEqual "a recursive binding's second parameter" (Just "Int") (at "let rec count n ac")
        assertEqual "its first" (Just "Int") (at "let rec count n"),
      testCase "a case in an arm, and a type's name in a signature or a declaration" $ do
        let source =
              "type Colour = < Red, Green >\n\n"
                <> "type Box = < Full: Int, Empty >\n\n"
                <> "type Wrap<a> = < Wrap: a >\n\n"
                <> "type Pair = { left: Colour, right: Colour }\n\n"
                <> "let name c: Colour -> String = match c with { Red -> \"red\", Green -> \"green\" }\n\n"
                <> "let full = Full 3\n\n"
                <> "let main = 0\n"
            at prefix = typeIn source (fst (T.breakOn prefix source) <> prefix)
        assertEqual "a case in an arm" (Just "Red: Colour") (at "{ Re")
        assertEqual "a case with a payload" (Just "Full: Int -> Box") (at "= Fu")
        assertEqual "a generic case" (Just "Wrap: a -> Wrap<a>") (at "< Wra")
        assertEqual "a type in a signature" (Just "type Colour = < Red, Green >") (at "c: Colo")
        assertEqual "a type inside another declaration" (Just "type Colour = < Red, Green >") (at "left: Colo")
        assertEqual "the declared name itself" (Just "type Pair = { left: Colour, right: Colour }") (at "type Pa"),
      testCase "a binding with a constraint, and a use of it" $ do
        let source =
              "class Describe a { describe: a -> String }\n\n"
                <> "instance Describe Bool { describe b = \"yes\" }\n\n"
                <> "let say x = describe x\n\n"
                <> "let twice b = say b ++ say b\n\n"
                <> "let main = say true\n"
            at prefix = typeIn source (fst (T.breakOn prefix source) <> prefix)
        assertEqual "the binding's name says what it needs" (Just "say: a -> String where Describe a") (at "let sa")
        assertEqual "a use, with no dictionary in sight" (Just "Bool -> String") (at "main = sa")
        assertEqual "a method, with none either" (Just "a -> String") (at "= describ"),
      testCase "an import's path goes to the file, and a name to where it is declared" $ do
        let entry =
              "import \"./rooms/office.hnd\" (office_room, type Thing, Desk, writer, shout)\n"
                <> "import \"./nowhere.hnd\" (gone)\n"
                <> "let main = office_room\n"
            office =
              "export import \"../engine.hnd\" (type Thing)\n\n"
                <> "export type Furniture = < Desk, Chair >\n\n"
                <> "export effect writer { shout: String -> Unit }\n\n"
                <> "export let office_room = 1\n"
            engine = "export type Thing = { id: Int }\n"
            files = M.fromList [("main.hnd", entry), ("rooms/office.hnd", office), ("engine.hnd", engine)]
            at prefix = definitionAt files "main.hnd" (T.length (fst (T.breakOn prefix entry)) + 1)
            start text prefix = T.length (fst (T.breakOn prefix text))
        assertEqual "the path" (Just ("rooms/office.hnd", 0)) (at "rooms/office")
        assertEqual "a binding" (Just ("rooms/office.hnd", start office "let office_room")) (at "office_room,")
        assertEqual "a case, at its type" (Just ("rooms/office.hnd", start office "type Furniture")) (at "Desk")
        assertEqual "an effect" (Just ("rooms/office.hnd", start office "effect writer")) (at "writer")
        assertEqual "an operation" (Just ("rooms/office.hnd", start office "shout:")) (at "shout)")
        assertEqual "a type the file passes on goes to its start" (Just ("rooms/office.hnd", 0)) (at "Thing")
        assertEqual "the path from there" (Just ("engine.hnd", 0)) (definitionAt files "rooms/office.hnd" 17)
        assertEqual "a file that is not there" Nothing (at "nowhere")
        assertEqual "a use of an imported binding goes to it" (Just ("rooms/office.hnd", start office "let office_room")) (at "office_room\n")
        assertEqual "not on a name" Nothing (definitionAt files "main.hnd" (T.length entry)),
      testCase "a name the code uses goes to where it is bound" $ do
        let source =
              "let double x = x + x\n\n"
                <> "let rec count n = if n == 0 then 0 else count (n - 1)\n\n"
                <> "let pick o = match o with { Some v -> v, None -> 0 }\n\n"
                <> "let shadow = \\double -> double 1\n\n"
                <> "class Describe a { describe: a -> String }\n\n"
                <> "instance Describe Bool { describe b = \"yes\" }\n\n"
                <> "let say y = describe y\n\n"
                <> "let main = double (count 3)\n"
            files = M.fromList [("main.hnd", source)]
            at prefix = snd <$> definitionAt files "main.hnd" (T.length (fst (T.breakOn prefix source)) + 1)
            start prefix = Just (T.length (fst (T.breakOn prefix source)))
        assertEqual "a top-level function" (start "double x") (at "double (count")
        assertEqual "a recursive one" (start "count n") (at "count 3")
        assertEqual "inside itself" (start "count n") (at "count (n")
        assertEqual "a parameter" (start "x = x") (at "x + x")
        assertEqual "an arm's binder" (start "v -> v") (at "v, None")
        assertEqual "a lambda's parameter shadows" (start "double -> double") (at "double 1")
        assertEqual "a class method" (start "describe: a") (at "describe y")
        assertEqual "not in scope" Nothing (at "String }"),
      testCase "a name a handler or a lambda binds goes to where it is bound" $ do
        let source =
              "effect tasks<s> { fork: { label: String, task: Unit -> s -> s } -> Unit }\n\n"
                <> "let twice = \\f: (Int -> Int) -> \\n -> f (f n)\n\n"
                <> "let run start: Int -> Int =\n"
                <> "  handle twice (\\m -> m) start with tasks {\n"
                <> "    return x -> x,\n"
                <> "    fork job k -> job.task () (k ())\n"
                <> "  }\n\n"
                <> "let main = run 1\n"
            files = M.fromList [("main.hnd", source)]
            at prefix = snd <$> definitionAt files "main.hnd" (T.length (fst (T.breakOn prefix source)) + 1)
            start prefix = Just (T.length (fst (T.breakOn prefix source)))
        assertEqual "a lambda's parameter" (start "f: (") (at "f (f")
        assertEqual "a nested one" (start "n -> f") (at "n)\n")
        assertEqual "a parameter in the head" (start "start: Int") (at "start with")
        assertEqual "what return binds" (start "x -> x") (at "x,\n")
        assertEqual "what a clause binds" (start "job k") (at "job.task")
        assertEqual "its continuation" (start "k ->") (at "k ())"),
      testCase "hover on a type, a case or a field shows its declaration and its docs, from another file" $ do
        let engine =
              T.unlines
                [ "-- What the player does.",
                  "export type Verb =",
                  "  -- Look at it.",
                  "  < Look",
                  "  , Use: Int",
                  "  >",
                  "",
                  "-- A thing in the story.",
                  "export type Thing =",
                  "  -- Its id.",
                  "  { id: Int",
                  "  , look: String = \"\"",
                  "  }",
                  "",
                  "let nothing = 0"
                ]
            office =
              T.unlines
                [ "import \"../engine.hnd\" (Verb, Look, Use, Thing)",
                  "",
                  "let desk = Thing { id: 1, look: \"A desk.\" }",
                  "",
                  "let seen = desk.look",
                  "",
                  "let more = { ...desk, look: \"x\" }",
                  "",
                  "let verb v = match v with { Look -> 1, Use n -> n }",
                  "",
                  "let main = desk.id"
                ]
            files = M.fromList [("engine.hnd", engine), ("rooms/office.hnd", office)]
            analysis = fst (analyse emptyTypeCache files "rooms/office.hnd")
            at prefix = hoverAt analysis (T.length (fst (T.breakOn prefix office)) + 1)
            thing = "A thing in the story.\n\n```\ntype Thing =\n  -- Its id.\n  { id: Int\n  , look: String = \"\"\n  }\n```"
            verb = "```\ntype Verb =\n  -- Look at it.\n  < Look\n  , Use: Int\n  >\n```"
            look = "```\nThing { look: String = \"\" }\n```"
        assertEqual "the type, where a record is built" (Just thing) (at "Thing {")
        assertEqual "the type, in the import list" (Just thing) (at "Thing)")
        assertEqual "a field with a doc" (Just "Its id.\n\n```\nThing { id: Int }\n```") (at "id: 1")
        assertEqual "a field with a default" (Just look) (at "look: \"A")
        assertEqual "a field read" (Just look) (at "look\n")
        assertEqual "a field a spread sets" (Just look) (at "look: \"x")
        assertEqual "a case with a doc" (Just ("Look at it.\n\n```\nLook: Verb\n```\n\n" <> verb)) (at "Look ->")
        assertEqual "a case with none" (Just ("```\nUse: Int -> Verb\n```\n\n" <> verb)) (at "Use n")
        assertEqual "the variant, with its doc" (Just ("What the player does.\n\n" <> verb)) (at "Verb,")
        assertEqual "anything else, its type" (Just "```\nseen: String\n```") (at "seen"),
      testCase "a type next to an error, and none for what did not check" $ do
        let at = typeIn ("let broken = 1 + true\n" <> "let fine = 2\n" <> "let main = 0\n")
        assertEqual "the binding that checked" (Just "fine: Int") (at "let broken = 1 + true\nlet fi")
        assertEqual "the one that did not" Nothing (at "let bro"),
      testCase "a binding nothing reads is a warning, at its name" $ do
        let source =
              T.unlines
                [ "effect console { print: String -> Unit }",
                  "let helper x = x + 1",
                  "let used y = (",
                  "  let tmp = y * 2;",
                  "  let _quiet = 3;",
                  "  let rec go n = if n == 0 then 0 else go (n - 1)",
                  "  and stop n = n;",
                  "  y + go 3",
                  ")",
                  "let rec self n = if n == 0 then 0 else self (n - 1)",
                  "let tested = 1",
                  "test \"t\" = tested == 1",
                  "let main = (perform print \"x\"; used 1)"
                ]
        assertEqual
          "where, and nothing for _quiet, what a test reads, or a statement"
          [ ("input.hnd:2:5", "helper is bound and never used. Call it _helper if that is on purpose"),
            ("input.hnd:4:7", "tmp is bound and never used. Call it _tmp if that is on purpose"),
            ("input.hnd:7:7", "stop is bound and never used. Call it _stop if that is on purpose"),
            ("input.hnd:10:9", "self is bound and never used. Call it _self if that is on purpose")
          ]
          (warningsIn (M.singleton "input.hnd" source) "input.hnd")
        assertEqual "a warning is not an error" [] (places source),
      testCase "a library's exported bindings are what it gives, but a private or a local one is not" $ do
        let library = "export let given x = (let spare = 1; x)\nlet hidden = 2\nlet tested = 3\ntest \"t\" = tested == 3\n"
        assertEqual
          "the local one and the private one"
          ["input.hnd:1:27", "input.hnd:2:5"]
          (map fst (warningsIn (M.singleton "input.hnd" library) "input.hnd")),
      testCase "an import item that brings nothing the file names is a warning" $ do
        let lib =
              T.unlines
                [ "export type Shape = < Circle: Int, Square: Int >",
                  "export effect log { say: String -> Unit }",
                  "export class Describe a { describe: a -> String }",
                  "export let area s = match s with { Circle r -> r * r, Square w -> w * w }",
                  "export let spare = 5"
                ]
            main' =
              T.unlines
                [ "import \"./lib.hnd\" (type Shape, Circle, Square, area, effect log, Describe, spare as other)",
                  "let say_it s = perform say s",
                  "let size: Shape -> Int = area",
                  "let main = (say_it \"x\"; size (Circle 2))"
                ]
            files = M.fromList [("lib.hnd", lib), ("main.hnd", main')]
        assertEqual
          "Square, Describe and other, and log is used by its operation"
          [ ("main.hnd:1:41", "Square is imported and never used"),
            ("main.hnd:1:67", "Describe is imported and never used"),
            ("main.hnd:1:77", "other is imported and never used")
          ]
          (warningsIn files "main.hnd"),
      testCase "a type nothing names is a warning, and one a case, a signature or a test names is not" $ do
        let source =
              T.unlines
                [ "export type Shape = < Circle: Int, Square: Int >",
                  "type Hidden = < H >",
                  "type Self = < Node: Self, End >",
                  "type Uses = { s: Shape }",
                  "type ForTest = < T >",
                  "type Alias = Int",
                  "export let make: Alias -> Hidden = \\x -> H",
                  "test \"t\" = (let _x = T; true)"
                ]
        assertEqual
          "Self names only itself, and nothing names Uses"
          [ ("input.hnd:3:6", "the type Self is declared and never used"),
            ("input.hnd:4:6", "the type Uses is declared and never used")
          ]
          (warningsIn (M.singleton "input.hnd" source) "input.hnd"),
      testCase "no warning while a syntax error skips a statement" $
        assertEqual "none" [] (warningsIn (M.singleton "input.hnd" threeBroken) "input.hnd")
    ]

-- | Each warning as the CLI's --check writes its place, with its message.
warningsIn :: M.Map FilePath Text -> FilePath -> [(String, String)]
warningsIn files path =
  [ (renderPositionIn path (files M.! path) at, message)
  | Diagnostic at message <- analysisWarnings (fst (analyse emptyTypeCache files path))
  ]

-- | The type at the end of a prefix of the source: the cursor goes where
-- the prefix stops.
typeIn :: Text -> Text -> Maybe String
typeIn source prefix =
  typeAt (fst (analyse emptyTypeCache (M.singleton "input.hnd" source) "input.hnd")) (T.length prefix)

hovered :: Text
hovered =
  "effect console { print: String -> Unit }\n"
    <> "let double x = x * 2\n"
    <> "let greet name = \"hello \" ++ name\n"
    <> "let first a b = a\n"
    <> "let say s = perform print s\n"
    <> "let main = 0\n"

-- | Each error as the CLI's --check writes its place, with its message.
places :: Text -> [(String, String)]
places source =
  [ (renderPositionIn "input.hnd" source at, message)
  | Diagnostic at message <- fst (diagnose emptyTypeCache (M.singleton "input.hnd" source) "input.hnd")
  ]

-- | A ; after a declaration, an operator with nothing after it, and a let
-- with no =. Each of the three bindings after them uses one that was
-- skipped.
threeBroken :: Text
threeBroken =
  "let double x = x * 2;\n"
    <> "\n"
    <> "let triple x = x * 3\n"
    <> "\n"
    <> "let broken y = (y +;\n"
    <> "\n"
    <> "let missing z z;\n"
    <> "\n"
    <> "let a = double 1\n"
    <> "let b = broken 2\n"
    <> "let c = missing 3\n"
    <> "let main = triple 1\n"

-- | Three bindings of the wrong type, and one that uses the first of them.
typeErrors :: Text
typeErrors =
  "let wrong = 1 + true\n"
    <> "\n"
    <> "let also_wrong = \"a\" + 1\n"
    <> "\n"
    <> "let uses_wrong = wrong + 1\n"
    <> "\n"
    <> "test \"a check of an int\" = perform check { title: \"t\", ok: 1 }\n"
    <> "let main = 0\n"
