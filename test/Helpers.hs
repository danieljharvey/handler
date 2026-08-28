{-# LANGUAGE OverloadedStrings #-}

-- | Declarations the specs share. A program needs an effect declared before
-- it can perform one, so almost every test prepends some of these.
module Helpers (decls, consoleDecl) where

import Data.Text (Text)

-- | Declarations that the evaluation tests share. Keeping each effect small
-- means a handler needs one clause. See 'consoleDecl' for the group case.
decls :: Text
decls =
  "effect reader { read : unit -> int } \
  \effect writer { print : int -> unit } "

-- | An effect with more than one operation. A handler must cover both.
consoleDecl :: Text
consoleDecl =
  "effect console { print_int : int -> unit; read_int : unit -> int } "
