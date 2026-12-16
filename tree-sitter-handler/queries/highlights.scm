; Highlighting for the handler language.
;
; A later pattern wins over an earlier one, so the general case comes first
; and the special one after it.

(name) @variable
(label) @property
(constructor) @constructor
(type_name) @type
((type_name) @type.builtin
  (#match? @type.builtin "^(Int|Bool|String|Unit|Array|Option)$"))
(type_variable) @type.parameter
; A type parameter is a name that stands for a type, not a type of its own.
(type_parameter) @type.parameter
(effect_name) @module
(operation_name) @function.call

(integer) @number
(float) @number.float
(boolean) @boolean
(string) @string
(character) @character
(escape) @string.escape
(comment) @comment

[
  "test"
  "property"
  "bench"
  "import"
  "export"
  "as"
  "type"
  "class"
  "instance"
  "where"
  "effect"
  "let"
  "rec"
  "and"
] @keyword

[
  "handle"
  "perform"
  "return"
  "with"
] @keyword.exception

[
  "match"
  "if"
  "then"
  "else"
] @keyword.conditional

; length, take and drop are keywords, so no program can bind them. They read
; as the built-in functions they stand for.
[
  "not"
  "length"
  "take"
  "drop"
] @function.builtin

; The operator of a binary expression, and not the angles of a variant
; type, which are the same two characters.
(binary_expression operator: _ @operator)

[
  "="
  "->"
  "\\"
] @punctuation.special

[
  ";"
  ","
  ":"
  "."
] @punctuation.delimiter

[
  "("
  ")"
  "{"
  "}"
  "["
  "]"
] @punctuation.bracket

(variant_type ["<" ">"] @punctuation.bracket)

; A binding that names parameters is a function.
(binding
  name: (name) @function
  parameter: (name))

(recursive_binding
  name: (name) @function)

(binding parameter: (name) @variable.parameter)
(recursive_binding parameter: (name) @variable.parameter)
(lambda parameter: (name) @variable.parameter)
(typed_parameter parameter: (name) @variable.parameter)

; A handler clause binds its payload and the continuation.
(operation_clause
  operation: (operation_name) @function
  parameter: (name) @variable.parameter
  continuation: (name) @variable.parameter)

(return_clause name: (name) @variable.parameter)
(handler_state name: (name) @variable.parameter)

(operation_signature name: (operation_name) @function)
(method_signature name: (name) @function)
(method name: (name) @function)
(method parameter: (name) @variable.parameter)

; A pattern binds, it does not read.
(case_pattern payload: (name) @variable.parameter)
(field_pattern label: (label) @property)
(field_pattern pattern: (name) @variable.parameter)
