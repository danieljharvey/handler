/**
 * The grammar of the handler language, for editors.
 *
 * It follows src/Parser.hs rule for rule, so a change there belongs here
 * too. Two places are looser on purpose, because an editor reads a file
 * while it is still being written:
 *
 *   - a type declaration and an effect declaration may come in any order,
 *     where the compiler wants every type first;
 *   - a block may hold a test or a declaration, which the compiler refuses
 *     anywhere but in a file.
 *
 * `just grammar` regenerates src/parser.c from this. `just nvim` compiles
 * that and installs it.
 */

/** One or more, separated by `sep`, with a trailing one allowed. */
function sepEnd1(sep, rule) {
  return seq(rule, repeat(seq(sep, rule)), optional(sep));
}

/** One or more, separated by `sep`, with no trailing one. */
function sepBy1(sep, rule) {
  return seq(rule, repeat(seq(sep, rule)));
}

/** Any number, separated by `sep`, with a trailing one allowed. */
function sepEnd(sep, rule) {
  return optional(sepEnd1(sep, rule));
}

module.exports = grammar({
  name: 'handler',

  word: $ => $.name,

  extras: $ => [/\s/, $.comment],

  // In a class, a comma after a method's constraint may be another
  // constraint or the next method. Which one is known at the next word.
  conflicts: $ => [[$.where_clause]],

  rules: {
    // A file holds declarations and nothing else. Each one ends where the
    // next starts, so nothing separates them: a ';' only splits the
    // statements of a block. A program is a file that binds main.
    source_file: $ => seq(
      repeat($.import_declaration),
      repeat($._declaration),
    ),

    _declaration: $ => choice(
      $.binding,
      $.recursive_binding,
      $.test_declaration,
      $.property_declaration,
      $.bench_declaration,
      $.export,
      $.type_declaration,
      $.effect_declaration,
      $.class_declaration,
      $.instance_declaration,
    ),

    // @import "./list.hnd" (list, Cons, size as count)@, and with
    // @export@ in front it passes them on.
    import_declaration: $ => seq(
      optional('export'),
      'import',
      field('path', $.string),
      '(',
      sepEnd(',', $.import_item),
      ')',
    ),

    // A name and what it is called here are the same kind of name. A lower
    // case one may say which namespace it means.
    import_item: $ => choice(
      seq(
        optional(field('kind', choice('type', 'effect', 'perform', 'let'))),
        field('name', $.name),
        optional(seq('as', field('alias', $.name))),
      ),
      // A case, or a type: a type's name is capitalised, so @type Point@
      // says it means the type.
      seq(
        optional(field('kind', 'type')),
        field('name', $.constructor),
        optional(seq('as', field('alias', $.constructor))),
      ),
    ),

    comment: _ => token(choice(
      seq('--', /.*/),
      seq('{-', /([^-]|-+[^-}])*/, /-+}/),
    )),

    // -----------------------------------------------------------------
    // declarations
    // -----------------------------------------------------------------

    // A type's name starts with a capital letter, and a type variable in
    // lower case, so the spelling says which a name in a type is.
    type_declaration: $ => seq(
      'type',
      field('name', alias($.constructor, $.type_name)),
      optional($.type_parameters),
      '=',
      field('type', $._type),
    ),

    // @<a>@ after the name being declared. The same brackets a variant type
    // uses, and no ambiguity: a variant never follows a name.
    type_parameters: $ => seq(
      '<',
      sepEnd1(',', alias($.name, $.type_parameter)),
      '>',
    ),

    effect_declaration: $ => seq(
      'effect',
      field('name', alias($.name, $.effect_name)),
      optional($.type_parameters),
      '{',
      sepEnd1(',', $.operation_signature),
      '}',
    ),

    // @class Show a { show: a -> String }@. Its methods are listed the way
    // an effect's operations are, and its name is a type's.
    class_declaration: $ => seq(
      'class',
      field('name', alias($.constructor, $.type_name)),
      field('parameter', alias($.name, $.type_parameter)),
      optional($.where_clause),
      '{',
      sepEnd1(',', $.method_signature),
      '}',
    ),

    // A method may have constraints of its own: traverse's Applicative f.
    method_signature: $ => seq(
      field('name', $.name),
      ':',
      field('type', $._type),
      optional($.where_clause),
    ),

    // @instance Show Coord { show c = .. }@. Each method is written the way
    // a binding is, with a parameter at least.
    instance_declaration: $ => seq(
      'instance',
      field('class', alias($.constructor, $.type_name)),
      field('type', $._atom_type),
      optional($.where_clause),
      '{',
      sepEnd1(',', $.method),
      '}',
    ),

    method: $ => seq(
      field('name', $.name),
      repeat1(field('parameter', $.name)),
      '=',
      field('value', $._expression),
    ),

    // @where Describe a, Size b@ after a binding's signature: the
    // constraints it needs, each a class and a variable.
    where_clause: $ => seq('where', sepBy1(',', $.constraint)),

    constraint: $ => seq(
      field('class', alias($.constructor, $.type_name)),
      field('variable', alias($.name, $.type_variable)),
    ),

    operation_signature: $ => seq(
      field('name', alias($.name, $.operation_name)),
      ':',
      field('parameter', $._atom_type),
      '->',
      field('result', $._type),
    ),

    // -----------------------------------------------------------------
    // types
    // -----------------------------------------------------------------

    _type: $ => choice($.function_type, $._atom_type),

    function_type: $ => prec.right(seq($._atom_type, '->', $._type)),

    _atom_type: $ => choice(
      seq('(', $._type, ')'),
      $.record_type,
      $.variant_type,
      $.applied_type,
      alias($.constructor, $.type_name),
      alias($.name, $.type_variable),
    ),

    // @List<Int>@. A type with its arguments. The built-in types are type
    // names like any other: Int, Bool, String, Unit, Array and Option.
    // @f<a>@ is a type variable given arguments, which a class such as
    // Functor is over.
    applied_type: $ => seq(
      field('name', choice(
        alias($.constructor, $.type_name),
        alias($.name, $.type_variable),
      )),
      '<',
      sepEnd1(',', field('argument', $._type)),
      '>',
    ),


    record_type: $ => seq('{', sepEnd(',', $.field_type), '}'),

    // A field of the record a type declaration names may have a default.
    // The compiler says where one may go, so this reads one anywhere.
    field_type: $ => seq(
      field('label', alias($.name, $.label)),
      ':',
      field('type', $._type),
      optional(seq('=', field('default', $._expression))),
    ),

    variant_type: $ => seq('<', sepEnd(',', $.case_type), '>'),

    // A case that carries a unit writes its name alone, so the payload is
    // optional here the way it is in a match arm.
    case_type: $ => seq(
      field('case', $.constructor),
      optional(seq(':', field('type', $._type))),
    ),

    // -----------------------------------------------------------------
    // blocks
    // -----------------------------------------------------------------

    block: $ => seq(repeat($._item), $._expression),

    // A type, an effect, a class or an instance may come between
    // statements, the way a test may. The compiler takes one only in a
    // file, and says so anywhere else, so the grammar takes it in any block.
    _item: $ => choice(
      seq($._statement, ';'),
      $.type_declaration,
      $.effect_declaration,
      $.class_declaration,
      $.instance_declaration,
    ),

    _statement: $ => choice($.binding, $.recursive_binding, $.test_declaration, $.property_declaration, $.bench_declaration, $._expression),

    // @test "title" = body@. The compiler takes one only in a file, and says
    // so anywhere else, so the grammar takes it in any block.
    test_declaration: $ => seq(
      'test',
      field('title', $.string),
      '=',
      field('body', $._expression),
    ),

    // @property "title" a b = body@: a test that takes arguments, which the
    // harness makes up. Its parameters and signature are a binding's.
    property_declaration: $ => seq(
      'property',
      field('title', $.string),
      repeat1(field('parameter', $.name)),
      optional(seq(':', field('signature', $._type), optional($.where_clause))),
      '=',
      field('body', $._expression),
    ),

    // @bench "title" n = body@: a function of its size, which the harness
    // times. Its one parameter and its signature are a binding's.
    bench_declaration: $ => seq(
      'bench',
      field('title', $.string),
      field('parameter', $.name),
      optional(seq(':', field('signature', $._type), optional($.where_clause))),
      '=',
      field('body', $._expression),
    ),

    // A binding may say what it binds. The signature is the type of the
    // name, so the parameters it writes do not change what it says.
    // What a library gives the files that import it: a binding, a type,
    // an effect or a class, with @export@ in front.
    export: $ => seq(
      'export',
      choice(
        $.binding,
        $.recursive_binding,
        $.type_declaration,
        $.effect_declaration,
        $.class_declaration,
      ),
    ),

    binding: $ => seq(
      'let',
      field('name', $.name),
      repeat(field('parameter', $.name)),
      optional(seq(':', field('signature', $._type), optional($.where_clause))),
      '=',
      field('value', $._expression),
    ),

    // @and@ joins a group whose names are all in scope in every body.
    recursive_binding: $ => seq(
      'let',
      'rec',
      $._rec_clause,
      repeat(seq('and', $._rec_clause)),
    ),

    _rec_clause: $ => seq(
      field('name', $.name),
      repeat1(field('parameter', $.name)),
      optional(seq(':', field('signature', $._type), optional($.where_clause))),
      '=',
      field('value', $._expression),
    ),

    // -----------------------------------------------------------------
    // expressions
    // -----------------------------------------------------------------

    _expression: $ => choice(
      $.lambda,
      $.handle,
      $.match,
      $.if_expression,
      $._or,
    ),

    // || binds loosest of the operators, then &&, then a comparison. The
    // compiler turns each of these two into an if, because an operand may
    // perform and the second one must not run when the first settles the
    // answer. An editor only has to know where they bind.
    _or: $ => choice(
      $._and,
      alias($._or_operation, $.binary_expression),
    ),

    _or_operation: $ => prec.left(seq(
      field('left', $._or),
      field('operator', '||'),
      field('right', $._and),
    )),

    _and: $ => choice(
      $._comparison,
      alias($._and_operation, $.binary_expression),
    ),

    _and_operation: $ => prec.left(seq(
      field('left', $._and),
      field('operator', '&&'),
      field('right', $._comparison),
    )),

    // \s: State -> body says what the parameter is. A type with an arrow
    // goes in brackets, so the lambda's own arrow is not read as part of it.
    // A lambda of more parameters takes them all at once, \a b -> body, and
    // a typed one among them goes in brackets with its type.
    lambda: $ => seq(
      '\\',
      choice(
        seq(field('parameter', $.name), ':', field('type', $._atom_type)),
        repeat1(choice(field('parameter', $.name), $.typed_parameter)),
      ),
      '->',
      $._expression,
    ),

    typed_parameter: $ => seq(
      '(',
      field('parameter', $.name),
      ':',
      field('type', $._type),
      ')',
    ),

    // The else may be left out, and then goes with the nearest if.
    if_expression: $ => prec.right(seq(
      'if',
      field('condition', $._expression),
      'then',
      field('then', $._expression),
      optional(seq('else', field('else', $._expression))),
    )),

    // A comparison does not chain, so neither side may be one.
    _comparison: $ => choice(
      $._additive,
      alias($._comparison_operation, $.binary_expression),
    ),

    _comparison_operation: $ => seq(
      field('left', $._additive),
      field('operator', choice('==', '!=', '<=', '>=', '<', '>')),
      field('right', $._additive),
    ),

    _additive: $ => choice(
      $._multiplicative,
      alias($._additive_operation, $.binary_expression),
    ),

    _additive_operation: $ => prec.left(seq(
      field('left', $._additive),
      field('operator', choice('++', '+', '-')),
      field('right', $._multiplicative),
    )),

    _multiplicative: $ => choice(
      $._application,
      alias($._multiplicative_operation, $.binary_expression),
    ),

    _multiplicative_operation: $ => prec.left(seq(
      field('left', $._multiplicative),
      field('operator', choice('*', '/', '%')),
      field('right', $._application),
    )),

    _application: $ => choice($._atom, $.application),

    application: $ => prec.left(seq(
      field('function', $._application),
      field('argument', $._atom),
    )),

    _atom: $ => choice($.field_access, $._head),

    // The dot binds tighter than application, and takes no space in front.
    // It also binds tighter than a constructor takes its payload, so
    // @Ok r.x@ is @Ok (r.x)@, which is what atomParser does.
    field_access: $ => prec(1, seq(
      field('record', $._atom),
      token.immediate('.'),
      field('field', alias($.name, $.label)),
    )),

    _head: $ => choice(
      $.unit,
      $.parenthesized,
      $.record,
      $.array,
      $.variant,
      $.perform,
      $.string_prim,
      $.float,
      $.integer,
      $.string,
      $.character,
      $.boolean,
      $.name,
    ),

    unit: _ => seq('(', ')'),

    parenthesized: $ => seq('(', $.block, ')'),

    record: $ => seq('{', sepEnd(',', choice($.field_value, $.spread)), '}'),

    // @[1, 2, 3]@. Every value is one type, which the compiler checks.
    array: $ => seq('[', sepEnd(',', $._expression), ']'),

    // @...g@ copies the fields of g. The compiler takes one in a record, and
    // a field written replaces the one it copies.
    spread: $ => seq('...', field('record', $._expression)),

    // A label takes a ':' wherever it appears: in a type, in a value, and in
    // a pattern. '=' binds a name and does nothing else.
    field_value: $ => seq(
      field('label', alias($.name, $.label)),
      ':',
      field('value', $._expression),
    ),

    // The payload is optional, because a case that carries a unit takes no
    // argument. An editor has no declarations to read, so it takes the atom
    // after a constructor whenever there is one. The compiler leaves that
    // atom alone for a case it knows carries a unit.
    variant: $ => prec.right(seq(
      field('case', $.constructor),
      optional(field('payload', $._atom)),
    )),

    perform: $ => seq(
      'perform',
      field('operation', alias($.name, $.operation_name)),
      field('argument', $._atom),
    ),

    // @length s@, @take s n@ and @drop s n@. Each one is a keyword and its
    // atoms, the way @perform@ is, so no program can bind these names.
    string_prim: $ => choice(
      seq('not', field('argument', $._atom)),
      seq('length', field('argument', $._atom)),
      seq('take', field('argument', $._atom), field('count', $._atom)),
      seq('drop', field('argument', $._atom), field('count', $._atom)),
    ),

    // -----------------------------------------------------------------
    // match
    // -----------------------------------------------------------------

    match: $ => seq(
      'match',
      field('subject', $._expression),
      'with',
      '{',
      sepEnd1(',', $.arm),
      '}',
    ),

    arm: $ => seq(field('pattern', $._arm_pattern), '->', field('body', $.block)),

    _arm_pattern: $ => choice($.case_pattern, $._pattern),

    // A case may be in a pattern too: Add { left: Lit 0 }. A case after a
    // case name needs brackets, Neg (Lit n), so the payload is a _pattern,
    // unless its type declares it with no payload: Use None. The compiler
    // knows which those are, so this reads any case name there.
    case_pattern: $ => seq(
      field('case', $.constructor),
      optional(field('payload', choice($._pattern, alias($.constructor, $.case_pattern)))),
    ),

    // Where a case may stand without brackets: a field's pattern, and what
    // brackets hold.
    _inner_pattern: $ => choice($.case_pattern, $._pattern),

    parenthesized_pattern: $ => seq('(', $._inner_pattern, ')'),

    _literal_pattern: $ => choice($.integer, $.string, $.character, $.boolean, $.unit),

    // A literal in a pattern is a test, which is what lets several arms name
    // one case. Between them the arms for a case take every value it holds.
    _pattern: $ => choice(
      $.name,
      $.record_pattern,
      $._literal_pattern,
      $.parenthesized_pattern,
    ),

    record_pattern: $ => seq('{', sepEnd1(',', $.field_pattern), '}'),

    field_pattern: $ => seq(
      field('label', alias($.name, $.label)),
      optional(seq(':', field('pattern', $._inner_pattern))),
    ),

    // -----------------------------------------------------------------
    // handle
    // -----------------------------------------------------------------

    handle: $ => seq(
      'handle',
      field('body', $._expression),
      'with',
      field('effect', alias($.name, $.effect_name)),
      optional($.handler_state),
      '{',
      sepEnd1(',', $._clause),
      '}',
    ),

    // state(s = 0): what the handler holds, and what it holds first.
    handler_state: $ => seq(
      '(',
      field('name', $.name),
      '=',
      field('initial', $._expression),
      ')',
    ),

    _clause: $ => choice($.return_clause, $.operation_clause),

    return_clause: $ => seq(
      'return',
      field('name', $.name),
      '->',
      field('body', $.block),
    ),

    operation_clause: $ => seq(
      field('operation', alias($.name, $.operation_name)),
      field('parameter', $.name),
      field('continuation', $.name),
      '->',
      field('body', $.block),
    ),

    // -----------------------------------------------------------------
    // words
    // -----------------------------------------------------------------

    // One token under five names. A label, a type, an effect and an
    // operation are each spelled the way a name is, and the name each takes
    // here is what a highlight query asks for.
    name: _ => /[a-z_][a-zA-Z0-9_']*/,
    constructor: _ => /[A-Z][a-zA-Z0-9_']*/,

    // A minus written against the digits is a negative number, where an
    // expression starts. The compiler says where that is; the grammar only
    // colours it.
    integer: _ => /-?[0-9]+/,
    // A fraction, an exponent or both: 1.5, 1e3, 2.5E-7. Digits alone are an
    // integer; the longer match wins, so 1.5 is never 1 and then .5.
    float: _ => /-?[0-9]+(\.[0-9]+([eE][+-]?[0-9]+)?|[eE][+-]?[0-9]+)/,
    boolean: _ => choice('true', 'false'),
    // Every part is immediate, so nothing inside a string is taken as an
    // extra. Without that, whitespace is eaten and "--loud" ends at the two
    // dashes, because the comment rule takes the rest of the line.
    string: $ => seq(
      '"',
      repeat(choice($.escape, token.immediate(prec(1, /[^"\\]+/)))),
      token.immediate('"'),
    ),
    // \u{e9} names a code point; every other escape is one character.
    escape: _ => token.immediate(prec(1, /\\(u\{[0-9a-fA-F]+\}|.)/)),
    // One character in single quotes, or an escape: 'a', '\n', '\''. A
    // name may hold ' only after its first letter, so nothing else starts so.
    character: _ => token(seq("'", choice(/[^'\\\n]/, /\\[^\n]/, /\\[0-9]+/, /\\u\{[0-9a-fA-F]+\}/), "'")),
  },
});
