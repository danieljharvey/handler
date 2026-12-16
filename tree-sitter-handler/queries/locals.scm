; Scopes and names, for `:h treesitter-highlight` and the textobjects that
; ask where a name comes from.

(source_file) @local.scope
(parenthesized) @local.scope
(lambda) @local.scope
(arm) @local.scope
(operation_clause) @local.scope
(return_clause) @local.scope
(property_declaration) @local.scope
(bench_declaration) @local.scope

(binding name: (name) @local.definition.var)
(binding parameter: (name) @local.definition.parameter)
(recursive_binding name: (name) @local.definition.function)
(recursive_binding parameter: (name) @local.definition.parameter)
(lambda parameter: (name) @local.definition.parameter)
(typed_parameter parameter: (name) @local.definition.parameter)
(property_declaration parameter: (name) @local.definition.parameter)
(bench_declaration parameter: (name) @local.definition.parameter)
(case_pattern payload: (name) @local.definition.var)
(field_pattern pattern: (name) @local.definition.var)
(operation_clause parameter: (name) @local.definition.parameter)
(operation_clause continuation: (name) @local.definition.parameter)
(return_clause name: (name) @local.definition.parameter)
; What a handler holds is in scope in all of its clauses, so the handle is
; the scope it belongs to.
(handle) @local.scope
(handler_state name: (name) @local.definition.parameter)

(name) @local.reference
