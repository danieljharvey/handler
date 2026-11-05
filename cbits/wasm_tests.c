// Runs a file's tests as one WasmGC module, inside the compiler, with the
// wasmtime the compiler links. See Compiler.Test.Wasm.
//
// The module is the core module of a component, so its imports are the
// canonical ABI's flattened words. It imports two operations of the
// harness effect, and nothing else:
//
//   start: s32 -> unit       a test begins
//   report: string -> unit   a check said this: 1 or 0, then its title
//
// start also gives the store a fresh budget of fuel, so each test has its
// own, the way each has its own step budget on the reference machine.
//
// What happened is written to a log the caller frees:
//
//   S <test>\n                  a test began
//   R <ok> <length> <title>\n   a check, with its title's length in bytes
//
// The answer says how the run ended: HANDLER_FINISHED, HANDLER_OUT_OF_FUEL
// or HANDLER_TRAPPED, or HANDLER_FAILED with the reason in the log.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <wasm.h>
#include <wasmtime.h>

#define HANDLER_FINISHED 0
#define HANDLER_OUT_OF_FUEL 1
#define HANDLER_TRAPPED 2
#define HANDLER_FAILED 3

typedef struct {
  char *bytes;
  size_t len;
  size_t cap;
  uint64_t fuel;
} handler_log;

static void put(handler_log *log, const char *bytes, size_t len) {
  if (log->len + len + 1 > log->cap) {
    size_t cap = log->cap ? log->cap : 4096;
    while (log->len + len + 1 > cap) cap *= 2;
    char *grown = realloc(log->bytes, cap);
    if (!grown) return;
    log->bytes = grown;
    log->cap = cap;
  }
  memcpy(log->bytes + log->len, bytes, len);
  log->len += len;
  log->bytes[log->len] = 0;
}

static void say(handler_log *log, const char *text) { put(log, text, strlen(text)); }

static void say_message(handler_log *log, const char *what, wasmtime_error_t *error, wasm_trap_t *trap) {
  wasm_byte_vec_t message;
  say(log, what);
  if (error) {
    wasmtime_error_message(error, &message);
    wasmtime_error_delete(error);
  } else {
    wasm_trap_message(trap, &message);
  }
  put(log, message.data, message.size);
  wasm_byte_vec_delete(&message);
}

static wasm_trap_t *on_start(void *env, wasmtime_caller_t *caller, const wasmtime_val_t *args,
                             size_t nargs, wasmtime_val_t *results, size_t nresults) {
  handler_log *log = env;
  char line[32];
  (void)results;
  (void)nresults;
  if (nargs != 1) return wasmtime_trap_new("start takes one word", 20);
  snprintf(line, sizeof line, "S %d\n", args[0].of.i32);
  say(log, line);
  wasmtime_error_t *error = wasmtime_context_set_fuel(wasmtime_caller_context(caller), log->fuel);
  if (error) {
    wasmtime_error_delete(error);
    return wasmtime_trap_new("no fuel", 7);
  }
  return NULL;
}

static wasm_trap_t *on_report(void *env, wasmtime_caller_t *caller, const wasmtime_val_t *args,
                              size_t nargs, wasmtime_val_t *results, size_t nresults) {
  handler_log *log = env;
  wasmtime_extern_t memory;
  char head[48];
  (void)results;
  (void)nresults;
  if (nargs != 2) return wasmtime_trap_new("report takes two words", 22);
  if (!wasmtime_caller_export_get(caller, "memory", 6, &memory) || memory.kind != WASMTIME_EXTERN_MEMORY)
    return wasmtime_trap_new("no memory", 9);
  wasmtime_context_t *context = wasmtime_caller_context(caller);
  uint8_t *base = wasmtime_memory_data(context, &memory.of.memory);
  size_t size = wasmtime_memory_data_size(context, &memory.of.memory);
  uint32_t at = (uint32_t)args[0].of.i32;
  uint32_t len = (uint32_t)args[1].of.i32;
  if (len < 1 || (size_t)at + len > size) return wasmtime_trap_new("a report outside memory", 23);
  snprintf(head, sizeof head, "R %d %u ", base[at] == '1' ? 1 : 0, len - 1);
  say(log, head);
  put(log, (const char *)base + at + 1, len - 1);
  say(log, "\n");
  return NULL;
}

int handler_run_tests(const char *wat, size_t wat_len, uint64_t fuel, char **out, size_t *out_len) {
  handler_log log = {NULL, 0, 0, fuel};
  int answer = HANDLER_FAILED;
  wasm_byte_vec_t binary = {0, NULL};
  wasmtime_module_t *module = NULL;
  wasmtime_linker_t *linker = NULL;
  wasmtime_store_t *store = NULL;
  wasmtime_error_t *error;
  wasm_trap_t *trap = NULL;

  wasm_config_t *config = wasm_config_new();
  wasmtime_config_wasm_gc_set(config, true);
  wasmtime_config_wasm_function_references_set(config, true);
  wasmtime_config_consume_fuel_set(config, true);
  wasm_engine_t *engine = wasm_engine_new_with_config(config);

  error = wasmtime_wat2wasm(wat, wat_len, &binary);
  if (error) {
    say_message(&log, "the module does not assemble: ", error, NULL);
    goto done;
  }
  error = wasmtime_module_new(engine, (const uint8_t *)binary.data, binary.size, &module);
  if (error) {
    say_message(&log, "the module does not compile: ", error, NULL);
    goto done;
  }

  store = wasmtime_store_new(engine, NULL, NULL);
  wasmtime_context_t *context = wasmtime_store_context(store);
  error = wasmtime_context_set_fuel(context, fuel);
  if (error) {
    say_message(&log, "no fuel: ", error, NULL);
    goto done;
  }

  linker = wasmtime_linker_new(engine);
  wasm_valtype_t *one[1] = {wasm_valtype_new_i32()};
  wasm_valtype_vec_t start_params;
  wasm_valtype_vec_new(&start_params, 1, one);
  wasm_valtype_vec_t none;
  wasm_valtype_vec_new_empty(&none);
  wasm_functype_t *start_type = wasm_functype_new(&start_params, &none);
  wasm_valtype_t *two[2] = {wasm_valtype_new_i32(), wasm_valtype_new_i32()};
  wasm_valtype_vec_t report_params;
  wasm_valtype_vec_new(&report_params, 2, two);
  wasm_valtype_vec_t none2;
  wasm_valtype_vec_new_empty(&none2);
  wasm_functype_t *report_type = wasm_functype_new(&report_params, &none2);
  const char *interface = "handler:program/harness";
  error = wasmtime_linker_define_func(linker, interface, strlen(interface), "start", 5, start_type,
                                      on_start, &log, NULL);
  if (!error)
    error = wasmtime_linker_define_func(linker, interface, strlen(interface), "report", 6, report_type,
                                        on_report, &log, NULL);
  wasm_functype_delete(start_type);
  wasm_functype_delete(report_type);
  if (error) {
    say_message(&log, "the harness does not link: ", error, NULL);
    goto done;
  }

  wasmtime_instance_t instance;
  error = wasmtime_linker_instantiate(linker, context, module, &instance, &trap);
  if (error || trap) {
    say_message(&log, "the module does not start: ", error, trap);
    goto done;
  }

  wasmtime_extern_t run;
  if (!wasmtime_instance_export_get(context, &instance, "run", 3, &run) || run.kind != WASMTIME_EXTERN_FUNC) {
    say(&log, "the module has no run");
    goto done;
  }
  wasmtime_val_t result;
  error = wasmtime_func_call(context, &run.of.func, NULL, 0, &result, 1, &trap);
  if (error) {
    say_message(&log, "the run failed: ", error, NULL);
    goto done;
  }
  if (trap) {
    wasmtime_trap_code_t code;
    answer = wasmtime_trap_code(trap, &code) && code == WASMTIME_TRAP_CODE_OUT_OF_FUEL ? HANDLER_OUT_OF_FUEL
                                                                                       : HANDLER_TRAPPED;
    goto done;
  }
  answer = HANDLER_FINISHED;

done:
  if (trap) wasm_trap_delete(trap);
  if (linker) wasmtime_linker_delete(linker);
  if (store) wasmtime_store_delete(store);
  if (module) wasmtime_module_delete(module);
  wasm_byte_vec_delete(&binary);
  wasm_engine_delete(engine);
  *out = log.bytes;
  *out_len = log.len;
  return answer;
}

void handler_free_log(char *log) { free(log); }
