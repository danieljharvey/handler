// Times one bench as a WasmGC module, inside the compiler, with the wasmtime
// the compiler links. See Compiler.Bench.
//
// The module is the core module of a component. It imports two operations
// of the harness effect, and nothing else:
//
//   size: s32 -> s32         the size to run next, or -1 when it is done
//   report: string -> unit   a check said this: 1 or 0, then its title
//
// The module asks for a size, runs the bench at it, and asks again. This
// file chooses each size: 1, then four times the last, each one REPEATS
// times. It stops after a size whose best time reaches the target, after a
// check fails, or at the largest size an s32 holds.
//
// The time of a run is from the answer to one size to the next ask, so the
// cost of the call out and back is in it once.
//
// There is no fuel here, because counting it slows the code that is timed.
// A thread moves the engine's epoch on every millisecond instead, and each
// run has a deadline that many ticks away. A run past it traps.
//
// What happened is written to a log the caller frees:
//
//   S <size>\n                  a run began
//   R <ok> <length> <title>\n   a check, with its title's length in bytes
//   T <nanoseconds>\n           the run ended
//
// The answer is HANDLER_FINISHED, HANDLER_OUT_OF_TIME, HANDLER_TRAPPED, or
// HANDLER_FAILED with the reason in the log.
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
#include <wasm.h>
#include <wasmtime.h>

#define HANDLER_FINISHED 0
#define HANDLER_OUT_OF_TIME 1
#define HANDLER_TRAPPED 2
#define HANDLER_FAILED 3

#define REPEATS 5
#define LARGEST (1 << 28)

typedef struct {
  char *bytes;
  size_t len;
  size_t cap;
  uint64_t target_ns;
  uint64_t limit_ms;
  int32_t size;
  int runs;
  uint64_t best;
  uint64_t started;
  int failed;
} bench_log;

typedef struct {
  wasm_engine_t *engine;
  volatile int stop;
} ticker;

static uint64_t now_ns(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (uint64_t)t.tv_sec * 1000000000u + (uint64_t)t.tv_nsec;
}

static void *tick(void *arg) {
  ticker *t = arg;
  while (!t->stop) {
    usleep(1000);
    wasmtime_engine_increment_epoch(t->engine);
  }
  return NULL;
}

static void put(bench_log *log, const char *bytes, size_t len) {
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

static void say(bench_log *log, const char *text) { put(log, text, strlen(text)); }

static void say_message(bench_log *log, const char *what, wasmtime_error_t *error, wasm_trap_t *trap) {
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

// The size after this one, or -1.
static int32_t next_size(bench_log *log) {
  if (log->size == 0) return 1;
  if (log->failed) return -1;
  if (log->runs < REPEATS) return log->size;
  if (log->best >= log->target_ns || log->size >= LARGEST) return -1;
  return log->size * 4;
}

static wasm_trap_t *on_size(void *env, wasmtime_caller_t *caller, const wasmtime_val_t *args,
                            size_t nargs, wasmtime_val_t *results, size_t nresults) {
  uint64_t ended = now_ns();
  bench_log *log = env;
  char line[48];
  (void)args;
  if (nargs != 1 || nresults != 1) return wasmtime_trap_new("size takes a word and gives one", 31);
  if (log->size != 0) {
    uint64_t took = ended - log->started;
    snprintf(line, sizeof line, "T %llu\n", (unsigned long long)took);
    say(log, line);
    log->runs++;
    if (took < log->best) log->best = took;
  }
  int32_t next = next_size(log);
  if (next != log->size) {
    log->runs = 0;
    log->best = UINT64_MAX;
  }
  log->size = next;
  results[0].kind = WASMTIME_I32;
  results[0].of.i32 = next;
  if (next < 0) return NULL;
  snprintf(line, sizeof line, "S %d\n", next);
  say(log, line);
  wasmtime_context_set_epoch_deadline(wasmtime_caller_context(caller), log->limit_ms);
  log->started = now_ns();
  return NULL;
}

static wasm_trap_t *on_report(void *env, wasmtime_caller_t *caller, const wasmtime_val_t *args,
                              size_t nargs, wasmtime_val_t *results, size_t nresults) {
  bench_log *log = env;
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
  int ok = base[at] == '1';
  if (!ok) log->failed = 1;
  snprintf(head, sizeof head, "R %d %u ", ok, len - 1);
  say(log, head);
  put(log, (const char *)base + at + 1, len - 1);
  say(log, "\n");
  return NULL;
}

static wasm_functype_t *words(size_t params, size_t results) {
  wasm_valtype_vec_t ps, rs;
  wasm_valtype_t *p[2] = {NULL, NULL};
  wasm_valtype_t *r[1] = {NULL};
  for (size_t i = 0; i < params; i++) p[i] = wasm_valtype_new_i32();
  for (size_t i = 0; i < results; i++) r[i] = wasm_valtype_new_i32();
  if (params) wasm_valtype_vec_new(&ps, params, p); else wasm_valtype_vec_new_empty(&ps);
  if (results) wasm_valtype_vec_new(&rs, results, r); else wasm_valtype_vec_new_empty(&rs);
  return wasm_functype_new(&ps, &rs);
}

int handler_run_bench(const char *wat, size_t wat_len, uint64_t target_ns, uint64_t limit_ms, char **out,
                      size_t *out_len) {
  bench_log log = {NULL, 0, 0, target_ns, limit_ms, 0, 0, UINT64_MAX, 0, 0};
  int answer = HANDLER_FAILED;
  wasm_byte_vec_t binary = {0, NULL};
  wasmtime_module_t *module = NULL;
  wasmtime_linker_t *linker = NULL;
  wasmtime_store_t *store = NULL;
  wasmtime_error_t *error;
  wasm_trap_t *trap = NULL;
  ticker clock = {NULL, 0};
  pthread_t thread;
  int ticking = 0;

  wasm_config_t *config = wasm_config_new();
  wasmtime_config_wasm_gc_set(config, true);
  wasmtime_config_wasm_function_references_set(config, true);
  wasmtime_config_epoch_interruption_set(config, true);
  wasm_engine_t *engine = wasm_engine_new_with_config(config);
  clock.engine = engine;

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
  // Starting the module runs no bench, so it has the whole limit too.
  wasmtime_context_set_epoch_deadline(context, limit_ms);

  linker = wasmtime_linker_new(engine);
  wasm_functype_t *size_type = words(1, 1);
  wasm_functype_t *report_type = words(2, 0);
  const char *interface = "handler:program/harness";
  error = wasmtime_linker_define_func(linker, interface, strlen(interface), "size", 4, size_type, on_size,
                                      &log, NULL);
  if (!error)
    error = wasmtime_linker_define_func(linker, interface, strlen(interface), "report", 6, report_type,
                                        on_report, &log, NULL);
  wasm_functype_delete(size_type);
  wasm_functype_delete(report_type);
  if (error) {
    say_message(&log, "the harness does not link: ", error, NULL);
    goto done;
  }

  if (pthread_create(&thread, NULL, tick, &clock) != 0) {
    say(&log, "no thread to keep time");
    goto done;
  }
  ticking = 1;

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
    answer = wasmtime_trap_code(trap, &code) && code == WASMTIME_TRAP_CODE_INTERRUPT ? HANDLER_OUT_OF_TIME
                                                                                    : HANDLER_TRAPPED;
    goto done;
  }
  answer = HANDLER_FINISHED;

done:
  if (ticking) {
    clock.stop = 1;
    pthread_join(thread, NULL);
  }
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
