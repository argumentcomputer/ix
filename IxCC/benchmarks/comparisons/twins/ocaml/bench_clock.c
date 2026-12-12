/*
 * Monotonic clock for the OCaml K1 entry harness (bench_entry.ml), the same
 * clock as the C driver's now_ns (IxCC/benchmarks/runner/entry/driver.c):
 * CLOCK_MONOTONIC in nanoseconds. Untrusted measurement code.
 *
 *   external now_ns : unit -> (int [@untagged])
 *     = "ixbench_clock_now_ns_byte" "ixbench_clock_now_ns" [@@noalloc]
 *
 * The native stub returns an untagged intnat (63 bits hold about 146 years
 * of nanoseconds since boot); the bytecode stub tags it.
 */
#define CAML_NAME_SPACE
#include <stdint.h>
#include <time.h>
#include <caml/mlvalues.h>

intnat ixbench_clock_now_ns(value unit) {
  (void)unit;
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (intnat)t.tv_sec * 1000000000 + (intnat)t.tv_nsec;
}

value ixbench_clock_now_ns_byte(value unit) {
  return Val_long(ixbench_clock_now_ns(unit));
}
