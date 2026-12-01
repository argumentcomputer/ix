(* IxCC benchmark twin, OCaml: fixture `fib` (rung K1).

   Ports IxCC/benchmarks/fixtures/fib/Fib.lean: `K1.fib` (verbatim from
   IxCCTests/Fixtures/K1.lean), `entry` and `main`. The same doubly
   recursive definition: no memoisation, no accumulator.

   Numeric domain: OCaml int (63-bit signed). Every intermediate value is a
   Fibonacci number F(k) with k <= n, exact for n <= 90 (F(91) > max_int);
   test n = 25 (F = 75025), bench n = 40 (F = 102334155).

   Deviations: none.

   Build: see ../ocaml/bench_entry.ml (K1 harness; process and entry
   profiles). *)

let rec fib n =
  match n with
  | 0 -> 0
  | 1 -> 1
  | n -> fib (n - 2) + fib (n - 1)

let () = Bench_entry.main ~name:"fib" ~args:"N" ~arity:1 (fun a -> fib a.(0))
