(* IxCC benchmark twin, OCaml: fixture `ackermann` (rung K1).

   Ports IxCC/benchmarks/fixtures/ackermann/Ackermann.lean: `K1.ack`
   (verbatim from IxCCTests/Fixtures/K1.lean), `entry` and `main`. The same
   three equations; the outer call in the last one is a tail call, the inner
   one is not, as in Lean.

   Numeric domain: OCaml int (63-bit signed). Every value is at most
   A(m, n) = 2^(n+3) - 3 for m = 3; test (3, 6) = 509, bench (3, 10) = 8189.
   The recursion depth is about A(3, n) frames (some 8 * 10^3 at bench
   size), well inside OCaml 5's default stack limit.

   Deviations: none.

   Build: see ../ocaml/bench_entry.ml (K1 harness; process and entry
   profiles). *)

let rec ack m n =
  if m = 0 then n + 1
  else if n = 0 then ack (m - 1) 1
  else ack (m - 1) (ack m (n - 1))

let () =
  Bench_entry.main ~name:"ackermann" ~args:"M N" ~arity:2 (fun a ->
      ack a.(0) a.(1))
