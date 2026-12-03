(* IxCC benchmark twin, OCaml: fixture `sum-loop` (rung K1).

   Ports IxCC/benchmarks/fixtures/sum-loop/SumLoop.lean: `K1.sumLoop`
   (verbatim from IxCCTests/Fixtures/K1.lean), `entry` and `main`. Lean's
   `for i in [0:n] do s := s + i` over a mutable local is an OCaml [for]
   loop over a local ref; no closed form.

   Numeric domain: OCaml int (63-bit signed). The sum n (n - 1) / 2 is the
   largest value, exact for n <= 3 * 10^9; test n = 10^6 (499999500000),
   bench n = 10^8 (4999999950000000).

   Deviations: none.

   Build: see ../ocaml/bench_entry.ml (K1 harness; process and entry
   profiles). *)

let sum_loop n =
  let s = ref 0 in
  for i = 0 to n - 1 do
    s := !s + i
  done;
  !s

let () =
  Bench_entry.main ~name:"sum-loop" ~args:"N" ~arity:1 (fun a -> sum_loop a.(0))
