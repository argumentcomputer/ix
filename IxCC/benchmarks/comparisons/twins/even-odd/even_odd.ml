(* IxCC benchmark twin, OCaml: fixture `even-odd` (rung K1).

   Ports IxCC/benchmarks/fixtures/even-odd/EvenOdd.lean: the mutual
   `Scalar.isEven` / `Scalar.isOdd` (verbatim from the MT.2 scalar corpus,
   after MLton's even-odd.sml), `entry` and `main`. The same mutual
   recursion with sibling tail calls (OCaml compiles them as jumps).

   Numeric domain: OCaml int (63-bit signed); values only decrease from n;
   test n = 100001 (0), bench n = 200000 (1).

   Deviations: none.

   Build: see ../ocaml/bench_entry.ml (K1 harness; process and entry
   profiles). *)

let rec is_even n = if n = 0 then true else is_odd (n - 1)
and is_odd n = if n = 0 then false else is_even (n - 1)

let entry n = if is_even n then 1 else 0

let () =
  Bench_entry.main ~name:"even-odd" ~args:"N" ~arity:1 (fun a -> entry a.(0))
