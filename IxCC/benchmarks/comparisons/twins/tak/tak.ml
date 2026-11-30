(* IxCC benchmark twin, OCaml: fixture `tak` (rung K1).

   Ports IxCC/benchmarks/fixtures/tak/Tak.lean: `K1.tak` (verbatim from
   IxCCTests/Fixtures/K1.lean), `entry` and `main`. Takeuchi's function with
   the explicit fuel argument; fuel and the three inner calls as in Lean.

   Numeric domain: OCaml int (63-bit signed); every value is at most
   max(x, y, z, fuel). Lean's `x - 1` on Nat truncates at 0, and so does
   [pred0], as the C twin's `pred`; test (18, 18, 12, 6) = 7, bench
   (24, 24, 16, 8) = 9.

   Deviations: none.

   Build: see ../ocaml/bench_entry.ml (K1 harness; process and entry
   profiles). *)

(* Nat subtraction of 1, truncated at zero. *)
let pred0 a = if a = 0 then 0 else a - 1

let rec tak f x y z =
  if f = 0 then z
  else
    let f = f - 1 in
    if y < x then
      tak f (tak f (pred0 x) y z) (tak f (pred0 y) z x) (tak f (pred0 z) x y)
    else z

let () =
  Bench_entry.main ~name:"tak" ~args:"FUEL X Y Z" ~arity:4 (fun a ->
      tak a.(0) a.(1) a.(2) a.(3))
