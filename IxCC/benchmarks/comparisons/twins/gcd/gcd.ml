(* IxCC benchmark twin, OCaml: fixture `gcd` (rung K1).

   Ports IxCC/benchmarks/fixtures/gcd/Gcd.lean: `K1.gcd` (verbatim from
   IxCCTests/Fixtures/K1.lean), `entry` and `main`. Euclid's algorithm as
   the same tail-recursive function (`gcd b (a % b)`), not a while loop.

   Numeric domain: Int64. The bench operands are F(91) = 4660046610375530309
   and F(90), and F(91) > max_int = 2^62 - 1, so OCaml's int cannot hold
   them. Every value is below 2^63 and non-negative, so signed Int64.rem
   equals Nat's %; the harness rejects arguments >= 2^63. Test
   (1071, 462) = 21, bench = 1 (88 steps).

   Deviations: none. (Stock OCaml boxes the Int64 arguments of a recursive
   function, so each step may allocate; that is this domain's cost.)

   Build: see ../ocaml/bench_entry.ml (K1 harness; process and entry
   profiles). *)

let rec gcd a b = if Int64.equal b 0L then a else gcd b (Int64.rem a b)

let () =
  Bench_entry.main_int64 ~name:"gcd" ~args:"A B" ~arity:2 (fun a ->
      gcd a.(0) a.(1))
