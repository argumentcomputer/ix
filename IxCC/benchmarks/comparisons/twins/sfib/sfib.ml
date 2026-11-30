(* IxCC benchmark twin, OCaml: fixture `sfib` (rung K1).

   Ports IxCC/benchmarks/fixtures/sfib/Sfib.lean: `Scalar.sfibGo` and
   `Scalar.sfib` (verbatim from the MT.2 scalar corpus, after Koka's
   sfib-int.kk), `entry` and `main`. The same tail-recursive loop on
   x * x + x + 2, restarted at 1 above 10^9.

   Numeric domain: OCaml int (63-bit signed). x <= 10^9 before each step,
   so every value is below 10^18 + 10^9 + 2 < 2^62; test n = 1000 (258574),
   bench n = 10^8 (258574).

   Deviations: none.

   Build: see ../ocaml/bench_entry.ml (K1 harness; process and entry
   profiles). *)

let rec sfib_go n x =
  if n = 0 then x
  else if x > 1000000000 then sfib_go (n - 1) 1
  else sfib_go (n - 1) ((x * x) + x + 2)

let sfib n = sfib_go n 1

let () = Bench_entry.main ~name:"sfib" ~args:"N" ~arity:1 (fun a -> sfib a.(0))
