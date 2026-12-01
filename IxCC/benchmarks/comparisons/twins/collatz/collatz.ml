(* IxCC benchmark twin, OCaml: fixture `collatz` (rung K1).

   Ports IxCC/benchmarks/fixtures/collatz/Collatz.lean: `Scalar.collatzGo`
   and `Scalar.collatz` (verbatim from the MT.2 scalar corpus), `entry` and
   `main`. `collatzGo` is the same tail-recursive function with fuel 1000;
   `entry`'s `for n in [1:limit]` is a [for] loop over a local ref.

   Numeric domain: OCaml int (63-bit signed). No trajectory that starts
   below 10^6 exceeds 56991483520 < 2^62, and the total step count is
   131434272 at bench size; test limit = 10^4 (849637), bench limit = 10^6.

   Deviations: none.

   Build: see ../ocaml/bench_entry.ml (K1 harness; process and entry
   profiles). *)

let rec collatz_go fuel n s =
  if fuel = 0 then s
  else if n <= 1 then s
  else collatz_go (fuel - 1) (if n mod 2 = 0 then n / 2 else (3 * n) + 1) (s + 1)

let collatz n = collatz_go 1000 n 0

let entry limit =
  let s = ref 0 in
  for n = 1 to limit - 1 do
    s := !s + collatz n
  done;
  !s

let () =
  Bench_entry.main ~name:"collatz" ~args:"LIMIT" ~arity:1 (fun a -> entry a.(0))
