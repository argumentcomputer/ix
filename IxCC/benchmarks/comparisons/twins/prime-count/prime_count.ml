(* IxCC benchmark twin, OCaml: fixture `prime-count` (rung K1).

   Ports IxCC/benchmarks/fixtures/prime-count/PrimeCount.lean:
   `Scalar.primeGo`, `Scalar.isPrime` and `Scalar.primeCount` (verbatim from
   the MT.2 scalar corpus), `entry` and `main`. Trial division as the same
   tail-recursive `primeGo` with fuel n; `primeCount`'s
   `for i in [2:n + 1]` is a [for] loop over a local ref.

   Numeric domain: OCaml int (63-bit signed); the largest value is d * d
   with d <= sqrt(n) + 1; test n = 10^4 (1229), bench n = 2 * 10^6
   (148933).

   Deviations: none.

   Build: see ../ocaml/bench_entry.ml (K1 harness; process and entry
   profiles). *)

let rec prime_go n fuel d =
  if fuel = 0 then true
  else if d * d > n then true
  else if n mod d = 0 then false
  else prime_go n (fuel - 1) (d + 1)

let is_prime n = n >= 2 && prime_go n n 2

let prime_count n =
  let c = ref 0 in
  for i = 2 to n do
    if is_prime i then c := !c + 1
  done;
  !c

let () =
  Bench_entry.main ~name:"prime-count" ~args:"N" ~arity:1 (fun a ->
      prime_count a.(0))
