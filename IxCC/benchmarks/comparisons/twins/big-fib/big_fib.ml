(* IxCC benchmark twin, OCaml + Zarith: fixture `big-fib` (rung K5).

   Ports IxCC/benchmarks/fixtures/big-fib/BigFib.lean: `bitLen`,
   `bignumDigest`, `fibPairAux`, `fastFib`, `entry` and `main`: fast
   doubling F(n) as the same fuelled recursion on n / 2 returning the pair
   (F(k), F(k + 1)), then the compact fingerprint (bit length, top 32 bits,
   value mod 10^9 + 7).

   `bitLen` (with its local `findHi` and `bsearch`) and `bignumDigest` are
   the shared fingerprint, ported as written: the bit length found by
   fuelled doubling and binary search over `v >>> k`, not Z.numbits.

   Numeric domain: every Lean Nat is a Zarith Z.t (small values are
   unboxed ints in Zarith as in Lean, large ones GMP integers), including
   fuel and counters; shift amounts become ints with Z.to_int where Zarith
   needs them. Lean's `2 * b - a` on Nat truncates at 0 and Z.sub does not,
   but 2 F(k+1) >= F(k), so it never truncates. Test n = 1000
   (694319868067), bench n = 5 * 10^6 (3471209782051256; a 3471209-bit
   F(n)).

   Deviations: none.

   Build: ocamlfind ocamlopt -O3 -package zarith -linkpkg big_fib.ml -o big_fib *)

(* Comparisons are Z.equal / Z.lt / ... (Zarith's infix comparisons live in
   Z.Compare); arithmetic uses Z's infix operators under Z.( ... ) (local names
   here avoid the names Z itself defines). *)

let modulus = Z.of_int 1000000007

let bit_len v =
  if Z.equal v Z.zero then Z.zero
  else
    let rec find_hi fuel hi =
      if Z.equal fuel Z.zero then hi
      else if Z.equal Z.(v asr to_int hi) Z.zero then hi
      else find_hi (Z.pred fuel) Z.(hi * ~$2)
    in
    let hi = find_hi (Z.of_int 32) Z.one in
    let rec bsearch fuel lo hi =
      if Z.equal fuel Z.zero then Z.succ lo
      else if Z.geq (Z.succ lo) hi then Z.succ lo
      else
        let mid = Z.((lo + hi) / ~$2) in
        if Z.equal Z.(v asr to_int mid) Z.zero then bsearch (Z.pred fuel) lo mid
        else bsearch (Z.pred fuel) mid hi
    in
    bsearch (Z.of_int 32) Z.(hi / ~$2) hi

let bignum_digest v =
  let bl = bit_len v in
  let top = if Z.gt bl (Z.of_int 32) then Z.(v asr to_int (bl - ~$32)) else v in
  let r = Z.(v mod modulus) in
  Z.((bl * modulus) + (((r * ~$31) + top) mod modulus))

let rec fib_pair_aux fuel n =
  if Z.equal fuel Z.zero then (Z.zero, Z.one)
  else if Z.equal n Z.zero then (Z.zero, Z.one)
  else
    let a, b = fib_pair_aux (Z.pred fuel) Z.(n / ~$2) in
    let c = Z.(a * ((~$2 * b) - a)) in
    let d = Z.((a * a) + (b * b)) in
    if Z.equal Z.(n mod ~$2) Z.zero then (c, d) else (d, Z.(c + d))

let fast_fib n = fst (fib_pair_aux (Z.of_int 64) n)

let entry n = bignum_digest (fast_fib n)

let usage () =
  prerr_endline "usage: big-fib N";
  exit 1

let nat_arg s =
  if s <> "" && String.for_all (fun c -> c >= '0' && c <= '9') s then Z.of_string s
  else usage ()

let () =
  match Sys.argv with
  | [| _; n |] -> print_endline (Z.to_string (entry (nat_arg n)))
  | _ -> usage ()
