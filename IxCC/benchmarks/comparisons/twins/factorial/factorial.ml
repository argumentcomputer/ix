(* IxCC benchmark twin, OCaml + Zarith: fixture `factorial` (rung K5).

   Ports IxCC/benchmarks/fixtures/factorial/Factorial.lean: `bitLen`,
   `bignumDigest`, `prodRangeAux`, `factorial`, `entry` and `main`: n!
   as the same balanced binary-splitting product tree (fuel 64, split at
   (lo + hi) / 2, leaves of one or two factors), then the compact
   fingerprint.

   `bitLen` (with its local `findHi` and `bsearch`) and `bignumDigest` are
   the shared fingerprint, ported as written: the bit length found by
   fuelled doubling and binary search over `v >>> k`, not Z.numbits.

   Numeric domain: every Lean Nat is a Zarith Z.t (small values are
   unboxed ints in Zarith as in Lean, large ones GMP integers), including
   fuel and range bounds; shift amounts become ints with Z.to_int where
   Zarith needs them. Test n = 100 (525224817896), bench n = 300000
   (5025583354547019; a 5025583-bit n!).

   Deviations: none.

   Build: ocamlfind ocamlopt -O3 -package zarith -linkpkg factorial.ml -o factorial *)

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

let rec prod_range_aux fuel lo hi =
  if Z.equal fuel Z.zero then lo
  else if Z.gt lo hi then Z.one
  else if Z.equal lo hi then lo
  else if Z.equal (Z.succ lo) hi then Z.(lo * hi)
  else
    let mid = Z.((lo + hi) / ~$2) in
    Z.(prod_range_aux (pred fuel) lo mid * prod_range_aux (pred fuel) (succ mid) hi)

let factorial n = if Z.leq n Z.one then Z.one else prod_range_aux (Z.of_int 64) Z.one n

let entry n = bignum_digest (factorial n)

let usage () =
  prerr_endline "usage: factorial N";
  exit 1

let nat_arg s =
  if s <> "" && String.for_all (fun c -> c >= '0' && c <= '9') s then Z.of_string s
  else usage ()

let () =
  match Sys.argv with
  | [| _; n |] -> print_endline (Z.to_string (entry (nat_arg n)))
  | _ -> usage ()
