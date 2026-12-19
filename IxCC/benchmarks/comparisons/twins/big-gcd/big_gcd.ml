(* IxCC benchmark twin, OCaml + Zarith: fixture `big-gcd` (rung K5).

   Ports IxCC/benchmarks/fixtures/big-gcd/BigGcd.lean: `bitLen`,
   `bignumDigest`, `lcg`, `mkLimb`, `mkBigAux`, `mkBig`, `gcdLoop`,
   `runBigGcd`, `entry` and `main`: REPS data-dependent `Nat.gcd` calls
   (Z.gcd) on dense operands sharing a (LIMBS / 4)-limb factor g, each step
   adding multiples of g derived from the last gcd, then the compact
   fingerprint of the accumulated gcds.

   `bitLen` (with its local `findHi` and `bsearch`) and `bignumDigest` are
   the shared fingerprint, ported as written: the bit length found by
   fuelled doubling and binary search over `v >>> k`, not Z.numbits.
   `lcg`, `mkLimb`, `mkBigAux` and `mkBig` build the dense operands
   exactly as Lean does (binary split on the limb count, fuel 64).

   Numeric domain: every Lean Nat is a Zarith Z.t (small values are
   unboxed ints in Zarith as in Lean, large ones GMP integers), including
   fuel and counts; shift amounts become ints with Z.to_int where Zarith
   needs them. Test (32, 5) (513815583491), bench (512, 100)
   (8197890549754).

   Deviations: none.

   Build: ocamlfind ocamlopt -O3 -package zarith -linkpkg big_gcd.ml -o big_gcd *)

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

let lcg s = Z.(((s * ~$1103515245) + ~$12345) mod ~$2147483648)

let mk_limb seed =
  let s1 = lcg Z.(seed mod ~$2147483648) in
  let s2 = lcg s1 in
  let hi31 = Z.((s1 mod ~$1073741824) + ~$1073741824) in
  let lo31 = Z.(s2 lor one) in
  Z.((hi31 * ~$2147483648) + lo31)

let rec mk_big_aux fuel seed limbs =
  if Z.equal fuel Z.zero then mk_limb seed
  else if Z.leq limbs Z.one then mk_limb seed
  else
    let half = Z.(limbs / ~$2) in
    let lo = mk_big_aux (Z.pred fuel) seed half in
    let hi =
      mk_big_aux (Z.pred fuel)
        Z.((seed + (half * ~$2654435761)) mod ~$2147483648)
        Z.(limbs - half)
    in
    Z.((hi lsl to_int (half * ~$64)) + lo)

let mk_big seed limbs = mk_big_aux (Z.of_int 64) seed limbs

let rec gcd_loop g reps a b acc =
  if Z.equal reps Z.zero then acc
  else
    let d = Z.gcd a b in
    let da = Z.((d mod ~$1000003) + one) in
    let db = Z.((d mod ~$1000033) + ~$3) in
    gcd_loop g (Z.pred reps) Z.(a + (g * da)) Z.(b + (g * db)) Z.(acc + d)

let run_big_gcd limbs reps =
  let l = if Z.lt limbs (Z.of_int 4) then Z.of_int 4 else limbs in
  let g_limbs = Z.(l / ~$4) in
  let x_limbs = Z.(l - g_limbs) in
  let g = mk_big (Z.of_int 77) g_limbs in
  let a = Z.(mk_big ~$17 x_limbs * g) in
  let b = Z.(mk_big ~$53 x_limbs * g) in
  bignum_digest (gcd_loop g reps a b Z.zero)

let entry limbs reps = run_big_gcd limbs reps

let usage () =
  prerr_endline "usage: big-gcd LIMBS REPS";
  exit 1

let nat_arg s =
  if s <> "" && String.for_all (fun c -> c >= '0' && c <= '9') s then Z.of_string s
  else usage ()

let () =
  match Sys.argv with
  | [| _; limbs; reps |] ->
      print_endline (Z.to_string (entry (nat_arg limbs) (nat_arg reps)))
  | _ -> usage ()
