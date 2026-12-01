(* IxCC benchmark twin, OCaml + Zarith: fixture `big-div` (rung K5).

   Ports IxCC/benchmarks/fixtures/big-div/BigDiv.lean: `bitLen`,
   `bignumDigest`, `lcg`, `mkLimb`, `mkBigAux`, `mkBig`, `divLoop`,
   `runBigDiv`, `entry` and `main`: REPS data-dependent divisions of a
   (2 LIMBS)-limb dividend by a LIMBS-limb divisor, with the widths kept
   stable by the same fold-back, then the compact fingerprint. As in Lean,
   quotient and remainder are two separate operations (Z.div and Z.rem;
   the C twin uses one mpz_tdiv_qr).

   `bitLen` (with its local `findHi` and `bsearch`) and `bignumDigest` are
   the shared fingerprint, ported as written: the bit length found by
   fuelled doubling and binary search over `v >>> k`, not Z.numbits.
   `lcg`, `mkLimb`, `mkBigAux` and `mkBig` build the dense operands
   exactly as Lean does (binary split on the limb count, fuel 64).

   Numeric domain: every Lean Nat is a Zarith Z.t (small values are
   unboxed ints in Zarith as in Lean, large ones GMP integers), including
   fuel, counts and shift widths; shift amounts become ints with Z.to_int
   where Zarith needs them. Z.div and Z.rem truncate, which equals Nat's
   / and % on non-negative operands. Test (64, 20) (8190456850695), bench
   (1024, 200) (131070763113144).

   Deviations: none.

   Build: ocamlfind ocamlopt -O3 -package zarith -linkpkg big_div.ml -o big_div *)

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

let rec div_loop shift reps a b =
  if Z.equal reps Z.zero then Z.(a + b)
  else
    let q = Z.(a / b) in
    let r = Z.(a mod b) in
    let a' = Z.(((r + b) lsl to_int shift) + q) in
    let b' = Z.(b + (q mod ~$65537) + one) in
    div_loop shift (Z.pred reps) a' b'

let run_big_div limbs reps =
  let l = if Z.equal limbs Z.zero then Z.one else limbs in
  let shift = Z.(l * ~$64) in
  let a = mk_big (Z.of_int 101) Z.(~$2 * l) in
  let b = mk_big (Z.of_int 37) l in
  bignum_digest (div_loop shift reps a b)

let entry limbs reps = run_big_div limbs reps

let usage () =
  prerr_endline "usage: big-div LIMBS REPS";
  exit 1

let nat_arg s =
  if s <> "" && String.for_all (fun c -> c >= '0' && c <= '9') s then Z.of_string s
  else usage ()

let () =
  match Sys.argv with
  | [| _; limbs; reps |] ->
      print_endline (Z.to_string (entry (nat_arg limbs) (nat_arg reps)))
  | _ -> usage ()
