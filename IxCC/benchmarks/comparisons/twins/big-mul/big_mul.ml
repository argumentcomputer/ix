(* IxCC benchmark twin, OCaml + Zarith: fixture `big-mul` (rung K5).

   Ports IxCC/benchmarks/fixtures/big-mul/BigMul.lean: `bitLen`,
   `bignumDigest`, `lcg`, `mkLimb`, `mkBigAux`, `mkBig`, `mulLoop`,
   `runBigMul`, `entry` and `main`: REPS data-dependent multiplications
   of dense LIMBS-limb operands, each product folded back to the operand
   width (lo xor hi under the mask, top bit and low bit set), then the
   compact fingerprint.

   `bitLen` (with its local `findHi` and `bsearch`) and `bignumDigest` are
   the shared fingerprint, ported as written: the bit length found by
   fuelled doubling and binary search over `v >>> k`, not Z.numbits.
   `lcg`, `mkLimb`, `mkBigAux` and `mkBig` build the dense operands
   exactly as Lean does (binary split on the limb count, fuel 64).

   Numeric domain: every Lean Nat is a Zarith Z.t (small values are
   unboxed ints in Zarith as in Lean, large ones GMP integers), including
   fuel, counts and bit widths; shift amounts become ints with Z.to_int
   where Zarith needs them. Every Nat subtraction (l * 64 - 1, bits - 1,
   (1 <<< bits) - 1, limbs - half) is positive. Test (64, 20)
   (4095851138526), bench (2048, 300) (131071645818446).

   Deviations: none.

   Build: ocamlfind ocamlopt -O3 -package zarith -linkpkg big_mul.ml -o big_mul *)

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

let rec mul_loop b bits mask top_bit reps a =
  if Z.equal reps Z.zero then a
  else
    let prod = Z.(a * b) in
    let lo = Z.(prod land mask) in
    let hi = Z.(prod asr to_int bits) in
    let a' = Z.((((lo lxor hi) land mask) lor top_bit) lor one) in
    mul_loop b bits mask top_bit (Z.pred reps) a'

let run_big_mul limbs reps =
  let l = if Z.equal limbs Z.zero then Z.one else limbs in
  let bits = Z.((l * ~$64) - one) in
  let top_bit = Z.(one lsl to_int (bits - one)) in
  let mask = Z.((one lsl to_int bits) - one) in
  let a = mk_big (Z.of_int 17) l in
  let b = mk_big (Z.of_int 53) l in
  bignum_digest (mul_loop b bits mask top_bit reps a)

let entry limbs reps = run_big_mul limbs reps

let usage () =
  prerr_endline "usage: big-mul LIMBS REPS";
  exit 1

let nat_arg s =
  if s <> "" && String.for_all (fun c -> c >= '0' && c <= '9') s then Z.of_string s
  else usage ()

let () =
  match Sys.argv with
  | [| _; limbs; reps |] ->
      print_endline (Z.to_string (entry (nat_arg limbs) (nat_arg reps)))
  | _ -> usage ()
