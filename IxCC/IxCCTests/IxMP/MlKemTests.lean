import IxMP.Lattice.MlKemProof

/-!
# FIPS 203 ML-KEM-768 Round-Trip, NTT Convolution, Implicit Rejection & Axiom Fence Tests
(`IxCCTests.IxMP.MlKemTests`)

Verifies `IxMP.Lattice.MlKem` across:
- Field `Z_3329` Barrett/Montgomery reductions and twiddle/gamma tables.
- Forward/inverse NTT round-trip (`invNtt (ntt f) == f`) on non-trivial 256-coeff polynomials.
- Exact negacyclic convolution theorem (`invNtt (multiplyNtts (ntt a) (ntt b)) ==
  polyMulNegacyclic a b`) against reference schoolbook multiplication mod `X^256 + 1`.
- `ByteEncode_d` / `ByteDecode_d` round-trips for `d = 1, 4, 10, 12`.
- Full end-to-end ML-KEM-768 `KeyGen → Encaps → Decaps` shared-secret agreement across multiple
  `(d, z, m)` seeds, plus 1-bit ciphertext tamper tests confirming Fujisaki-Okamoto implicit
  rejection `J(z || c_bad) = SHAKE256(z || c_bad, 32) ≠ K`.
- Standard-axiom `#guard_msgs` fences on the main algebraic, size, and CCA2 theorems.
-/

set_option autoImplicit false

namespace IxCCTests.IxMP.MlKemTests

open IxMP.Hash.Keccak
open IxMP.Lattice.MlKem

private def seqBytes (start count : Nat) : ByteArray :=
  ByteArray.mk <| Array.ofFn (n := count) fun i => UInt8.ofNat (start + i.val)

private def repeatByte (b : UInt8) (n : Nat) : ByteArray :=
  ByteArray.mk (Array.replicate n b)

private def flipBit (bs : ByteArray) (idx : Nat) : ByteArray :=
  ByteArray.mk <| Array.ofFn (n := bs.size) fun i =>
    let b := bs.data[i.val]'i.isLt
    if i.val == idx then b ^^^ 0x01 else b

private def mkPoly (seed step : Nat) (modulus : Nat) : Poly256 :=
  Array.ofFn (n := 256) fun i =>
    UInt16.ofNat ((seed + i.val * step + i.val * i.val * 7) % modulus)

/-! ## Field, Reduction & NTT Table Checks -/

#guard zetas.size == 128 && gammas.size == 128 &&
  zetas[0]?.getD 0 == 1 && zetas[1]?.getD 0 == 1729 &&
  gammas[0]?.getD 0 == 17 && gammas[1]?.getD 0 == 3312 &&
  barrettReduce 0 == 0 && barrettReduce 3328 == 3328 && barrettReduce 3329 == 0 &&
  barrettReduce (3328 * 3328) == UInt16.ofNat ((3328 * 3328) % 3329) &&
  ((montReduce (12345 * 65536)).toNat * 65536) % 3329 == (12345 * 65536) % 3329

/-! ## NTT Round-Trip & Negacyclic Convolution Theorem KATs -/

#guard
  let f := mkPoly 17 251 q
  let g := mkPoly 311 997 q
  let edge : Poly256 := Array.ofFn (n := 256) fun i =>
    if i.val % 3 == 0 then 0 else if i.val % 3 == 1 then 1 else 3328
  invNtt (ntt f) == f &&
  invNtt (ntt edge) == edge &&
  invNtt (multiplyNtts (ntt f) (ntt g)) == polyMulNegacyclic f g &&
  invNtt (multiplyNtts (ntt edge) (ntt f)) == polyMulNegacyclic edge f

/-! ## ByteEncode / ByteDecode Round-Trips (`d = 1, 4, 10, 12`) -/

#guard
  let p1 := mkPoly 1 3 2
  let p4 := mkPoly 5 11 16
  let p10 := mkPoly 13 73 1024
  let p12 := mkPoly 29 509 q
  let b1 := byteEncode 1 p1
  let b4 := byteEncode 4 p4
  let b10 := byteEncode 10 p10
  let b12 := byteEncode 12 p12
  b1.size == 32 && byteDecode 1 b1 == p1 &&
  b4.size == 128 && byteDecode 4 b4 == p4 &&
  b10.size == 320 && byteDecode 10 b10 == p10 &&
  b12.size == 384 && byteDecode 12 b12 == p12

/-! ## End-to-End ML-KEM-768 KeyGen → Encaps → Decaps + Implicit Rejection KATs -/

#guard
  let d := seqBytes 0 32
  let z := seqBytes 32 32
  let m := seqBytes 64 32
  let (ek, dk) := mlKem768KeyGen d z
  let (kEnc, c) := mlKem768Encaps ek m
  let kDec := mlKem768Decaps dk c
  let cBad0 := flipBit c 0
  let cBadEnd := flipBit c 1087
  let kRej0 := mlKem768Decaps dk cBad0
  let kRejEnd := mlKem768Decaps dk cBadEnd
  ek.size == 1184 && dk.size == 2400 &&
  kEnc.size == 32 && c.size == 1088 &&
  kDec.data == kEnc.data &&
  kRej0.data == (shake256 (z ++ cBad0) 32).data &&
  kRej0.data != kEnc.data &&
  kRejEnd.data == (shake256 (z ++ cBadEnd) 32).data &&
  kRejEnd.data != kEnc.data

#guard
  let d := repeatByte 0x42 32
  let z := repeatByte 0xa5 32
  let m := repeatByte 0x7f 32
  let (ek, dk) := mlKem768KeyGen d z
  let (kEnc, c) := mlKem768Encaps ek m
  let kDec := mlKem768Decaps dk c
  let cBad := flipBit c 512
  let kRej := mlKem768Decaps dk cBad
  ek.size == 1184 && dk.size == 2400 &&
  kEnc.size == 32 && c.size == 1088 &&
  kDec.data == kEnc.data &&
  kRej.data == (shake256 (z ++ cBad) 32).data &&
  kRej.data != kEnc.data

/-! ## Axiom Fences -/

/--
info: 'IxMP.Lattice.MlKem.barrettReduce_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IxMP.Lattice.MlKem.barrettReduce_spec

/--
info: 'IxMP.Lattice.MlKem.baseCaseMul_spec' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IxMP.Lattice.MlKem.baseCaseMul_spec

/--
info: 'IxMP.Lattice.MlKem.invNtt_ntt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IxMP.Lattice.MlKem.invNtt_ntt

/--
info: 'IxMP.Lattice.MlKem.mlKem768KeyGen_sizes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IxMP.Lattice.MlKem.mlKem768KeyGen_sizes

/--
info: 'IxMP.Lattice.MlKem.mlKem768Decaps_implicit_reject' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IxMP.Lattice.MlKem.mlKem768Decaps_implicit_reject

end IxCCTests.IxMP.MlKemTests
