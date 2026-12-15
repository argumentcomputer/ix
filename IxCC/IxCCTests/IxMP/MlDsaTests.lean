import IxMP.Lattice.MlDsaProof

/-!
# FIPS 204 ML-DSA-44 NTT Convolution, Hint Edge Cases, End-to-End Sign/Verify & Axiom Fences
(`IxCCTests.IxMP.MlDsaTests`)

Verifies `IxMP.Lattice.MlDsa` across:
- Full 8-layer NTT round-trip (`invNtt (ntt f) == f`) and exact negacyclic convolution theorem
  (`invNtt (nttMul (ntt a) (ntt b)) == polyMulNegacyclic a b`) over `Z_8380417[X]/(X^256 + 1)`.
- `power2Round`, `decompose`, `makeHint`, and `useHint` edge cases (including `r = 0`,
  `r = 8285185`, and `r = q - 1 = 8380416` corner cases).
- Full end-to-end ML-DSA-44 `KeyGen → Sign → Verify` round-trip (`|pk| = 1312`, `|sk| = 2560`,
  `|sig| = 2420`) plus 1-bit tampering rejection on `msg`, `sig`, and `pk` and malformed-size
  rejection.
- Standard-axiom `#guard_msgs` fences on the core NTT, rounding, hint, and verifier theorems.
-/

set_option autoImplicit false

namespace IxCCTests.IxMP.MlDsaTests

open IxMP.Lattice.MlDsa

private def seqBytes (start count : Nat) : ByteArray :=
  ByteArray.mk <| Array.ofFn (n := count) fun i => UInt8.ofNat (start + i.val)

private def repeatByte (b : UInt8) (n : Nat) : ByteArray :=
  ByteArray.mk (Array.replicate n b)

private def flipBit (bs : ByteArray) (idx : Nat) : ByteArray :=
  ByteArray.mk <| Array.ofFn (n := bs.size) fun i =>
    let b := bs.data[i.val]'i.isLt
    if i.val == idx then b ^^^ 0x01 else b

private def mkPoly (seed step : Nat) : Poly256 :=
  Array.ofFn (n := 256) fun i =>
    UInt32.ofNat ((seed + i.val * step + i.val * i.val * 131) % q)

/-! ## NTT Round-Trip & Negacyclic Convolution Theorem KATs (`q = 8380417`) -/

#guard
  let f := mkPoly 1753 65521
  let g := mkPoly 99991 31337
  let edge : Poly256 := Array.ofFn (n := 256) fun i =>
    if i.val % 3 == 0 then 0 else if i.val % 3 == 1 then 1 else UInt32.ofNat (q - 1)
  zetas.size == 256 && zetas[0]?.getD 0 == 1 &&
  invNtt (ntt f) == f &&
  invNtt (ntt edge) == edge &&
  invNtt (nttMul (ntt f) (ntt g)) == polyMulNegacyclic f g &&
  invNtt (nttMul (ntt edge) (ntt f)) == polyMulNegacyclic edge f

/-! ## `power2Round`, `decompose`, `makeHint` & `useHint` Edge-Case KATs -/

#guard
  let checkP2R (r : Nat) : Bool :=
    let (r1, r0) := power2Round r
    Int.ofNat (r1 * 8192) + r0 == Int.ofNat (r % q) && -4096 < r0 && r0 ≤ 4096 && r1 < 1024
  let checkDec (r : Nat) : Bool :=
    let (r1, r0) := decompose r
    (Int.ofNat (r1 * (2 * gamma2)) + r0) % Int.ofNat q == Int.ofNat (r % q) &&
    r1 < 44 && -(Int.ofNat gamma2) ≤ r0 && r0 ≤ Int.ofNat gamma2
  let checkHint (r : Nat) (z : Int) : Bool :=
    useHint (makeHint z r) r == highBits (addIntModQ r z)
  let rs := [0, 1, 4096, 4097, 8192, 95232, 95233, 190464, 4190208,
             8285184, 8285185, 8380415, 8380416]
  let zs : List Int := [-95232, -95231, -1, 0, 1, 95231, 95232]
  decompose 8380416 == (0, -1) &&
  decompose 8285185 == (0, -95232) &&
  power2Round 8380416 == (1023, 0) &&
  rs.all checkP2R &&
  rs.all checkDec &&
  rs.all (fun r => zs.all (fun z => checkHint r z))

/-! ## End-to-End ML-DSA-44 KeyGen → Sign → Verify + 1-Bit Tamper KATs -/

#guard
  let xi := seqBytes 1 32
  let msg := "FIPS 204 ML-DSA-44 certified lattice signature test".toUTF8
  let rnd := repeatByte 0x00 32
  let (pk, sk) := mlDsa44KeyGen xi
  let sig := mlDsa44Sign sk msg rnd
  let msgBad := flipBit msg 0
  let sigBadC := flipBit sig 0
  let sigBadZ := flipBit sig 40
  let pkBad := flipBit pk 64
  pk.size == 1312 && sk.size == 2560 && sig.size == 2420 &&
  mlDsa44Verify pk msg sig == true &&
  mlDsa44Verify pk msgBad sig == false &&
  mlDsa44Verify pk msg sigBadC == false &&
  mlDsa44Verify pk msg sigBadZ == false &&
  mlDsa44Verify pkBad msg sig == false &&
  mlDsa44Verify (pk.extract 0 1311) msg sig == false &&
  mlDsa44Verify pk msg (sig.extract 0 2419) == false

/-! ## Axiom Fences -/

/--
info: 'IxMP.Lattice.MlDsa.invNtt_ntt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IxMP.Lattice.MlDsa.invNtt_ntt

/--
info: 'IxMP.Lattice.MlDsa.power2Round_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IxMP.Lattice.MlDsa.power2Round_spec

/--
info: 'IxMP.Lattice.MlDsa.decompose_spec' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IxMP.Lattice.MlDsa.decompose_spec

/--
info: 'IxMP.Lattice.MlDsa.useHint_makeHint_spec' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IxMP.Lattice.MlDsa.useHint_makeHint_spec

/--
info: 'IxMP.Lattice.MlDsa.mlDsa44Verify_rejects_bad_size' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IxMP.Lattice.MlDsa.mlDsa44Verify_rejects_bad_size

end IxCCTests.IxMP.MlDsaTests
