import IxMP.Field.Bls12381Fq12
import IxMP.Field.Bls12381Fq12Proof

/-!
# Edge-case KATs and axiom fences for BLS12-381 `Fq6` / `Fq12` (`Bls12381Fq12Tests`)
-/

set_option autoImplicit false

namespace IxCCTests.IxMP.Bls12381Fq12Tests

open IxMP.Fixed
open IxMP.Field.Bls12381

/-! ## Sample elements across `Fq`, `Fq2`, `Fq6`, `Fq12` -/

private def m1 : U384 := Fq.one
private def m2 : U384 := Fq.toMont (U384.ofNat 2)
private def m3 : U384 := Fq.toMont (U384.ofNat 3)
private def m5 : U384 := Fq.toMont (U384.ofNat 5)
private def m7 : U384 := Fq.toMont (U384.ofNat 7)
private def mBig : U384 :=
  Fq.toMont ⟨0x123456789abcdef0, 0x0fedcba987654321, 0xdeadbeef01020304,
             0x5566778899aabbcc, 0x0102030405060708, 0x0f0e0d0c0b0a0908⟩
private def mPMinus1 : U384 := Fq.neg Fq.one

private def e2a : Fq2 := ⟨m2, m3⟩
private def e2b : Fq2 := ⟨m5, m7⟩
private def e2c : Fq2 := ⟨mBig, mPMinus1⟩

private def e6a : Fq6 := ⟨e2a, e2b, e2c⟩
private def e6b : Fq6 := ⟨e2c, e2a, e2b⟩
private def e6c : Fq6 := ⟨Fq2.one, e2b, Fq2.neg e2a⟩

private def e12a : Fq12 := ⟨e6a, e6b⟩
private def e12b : Fq12 := ⟨e6b, e6c⟩
private def e12c : Fq12 := ⟨e6c, e6a⟩

/-! ## `Fq` and `Fq2` inversion and non-residue KATs -/

#guard Fq.inv Fq.zero == Fq.zero
#guard Fq.mul m2 (Fq.inv m2) == Fq.one
#guard Fq.mul mBig (Fq.inv mBig) == Fq.one
#guard Fq.mul mPMinus1 (Fq.inv mPMinus1) == Fq.one

#guard Fq2.inv Fq2.zero == Fq2.zero
#guard Fq2.mul e2a (Fq2.inv e2a) == Fq2.one
#guard Fq2.mul e2c (Fq2.inv e2c) == Fq2.one
#guard Fq2.mulByNonResidue e2a == Fq2.mul e2a Fq2.xi
#guard Fq2.mulByNonResidue e2c == Fq2.mul e2c Fq2.xi

/-! ## `Fq6 = Fq2[v] / (v³ - ξ)` ring, squaring, sparse mul, and inversion KATs -/

-- `v³ = ξ` in `Fq6`
private def vElem : Fq6 := ⟨Fq2.zero, Fq2.one, Fq2.zero⟩
#guard Fq6.mul (Fq6.mul vElem vElem) vElem == ⟨Fq2.xi, Fq2.zero, Fq2.zero⟩

-- Commutativity, associativity, distributivity, identities
#guard Fq6.mul e6a e6b == Fq6.mul e6b e6a
#guard Fq6.mul (Fq6.mul e6a e6b) e6c == Fq6.mul e6a (Fq6.mul e6b e6c)
#guard Fq6.mul e6a (Fq6.add e6b e6c) == Fq6.add (Fq6.mul e6a e6b) (Fq6.mul e6a e6c)
#guard Fq6.mul e6a Fq6.one == e6a
#guard Fq6.add e6a (Fq6.neg e6a) == Fq6.zero

-- Chung-Hasan SQR2 squaring and sparse multiplications
#guard Fq6.sqr e6a == Fq6.mul e6a e6a
#guard Fq6.sqr e6b == Fq6.mul e6b e6b
#guard Fq6.sqr Fq6.zero == Fq6.zero
#guard Fq6.mulBy01 e6a e2a e2b == Fq6.mul e6a ⟨e2a, e2b, Fq2.zero⟩
#guard Fq6.mulBy1 e6a e2c == Fq6.mul e6a ⟨Fq2.zero, e2c, Fq2.zero⟩

-- Full `Fq6` inversion
#guard Fq6.inv Fq6.zero == Fq6.zero
#guard Fq6.mul e6a (Fq6.inv e6a) == Fq6.one
#guard Fq6.mul e6b (Fq6.inv e6b) == Fq6.one

/-! ## `Fq12 = Fq6[w] / (w² - v)` ring, complex squaring, sparse `mulBy014`, and inversion KATs -/

-- `w² = v` in `Fq12`
private def wElem : Fq12 := ⟨Fq6.zero, Fq6.one⟩
#guard Fq12.sqr wElem == ⟨vElem, Fq6.zero⟩
#guard Fq12.mul wElem wElem == ⟨vElem, Fq6.zero⟩

-- Ring laws, conjugation, complex 2-`Fq6`-mul squaring, sparse 13-`Fq2`-mul `mulBy014`
#guard Fq12.mul e12a e12b == Fq12.mul e12b e12a
#guard Fq12.mul (Fq12.mul e12a e12b) e12c == Fq12.mul e12a (Fq12.mul e12b e12c)
#guard Fq12.mul e12a (Fq12.add e12b e12c) == Fq12.add (Fq12.mul e12a e12b) (Fq12.mul e12a e12c)
#guard Fq12.mul e12a Fq12.one == e12a
#guard Fq12.add e12a (Fq12.neg e12a) == Fq12.zero
#guard Fq12.conj (Fq12.conj e12a) == e12a
#guard Fq12.sqr e12a == Fq12.mul e12a e12a
#guard Fq12.sqr e12b == Fq12.mul e12b e12b
#guard Fq12.mulBy014 e12a e2a e2b e2c ==
  Fq12.mul e12a ⟨⟨e2a, e2b, Fq2.zero⟩, ⟨Fq2.zero, e2c, Fq2.zero⟩⟩

-- Full 4,608-bit `Fq12` extension field inversion!
#guard Fq12.inv Fq12.zero == Fq12.zero
#guard Fq12.mul e12a (Fq12.inv e12a) == Fq12.one
#guard Fq12.mul (Fq12.inv e12b) e12b == Fq12.one

/-! ## Axiom fences (standard axioms only, zero sorry/custom axioms) -/

/--
info: 'IxMP.Field.Bls12381.Fq6.sqr_eq_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Field.Bls12381.Fq6.sqr_eq_mul

/--
info: 'IxMP.Field.Bls12381.Fq6.mulBy01_eq_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Field.Bls12381.Fq6.mulBy01_eq_mul

/--
info: 'IxMP.Field.Bls12381.Fq12.sqr_eq_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Field.Bls12381.Fq12.sqr_eq_mul

/--
info: 'IxMP.Field.Bls12381.Fq12.mulBy014_eq_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Field.Bls12381.Fq12.mulBy014_eq_mul

end IxCCTests.IxMP.Bls12381Fq12Tests
