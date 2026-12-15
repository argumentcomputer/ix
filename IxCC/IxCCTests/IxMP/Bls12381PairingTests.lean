import IxMP.Pairing.Bls12381Pairing
import IxMP.Pairing.Bls12381PairingProof

/-!
# Certified BLS12-381 Optimal Ate Pairing KATs (`IxCCTests.IxMP.Bls12381PairingTests`)

Executable `#guard` tests for the BLS12-381 optimal Ate pairing `e : G1 × G2 → G_T`:
- Frobenius constant checks (`frob6C1_3 = u`, `frob6C2_3 = -1`) and `Fq12` Frobenius
  composition, `p⁶ = conj`, and field homomorphism identities.
- Degenerate identity laws (`e(O, Q) = 1`, `e(P, O) = 1`, `finalExp 1 = 1`).
- Non-degeneracy (`e(G1, G2) ≠ 1`), cyclotomic unitarity (`e · conj(e) = 1`), and full
  bilinearity (`e([2]G1, G2) = e(G1, [2]G2) = e²`, `e([3]G1, [5]G2) = e([5]G1, [3]G2) = e¹⁵`,
  `e(-G1, G2) = e(G1, -G2) = conj(e)`, `e(G1, G2) · e(-G1, G2) = 1`).
- Axiom hygiene fences (`#print axioms`).
-/

set_option autoImplicit false

namespace IxCCTests.IxMP.Bls12381PairingTests

open IxMP.Fixed
open IxMP.Field.Bls12381
open IxMP.Curve.Bls12381
open IxMP.Pairing.Bls12381

private def mkFq (n : UInt64) : U384 :=
  Fq.toMont ⟨n, 0, 0, 0, 0, 0⟩

private def mkFq2 (a b : UInt64) : Fq2 :=
  ⟨mkFq a, mkFq b⟩

private def sampleA : Fq12 :=
  ⟨⟨mkFq2 3 5, mkFq2 7 11, mkFq2 13 17⟩,
   ⟨mkFq2 19 23, mkFq2 29 31, mkFq2 37 41⟩⟩

private def sampleB : Fq12 :=
  ⟨⟨mkFq2 43 47, mkFq2 53 59, mkFq2 61 67⟩,
   ⟨mkFq2 71 73, mkFq2 79 83, mkFq2 89 97⟩⟩

-- Fundamental constants & Frobenius endomorphism checks
#guard Fq.mul fqTwoInv b2Fq == Fq.one
#guard frob6C1_3 == ⟨Fq.zero, Fq.one⟩
#guard frob6C2_3 == ⟨Fq.neg Fq.one, Fq.zero⟩

#guard Fq12.frobP (Fq12.frobP sampleA) == Fq12.frobP2 sampleA
#guard Fq12.frobP (Fq12.frobP2 sampleA) == Fq12.frobP3 sampleA
#guard Fq12.frobP3 (Fq12.frobP3 sampleA) == Fq12.conj sampleA
#guard Fq12.frobP (Fq12.mul sampleA sampleB) ==
  Fq12.mul (Fq12.frobP sampleA) (Fq12.frobP sampleB)
#guard Fq12.frobP2 (Fq12.mul sampleA sampleB) ==
  Fq12.mul (Fq12.frobP2 sampleA) (Fq12.frobP2 sampleB)
#guard Fq12.frobP3 (Fq12.mul sampleA sampleB) ==
  Fq12.mul (Fq12.frobP3 sampleA) (Fq12.frobP3 sampleB)

-- Degenerate identity checks
#guard pairing G1Proj.zero g2Generator == Fq12.one
#guard pairing g1Generator G2Proj.zero == Fq12.one
#guard finalExp Fq12.one == Fq12.one

-- Bilinearity and non-degeneracy checks on the official BLS12-381 generators
private def g1_2 : G1Proj := G1Proj.double g1Generator
private def g1_3 : G1Proj := G1Proj.add g1_2 g1Generator
private def g1_5 : G1Proj := G1Proj.add g1_3 g1_2

private def g2_2 : G2Proj := G2Proj.double g2Generator
private def g2_3 : G2Proj := G2Proj.add g2_2 g2Generator
private def g2_5 : G2Proj := G2Proj.add g2_3 g2_2

private def e11 : Fq12 := pairing g1Generator g2Generator
private def e11_2 : Fq12 := Fq12.sqr e11
private def e11_5 : Fq12 := Fq12.mul (Fq12.mul e11_2 e11) e11_2
private def e11_15 : Fq12 := Fq12.mul (Fq12.sqr e11_5) e11_5
private def eNeg1 : Fq12 := pairing (G1Proj.neg g1Generator) g2Generator

#guard e11 != Fq12.one
#guard Fq12.mul e11 (Fq12.conj e11) == Fq12.one
#guard pairing g1_2 g2Generator == e11_2
#guard pairing g1Generator g2_2 == e11_2
#guard pairing g1_3 g2_5 == e11_15
#guard pairing g1_5 g2_3 == e11_15
#guard eNeg1 == Fq12.conj e11
#guard pairing g1Generator (G2Proj.neg g2Generator) == Fq12.conj e11
#guard Fq12.mul e11 eNeg1 == Fq12.one

/--
info: 'IxMP.Pairing.Bls12381.pairing_canonical' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Pairing.Bls12381.pairing_canonical

/--
info: 'IxMP.Pairing.Bls12381.pairing_zero_left' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Pairing.Bls12381.pairing_zero_left

/--
info: 'IxMP.Pairing.Bls12381.pairing_zero_right' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Pairing.Bls12381.pairing_zero_right

/--
info: 'IxMP.Field.Bls12381.Fq12.frobP2_eq_frobP_frobP' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Field.Bls12381.Fq12.frobP2_eq_frobP_frobP

/--
info: 'IxMP.Field.Bls12381.Fq12.frobP3_eq_frobP_frobP2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Field.Bls12381.Fq12.frobP3_eq_frobP_frobP2

end IxCCTests.IxMP.Bls12381PairingTests
