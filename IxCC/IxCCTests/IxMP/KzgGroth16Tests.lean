import IxMP.Pairing.KzgGroth16
import IxMP.Pairing.KzgGroth16Proof

/-!
# Certified KZG10 and Groth16 zk-SNARK KATs over BLS12-381 (`IxCCTests.IxMP.KzgGroth16Tests`)

End-to-end executable `#guard` tests over the full 381-bit BLS12-381 optimal Ate pairing:
- Scalar field `Fr` inversion and polynomial linear division KATs.
- Complete KZG10 setup, commit, open, 2-pairing & single-final-exp verify, multi-point batch
  verification, and tampering rejection across `y`, `z`, `proof`, and `comm`.
- Complete blinded Groth16 zk-SNARK setup, proof (`x³ + x² + 5 = 41`, `x = 3`, non-zero
  quotient `h = 6`), 4-pairing & single-final-exp verification, and tampering / input-count /
  non-canonical-scalar (`≥ r`) rejections.
- Constructive axiom hygiene fences (`#print axioms`).
-/

set_option autoImplicit false

namespace IxCCTests.IxMP.KzgGroth16Tests

open IxMP.Fixed
open IxMP.Field.Bls12381
open IxMP.Curve.Bls12381
open IxMP.Pairing.Bls12381

-- Scalar field Fr and polynomial linear division KATs
#guard bls12381OrderR == subgroupOrderR.toNat
#guard frMul 17 (frInv 17) == 1
#guard frMul 19 (frInv 19) == 1
#guard polyEval [5, 3, 2, 7] 4 == 497
#guard polyDivLinear [5, 3, 2, 7] 4 == [123, 30, 7]

-- End-to-end KZG10 commit, open, verify, multi-point batch, and tampering rejection KATs
#guard
  let srs := kzgSetup 7 3
  let poly1 : List Nat := [5, 3, 2, 7]
  let comm1 := kzgCommit srs poly1
  let (y1, proof1) := kzgOpen srs poly1 4
  let poly2 : List Nat := [11, 2, 9]
  let comm2 := kzgCommit srs poly2
  let (y2, proof2) := kzgOpen srs poly2 9
  y1 == 497 &&
  kzgVerify srs comm1 4 y1 proof1 &&
  kzgVerifyMultiPairing srs comm1 4 y1 proof1 &&
  !kzgVerifyMultiPairing srs comm1 4 (y1 + 1) proof1 &&
  !kzgVerifyMultiPairing srs comm1 5 y1 proof1 &&
  !kzgVerifyMultiPairing srs comm1 4 y1 (G1Proj.add proof1 g1Generator) &&
  !kzgVerifyMultiPairing srs (G1Proj.add comm1 g1Generator) 4 y1 proof1 &&
  kzgBatchVerify srs 13 [⟨comm1, 4, y1, proof1⟩, ⟨comm2, 9, y2, proof2⟩] &&
  !kzgBatchVerify srs 13 [⟨comm1, 4, y1, proof1⟩, ⟨comm2, 9, y2 + 1, proof2⟩]

-- End-to-end blinded Groth16 zk-SNARK KATs (x³ + x² + 5 = 41, x = 3) + all tampering rejections
#guard
  let td : Groth16DemoTrapdoor :=
    { alpha := 11, beta := 13, gamma := 17, delta := 19, tau := 23 }
  let vk := groth16SetupDemo td
  let (out, proof) := groth16ProveDemo td 3 29 31
  out == 41 &&
  groth16Verify vk #[out] proof &&
  groth16VerifyMultiPairing vk #[out] proof &&
  !groth16VerifyMultiPairing vk #[out + 1] proof &&
  !groth16VerifyMultiPairing vk #[out] { proof with a := G1Proj.add proof.a g1Generator } &&
  !groth16VerifyMultiPairing vk #[out] { proof with b := G2Proj.add proof.b g2Generator } &&
  !groth16VerifyMultiPairing vk #[out] { proof with c := G1Proj.add proof.c g1Generator } &&
  !groth16Verify vk #[] proof &&
  !groth16Verify vk #[out, 0] proof &&
  !groth16Verify vk #[bls12381OrderR] proof &&
  !groth16Verify vk #[bls12381OrderR + out] proof

/--
info: 'IxMP.Pairing.Bls12381.polyDivLinear_spec' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Pairing.Bls12381.polyDivLinear_spec

/--
info: 'IxMP.Pairing.Bls12381.kzg_exponent_identity' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Pairing.Bls12381.kzg_exponent_identity

/--
info: 'IxMP.Pairing.Bls12381.groth16Verify_rejects_bad_input_count' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Pairing.Bls12381.groth16Verify_rejects_bad_input_count

/--
info: 'IxMP.Pairing.Bls12381.groth16Verify_rejects_noncanonical_input' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Pairing.Bls12381.groth16Verify_rejects_noncanonical_input

/--
info: 'IxMP.Pairing.Bls12381.groth16_exponent_completeness' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Pairing.Bls12381.groth16_exponent_completeness

end IxCCTests.IxMP.KzgGroth16Tests
