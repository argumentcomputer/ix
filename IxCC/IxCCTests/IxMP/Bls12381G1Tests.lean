import IxMP.Curve.Bls12381G1
import IxMP.Curve.Bls12381G1Proof

/-!
# Edge-case KATs and axiom fences for BLS12-381 `G1` and `G2` (`IxCCTests.IxMP.Bls12381G1Tests`)
-/

set_option autoImplicit false

namespace IxCCTests.IxMP.Bls12381G1Tests

open IxMP.Fixed
open IxMP.Field.Bls12381
open IxMP.Curve.Bls12381

/-! ## Generator curve membership KATs -/

-- Official BLS12-381 `G1` generator satisfies `y² = x³ + 4`
#guard Fq.sqr g1Generator.y ==
  Fq.add (Fq.mul (Fq.sqr g1Generator.x) g1Generator.x) b4Fq

-- Official BLS12-381 `G2` generator satisfies `y² = x³ + 4(1 + u)`
#guard Fq2.sqr g2Generator.y ==
  Fq2.add (Fq2.mul (Fq2.sqr g2Generator.x) g2Generator.x) b4G2

/-! ## Complete projective `G1` addition, doubling, and scalar multiplication KATs -/

private def g1_2 : G1Proj := G1Proj.double g1Generator
private def g1_3 : G1Proj := G1Proj.add g1Generator g1_2
private def g1_4 : G1Proj := G1Proj.double g1_2
private def g1_5a : G1Proj := G1Proj.add g1_2 g1_3
private def g1_5b : G1Proj := G1Proj.add g1_3 g1_2

-- Complete addition edge cases: `O + G = G`, `G + O = G`, `O + O = O`, `G + (-G) = O`, `G + G = 2G`
#guard G1Proj.eq (G1Proj.add G1Proj.zero g1Generator) g1Generator
#guard G1Proj.eq (G1Proj.add g1Generator G1Proj.zero) g1Generator
#guard G1Proj.eq (G1Proj.add G1Proj.zero G1Proj.zero) G1Proj.zero
#guard (G1Proj.add g1Generator (G1Proj.neg g1Generator)).z == Fq.zero
#guard G1Proj.eq (G1Proj.add g1Generator (G1Proj.neg g1Generator)) G1Proj.zero
#guard G1Proj.eq (G1Proj.add g1Generator g1Generator) g1_2
#guard G1Proj.eq (G1Proj.double G1Proj.zero) G1Proj.zero
#guard G1Proj.eq g1_5a g1_5b
#guard G1Proj.eq (G1Proj.add g1Generator g1_4) g1_5a

-- Constant-time `G1` scalar multiplication small-scalar KATs
#guard G1Proj.eq (G1Proj.scalarMul U256.zero g1Generator) G1Proj.zero
#guard G1Proj.eq (G1Proj.scalarMul U256.one g1Generator) g1Generator
#guard G1Proj.eq (G1Proj.scalarMul (U256.ofNat 2) g1Generator) g1_2
#guard G1Proj.eq (G1Proj.scalarMul (U256.ofNat 3) g1Generator) g1_3
#guard G1Proj.eq (G1Proj.scalarMul (U256.ofNat 5) g1Generator) g1_5a
#guard G1Proj.eq (G1Proj.scalarMul (U256.ofNat 7) g1Generator)
  (G1Proj.add (G1Proj.scalarMul (U256.ofNat 3) g1Generator)
              (G1Proj.scalarMul (U256.ofNat 4) g1Generator))

-- Full 255-bit prime subgroup order KAT: `[r] G1 = O`
#guard (G1Proj.scalarMul subgroupOrderR g1Generator).z == Fq.zero
#guard G1Proj.eq (G1Proj.scalarMul subgroupOrderR g1Generator) G1Proj.zero

/-! ## Complete projective `G2` addition, doubling, and scalar multiplication KATs -/

private def g2_2 : G2Proj := G2Proj.double g2Generator
private def g2_3 : G2Proj := G2Proj.add g2Generator g2_2
private def g2_5a : G2Proj := G2Proj.add g2_2 g2_3
private def g2_5b : G2Proj := G2Proj.add g2_3 g2_2

#guard G2Proj.eq (G2Proj.add G2Proj.zero g2Generator) g2Generator
#guard G2Proj.eq (G2Proj.add g2Generator G2Proj.zero) g2Generator
#guard (G2Proj.add g2Generator (G2Proj.neg g2Generator)).z == Fq2.zero
#guard G2Proj.eq (G2Proj.add g2Generator (G2Proj.neg g2Generator)) G2Proj.zero
#guard G2Proj.eq (G2Proj.add g2Generator g2Generator) g2_2
#guard G2Proj.eq g2_5a g2_5b
#guard G2Proj.eq (G2Proj.scalarMul U256.zero g2Generator) G2Proj.zero
#guard G2Proj.eq (G2Proj.scalarMul U256.one g2Generator) g2Generator
#guard G2Proj.eq (G2Proj.scalarMul (U256.ofNat 2) g2Generator) g2_2
#guard G2Proj.eq (G2Proj.scalarMul (U256.ofNat 7) g2Generator)
  (G2Proj.add (G2Proj.scalarMul (U256.ofNat 3) g2Generator)
              (G2Proj.scalarMul (U256.ofNat 4) g2Generator))

/-! ## Axiom fences (standard axioms only, zero sorry/custom axioms) -/

/--
info: 'IxMP.Curve.Bls12381.G1Proj.canonical_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Curve.Bls12381.G1Proj.canonical_add

/--
info: 'IxMP.Curve.Bls12381.G1Proj.canonical_double' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Curve.Bls12381.G1Proj.canonical_double

/--
info: 'IxMP.Curve.Bls12381.G1Proj.onCurve_double' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Curve.Bls12381.G1Proj.onCurve_double

/--
info: 'IxMP.Curve.Bls12381.G1Proj.add_zero_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Curve.Bls12381.G1Proj.add_zero_left

/--
info: 'IxMP.Curve.Bls12381.G2Proj.canonical_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Curve.Bls12381.G2Proj.canonical_add

/--
info: 'IxMP.Curve.Bls12381.G2Proj.add_zero_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Curve.Bls12381.G2Proj.add_zero_left

end IxCCTests.IxMP.Bls12381G1Tests
