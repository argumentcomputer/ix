import IxMP.Curve.Bls12381G1

/-!
# Soundness and algebraic proofs for BLS12-381 `G1` and `G2` (`IxMP.Curve.Bls12381G1Proof`)

Proves canonicality preservation across all `G1Proj` and `G2Proj` operations (`zero`, `neg`,
`ctSelect`, RCB15 Algorithm 7 `add`, RCB15 Algorithm 9 `double`, constant-time `scalarMul`),
exact group identity/inverse/commutativity laws, and projective curve closure (`onCurve_double`)
via an integer congruence bridge `valZ` modulo `Fq.pNat`.
-/

set_option autoImplicit false

namespace IxMP.Curve.Bls12381

open IxMP.Fixed
open IxMP.Field.Bls12381

/-! ## Curve constants canonicality and `toVal` -/

theorem canonical_b2Fq : Fq.Canonical b2Fq :=
  Fq.canonical_add Fq.canonical_one Fq.canonical_one

theorem canonical_b4Fq : Fq.Canonical b4Fq :=
  Fq.canonical_add canonical_b2Fq canonical_b2Fq

theorem canonical_b12Fq : Fq.Canonical b12Fq :=
  Fq.canonical_add (Fq.canonical_add canonical_b4Fq canonical_b4Fq) canonical_b4Fq

theorem canonical_b4G2 : Fq2.Canonical b4G2 := ⟨canonical_b4Fq, canonical_b4Fq⟩
theorem canonical_b12G2 : Fq2.Canonical b12G2 := ⟨canonical_b12Fq, canonical_b12Fq⟩

theorem toVal_b2Fq : Fq.toVal b2Fq = 2 := by
  unfold b2Fq
  rw [Fq.toVal_add Fq.canonical_one Fq.canonical_one, Fq.toVal_one]
  decide

theorem toVal_b4Fq : Fq.toVal b4Fq = 4 := by
  unfold b4Fq
  rw [Fq.toVal_add canonical_b2Fq canonical_b2Fq, toVal_b2Fq]
  decide

theorem toVal_b12Fq : Fq.toVal b12Fq = 12 := by
  unfold b12Fq
  rw [Fq.toVal_add (Fq.canonical_add canonical_b4Fq canonical_b4Fq) canonical_b4Fq,
      Fq.toVal_add canonical_b4Fq canonical_b4Fq, toVal_b4Fq]
  decide

/-! ## `Int` congruence bridge (`valZ` modulo `Fq.pNat`) -/

private def pZ : Int := (Fq.pNat : Int)
private def valZ (a : U384) : Int := (Fq.toVal a : Int)

private theorem int_emod_congr_add {a a' b b' m : Int}
    (ha : a % m = a' % m) (hb : b % m = b' % m) : (a + b) % m = (a' + b') % m := by
  rw [Int.add_emod, ha, hb, ← Int.add_emod]

private theorem int_emod_congr_sub {a a' b b' m : Int}
    (ha : a % m = a' % m) (hb : b % m = b' % m) : (a - b) % m = (a' - b') % m := by
  rw [Int.sub_emod, ha, hb, ← Int.sub_emod]

private theorem int_emod_congr_mul {a a' b b' m : Int}
    (ha : a % m = a' % m) (hb : b % m = b' % m) : (a * b) % m = (a' * b') % m := by
  rw [Int.mul_emod, ha, hb, ← Int.mul_emod]

private theorem nat_mod_eq_of_int_emod {a b : Nat}
    (h : (a : Int) % pZ = (b : Int) % pZ) : a % Fq.pNat = b % Fq.pNat := by
  unfold pZ at h
  rw [← Int.natCast_emod, ← Int.natCast_emod] at h
  exact Int.ofNat.inj h

private theorem valZ_zero : valZ Fq.zero = 0 := by unfold valZ; rw [Fq.toVal_zero]; rfl
private theorem valZ_one : valZ Fq.one = 1 := by unfold valZ; rw [Fq.toVal_one]; rfl
private theorem valZ_b12 : valZ b12Fq = 12 := by unfold valZ; rw [toVal_b12Fq]; rfl

private theorem valZ_add {a b : U384} (ha : Fq.Canonical a) (hb : Fq.Canonical b) :
    valZ (Fq.add a b) % pZ = (valZ a + valZ b) % pZ := by
  unfold valZ pZ
  rw [Fq.toVal_add ha hb, Int.natCast_emod, Int.natCast_add, Int.emod_emod]

private theorem valZ_sub {a b : U384} (ha : Fq.Canonical a) (hb : Fq.Canonical b) :
    valZ (Fq.sub a b) % pZ = (valZ a - valZ b) % pZ := by
  unfold valZ pZ
  rw [Fq.toVal_sub ha hb, Int.natCast_emod, Int.emod_emod]
  have hlt : Fq.toVal b < Fq.pNat := Fq.toVal_lt b
  have hcast : ((Fq.toVal a + Fq.pNat - Fq.toVal b : Nat) : Int) =
      (Fq.toVal a : Int) - (Fq.toVal b : Int) + (Fq.pNat : Int) := by omega
  rw [hcast, Int.add_emod_right]

private theorem valZ_neg {a : U384} (ha : Fq.Canonical a) :
    valZ (Fq.neg a) % pZ = (-valZ a) % pZ := by
  have h := valZ_sub Fq.canonical_zero ha
  rw [valZ_zero, Int.zero_sub] at h
  exact h

private theorem valZ_mul (a : U384) {b : U384} (hb : Fq.Canonical b) :
    valZ (Fq.mul a b) % pZ = (valZ a * valZ b) % pZ := by
  unfold valZ pZ
  rw [Fq.toVal_mul a hb, Int.natCast_emod, Int.natCast_mul, Int.emod_emod]

private theorem valZ_sqr {a : U384} (ha : Fq.Canonical a) :
    valZ (Fq.sqr a) % pZ = (valZ a * valZ a) % pZ := by
  unfold valZ pZ
  rw [Fq.toVal_sqr ha, Int.natCast_emod, Int.natCast_mul, Int.emod_emod]

private theorem eq_of_valZ_emod {a b : U384} (ha : Fq.Canonical a) (hb : Fq.Canonical b)
    (h : valZ a % pZ = valZ b % pZ) : a = b := by
  have hnat := nat_mod_eq_of_int_emod h
  rw [Nat.mod_eq_of_lt (Fq.toVal_lt a), Nat.mod_eq_of_lt (Fq.toVal_lt b)] at hnat
  exact Fq.eq_of_toVal_eq ha hb hnat

/-! ## Core `Fq` and `Fq2` ring laws -/

private theorem fq_add_comm {a b : U384} (ha : Fq.Canonical a) (hb : Fq.Canonical b) :
    Fq.add a b = Fq.add b a :=
  Fq.eq_of_toVal_eq (Fq.canonical_add ha hb) (Fq.canonical_add hb ha)
    (by rw [Fq.toVal_add ha hb, Fq.toVal_add hb ha, Nat.add_comm])

private theorem fq_mul_comm {a b : U384} (ha : Fq.Canonical a) (hb : Fq.Canonical b) :
    Fq.mul a b = Fq.mul b a :=
  Fq.eq_of_toVal_eq (Fq.canonical_mul a hb) (Fq.canonical_mul b ha)
    (by rw [Fq.toVal_mul a hb, Fq.toVal_mul b ha, Nat.mul_comm])

private theorem fq_zero_add {a : U384} (ha : Fq.Canonical a) : Fq.add Fq.zero a = a :=
  Fq.eq_of_toVal_eq (Fq.canonical_add Fq.canonical_zero ha) ha
    (by rw [Fq.toVal_add Fq.canonical_zero ha, Fq.toVal_zero, Nat.zero_add,
            Nat.mod_eq_of_lt (Fq.toVal_lt a)])

private theorem fq_add_zero {a : U384} (ha : Fq.Canonical a) : Fq.add a Fq.zero = a :=
  (fq_add_comm ha Fq.canonical_zero).trans (fq_zero_add ha)

private theorem fq_zero_mul {a : U384} (ha : Fq.Canonical a) : Fq.mul Fq.zero a = Fq.zero :=
  Fq.eq_of_toVal_eq (Fq.canonical_mul Fq.zero ha) Fq.canonical_zero
    (by rw [Fq.toVal_mul Fq.zero ha, Fq.toVal_zero, Nat.zero_mul, Nat.zero_mod])

private theorem fq_mul_zero {a : U384} (ha : Fq.Canonical a) : Fq.mul a Fq.zero = Fq.zero :=
  (fq_mul_comm ha Fq.canonical_zero).trans (fq_zero_mul ha)

private theorem fq_one_mul {a : U384} (ha : Fq.Canonical a) : Fq.mul Fq.one a = a :=
  Fq.eq_of_toVal_eq (Fq.canonical_mul Fq.one ha) ha
    (by rw [Fq.toVal_mul Fq.one ha, Fq.toVal_one, Nat.one_mul, Nat.mod_eq_of_lt (Fq.toVal_lt a)])

private theorem fq_mul_one {a : U384} (ha : Fq.Canonical a) : Fq.mul a Fq.one = a :=
  (fq_mul_comm ha Fq.canonical_one).trans (fq_one_mul ha)

private theorem fq_sub_zero {a : U384} (ha : Fq.Canonical a) : Fq.sub a Fq.zero = a :=
  eq_of_valZ_emod (Fq.canonical_sub ha Fq.canonical_zero) ha
    (by rw [valZ_sub ha Fq.canonical_zero, valZ_zero, Int.sub_zero])

private theorem fq_add_sub_cancel {a b : U384} (ha : Fq.Canonical a) (hb : Fq.Canonical b) :
    Fq.sub (Fq.add a b) b = a :=
  eq_of_valZ_emod (Fq.canonical_sub (Fq.canonical_add ha hb) hb) ha (by
    rw [valZ_sub (Fq.canonical_add ha hb) hb]
    have h := int_emod_congr_sub (valZ_add ha hb) (rfl : valZ b % pZ = valZ b % pZ)
    rw [h]; congr 1; omega)

private theorem int_emod_congr_neg {a a' m : Int} (h : a % m = a' % m) :
    (-a) % m = (-a') % m := by
  have h0 := int_emod_congr_sub (rfl : (0 : Int) % m = 0 % m) h
  simpa only [Int.zero_sub] using h0

private theorem fq_neg_neg {a : U384} (ha : Fq.Canonical a) : Fq.neg (Fq.neg a) = a :=
  eq_of_valZ_emod (Fq.canonical_neg (Fq.canonical_neg ha)) ha (by
    rw [valZ_neg (Fq.canonical_neg ha), int_emod_congr_neg (valZ_neg ha), Int.neg_neg])

private theorem fq2_add_comm {a b : Fq2} (ha : Fq2.Canonical a) (hb : Fq2.Canonical b) :
    Fq2.add a b = Fq2.add b a := by
  unfold Fq2.add; rw [fq_add_comm ha.1 hb.1, fq_add_comm ha.2 hb.2]

private theorem fq2_zero_add {a : Fq2} (ha : Fq2.Canonical a) : Fq2.add Fq2.zero a = a := by
  cases a; unfold Fq2.add Fq2.zero; dsimp only; rw [fq_zero_add ha.1, fq_zero_add ha.2]

private theorem fq2_add_zero {a : Fq2} (ha : Fq2.Canonical a) : Fq2.add a Fq2.zero = a :=
  (fq2_add_comm ha Fq2.canonical_zero).trans (fq2_zero_add ha)

private theorem fq2_sub_zero {a : Fq2} (ha : Fq2.Canonical a) : Fq2.sub a Fq2.zero = a := by
  cases a; unfold Fq2.sub Fq2.zero; dsimp only; rw [fq_sub_zero ha.1, fq_sub_zero ha.2]

private theorem fq2_add_sub_cancel {a b : Fq2} (ha : Fq2.Canonical a) (hb : Fq2.Canonical b) :
    Fq2.sub (Fq2.add a b) b = a := by
  cases a; cases b; unfold Fq2.sub Fq2.add; dsimp only
  rw [fq_add_sub_cancel ha.1 hb.1, fq_add_sub_cancel ha.2 hb.2]

private theorem fq2_neg_neg {a : Fq2} (ha : Fq2.Canonical a) : Fq2.neg (Fq2.neg a) = a := by
  cases a; unfold Fq2.neg; dsimp only; rw [fq_neg_neg ha.1, fq_neg_neg ha.2]

private theorem valZ_fq2_mul {a b : Fq2} (ha : Fq2.Canonical a) (hb : Fq2.Canonical b) :
    valZ (Fq2.mul a b).c0 % pZ = (valZ a.c0 * valZ b.c0 - valZ a.c1 * valZ b.c1) % pZ ∧
    valZ (Fq2.mul a b).c1 % pZ = (valZ a.c0 * valZ b.c1 + valZ a.c1 * valZ b.c0) % pZ := by
  have ⟨h0, h1⟩ := Fq2.toVal_mul ha hb
  constructor
  · unfold valZ pZ
    rw [h0, Int.natCast_emod, Int.emod_emod]
    have hlt : Fq.toVal a.c1 * Fq.toVal b.c1 < Fq.pNat * Fq.pNat :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt (Fq.toVal_lt b.c1)))
        (Nat.mul_lt_mul_of_pos_right (Fq.toVal_lt a.c1) Fq.pNat_pos)
    have hcast : ((Fq.toVal a.c0 * Fq.toVal b.c0 + Fq.pNat * Fq.pNat -
        Fq.toVal a.c1 * Fq.toVal b.c1 : Nat) : Int) =
        (Fq.toVal a.c0 : Int) * (Fq.toVal b.c0 : Int) -
        (Fq.toVal a.c1 : Int) * (Fq.toVal b.c1 : Int) +
        (Fq.pNat : Int) * (Fq.pNat : Int) := by
      have hle : Fq.toVal a.c1 * Fq.toVal b.c1 ≤
          Fq.toVal a.c0 * Fq.toVal b.c0 + Fq.pNat * Fq.pNat := by omega
      rw [Int.ofNat_sub hle, Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
      omega
    rw [hcast, Int.add_mul_emod_self_right]
  · unfold valZ pZ
    rw [h1, Int.natCast_emod, Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.emod_emod]

private theorem fq2_zero_mul {a : Fq2} (ha : Fq2.Canonical a) : Fq2.mul Fq2.zero a = Fq2.zero := by
  have ⟨h0, h1⟩ := valZ_fq2_mul Fq2.canonical_zero ha
  rw [show Fq2.zero.c0 = Fq.zero from rfl, show Fq2.zero.c1 = Fq.zero from rfl,
      valZ_zero] at h0 h1
  simp only [Int.zero_mul, Int.sub_self, Int.add_zero] at h0 h1
  have hc := Fq2.canonical_mul Fq2.canonical_zero ha
  cases hm : Fq2.mul Fq2.zero a with | mk r0 r1 =>
  rw [hm] at h0 h1 hc; dsimp only at h0 h1 hc
  unfold Fq2.zero; congr 1
  · exact eq_of_valZ_emod hc.1 Fq.canonical_zero (by rw [h0, valZ_zero])
  · exact eq_of_valZ_emod hc.2 Fq.canonical_zero (by rw [h1, valZ_zero])

private theorem fq2_mul_zero {a : Fq2} (ha : Fq2.Canonical a) : Fq2.mul a Fq2.zero = Fq2.zero :=
  (Fq2.mul_comm ha Fq2.canonical_zero).trans (fq2_zero_mul ha)

private theorem fq2_one_mul {a : Fq2} (ha : Fq2.Canonical a) : Fq2.mul Fq2.one a = a := by
  have ⟨h0, h1⟩ := valZ_fq2_mul Fq2.canonical_one ha
  rw [show Fq2.one.c0 = Fq.one from rfl, show Fq2.one.c1 = Fq.zero from rfl,
      valZ_one, valZ_zero] at h0 h1
  simp only [Int.one_mul, Int.zero_mul, Int.sub_zero, Int.add_zero] at h0 h1
  have hc := Fq2.canonical_mul Fq2.canonical_one ha
  cases a with | mk a0 a1 =>
  cases hm : Fq2.mul Fq2.one ⟨a0, a1⟩ with | mk r0 r1 =>
  rw [hm] at h0 h1 hc; dsimp only at h0 h1 hc
  congr 1
  · exact eq_of_valZ_emod hc.1 ha.1 h0
  · exact eq_of_valZ_emod hc.2 ha.2 h1

private theorem fq2_mul_one {a : Fq2} (ha : Fq2.Canonical a) : Fq2.mul a Fq2.one = a :=
  (Fq2.mul_comm ha Fq2.canonical_one).trans (fq2_one_mul ha)

private theorem fq2_mul_assoc_int (a0 a1 b0 b1 c0 c1 : Int) :
    ((a0 * b0 - a1 * b1) * c0 - (a0 * b1 + a1 * b0) * c1 =
      a0 * (b0 * c0 - b1 * c1) - a1 * (b0 * c1 + b1 * c0)) ∧
    ((a0 * b0 - a1 * b1) * c1 + (a0 * b1 + a1 * b0) * c0 =
      a0 * (b0 * c1 + b1 * c0) + a1 * (b0 * c0 - b1 * c1)) := by
  constructor
  · simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]; omega
  · simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]; omega

private theorem fq2_mul_assoc {a b c : Fq2}
    (ha : Fq2.Canonical a) (hb : Fq2.Canonical b) (hc : Fq2.Canonical c) :
    Fq2.mul (Fq2.mul a b) c = Fq2.mul a (Fq2.mul b c) := by
  have hab := Fq2.canonical_mul ha hb
  have hbc := Fq2.canonical_mul hb hc
  have hL := valZ_fq2_mul hab hc
  have hR := valZ_fq2_mul ha hbc
  have hAB := valZ_fq2_mul ha hb
  have hBC := valZ_fq2_mul hb hc
  have hInt := fq2_mul_assoc_int (valZ a.c0) (valZ a.c1) (valZ b.c0) (valZ b.c1)
    (valZ c.c0) (valZ c.c1)
  have hcL := Fq2.canonical_mul hab hc
  have hcR := Fq2.canonical_mul ha hbc
  have e0 : valZ (Fq2.mul (Fq2.mul a b) c).c0 % pZ =
      valZ (Fq2.mul a (Fq2.mul b c)).c0 % pZ := by
    rw [hL.1, hR.1]
    have l1 := int_emod_congr_sub
      (int_emod_congr_mul hAB.1 (rfl : valZ c.c0 % pZ = valZ c.c0 % pZ))
      (int_emod_congr_mul hAB.2 (rfl : valZ c.c1 % pZ = valZ c.c1 % pZ))
    have r1 := int_emod_congr_sub
      (int_emod_congr_mul (rfl : valZ a.c0 % pZ = valZ a.c0 % pZ) hBC.1)
      (int_emod_congr_mul (rfl : valZ a.c1 % pZ = valZ a.c1 % pZ) hBC.2)
    rw [l1, r1, hInt.1]
  have e1 : valZ (Fq2.mul (Fq2.mul a b) c).c1 % pZ =
      valZ (Fq2.mul a (Fq2.mul b c)).c1 % pZ := by
    rw [hL.2, hR.2]
    have l1 := int_emod_congr_add
      (int_emod_congr_mul hAB.1 (rfl : valZ c.c1 % pZ = valZ c.c1 % pZ))
      (int_emod_congr_mul hAB.2 (rfl : valZ c.c0 % pZ = valZ c.c0 % pZ))
    have r1 := int_emod_congr_add
      (int_emod_congr_mul (rfl : valZ a.c0 % pZ = valZ a.c0 % pZ) hBC.2)
      (int_emod_congr_mul (rfl : valZ a.c1 % pZ = valZ a.c1 % pZ) hBC.1)
    rw [l1, r1, hInt.2]
  cases hmL : Fq2.mul (Fq2.mul a b) c with | mk l0 l1 =>
  cases hmR : Fq2.mul a (Fq2.mul b c) with | mk r0 r1 =>
  rw [hmL] at e0 e1 hcL; rw [hmR] at e0 e1 hcR; dsimp only at e0 e1 hcL hcR
  congr 1
  · exact eq_of_valZ_emod hcL.1 hcR.1 e0
  · exact eq_of_valZ_emod hcL.2 hcR.2 e1

private theorem fq2_sqr_neg {a : Fq2} (ha : Fq2.Canonical a) :
    Fq2.sqr (Fq2.neg a) = Fq2.sqr a := by
  rw [Fq2.sqr_eq_mul (Fq2.canonical_neg ha), Fq2.sqr_eq_mul ha]
  have hneg := Fq2.canonical_neg ha
  have hL := valZ_fq2_mul hneg hneg
  have hR := valZ_fq2_mul ha ha
  have hcL := Fq2.canonical_mul hneg hneg
  have hcR := Fq2.canonical_mul ha ha
  have h0n : valZ (Fq2.neg a).c0 % pZ = (-valZ a.c0) % pZ := valZ_neg ha.1
  have h1n : valZ (Fq2.neg a).c1 % pZ = (-valZ a.c1) % pZ := valZ_neg ha.2
  have e0 : valZ (Fq2.mul (Fq2.neg a) (Fq2.neg a)).c0 % pZ = valZ (Fq2.mul a a).c0 % pZ := by
    rw [hL.1, hR.1]
    have h := int_emod_congr_sub (int_emod_congr_mul h0n h0n) (int_emod_congr_mul h1n h1n)
    rw [h, Int.neg_mul_neg, Int.neg_mul_neg]
  have e1 : valZ (Fq2.mul (Fq2.neg a) (Fq2.neg a)).c1 % pZ = valZ (Fq2.mul a a).c1 % pZ := by
    rw [hL.2, hR.2]
    have h := int_emod_congr_add (int_emod_congr_mul h0n h1n) (int_emod_congr_mul h1n h0n)
    rw [h, Int.neg_mul_neg, Int.neg_mul_neg]
  cases hmL : Fq2.mul (Fq2.neg a) (Fq2.neg a) with | mk l0 l1 =>
  cases hmR : Fq2.mul a a with | mk r0 r1 =>
  rw [hmL] at e0 e1 hcL; rw [hmR] at e0 e1 hcR; dsimp only at e0 e1 hcL hcR
  congr 1
  · exact eq_of_valZ_emod hcL.1 hcR.1 e0
  · exact eq_of_valZ_emod hcL.2 hcR.2 e1

/-! ## `G1Proj` Canonicality and Group / Curve Proofs -/

namespace G1Proj

theorem canonical_zero : Canonical zero :=
  ⟨Fq.canonical_zero, Fq.canonical_one, Fq.canonical_zero⟩

theorem canonical_neg {P : G1Proj} (hP : Canonical P) : Canonical (neg P) :=
  ⟨hP.1, Fq.canonical_neg hP.2.1, hP.2.2⟩

theorem canonical_ctSelect (c : Bool) {a b : G1Proj}
    (ha : Canonical a) (hb : Canonical b) : Canonical (ctSelect (ctMask c) a b) := by
  cases c with
  | true =>
    unfold ctSelect Canonical
    rw [U384.ctSelect_true, U384.ctSelect_true, U384.ctSelect_true]
    exact ha
  | false =>
    unfold ctSelect Canonical
    rw [U384.ctSelect_false, U384.ctSelect_false, U384.ctSelect_false]
    exact hb

theorem canonical_add {P Q : G1Proj} (_hP : Canonical P) (hQ : Canonical Q) :
    Canonical (add P Q) := by
  unfold add Canonical; dsimp only
  have ht0 := Fq.canonical_mul P.x hQ.1
  have ht1 := Fq.canonical_mul P.y hQ.2.1
  have ht2 := Fq.canonical_mul P.z hQ.2.2
  have ht3 := Fq.canonical_sub
    (Fq.canonical_mul (Fq.add P.x P.y) (Fq.canonical_add hQ.1 hQ.2.1))
    (Fq.canonical_add ht0 ht1)
  have ht4 := Fq.canonical_sub
    (Fq.canonical_mul (Fq.add P.y P.z) (Fq.canonical_add hQ.2.1 hQ.2.2))
    (Fq.canonical_add ht1 ht2)
  have hy3 := Fq.canonical_sub
    (Fq.canonical_mul (Fq.add P.x P.z) (Fq.canonical_add hQ.1 hQ.2.2))
    (Fq.canonical_add ht0 ht2)
  have ht0' := Fq.canonical_add (Fq.canonical_add ht0 ht0) ht0
  have ht2' := Fq.canonical_mul b12Fq ht2
  have hz3' := Fq.canonical_add ht1 ht2'
  have ht1' := Fq.canonical_sub ht1 ht2'
  have hy3' := Fq.canonical_mul b12Fq hy3
  exact ⟨Fq.canonical_sub (Fq.canonical_mul _ ht1') (Fq.canonical_mul _ hy3'),
         Fq.canonical_add (Fq.canonical_mul _ hz3') (Fq.canonical_mul _ ht0'),
         Fq.canonical_add (Fq.canonical_mul _ ht4) (Fq.canonical_mul _ ht3)⟩

theorem canonical_double {P : G1Proj} (hP : Canonical P) : Canonical (double P) := by
  unfold double Canonical; dsimp only
  let t0 := Fq.sqr P.y
  let z3a := Fq.add t0 t0
  let z3b := Fq.add z3a z3a
  let z3c := Fq.add z3b z3b
  let t1 := Fq.mul P.y P.z
  let t2 := Fq.mul b12Fq (Fq.sqr P.z)
  let t2b := Fq.add (Fq.add t2 t2) t2
  let t0b := Fq.sub t0 t2b
  have ht0 : Fq.Canonical t0 := Fq.canonical_sqr hP.2.1
  have hz3c : Fq.Canonical z3c :=
    Fq.canonical_add (Fq.canonical_add (Fq.canonical_add ht0 ht0) (Fq.canonical_add ht0 ht0))
      (Fq.canonical_add (Fq.canonical_add ht0 ht0) (Fq.canonical_add ht0 ht0))
  have ht2 : Fq.Canonical t2 := Fq.canonical_mul b12Fq (Fq.canonical_sqr hP.2.2)
  have hx3 := Fq.canonical_mul t2 hz3c
  have hy3 := Fq.canonical_add ht0 ht2
  have hz3 := Fq.canonical_mul t1 hz3c
  have hy3' := Fq.canonical_add hx3 (Fq.canonical_mul t0b hy3)
  have ht1' := Fq.canonical_mul P.x hP.2.1
  have hx3' := Fq.canonical_mul t0b ht1'
  exact ⟨Fq.canonical_add hx3' hx3', hy3', hz3⟩

theorem canonical_scalarMulLoop (k : U256) {P acc : G1Proj}
    (hP : Canonical P) (hacc : Canonical acc) (n : Nat) :
    Canonical (scalarMulLoop k P acc n) := by
  induction n generalizing acc with
  | zero => exact hacc
  | succ n ih =>
    unfold scalarMulLoop
    have hdbl := canonical_double hacc
    have hsum := canonical_add hdbl hP
    exact ih (canonical_ctSelect (u256Bit k n) hsum hdbl)

theorem canonical_scalarMul (k : U256) {P : G1Proj} (hP : Canonical P) :
    Canonical (scalarMul k P) :=
  canonical_scalarMulLoop k hP canonical_zero 256

theorem neg_neg {P : G1Proj} (hP : Canonical P) : neg (neg P) = P := by
  cases P; unfold neg; dsimp only; rw [fq_neg_neg hP.2.1]

theorem onCurve_zero : onCurve zero := by
  refine ⟨canonical_zero, ?_⟩
  unfold zero; dsimp only
  rw [Fq.toVal_zero, Fq.toVal_one]

theorem onCurve_neg {P : G1Proj} (hP : onCurve P) : onCurve (neg P) := by
  refine ⟨canonical_neg hP.1, ?_⟩
  unfold neg; dsimp only
  apply nat_mod_eq_of_int_emod
  have hcurve : (valZ P.y * valZ P.y * valZ P.z) % pZ =
      (valZ P.x * valZ P.x * valZ P.x + 4 * valZ P.z * valZ P.z * valZ P.z) % pZ := by
    have h := congrArg (fun n : Nat => (n : Int)) hP.2
    unfold valZ pZ
    simp only [Int.natCast_emod, Int.natCast_add, Int.natCast_mul] at h ⊢
    exact h
  have hneg := valZ_neg hP.1.2.1
  have hLHS : (valZ (Fq.neg P.y) * valZ (Fq.neg P.y) * valZ P.z) % pZ =
      (valZ P.y * valZ P.y * valZ P.z) % pZ := by
    have h1 := int_emod_congr_mul (int_emod_congr_mul hneg hneg)
      (rfl : valZ P.z % pZ = valZ P.z % pZ)
    rw [h1, Int.neg_mul_neg]
  unfold valZ pZ at hLHS hcurve
  simp only [Int.natCast_add, Int.natCast_mul]
  exact hLHS.trans hcurve

theorem double_zero : double zero = zero := by
  unfold double zero; dsimp only
  have h1sq : Fq.sqr Fq.one = Fq.one := by
    rw [Fq.sqr_eq_mul Fq.canonical_one, fq_one_mul Fq.canonical_one]
  have h0sq : Fq.sqr Fq.zero = Fq.zero := by
    rw [Fq.sqr_eq_mul Fq.canonical_zero, fq_zero_mul Fq.canonical_zero]
  have hz8C : Fq.Canonical (Fq.add (Fq.add (Fq.add Fq.one Fq.one) (Fq.add Fq.one Fq.one))
      (Fq.add (Fq.add Fq.one Fq.one) (Fq.add Fq.one Fq.one))) :=
    Fq.canonical_add (Fq.canonical_add canonical_b2Fq canonical_b2Fq)
      (Fq.canonical_add canonical_b2Fq canonical_b2Fq)
  rw [h1sq, h0sq, fq_mul_zero Fq.canonical_one, fq_mul_zero canonical_b12Fq,
      fq_zero_mul hz8C, fq_add_zero Fq.canonical_one,
      fq_zero_add Fq.canonical_zero, fq_zero_add Fq.canonical_zero,
      fq_sub_zero Fq.canonical_one,
      fq_one_mul Fq.canonical_one, fq_zero_add Fq.canonical_one,
      fq_zero_mul Fq.canonical_one, fq_one_mul Fq.canonical_zero,
      fq_zero_add Fq.canonical_zero]

theorem add_comm {P Q : G1Proj} (hP : Canonical P) (hQ : Canonical Q) :
    add P Q = add Q P := by
  unfold add; dsimp only
  rw [fq_mul_comm hP.1 hQ.1, fq_mul_comm hP.2.1 hQ.2.1, fq_mul_comm hP.2.2 hQ.2.2,
      fq_mul_comm (Fq.canonical_add hP.1 hP.2.1) (Fq.canonical_add hQ.1 hQ.2.1),
      fq_mul_comm (Fq.canonical_add hP.2.1 hP.2.2) (Fq.canonical_add hQ.2.1 hQ.2.2),
      fq_mul_comm (Fq.canonical_add hP.1 hP.2.2) (Fq.canonical_add hQ.1 hQ.2.2)]

theorem add_zero_left {P : G1Proj} (hP : Canonical P) : ProjEq (add zero P) P := by
  have heq : add zero P = ⟨Fq.mul P.x P.y, Fq.mul P.y P.y, Fq.mul P.y P.z⟩ := by
    unfold add zero; dsimp only
    rw [fq_zero_mul hP.1, fq_one_mul hP.2.1, fq_zero_mul hP.2.2,
        fq_zero_add Fq.canonical_one, fq_one_mul (Fq.canonical_add hP.1 hP.2.1),
        fq_zero_add hP.2.1, fq_add_sub_cancel hP.1 hP.2.1,
        fq_add_zero Fq.canonical_one, fq_one_mul (Fq.canonical_add hP.2.1 hP.2.2),
        fq_add_zero hP.2.1, fq_add_comm hP.2.1 hP.2.2, fq_add_sub_cancel hP.2.2 hP.2.1,
        fq_zero_add Fq.canonical_zero, fq_zero_mul (Fq.canonical_add hP.1 hP.2.2),
        fq_sub_zero Fq.canonical_zero,
        fq_mul_zero canonical_b12Fq, fq_add_zero hP.2.1, fq_sub_zero hP.2.1,
        fq_mul_zero hP.2.2, fq_sub_zero (Fq.canonical_mul P.x hP.2.1),
        fq_zero_add Fq.canonical_zero,
        fq_mul_zero Fq.canonical_zero, fq_add_zero (Fq.canonical_mul P.y hP.2.1),
        fq_zero_mul hP.1, fq_add_zero (Fq.canonical_mul P.y hP.2.2)]
  rw [heq]
  unfold ProjEq; dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [Fq.toVal_mul P.x hP.2.1, Fq.toVal_mul P.y hP.2.2, Nat.mod_mul_mod, Nat.mul_mod_mod]
    congr 1; ac_rfl
  · rw [Fq.toVal_mul P.y hP.2.1, Fq.toVal_mul P.y hP.2.2, Nat.mod_mul_mod, Nat.mul_mod_mod]
    congr 1; ac_rfl
  · rw [Fq.toVal_mul P.x hP.2.1, Fq.toVal_mul P.y hP.2.1, Nat.mod_mul_mod, Nat.mul_mod_mod]
    congr 1; ac_rfl

theorem add_zero_right {P : G1Proj} (hP : Canonical P) : ProjEq (add P zero) P := by
  rw [add_comm hP canonical_zero]; exact add_zero_left hP

private theorem double_poly_id (u v : Int) :
    ((u - 9 * v) * (u + 3 * v) + 24 * u * v) * ((u - 9 * v) * (u + 3 * v) + 24 * u * v) =
      (u - v) * ((u - 9 * v) * (u - 9 * v) * (u - 9 * v)) + 64 * (u * u * u) * v := by
  let u4 := u * u * u * u
  let u3v := u * u * u * v
  let u2v2 := u * u * v * v
  let uv3 := u * v * v * v
  let v4 := v * v * v * v
  have m1 : (u * u) * (u * u) = u4 := by dsimp only [u4]; ac_rfl
  have m2 : (u * u) * (u * v) = u3v := by dsimp only [u3v]; ac_rfl
  have m3 : (u * v) * (u * u) = u3v := by dsimp only [u3v]; ac_rfl
  have m4 : (u * u) * (v * v) = u2v2 := by dsimp only [u2v2]; ac_rfl
  have m5 : (v * v) * (u * u) = u2v2 := by dsimp only [u2v2]; ac_rfl
  have m6 : (u * v) * (u * v) = u2v2 := by dsimp only [u2v2]; ac_rfl
  have m7 : (u * v) * (v * v) = uv3 := by dsimp only [uv3]; ac_rfl
  have m8 : (v * v) * (u * v) = uv3 := by dsimp only [uv3]; ac_rfl
  have m9 : (v * v) * (v * v) = v4 := by dsimp only [v4]; ac_rfl
  have hY : (u - 9 * v) * (u + 3 * v) + 24 * u * v =
      u * u + 18 * (u * v) - 27 * (v * v) := by
    have e1 : u * (3 * v) = 3 * (u * v) := by ac_rfl
    have e2 : (9 * v) * u = 9 * (u * v) := by ac_rfl
    have e3 : (9 * v) * (3 * v) = 27 * (v * v) := by change _ = (9 * 3) * (v * v); ac_rfl
    have e4 : 24 * u * v = 24 * (u * v) := by ac_rfl
    simp only [Int.sub_mul, Int.mul_add]
    rw [e1, e2, e3, e4]; omega
  have hLHS : (u * u + 18 * (u * v) - 27 * (v * v)) * (u * u + 18 * (u * v) - 27 * (v * v)) =
      u4 + 36 * u3v + 270 * u2v2 - 972 * uv3 + 729 * v4 := by
    simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]
    have c1 : (u * u) * (18 * (u * v)) = 18 * u3v := by dsimp only [u3v]; ac_rfl
    have c2 : (u * u) * (27 * (v * v)) = 27 * u2v2 := by dsimp only [u2v2]; ac_rfl
    have c3 : (18 * (u * v)) * (u * u) = 18 * u3v := by dsimp only [u3v]; ac_rfl
    have c4 : (18 * (u * v)) * (18 * (u * v)) = 324 * u2v2 := by
      dsimp only [u2v2]; change _ = (18 * 18) * (u * u * v * v); ac_rfl
    have c5 : (18 * (u * v)) * (27 * (v * v)) = 486 * uv3 := by
      dsimp only [uv3]; change _ = (18 * 27) * (u * v * v * v); ac_rfl
    have c6 : (27 * (v * v)) * (u * u) = 27 * u2v2 := by dsimp only [u2v2]; ac_rfl
    have c7 : (27 * (v * v)) * (18 * (u * v)) = 486 * uv3 := by
      dsimp only [uv3]; change _ = (27 * 18) * (u * v * v * v); ac_rfl
    have c8 : (27 * (v * v)) * (27 * (v * v)) = 729 * v4 := by
      dsimp only [v4]; change _ = (27 * 27) * (v * v * v * v); ac_rfl
    rw [m1, c1, c2, c3, c4, c5, c6, c7, c8]; omega
  have hSq : (u - 9 * v) * (u - 9 * v) = u * u - 18 * (u * v) + 81 * (v * v) := by
    have e1 : u * (9 * v) = 9 * (u * v) := by ac_rfl
    have e2 : (9 * v) * u = 9 * (u * v) := by ac_rfl
    have e3 : (9 * v) * (9 * v) = 81 * (v * v) := by change _ = (9 * 9) * (v * v); ac_rfl
    simp only [Int.sub_mul, Int.mul_sub]
    rw [e1, e2, e3]; omega
  have hCub : (u * u - 18 * (u * v) + 81 * (v * v)) * (u - 9 * v) =
      u * u * u - 27 * (u * u * v) + 243 * (u * v * v) - 729 * (v * v * v) := by
    simp only [Int.add_mul, Int.sub_mul, Int.mul_sub]
    have d1 : (u * u) * (9 * v) = 9 * (u * u * v) := by ac_rfl
    have d2 : (18 * (u * v)) * u = 18 * (u * u * v) := by ac_rfl
    have d3 : (18 * (u * v)) * (9 * v) = 162 * (u * v * v) := by
      change _ = (18 * 9) * (u * v * v); ac_rfl
    have d4 : (81 * (v * v)) * u = 81 * (u * v * v) := by ac_rfl
    have d5 : (81 * (v * v)) * (9 * v) = 729 * (v * v * v) := by
      change _ = (81 * 9) * (v * v * v); ac_rfl
    rw [d1, d2, d3, d4, d5]; omega
  have hRHS : (u - v) * (u * u * u - 27 * (u * u * v) + 243 * (u * v * v) - 729 * (v * v * v)) =
      u4 - 28 * u3v + 270 * u2v2 - 972 * uv3 + 729 * v4 := by
    simp only [Int.sub_mul, Int.mul_add, Int.mul_sub]
    have f1 : u * (u * u * u) = u4 := by dsimp only [u4]; ac_rfl
    have f2 : u * (27 * (u * u * v)) = 27 * u3v := by dsimp only [u3v]; ac_rfl
    have f3 : u * (243 * (u * v * v)) = 243 * u2v2 := by dsimp only [u2v2]; ac_rfl
    have f4 : u * (729 * (v * v * v)) = 729 * uv3 := by dsimp only [uv3]; ac_rfl
    have f5 : v * (u * u * u) = u3v := by dsimp only [u3v]; ac_rfl
    have f6 : v * (27 * (u * u * v)) = 27 * u2v2 := by dsimp only [u2v2]; ac_rfl
    have f7 : v * (243 * (u * v * v)) = 243 * uv3 := by dsimp only [uv3]; ac_rfl
    have f8 : v * (729 * (v * v * v)) = 729 * v4 := by dsimp only [v4]; ac_rfl
    rw [f1, f2, f3, f4, f5, f6, f7, f8]; omega
  rw [hY, hLHS, hSq, hCub, hRHS]
  have h64 : 64 * (u * u * u) * v = 64 * u3v := by dsimp only [u3v]; ac_rfl
  rw [h64]; omega

theorem onCurve_double {P : G1Proj} (hP : onCurve P) : onCurve (double P) := by
  refine ⟨canonical_double hP.1, ?_⟩
  have hcan := hP.1
  let x := valZ P.x
  let y := valZ P.y
  let z := valZ P.z
  let u := y * y
  let v := 4 * (z * z)
  have hX3 : valZ (double P).x % pZ = (2 * x * y * (u - 9 * v)) % pZ := by
    unfold double; dsimp only
    have ht0C := Fq.canonical_sqr hcan.2.1
    have ht2C := Fq.canonical_mul b12Fq (Fq.canonical_sqr hcan.2.2)
    have ht2bC := Fq.canonical_add (Fq.canonical_add ht2C ht2C) ht2C
    have ht1C := Fq.canonical_mul P.x hcan.2.1
    let t0b := Fq.sub (Fq.sqr P.y)
      (Fq.add (Fq.add (Fq.mul b12Fq (Fq.sqr P.z)) (Fq.mul b12Fq (Fq.sqr P.z)))
        (Fq.mul b12Fq (Fq.sqr P.z)))
    have hx3aC := Fq.canonical_mul t0b ht1C
    have ht0 : valZ (Fq.sqr P.y) % pZ = u % pZ := valZ_sqr hcan.2.1
    have ht2 : valZ (Fq.mul b12Fq (Fq.sqr P.z)) % pZ = (3 * v) % pZ := by
      rw [valZ_mul b12Fq (Fq.canonical_sqr hcan.2.2), valZ_b12]
      have h := int_emod_congr_mul (rfl : (12 : Int) % pZ = 12 % pZ) (valZ_sqr hcan.2.2)
      rw [h]; congr 1; change (3 * 4) * (z * z) = 3 * (4 * (z * z)); ac_rfl
    have ht2b : valZ (Fq.add (Fq.add (Fq.mul b12Fq (Fq.sqr P.z)) (Fq.mul b12Fq (Fq.sqr P.z)))
        (Fq.mul b12Fq (Fq.sqr P.z))) % pZ = (9 * v) % pZ := by
      rw [valZ_add (Fq.canonical_add ht2C ht2C) ht2C]
      have h1 := int_emod_congr_add (valZ_add ht2C ht2C) ht2
      have h2 := int_emod_congr_add (int_emod_congr_add ht2 ht2) (rfl : (3 * v) % pZ = (3 * v) % pZ)
      rw [h1, h2]; congr 1; omega
    have ht0b : valZ (Fq.sub (Fq.sqr P.y)
        (Fq.add (Fq.add (Fq.mul b12Fq (Fq.sqr P.z)) (Fq.mul b12Fq (Fq.sqr P.z)))
          (Fq.mul b12Fq (Fq.sqr P.z)))) % pZ = (u - 9 * v) % pZ := by
      rw [valZ_sub ht0C ht2bC]
      exact int_emod_congr_sub ht0 ht2b
    have ht1 : valZ (Fq.mul P.x P.y) % pZ = (x * y) % pZ := valZ_mul P.x hcan.2.1
    have hx3a : valZ (Fq.mul t0b (Fq.mul P.x P.y)) % pZ = ((u - 9 * v) * (x * y)) % pZ := by
      rw [valZ_mul t0b ht1C]
      exact int_emod_congr_mul ht0b ht1
    rw [valZ_add hx3aC hx3aC]
    have hfin := int_emod_congr_add hx3a hx3a
    rw [hfin]; congr 1
    rw [← Int.two_mul]; ac_rfl
  have hY3 : valZ (double P).y % pZ = ((u - 9 * v) * (u + 3 * v) + 24 * u * v) % pZ := by
    unfold double; dsimp only
    let t0 := Fq.sqr P.y
    let z3a := Fq.add t0 t0
    let z3b := Fq.add z3a z3a
    let z3c := Fq.add z3b z3b
    let t2 := Fq.mul b12Fq (Fq.sqr P.z)
    let y3a := Fq.add t0 t2
    let t2b := Fq.add (Fq.add t2 t2) t2
    let t0b := Fq.sub t0 t2b
    have ht0C : Fq.Canonical t0 := Fq.canonical_sqr hcan.2.1
    have hz3aC : Fq.Canonical z3a := Fq.canonical_add ht0C ht0C
    have hz3bC : Fq.Canonical z3b := Fq.canonical_add hz3aC hz3aC
    have hz3cC : Fq.Canonical z3c := Fq.canonical_add hz3bC hz3bC
    have ht2C : Fq.Canonical t2 := Fq.canonical_mul b12Fq (Fq.canonical_sqr hcan.2.2)
    have hx3C : Fq.Canonical (Fq.mul t2 z3c) := Fq.canonical_mul t2 hz3cC
    have hy3aC : Fq.Canonical y3a := Fq.canonical_add ht0C ht2C
    have ht2bC : Fq.Canonical t2b := Fq.canonical_add (Fq.canonical_add ht2C ht2C) ht2C
    have ht0 : valZ t0 % pZ = u % pZ := valZ_sqr hcan.2.1
    have hz3c : valZ z3c % pZ = (8 * u) % pZ := by
      have h2 : valZ z3a % pZ = (2 * u) % pZ := by
        rw [valZ_add ht0C ht0C, int_emod_congr_add ht0 ht0]; congr 1; omega
      have h4 : valZ z3b % pZ = (4 * u) % pZ := by
        rw [valZ_add hz3aC hz3aC, int_emod_congr_add h2 h2]; congr 1; omega
      rw [valZ_add hz3bC hz3bC, int_emod_congr_add h4 h4]; congr 1; omega
    have ht2 : valZ t2 % pZ = (3 * v) % pZ := by
      rw [valZ_mul b12Fq (Fq.canonical_sqr hcan.2.2), valZ_b12]
      have h := int_emod_congr_mul (rfl : (12 : Int) % pZ = 12 % pZ) (valZ_sqr hcan.2.2)
      rw [h]; congr 1; change (3 * 4) * (z * z) = 3 * (4 * (z * z)); ac_rfl
    have hx3 : valZ (Fq.mul t2 z3c) % pZ = (24 * u * v) % pZ := by
      rw [valZ_mul t2 hz3cC, int_emod_congr_mul ht2 hz3c]; congr 1
      change (3 * v) * (8 * u) = (3 * 8) * u * v; ac_rfl
    have hy3a : valZ y3a % pZ = (u + 3 * v) % pZ := by
      rw [valZ_add ht0C ht2C]; exact int_emod_congr_add ht0 ht2
    have ht2b : valZ t2b % pZ = (9 * v) % pZ := by
      rw [valZ_add (Fq.canonical_add ht2C ht2C) ht2C]
      have h1 := int_emod_congr_add (valZ_add ht2C ht2C) ht2
      have h2 := int_emod_congr_add (int_emod_congr_add ht2 ht2) (rfl : (3 * v) % pZ = (3 * v) % pZ)
      rw [h1, h2]; congr 1; omega
    have ht0b : valZ t0b % pZ = (u - 9 * v) % pZ := by
      rw [valZ_sub ht0C ht2bC]; exact int_emod_congr_sub ht0 ht2b
    have hprod : valZ (Fq.mul t0b y3a) % pZ = ((u - 9 * v) * (u + 3 * v)) % pZ := by
      rw [valZ_mul t0b hy3aC]; exact int_emod_congr_mul ht0b hy3a
    rw [valZ_add hx3C (Fq.canonical_mul t0b hy3aC), int_emod_congr_add hx3 hprod]
    congr 1; exact Int.add_comm _ _
  have hZ3 : valZ (double P).z % pZ = (8 * (y * y * y) * z) % pZ := by
    unfold double; dsimp only
    have ht0C := Fq.canonical_sqr hcan.2.1
    have hz3aC := Fq.canonical_add ht0C ht0C
    have hz3bC := Fq.canonical_add hz3aC hz3aC
    have hz3cC := Fq.canonical_add hz3bC hz3bC
    have ht0 : valZ (Fq.sqr P.y) % pZ = u % pZ := valZ_sqr hcan.2.1
    have hz3c : valZ (Fq.add (Fq.add (Fq.add (Fq.sqr P.y) (Fq.sqr P.y))
        (Fq.add (Fq.sqr P.y) (Fq.sqr P.y)))
        (Fq.add (Fq.add (Fq.sqr P.y) (Fq.sqr P.y))
          (Fq.add (Fq.sqr P.y) (Fq.sqr P.y)))) % pZ = (8 * u) % pZ := by
      have h2 : valZ (Fq.add (Fq.sqr P.y) (Fq.sqr P.y)) % pZ = (2 * u) % pZ := by
        rw [valZ_add ht0C ht0C, int_emod_congr_add ht0 ht0]; congr 1; omega
      have h4 : valZ (Fq.add (Fq.add (Fq.sqr P.y) (Fq.sqr P.y))
          (Fq.add (Fq.sqr P.y) (Fq.sqr P.y))) % pZ = (4 * u) % pZ := by
        rw [valZ_add hz3aC hz3aC, int_emod_congr_add h2 h2]; congr 1; omega
      rw [valZ_add hz3bC hz3bC, int_emod_congr_add h4 h4]; congr 1; omega
    have ht1 : valZ (Fq.mul P.y P.z) % pZ = (y * z) % pZ := valZ_mul P.y hcan.2.2
    rw [valZ_mul _ hz3cC, int_emod_congr_mul ht1 hz3c]; congr 1
    simp only [u]
    rw [Int.mul_comm (y * z) (8 * (y * y)), Int.mul_assoc 8 (y * y) (y * z),
        ← Int.mul_assoc (y * y) y z, Int.mul_assoc 8 (y * y * y) z]
  have hcurve : (x * x * x) % pZ = ((u - v) * z) % pZ := by
    have h := congrArg (fun n : Nat => (n : Int)) hP.2
    unfold pZ
    simp only [Int.natCast_emod, Int.natCast_add, Int.natCast_mul] at h
    have hsub := int_emod_congr_sub h (rfl : (v * z) % pZ = (v * z) % pZ)
    have hL : (y * y * z - v * z) = (u - v) * z := by rw [Int.sub_mul]
    have hR : (x * x * x + 4 * z * z * z - v * z) = x * x * x := by
      have hvz : v * z = 4 * z * z * z := by simp only [v, Int.mul_assoc]
      rw [hvz]; omega
    exact (by rw [← hR, ← hL]; exact hsub.symm)
  apply nat_mod_eq_of_int_emod
  let Yp := (u - 9 * v) * (u + 3 * v) + 24 * u * v
  let A := u - 9 * v
  let S := 8 * (y * y * y) * z
  have hL : (valZ (double P).y * valZ (double P).y * valZ (double P).z) % pZ =
      (S * (Yp * Yp)) % pZ := by
    rw [int_emod_congr_mul (int_emod_congr_mul hY3 hY3) hZ3]
    congr 1; rw [Int.mul_comm (Yp * Yp) S]
  have hXcube : (valZ (double P).x * valZ (double P).x * valZ (double P).x) % pZ =
      (S * ((u - v) * (A * A * A))) % pZ := by
    rw [int_emod_congr_mul (int_emod_congr_mul hX3 hX3) hX3]
    have hfac : (2 * x * y * A) * (2 * x * y * A) * (2 * x * y * A) =
        (8 * (y * y * y) * (A * A * A)) * (x * x * x) := by
      change _ = ((2 * 2 * 2) * (y * y * y) * (A * A * A)) * (x * x * x); ac_rfl
    rw [hfac, int_emod_congr_mul (rfl : (8 * (y * y * y) * (A * A * A)) % pZ = _) hcurve]
    congr 1; change _ = (8 * (y * y * y) * z) * ((u - v) * (A * A * A)); ac_rfl
  have hZcube : (4 * valZ (double P).z * valZ (double P).z * valZ (double P).z) % pZ =
      (S * (64 * (u * u * u) * v)) % pZ := by
    rw [int_emod_congr_mul (int_emod_congr_mul
      (int_emod_congr_mul (rfl : (4 : Int) % pZ = 4 % pZ) hZ3) hZ3) hZ3]
    congr 1
    change 4 * (8 * (y * y * y) * z) * (8 * (y * y * y) * z) * (8 * (y * y * y) * z) =
      (8 * (y * y * y) * z) * ((8 * 8) * ((y * y) * (y * y) * (y * y)) * (4 * (z * z)))
    ac_rfl
  have hR : (valZ (double P).x * valZ (double P).x * valZ (double P).x +
      4 * valZ (double P).z * valZ (double P).z * valZ (double P).z) % pZ =
      (S * (Yp * Yp)) % pZ := by
    rw [int_emod_congr_add hXcube hZcube, ← Int.mul_add, ← double_poly_id u v]
  unfold valZ pZ at hL hR
  simp only [Int.natCast_add, Int.natCast_mul]
  exact hL.trans hR.symm

end G1Proj

/-! ## `G2Proj` Canonicality and Group / Curve Proofs -/

namespace G2Proj

theorem canonical_zero : Canonical zero :=
  ⟨Fq2.canonical_zero, Fq2.canonical_one, Fq2.canonical_zero⟩

theorem canonical_neg {P : G2Proj} (hP : Canonical P) : Canonical (neg P) :=
  ⟨hP.1, Fq2.canonical_neg hP.2.1, hP.2.2⟩

private theorem canonical_fq2CtSelect (c : Bool) {a b : Fq2}
    (ha : Fq2.Canonical a) (hb : Fq2.Canonical b) :
    Fq2.Canonical (fq2CtSelect (ctMask c) a b) := by
  cases c with
  | true =>
    unfold fq2CtSelect Fq2.Canonical
    rw [U384.ctSelect_true, U384.ctSelect_true]; exact ha
  | false =>
    unfold fq2CtSelect Fq2.Canonical
    rw [U384.ctSelect_false, U384.ctSelect_false]; exact hb

theorem canonical_ctSelect (c : Bool) {a b : G2Proj}
    (ha : Canonical a) (hb : Canonical b) : Canonical (ctSelect (ctMask c) a b) :=
  ⟨canonical_fq2CtSelect c ha.1 hb.1,
   canonical_fq2CtSelect c ha.2.1 hb.2.1,
   canonical_fq2CtSelect c ha.2.2 hb.2.2⟩

theorem canonical_add {P Q : G2Proj} (_hP : Canonical P) (hQ : Canonical Q) :
    Canonical (add P Q) := by
  unfold add Canonical; dsimp only
  have ht0 := Fq2.canonical_mul _hP.1 hQ.1
  have ht1 := Fq2.canonical_mul _hP.2.1 hQ.2.1
  have ht2 := Fq2.canonical_mul _hP.2.2 hQ.2.2
  have ht3 := Fq2.canonical_sub
    (Fq2.canonical_mul (Fq2.canonical_add _hP.1 _hP.2.1) (Fq2.canonical_add hQ.1 hQ.2.1))
    (Fq2.canonical_add ht0 ht1)
  have ht4 := Fq2.canonical_sub
    (Fq2.canonical_mul (Fq2.canonical_add _hP.2.1 _hP.2.2) (Fq2.canonical_add hQ.2.1 hQ.2.2))
    (Fq2.canonical_add ht1 ht2)
  have hy3 := Fq2.canonical_sub
    (Fq2.canonical_mul (Fq2.canonical_add _hP.1 _hP.2.2) (Fq2.canonical_add hQ.1 hQ.2.2))
    (Fq2.canonical_add ht0 ht2)
  have ht0' := Fq2.canonical_add (Fq2.canonical_add ht0 ht0) ht0
  have ht2' := Fq2.canonical_mul canonical_b12G2 ht2
  have hz3' := Fq2.canonical_add ht1 ht2'
  have ht1' := Fq2.canonical_sub ht1 ht2'
  have hy3' := Fq2.canonical_mul canonical_b12G2 hy3
  exact ⟨Fq2.canonical_sub (Fq2.canonical_mul ht3 ht1') (Fq2.canonical_mul ht4 hy3'),
         Fq2.canonical_add (Fq2.canonical_mul ht1' hz3') (Fq2.canonical_mul hy3' ht0'),
         Fq2.canonical_add (Fq2.canonical_mul hz3' ht4) (Fq2.canonical_mul ht0' ht3)⟩

theorem canonical_double {P : G2Proj} (hP : Canonical P) : Canonical (double P) := by
  unfold double Canonical; dsimp only
  have ht0 := Fq2.canonical_sqr hP.2.1
  have hz3a := Fq2.canonical_add ht0 ht0
  have hz3b := Fq2.canonical_add hz3a hz3a
  have hz3c := Fq2.canonical_add hz3b hz3b
  have ht1 := Fq2.canonical_mul hP.2.1 hP.2.2
  have ht2 := Fq2.canonical_mul canonical_b12G2 (Fq2.canonical_sqr hP.2.2)
  have hx3 := Fq2.canonical_mul ht2 hz3c
  have hy3 := Fq2.canonical_add ht0 ht2
  have hz3 := Fq2.canonical_mul ht1 hz3c
  have ht2' := Fq2.canonical_add (Fq2.canonical_add ht2 ht2) ht2
  have ht0' := Fq2.canonical_sub ht0 ht2'
  have hy3' := Fq2.canonical_add hx3 (Fq2.canonical_mul ht0' hy3)
  have ht1' := Fq2.canonical_mul hP.1 hP.2.1
  have hx3' := Fq2.canonical_mul ht0' ht1'
  exact ⟨Fq2.canonical_add hx3' hx3', hy3', hz3⟩

theorem canonical_scalarMulLoop (k : U256) {P acc : G2Proj}
    (hP : Canonical P) (hacc : Canonical acc) (n : Nat) :
    Canonical (scalarMulLoop k P acc n) := by
  induction n generalizing acc with
  | zero => exact hacc
  | succ n ih =>
    unfold scalarMulLoop
    have hdbl := canonical_double hacc
    have hsum := canonical_add hdbl hP
    exact ih (canonical_ctSelect (u256Bit k n) hsum hdbl)

theorem canonical_scalarMul (k : U256) {P : G2Proj} (hP : Canonical P) :
    Canonical (scalarMul k P) :=
  canonical_scalarMulLoop k hP canonical_zero 256

theorem neg_neg {P : G2Proj} (hP : Canonical P) : neg (neg P) = P := by
  cases P; unfold neg; dsimp only; rw [fq2_neg_neg hP.2.1]

theorem onCurve_zero : onCurve zero := by
  refine ⟨canonical_zero, ?_⟩
  unfold zero; dsimp only
  rw [Fq2.sqr_eq_mul Fq2.canonical_one, Fq2.sqr_eq_mul Fq2.canonical_zero,
      fq2_one_mul Fq2.canonical_one, fq2_zero_mul Fq2.canonical_zero,
      fq2_mul_zero Fq2.canonical_one, fq2_mul_zero Fq2.canonical_zero,
      fq2_mul_zero canonical_b4G2, fq2_zero_add Fq2.canonical_zero]

theorem onCurve_neg {P : G2Proj} (hP : onCurve P) : onCurve (neg P) := by
  refine ⟨canonical_neg hP.1, ?_⟩
  unfold neg; dsimp only
  rw [fq2_sqr_neg hP.1.2.1]
  exact hP.2

theorem add_comm {P Q : G2Proj} (hP : Canonical P) (hQ : Canonical Q) :
    add P Q = add Q P := by
  unfold add; dsimp only
  rw [Fq2.mul_comm hP.1 hQ.1, Fq2.mul_comm hP.2.1 hQ.2.1, Fq2.mul_comm hP.2.2 hQ.2.2,
      Fq2.mul_comm (Fq2.canonical_add hP.1 hP.2.1) (Fq2.canonical_add hQ.1 hQ.2.1),
      Fq2.mul_comm (Fq2.canonical_add hP.2.1 hP.2.2) (Fq2.canonical_add hQ.2.1 hQ.2.2),
      Fq2.mul_comm (Fq2.canonical_add hP.1 hP.2.2) (Fq2.canonical_add hQ.1 hQ.2.2)]

theorem add_zero_left {P : G2Proj} (hP : Canonical P) : ProjEq (add zero P) P := by
  have heq : add zero P = ⟨Fq2.mul P.x P.y, Fq2.mul P.y P.y, Fq2.mul P.y P.z⟩ := by
    unfold add zero; dsimp only
    rw [fq2_zero_mul hP.1, fq2_one_mul hP.2.1, fq2_zero_mul hP.2.2,
        fq2_zero_add Fq2.canonical_one, fq2_one_mul (Fq2.canonical_add hP.1 hP.2.1),
        fq2_zero_add hP.2.1, fq2_add_sub_cancel hP.1 hP.2.1,
        fq2_add_zero Fq2.canonical_one, fq2_one_mul (Fq2.canonical_add hP.2.1 hP.2.2),
        fq2_add_zero hP.2.1, fq2_add_comm hP.2.1 hP.2.2, fq2_add_sub_cancel hP.2.2 hP.2.1,
        fq2_zero_add Fq2.canonical_zero, fq2_zero_mul (Fq2.canonical_add hP.1 hP.2.2),
        fq2_sub_zero Fq2.canonical_zero,
        fq2_mul_zero canonical_b12G2, fq2_add_zero hP.2.1, fq2_sub_zero hP.2.1,
        fq2_mul_zero hP.2.2, fq2_sub_zero (Fq2.canonical_mul hP.1 hP.2.1),
        fq2_zero_add Fq2.canonical_zero,
        fq2_mul_zero Fq2.canonical_zero, fq2_add_zero (Fq2.canonical_mul hP.2.1 hP.2.1),
        fq2_zero_mul hP.1, fq2_add_zero (Fq2.canonical_mul hP.2.1 hP.2.2)]
  rw [heq]
  unfold ProjEq; dsimp only
  exact ⟨fq2_mul_assoc hP.1 hP.2.1 hP.2.2,
         fq2_mul_assoc hP.2.1 hP.2.1 hP.2.2,
         fq2_mul_assoc hP.1 hP.2.1 hP.2.1⟩

theorem add_zero_right {P : G2Proj} (hP : Canonical P) : ProjEq (add P zero) P := by
  rw [add_comm hP canonical_zero]; exact add_zero_left hP

end G2Proj

end IxMP.Curve.Bls12381
