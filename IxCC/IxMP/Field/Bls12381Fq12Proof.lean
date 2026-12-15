import IxMP.Field.Bls12381Fq12

/-!
# BLS12-381 `Fq6` and `Fq12` tower proofs (`IxMP.Field.Bls12381Fq12Proof`)

Proves canonicality preservation across all `Fq6` and `Fq12` operations, exact `Fq2`
non-residue multiplication specs, and exact algebraic equivalence of optimized tower algorithms:
- `Fq6.mul_comm`, `Fq6.sqr_eq_mul` (Chung-Hasan SQR2 == Karatsuba `Fq6.mul a a`),
  `Fq6.mulBy01_eq_mul`, `Fq6.mulBy1_eq_mul`
- `Fq12.mul_comm`, `Fq12.conj_conj`, `Fq12.sqr_eq_mul` (2-`Fq6`-mul complex squaring ==
  `Fq12.mul a a`), and `Fq12.mulBy014_eq_mul` (13-`Fq2`-mul sparse Miller-loop line
  multiplication == full `Fq12.mul`).
-/

set_option autoImplicit false

namespace IxMP.Field.Bls12381

open IxMP.Fixed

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

private theorem int_emod_congr_neg {a a' m : Int} (h : a % m = a' % m) :
    (-a) % m = (-a') % m := by
  have h0 := int_emod_congr_sub (rfl : (0 : Int) % m = 0 % m) h
  simpa only [Int.zero_sub] using h0

private theorem nat_mod_eq_of_int_emod {a b : Nat}
    (h : (a : Int) % pZ = (b : Int) % pZ) : a % Fq.pNat = b % Fq.pNat := by
  unfold pZ at h
  rw [← Int.natCast_emod, ← Int.natCast_emod] at h
  exact Int.ofNat.inj h

private theorem valZ_zero : valZ Fq.zero = 0 := by unfold valZ; rw [Fq.toVal_zero]; rfl
private theorem valZ_one : valZ Fq.one = 1 := by unfold valZ; rw [Fq.toVal_one]; rfl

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

private theorem eq_of_valZ_emod {a b : U384} (ha : Fq.Canonical a) (hb : Fq.Canonical b)
    (h : valZ a % pZ = valZ b % pZ) : a = b := by
  have hnat := nat_mod_eq_of_int_emod h
  rw [Nat.mod_eq_of_lt (Fq.toVal_lt a), Nat.mod_eq_of_lt (Fq.toVal_lt b)] at hnat
  exact Fq.eq_of_toVal_eq ha hb hnat

/-! ## `Fq2` non-residue specs and ring laws -/

theorem Fq2.canonical_xi : Fq2.Canonical Fq2.xi :=
  ⟨Fq.canonical_one, Fq.canonical_one⟩

theorem Fq2.canonical_mulByNonResidue {a : Fq2} (ha : Fq2.Canonical a) :
    Fq2.Canonical (Fq2.mulByNonResidue a) :=
  ⟨Fq.canonical_sub ha.1 ha.2, Fq.canonical_add ha.1 ha.2⟩

theorem Fq2.toVal_mulByNonResidue {a : Fq2} (ha : Fq2.Canonical a) :
    Fq.toVal (Fq2.mulByNonResidue a).c0 =
      (Fq.toVal a.c0 + Fq.pNat - Fq.toVal a.c1) % Fq.pNat ∧
    Fq.toVal (Fq2.mulByNonResidue a).c1 =
      (Fq.toVal a.c0 + Fq.toVal a.c1) % Fq.pNat :=
  ⟨Fq.toVal_sub ha.1 ha.2, Fq.toVal_add ha.1 ha.2⟩

private theorem fq2_mk_congr {a0 b0 a1 b1 : U384} (h0 : a0 = b0) (h1 : a1 = b1) :
    Fq2.mk a0 a1 = Fq2.mk b0 b1 := by subst h0; subst h1; rfl

private theorem fq6_mk_congr {a0 b0 a1 b1 a2 b2 : Fq2}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) :
    Fq6.mk a0 a1 a2 = Fq6.mk b0 b1 b2 := by subst h0; subst h1; subst h2; rfl

private theorem fq12_mk_congr {a0 b0 a1 b1 : Fq6} (h0 : a0 = b0) (h1 : a1 = b1) :
    Fq12.mk a0 a1 = Fq12.mk b0 b1 := by subst h0; subst h1; rfl

private theorem fq2_eq_of_valZ_emod {a b : Fq2} (ha : Fq2.Canonical a) (hb : Fq2.Canonical b)
    (h0 : valZ a.c0 % pZ = valZ b.c0 % pZ) (h1 : valZ a.c1 % pZ = valZ b.c1 % pZ) : a = b := by
  cases a; cases b; dsimp only at h0 h1
  exact fq2_mk_congr (eq_of_valZ_emod ha.1 hb.1 h0) (eq_of_valZ_emod ha.2 hb.2 h1)

private theorem valZ_fq2_add {a b : Fq2} (ha : Fq2.Canonical a) (hb : Fq2.Canonical b) :
    valZ (Fq2.add a b).c0 % pZ = (valZ a.c0 + valZ b.c0) % pZ ∧
    valZ (Fq2.add a b).c1 % pZ = (valZ a.c1 + valZ b.c1) % pZ :=
  ⟨valZ_add ha.1 hb.1, valZ_add ha.2 hb.2⟩

private theorem valZ_fq2_sub {a b : Fq2} (ha : Fq2.Canonical a) (hb : Fq2.Canonical b) :
    valZ (Fq2.sub a b).c0 % pZ = (valZ a.c0 - valZ b.c0) % pZ ∧
    valZ (Fq2.sub a b).c1 % pZ = (valZ a.c1 - valZ b.c1) % pZ :=
  ⟨valZ_sub ha.1 hb.1, valZ_sub ha.2 hb.2⟩

private theorem valZ_fq2_neg {a : Fq2} (ha : Fq2.Canonical a) :
    valZ (Fq2.neg a).c0 % pZ = (-valZ a.c0) % pZ ∧
    valZ (Fq2.neg a).c1 % pZ = (-valZ a.c1) % pZ :=
  ⟨valZ_neg ha.1, valZ_neg ha.2⟩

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

private theorem valZ_fq2_nr {a : Fq2} (ha : Fq2.Canonical a) :
    valZ (Fq2.mulByNonResidue a).c0 % pZ = (valZ a.c0 - valZ a.c1) % pZ ∧
    valZ (Fq2.mulByNonResidue a).c1 % pZ = (valZ a.c0 + valZ a.c1) % pZ :=
  ⟨valZ_sub ha.1 ha.2, valZ_add ha.1 ha.2⟩

private theorem fq2_add_comm {a b : Fq2} (ha : Fq2.Canonical a) (hb : Fq2.Canonical b) :
    Fq2.add a b = Fq2.add b a :=
  fq2_eq_of_valZ_emod (Fq2.canonical_add ha hb) (Fq2.canonical_add hb ha)
    (by rw [(valZ_fq2_add ha hb).1, (valZ_fq2_add hb ha).1, Int.add_comm])
    (by rw [(valZ_fq2_add ha hb).2, (valZ_fq2_add hb ha).2, Int.add_comm])

private theorem fq2_add_assoc {a b c : Fq2}
    (ha : Fq2.Canonical a) (hb : Fq2.Canonical b) (hc : Fq2.Canonical c) :
    Fq2.add (Fq2.add a b) c = Fq2.add a (Fq2.add b c) :=
  fq2_eq_of_valZ_emod
    (Fq2.canonical_add (Fq2.canonical_add ha hb) hc)
    (Fq2.canonical_add ha (Fq2.canonical_add hb hc))
    (by
      rw [(valZ_fq2_add (Fq2.canonical_add ha hb) hc).1,
          (valZ_fq2_add ha (Fq2.canonical_add hb hc)).1,
          int_emod_congr_add (valZ_fq2_add ha hb).1 (rfl : valZ c.c0 % pZ = _),
          int_emod_congr_add (rfl : valZ a.c0 % pZ = _) (valZ_fq2_add hb hc).1,
          Int.add_assoc])
    (by
      rw [(valZ_fq2_add (Fq2.canonical_add ha hb) hc).2,
          (valZ_fq2_add ha (Fq2.canonical_add hb hc)).2,
          int_emod_congr_add (valZ_fq2_add ha hb).2 (rfl : valZ c.c1 % pZ = _),
          int_emod_congr_add (rfl : valZ a.c1 % pZ = _) (valZ_fq2_add hb hc).2,
          Int.add_assoc])

private theorem fq2_zero_add {a : Fq2} (ha : Fq2.Canonical a) : Fq2.add Fq2.zero a = a :=
  fq2_eq_of_valZ_emod (Fq2.canonical_add Fq2.canonical_zero ha) ha
    (by rw [(valZ_fq2_add Fq2.canonical_zero ha).1]; unfold Fq2.zero; dsimp only
        rw [valZ_zero, Int.zero_add])
    (by rw [(valZ_fq2_add Fq2.canonical_zero ha).2]; unfold Fq2.zero; dsimp only
        rw [valZ_zero, Int.zero_add])

private theorem fq2_add_zero {a : Fq2} (ha : Fq2.Canonical a) : Fq2.add a Fq2.zero = a :=
  (fq2_add_comm ha Fq2.canonical_zero).trans (fq2_zero_add ha)

private theorem fq2_neg_neg {a : Fq2} (ha : Fq2.Canonical a) : Fq2.neg (Fq2.neg a) = a :=
  fq2_eq_of_valZ_emod (Fq2.canonical_neg (Fq2.canonical_neg ha)) ha
    (by rw [(valZ_fq2_neg (Fq2.canonical_neg ha)).1,
            int_emod_congr_neg (valZ_fq2_neg ha).1, Int.neg_neg])
    (by rw [(valZ_fq2_neg (Fq2.canonical_neg ha)).2,
            int_emod_congr_neg (valZ_fq2_neg ha).2, Int.neg_neg])

private theorem fq2_add_sub_cancel {a b : Fq2} (ha : Fq2.Canonical a) (hb : Fq2.Canonical b) :
    Fq2.sub (Fq2.add a b) b = a :=
  fq2_eq_of_valZ_emod (Fq2.canonical_sub (Fq2.canonical_add ha hb) hb) ha
    (by
      rw [(valZ_fq2_sub (Fq2.canonical_add ha hb) hb).1,
          int_emod_congr_sub (valZ_fq2_add ha hb).1 (rfl : valZ b.c0 % pZ = _)]
      exact congrArg (· % pZ) (Int.add_sub_cancel _ _))
    (by
      rw [(valZ_fq2_sub (Fq2.canonical_add ha hb) hb).2,
          int_emod_congr_sub (valZ_fq2_add ha hb).2 (rfl : valZ b.c1 % pZ = _)]
      exact congrArg (· % pZ) (Int.add_sub_cancel _ _))

private theorem fq2_zero_mul {a : Fq2} (ha : Fq2.Canonical a) : Fq2.mul Fq2.zero a = Fq2.zero :=
  fq2_eq_of_valZ_emod (Fq2.canonical_mul Fq2.canonical_zero ha) Fq2.canonical_zero
    (by rw [(valZ_fq2_mul Fq2.canonical_zero ha).1]; unfold Fq2.zero; dsimp only
        rw [valZ_zero, Int.zero_mul, Int.zero_mul, Int.sub_self])
    (by rw [(valZ_fq2_mul Fq2.canonical_zero ha).2]; unfold Fq2.zero; dsimp only
        rw [valZ_zero, Int.zero_mul, Int.zero_mul, Int.add_zero])

private theorem fq2_mul_zero {a : Fq2} (ha : Fq2.Canonical a) : Fq2.mul a Fq2.zero = Fq2.zero :=
  (Fq2.mul_comm ha Fq2.canonical_zero).trans (fq2_zero_mul ha)

private theorem fq2_nr_zero : Fq2.mulByNonResidue Fq2.zero = Fq2.zero :=
  fq2_eq_of_valZ_emod (Fq2.canonical_mulByNonResidue Fq2.canonical_zero) Fq2.canonical_zero
    (by rw [(valZ_fq2_nr Fq2.canonical_zero).1]; unfold Fq2.zero; dsimp only
        rw [valZ_zero, Int.sub_self])
    (by rw [(valZ_fq2_nr Fq2.canonical_zero).2]; unfold Fq2.zero; dsimp only
        rw [valZ_zero, Int.add_zero])

private theorem fq2_nr_add {a b : Fq2} (ha : Fq2.Canonical a) (hb : Fq2.Canonical b) :
    Fq2.mulByNonResidue (Fq2.add a b) =
      Fq2.add (Fq2.mulByNonResidue a) (Fq2.mulByNonResidue b) :=
  fq2_eq_of_valZ_emod
    (Fq2.canonical_mulByNonResidue (Fq2.canonical_add ha hb))
    (Fq2.canonical_add (Fq2.canonical_mulByNonResidue ha) (Fq2.canonical_mulByNonResidue hb))
    (by
      rw [(valZ_fq2_nr (Fq2.canonical_add ha hb)).1,
          (valZ_fq2_add (Fq2.canonical_mulByNonResidue ha) (Fq2.canonical_mulByNonResidue hb)).1,
          int_emod_congr_sub (valZ_fq2_add ha hb).1 (valZ_fq2_add ha hb).2,
          int_emod_congr_add (valZ_fq2_nr ha).1 (valZ_fq2_nr hb).1]
      exact congrArg (· % pZ) (by omega))
    (by
      rw [(valZ_fq2_nr (Fq2.canonical_add ha hb)).2,
          (valZ_fq2_add (Fq2.canonical_mulByNonResidue ha) (Fq2.canonical_mulByNonResidue hb)).2,
          int_emod_congr_add (valZ_fq2_add ha hb).1 (valZ_fq2_add ha hb).2,
          int_emod_congr_add (valZ_fq2_nr ha).2 (valZ_fq2_nr hb).2]
      exact congrArg (· % pZ) (by omega))

private theorem fq2_nr_mul_int (a0 a1 b0 b1 : Int) :
    ((a0 * b0 - a1 * b1) - (a0 * b1 + a1 * b0) =
      a0 * (b0 - b1) - a1 * (b0 + b1)) ∧
    ((a0 * b0 - a1 * b1) + (a0 * b1 + a1 * b0) =
      a0 * (b0 + b1) + a1 * (b0 - b1)) := by
  constructor
  · simp only [Int.mul_sub, Int.mul_add]; omega
  · simp only [Int.mul_sub, Int.mul_add]; omega

private theorem fq2_mul_nr_right {a b : Fq2} (ha : Fq2.Canonical a) (hb : Fq2.Canonical b) :
    Fq2.mul a (Fq2.mulByNonResidue b) = Fq2.mulByNonResidue (Fq2.mul a b) :=
  fq2_eq_of_valZ_emod
    (Fq2.canonical_mul ha (Fq2.canonical_mulByNonResidue hb))
    (Fq2.canonical_mulByNonResidue (Fq2.canonical_mul ha hb))
    (by
      have hnr := valZ_fq2_nr hb
      have hm := valZ_fq2_mul ha hb
      rw [(valZ_fq2_mul ha (Fq2.canonical_mulByNonResidue hb)).1,
          (valZ_fq2_nr (Fq2.canonical_mul ha hb)).1,
          int_emod_congr_sub (int_emod_congr_mul (rfl : valZ a.c0 % pZ = _) hnr.1)
            (int_emod_congr_mul (rfl : valZ a.c1 % pZ = _) hnr.2),
          int_emod_congr_sub hm.1 hm.2]
      exact congrArg (· % pZ) (fq2_nr_mul_int _ _ _ _).1.symm)
    (by
      have hnr := valZ_fq2_nr hb
      have hm := valZ_fq2_mul ha hb
      rw [(valZ_fq2_mul ha (Fq2.canonical_mulByNonResidue hb)).2,
          (valZ_fq2_nr (Fq2.canonical_mul ha hb)).2,
          int_emod_congr_add (int_emod_congr_mul (rfl : valZ a.c0 % pZ = _) hnr.2)
            (int_emod_congr_mul (rfl : valZ a.c1 % pZ = _) hnr.1),
          int_emod_congr_add hm.1 hm.2]
      exact congrArg (· % pZ) (fq2_nr_mul_int _ _ _ _).2.symm)

private theorem fq2_mul_add_int (a0 a1 b0 b1 c0 c1 : Int) :
    (a0 * (b0 + c0) - a1 * (b1 + c1) = (a0 * b0 - a1 * b1) + (a0 * c0 - a1 * c1)) ∧
    (a0 * (b1 + c1) + a1 * (b0 + c0) = (a0 * b1 + a1 * b0) + (a0 * c1 + a1 * c0)) := by
  constructor
  · simp only [Int.mul_add]; omega
  · simp only [Int.mul_add]; omega

private theorem fq2_mul_add {a b c : Fq2}
    (ha : Fq2.Canonical a) (hb : Fq2.Canonical b) (hc : Fq2.Canonical c) :
    Fq2.mul a (Fq2.add b c) = Fq2.add (Fq2.mul a b) (Fq2.mul a c) :=
  fq2_eq_of_valZ_emod
    (Fq2.canonical_mul ha (Fq2.canonical_add hb hc))
    (Fq2.canonical_add (Fq2.canonical_mul ha hb) (Fq2.canonical_mul ha hc))
    (by
      have hbc := valZ_fq2_add hb hc
      have hab := valZ_fq2_mul ha hb
      have hac := valZ_fq2_mul ha hc
      rw [(valZ_fq2_mul ha (Fq2.canonical_add hb hc)).1,
          (valZ_fq2_add (Fq2.canonical_mul ha hb) (Fq2.canonical_mul ha hc)).1,
          int_emod_congr_sub (int_emod_congr_mul (rfl : valZ a.c0 % pZ = _) hbc.1)
            (int_emod_congr_mul (rfl : valZ a.c1 % pZ = _) hbc.2),
          int_emod_congr_add hab.1 hac.1]
      exact congrArg (· % pZ) (fq2_mul_add_int _ _ _ _ _ _).1)
    (by
      have hbc := valZ_fq2_add hb hc
      have hab := valZ_fq2_mul ha hb
      have hac := valZ_fq2_mul ha hc
      rw [(valZ_fq2_mul ha (Fq2.canonical_add hb hc)).2,
          (valZ_fq2_add (Fq2.canonical_mul ha hb) (Fq2.canonical_mul ha hc)).2,
          int_emod_congr_add (int_emod_congr_mul (rfl : valZ a.c0 % pZ = _) hbc.2)
            (int_emod_congr_mul (rfl : valZ a.c1 % pZ = _) hbc.1),
          int_emod_congr_add hab.2 hac.2]
      exact congrArg (· % pZ) (fq2_mul_add_int _ _ _ _ _ _).2)

private theorem fq2_add_mul {a b c : Fq2}
    (ha : Fq2.Canonical a) (hb : Fq2.Canonical b) (hc : Fq2.Canonical c) :
    Fq2.mul (Fq2.add a b) c = Fq2.add (Fq2.mul a c) (Fq2.mul b c) := by
  rw [Fq2.mul_comm (Fq2.canonical_add ha hb) hc, fq2_mul_add hc ha hb,
      Fq2.mul_comm hc ha, Fq2.mul_comm hc hb]

private theorem fq2_karat {a b c d : Fq2}
    (ha : Fq2.Canonical a) (hb : Fq2.Canonical b)
    (hc : Fq2.Canonical c) (hd : Fq2.Canonical d) :
    Fq2.sub (Fq2.sub (Fq2.mul (Fq2.add a b) (Fq2.add c d)) (Fq2.mul a c)) (Fq2.mul b d) =
      Fq2.add (Fq2.mul a d) (Fq2.mul b c) := by
  have hac := Fq2.canonical_mul ha hc
  have had := Fq2.canonical_mul ha hd
  have hbc := Fq2.canonical_mul hb hc
  have hbd := Fq2.canonical_mul hb hd
  have hexp : Fq2.mul (Fq2.add a b) (Fq2.add c d) =
      Fq2.add (Fq2.add (Fq2.add (Fq2.mul a d) (Fq2.mul b c)) (Fq2.mul b d)) (Fq2.mul a c) := by
    rw [fq2_add_mul ha hb (Fq2.canonical_add hc hd), fq2_mul_add ha hc hd, fq2_mul_add hb hc hd]
    rw [fq2_add_comm hac had, fq2_add_assoc had hac (Fq2.canonical_add hbc hbd),
        ← fq2_add_assoc hac hbc hbd, fq2_add_comm hac hbc,
        fq2_add_assoc hbc hac hbd, fq2_add_comm hac hbd,
        ← fq2_add_assoc hbc hbd hac, ← fq2_add_assoc had (Fq2.canonical_add hbc hbd) hac,
        ← fq2_add_assoc had hbc hbd]
  rw [hexp, fq2_add_sub_cancel (Fq2.canonical_add (Fq2.canonical_add had hbc) hbd) hac,
      fq2_add_sub_cancel (Fq2.canonical_add had hbc) hbd]

private theorem ch_real_int (a b c : Int) :
    ((a * b + a * b) + (a + c - b) * (a + c - b) + (b * c + b * c)) - a * a - c * c =
      (a * c + c * a) + b * b := by
  simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]
  rw [Int.mul_comm c a, Int.mul_comm b a, Int.mul_comm c b]
  omega

private theorem ch_real_diff_int (x0 y0 x1 y1 x2 y2 : Int) :
    (((x0 * x1 - y0 * y1) + (x0 * x1 - y0 * y1)) +
      ((x0 + x2 - x1) * (x0 + x2 - x1) - (y0 + y2 - y1) * (y0 + y2 - y1)) +
      ((x1 * x2 - y1 * y2) + (x1 * x2 - y1 * y2))) -
      (x0 * x0 - y0 * y0) - (x2 * x2 - y2 * y2) =
      ((x0 * x2 - y0 * y2) + (x2 * x0 - y2 * y0)) + (x1 * x1 - y1 * y1) := by
  have hx := ch_real_int x0 x1 x2
  have hy := ch_real_int y0 y1 y2
  omega

private theorem ch_imag_int (x0 y0 x1 y1 x2 y2 : Int) :
    (((x0 * y1 + y0 * x1) + (x0 * y1 + y0 * x1)) +
      ((x0 + x2 - x1) * (y0 + y2 - y1) + (x0 + x2 - x1) * (y0 + y2 - y1)) +
      ((x1 * y2 + y1 * x2) + (x1 * y2 + y1 * x2))) -
      (x0 * y0 + y0 * x0) - (x2 * y2 + y2 * x2) =
      ((x0 * y2 + y0 * x2) + (x2 * y0 + y2 * x0)) + (x1 * y1 + y1 * x1) := by
  simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]
  rw [Int.mul_comm y0 x0, Int.mul_comm y0 x1, Int.mul_comm y0 x2, Int.mul_comm y1 x1,
      Int.mul_comm y1 x2, Int.mul_comm y2 x0, Int.mul_comm y2 x2]
  omega

private theorem fq2_chung_hasan_r2 {a0 a1 a2 : Fq2}
    (h0 : Fq2.Canonical a0) (h1 : Fq2.Canonical a1) (h2 : Fq2.Canonical a2) :
    let s0 := Fq2.sqr a0
    let ab := Fq2.mul a0 a1
    let s1 := Fq2.add ab ab
    let d := Fq2.sub (Fq2.add a0 a2) a1
    let s2 := Fq2.sqr d
    let bc := Fq2.mul a1 a2
    let s3 := Fq2.add bc bc
    let s4 := Fq2.sqr a2
    Fq2.sub (Fq2.sub (Fq2.add (Fq2.add s1 s2) s3) s0) s4 =
      Fq2.add (Fq2.add (Fq2.mul a0 a2) (Fq2.mul a2 a0)) (Fq2.mul a1 a1) := by
  dsimp only
  have hs0C := Fq2.canonical_sqr h0
  have habC := Fq2.canonical_mul h0 h1
  have hs1C := Fq2.canonical_add habC habC
  have hdC := Fq2.canonical_sub (Fq2.canonical_add h0 h2) h1
  have hs2C := Fq2.canonical_sqr hdC
  have hbcC := Fq2.canonical_mul h1 h2
  have hs3C := Fq2.canonical_add hbcC hbcC
  have hs4C := Fq2.canonical_sqr h2
  have hLC := Fq2.canonical_sub
    (Fq2.canonical_sub (Fq2.canonical_add (Fq2.canonical_add hs1C hs2C) hs3C) hs0C) hs4C
  have hRC := Fq2.canonical_add
    (Fq2.canonical_add (Fq2.canonical_mul h0 h2) (Fq2.canonical_mul h2 h0))
    (Fq2.canonical_mul h1 h1)
  have hdZ0 : valZ (Fq2.sub (Fq2.add a0 a2) a1).c0 % pZ =
      (valZ a0.c0 + valZ a2.c0 - valZ a1.c0) % pZ := by
    rw [(valZ_fq2_sub (Fq2.canonical_add h0 h2) h1).1]
    exact int_emod_congr_sub (valZ_fq2_add h0 h2).1 (rfl : valZ a1.c0 % pZ = _)
  have hdZ1 : valZ (Fq2.sub (Fq2.add a0 a2) a1).c1 % pZ =
      (valZ a0.c1 + valZ a2.c1 - valZ a1.c1) % pZ := by
    rw [(valZ_fq2_sub (Fq2.canonical_add h0 h2) h1).2]
    exact int_emod_congr_sub (valZ_fq2_add h0 h2).2 (rfl : valZ a1.c1 % pZ = _)
  have hs0Z : valZ (Fq2.sqr a0).c0 % pZ = (valZ a0.c0 * valZ a0.c0 - valZ a0.c1 * valZ a0.c1) % pZ ∧
      valZ (Fq2.sqr a0).c1 % pZ = (valZ a0.c0 * valZ a0.c1 + valZ a0.c1 * valZ a0.c0) % pZ := by
    rw [Fq2.sqr_eq_mul h0]; exact valZ_fq2_mul h0 h0
  have hs4Z : valZ (Fq2.sqr a2).c0 % pZ = (valZ a2.c0 * valZ a2.c0 - valZ a2.c1 * valZ a2.c1) % pZ ∧
      valZ (Fq2.sqr a2).c1 % pZ = (valZ a2.c0 * valZ a2.c1 + valZ a2.c1 * valZ a2.c0) % pZ := by
    rw [Fq2.sqr_eq_mul h2]; exact valZ_fq2_mul h2 h2
  have hs2Z0 : valZ (Fq2.sqr (Fq2.sub (Fq2.add a0 a2) a1)).c0 % pZ =
      ((valZ a0.c0 + valZ a2.c0 - valZ a1.c0) * (valZ a0.c0 + valZ a2.c0 - valZ a1.c0) -
       (valZ a0.c1 + valZ a2.c1 - valZ a1.c1) * (valZ a0.c1 + valZ a2.c1 - valZ a1.c1)) % pZ := by
    rw [Fq2.sqr_eq_mul hdC, (valZ_fq2_mul hdC hdC).1]
    exact int_emod_congr_sub (int_emod_congr_mul hdZ0 hdZ0) (int_emod_congr_mul hdZ1 hdZ1)
  have hs2Z1 : valZ (Fq2.sqr (Fq2.sub (Fq2.add a0 a2) a1)).c1 % pZ =
      ((valZ a0.c0 + valZ a2.c0 - valZ a1.c0) * (valZ a0.c1 + valZ a2.c1 - valZ a1.c1) +
       (valZ a0.c0 + valZ a2.c0 - valZ a1.c0) * (valZ a0.c1 + valZ a2.c1 - valZ a1.c1)) % pZ := by
    rw [Fq2.sqr_eq_mul hdC, (valZ_fq2_mul hdC hdC).2]
    have h := int_emod_congr_add (int_emod_congr_mul hdZ0 hdZ1) (int_emod_congr_mul hdZ1 hdZ0)
    rw [h]; exact congrArg (· % pZ) (by rw [Int.mul_comm (valZ a0.c1 + valZ a2.c1 - valZ a1.c1)])
  have habZ := valZ_fq2_mul h0 h1
  have hbcZ := valZ_fq2_mul h1 h2
  have hs1Z0 := (valZ_fq2_add habC habC).1.trans (int_emod_congr_add habZ.1 habZ.1)
  have hs1Z1 := (valZ_fq2_add habC habC).2.trans (int_emod_congr_add habZ.2 habZ.2)
  have hs3Z0 := (valZ_fq2_add hbcC hbcC).1.trans (int_emod_congr_add hbcZ.1 hbcZ.1)
  have hs3Z1 := (valZ_fq2_add hbcC hbcC).2.trans (int_emod_congr_add hbcZ.2 hbcZ.2)
  have ha02Z := valZ_fq2_mul h0 h2
  have ha20Z := valZ_fq2_mul h2 h0
  have ha11Z := valZ_fq2_mul h1 h1
  have hsumC := Fq2.canonical_add (Fq2.canonical_add hs1C hs2C) hs3C
  have hsub0C := Fq2.canonical_sub hsumC hs0C
  apply fq2_eq_of_valZ_emod hLC hRC
  · rw [(valZ_fq2_sub hsub0C hs4C).1,
        int_emod_congr_sub
          ((valZ_fq2_sub hsumC hs0C).1.trans
            (int_emod_congr_sub
              ((valZ_fq2_add (Fq2.canonical_add hs1C hs2C) hs3C).1.trans
                (int_emod_congr_add
                  ((valZ_fq2_add hs1C hs2C).1.trans (int_emod_congr_add hs1Z0 hs2Z0))
                  hs3Z0))
              hs0Z.1))
          hs4Z.1,
        (valZ_fq2_add (Fq2.canonical_add (Fq2.canonical_mul h0 h2) (Fq2.canonical_mul h2 h0))
          (Fq2.canonical_mul h1 h1)).1,
        int_emod_congr_add
          ((valZ_fq2_add (Fq2.canonical_mul h0 h2) (Fq2.canonical_mul h2 h0)).1.trans
            (int_emod_congr_add ha02Z.1 ha20Z.1))
          ha11Z.1]
    exact congrArg (· % pZ)
      (ch_real_diff_int (valZ a0.c0) (valZ a0.c1) (valZ a1.c0) (valZ a1.c1)
        (valZ a2.c0) (valZ a2.c1))
  · rw [(valZ_fq2_sub hsub0C hs4C).2,
        int_emod_congr_sub
          ((valZ_fq2_sub hsumC hs0C).2.trans
            (int_emod_congr_sub
              ((valZ_fq2_add (Fq2.canonical_add hs1C hs2C) hs3C).2.trans
                (int_emod_congr_add
                  ((valZ_fq2_add hs1C hs2C).2.trans (int_emod_congr_add hs1Z1 hs2Z1))
                  hs3Z1))
              hs0Z.2))
          hs4Z.2,
        (valZ_fq2_add (Fq2.canonical_add (Fq2.canonical_mul h0 h2) (Fq2.canonical_mul h2 h0))
          (Fq2.canonical_mul h1 h1)).2,
        int_emod_congr_add
          ((valZ_fq2_add (Fq2.canonical_mul h0 h2) (Fq2.canonical_mul h2 h0)).2.trans
            (int_emod_congr_add ha02Z.2 ha20Z.2))
          ha11Z.2]
    exact congrArg (· % pZ)
      (ch_imag_int (valZ a0.c0) (valZ a0.c1) (valZ a1.c0) (valZ a1.c1) (valZ a2.c0) (valZ a2.c1))

/-! ## `Fq6` Canonicality and Algebraic Soundness -/

namespace Fq6

theorem canonical_zero : Canonical zero :=
  ⟨Fq2.canonical_zero, Fq2.canonical_zero, Fq2.canonical_zero⟩

theorem canonical_one : Canonical one :=
  ⟨Fq2.canonical_one, Fq2.canonical_zero, Fq2.canonical_zero⟩

theorem canonical_add {a b : Fq6} (ha : Canonical a) (hb : Canonical b) : Canonical (add a b) :=
  ⟨Fq2.canonical_add ha.1 hb.1, Fq2.canonical_add ha.2.1 hb.2.1, Fq2.canonical_add ha.2.2 hb.2.2⟩

theorem canonical_sub {a b : Fq6} (ha : Canonical a) (hb : Canonical b) : Canonical (sub a b) :=
  ⟨Fq2.canonical_sub ha.1 hb.1, Fq2.canonical_sub ha.2.1 hb.2.1, Fq2.canonical_sub ha.2.2 hb.2.2⟩

theorem canonical_neg {a : Fq6} (ha : Canonical a) : Canonical (neg a) :=
  ⟨Fq2.canonical_neg ha.1, Fq2.canonical_neg ha.2.1, Fq2.canonical_neg ha.2.2⟩

theorem canonical_mulByV {a : Fq6} (ha : Canonical a) : Canonical (mulByV a) :=
  ⟨Fq2.canonical_mulByNonResidue ha.2.2, ha.1, ha.2.1⟩

theorem canonical_mul {a b : Fq6} (ha : Canonical a) (hb : Canonical b) : Canonical (mul a b) := by
  unfold mul Canonical; dsimp only
  have hv0 := Fq2.canonical_mul ha.1 hb.1
  have hv1 := Fq2.canonical_mul ha.2.1 hb.2.1
  have hv2 := Fq2.canonical_mul ha.2.2 hb.2.2
  have ht0 := Fq2.canonical_sub
    (Fq2.canonical_sub (Fq2.canonical_mul (Fq2.canonical_add ha.2.1 ha.2.2)
      (Fq2.canonical_add hb.2.1 hb.2.2)) hv1) hv2
  have ht1 := Fq2.canonical_sub
    (Fq2.canonical_sub (Fq2.canonical_mul (Fq2.canonical_add ha.1 ha.2.1)
      (Fq2.canonical_add hb.1 hb.2.1)) hv0) hv1
  have ht2 := Fq2.canonical_sub
    (Fq2.canonical_sub (Fq2.canonical_mul (Fq2.canonical_add ha.1 ha.2.2)
      (Fq2.canonical_add hb.1 hb.2.2)) hv0) hv2
  exact ⟨Fq2.canonical_add hv0 (Fq2.canonical_mulByNonResidue ht0),
         Fq2.canonical_add ht1 (Fq2.canonical_mulByNonResidue hv2),
         Fq2.canonical_add ht2 hv1⟩

theorem canonical_sqr {a : Fq6} (ha : Canonical a) : Canonical (sqr a) := by
  unfold sqr Canonical; dsimp only
  have hs0 := Fq2.canonical_sqr ha.1
  have hab := Fq2.canonical_mul ha.1 ha.2.1
  have hs1 := Fq2.canonical_add hab hab
  have hs2 := Fq2.canonical_sqr (Fq2.canonical_sub (Fq2.canonical_add ha.1 ha.2.2) ha.2.1)
  have hbc := Fq2.canonical_mul ha.2.1 ha.2.2
  have hs3 := Fq2.canonical_add hbc hbc
  have hs4 := Fq2.canonical_sqr ha.2.2
  exact ⟨Fq2.canonical_add hs0 (Fq2.canonical_mulByNonResidue hs3),
         Fq2.canonical_add hs1 (Fq2.canonical_mulByNonResidue hs4),
         Fq2.canonical_sub (Fq2.canonical_sub (Fq2.canonical_add (Fq2.canonical_add hs1 hs2) hs3)
           hs0) hs4⟩

theorem canonical_mulBy01 {a : Fq6} {b0 b1 : Fq2}
    (ha : Canonical a) (hb0 : Fq2.Canonical b0) (hb1 : Fq2.Canonical b1) :
    Canonical (mulBy01 a b0 b1) := by
  unfold mulBy01 Canonical; dsimp only
  have haa := Fq2.canonical_mul ha.1 hb0
  have hbb := Fq2.canonical_mul ha.2.1 hb1
  exact ⟨Fq2.canonical_add haa (Fq2.canonical_mulByNonResidue (Fq2.canonical_mul ha.2.2 hb1)),
         Fq2.canonical_sub (Fq2.canonical_sub
           (Fq2.canonical_mul (Fq2.canonical_add ha.1 ha.2.1) (Fq2.canonical_add hb0 hb1)) haa) hbb,
         Fq2.canonical_add (Fq2.canonical_mul ha.2.2 hb0) hbb⟩

theorem canonical_mulBy1 {a : Fq6} {b1 : Fq2} (ha : Canonical a) (hb1 : Fq2.Canonical b1) :
    Canonical (mulBy1 a b1) :=
  ⟨Fq2.canonical_mulByNonResidue (Fq2.canonical_mul ha.2.2 hb1),
   Fq2.canonical_mul ha.1 hb1, Fq2.canonical_mul ha.2.1 hb1⟩

theorem mul_eq_direct {a b : Fq6} (ha : Canonical a) (hb : Canonical b) :
    mul a b =
      ⟨Fq2.add (Fq2.mul a.c0 b.c0)
         (Fq2.mulByNonResidue (Fq2.add (Fq2.mul a.c1 b.c2) (Fq2.mul a.c2 b.c1))),
       Fq2.add (Fq2.add (Fq2.mul a.c0 b.c1) (Fq2.mul a.c1 b.c0))
         (Fq2.mulByNonResidue (Fq2.mul a.c2 b.c2)),
       Fq2.add (Fq2.add (Fq2.mul a.c0 b.c2) (Fq2.mul a.c2 b.c0))
         (Fq2.mul a.c1 b.c1)⟩ := by
  unfold mul; dsimp only
  rw [fq2_karat ha.2.1 ha.2.2 hb.2.1 hb.2.2,
      fq2_karat ha.1 ha.2.1 hb.1 hb.2.1,
      fq2_karat ha.1 ha.2.2 hb.1 hb.2.2]

theorem mul_comm {a b : Fq6} (ha : Canonical a) (hb : Canonical b) : mul a b = mul b a := by
  rw [mul_eq_direct ha hb, mul_eq_direct hb ha]
  refine fq6_mk_congr ?_ ?_ ?_
  · rw [Fq2.mul_comm ha.1 hb.1, Fq2.mul_comm ha.2.1 hb.2.2, Fq2.mul_comm ha.2.2 hb.2.1,
        fq2_add_comm (Fq2.canonical_mul hb.2.2 ha.2.1) (Fq2.canonical_mul hb.2.1 ha.2.2)]
  · rw [Fq2.mul_comm ha.1 hb.2.1, Fq2.mul_comm ha.2.1 hb.1, Fq2.mul_comm ha.2.2 hb.2.2,
        fq2_add_comm (Fq2.canonical_mul hb.2.1 ha.1) (Fq2.canonical_mul hb.1 ha.2.1)]
  · rw [Fq2.mul_comm ha.1 hb.2.2, Fq2.mul_comm ha.2.2 hb.1, Fq2.mul_comm ha.2.1 hb.2.1,
        fq2_add_comm (Fq2.canonical_mul hb.2.2 ha.1) (Fq2.canonical_mul hb.1 ha.2.2)]

theorem sqr_eq_mul {a : Fq6} (ha : Canonical a) : sqr a = mul a a := by
  rw [mul_eq_direct ha ha]
  unfold sqr; dsimp only
  refine fq6_mk_congr ?_ ?_ ?_
  · rw [Fq2.sqr_eq_mul ha.1, Fq2.mul_comm ha.2.2 ha.2.1]
  · rw [Fq2.sqr_eq_mul ha.2.2, Fq2.mul_comm ha.2.1 ha.1]
  · exact fq2_chung_hasan_r2 ha.1 ha.2.1 ha.2.2

theorem mulBy01_eq_mul {a : Fq6} {b0 b1 : Fq2}
    (ha : Canonical a) (hb0 : Fq2.Canonical b0) (hb1 : Fq2.Canonical b1) :
    mulBy01 a b0 b1 = mul a ⟨b0, b1, Fq2.zero⟩ := by
  have hbc : Canonical ⟨b0, b1, Fq2.zero⟩ := ⟨hb0, hb1, Fq2.canonical_zero⟩
  rw [mul_eq_direct ha hbc]
  unfold mulBy01; dsimp only
  refine fq6_mk_congr ?_ ?_ ?_
  · rw [fq2_mul_zero ha.2.1, fq2_zero_add (Fq2.canonical_mul ha.2.2 hb1)]
  · rw [fq2_karat ha.1 ha.2.1 hb0 hb1, fq2_mul_zero ha.2.2, fq2_nr_zero,
        fq2_add_zero
          (Fq2.canonical_add (Fq2.canonical_mul ha.1 hb1) (Fq2.canonical_mul ha.2.1 hb0))]
  · rw [fq2_mul_zero ha.1, fq2_zero_add (Fq2.canonical_mul ha.2.2 hb0)]

theorem mulBy1_eq_mul {a : Fq6} {b1 : Fq2}
    (ha : Canonical a) (hb1 : Fq2.Canonical b1) :
    mulBy1 a b1 = mul a ⟨Fq2.zero, b1, Fq2.zero⟩ := by
  have hbc : Canonical ⟨Fq2.zero, b1, Fq2.zero⟩ :=
    ⟨Fq2.canonical_zero, hb1, Fq2.canonical_zero⟩
  rw [mul_eq_direct ha hbc]
  unfold mulBy1; dsimp only
  refine fq6_mk_congr ?_ ?_ ?_
  · rw [fq2_mul_zero ha.1, fq2_mul_zero ha.2.1, fq2_zero_add (Fq2.canonical_mul ha.2.2 hb1),
        fq2_zero_add (Fq2.canonical_mulByNonResidue (Fq2.canonical_mul ha.2.2 hb1))]
  · rw [fq2_mul_zero ha.2.1, fq2_mul_zero ha.2.2, fq2_nr_zero,
        fq2_add_zero (Fq2.canonical_mul ha.1 hb1), fq2_add_zero (Fq2.canonical_mul ha.1 hb1)]
  · rw [fq2_mul_zero ha.1, fq2_mul_zero ha.2.2, fq2_zero_add Fq2.canonical_zero,
        fq2_zero_add (Fq2.canonical_mul ha.2.1 hb1)]

private theorem add_comm {a b : Fq6} (ha : Canonical a) (hb : Canonical b) : add a b = add b a := by
  unfold add; rw [fq2_add_comm ha.1 hb.1, fq2_add_comm ha.2.1 hb.2.1, fq2_add_comm ha.2.2 hb.2.2]

private theorem add_assoc {a b c : Fq6}
    (ha : Canonical a) (hb : Canonical b) (hc : Canonical c) :
    add (add a b) c = add a (add b c) := by
  unfold add
  rw [fq2_add_assoc ha.1 hb.1 hc.1, fq2_add_assoc ha.2.1 hb.2.1 hc.2.1,
      fq2_add_assoc ha.2.2 hb.2.2 hc.2.2]

private theorem neg_neg {a : Fq6} (ha : Canonical a) : neg (neg a) = a := by
  cases a; unfold neg; dsimp only
  rw [fq2_neg_neg ha.1, fq2_neg_neg ha.2.1, fq2_neg_neg ha.2.2]

private theorem add_sub_cancel {a b : Fq6} (ha : Canonical a) (hb : Canonical b) :
    sub (add a b) b = a := by
  cases a; cases b; unfold sub add; dsimp only
  rw [fq2_add_sub_cancel ha.1 hb.1, fq2_add_sub_cancel ha.2.1 hb.2.1,
      fq2_add_sub_cancel ha.2.2 hb.2.2]

private theorem mul_add {a b c : Fq6}
    (ha : Canonical a) (hb : Canonical b) (hc : Canonical c) :
    mul a (add b c) = add (mul a b) (mul a c) := by
  rw [mul_eq_direct ha (canonical_add hb hc), mul_eq_direct ha hb, mul_eq_direct ha hc]
  unfold add; dsimp only
  have h0b0 := Fq2.canonical_mul ha.1 hb.1
  have h0c0 := Fq2.canonical_mul ha.1 hc.1
  have h1b2 := Fq2.canonical_mul ha.2.1 hb.2.2
  have h1c2 := Fq2.canonical_mul ha.2.1 hc.2.2
  have h2b1 := Fq2.canonical_mul ha.2.2 hb.2.1
  have h2c1 := Fq2.canonical_mul ha.2.2 hc.2.1
  have h0b1 := Fq2.canonical_mul ha.1 hb.2.1
  have h0c1 := Fq2.canonical_mul ha.1 hc.2.1
  have h1b0 := Fq2.canonical_mul ha.2.1 hb.1
  have h1c0 := Fq2.canonical_mul ha.2.1 hc.1
  have h2b2 := Fq2.canonical_mul ha.2.2 hb.2.2
  have h2c2 := Fq2.canonical_mul ha.2.2 hc.2.2
  have h0b2 := Fq2.canonical_mul ha.1 hb.2.2
  have h0c2 := Fq2.canonical_mul ha.1 hc.2.2
  have h2b0 := Fq2.canonical_mul ha.2.2 hb.1
  have h2c0 := Fq2.canonical_mul ha.2.2 hc.1
  have h1b1 := Fq2.canonical_mul ha.2.1 hb.2.1
  have h1c1 := Fq2.canonical_mul ha.2.1 hc.2.1
  have h4 : ∀ {w x y z : Fq2}, Fq2.Canonical w → Fq2.Canonical x → Fq2.Canonical y →
      Fq2.Canonical z → Fq2.add (Fq2.add w x) (Fq2.add y z) =
        Fq2.add (Fq2.add w y) (Fq2.add x z) := by
    intro w x y z hw hx hy hz
    rw [fq2_add_assoc hw hx (Fq2.canonical_add hy hz), ← fq2_add_assoc hx hy hz,
        fq2_add_comm hx hy, fq2_add_assoc hy hx hz,
        ← fq2_add_assoc hw hy (Fq2.canonical_add hx hz)]
  refine fq6_mk_congr ?_ ?_ ?_
  · rw [fq2_mul_add ha.1 hb.1 hc.1, fq2_mul_add ha.2.1 hb.2.2 hc.2.2,
        fq2_mul_add ha.2.2 hb.2.1 hc.2.1, h4 h1b2 h1c2 h2b1 h2c1,
        fq2_nr_add (Fq2.canonical_add h1b2 h2b1) (Fq2.canonical_add h1c2 h2c1),
        h4 h0b0 h0c0 (Fq2.canonical_mulByNonResidue (Fq2.canonical_add h1b2 h2b1))
          (Fq2.canonical_mulByNonResidue (Fq2.canonical_add h1c2 h2c1))]
  · rw [fq2_mul_add ha.1 hb.2.1 hc.2.1, fq2_mul_add ha.2.1 hb.1 hc.1,
        fq2_mul_add ha.2.2 hb.2.2 hc.2.2, h4 h0b1 h0c1 h1b0 h1c0,
        fq2_nr_add h2b2 h2c2,
        h4 (Fq2.canonical_add h0b1 h1b0) (Fq2.canonical_add h0c1 h1c0)
          (Fq2.canonical_mulByNonResidue h2b2) (Fq2.canonical_mulByNonResidue h2c2)]
  · rw [fq2_mul_add ha.1 hb.2.2 hc.2.2, fq2_mul_add ha.2.2 hb.1 hc.1,
        fq2_mul_add ha.2.1 hb.2.1 hc.2.1, h4 h0b2 h0c2 h2b0 h2c0,
        h4 (Fq2.canonical_add h0b2 h2b0) (Fq2.canonical_add h0c2 h2c0) h1b1 h1c1]

private theorem add_mul {a b c : Fq6}
    (ha : Canonical a) (hb : Canonical b) (hc : Canonical c) :
    mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm (canonical_add ha hb) hc, mul_add hc ha hb, mul_comm hc ha, mul_comm hc hb]

private theorem mul_mulByV_right {a b : Fq6} (ha : Canonical a) (hb : Canonical b) :
    mul a (mulByV b) = mulByV (mul a b) := by
  rw [mul_eq_direct ha (canonical_mulByV hb), mul_eq_direct ha hb]
  unfold mulByV; dsimp only
  have h02 := Fq2.canonical_mul ha.1 hb.2.2
  have h20 := Fq2.canonical_mul ha.2.2 hb.1
  have h11 := Fq2.canonical_mul ha.2.1 hb.2.1
  have h00 := Fq2.canonical_mul ha.1 hb.1
  have h12 := Fq2.canonical_mul ha.2.1 hb.2.2
  have h21 := Fq2.canonical_mul ha.2.2 hb.2.1
  have h01 := Fq2.canonical_mul ha.1 hb.2.1
  have h10 := Fq2.canonical_mul ha.2.1 hb.1
  have h22 := Fq2.canonical_mul ha.2.2 hb.2.2
  refine fq6_mk_congr ?_ ?_ ?_
  · rw [fq2_mul_nr_right ha.1 hb.2.2, fq2_nr_add (Fq2.canonical_add h02 h20) h11,
        fq2_nr_add h02 h20, fq2_nr_add h11 h20,
        fq2_add_assoc (Fq2.canonical_mulByNonResidue h02)
          (Fq2.canonical_mulByNonResidue h20) (Fq2.canonical_mulByNonResidue h11),
        fq2_add_comm (Fq2.canonical_mulByNonResidue h20) (Fq2.canonical_mulByNonResidue h11)]
  · rw [fq2_mul_nr_right ha.2.1 hb.2.2, fq2_add_comm h00 (Fq2.canonical_mulByNonResidue h12),
        fq2_add_assoc (Fq2.canonical_mulByNonResidue h12) h00 (Fq2.canonical_mulByNonResidue h21),
        fq2_add_comm h00 (Fq2.canonical_mulByNonResidue h21),
        ← fq2_add_assoc (Fq2.canonical_mulByNonResidue h12)
          (Fq2.canonical_mulByNonResidue h21) h00,
        fq2_add_comm (Fq2.canonical_add (Fq2.canonical_mulByNonResidue h12)
          (Fq2.canonical_mulByNonResidue h21)) h00,
        ← fq2_nr_add h12 h21]
  · rw [fq2_mul_nr_right ha.2.2 hb.2.2,
        fq2_add_comm h01 (Fq2.canonical_mulByNonResidue h22),
        fq2_add_assoc (Fq2.canonical_mulByNonResidue h22) h01 h10,
        fq2_add_comm (Fq2.canonical_mulByNonResidue h22) (Fq2.canonical_add h01 h10)]

private theorem karat {a b c d : Fq6}
    (ha : Canonical a) (hb : Canonical b) (hc : Canonical c) (hd : Canonical d) :
    sub (sub (mul (add a b) (add c d)) (mul a c)) (mul b d) =
      add (mul a d) (mul b c) := by
  have hac := canonical_mul ha hc
  have had := canonical_mul ha hd
  have hbc := canonical_mul hb hc
  have hbd := canonical_mul hb hd
  have hexp : mul (add a b) (add c d) =
      add (add (add (mul a d) (mul b c)) (mul b d)) (mul a c) := by
    rw [add_mul ha hb (canonical_add hc hd), mul_add ha hc hd, mul_add hb hc hd]
    rw [add_comm hac had, add_assoc had hac (canonical_add hbc hbd),
        ← add_assoc hac hbc hbd, add_comm hac hbc,
        add_assoc hbc hac hbd, add_comm hac hbd,
        ← add_assoc hbc hbd hac, ← add_assoc had (canonical_add hbc hbd) hac,
        ← add_assoc had hbc hbd]
  rw [hexp, add_sub_cancel (canonical_add (canonical_add had hbc) hbd) hac,
      add_sub_cancel (canonical_add had hbc) hbd]

end Fq6

/-! ## `Fq12` Canonicality and Algebraic Soundness -/

namespace Fq12

theorem canonical_zero : Canonical zero := ⟨Fq6.canonical_zero, Fq6.canonical_zero⟩
theorem canonical_one : Canonical one := ⟨Fq6.canonical_one, Fq6.canonical_zero⟩

theorem canonical_add {a b : Fq12} (ha : Canonical a) (hb : Canonical b) : Canonical (add a b) :=
  ⟨Fq6.canonical_add ha.1 hb.1, Fq6.canonical_add ha.2 hb.2⟩

theorem canonical_sub {a b : Fq12} (ha : Canonical a) (hb : Canonical b) : Canonical (sub a b) :=
  ⟨Fq6.canonical_sub ha.1 hb.1, Fq6.canonical_sub ha.2 hb.2⟩

theorem canonical_neg {a : Fq12} (ha : Canonical a) : Canonical (neg a) :=
  ⟨Fq6.canonical_neg ha.1, Fq6.canonical_neg ha.2⟩

theorem canonical_conj {a : Fq12} (ha : Canonical a) : Canonical (conj a) :=
  ⟨ha.1, Fq6.canonical_neg ha.2⟩

theorem canonical_mul {a b : Fq12} (ha : Canonical a) (hb : Canonical b) : Canonical (mul a b) := by
  unfold mul Canonical; dsimp only
  have hv0 := Fq6.canonical_mul ha.1 hb.1
  have hv1 := Fq6.canonical_mul ha.2 hb.2
  exact ⟨Fq6.canonical_add hv0 (Fq6.canonical_mulByV hv1),
         Fq6.canonical_sub (Fq6.canonical_sub
           (Fq6.canonical_mul (Fq6.canonical_add ha.1 ha.2) (Fq6.canonical_add hb.1 hb.2))
           hv0) hv1⟩

theorem canonical_sqr {a : Fq12} (ha : Canonical a) : Canonical (sqr a) := by
  unfold sqr Canonical; dsimp only
  have hab := Fq6.canonical_mul ha.1 ha.2
  exact ⟨Fq6.canonical_sub
           (Fq6.canonical_mul (Fq6.canonical_add ha.1 ha.2)
             (Fq6.canonical_add ha.1 (Fq6.canonical_mulByV ha.2)))
           (Fq6.canonical_add hab (Fq6.canonical_mulByV hab)),
         Fq6.canonical_add hab hab⟩

theorem canonical_mulBy014 {a : Fq12} {c0 c1 c4 : Fq2}
    (ha : Canonical a) (hc0 : Fq2.Canonical c0)
    (hc1 : Fq2.Canonical c1) (hc4 : Fq2.Canonical c4) :
    Canonical (mulBy014 a c0 c1 c4) := by
  unfold mulBy014 Canonical; dsimp only
  have haa := Fq6.canonical_mulBy01 ha.1 hc0 hc1
  have hbb := Fq6.canonical_mulBy1 ha.2 hc4
  exact ⟨Fq6.canonical_add haa (Fq6.canonical_mulByV hbb),
         Fq6.canonical_sub (Fq6.canonical_sub
           (Fq6.canonical_mulBy01 (Fq6.canonical_add ha.1 ha.2) hc0 (Fq2.canonical_add hc1 hc4))
           haa) hbb⟩

theorem conj_conj {a : Fq12} (ha : Canonical a) : conj (conj a) = a := by
  cases a; unfold conj; dsimp only; rw [Fq6.neg_neg ha.2]

theorem mul_eq_direct {a b : Fq12} (ha : Canonical a) (hb : Canonical b) :
    mul a b =
      ⟨Fq6.add (Fq6.mul a.c0 b.c0) (Fq6.mulByV (Fq6.mul a.c1 b.c1)),
       Fq6.add (Fq6.mul a.c0 b.c1) (Fq6.mul a.c1 b.c0)⟩ := by
  unfold mul; dsimp only
  rw [Fq6.karat ha.1 ha.2 hb.1 hb.2]

theorem mul_comm {a b : Fq12} (ha : Canonical a) (hb : Canonical b) : mul a b = mul b a := by
  rw [mul_eq_direct ha hb, mul_eq_direct hb ha]
  refine fq12_mk_congr ?_ ?_
  · rw [Fq6.mul_comm ha.1 hb.1, Fq6.mul_comm ha.2 hb.2]
  · rw [Fq6.mul_comm ha.1 hb.2, Fq6.mul_comm ha.2 hb.1,
        Fq6.add_comm (Fq6.canonical_mul hb.2 ha.1) (Fq6.canonical_mul hb.1 ha.2)]

theorem sqr_eq_mul {a : Fq12} (ha : Canonical a) : sqr a = mul a a := by
  rw [mul_eq_direct ha ha]
  unfold sqr; dsimp only
  have h00 := Fq6.canonical_mul ha.1 ha.1
  have h01 := Fq6.canonical_mul ha.1 ha.2
  have h11 := Fq6.canonical_mul ha.2 ha.2
  have hv01 := Fq6.canonical_mulByV h01
  have hv11 := Fq6.canonical_mulByV h11
  refine fq12_mk_congr ?_ ?_
  · have hexp : Fq6.mul (Fq6.add a.c0 a.c1) (Fq6.add a.c0 (Fq6.mulByV a.c1)) =
        Fq6.add (Fq6.add (Fq6.mul a.c0 a.c0) (Fq6.mulByV (Fq6.mul a.c1 a.c1)))
          (Fq6.add (Fq6.mul a.c0 a.c1) (Fq6.mulByV (Fq6.mul a.c0 a.c1))) := by
      rw [Fq6.add_mul ha.1 ha.2 (Fq6.canonical_add ha.1 (Fq6.canonical_mulByV ha.2)),
          Fq6.mul_add ha.1 ha.1 (Fq6.canonical_mulByV ha.2),
          Fq6.mul_add ha.2 ha.1 (Fq6.canonical_mulByV ha.2),
          Fq6.mul_mulByV_right ha.1 ha.2, Fq6.mul_mulByV_right ha.2 ha.2,
          Fq6.mul_comm ha.2 ha.1]
      rw [Fq6.add_assoc h00 hv01 (Fq6.canonical_add h01 hv11),
          ← Fq6.add_assoc hv01 h01 hv11, Fq6.add_comm hv01 h01,
          Fq6.add_comm (Fq6.canonical_add h01 hv01) hv11,
          ← Fq6.add_assoc h00 hv11 (Fq6.canonical_add h01 hv01)]
    rw [hexp, Fq6.add_sub_cancel (Fq6.canonical_add h00 hv11) (Fq6.canonical_add h01 hv01)]
  · rw [Fq6.mul_comm ha.2 ha.1]

theorem mulBy014_eq_mul {a : Fq12} {c0 c1 c4 : Fq2}
    (ha : Canonical a) (hc0 : Fq2.Canonical c0)
    (hc1 : Fq2.Canonical c1) (hc4 : Fq2.Canonical c4) :
    mulBy014 a c0 c1 c4 =
      mul a ⟨⟨c0, c1, Fq2.zero⟩, ⟨Fq2.zero, c4, Fq2.zero⟩⟩ := by
  unfold mulBy014 mul; dsimp only
  have hsum : Fq6.add ⟨c0, c1, Fq2.zero⟩ ⟨Fq2.zero, c4, Fq2.zero⟩ =
      ⟨c0, Fq2.add c1 c4, Fq2.zero⟩ := by
    unfold Fq6.add; dsimp only
    rw [fq2_add_zero hc0, fq2_zero_add Fq2.canonical_zero]
  rw [hsum, Fq6.mulBy01_eq_mul ha.1 hc0 hc1, Fq6.mulBy1_eq_mul ha.2 hc4,
      Fq6.mulBy01_eq_mul (Fq6.canonical_add ha.1 ha.2) hc0 (Fq2.canonical_add hc1 hc4)]

end Fq12

end IxMP.Field.Bls12381
