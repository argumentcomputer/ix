import IxMP.Nat.Lehmer
import IxMP.Nat.Proof.Sub
import IxMP.Nat.Proof.Cmp
import IxMP.Nat.Proof.DivSmall
import IxMP.Mpn.Proof.Row
import IxMP.Mpn.Proof.Limb

/-!
# The pieces of Lehmer's `gcd` (`IxMP.Nat.Proof.Lehmer`)

* `toNat_wordGcd`: `wordGcd a b` is `Nat.gcd a b`;
* `toNat_gcdLimb`: `gcdLimb x d` is `Nat.gcd x d` for `d ≠ 0`;
* `toNat_mulLimbN`: `mulLimbN x w` is `x * w`;
* `matOk_spec`: an accepted matrix has `p s = q r + 1`;
* `gcd_unimodular`: for `p s = q r + 1`, `p a ≥ q b` and `s b ≥ r a`,
  `Nat.gcd (p a - q b) (s b - r a) = Nat.gcd a b` (the inverse matrix `[[s, q], [r, p]]` gives back
  `a` and `b`);
* `gcd_lehmer`: the same for a Lehmer step as `IxMP.Natural.gcd` takes it.

Nothing here is about `lehmerMat`: the checks are what the step relies on.
-/

set_option autoImplicit false

namespace IxMP.Natural

open IxMP.Spec

private theorem two_mul_mod_lt {a b : Nat} (hle : b ≤ a) (hb : 0 < b) : 2 * (a % b) < a := by
  have hdm := Nat.div_add_mod a b
  have hmod : a % b < b := Nat.mod_lt a hb
  have hq : 1 ≤ a / b := (Nat.le_div_iff_mul_le hb).mpr (by omega)
  have hbm : b ≤ b * (a / b) := Nat.le_mul_of_pos_right b hq
  omega

private theorem toNat_wordGcdLoop (a b : UInt64) (f : Nat)
    (hle : b.toNat ≤ a.toNat) (hf : b.toNat = 0 ∨ a.toNat * b.toNat < 2 ^ f) :
    (wordGcdLoop a b f).toNat = Nat.gcd a.toNat b.toNat := by
  induction f generalizing a b with
  | zero =>
    rw [wordGcdLoop]
    have hb0 : b.toNat = 0 := by
      rcases hf with h0 | hlt
      · exact h0
      · simp only [Nat.pow_zero] at hlt
        rcases Nat.mul_eq_zero.mp (show a.toNat * b.toNat = 0 by omega) with ha0 | hb0 <;> omega
    rw [hb0, Nat.gcd_zero_right]
  | succ f ih =>
    rw [wordGcdLoop]
    by_cases h : b = 0
    · rw [ite_eq_left h, h, UInt64.toNat_zero, Nat.gcd_zero_right]
    · rw [ite_eq_right h]
      have hne : b.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp (e.trans UInt64.toNat_zero.symm))
      have hbpos : 0 < b.toNat := by omega
      have hmlt : (a % b).toNat < b.toNat := by rw [UInt64.toNat_mod]; exact Nat.mod_lt _ hbpos
      have hf' : (a % b).toNat = 0 ∨ b.toNat * (a % b).toNat < 2 ^ f := by
        rcases hf with h0 | hlt
        · omega
        · right
          rw [UInt64.toNat_mod]
          have h2 := two_mul_mod_lt hle hbpos
          have h1 : b.toNat * (2 * (a.toNat % b.toNat)) < b.toNat * a.toNat :=
            Nat.mul_lt_mul_of_pos_left h2 hbpos
          have hc1 : 2 * (b.toNat * (a.toNat % b.toNat)) = b.toNat * (2 * (a.toNat % b.toNat)) := by ac_rfl
          have hc2 : b.toNat * a.toNat = a.toNat * b.toNat := Nat.mul_comm _ _
          have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [Nat.pow_succ, Nat.mul_comm]
          exact Nat.lt_of_mul_lt_mul_left (by omega : 2 * (b.toNat * (a.toNat % b.toNat)) < 2 * 2 ^ f)
      rw [ih b (a % b) (Nat.le_of_lt hmlt) hf', UInt64.toNat_mod,
        Nat.gcd_comm a.toNat b.toNat, Nat.gcd_rec b.toNat a.toNat, Nat.gcd_comm]

/-- **`wordGcd` is `Nat.gcd`.** -/
theorem toNat_wordGcd (a b : UInt64) : (wordGcd a b).toNat = Nat.gcd a.toNat b.toNat := by
  have hprod : a.toNat * b.toNat < 2 ^ 130 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_lt_of_lt a.toNat_lt_size b.toNat_lt_size) (by decide)
  unfold wordGcd
  by_cases h : a < b
  · rw [ite_eq_left h, toNat_wordGcdLoop b a 130 (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h))
      (.inr (by rw [Nat.mul_comm]; exact hprod)), Nat.gcd_comm]
  · rw [ite_eq_right h, toNat_wordGcdLoop a b 130
      (Nat.le_of_not_lt fun hlt => h (UInt64.lt_iff_toNat_lt.mpr hlt)) (.inr hprod)]

/-- A natural below `2^64` has at most one limb. -/
theorem size_le_one_of_lt (x : Natural) (h : x.toNat < 2 ^ 64) : x.limbs.size ≤ 1 := by
  apply Nat.le_of_not_lt
  intro hs
  have hge := le_natOfLimbs_of_canonical x.limbs x.canonical (by omega)
  have hp : (2 ^ 64) ^ 1 ≤ (2 ^ 64) ^ (x.limbs.size - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_one] at hp
  unfold toNat at h
  omega

/-- **`gcdLimb` is `Nat.gcd`** for a non-zero limb. -/
theorem toNat_gcdLimb (x : Natural) (d : UInt64) (hd : 0 < d.toNat) :
    (gcdLimb x d).toNat = Nat.gcd x.toNat d.toNat := by
  unfold gcdLimb
  by_cases h1 : x.limbs.size = 1
  · rw [dite_eq_left h1]
    dsimp only
    rw [toNat_push1, toNat_wordGcd, ← toNat_limb0 x h1]
  · rw [dite_eq_right h1]
    dsimp only
    have hr := toNat_modW x d hd
    have hlt : (modW x d).toNat < 2 ^ 64 := by
      rw [hr]
      exact Nat.lt_trans (Nat.mod_lt x.toNat hd) (UInt64.toNat_lt d)
    have hs1 := size_le_one_of_lt (modW x d) hlt
    by_cases h : 0 < (modW x d).limbs.size
    · rw [dite_eq_left h, toNat_push1, toNat_wordGcd,
        ← toNat_limb0 (modW x d) (by omega), hr, Nat.gcd_comm x.toNat d.toNat,
        Nat.gcd_rec d.toNat x.toNat, Nat.gcd_comm (x.toNat % d.toNat) d.toNat]
    · rw [dite_eq_right h, toNat_push1]
      have hz : (modW x d).toNat = 0 := by
        unfold toNat
        rw [natOfLimbs_toList, show (modW x d).limbs.size = 0 by omega, natOfWindow_zero]
      rw [hr] at hz
      rw [Nat.gcd_comm, Nat.gcd_rec d.toNat x.toNat, hz, Nat.gcd_zero_left]

/-- **`mulLimbN x w` is `x * w`.** -/
theorem toNat_mulLimbN (x : Natural) (w : UInt64) : (mulLimbN x w).toNat = x.toNat * w.toNat := by
  unfold mulLimbN
  have hs : x.limbs.size < (x.limbs.push 0).size := by rw [Array.size_push]; omega
  obtain ⟨h1, _, h3⟩ := Mpn.mulRow_spec (x.limbs.push 0) x.limbs w hs
  rw [toNat_ofLimbs, natOfLimbs_toList, h1, Array.size_push, h3]
  unfold toNat
  rw [natOfLimbs_toList]

/-- **An accepted cofactor matrix is unimodular**: `p s = q r + 1`. -/
theorem matOk_spec (p q r s : UInt64) (h : matOk p q r s = 1) :
    p.toNat * s.toNat = q.toNat * r.toNat + 1 := by
  unfold matOk at h
  dsimp only at h
  have hp := IxMP.Word.mulWide_spec p s
  have hq := IxMP.Word.mulWide_spec q r
  have hz : (0 : UInt64).toNat ≤ 1 := by rw [UInt64.toNat_zero]; omega
  obtain ⟨e1, _⟩ := Mpn.addCarry_limb (IxMP.Word.mulWideLo q r) 1 0 hz
  rw [UInt64.toNat_zero, UInt64.toNat_one] at e1
  have hqb : q.toNat * r.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by have := UInt64.toNat_lt q; omega) (by have := UInt64.toNat_lt r; omega)
  have hl1 := UInt64.toNat_lt (IxMP.Word.mulWideLo q r)
  have hl2 := UInt64.toNat_lt (IxMP.Word.mulWideLo p s)
  by_cases h1 : IxMP.Word.mulWideLo p s = IxMP.Word.addCarryLo (IxMP.Word.mulWideLo q r) 1 0
  · rw [ite_eq_left h1] at h
    by_cases h2 : IxMP.Word.mulWideHi p s =
        IxMP.Word.mulWideHi q r + IxMP.Word.addCarryOut (IxMP.Word.mulWideLo q r) 1 0
    · have e2 := congrArg UInt64.toNat h2
      have e1' := congrArg UInt64.toNat h1
      rw [UInt64.toNat_add] at e2
      omega
    · rw [ite_eq_right h2] at h
      exact absurd h (by decide)
  · rw [ite_eq_right h1] at h
    exact absurd h (by decide)

/-- **A unimodular step keeps the gcd**: for `p s = q r + 1`, `q b ≤ p a` and `r a ≤ s b`,
`Nat.gcd (p a - q b) (s b - r a) = Nat.gcd a b`. -/
theorem gcd_unimodular (a b p q r s : Nat) (hdet : p * s = q * r + 1)
    (h1 : b * q ≤ a * p) (h2 : a * r ≤ b * s) :
    Nat.gcd (a * p - b * q) (b * s - a * r) = Nat.gcd a b := by
  generalize hA : a * p - b * q = A
  generalize hB : b * s - a * r = B
  have eA : A + b * q = a * p := by omega
  have eB : B + a * r = b * s := by omega
  have ha : s * A + q * B = a := by
    have x1 : s * (A + b * q) = s * (a * p) := by rw [eA]
    have x2 : q * (B + a * r) = q * (b * s) := by rw [eB]
    have x3 : a * (p * s) = a * (q * r + 1) := by rw [hdet]
    simp only [Nat.mul_add, Nat.mul_one] at x1 x2 x3
    simp only [Nat.mul_comm, Nat.mul_left_comm] at x1 x2 x3 ⊢
    omega
  have hb : r * A + p * B = b := by
    have x1 : r * (A + b * q) = r * (a * p) := by rw [eA]
    have x2 : p * (B + a * r) = p * (b * s) := by rw [eB]
    have x3 : b * (p * s) = b * (q * r + 1) := by rw [hdet]
    simp only [Nat.mul_add, Nat.mul_one] at x1 x2 x3
    simp only [Nat.mul_comm, Nat.mul_left_comm] at x1 x2 x3 ⊢
    omega
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · rw [← ha]
      exact Nat.dvd_add (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left A B) s)
        (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right A B) q)
    · rw [← hb]
      exact Nat.dvd_add (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left A B) r)
        (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right A B) p)
  · apply Nat.dvd_gcd
    · rw [← hA]
      exact Nat.dvd_sub (Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left a b) p)
        (Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_right a b) q)
    · rw [← hB]
      exact Nat.dvd_sub (Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_right a b) s)
        (Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left a b) r)

/-- **One Lehmer step keeps the gcd**: with an accepted matrix and both products ordered, the gcd of
`p x - q y` and `s y - r x` is `Nat.gcd x y`. -/
theorem gcd_lehmer (x y : Natural) (p q r s : UInt64) (hd : matOk p q r s = 1)
    (hb1 : ble (mulLimbN y q) (mulLimbN x p) = true)
    (hb2 : ble (mulLimbN x r) (mulLimbN y s) = true) :
    Nat.gcd (sub (mulLimbN x p) (mulLimbN y q)).toNat (sub (mulLimbN y s) (mulLimbN x r)).toNat
      = Nat.gcd x.toNat y.toNat := by
  rw [ble_eq] at hb1 hb2
  have h1 := of_decide_eq_true hb1
  have h2 := of_decide_eq_true hb2
  rw [toNat_mulLimbN, toNat_mulLimbN] at h1 h2
  rw [toNat_sub, toNat_sub, toNat_mulLimbN, toNat_mulLimbN, toNat_mulLimbN, toNat_mulLimbN]
  exact gcd_unimodular _ _ _ _ _ _ (matOk_spec p q r s hd) h1 h2

end IxMP.Natural
