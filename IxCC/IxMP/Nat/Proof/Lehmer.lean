import IxMP.Nat.Lehmer
import IxMP.Nat.Proof.Sub
import IxMP.Nat.Proof.Cmp
import IxMP.Nat.Proof.DivLimb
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

theorem toNat_wordGcd_lt : ∀ (n : Nat) (a b : UInt64), b.toNat < n →
    (wordGcd a b).toNat = Nat.gcd a.toNat b.toNat := by
  intro n
  induction n with
  | zero =>
    intro a b h
    omega
  | succ n ih =>
    intro a b hb
    rw [wordGcd]
    by_cases h : b = 0
    · rw [dite_eq_left h, h, UInt64.toNat_zero, Nat.gcd_zero_right]
    · rw [dite_eq_right h]
      have hne : b.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp (e.trans UInt64.toNat_zero.symm))
      have hm : (a % b).toNat = a.toNat % b.toNat := UInt64.toNat_mod a b
      have hlt := Nat.mod_lt a.toNat (show 0 < b.toNat by omega)
      have hn : (a % b).toNat < n := by
        rw [hm]
        exact Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ hb)
      rw [ih b (a % b) hn, hm, Nat.gcd_comm a.toNat b.toNat, Nat.gcd_rec b.toNat a.toNat,
        Nat.gcd_comm (a.toNat % b.toNat) b.toNat]

/-- **`wordGcd` is `Nat.gcd`.** -/
theorem toNat_wordGcd (a b : UInt64) : (wordGcd a b).toNat = Nat.gcd a.toNat b.toNat :=
  toNat_wordGcd_lt (b.toNat + 1) a b (Nat.lt_succ_self _)

theorem toNat_push1 (w : UInt64) :
    (ofLimbs ((Array.emptyWithCapacity 1).push w)).toNat = w.toNat := by
  rw [toNat_ofLimbs, toList_push_empty, natOfLimbs_cons, natOfLimbs_nil, Nat.mul_zero, Nat.add_zero]

/-- A natural of one limb is that limb. -/
theorem toNat_limb0 (x : Natural) (h : x.limbs.size = 1) :
    x.toNat = (x.limbs[0]'(by omega)).toNat := by
  unfold toNat
  have e : natOfWindow x.limbs 0 x.limbs.size = natOfWindow x.limbs 0 1 :=
    congrArg (natOfWindow x.limbs 0) h
  rw [natOfLimbs_toList, e, natOfWindow_succ, natOfWindow_zero, Nat.mul_zero, Nat.add_zero,
    limbAt_of_lt (show 0 < x.limbs.size by omega)]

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
    have hr := toNat_modLimb x d
    have hlt : (modLimb x d).toNat < 2 ^ 64 := by
      rw [hr]
      exact Nat.lt_trans (Nat.mod_lt x.toNat hd) (UInt64.toNat_lt d)
    have hs1 := size_le_one_of_lt (modLimb x d) hlt
    by_cases h : 0 < (modLimb x d).limbs.size
    · rw [dite_eq_left h, toNat_push1, toNat_wordGcd,
        ← toNat_limb0 (modLimb x d) (by omega), hr, Nat.gcd_comm x.toNat d.toNat,
        Nat.gcd_rec d.toNat x.toNat, Nat.gcd_comm (x.toNat % d.toNat) d.toNat]
    · rw [dite_eq_right h, toNat_push1]
      have hz : (modLimb x d).toNat = 0 := by
        unfold toNat
        rw [natOfLimbs_toList, show (modLimb x d).limbs.size = 0 by omega, natOfWindow_zero]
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
