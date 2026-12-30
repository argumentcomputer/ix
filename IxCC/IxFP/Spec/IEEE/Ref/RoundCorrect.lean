/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Spec.IEEE.Ref.Round

/-!
# Correctness of the reference implementation

The reference implementation (`IEEEFloat.Ref`) computes in exact `Nat`/`Int`
arithmetic; here it is proved equal to the rational specification.
-/

namespace IEEEFloat

/-! ## Powers of two in `Rat` -/

namespace RatPow

theorem two_zpow_pos (k : Int) : 0 < (2 : Rat) ^ k := Rat.zpow_pos (by decide)

theorem two_zpow_nonneg (k : Int) : 0 ≤ (2 : Rat) ^ k := Rat.le_of_lt (two_zpow_pos k)

theorem two_zpow_ne_zero (k : Int) : (2 : Rat) ^ k ≠ 0 := by
  have := two_zpow_pos k; intro h; rw [h] at this; exact Rat.lt_irrefl this

theorem two_zpow_add (a b : Int) : (2 : Rat) ^ (a + b) = 2 ^ a * 2 ^ b :=
  Rat.zpow_add (by decide) a b

theorem two_zpow_sub (a b : Int) : (2 : Rat) ^ (a - b) = 2 ^ a / 2 ^ b := by
  have h := two_zpow_add (a - b) b
  have hb := two_zpow_ne_zero b
  rw [Int.sub_add_cancel] at h
  rw [h]; grind

theorem two_zpow_natCast (n : Nat) : (2 : Rat) ^ (n : Int) = ((2 ^ n : Nat) : Rat) := by
  rw [Rat.zpow_natCast, Rat.natCast_pow]; rfl

theorem two_zpow_toNat {s : Int} (h : 0 ≤ s) : ((2 ^ s.toNat : Nat) : Rat) = (2 : Rat) ^ s := by
  rw [← two_zpow_natCast, Int.toNat_of_nonneg h]

theorem one_le_two_zpow {s : Int} (h : 0 ≤ s) : 1 ≤ (2 : Rat) ^ s := by
  rw [← two_zpow_toNat h]
  have : 1 ≤ 2 ^ s.toNat := Nat.one_le_two_pow
  exact_mod_cast this

theorem two_zpow_le {a b : Int} (h : a ≤ b) : (2 : Rat) ^ a ≤ 2 ^ b := by
  have e : b = a + (b - a) := by lia
  rw [e, two_zpow_add]
  have h1 := one_le_two_zpow (s := b - a) (by lia)
  have h2 := two_zpow_pos a
  have := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt h2)
  grind

theorem two_zpow_lt {a b : Int} (h : a < b) : (2 : Rat) ^ a < 2 ^ b := by
  have e : b = (a + 1) + (b - (a + 1)) := by lia
  have h1 := two_zpow_le (a := a + 1) (b := b) (by lia)
  rw [two_zpow_add] at h1
  have := two_zpow_pos a
  grind

theorem two_zpow_lt_iff {a b : Int} : (2 : Rat) ^ a < 2 ^ b ↔ a < b := by
  constructor
  · intro h; false_or_by_contra
    have := two_zpow_le (a := b) (b := a) (by lia); grind
  · exact two_zpow_lt

theorem two_zpow_le_iff {a b : Int} : (2 : Rat) ^ a ≤ 2 ^ b ↔ a ≤ b := by
  constructor
  · intro h; false_or_by_contra
    have := two_zpow_lt (a := b) (b := a) (by lia); grind
  · exact two_zpow_le

end RatPow
end IEEEFloat

namespace IEEEFloat

/-! ## Floors of quotients of naturals -/

namespace RatPow

theorem floor_eq_of_bounds {a : Rat} {t : Int} (h1 : (t : Rat) ≤ a) (h2 : a < (t : Rat) + 1) :
    a.floor = t := by
  have e1 : t ≤ a.floor := Rat.le_floor_iff.mpr h1
  have e2 : a.floor < t + 1 := Rat.floor_lt_iff.mpr (by rw [Rat.intCast_add]; exact h2)
  lia

theorem natDiv_decomp (N D : Nat) (hD : 0 < D) :
    (N : Rat) / D = ((N / D : Nat) : Rat) + ((N % D : Nat) : Rat) / D := by
  have h := Nat.div_add_mod N D
  have hD' : (0 : Rat) < D := by exact_mod_cast hD
  have : (N : Rat) = (D : Rat) * ((N / D : Nat) : Rat) + ((N % D : Nat) : Rat) := by
    exact_mod_cast h.symm
  rw [this]; grind

theorem mod_div_lt_one (N D : Nat) (hD : 0 < D) : ((N % D : Nat) : Rat) / D < 1 := by
  have h := Nat.mod_lt N hD
  have hD' : (0 : Rat) < D := by exact_mod_cast hD
  have : ((N % D : Nat) : Rat) < D := by exact_mod_cast h
  rw [Rat.div_lt_iff hD']; grind

theorem div_nonneg' {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  false_or_by_contra
  have h : a / b < 0 := by grind
  rw [Rat.div_lt_iff hb] at h; grind

theorem mod_div_nonneg (N D : Nat) (hD : 0 < D) : 0 ≤ ((N % D : Nat) : Rat) / D :=
  div_nonneg' Rat.natCast_nonneg (by exact_mod_cast hD)

theorem floor_natDiv (N D : Nat) (hD : 0 < D) : ((N : Rat) / D).floor = ((N / D : Nat) : Int) := by
  have h := natDiv_decomp N D hD
  have h1 := mod_div_lt_one N D hD
  have h2 := mod_div_nonneg N D hD
  apply floor_eq_of_bounds <;> rw [h, Rat.intCast_natCast] <;> grind

end RatPow
end IEEEFloat

namespace IEEEFloat
namespace Ref

open RatPow

/-! ## `Ref.scale` -/

theorem scale_den_pos (n d : Nat) (s : Int) (hd : 0 < d) : 0 < (scale n d s).2 := by
  unfold scale; split
  · exact hd
  · exact Nat.mul_pos hd (Nat.two_pow_pos _)

theorem scale_val (n d : Nat) (s : Int) (hd : 0 < d) :
    ((scale n d s).1 : Rat) / (scale n d s).2 = (n : Rat) / d * 2 ^ s := by
  have hd' : (0 : Rat) < d := by exact_mod_cast hd
  unfold scale; split
  · rename_i h
    simp only [Rat.natCast_mul, two_zpow_toNat h]
    grind
  · rename_i h
    simp only [Rat.natCast_mul, two_zpow_toNat (s := -s) (by lia), Rat.zpow_neg]
    have := two_zpow_pos s
    grind

/-! ## `Ref.roundDiv` -/

theorem half_lt_iff (r D : Nat) (hD : 0 < D) : (1 / 2 : Rat) < (r : Rat) / D ↔ D < 2 * r := by
  have hD' : (0 : Rat) < D := by exact_mod_cast hD
  rw [Rat.lt_div_iff hD']
  constructor
  · intro h; have : (D : Rat) < ((2 * r : Nat) : Rat) := by rw [Rat.natCast_mul]; grind
    exact_mod_cast this
  · intro h; have : (D : Rat) < ((2 * r : Nat) : Rat) := by exact_mod_cast h
    rw [Rat.natCast_mul] at this; grind

theorem lt_half_iff (r D : Nat) (hD : 0 < D) : (r : Rat) / D < 1 / 2 ↔ 2 * r < D := by
  have hD' : (0 : Rat) < D := by exact_mod_cast hD
  rw [Rat.div_lt_iff hD']
  constructor
  · intro h; have : ((2 * r : Nat) : Rat) < (D : Rat) := by rw [Rat.natCast_mul]; grind
    exact_mod_cast this
  · intro h; have : ((2 * r : Nat) : Rat) < (D : Rat) := by exact_mod_cast h
    rw [Rat.natCast_mul] at this; grind

theorem div_eq_zero_iff' (r D : Nat) (hD : 0 < D) : (r : Rat) / D = 0 ↔ r = 0 := by
  have hD' : (0 : Rat) < D := by exact_mod_cast hD
  constructor
  · intro h
    have : (r : Rat) = 0 := by
      have e : (r : Rat) = (r : Rat) / D * D := by grind
      rw [e, h]; grind
    exact_mod_cast this
  · intro h; subst h; grind

theorem roundDiv_fst (rm : RoundingMode) (neg : Bool) (N D : Nat) (hD : 0 < D) :
    (roundDiv rm neg N D).1 = roundToInt rm neg ((N : Rat) / D) := by
  have hfl : ((N : Rat) / D).floor.toNat = N / D := by rw [floor_natDiv N D hD, Int.toNat_natCast]
  have hr : (N : Rat) / D - ((N / D : Nat) : Rat) = ((N % D : Nat) : Rat) / D := by
    rw [natDiv_decomp N D hD]; grind
  simp only [roundToInt, roundDiv, hfl, hr, lt_half_iff _ _ hD, half_lt_iff _ _ hD,
    div_eq_zero_iff' _ _ hD]
  cases rm <;> rfl

/-- The rounded quotient is `t` or `t + 1` where `t = N / D`. -/
theorem roundDiv_fst_cases (rm : RoundingMode) (neg : Bool) (N D : Nat) :
    (roundDiv rm neg N D).1 = N / D ∨ (roundDiv rm neg N D).1 = N / D + 1 := by
  unfold roundDiv; cases rm <;> dsimp only <;> (repeat' split) <;> lia

theorem roundDiv_fst_of_exact (rm : RoundingMode) (neg : Bool) (N D : Nat) (hD : 0 < D)
    (h : N % D = 0) : (roundDiv rm neg N D).1 = N / D := by
  unfold roundDiv; cases rm <;> simp [h] <;> lia

/-- The rounded quotient equals the exact quotient iff the division is exact. -/
theorem roundDiv_exact_iff (rm : RoundingMode) (neg : Bool) (N D : Nat) (hD : 0 < D) :
    ((roundDiv rm neg N D).1 : Rat) = (N : Rat) / D ↔ N % D = 0 := by
  have hdec := natDiv_decomp N D hD
  constructor
  · intro h
    false_or_by_contra
    rename_i hne
    have hpos : 0 < ((N % D : Nat) : Rat) / D := by
      have := mod_div_nonneg N D hD
      have : ((N % D : Nat) : Rat) / D ≠ 0 := fun h' => hne ((div_eq_zero_iff' _ _ hD).mp h')
      grind
    have hlt := mod_div_lt_one N D hD
    rcases roundDiv_fst_cases rm neg N D with h' | h' <;> rw [h'] at h
    · grind
    · rw [Rat.natCast_add] at h; grind
  · intro h
    rw [roundDiv_fst_of_exact rm neg N D hD h, hdec, h]
    grind

theorem roundDiv_snd (rm : RoundingMode) (neg : Bool) (N D : Nat) (hD : 0 < D) :
    (roundDiv rm neg N D).2 = decide (((roundDiv rm neg N D).1 : Rat) ≠ (N : Rat) / D) := by
  have : (roundDiv rm neg N D).2 = (N % D != 0) := by unfold roundDiv; cases rm <;> rfl
  rw [this]; simp only [ne_eq, roundDiv_exact_iff rm neg N D hD]
  cases N % D <;> rfl

end Ref
end IEEEFloat

namespace IEEEFloat

/-! ## Binary logarithms -/

namespace RatPow

theorem natCast_two_pow (n : Nat) : ((2 ^ n : Nat) : Rat) = (2 : Rat) ^ (n : Int) :=
  (two_zpow_natCast n).symm

/-- For `n, d > 0` and `l = log₂ n - log₂ d` (integer logs), `2^(l-1) < n/d < 2^(l+1)`. -/
theorem natLog2_bounds (n d : Nat) (hn : 0 < n) (hd : 0 < d) :
    (2 : Rat) ^ ((Nat.log2 n : Int) - Nat.log2 d - 1) < (n : Rat) / d ∧
    (n : Rat) / d < (2 : Rat) ^ ((Nat.log2 n : Int) - Nat.log2 d + 1) := by
  have hn1 : ((2 ^ Nat.log2 n : Nat) : Rat) ≤ n := by
    exact_mod_cast Nat.log2_self_le (Nat.pos_iff_ne_zero.mp hn)
  have hn2 : (n : Rat) < ((2 ^ (Nat.log2 n + 1) : Nat) : Rat) := by exact_mod_cast Nat.lt_log2_self
  have hd1 : ((2 ^ Nat.log2 d : Nat) : Rat) ≤ d := by
    exact_mod_cast Nat.log2_self_le (Nat.pos_iff_ne_zero.mp hd)
  have hd2 : (d : Rat) < ((2 ^ (Nat.log2 d + 1) : Nat) : Rat) := by exact_mod_cast Nat.lt_log2_self
  rw [natCast_two_pow] at hn1 hn2 hd1 hd2
  have hd' : (0 : Rat) < d := by exact_mod_cast hd
  constructor
  · rw [Rat.lt_div_iff hd']
    have hp := two_zpow_pos ((Nat.log2 n : Int) - Nat.log2 d - 1)
    have := Rat.mul_lt_mul_of_pos_left hd2 hp
    rw [← two_zpow_add] at this
    have e : (Nat.log2 n : Int) - Nat.log2 d - 1 + ((Nat.log2 d + 1 : Nat) : Int) = Nat.log2 n := by
      lia
    rw [e] at this
    grind
  · rw [Rat.div_lt_iff hd']
    have hp := two_zpow_pos ((Nat.log2 n : Int) - Nat.log2 d + 1)
    have := Rat.mul_le_mul_of_nonneg_left hd1 (Rat.le_of_lt hp)
    rw [← two_zpow_add] at this
    have e : (Nat.log2 n : Int) - Nat.log2 d + 1 + ((Nat.log2 d : Nat) : Int) =
        ((Nat.log2 n + 1 : Nat) : Int) := by lia
    rw [e] at this
    grind

/-- The binade of `a` determines its exponent. -/
theorem zpow_binade_unique {a : Rat} {E E' : Int} (h1 : (2 : Rat) ^ E ≤ a) (h2 : a < 2 ^ (E + 1))
    (h1' : (2 : Rat) ^ E' ≤ a) (h2' : a < 2 ^ (E' + 1)) : E = E' := by
  have : E < E' + 1 := two_zpow_lt_iff.mp (by grind)
  have : E' < E + 1 := two_zpow_lt_iff.mp (by grind)
  lia

end RatPow

open RatPow

private theorem num_div_den' (a : Rat) : (a.num : Rat) / (a.den : Rat) = a := by
  have := Rat.num_divInt_den a
  rw [Rat.divInt_eq_div] at this
  exact this

/-- `floorLog2 a` is the exponent of the binade of `a > 0`. -/
theorem floorLog2_spec {a : Rat} (ha : 0 < a) :
    (2 : Rat) ^ floorLog2 a ≤ a ∧ a < (2 : Rat) ^ (floorLog2 a + 1) := by
  have hnum : 0 < a.num := by
    have h0 : 0 ≤ a.num := Rat.num_nonneg.mpr (Rat.le_of_lt ha)
    have : a.num ≠ 0 := by
      intro h; have := num_div_den' a; rw [h] at this; grind
    lia
  have hden := Rat.den_pos a
  have e : ((a.num.toNat : Nat) : Rat) / (a.den : Rat) = a := by
    have : ((a.num.toNat : Nat) : Int) = a.num := Int.toNat_of_nonneg (by lia)
    rw [← Rat.intCast_natCast, this]; exact num_div_den' a
  have hb := natLog2_bounds a.num.toNat a.den (by lia) hden
  rw [e] at hb
  unfold floorLog2
  simp only
  split
  · rename_i h; refine ⟨h, hb.2⟩
  · rename_i h
    refine ⟨Rat.le_of_lt hb.1, ?_⟩
    rw [Int.sub_add_cancel]; grind

theorem floorLog2_eq_iff {a : Rat} (ha : 0 < a) (E : Int) :
    floorLog2 a = E ↔ (2 : Rat) ^ E ≤ a ∧ a < (2 : Rat) ^ (E + 1) := by
  have hs := floorLog2_spec ha
  constructor
  · intro h; subst h; exact hs
  · intro h; exact zpow_binade_unique hs.1 hs.2 h.1 h.2

/-- `floorLog2` is the unique `E` with `2^E ≤ a < 2^(E+1)`. -/
theorem floorLog2_eq_of_bounds {a : Rat} {E : Int} (h1 : (2 : Rat) ^ E ≤ a)
    (h2 : a < (2 : Rat) ^ (E + 1)) :
    floorLog2 a = E :=
  (floorLog2_eq_iff (Std.lt_of_lt_of_le (two_zpow_pos E) h1) E).mpr ⟨h1, h2⟩

namespace Ref

theorem natDiv_pos {n d : Nat} (hn : 0 < n) (hd : 0 < d) : (0 : Rat) < (n : Rat) / d := by
  have hd' : (0 : Rat) < d := by exact_mod_cast hd
  have hn' : (0 : Rat) < n := by exact_mod_cast hn
  rw [Rat.lt_div_iff hd']; grind

theorem log2_eq (n d : Nat) (k : Int) (hn : 0 < n) (hd : 0 < d) :
    log2 n d k = floorLog2 ((n : Rat) / d * 2 ^ k) := by
  have hpos := natDiv_pos hn hd
  have hk := two_zpow_pos k
  symm
  have := Rat.mul_lt_mul_of_pos_right hpos hk
  rw [floorLog2_eq_iff (by grind)]
  have hb := natLog2_bounds n d hn hd
  unfold log2
  simp only
  generalize hl : (Nat.log2 n : Int) - Nat.log2 d = l at hb
  have hD := scale_den_pos n d (-l) hd
  have hv := scale_val n d (-l) hd
  have hD' : (0 : Rat) < (scale n d (-l)).2 := by exact_mod_cast hD
  -- `D ≤ N ↔ 2^l ≤ n/d`
  have key : (scale n d (-l)).2 ≤ (scale n d (-l)).1 ↔ (2 : Rat) ^ l ≤ (n : Rat) / d := by
    have e1 : (2 : Rat) ^ (-l) * 2 ^ l = 1 := by
      rw [← two_zpow_add, Int.add_left_neg]; rfl
    constructor
    · intro h
      have h' : ((scale n d (-l)).2 : Rat) ≤ (scale n d (-l)).1 := by exact_mod_cast h
      have : (1 : Rat) ≤ ((scale n d (-l)).1 : Rat) / (scale n d (-l)).2 := by
        false_or_by_contra
        rename_i hc
        have : ((scale n d (-l)).1 : Rat) / (scale n d (-l)).2 < 1 := by grind
        rw [Rat.div_lt_iff hD'] at this; grind
      rw [hv] at this
      have := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt (two_zpow_pos l))
      grind
    · intro h
      have : (1 : Rat) ≤ ((scale n d (-l)).1 : Rat) / (scale n d (-l)).2 := by
        rw [hv]
        have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (two_zpow_pos (-l)))
        grind
      have : ((scale n d (-l)).2 : Rat) ≤ (scale n d (-l)).1 := by
        false_or_by_contra
        rename_i hc
        have : ((scale n d (-l)).1 : Rat) < (scale n d (-l)).2 := by grind
        have : ((scale n d (-l)).1 : Rat) / (scale n d (-l)).2 < 1 := by
          rw [Rat.div_lt_iff hD']; grind
        grind
      exact_mod_cast this
  -- the binade of `n/d`
  have hbin : ∀ E : Int, (2 : Rat) ^ E ≤ (n : Rat) / d → (n : Rat) / d < 2 ^ (E + 1) →
      (2 : Rat) ^ (E + k) ≤ (n : Rat) / d * 2 ^ k ∧ (n : Rat) / d * 2 ^ k < 2 ^ (E + k + 1) := by
    intro E h1 h2
    rw [two_zpow_add, show E + k + 1 = (E + 1) + k by lia, two_zpow_add]
    exact ⟨Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hk), Rat.mul_lt_mul_of_pos_right h2 hk⟩
  split
  · rename_i h
    exact hbin l (key.mp h) (by grind)
  · rename_i h
    have h' : ¬ (2 : Rat) ^ l ≤ (n : Rat) / d := fun h' => h (key.mpr h')
    exact hbin (l - 1) (Rat.le_of_lt hb.1) (by rw [Int.sub_add_cancel]; grind)

end Ref
end IEEEFloat

namespace IEEEFloat
namespace Ref

open RatPow

theorem signed_facts (neg : Bool) {a : Rat} (ha : 0 < a) :
    Value.signRat neg * a ≠ 0 ∧ decide (Value.signRat neg * a < 0) = neg ∧
    (if neg then -(Value.signRat neg * a) else Value.signRat neg * a) = a := by
  cases neg <;> simp [Value.signRat] <;> grind

theorem quot_eq_scale (n d : Nat) (k Q : Int) (hd : 0 < d) :
    (n : Rat) / d * 2 ^ k / 2 ^ Q = ((scale n d (k - Q)).1 : Rat) / (scale n d (k - Q)).2 := by
  rw [scale_val n d _ hd, two_zpow_sub]
  have := two_zpow_pos Q
  grind

theorem natDiv_ge_of_le {N D M : Nat} (hD : 0 < D) (h : (M : Rat) ≤ (N : Rat) / D) : M ≤ N / D := by
  have hD' : (0 : Rat) < D := by exact_mod_cast hD
  rw [Nat.le_div_iff_mul_le hD]
  have : (M : Rat) * D ≤ N := by
    have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hD')
    rw [Rat.div_mul_cancel (by grind)] at this; exact this
  exact_mod_cast this

theorem isTiny_eq (f : Format) (rm : RoundingMode) (neg : Bool) (n d : Nat) (k : Int)
    (hd : 0 < d) (hn : 0 < n) :
    isTiny f rm (Value.signRat neg * ((n : Rat) / d) * 2 ^ k) =
      (if log2 n d k - f.fracBits < f.emin then
        decide ((roundDiv rm neg (scale n d (k - (log2 n d k - f.fracBits))).1
          (scale n d (k - (log2 n d k - f.fracBits))).2).1 <
            2 ^ (f.emin - (log2 n d k - f.fracBits)).toNat)
      else false) := by
  have hpos := natDiv_pos hn hd
  have hk := two_zpow_pos k
  have hapos : 0 < (n : Rat) / d * 2 ^ k := by
    have := Rat.mul_lt_mul_of_pos_right hpos hk; grind
  obtain ⟨_, hneg, ha⟩ := signed_facts neg hapos
  rw [Rat.mul_assoc]
  unfold isTiny
  simp only [hneg, ha]
  rw [← log2_eq n d k hn hd]
  generalize hE : log2 n d k = E
  have hspec : (2 : Rat) ^ E ≤ (n : Rat) / d * 2 ^ k := by
    have := (floorLog2_spec hapos).1; rw [← log2_eq n d k hn hd, hE] at this; exact this
  generalize hQu : E - (f.fracBits : Int) = Qu
  have hD := scale_den_pos n d (k - Qu) hd
  rw [quot_eq_scale n d k Qu hd, ← roundDiv_fst rm neg _ _ hD]
  generalize hmu : (roundDiv rm neg (scale n d (k - Qu)).1 (scale n d (k - Qu)).2).1 = mu
  have hQ := two_zpow_pos Qu
  split
  · rename_i h
    simp only [decide_eq_decide]
    constructor
    · intro h'
      have : (mu : Rat) < ((2 ^ (f.emin - Qu).toNat : Nat) : Rat) := by
        rw [two_zpow_toNat (by lia), two_zpow_sub, Rat.lt_div_iff hQ]; exact h'
      exact_mod_cast this
    · intro h'
      have : (mu : Rat) < ((2 ^ (f.emin - Qu).toNat : Nat) : Rat) := by exact_mod_cast h'
      rw [two_zpow_toNat (by lia), two_zpow_sub, Rat.lt_div_iff hQ] at this; exact this
  · rename_i h
    simp only [decide_eq_false_iff_not]
    intro hlt
    -- `a / 2^Qu ≥ 2^fracBits`, so `mu ≥ 2^fracBits`
    have hge : ((2 ^ f.fracBits : Nat) : Rat) ≤
        ((scale n d (k - Qu)).1 : Rat) / (scale n d (k - Qu)).2 := by
      rw [← quot_eq_scale n d k Qu hd, natCast_two_pow,
        show ((f.fracBits : Nat) : Int) = E - Qu by lia, two_zpow_sub]
      have := Rat.mul_le_mul_of_nonneg_right hspec (Rat.le_of_lt (Rat.inv_pos.mpr hQ))
      simpa [Rat.div_def] using this
    have h1 := natDiv_ge_of_le hD hge
    have h2 : 2 ^ f.fracBits ≤ mu := by
      rcases roundDiv_fst_cases rm neg (scale n d (k - Qu)).1 (scale n d (k - Qu)).2 with h' | h' <;>
        lia
    have h3 : ((2 ^ f.fracBits : Nat) : Rat) ≤ mu := by exact_mod_cast h2
    rw [natCast_two_pow] at h3
    have h4 := Rat.mul_le_mul_of_nonneg_right h3 (Rat.le_of_lt hQ)
    rw [← two_zpow_add] at h4
    have h5 : (2 : Rat) ^ f.emin ≤ 2 ^ ((f.fracBits : Nat) + Qu : Int) :=
      two_zpow_le (by lia)
    grind

end Ref
end IEEEFloat

namespace IEEEFloat
namespace Ref

open RatPow

theorem round_eq (f : Format) (rm : RoundingMode) (neg : Bool) (n d : Nat) (k : Int)
    (hd : 0 < d) :
    Ref.round f rm neg n d k = IEEEFloat.round f rm (Value.signRat neg * ((n : Rat) / d) * 2 ^ k) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h0 : Value.signRat neg * (((0 : Nat) : Rat) / d) * 2 ^ k = 0 := by simp [Rat.div_def]
    rw [h0]; simp [Ref.round, IEEEFloat.round, IEEEFloat.roundWith]
  have hpos := natDiv_pos hn hd
  have hk := two_zpow_pos k
  have hapos : 0 < (n : Rat) / d * 2 ^ k := by
    have := Rat.mul_lt_mul_of_pos_right hpos hk; grind
  have htiny := isTiny_eq f rm neg n d k hd hn
  rw [Rat.mul_assoc] at htiny ⊢
  obtain ⟨hq0, hneg, ha⟩ := signed_facts neg hapos
  have hn0 : n ≠ 0 := by lia
  simp only [Ref.round, IEEEFloat.round, IEEEFloat.roundWith, isTinyWith_afterRounding, hq0, hn0, hneg, ha,
    ite_false, htiny]
  rw [← log2_eq n d k hn hd]
  generalize log2 n d k = E
  have hD := scale_den_pos n d (k - f.quantumExp E) hd
  have hm := roundDiv_fst rm neg (scale n d (k - f.quantumExp E)).1 _ hD
  have hi := roundDiv_snd rm neg (scale n d (k - f.quantumExp E)).1 _ hD
  rw [← quot_eq_scale n d k _ hd] at hm hi
  generalize roundDiv rm neg (scale n d (k - f.quantumExp E)).1 (scale n d (k - f.quantumExp E)).2 = R
    at hm hi ⊢
  have hinex : decide ((R.1 : Rat) * 2 ^ f.quantumExp E ≠ (n : Rat) / d * 2 ^ k) = R.2 := by
    rw [hi]
    have := two_zpow_pos (f.quantumExp E)
    simp only [decide_eq_decide]
    constructor
    · intro h h'; apply h; rw [h']; grind
    · intro h h'; apply h; rw [← h']; grind
  simp only [← hm, hinex]

theorem roundBits_eq (f : Format) (rm : RoundingMode) (neg : Bool) (n d : Nat) (k : Int)
    (hd : 0 < d) :
    Ref.roundBits f rm neg n d k =
      IEEEFloat.roundBits f rm (Value.signRat neg * ((n : Rat) / d) * 2 ^ k) := by
  simp only [Ref.roundBits, IEEEFloat.roundBits, IEEEFloat.roundBitsWith, roundWith_afterRounding,
    round_eq f rm neg n d k hd]

end Ref
end IEEEFloat
