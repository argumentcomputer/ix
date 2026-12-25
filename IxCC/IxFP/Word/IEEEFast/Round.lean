/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Spec.IEEE.Ref.RoundCorrect

/-!
# Rounding lemmas for the fast implementation

Facts about the reference rounding `Ref.round` in exact `Nat` arithmetic:

* `roundDiv` depends only on the ratio `N / D` (`roundDiv_ratio`);
* **sticky compression**: rounding `N / (D · 2^s)` with `s ≥ 2` gives the
  same result, in every mode, as rounding `c / 2^s` where `c` is `N / D`
  rounded to odd (`roundDiv_compress`).  Round-to-odd keeps the parity of
  the truncation as the sticky bit;
* consequently `Ref.round` of an exact value `n/d · 2^k` equals `Ref.round`
  of its round-to-odd compression `c · 2^j`, as long as `c` has at least
  `p + 2` bits, or the compression is exact (`round_of_rto`).

Everything a fast implementation needs to compute is then an integer `c`
(a significand with a sticky bit) and an exponent `j`.
-/

namespace IEEEFloat
namespace Fast

open Ref

/-- Round-to-odd of `N / D` to an integer: the truncation, with its last bit
set if the division is inexact. -/
def rto (N D : Nat) : Nat := (roundDiv .odd false N D).1

/-- Round-to-odd of `n/d · 2^s` to an integer. -/
def rtoAt (n d : Nat) (s : Int) : Nat := rto (scale n d s).1 (scale n d s).2

theorem rto_eq (N D : Nat) :
    rto N D = if N % D = 0 ∨ N / D % 2 = 1 then N / D else N / D + 1 := by
  unfold rto roundDiv
  by_cases h : N % D = 0 <;> simp [h]

theorem scale_eq (n d : Nat) (s : Int) :
    scale n d s = (n * 2 ^ s.toNat, d * 2 ^ (-s).toNat) := by
  unfold scale
  split
  · rename_i h; have : (-s).toNat = 0 := by lia
    simp [this]
  · rename_i h; have : s.toNat = 0 := by lia
    simp [this]

theorem scale_fst (n d : Nat) (s : Int) : (scale n d s).1 = n * 2 ^ s.toNat := by
  rw [scale_eq]
theorem scale_snd (n d : Nat) (s : Int) : (scale n d s).2 = d * 2 ^ (-s).toNat := by
  rw [scale_eq]

/-! ## `roundDiv` -/

theorem roundDiv_congr {rm : RoundingMode} {neg : Bool} {N D N' D' : Nat}
    (ht : N / D = N' / D') (h1 : 2 * (N % D) < D ↔ 2 * (N' % D') < D')
    (h2 : D < 2 * (N % D) ↔ D' < 2 * (N' % D')) (h3 : N % D = 0 ↔ N' % D' = 0) :
    roundDiv rm neg N D = roundDiv rm neg N' D' := by
  have h3' : (N % D != 0) = (N' % D' != 0) := by
    have : (N % D == 0) = (N' % D' == 0) := by
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact h3
    simp only [bne, this]
  unfold roundDiv
  simp only [ht, h3']
  cases rm <;> (try simp only [h1, h2, h3])

theorem roundDiv_mul_mul (rm : RoundingMode) (neg : Bool) (N D a : Nat) (ha : 0 < a) :
    roundDiv rm neg (N * a) (D * a) = roundDiv rm neg N D := by
  apply roundDiv_congr
  · exact Nat.mul_div_mul_right _ _ ha
  · rw [Nat.mul_mod_mul_right, ← Nat.mul_assoc, Nat.mul_lt_mul_right ha]
  · rw [Nat.mul_mod_mul_right, ← Nat.mul_assoc, Nat.mul_lt_mul_right ha]
  · rw [Nat.mul_mod_mul_right]; constructor
    · intro h; rcases Nat.mul_eq_zero.1 h with h | h
      · exact h
      · lia
    · intro h; simp [h]

/-- `roundDiv` depends only on the ratio. -/
theorem roundDiv_ratio (rm : RoundingMode) (neg : Bool) {N D N' D' : Nat}
    (hD : 0 < D) (hD' : 0 < D') (h : N * D' = N' * D) :
    roundDiv rm neg N D = roundDiv rm neg N' D' := by
  rw [← roundDiv_mul_mul rm neg N D D' hD', ← roundDiv_mul_mul rm neg N' D' D hD, h,
    Nat.mul_comm D D']

theorem rto_ratio {N D N' D' : Nat} (hD : 0 < D) (hD' : 0 < D') (h : N * D' = N' * D) :
    rto N D = rto N' D' := by
  unfold rto; rw [roundDiv_ratio _ _ hD hD' h]

/-- The three comparisons `roundDiv` makes, in terms of `N` itself. -/
theorem half_iff (N D : Nat) (hD : 0 < D) :
    (2 * (N % D) < D ↔ 2 * N < (2 * (N / D) + 1) * D) ∧
    (D < 2 * (N % D) ↔ (2 * (N / D) + 1) * D < 2 * N) ∧
    (N % D = 0 ↔ N = N / D * D) := by
  have e := Nat.div_add_mod N D
  have := Nat.mod_lt N hD
  refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro h <;> grind

/-- The key property of round-to-odd: below, at and above an even integer
`K` it agrees with the exact quotient. -/
theorem rto_even (N D K : Nat) (hD : 0 < D) (hK : K % 2 = 0) :
    (N < K * D ↔ rto N D < K) ∧ (N = K * D ↔ rto N D = K) := by
  have e := Nat.div_add_mod N D
  have hr := Nat.mod_lt N hD
  have hlt : N < K * D ↔ N / D < K := (Nat.div_lt_iff_lt_mul hD).symm
  rw [rto_eq]
  constructor
  · rw [hlt]; split <;> lia
  · constructor
    · intro h
      have h1 : N / D = K := by rw [h, Nat.mul_div_cancel _ hD]
      have h2 : N % D = 0 := by rw [h, Nat.mul_mod_left]
      simp [h1, h2]
    · intro h
      split at h
      · rename_i hc
        rcases hc with hc | hc
        · grind
        · lia
      · lia

theorem succ_div_of_even (t s : Nat) (hs : 1 ≤ s) (ht : t % 2 = 0) :
    (t + 1) / 2 ^ s = t / 2 ^ s := by
  have hS : 0 < 2 ^ s := Nat.two_pow_pos s
  have hSe : 2 ^ s % 2 = 0 := by
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by lia⟩
    rw [Nat.pow_succ]; simp
  have e := Nat.div_add_mod t (2 ^ s)
  have hu := Nat.mod_lt t hS
  -- the remainder is even, hence at most `2^s - 2`
  have hue : t % 2 ^ s % 2 = 0 := by
    have : t % 2 = (t % 2 ^ s) % 2 := by
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by lia⟩
      rw [Nat.pow_succ, Nat.mod_mul_left_mod]
    lia
  apply Nat.div_eq_of_lt_le
  · have := Nat.div_mul_le_self t (2 ^ s); lia
  · rw [Nat.add_mul, Nat.one_mul]
    have : t / 2 ^ s * 2 ^ s = 2 ^ s * (t / 2 ^ s) := Nat.mul_comm _ _
    lia

/-- **Sticky compression.**  Rounding `N / (D · 2^s)` with `s ≥ 2` equals
rounding `c / 2^s`, `c` the round-to-odd of `N / D`, in every mode. -/
theorem roundDiv_compress (rm : RoundingMode) (neg : Bool) (N D s : Nat) (hD : 0 < D)
    (hs : 2 ≤ s) :
    roundDiv rm neg N (D * 2 ^ s) = roundDiv rm neg (rto N D) (2 ^ s) := by
  have hS : 0 < 2 ^ s := Nat.two_pow_pos s
  have hDS : 0 < D * 2 ^ s := Nat.mul_pos hD hS
  have hSe : 2 ^ s = 2 * 2 ^ (s - 1) := by
    rw [← Nat.pow_succ']; congr 1; lia
  have hS1e : 2 ^ (s - 1) % 2 = 0 := by
    rw [show s - 1 = (s - 2) + 1 by lia, Nat.pow_succ]; simp
  -- the truncated quotients agree
  have hT : N / (D * 2 ^ s) = rto N D / 2 ^ s := by
    rw [← Nat.div_div_eq_div_mul, rto_eq]
    split
    · rfl
    · rename_i h; exact (succ_div_of_even _ _ (by lia) (by lia)).symm
  have ⟨a1, a2, a3⟩ := half_iff N (D * 2 ^ s) hDS
  have ⟨b1, b2, b3⟩ := half_iff (rto N D) (2 ^ s) hS
  rw [← hT] at b1 b2 b3
  generalize hT' : N / (D * 2 ^ s) = T at a1 a2 a3 b1 b2 b3
  -- comparisons with `(2T+1)/2 · 2^s = K`, an even integer
  have hK := rto_even N D ((2 * T + 1) * 2 ^ (s - 1)) hD (by
    rw [Nat.mul_mod, hS1e]; simp)
  have hK0 := rto_even N D (T * 2 ^ s) hD (by
    rw [Nat.mul_mod, hSe]; simp)
  have eK : (2 * T + 1) * (D * 2 ^ s) = 2 * ((2 * T + 1) * 2 ^ (s - 1) * D) := by
    rw [hSe]; grind
  have eK' : (2 * T + 1) * 2 ^ s = 2 * ((2 * T + 1) * 2 ^ (s - 1)) := by
    rw [hSe]; grind
  have eT : T * (D * 2 ^ s) = T * 2 ^ s * D := by grind
  apply roundDiv_congr
  · exact hT
  · rw [a1, b1, eK, eK']; have := hK.1; lia
  · rw [a2, b2, eK, eK']
    have h1 := hK.1; have h2 := hK.2; lia
  · rw [a3, b3, eT]; exact hK0.2

/-- Round-to-odd composes: rounding to odd at a coarser quantum after
rounding to odd is rounding to odd once. -/
theorem rto_rto (N D s : Nat) (hD : 0 < D) (hs : 1 ≤ s) :
    rto (rto N D) (2 ^ s) = rto N (D * 2 ^ s) := by
  have hS : 0 < 2 ^ s := Nat.two_pow_pos s
  have hT : N / (D * 2 ^ s) = rto N D / 2 ^ s := by
    rw [← Nat.div_div_eq_div_mul, rto_eq]
    split
    · rfl
    · rename_i h; exact (succ_div_of_even _ _ hs (by lia)).symm
  have hSe : 2 ^ s % 2 = 0 := by
    rw [show s = (s - 1) + 1 by lia, Nat.pow_succ]; simp
  have ⟨_, _, a3⟩ := half_iff N (D * 2 ^ s) (Nat.mul_pos hD hS)
  have ⟨_, _, b3⟩ := half_iff (rto N D) (2 ^ s) hS
  have hK0 := rto_even N D (N / (D * 2 ^ s) * 2 ^ s) hD (by rw [Nat.mul_mod, hSe]; simp)
  have eT : N / (D * 2 ^ s) * (D * 2 ^ s) = N / (D * 2 ^ s) * 2 ^ s * D := by grind
  have h3 : N % (D * 2 ^ s) = 0 ↔ rto N D % 2 ^ s = 0 := by
    rw [a3, b3, eT, ← hT]; exact hK0.2
  rw [rto_eq (rto N D), rto_eq N (D * 2 ^ s), ← hT]
  by_cases h : N % (D * 2 ^ s) = 0
  · simp [h, h3.1 h]
  · have : ¬ rto N D % 2 ^ s = 0 := fun h' => h (h3.2 h'); simp [h, this]

/-! ## Binary logarithm in `Nat` terms -/

theorem log2_iff (n d : Nat) (k E : Int) (hn : 0 < n) (hd : 0 < d) :
    log2 n d k = E ↔ (scale n d (k - E)).2 ≤ (scale n d (k - E)).1 ∧
      (scale n d (k - E)).1 < 2 * (scale n d (k - E)).2 := by
  rw [log2_eq n d k hn hd, floorLog2_eq_iff (Rat.mul_pos (natDiv_pos hn hd)
    (RatPow.two_zpow_pos k))]
  have hD := scale_den_pos n d (k - E) hd
  have hD' : (0 : Rat) < (scale n d (k - E)).2 := by exact_mod_cast hD
  have hq := quot_eq_scale n d k E hd
  have hE := RatPow.two_zpow_pos E
  generalize (scale n d (k - E)).1 = N at hq ⊢
  generalize (scale n d (k - E)).2 = D at hq hD hD' ⊢
  generalize (n : Rat) / d * 2 ^ k = x at hq ⊢
  have hx : x = (N : Rat) / D * 2 ^ E := by
    rw [← hq, Rat.div_mul_cancel (Rat.ne_of_gt hE)]
  have e2 : (2 : Rat) ^ (E + 1) = 2 * 2 ^ E := by
    rw [Rat.zpow_add (by decide), Rat.zpow_one, Rat.mul_comm]
  rw [hx, e2]
  have a1 : (2 : Rat) ^ E ≤ (N : Rat) / D * 2 ^ E ↔ D ≤ N := by
    have : (2 : Rat) ^ E ≤ (N : Rat) / D * 2 ^ E ↔ 1 * 2 ^ E ≤ (N : Rat) / D * 2 ^ E := by
      rw [Rat.one_mul]
    rw [this, ← Rat.not_lt, Rat.mul_lt_mul_right hE, Rat.not_lt, ← Rat.not_lt,
      Rat.div_lt_iff hD', Rat.one_mul, Rat.not_lt]
    exact_mod_cast Iff.rfl
  have a2 : (N : Rat) / D * 2 ^ E < 2 * 2 ^ E ↔ N < 2 * D := by
    rw [Rat.mul_lt_mul_right hE, Rat.div_lt_iff hD']
    exact_mod_cast Iff.rfl
  rw [a1, a2]

/-- Changing the exponent of a `scale` by `b` multiplies the denominator
ratio by `2^b`. -/
theorem scale_ratio (n d : Nat) (a : Int) (b : Nat) :
    (scale n d (a - b)).1 * ((scale n d a).2 * 2 ^ b) =
      (scale n d a).1 * (scale n d (a - b)).2 := by
  simp only [scale_eq]
  have e : 2 ^ (a - b).toNat * (2 ^ (-a).toNat * 2 ^ b) = 2 ^ a.toNat * 2 ^ (-(a - b)).toNat := by
    rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; lia
  calc n * 2 ^ (a - b).toNat * (d * 2 ^ (-a).toNat * 2 ^ b)
      = n * d * (2 ^ (a - b).toNat * (2 ^ (-a).toNat * 2 ^ b)) := by grind
    _ = n * d * (2 ^ a.toNat * 2 ^ (-(a - b)).toNat) := by rw [e]
    _ = _ := by grind

theorem scale_pos_fst {n d : Nat} (s : Int) (hn : 0 < n) : 0 < (scale n d s).1 := by
  rw [scale_fst]; exact Nat.mul_pos hn (Nat.two_pow_pos _)

/-! ## Rounding the compressed value -/

theorem log2_c (c : Nat) (j : Int) (hc : 0 < c) : log2 c 1 j = (Nat.log2 c : Int) + j := by
  rw [log2_iff c 1 j _ hc Nat.one_pos]
  have e : j - ((Nat.log2 c : Int) + j) = -((Nat.log2 c : Nat) : Int) := by lia
  rw [e, scale_eq]
  have h1 := Nat.log2_self_le (Nat.ne_of_gt hc)
  have h2 := @Nat.lt_log2_self c
  simp only [Int.toNat_neg_natCast, Nat.pow_zero, Nat.mul_one, Int.neg_neg, Int.toNat_natCast,
    Nat.one_mul]
  rw [Nat.pow_succ] at h2
  lia

theorem rtoAt_pos {n d : Nat} {s : Int} {K : Nat} (hK : 1 ≤ K) (h : K ≤ rtoAt n d s) :
    0 < n := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; unfold rtoAt at h; rw [rto_eq] at h; simp [scale_eq] at h; lia
  · exact h0

/-- Requantizing the reference rounding: with `c = rtoAt n d (k - j)` and
`s ≥ 2`, rounding at quantum `2^(j+s)` sees the same thing in both. -/
theorem roundDiv_requant (rm : RoundingMode) (neg : Bool) (n d : Nat) (k j : Int) (s : Nat)
    (hd : 0 < d) (hs : 2 ≤ s) :
    roundDiv rm neg (scale n d (k - (j + s))).1 (scale n d (k - (j + s))).2 =
      roundDiv rm neg (scale (rtoAt n d (k - j)) 1 (j - (j + s))).1
        (scale (rtoAt n d (k - j)) 1 (j - (j + s))).2 := by
  have e1 : k - (j + s) = (k - j) - (s : Int) := by lia
  have e2 : j - (j + s) = -(s : Int) := by lia
  rw [e1, e2]
  have hD0 := scale_den_pos n d (k - j) hd
  rw [roundDiv_ratio rm neg (scale_den_pos n d _ hd) (Nat.mul_pos hD0 (Nat.two_pow_pos s))
    (scale_ratio n d (k - j) s), roundDiv_compress rm neg _ _ s hD0 hs]
  simp only [scale_eq, Int.neg_neg, Int.toNat_natCast, Int.toNat_neg_natCast, Nat.pow_zero,
    Nat.mul_one, Nat.one_mul]
  unfold rtoAt; simp only [scale_eq]

/-- The binade of an exact value is the binade of its round-to-odd
compression, once the compression has at least two bits. -/
theorem log2_rto (n d : Nat) (k j : Int) (hd : 0 < d) (hc : 2 ≤ rtoAt n d (k - j)) :
    log2 n d k = (Nat.log2 (rtoAt n d (k - j)) : Int) + j := by
  have hn := rtoAt_pos (by decide) hc
  generalize hcdef : rtoAt n d (k - j) = c at hc ⊢
  have hc0 : 0 < c := by lia
  have hL : 1 ≤ Nat.log2 c := (Nat.le_log2 (Nat.ne_of_gt hc0)).2 (by simpa using hc)
  rw [log2_iff n d k _ hn hd]
  have e : k - ((Nat.log2 c : Int) + j) = (k - j) - ((Nat.log2 c : Nat) : Int) := by lia
  rw [e]
  have hr := scale_ratio n d (k - j) (Nat.log2 c)
  have hD0 := scale_den_pos n d (k - j) hd
  have hDE := scale_den_pos n d (k - j - (Nat.log2 c : Nat)) hd
  have hev : ∀ L : Nat, 1 ≤ L → 2 ^ L % 2 = 0 := fun L hL => by
    rw [show L = (L - 1) + 1 by lia, Nat.pow_succ]; simp
  have k1 := rto_even (scale n d (k - j)).1 (scale n d (k - j)).2 (2 ^ Nat.log2 c) hD0
    (hev _ (by lia))
  have k2 := rto_even (scale n d (k - j)).1 (scale n d (k - j)).2 (2 ^ (Nat.log2 c + 1)) hD0
    (hev _ (by lia))
  have hcd : rto (scale n d (k - j)).1 (scale n d (k - j)).2 = c := hcdef
  rw [hcd] at k1 k2
  have l1 := Nat.log2_self_le (Nat.ne_of_gt hc0)
  have l2 := @Nat.lt_log2_self c
  generalize (scale n d (k - j - (Nat.log2 c : Nat))).1 = N' at hr ⊢
  generalize (scale n d (k - j - (Nat.log2 c : Nat))).2 = D' at hr hDE ⊢
  generalize (scale n d (k - j)).1 = N at hr k1 k2
  generalize (scale n d (k - j)).2 = D at hr k1 k2 hD0
  generalize Nat.log2 c = L at k1 k2 l1 l2 hr
  have i1 : 2 ^ L * D ≤ N := by
    false_or_by_contra; rename_i h; have := k1.1.1 (by lia); lia
  have i2 : N < 2 ^ (L + 1) * D := by
    false_or_by_contra; rename_i h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt h) with h | h
    · have := (k1.1.1)
      -- N > 2^(L+1) D ⇒ c ≥ 2^(L+1)
      have h' : ¬ c < 2 ^ (L + 1) := fun h'' => by have := k2.1.2 h''; lia
      lia
    · have := k2.2.1 h.symm; lia
  rw [Nat.pow_succ] at i2
  -- transport along the ratio N' (D 2^L) = N D'
  constructor
  · have : D' * (D * 2 ^ L) ≤ N' * (D * 2 ^ L) := by
      rw [hr]; have := Nat.mul_le_mul_left D' i1; grind
    exact Nat.le_of_mul_le_mul_right this (Nat.mul_pos hD0 (Nat.two_pow_pos _))
  · have : N' * (D * 2 ^ L) < 2 * D' * (D * 2 ^ L) := by
      rw [hr]; have := Nat.mul_lt_mul_of_pos_left i2 hDE; grind
    exact Nat.lt_of_mul_lt_mul_right this

/-- **The compression theorem.**  If `c = rtoAt n d (k - j)` (the exact
value `n/d · 2^k` rounded to odd at quantum `2^j`) has at least `p + 2`
bits, rounding `c · 2^j` gives the result and flags of rounding `n/d · 2^k`. -/
private theorem round_rto (f : Format) (rm : RoundingMode) (neg : Bool) (n d : Nat) (k j : Int)
    (hd : 0 < d) (hp : 1 ≤ f.p) (hc : 2 ^ (f.p + 1) ≤ rtoAt n d (k - j)) :
    Ref.round f rm neg n d k = Ref.round f rm neg (rtoAt n d (k - j)) 1 j := by
  have hn := rtoAt_pos (Nat.one_le_two_pow) hc
  -- the binade
  have hE := log2_rto n d k j hd
    (Nat.le_trans (Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ f.p + 1 by lia)) hc)
  generalize hcdef : rtoAt n d (k - j) = c at hc hE
  have hc0 : 0 < c := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hc
  have hL : f.p + 1 ≤ Nat.log2 c := (Nat.le_log2 (Nat.ne_of_gt hc0)).2 hc
  have hE' : log2 c 1 j = (Nat.log2 c : Int) + j := log2_c c j hc0
  -- both quanta are at least two bits above `j`
  have hQ : ∃ s : Nat, 2 ≤ s ∧ f.quantumExp ((Nat.log2 c : Int) + j) = j + s :=
    ⟨(f.quantumExp ((Nat.log2 c : Int) + j) - j).toNat, by
      unfold Format.quantumExp Format.fracBits; lia, by
      unfold Format.quantumExp Format.fracBits; lia⟩
  have hQu : ∃ s : Nat, 2 ≤ s ∧ (Nat.log2 c : Int) + j - f.fracBits = j + s :=
    ⟨((Nat.log2 c : Int) - f.fracBits).toNat, by unfold Format.fracBits; lia,
      by unfold Format.fracBits; lia⟩
  obtain ⟨s, hs, hsQ⟩ := hQ
  obtain ⟨su, hsu, hsQu⟩ := hQu
  have r1 := roundDiv_requant rm neg n d k j s hd hs
  have r2 := roundDiv_requant rm neg n d k j su hd hsu
  rw [hcdef, ← hsQ] at r1
  rw [hcdef, ← hsQu] at r2
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  have hc0' : c ≠ 0 := Nat.ne_of_gt hc0
  unfold Ref.round
  simp only [hn0, hc0', ite_false, hE, hE', r1, r2]

/-- An exact compression has the same value. -/
theorem val_of_exact (neg : Bool) (n d c : Nat) (k j : Int)
    (hd : 0 < d) (h : (scale n d (k - j)).1 = c * (scale n d (k - j)).2) :
    Value.signRat neg * ((n : Rat) / d) * 2 ^ k = Value.signRat neg * ((c : Rat) / (1 : Nat)) * 2 ^ j := by
  have hv := scale_val n d (k - j) hd
  have hD : (0 : Rat) < (scale n d (k - j)).2 := by exact_mod_cast scale_den_pos n d (k - j) hd
  rw [h, Rat.natCast_mul, Rat.mul_div_cancel (Rat.ne_of_gt hD)] at hv
  rw [Rat.mul_assoc, Rat.mul_assoc]; congr 1
  rw [show ((c : Nat) : Rat) / ((1 : Nat) : Rat) = c by grind, hv, Rat.mul_assoc,
    ← RatPow.two_zpow_add]
  congr 2; lia

/-- An exact compression can have any number of bits. -/
theorem round_exact (f : Format) (rm : RoundingMode) (neg : Bool) (n d c : Nat) (k j : Int)
    (hd : 0 < d) (h : (scale n d (k - j)).1 = c * (scale n d (k - j)).2) :
    Ref.round f rm neg n d k = Ref.round f rm neg c 1 j := by
  rw [round_eq f rm neg n d k hd, round_eq f rm neg c 1 j Nat.one_pos, val_of_exact neg n d c k j hd h]

/-- The rule the fast operations use: a round-to-odd compression with
`p + 2` bits, or an exact one. -/
theorem round_of_rto (f : Format) (rm : RoundingMode) (neg : Bool) (n d c : Nat) (k j : Int)
    (hd : 0 < d) (hp : 1 ≤ f.p) (hc : c = rtoAt n d (k - j))
    (h : 2 ^ (f.p + 1) ≤ c ∨ (scale n d (k - j)).1 % (scale n d (k - j)).2 = 0) :
    Ref.round f rm neg n d k = Ref.round f rm neg c 1 j := by
  rcases h with h | h
  · subst hc; exact round_rto f rm neg n d k j hd hp h
  · apply round_exact f rm neg n d c k j hd
    have hD := scale_den_pos n d (k - j) hd
    have : c = (scale n d (k - j)).1 / (scale n d (k - j)).2 := by
      rw [hc]; unfold rtoAt; rw [rto_eq]; simp [h]
    rw [this]; exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)).symm

theorem roundBits_of_rto (f : Format) (rm : RoundingMode) (neg : Bool) (n d c : Nat) (k j : Int)
    (hd : 0 < d) (hp : 1 ≤ f.p) (hc : c = rtoAt n d (k - j))
    (h : 2 ^ (f.p + 1) ≤ c ∨ (scale n d (k - j)).1 % (scale n d (k - j)).2 = 0) :
    Ref.roundBits f rm neg n d k = Ref.roundBits f rm neg c 1 j := by
  unfold Ref.roundBits; rw [round_of_rto f rm neg n d c k j hd hp hc h]

end Fast
end IEEEFloat
