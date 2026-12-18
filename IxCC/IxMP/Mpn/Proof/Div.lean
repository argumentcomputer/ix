import IxMP.Mpn.Div
import IxMP.Mpn.Proof.Window
import IxMP.Mpn.Proof.MulLimb

/-!
# Division by one limb is division (`IxMP.Mpn.Proof.Div`)

* `recip_spec`: for a normalized `d`, `v = recip d` satisfies
  `(2^64 + v) d < 2^128 ≤ (2^64 + v + 1) d`;
* `div_limb`: one step (`divQ`, `divR`) is the quotient and the remainder of `r * 2^64 + u0` by `d`,
  for `r < d`;
* `divRem1N_spec`: `a'[0, k) * d + a'[a.size - 1] = a[0, k)` with `a'[a.size - 1] < d`, the size and the
  frame.

The arithmetic of a step is Möller and Granlund's (their theorem 2): with `k = 2^128 - (2^64 + v) d`
(`1 ≤ k ≤ d`) and the candidate `Q` (the `q1` of the loop before its corrections), the candidate
remainder `R̃ = r 2^64 + u0 - Q d` satisfies `2^64 R̃ = r k + u0 (2^64 - d) + d q0 - 2^64 d`, so
`max(2^64 - d, q0) - 2^64 < R̃ < max(2^64 - d, q0)` (`mg_bounds`); the two selected corrections then
bring it into `[0, d)`.
-/

set_option autoImplicit false

namespace IxMP.Mpn

local macro "somega" : tactic =>
  `(tactic| first | omega -splitDisjunctions | omega)


open IxMP.Spec

/-! ## The arithmetic of one step -/

/-- **Möller and Granlund's bounds** on the candidate remainder, over the integers. -/
theorem mg_bounds (D V R U Q q0 : Int) (hD1 : 2 ^ 63 ≤ D) (hD2 : D < 2 ^ 64)
    (hR0 : 0 ≤ R) (hR : R < D) (hU0 : 0 ≤ U) (hU : U < 2 ^ 64) (hq00 : 0 ≤ q0)
    (hq0 : q0 < 2 ^ 64) (hF : Q * 2 ^ 64 + q0 = V * R + R * 2 ^ 64 + U + 2 ^ 64)
    (hk1 : V * D + 2 ^ 64 * D < 2 ^ 128) (hk2 : 2 ^ 128 ≤ V * D + 2 ^ 64 * D + D) :
    -D ≤ R * 2 ^ 64 + U - Q * D ∧
    (R * 2 ^ 64 + U - Q * D < 2 ^ 64 - D ∨ R * 2 ^ 64 + U - Q * D < q0) ∧
    (2 ^ 64 - D ≤ q0 → q0 - 2 ^ 64 < R * 2 ^ 64 + U - Q * D) := by
  generalize hRt : R * 2 ^ 64 + U - Q * D = Rt
  generalize hK : 2 ^ 128 - V * D - 2 ^ 64 * D = K
  have hF2 : 2 ^ 64 * Rt = R * K + U * (2 ^ 64 - D) + D * q0 - D * 2 ^ 64 := by
    subst hRt hK
    have hmul : D * (Q * 2 ^ 64 + q0) = D * (V * R + R * 2 ^ 64 + U + 2 ^ 64) := congrArg (D * ·) hF
    simp only [Int.mul_add, Int.mul_sub] at hmul ⊢
    have e1 : D * (Q * 2 ^ 64) = 2 ^ 64 * (Q * D) := by ac_rfl
    have e2 : D * (V * R) = R * (V * D) := by ac_rfl
    have e3 : D * (R * 2 ^ 64) = R * (2 ^ 64 * D) := by ac_rfl
    have e4 : 2 ^ 64 * (R * 2 ^ 64) = R * 2 ^ 128 := by
      calc (2 ^ 64 : Int) * (R * 2 ^ 64) = R * (2 ^ 64 * 2 ^ 64) := by ac_rfl
        _ = R * 2 ^ 128 := rfl
    have e5 : (2 ^ 64 : Int) * U = U * 2 ^ 64 := Int.mul_comm _ _
    have e6 : D * U = U * D := Int.mul_comm _ _
    rw [e1, e2, e3, e6] at hmul
    rw [e4, e5]
    somega
  have hKD : K ≤ D := by somega
  have hK1 : 1 ≤ K := by somega
  have p1 : R * K ≤ R * D := Int.mul_le_mul_of_nonneg_left hKD hR0
  have p2 : R * D ≤ (D - 1) * D := Int.mul_le_mul_of_nonneg_right (by somega) (by somega)
  have p3 : U * (2 ^ 64 - D) ≤ (2 ^ 64 - 1) * (2 ^ 64 - D) :=
    Int.mul_le_mul_of_nonneg_right (by somega) (by somega)
  have p4 : 0 ≤ R * K := Int.mul_nonneg hR0 (by somega)
  have p5 : 0 ≤ U * (2 ^ 64 - D) := Int.mul_nonneg hU0 (by somega)
  have p6 : 0 ≤ D * q0 := Int.mul_nonneg (by somega) hq00
  have ep2 : (D - 1) * D = D * D - D := by rw [Int.sub_mul, Int.one_mul]
  have ep3 : (2 ^ 64 - 1) * (2 ^ 64 - D) = 2 ^ 128 - 2 ^ 64 * D - 2 ^ 64 + D := by
    simp only [Int.sub_mul, Int.mul_sub, Int.one_mul]; somega
  rw [ep2] at p2
  rw [ep3] at p3
  refine ⟨?_, ?_, ?_⟩
  · omega
  · by_cases hq : q0 ≤ 2 ^ 64 - D
    · left
      have p7 : D * q0 ≤ D * (2 ^ 64 - D) := Int.mul_le_mul_of_nonneg_left hq (by somega)
      rw [Int.mul_sub, Int.mul_comm D (2 ^ 64)] at p7
      somega
    · right
      have p7 : (2 ^ 64 - D) * (2 ^ 64 - D + 1) ≤ (2 ^ 64 - D) * q0 :=
        Int.mul_le_mul_of_nonneg_left (by somega) (by somega)
      have ep7 : (2 ^ 64 - D) * (2 ^ 64 - D + 1) = 2 ^ 128 - 2 * (2 ^ 64 * D) + D * D + 2 ^ 64 - D := by
        simp only [Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_one, Int.mul_comm D (2 ^ 64)]; somega
      have ep7r : (2 ^ 64 - D) * q0 = 2 ^ 64 * q0 - D * q0 := Int.sub_mul _ _ _
      rw [ep7, ep7r] at p7
      somega
  · intro hq
    have p8 : 0 < (2 ^ 64 - D) * (2 ^ 64 - q0) := Int.mul_pos (by somega) (by somega)
    have ep8 : (2 ^ 64 - D) * (2 ^ 64 - q0) = 2 ^ 128 - 2 ^ 64 * q0 - 2 ^ 64 * D + D * q0 := by
      simp only [Int.sub_mul, Int.mul_sub, Int.mul_comm D (2 ^ 64)]; somega
    rw [ep8] at p8
    somega

/-- The fallback reciprocal: for a normalized `d`, `(2^64 + v) d < 2^128 ≤ (2^64 + v + 1) d`. -/
theorem recipSlow_spec (d : UInt64) (hd : 2 ^ 63 ≤ d.toNat) :
    (recipSlow d).toNat * d.toNat + 2 ^ 64 * d.toNat < 2 ^ 128 ∧
    2 ^ 128 ≤ (recipSlow d).toNat * d.toNat + 2 ^ 64 * d.toNat + d.toNat := by
  have hdl := u64_toNat_lt d
  have hm1 : ((0 : UInt64) - 1).toNat = 2 ^ 64 - 1 := by
    rw [u64_toNat_sub, UInt64.toNat_zero, UInt64.toNat_one]
  have hhi : ((0 : UInt64) - 1 - d).toNat = 2 ^ 64 - 1 - d.toNat := by
    rw [u64_toNat_sub, hm1]
    somega
  have h : (0 : UInt64) - 1 - d < d := by
    rw [UInt64.lt_iff_toNat_lt, hhi]
    somega
  unfold recipSlow
  rw [dite_eq_left h, IxMP.Word.divWideQ_toNat, hhi, hm1]
  generalize hN : (2 ^ 64 - 1 - d.toNat) * 2 ^ 64 + (2 ^ 64 - 1) = N
  have hN' : N + 2 ^ 64 * d.toNat + 1 = 2 ^ 128 := by somega
  have hdm := Nat.div_add_mod N d.toNat
  have hmod := Nat.mod_lt N (show 0 < d.toNat by somega)
  generalize N / d.toNat = v at hdm ⊢
  generalize N % d.toNat = m at hdm hmod
  have hc : v * d.toNat = d.toNat * v := Nat.mul_comm _ _
  somega

/-- **The check of a candidate reciprocal**: `recipOk d v = 1` gives
`(2^64 + v) d < 2^128 ≤ (2^64 + v + 1) d`. -/
theorem recipOk_spec (d v : UInt64) (h : (recipOk d v).toNat = 1) :
    v.toNat * d.toNat + 2 ^ 64 * d.toNat < 2 ^ 128 ∧
    2 ^ 128 ≤ v.toNat * d.toNat + 2 ^ 64 * d.toNat + d.toNat := by
  unfold recipOk at h
  dsimp only at h
  have hw := IxMP.Word.mulWide_spec v d
  have hlo := u64_toNat_lt (IxMP.Word.mulWideLo v d)
  have hz : (0 : UInt64).toNat ≤ 1 := by rw [UInt64.toNat_zero]; somega
  obtain ⟨e0, b0⟩ := addCarry_limb (IxMP.Word.mulWideHi v d) d 0 hz
  obtain ⟨e1, b1⟩ := addCarry_limb (IxMP.Word.mulWideLo v d) d 0 hz
  obtain ⟨e2, b2⟩ := addCarry_limb (IxMP.Word.mulWideHi v d) d
    (IxMP.Word.addCarryOut (IxMP.Word.mulWideLo v d) d 0) b1
  have hs0 := u64_toNat_lt (IxMP.Word.addCarryLo (IxMP.Word.mulWideHi v d) d 0)
  have hs1 := u64_toNat_lt (IxMP.Word.addCarryLo (IxMP.Word.mulWideLo v d) d 0)
  rw [UInt64.toNat_zero] at e0 e1
  rw [UInt64.toNat_mul, u64_toNat_sub, UInt64.toNat_one] at h
  generalize (IxMP.Word.addCarryOut (IxMP.Word.mulWideHi v d) d 0).toNat = c0 at e0 b0 h
  generalize (IxMP.Word.addCarryOut (IxMP.Word.mulWideHi v d) d
    (IxMP.Word.addCarryOut (IxMP.Word.mulWideLo v d) d 0)).toNat = c2 at e2 b2 h
  have hc0 : c0 = 0 := by
    rcases (show c0 = 0 ∨ c0 = 1 by somega) with hc | hc
    · exact hc
    · rw [hc, show (2 ^ 64 - 1 + 1) % 2 ^ 64 = 0 by somega, Nat.zero_mul, Nat.zero_mod] at h
      somega
  have hc2 : c2 = 1 := by
    rw [hc0, show (2 ^ 64 - 0 + 1) % 2 ^ 64 = 1 by somega, Nat.one_mul] at h
    somega
  subst hc0 hc2
  constructor <;> somega

/-- **The reciprocal**: for a normalized `d`, `(2^64 + v) d < 2^128 ≤ (2^64 + v + 1) d`. -/
theorem recip_spec (d : UInt64) (hd : 2 ^ 63 ≤ d.toNat) :
    (recip d).toNat * d.toNat + 2 ^ 64 * d.toNat < 2 ^ 128 ∧
    2 ^ 128 ≤ (recip d).toNat * d.toNat + 2 ^ 64 * d.toNat + d.toNat := by
  unfold recip
  dsimp only
  split
  · rename_i h
    exact recipOk_spec d (recipEst d) (by rw [h, UInt64.toNat_one])
  · exact recipSlow_spec d hd

/-- If `y d` is at most `r 2^64 + u0` with `r < d`, then `y` is a word. -/
theorem lt_base_of_mul_le {y D R U : Nat} (hR : R < D) (hU : U < 2 ^ 64)
    (h : y * D ≤ R * 2 ^ 64 + U) : y < 2 ^ 64 := by
  apply Nat.lt_of_not_le
  intro hy
  have := Nat.mul_le_mul_right D hy
  somega


private theorem u64_add_zero (x : UInt64) : x + 0 = x := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, UInt64.toNat_zero, Nat.add_zero, Nat.mod_eq_of_lt (UInt64.toNat_lt x)]

private theorem subBorrowOut_zero_eq (x y : UInt64) :
    IxMP.Word.subBorrowOut x y 0 = if x < y then 1 else 0 := by
  unfold IxMP.Word.subBorrowOut
  dsimp only
  have h0 : ¬ (x - y) < IxMP.Word.carryBit 0 := by
    intro h
    exact Nat.not_lt_zero _ (UInt64.lt_iff_toNat_lt.mp h)
  rw [ite_eq_right h0, u64_add_zero]

/-- **One step of the division**: `divQ` and `divR` are the quotient and the remainder of
`r * 2^64 + u0` by the normalized `d`, for `r < d` and `v` the reciprocal of `d`. -/
theorem div_limb (d v r u0 : UInt64) (hd : 2 ^ 63 ≤ d.toNat)
    (hv1 : v.toNat * d.toNat + 2 ^ 64 * d.toNat < 2 ^ 128)
    (hv2 : 2 ^ 128 ≤ v.toNat * d.toNat + 2 ^ 64 * d.toNat + d.toNat)
    (hr : r.toNat < d.toNat) :
    (divQ d v r u0).toNat * d.toNat + (divR d v r u0).toNat = r.toNat * 2 ^ 64 + u0.toNat ∧
    (divR d v r u0).toNat < d.toNat := by
  have hdl := u64_toNat_lt d
  have hrl := u64_toNat_lt r
  have hul := u64_toNat_lt u0
  have hvl := u64_toNat_lt v
  have hW := IxMP.Word.mulWide_spec v r
  have hp0l := u64_toNat_lt (IxMP.Word.mulWideLo v r)
  have hp1l := u64_toNat_lt (IxMP.Word.mulWideHi v r)
  have hq0N := IxMP.Word.addCarryLo_toNat (IxMP.Word.mulWideLo v r) u0 0
  have hcN := IxMP.Word.addCarryOut_toNat (IxMP.Word.mulWideLo v r) u0 0
  rw [carryOf_zero_word] at hq0N hcN
  unfold divQ divR
  dsimp only
  generalize IxMP.Word.mulWideLo v r = p0 at hW hq0N hcN hp0l ⊢
  generalize IxMP.Word.mulWideHi v r = p1 at hW hp1l ⊢
  generalize IxMP.Word.addCarryLo p0 u0 0 = q0 at hq0N ⊢
  generalize IxMP.Word.addCarryOut p0 u0 0 = c at hcN ⊢
  have hc1 : c.toNat ≤ 1 := by somega
  have hq1N : (p1 + (r + 1) + c).toNat =
      (p1.toNat + r.toNat + c.toNat + 1) % 2 ^ 64 := by
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_one]
    somega
  generalize p1 + (r + 1) + c = q1 at hq1N ⊢
  generalize hQn : p1.toNat + r.toNat + c.toNat + 1 = Qn at hq1N
  have hm : Qn % 2 ^ 64 * d.toNat % 2 ^ 64 = Qn * d.toNat % 2 ^ 64 := by
    rw [Nat.mul_mod Qn d.toNat, Nat.mod_eq_of_lt hdl]
  have hTN : (u0 - q1 * d).toNat = (2 ^ 64 - Qn * d.toNat % 2 ^ 64 + u0.toNat) % 2 ^ 64 := by
    rw [u64_toNat_sub, UInt64.toNat_mul, hq1N, hm]
  -- Möller and Granlund's bounds, over the integers.
  have hFn : Qn * 2 ^ 64 + q0.toNat =
      v.toNat * r.toNat + r.toNat * 2 ^ 64 + u0.toNat + 2 ^ 64 := by somega
  have hF : (Qn : Int) * 2 ^ 64 + q0.toNat =
      (v.toNat : Int) * r.toNat + (r.toNat : Int) * 2 ^ 64 + u0.toNat + 2 ^ 64 := by
    exact_mod_cast hFn
  have hk1 : (v.toNat : Int) * d.toNat + 2 ^ 64 * d.toNat < 2 ^ 128 := by exact_mod_cast hv1
  have hk2 : 2 ^ 128 ≤ (v.toNat : Int) * d.toNat + 2 ^ 64 * d.toNat + d.toNat := by
    exact_mod_cast hv2
  have hq0l := u64_toNat_lt q0
  obtain ⟨b1, b2, b3⟩ := mg_bounds d.toNat v.toNat r.toNat u0.toNat Qn q0.toNat (by somega)
    (by somega) (by somega) (by somega) (by somega) (by somega) (by somega) (by somega) hF hk1 hk2
  have hX : (Qn : Int) * (d.toNat : Int) = ((Qn * d.toNat : Nat) : Int) := (Int.natCast_mul _ _).symm
  rw [hX] at b1 b2 b3
  generalize hXd : Qn * d.toNat = X at hTN b1 b2 b3
  have hq1l := u64_toNat_lt q1
  have hQ1 : 1 ≤ Qn := by somega
  have hXQ : (Qn - 1) * d.toNat = X - d.toNat := by rw [Nat.sub_mul, Nat.one_mul, hXd]
  have hXQ' : (Qn + 1) * d.toNat = X + d.toNat := by rw [Nat.succ_mul, hXd]
  have hXD : d.toNat ≤ X := by rw [← hXd]; exact Nat.le_mul_of_pos_left _ hQ1
  clear hW hp0l hp1l hq0N hcN hc1 hQn hm hFn hF hk1 hk2 hX hv1 hv2 hvl
  generalize u0 - q1 * d = t at hTN ⊢
  have htl := u64_toNat_lt t
  -- The candidate remainder `r 2^64 + u0 - Q d`, read off the word `t`.
  have htc : (X ≤ r.toNat * 2 ^ 64 + u0.toNat ∧ t.toNat + X = r.toNat * 2 ^ 64 + u0.toNat) ∨
      (r.toNat * 2 ^ 64 + u0.toNat < X ∧ t.toNat + X = r.toNat * 2 ^ 64 + u0.toNat + 2 ^ 64) := by
    clear hq1N hXd hq1l hQ1 hXQ hXQ' hXD hrl hul hd hr b3
    somega
  clear hTN
  rw [subBorrowOut_zero_eq q0 t]
  by_cases h1 : q0 < t
  · have h1' := UInt64.lt_iff_toNat_lt.mp h1
    rw [ite_eq_left h1, UInt64.one_mul, subBorrowOut_zero_eq (t + d) d]
    by_cases h2 : d ≤ t + d
    · have h2' := UInt64.le_iff_toNat_le.mp h2
      have h2lt : ¬ t + d < d := by rw [UInt64.lt_iff_toNat_lt]; somega
      rw [ite_eq_right h2lt]
      have h10 : (1 : UInt64) - 0 = 1 := rfl
      rw [h10, UInt64.one_mul]
      rw [UInt64.toNat_add] at h2'
      rcases htc with ⟨hx, ht⟩ | ⟨hx, ht⟩
      · have hQ : Qn < 2 ^ 64 := lt_base_of_mul_le hr hul (by rw [hXd]; exact hx)
        have e : (q1 - 1 + 1).toNat = Qn := by
          rw [UInt64.toNat_add, u64_toNat_sub, UInt64.toNat_one, hq1N]
          somega
        rw [e, hXd, u64_toNat_sub, UInt64.toNat_add]
        constructor <;> somega
      · exfalso
        somega
    · have h2' := mt UInt64.le_iff_toNat_le.mpr h2
      have h2lt : t + d < d := UInt64.lt_iff_toNat_lt.mpr (by somega)
      rw [ite_eq_left h2lt]
      have h11 : (1 : UInt64) - 1 = 0 := rfl
      rw [h11, UInt64.zero_mul, UInt64.sub_zero]
      rw [UInt64.toNat_add] at h2'
      rcases htc with ⟨hx, ht⟩ | ⟨hx, ht⟩
      · exfalso
        somega
      · have hQ : Qn - 1 < 2 ^ 64 := lt_base_of_mul_le hr hul (by rw [hXQ]; somega)
        have e : (q1 - 1 + 0).toNat = Qn - 1 := by
          rw [UInt64.toNat_add, u64_toNat_sub, UInt64.toNat_one, UInt64.toNat_zero, hq1N]
          somega
        rw [e, hXQ, UInt64.toNat_add]
        constructor <;> somega
  · have h1' := mt UInt64.lt_iff_toNat_lt.mpr h1
    rw [ite_eq_right h1, UInt64.zero_mul, UInt64.add_zero, subBorrowOut_zero_eq t d]
    rcases htc with ⟨hx, ht⟩ | ⟨hx, ht⟩
    · by_cases h2 : d ≤ t
      · have h2' := UInt64.le_iff_toNat_le.mp h2
        have h2lt : ¬ t < d := by rw [UInt64.lt_iff_toNat_lt]; somega
        rw [ite_eq_right h2lt]
        have h10 : (1 : UInt64) - 0 = 1 := rfl
        rw [h10, UInt64.one_mul]
        have hQ : Qn + 1 < 2 ^ 64 := lt_base_of_mul_le hr hul (by rw [hXQ']; somega)
        have e : (q1 - 0 + 1).toNat = Qn + 1 := by
          rw [UInt64.toNat_add, u64_toNat_sub, UInt64.toNat_one, UInt64.toNat_zero, hq1N]
          somega
        rw [e, hXQ', u64_toNat_sub]
        constructor <;> somega
      · have h2' := mt UInt64.le_iff_toNat_le.mpr h2
        have h2lt : t < d := UInt64.lt_iff_toNat_lt.mpr (by somega)
        rw [ite_eq_left h2lt]
        have h11 : (1 : UInt64) - 1 = 0 := rfl
        rw [h11, UInt64.zero_mul, UInt64.sub_zero, UInt64.sub_zero]
        have hQ : Qn < 2 ^ 64 := lt_base_of_mul_le hr hul (by rw [hXd]; exact hx)
        have e : (q1 + 0).toNat = Qn := by
          rw [UInt64.toNat_add, UInt64.toNat_zero, hq1N]
          somega
        rw [e, hXd]
        constructor <;> somega
    · exfalso
      somega
/-! ## The loop -/

private theorem testBit_two_pow_sub_one_lt : ∀ k j, j < k → (2 ^ k - 1).testBit j = true
  | 0, _, hj => False.elim (Nat.not_lt_zero _ hj)
  | k + 1, 0, _ => by
    rw [Nat.testBit_zero]
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hmod : (2 ^ (k + 1) - 1) % 2 = 1 := by rw [Nat.pow_succ]; somega
    rw [hmod]; rfl
  | k + 1, j + 1, hj => by
    rw [Nat.testBit_succ]
    have hdiv : (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 := by
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      rw [Nat.pow_succ]; somega
    rw [hdiv]
    exact testBit_two_pow_sub_one_lt k j (Nat.lt_of_succ_lt_succ hj)

private theorem testBit_of_lt_two_pow {n j : Nat} (h : n < 2 ^ j) : n.testBit j = false := by
  unfold Nat.testBit
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]
  rfl

private theorem u64_zero_and (d : UInt64) : ((0 : UInt64) &&& d) = 0 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, UInt64.toNat_zero]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.zero_testBit, Bool.false_and]

private theorem u64_allOnes_and (d : UInt64) : (((0 : UInt64) - 1) &&& d) = d := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  have hff : ((0 : UInt64) - 1).toNat = 2 ^ 64 - 1 := rfl
  rw [hff]
  exact if hj : j < 64 then by
    rw [testBit_two_pow_sub_one_lt 64 j hj, Bool.true_and]
  else by
    have hle : 64 ≤ j := Nat.le_of_not_lt hj
    have hlt1 : 2 ^ 64 - 1 < 2 ^ j :=
      Nat.lt_of_lt_of_le (by decide : 2 ^ 64 - 1 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hle)
    have hlt2 : d.toNat < 2 ^ j :=
      Nat.lt_of_lt_of_le (u64_toNat_lt d) (Nat.pow_le_pow_right (by decide) hle)
    rw [testBit_of_lt_two_pow hlt1, testBit_of_lt_two_pow hlt2, Bool.false_and]

private theorem u64_zero_mul (d : UInt64) : (0 : UInt64) * d = 0 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_mul, UInt64.toNat_zero, Nat.zero_mul, Nat.zero_mod]

private theorem u64_one_mul (d : UInt64) : (1 : UInt64) * d = d := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_mul, UInt64.toNat_one, Nat.one_mul, Nat.mod_eq_of_lt (u64_toNat_lt d)]

private theorem neg_bit_and_eq_mul (b d : UInt64) (hb : b = 0 ∨ b = 1) :
    ((0 - b) &&& d) = b * d := by
  rcases hb with rfl | rfl
  · change ((0 : UInt64) &&& d) = (0 : UInt64) * d
    rw [u64_zero_and, u64_zero_mul]
  · rw [u64_allOnes_and, u64_one_mul]

private theorem sub_one_bit_and_eq_mul (nb d : UInt64) (hb : nb = 0 ∨ nb = 1) :
    ((nb - 1) &&& d) = (1 - nb) * d := by
  rcases hb with rfl | rfl
  · exact neg_bit_and_eq_mul 1 d (Or.inr rfl)
  · change ((0 : UInt64) &&& d) = (0 : UInt64) * d
    rw [u64_zero_and, u64_zero_mul]

private theorem subBorrowOut_zero_or_one (x y : UInt64) :
    IxMP.Word.subBorrowOut x y 0 = 0 ∨ IxMP.Word.subBorrowOut x y 0 = 1 := by
  have hle : (IxMP.Word.subBorrowOut x y 0).toNat ≤ 1 := (subBorrow_limb x y 0 (by decide)).2
  match hv : (IxMP.Word.subBorrowOut x y 0).toNat with
  | 0 => exact Or.inl (UInt64.toNat_inj.mp hv)
  | 1 => exact Or.inr (UInt64.toNat_inj.mp hv)
  | _ + 2 => exact False.elim (by somega)

theorem divRem1NLoop_step (a : Array UInt64) (d v : UInt64) (k : Nat) (r : UInt64)
    (hk : k < a.size) :
    divRem1NLoop a d v (k + 1) r =
      divRem1NLoop (a.set k (divQ d v r (a[k]'hk)) hk) d v k (divR d v r (a[k]'hk)) := by
  conv => lhs; rw [divRem1NLoop]
  rw [dite_eq_left hk]
  dsimp only [divQ, divR]
  rw [neg_bit_and_eq_mul _ d (subBorrowOut_zero_or_one _ _),
    sub_one_bit_and_eq_mul _ d (subBorrowOut_zero_or_one _ _)]

theorem divRem1NFast_eq_loop (d v : UInt64) :
    ∀ (k : Nat) (a : Array UInt64) (hk : k < a.size) (r : UInt64),
      divRem1NFast a d v k hk r = divRem1NLoop a d v k r
  | 0, a, hk, r => by
    rw [divRem1NFast, divRem1NLoop, dite_eq_left hk]
  | k + 1, a, hk, r => by
    have hka : k < a.size := by somega
    rw [divRem1NFast, divRem1NLoop, dite_eq_left hka]
    dsimp only
    exact divRem1NFast_eq_loop d v k _ (by rw [Array.size_set]; somega) _

theorem divRem1N_eq_loop (a : Array UInt64) (k : Nat) (d : UInt64) :
    divRem1N a k d = divRem1NLoop a d (recip d) k 0 := by
  unfold divRem1N
  split
  · exact divRem1NFast_eq_loop d (recip d) k a ‹_› 0
  · rfl

/-- What the loop of `divRem1N` from `k` limbs establishes about its result `res`. -/
def DivPost (a res : Array UInt64) (d : UInt64) (k : Nat) (r : UInt64) : Prop :=
  res.size = a.size ∧
  (∀ j, k ≤ j → j < a.size - 1 → limbAt res j = limbAt a j) ∧
  natOfWindow res 0 k * d.toNat + (limbAt res (a.size - 1)).toNat =
    r.toNat * (2 ^ 64) ^ k + natOfWindow a 0 k ∧
  (limbAt res (a.size - 1)).toNat < d.toNat

theorem divRem1NLoop_post (d v : UInt64) (hd : 2 ^ 63 ≤ d.toNat)
    (hv1 : v.toNat * d.toNat + 2 ^ 64 * d.toNat < 2 ^ 128)
    (hv2 : 2 ^ 128 ≤ v.toNat * d.toNat + 2 ^ 64 * d.toNat + d.toNat) :
    ∀ (k : Nat) (a : Array UInt64) (r : UInt64), k < a.size → r.toNat < d.toNat →
      DivPost a (divRem1NLoop a d v k r) d k r := by
  intro k
  induction k with
  | zero =>
    intro a r hk hr
    have ha : 0 < a.size := by somega
    rw [divRem1NLoop, dite_eq_left ha]
    unfold DivPost
    refine ⟨Array.size_set .., ?_, ?_, ?_⟩
    · intro j _ hj
      exact limbAt_set_ne a (a.size - 1) r (by somega) j (by somega)
    · rw [limbAt_set_self, natOfWindow_zero, natOfWindow_zero, Nat.zero_mul, Nat.pow_zero,
        Nat.mul_one]
      all_goals somega
    · rw [limbAt_set_self]
      exact hr
  | succ k ih =>
    intro a r hk hr
    have hka : k < a.size := by somega
    obtain ⟨hstep, hrem⟩ := div_limb d v r (a[k]'hka) hd hv1 hv2 hr
    have hs' : k < (a.set k (divQ d v r (a[k]'hka)) hka).size := by rw [Array.size_set]; exact hka
    have ih' := ih (a.set k (divQ d v r (a[k]'hka)) hka) (divR d v r (a[k]'hka)) hs' hrem
    rw [divRem1NLoop_step a d v k r hka]
    generalize divRem1NLoop (a.set k (divQ d v r (a[k]'hka)) hka) d v k
      (divR d v r (a[k]'hka)) = res at ih' ⊢
    unfold DivPost at ih' ⊢
    rw [Array.size_set] at ih'
    obtain ⟨hsize, hframe, hval, hlt⟩ := ih'
    refine ⟨hsize, ?_, ?_, hlt⟩
    · intro j hj hj2
      rw [hframe j (by somega) hj2]
      exact limbAt_set_ne a k _ hka j (by somega)
    · have hrk : limbAt res k = divQ d v r (a[k]'hka) := by
        rw [hframe k (Nat.le_refl k) (by somega)]
        exact limbAt_set_self a k _ hka
      have hak : limbAt a k = a[k]'hka := limbAt_of_lt hka
      have hwin : natOfWindow (a.set k (divQ d v r (a[k]'hka)) hka) 0 k = natOfWindow a 0 k :=
        natOfWindow_set_outside a k _ hka 0 k (Or.inr (by somega))
      rw [hwin] at hval
      rw [natOfWindow_succ_high res 0 k, natOfWindow_succ_high a 0 k, Nat.zero_add, hrk, hak,
        Nat.pow_succ (2 ^ 64) k]
      generalize (2 ^ 64) ^ k = B at hval ⊢
      generalize natOfWindow res 0 k = W at hval ⊢
      generalize natOfWindow a 0 k = Wa at hval ⊢
      generalize (limbAt res (a.size - 1)).toNat = rem at hval ⊢
      generalize (divQ d v r (a[k]'hka)).toNat = q at hstep ⊢
      generalize (divR d v r (a[k]'hka)).toNat = r' at hstep hval
      generalize (a[k]'hka).toNat = u at hstep ⊢
      have hB : B * (q * d.toNat + r') = B * (r.toNat * 2 ^ 64 + u) := by rw [hstep]
      rw [Nat.mul_add, Nat.mul_add] at hB
      rw [Nat.add_mul, Nat.mul_assoc B q]
      have e1 : r' * B = B * r' := Nat.mul_comm _ _
      have e2 : r.toNat * (B * 2 ^ 64) = B * (r.toNat * 2 ^ 64) := Nat.mul_left_comm _ _ _
      somega

/-- **`divRem1NFast` divides by a normalized limb** (same postcondition as `divRem1NLoop_post`). -/
theorem divRem1NFast_post (d v : UInt64) (hd : 2 ^ 63 ≤ d.toNat)
    (hv1 : v.toNat * d.toNat + 2 ^ 64 * d.toNat < 2 ^ 128)
    (hv2 : 2 ^ 128 ≤ v.toNat * d.toNat + 2 ^ 64 * d.toNat + d.toNat)
    (k : Nat) (a : Array UInt64) (hk : k < a.size) (r : UInt64) (hr : r.toNat < d.toNat) :
    DivPost a (divRem1NFast a d v k hk r) d k r := by
  rw [divRem1NFast_eq_loop]
  exact divRem1NLoop_post d v hd hv1 hv2 k a r hk hr

/-- **`divRem1N` divides by a normalized limb.** For `2^63 ≤ d` and `k < a.size`: the result has the
size of `a`; its limbs `[k, a.size - 1)` are those of `a`; and with the remainder
`ρ = a'[a.size - 1]`, `a'[0, k) * d + ρ = a[0, k)` and `ρ < d`. -/
theorem divRem1N_spec (a : Array UInt64) (k : Nat) (d : UInt64) (hd : 2 ^ 63 ≤ d.toNat)
    (hk : k < a.size) :
    (divRem1N a k d).size = a.size ∧
    (∀ j, k ≤ j → j < a.size - 1 → limbAt (divRem1N a k d) j = limbAt a j) ∧
    natOfWindow (divRem1N a k d) 0 k * d.toNat + (limbAt (divRem1N a k d) (a.size - 1)).toNat =
      natOfWindow a 0 k ∧
    (limbAt (divRem1N a k d) (a.size - 1)).toNat < d.toNat := by
  rw [divRem1N_eq_loop]
  obtain ⟨hv1, hv2⟩ := recip_spec d hd
  have h := divRem1NLoop_post d (recip d) hd hv1 hv2 k a 0 hk (by rw [UInt64.toNat_zero]; somega)
  unfold DivPost at h
  rw [UInt64.toNat_zero, Nat.zero_mul, Nat.zero_add] at h
  exact h

end IxMP.Mpn
