import IxMP.Mpn.Proof.Toom4Base

/-!
# Toom-4 recombination specification (`IxMP.Mpn.Proof.Toom4Combine`)

Proves `toom4Combine_spec`: `toom4Combine` recombines `c₀..c₆` into `w[d, n + m)`.
-/

set_option autoImplicit false

namespace IxMP.Mpn

open IxMP.Spec

set_option hygiene false in
local macro "t4omega" : tactic =>
  `(tactic| first
    | rfl
    | assumption
    | exact Nat.le_refl _
    | exact Nat.zero_le _
    | omega -splitDisjunctions -splitNatSub -splitNatAbs -splitMinMax
    | omega -splitDisjunctions
    | omega)

set_option maxHeartbeats 1200000 in
/-- **`toom4Combine` recombines `c₀..c₆` into `w[d, n + m)`**. -/
theorem toom4Combine_spec (w : Array UInt64) (d n m k r : Nat)
    (c0 c1 c2 c3 c4 c5 c6 : Nat)
    (hk : 1 ≤ k) (hnm : 6 * k + 2 ≤ n + m) (hd : d + n + m ≤ r)
    (hw : r + 5 * (2 * k + 2) ≤ w.size)
    (hc0 : natOfWindow w d (2 * k) = c0) (hc6 : natOfWindow w (d + 6 * k) (n + m - 6 * k) = c6)
    (hc2 : natOfWindow w r (2 * k + 2) = c2)
    (hc1 : natOfWindow w (r + (2 * k + 2)) (2 * k + 2) = c1)
    (hc4 : natOfWindow w (r + 2 * (2 * k + 2)) (2 * k + 2) = c4)
    (hc5 : natOfWindow w (r + 3 * (2 * k + 2)) (2 * k + 2) = c5)
    (hc3 : natOfWindow w (r + 4 * (2 * k + 2)) (2 * k + 2) = c3)
    (hAB : let X := (2 ^ 64) ^ k
      c0 + X * c1 + X * X * c2 + X * X * X * c3 + X * X * X * X * c4 +
        X * X * X * X * X * c5 + X * X * X * X * X * X * c6 < (2 ^ 64) ^ (n + m)) :
    let X := (2 ^ 64) ^ k
    let w' := toom4Combine w d n m k r
    w'.size = w.size ∧
    (∀ j, j < d ∨ d + (n + m) ≤ j → limbAt w' j = limbAt w j) ∧
    natOfWindow w' d (n + m) =
      c0 + X * c1 + X * X * c2 + X * X * X * c3 + X * X * X * X * c4 +
        X * X * X * X * X * c5 + X * X * X * X * X * X * c6 := by
  unfold toom4Combine
  dsimp only at hAB ⊢
  generalize hp' : 2 * k + 2 = p at *
  generalize he' : d + n + m = e at *
  generalize hq0' : r + p = q0 at *
  generalize hp2' : r + 2 * p = p2 at *
  generalize hq2' : r + 3 * p = q2 at *
  generalize hrh' : r + 4 * p = rh at *
  generalize hmp' : min p (n + m - 5 * k) = mp at *
  generalize hX : (2 ^ 64) ^ k = X at hAB ⊢
  have hX2 : (2 ^ 64) ^ (2 * k) = X * X := by rw [← hX, ← Nat.pow_add, show k + k = 2 * k by t4omega]
  have hX3 : (2 ^ 64) ^ (3 * k) = X * X * X := by rw [← hX, ← Nat.pow_add, ← Nat.pow_add]; congr 1; t4omega
  have hX4 : (2 ^ 64) ^ (4 * k) = X * X * X * X := by
    rw [show 4 * k = 2 * k + 2 * k by t4omega, Nat.pow_add, hX2]; ac_rfl
  have hX5 : (2 ^ 64) ^ (5 * k) = X * X * X * X * X := by
    rw [show 5 * k = 4 * k + k by t4omega, Nat.pow_add, hX4, hX]
  have hX6 : (2 ^ 64) ^ (6 * k) = X * X * X * X * X * X := by
    rw [show 6 * k = 4 * k + 2 * k by t4omega, Nat.pow_add, hX4, hX2]; ac_rfl
  have hBn : (2 ^ 64) ^ (n + m) = X * (2 ^ 64) ^ (n + m - k) := by
    rw [← hX, ← Nat.pow_add, show k + (n + m - k) = n + m by t4omega]
  have hB3 : (2 ^ 64) ^ (n + m) = (X * X * X) * (2 ^ 64) ^ (n + m - 3 * k) := by
    rw [← hX3, ← Nat.pow_add, show 3 * k + (n + m - 3 * k) = n + m by t4omega]
  have hB4 : (2 ^ 64) ^ (n + m) = (X * X * X * X) * (2 ^ 64) ^ (n + m - 4 * k) := by
    rw [← hX4, ← Nat.pow_add, show 4 * k + (n + m - 4 * k) = n + m by t4omega]
  have hB5 : (2 ^ 64) ^ (n + m) = (X * X * X * X * X) * (2 ^ 64) ^ (n + m - 5 * k) := by
    rw [← hX5, ← Nat.pow_add, show 5 * k + (n + m - 5 * k) = n + m by t4omega]
  have hB6 : (2 ^ 64) ^ (n + m) = (X * X * X * X * X * X) * (2 ^ 64) ^ (n + m - 6 * k) := by
    rw [← hX6, ← Nat.pow_add, show 6 * k + (n + m - 6 * k) = n + m by t4omega]
  -- Split c2 = L2 + X^2 * H2, c4 = L4 + X^2 * H4
  have hc2s := natOfWindow_add w r (2 * k) 2
  rw [show 2 * k + 2 = p by t4omega, hc2, hX2] at hc2s
  have hc4s := natOfWindow_add w p2 (2 * k) 2
  rw [show 2 * k + 2 = p by t4omega, hc4, hX2] at hc4s
  generalize hL2 : natOfWindow w r (2 * k) = L2 at hc2s
  generalize hH2 : natOfWindow w (r + 2 * k) 2 = H2 at hc2s
  generalize hL4 : natOfWindow w p2 (2 * k) = L4 at hc4s
  generalize hH4 : natOfWindow w (p2 + 2 * k) 2 = H4 at hc4s
  -- 1. copy low 2k of c2 into d + 2k
  obtain ⟨s1, f1, v1⟩ := copyW_spec (2 * k) w (d + 2 * k) r (r + 2 * k) rfl (by t4omega) (by t4omega) (by t4omega)
  generalize copyW w (d + 2 * k) r (r + 2 * k) = w1 at s1 f1 v1 ⊢
  rw [hL2] at v1
  -- 2. copy low 2k of c4 into d + 4k
  obtain ⟨s2, f2, v2⟩ := copyW_spec (2 * k) w1 (d + 4 * k) p2 (p2 + 2 * k) rfl
    (by rw [s1]; t4omega) (by rw [s1]; t4omega) (by t4omega)
  generalize copyW w1 (d + 4 * k) p2 (p2 + 2 * k) = w2 at s2 f2 v2 ⊢
  rw [s1] at s2
  have h2L4 : natOfWindow w1 p2 (2 * k) = L4 := by
    rw [← hL4]; exact natOfWindow_eq_of_agree (fun j _ _ => f1 j (by t4omega))
  rw [h2L4] at v2
  have h2dst : natOfWindow w2 d (n + m) = c0 + X * X * L2 + X * X * X * X * L4 +
      X * X * X * X * X * X * c6 := by
    have a1 := natOfWindow_add w2 d (2 * k) (2 * k + (2 * k + (n + m - 6 * k)))
    have a2 := natOfWindow_add w2 (d + 2 * k) (2 * k) (2 * k + (n + m - 6 * k))
    have a3 := natOfWindow_add w2 (d + 4 * k) (2 * k) (n + m - 6 * k)
    rw [show 2 * k + (2 * k + (2 * k + (n + m - 6 * k))) = n + m by t4omega] at a1
    rw [show d + 2 * k + 2 * k = d + 4 * k by t4omega] at a2
    rw [show d + 4 * k + 2 * k = d + 6 * k by t4omega] at a3
    have d0 : natOfWindow w2 d (2 * k) = c0 := by
      rw [← hc0]; exact natOfWindow_eq_of_agree (fun j _ _ => by rw [f2 j (by t4omega), f1 j (by t4omega)])
    have d2 : natOfWindow w2 (d + 2 * k) (2 * k) = L2 := by
      rw [← v1]; exact natOfWindow_eq_of_agree (fun j _ _ => f2 j (by t4omega))
    have d6 : natOfWindow w2 (d + 6 * k) (n + m - 6 * k) = c6 := by
      rw [← hc6]; exact natOfWindow_eq_of_agree (fun j _ _ => by rw [f2 j (by t4omega), f1 j (by t4omega)])
    rw [a1, a2, a3, d0, d2, v2, d6, hX2]
    simp only [Nat.mul_add]
    have e4 : X * X * (X * X * L4) = X * X * X * X * L4 := by ac_rfl
    have e6 : X * X * (X * X * (X * X * c6)) = X * X * X * X * X * X * c6 := by ac_rfl
    rw [e4, e6]; t4omega
  -- 3. add H2 at d + 4k
  have h2H2 : natOfWindow w2 (r + 2 * k) 2 = H2 := by
    rw [← hH2]; exact natOfWindow_eq_of_agree (fun j _ _ => by rw [f2 j (by t4omega), f1 j (by t4omega)])
  have hs_d4 := natOfWindow_add w2 d (4 * k) (n + m - 4 * k)
  rw [show 4 * k + (n + m - 4 * k) = n + m by t4omega, h2dst, hX4] at hs_d4
  have hfit3 : natOfWindow w2 (d + 4 * k) (n + m - 4 * k) + natOfWindow w2 (r + 2 * k) 2 <
      (2 ^ 64) ^ (n + m - 4 * k) := by
    rw [h2H2]; apply Nat.lt_of_mul_lt_mul_left (a := X * X * X * X); rw [← hB4, Nat.mul_add]
    have : X * X * X * X * H2 = X * X * (X * X * H2) := by ac_rfl
    have : X * X * c2 = X * X * L2 + X * X * (X * X * H2) := by rw [hc2s, Nat.mul_add]
    have : X * X * X * X * L4 ≤ X * X * X * X * c4 := Nat.mul_le_mul_left _ (by t4omega)
    t4omega
  obtain ⟨s3, f3, v3⟩ := addInW_exact 2 w2 (d + 4 * k) (r + 2 * k) q0 e (n + m - 4 * k)
    (by t4omega) (by t4omega) (by t4omega) (by rw [s2]; t4omega) (by rw [s2]; t4omega) (by t4omega) hfit3
  generalize addInW w2 (d + 4 * k) (r + 2 * k) q0 e 0 = w3 at s3 f3 v3 ⊢
  rw [s2] at s3; rw [h2H2] at v3
  have h3dst : natOfWindow w3 d (n + m) = c0 + X * X * c2 + X * X * X * X * L4 +
      X * X * X * X * X * X * c6 := by
    have hs := natOfWindow_add w3 d (4 * k) (n + m - 4 * k)
    rw [show 4 * k + (n + m - 4 * k) = n + m by t4omega, v3, hX4] at hs
    have hlo : natOfWindow w3 d (4 * k) = natOfWindow w2 d (4 * k) :=
      natOfWindow_eq_of_agree (fun j _ _ => f3 j (by t4omega))
    rw [hs, hlo, Nat.mul_add, hc2s, Nat.mul_add]
    have : X * X * X * X * H2 = X * X * (X * X * H2) := by ac_rfl
    t4omega
  -- 4. add H4 at d + 6k
  have h3H4 : natOfWindow w3 (p2 + 2 * k) 2 = H4 := by
    rw [← hH4]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f3 j (by t4omega), f2 j (by t4omega), f1 j (by t4omega)])
  have hs_d6 := natOfWindow_add w3 d (6 * k) (n + m - 6 * k)
  rw [show 6 * k + (n + m - 6 * k) = n + m by t4omega, h3dst, hX6] at hs_d6
  have hfit4 : natOfWindow w3 (d + 6 * k) (n + m - 6 * k) + natOfWindow w3 (p2 + 2 * k) 2 <
      (2 ^ 64) ^ (n + m - 6 * k) := by
    rw [h3H4]; apply Nat.lt_of_mul_lt_mul_left (a := X * X * X * X * X * X); rw [← hB6, Nat.mul_add]
    have : X * X * X * X * X * X * H4 = X * X * X * X * (X * X * H4) := by ac_rfl
    have : X * X * X * X * c4 = X * X * X * X * L4 + X * X * X * X * (X * X * H4) := by
      rw [hc4s, Nat.mul_add]
    t4omega
  obtain ⟨s4, f4, v4⟩ := addInW_exact 2 w3 (d + 6 * k) (p2 + 2 * k) (p2 + p) e (n + m - 6 * k)
    (by t4omega) (by t4omega) (by t4omega) (by rw [s3]; t4omega) (by rw [s3]; t4omega) (by t4omega) hfit4
  generalize addInW w3 (d + 6 * k) (p2 + 2 * k) (p2 + p) e 0 = w4 at s4 f4 v4 ⊢
  rw [s3] at s4; rw [h3H4] at v4
  have h4dst : natOfWindow w4 d (n + m) = c0 + X * X * c2 + X * X * X * X * c4 +
      X * X * X * X * X * X * c6 := by
    have hs := natOfWindow_add w4 d (6 * k) (n + m - 6 * k)
    rw [show 6 * k + (n + m - 6 * k) = n + m by t4omega, v4, hX6] at hs
    have hlo : natOfWindow w4 d (6 * k) = natOfWindow w3 d (6 * k) :=
      natOfWindow_eq_of_agree (fun j _ _ => f4 j (by t4omega))
    rw [hs, hlo, Nat.mul_add, hc4s, Nat.mul_add]
    have : X * X * X * X * X * X * H4 = X * X * X * X * (X * X * H4) := by ac_rfl
    t4omega
  have h4_fr : ∀ j, j < d ∨ d + (n + m) ≤ j → limbAt w4 j = limbAt w j := fun j hj => by
    rw [f4 j (by t4omega), f3 j (by t4omega), f2 j (by t4omega), f1 j (by t4omega)]
  have h4_keep : ∀ off len, r ≤ off → natOfWindow w4 off len = natOfWindow w off len := fun off len h =>
    natOfWindow_eq_of_agree (fun j _ _ => h4_fr j (by t4omega))
  clear s1 f1 v1 s2 f2 v2 h2L4 h2dst h2H2 hs_d4 hfit3 s3 f3 v3 h3dst h3H4 hs_d6 hfit4 f4 v4
    hc2s hc4s hL2 hH2 hL4 hH4 hX2 hX4 hX6 hB4 hB6
  -- 5. add c1 at d + k
  have h4c1 : natOfWindow w4 q0 p = c1 := by rw [h4_keep q0 p (by t4omega), hc1]
  have hs_d1 := natOfWindow_add w4 d k (n + m - k)
  rw [show k + (n + m - k) = n + m by t4omega, h4dst, hX] at hs_d1
  have hfit5 : natOfWindow w4 (d + k) (n + m - k) + natOfWindow w4 q0 p < (2 ^ 64) ^ (n + m - k) := by
    rw [h4c1]; apply Nat.lt_of_mul_lt_mul_left (a := X); rw [← hBn, Nat.mul_add]; t4omega
  obtain ⟨s5, f5, v5⟩ := addInW_exact p w4 (d + k) q0 (q0 + p) e (n + m - k) rfl (by t4omega)
    (by t4omega) (by rw [s4]; t4omega) (by rw [s4]; t4omega) (by t4omega) hfit5
  generalize addInW w4 (d + k) q0 (q0 + p) e 0 = w5 at s5 f5 v5 ⊢
  rw [s4] at s5; rw [h4c1] at v5
  have h5dst : natOfWindow w5 d (n + m) = c0 + X * c1 + X * X * c2 + X * X * X * X * c4 +
      X * X * X * X * X * X * c6 := by
    have hs := natOfWindow_add w5 d k (n + m - k)
    rw [show k + (n + m - k) = n + m by t4omega, v5, hX] at hs
    have hlo : natOfWindow w5 d k = natOfWindow w4 d k :=
      natOfWindow_eq_of_agree (fun j _ _ => f5 j (by t4omega))
    rw [hs, hlo, Nat.mul_add]; t4omega
  -- 6. add c3 at d + 3k
  have h5c3 : natOfWindow w5 rh p = c3 := by
    rw [← hc3, ← h4_keep rh p (by t4omega)]; exact natOfWindow_eq_of_agree (fun j _ _ => f5 j (by t4omega))
  have hs_d3 := natOfWindow_add w5 d (3 * k) (n + m - 3 * k)
  rw [show 3 * k + (n + m - 3 * k) = n + m by t4omega, h5dst, hX3] at hs_d3
  have hfit6 : natOfWindow w5 (d + 3 * k) (n + m - 3 * k) + natOfWindow w5 rh p <
      (2 ^ 64) ^ (n + m - 3 * k) := by
    rw [h5c3]; apply Nat.lt_of_mul_lt_mul_left (a := X * X * X); rw [← hB3, Nat.mul_add]; t4omega
  obtain ⟨s6, f6, v6⟩ := addInW_exact p w5 (d + 3 * k) rh (rh + p) e (n + m - 3 * k) rfl (by t4omega)
    (by t4omega) (by rw [s5]; t4omega) (by rw [s5]; t4omega) (by t4omega) hfit6
  generalize addInW w5 (d + 3 * k) rh (rh + p) e 0 = w6 at s6 f6 v6 ⊢
  rw [s5] at s6; rw [h5c3] at v6
  have h6dst : natOfWindow w6 d (n + m) = c0 + X * c1 + X * X * c2 + X * X * X * c3 +
      X * X * X * X * c4 + X * X * X * X * X * X * c6 := by
    have hs := natOfWindow_add w6 d (3 * k) (n + m - 3 * k)
    rw [show 3 * k + (n + m - 3 * k) = n + m by t4omega, v6, hX3] at hs
    have hlo : natOfWindow w6 d (3 * k) = natOfWindow w5 d (3 * k) :=
      natOfWindow_eq_of_agree (fun j _ _ => f6 j (by t4omega))
    rw [hs, hlo, Nat.mul_add]; t4omega
  -- 7. add c5 (low min p (n + m - 5k) limbs) at d + 5k
  have h6c5 : natOfWindow w6 q2 p = c5 := by
    rw [← hc5, ← h4_keep q2 p (by t4omega)]
    exact natOfWindow_eq_of_agree (fun j _ _ => by rw [f6 j (by t4omega), f5 j (by t4omega)])
  have hc5b : c5 < (2 ^ 64) ^ mp := by
    rw [← hmp']
    rcases Nat.le_total p (n + m - 5 * k) with h | h
    · rw [Nat.min_eq_left h, ← hc5]; exact natOfWindow_lt w q2 p
    · rw [Nat.min_eq_right h]; apply Nat.lt_of_mul_lt_mul_left (a := X * X * X * X * X)
      rw [← hB5]; t4omega
  have h6c5' : natOfWindow w6 q2 mp = c5 := by
    rw [natOfWindow_low_of_lt w6 q2 mp p (by rw [← hmp']; exact Nat.min_le_left _ _) (by rw [h6c5]; exact hc5b), h6c5]
  have hs_d5 := natOfWindow_add w6 d (5 * k) (n + m - 5 * k)
  rw [show 5 * k + (n + m - 5 * k) = n + m by t4omega, h6dst, hX5] at hs_d5
  have hfit7 : natOfWindow w6 (d + 5 * k) (n + m - 5 * k) +
      natOfWindow w6 q2 mp < (2 ^ 64) ^ (n + m - 5 * k) := by
    rw [h6c5']; apply Nat.lt_of_mul_lt_mul_left (a := X * X * X * X * X); rw [← hB5, Nat.mul_add]; t4omega
  obtain ⟨s7, f7, v7⟩ := addInW_exact mp w6 (d + 5 * k) q2
    (q2 + mp) e (n + m - 5 * k) rfl (by t4omega) (by rw [← hmp']; exact Nat.min_le_right _ _)
    (by rw [s6]; t4omega) (by rw [s6]; have := Nat.min_le_left p (n + m - 5 * k); t4omega) (by t4omega) hfit7
  generalize addInW w6 (d + 5 * k) q2 (q2 + mp) e 0 = w7 at s7 f7 v7 ⊢
  rw [s6] at s7; rw [h6c5'] at v7
  refine ⟨s7, ?_, ?_⟩
  · intro j hj
    rw [f7 j (by t4omega), f6 j (by t4omega), f5 j (by t4omega), h4_fr j hj]
  · have hs := natOfWindow_add w7 d (5 * k) (n + m - 5 * k)
    rw [show 5 * k + (n + m - 5 * k) = n + m by t4omega, v7, hX5] at hs
    have hlo : natOfWindow w7 d (5 * k) = natOfWindow w6 d (5 * k) :=
      natOfWindow_eq_of_agree (fun j _ _ => f7 j (by t4omega))
    rw [hs, hlo, Nat.mul_add]; t4omega

end IxMP.Mpn
