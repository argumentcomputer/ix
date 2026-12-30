import IxMP.Mpn.Proof.Toom4Base
import IxMP.Mpn.Proof.WorkShift

/-!
# Toom-4 odd interpolation specification (`IxMP.Mpn.Proof.Toom4InterpOdd`)

Proves `toom4InterpOdd_spec`: solves `(c₁, c₃, c₅)` from `(c₂, D₁, c₄, U₂, rₕ)`.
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

private def interpOddVh (w : Array UInt64) (d k l6 r t1 : Nat) : Array UInt64 :=
  let p := 2 * k + 2
  let p0 := r
  let p2 := r + 2 * p
  let rh := r + 4 * p
  let c6 := d + 6 * k
  let w := lshW w t1 d (d + 2 * k) 6 0
  let w := subInW w rh t1 (t1 + 2 * k + 1) (rh + p) 0
  let w := lshW w t1 p0 (p0 + p) 4 0
  let w := subInW w rh t1 (t1 + p) (rh + p) 0
  let w := lshW w t1 p2 (p2 + p) 2 0
  let w := subInW w rh t1 (t1 + p) (rh + p) 0
  let w := subInW w rh c6 (c6 + l6) (rh + p) 0
  rshInW w rh (rh + p) 1

private def interpOddSolve (w : Array UInt64) (k r t1 : Nat) : Array UInt64 :=
  let p := 2 * k + 2
  let q0 := r + p
  let q2 := r + 3 * p
  let rh := r + 4 * p
  let w := subInW w q2 q0 (q0 + p) (q2 + p) 0
  let w := divExact3InW w q2 (q2 + p)
  let w := subInW w rh q0 (q0 + p) (rh + p) 0
  let w := divExact3InW w rh (rh + p)
  let w := lshW w t1 q0 (q0 + p) 2 0
  let w := addInW w t1 q0 (q0 + p) (t1 + p + 1) 0
  let w := subInW w t1 q2 (q2 + p) (t1 + p + 1) 0
  let w := subInW w t1 rh (rh + p) (t1 + p + 1) 0
  let w := divExact3InW w t1 (t1 + p + 1)
  let w := subInW w q2 t1 (t1 + p) (q2 + p) 0
  let w := divExact5InW w q2 (q2 + p)
  let w := subInW w q0 t1 (t1 + p) (q0 + p) 0
  let w := subInW w q0 q2 (q2 + p) (q0 + p) 0
  copyW w rh t1 (t1 + p)

private theorem toom4InterpOdd_eq_phases (w : Array UInt64) (d k l6 r t1 : Nat) :
    toom4InterpOdd w d k l6 r t1 = interpOddSolve (interpOddVh w d k l6 r t1) k r t1 := rfl

set_option maxHeartbeats 1500000 in
private theorem interpOddVh_spec (w : Array UInt64) (d k l6 r t1 : Nat)
    (c0 c1 c2 c3 c4 c5 c6 : Nat)
    (hl6 : l6 ≤ 2 * k) (hd : d + 6 * k + l6 ≤ t1)
    (ht1r : t1 + (2 * k + 2) + 1 ≤ r) (hw : r + 5 * (2 * k + 2) ≤ w.size)
    (hc0 : natOfWindow w d (2 * k) = c0) (hc6 : natOfWindow w (d + 6 * k) l6 = c6)
    (hp0 : natOfWindow w r (2 * k + 2) = c2)
    (hp2 : natOfWindow w (r + 2 * (2 * k + 2)) (2 * k + 2) = c4)
    (hrh : natOfWindow w (r + 4 * (2 * k + 2)) (2 * k + 2) =
      64 * c0 + 32 * c1 + 16 * c2 + 8 * c3 + 4 * c4 + 2 * c5 + c6)
    (hbound : 256 * (c0 + c1 + c2 + c3 + c4 + c5 + c6) < (2 ^ 64) ^ (2 * k + 2)) :
    let p := 2 * k + 2
    let w' := interpOddVh w d k l6 r t1
    w'.size = w.size ∧
    (∀ j, j < t1 ∨ (t1 + p + 1 ≤ j ∧ j < r + 4 * p) ∨ r + 5 * p ≤ j → limbAt w' j = limbAt w j) ∧
    natOfWindow w' (r + 4 * p) p = 16 * c1 + 4 * c3 + c5 := by
  unfold interpOddVh
  dsimp only
  generalize hp' : 2 * k + 2 = p at *
  generalize hq0' : r + p = q0 at *
  generalize hp2' : r + 2 * p = p2 at *
  generalize hrh' : r + 4 * p = rh at *
  generalize hC6' : d + 6 * k = C6 at *
  have h1 : (1 : UInt64).toNat = 1 := rfl
  obtain ⟨s1, f1, v1⟩ := lshW_spec (2 * k) w t1 d (d + 2 * k) 6 0 rfl (by decide) (by decide)
    (by t4omega) (by t4omega) (by t4omega)
  generalize lshW w t1 d (d + 2 * k) 6 0 = w1 at s1 f1 v1 ⊢
  rw [hc0, UInt64.toNat_zero, Nat.add_zero] at v1
  change natOfWindow w1 t1 (2 * k + 1) = c0 * 64 at v1
  have h1rh : natOfWindow w1 rh p = 64 * c0 + 32 * c1 + 16 * c2 + 8 * c3 + 4 * c4 + 2 * c5 + c6 := by
    rw [← hrh]; exact natOfWindow_eq_of_agree (fun j _ _ => f1 j (by t4omega))
  obtain ⟨s2, f2, v2⟩ := subInW_exact (2 * k + 1) w1 rh t1 (t1 + 2 * k + 1) (rh + p) p (by t4omega)
    (by t4omega) (by t4omega) (by rw [s1]; t4omega) (by rw [s1]; t4omega) (by t4omega) (by rw [h1rh, v1]; t4omega)
  generalize subInW w1 rh t1 (t1 + 2 * k + 1) (rh + p) 0 = w2 at s2 f2 v2 ⊢
  rw [s1] at s2; rw [h1rh, v1] at v2
  have h2p0 : natOfWindow w2 r p = c2 := by
    rw [← hp0]; exact natOfWindow_eq_of_agree (fun j _ _ => by rw [f2 j (by t4omega), f1 j (by t4omega)])
  obtain ⟨s3, f3, v3⟩ := lshW_spec p w2 t1 r q0 4 0 (by t4omega) (by decide) (by decide)
    (by rw [s2]; t4omega) (by rw [s2]; t4omega) (by t4omega)
  generalize lshW w2 t1 r q0 4 0 = w3 at s3 f3 v3 ⊢
  rw [s2] at s3; rw [h2p0, UInt64.toNat_zero, Nat.add_zero] at v3
  change natOfWindow w3 t1 (p + 1) = c2 * 16 at v3
  have h3t1 : natOfWindow w3 t1 p = 16 * c2 := by
    rw [natOfWindow_low_of_lt w3 t1 p (p + 1) (Nat.le_succ p) (by rw [v3]; t4omega), v3]; t4omega
  have h3rh : natOfWindow w3 rh p = 32 * c1 + 16 * c2 + 8 * c3 + 4 * c4 + 2 * c5 + c6 := by
    have : natOfWindow w3 rh p = natOfWindow w2 rh p :=
      natOfWindow_eq_of_agree (fun j _ _ => f3 j (by t4omega))
    rw [this, v2]; t4omega
  obtain ⟨s4, f4, v4⟩ := subInW_exact p w3 rh t1 (t1 + p) (rh + p) p rfl rfl (Nat.le_refl _)
    (by rw [s3]; t4omega) (by rw [s3]; t4omega) (by t4omega) (by rw [h3rh, h3t1]; t4omega)
  generalize subInW w3 rh t1 (t1 + p) (rh + p) 0 = w4 at s4 f4 v4 ⊢
  rw [s3] at s4; rw [h3rh, h3t1] at v4
  have h4p2 : natOfWindow w4 p2 p = c4 := by
    rw [← hp2]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f4 j (by t4omega), f3 j (by t4omega), f2 j (by t4omega), f1 j (by t4omega)])
  obtain ⟨s5, f5, v5⟩ := lshW_spec p w4 t1 p2 (p2 + p) 2 0 (by t4omega) (by decide) (by decide)
    (by rw [s4]; t4omega) (by rw [s4]; t4omega) (by t4omega)
  generalize lshW w4 t1 p2 (p2 + p) 2 0 = w5 at s5 f5 v5 ⊢
  rw [s4] at s5; rw [h4p2, UInt64.toNat_zero, Nat.add_zero] at v5
  change natOfWindow w5 t1 (p + 1) = c4 * 4 at v5
  have h5t1 : natOfWindow w5 t1 p = 4 * c4 := by
    rw [natOfWindow_low_of_lt w5 t1 p (p + 1) (Nat.le_succ p) (by rw [v5]; t4omega), v5]; t4omega
  have h5rh : natOfWindow w5 rh p = 32 * c1 + 8 * c3 + 4 * c4 + 2 * c5 + c6 := by
    have : natOfWindow w5 rh p = natOfWindow w4 rh p :=
      natOfWindow_eq_of_agree (fun j _ _ => f5 j (by t4omega))
    rw [this, v4]; t4omega
  obtain ⟨s6, f6, v6⟩ := subInW_exact p w5 rh t1 (t1 + p) (rh + p) p rfl rfl (Nat.le_refl _)
    (by rw [s5]; t4omega) (by rw [s5]; t4omega) (by t4omega) (by rw [h5rh, h5t1]; t4omega)
  generalize subInW w5 rh t1 (t1 + p) (rh + p) 0 = w6 at s6 f6 v6 ⊢
  rw [s5] at s6; rw [h5rh, h5t1] at v6
  have h6c6 : natOfWindow w6 C6 l6 = c6 := by
    rw [← hc6]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f6 j (by t4omega), f5 j (by t4omega), f4 j (by t4omega), f3 j (by t4omega),
        f2 j (by t4omega), f1 j (by t4omega)])
  obtain ⟨s7, f7, v7⟩ := subInW_exact l6 w6 rh C6 (C6 + l6) (rh + p) p rfl (by t4omega) (by t4omega)
    (by rw [s6]; t4omega) (by rw [s6]; t4omega) (by t4omega) (by rw [h6c6, v6]; t4omega)
  generalize subInW w6 rh C6 (C6 + l6) (rh + p) 0 = w7 at s7 f7 v7 ⊢
  rw [s6] at s7; rw [h6c6, v6] at v7
  obtain ⟨s8, f8, v8⟩ := rshInW_spec p w7 rh (rh + p) 1 (by t4omega) (by decide) (by rw [s7]; t4omega)
  generalize rshInW w7 rh (rh + p) 1 = w8 at s8 f8 v8 ⊢
  rw [s7] at s8; rw [v7, h1] at v8
  refine ⟨s8, ?_, by t4omega⟩
  intro j hj
  rw [f8 j (by t4omega), f7 j (by t4omega), f6 j (by t4omega), f5 j (by t4omega),
    f4 j (by t4omega), f3 j (by t4omega), f2 j (by t4omega), f1 j (by t4omega)]

set_option maxHeartbeats 1500000 in
private theorem interpOddSolve_spec (w8 : Array UInt64) (k r t1 : Nat)
    (c1 c2 c3 c4 c5 : Nat)
    (ht1r : t1 + (2 * k + 2) + 1 ≤ r) (hw : r + 5 * (2 * k + 2) ≤ w8.size)
    (hp0 : natOfWindow w8 r (2 * k + 2) = c2)
    (hq0 : natOfWindow w8 (r + (2 * k + 2)) (2 * k + 2) = c1 + c3 + c5)
    (hp2 : natOfWindow w8 (r + 2 * (2 * k + 2)) (2 * k + 2) = c4)
    (hq2 : natOfWindow w8 (r + 3 * (2 * k + 2)) (2 * k + 2) = c1 + 4 * c3 + 16 * c5)
    (hvh : natOfWindow w8 (r + 4 * (2 * k + 2)) (2 * k + 2) = 16 * c1 + 4 * c3 + c5)
    (hbound : 256 * (c1 + c3 + c5) < (2 ^ 64) ^ (2 * k + 2)) :
    let p := 2 * k + 2
    let w' := interpOddSolve w8 k r t1
    w'.size = w8.size ∧
    (∀ j, j < t1 ∨ (t1 + p + 1 ≤ j ∧ j < r) ∨ r + 5 * p ≤ j → limbAt w' j = limbAt w8 j) ∧
    natOfWindow w' r p = c2 ∧
    natOfWindow w' (r + p) p = c1 ∧
    natOfWindow w' (r + 2 * p) p = c4 ∧
    natOfWindow w' (r + 3 * p) p = c5 ∧
    natOfWindow w' (r + 4 * p) p = c3 := by
  unfold interpOddSolve
  dsimp only
  generalize hp' : 2 * k + 2 = p at *
  generalize hq0' : r + p = q0 at *
  generalize hp2' : r + 2 * p = p2 at *
  generalize hq2' : r + 3 * p = q2 at *
  generalize hrh' : r + 4 * p = rh at *
  obtain ⟨s9, f9, v9⟩ := subInW_exact p w8 q2 q0 (q0 + p) (q2 + p) p rfl rfl (Nat.le_refl _)
    (by t4omega) (by t4omega) (by t4omega) (by rw [hq0, hq2]; t4omega)
  generalize subInW w8 q2 q0 (q0 + p) (q2 + p) 0 = w9 at s9 f9 v9 ⊢
  rw [hq0, hq2] at v9
  obtain ⟨s10, f10, v10⟩ := divExact3InW_spec p w9 q2 (q2 + p) rfl (by rw [s9]; t4omega) (by rw [v9]; t4omega)
  generalize divExact3InW w9 q2 (q2 + p) = w10 at s10 f10 v10 ⊢
  rw [s9] at s10; rw [v9] at v10
  have h10W1 : natOfWindow w10 q2 p = c3 + 5 * c5 := by t4omega
  have h10q0 : natOfWindow w10 q0 p = c1 + c3 + c5 := by
    rw [← hq0]; exact natOfWindow_eq_of_agree (fun j _ _ => by rw [f10 j (by t4omega), f9 j (by t4omega)])
  have h10rh : natOfWindow w10 rh p = 16 * c1 + 4 * c3 + c5 := by
    rw [← hvh]; exact natOfWindow_eq_of_agree (fun j _ _ => by rw [f10 j (by t4omega), f9 j (by t4omega)])
  obtain ⟨s11, f11, v11⟩ := subInW_exact p w10 rh q0 (q0 + p) (rh + p) p rfl rfl (Nat.le_refl _)
    (by rw [s10]; t4omega) (by rw [s10]; t4omega) (by t4omega) (by rw [h10q0, h10rh]; t4omega)
  generalize subInW w10 rh q0 (q0 + p) (rh + p) 0 = w11 at s11 f11 v11 ⊢
  rw [s10] at s11; rw [h10q0, h10rh] at v11
  obtain ⟨s12, f12, v12⟩ := divExact3InW_spec p w11 rh (rh + p) rfl (by rw [s11]; t4omega) (by rw [v11]; t4omega)
  generalize divExact3InW w11 rh (rh + p) = w12 at s12 f12 v12 ⊢
  rw [s11] at s12; rw [v11] at v12
  have h12W2 : natOfWindow w12 rh p = 5 * c1 + c3 := by t4omega
  have h12q0 : natOfWindow w12 q0 p = c1 + c3 + c5 := by
    rw [← h10q0]; exact natOfWindow_eq_of_agree (fun j _ _ => by rw [f12 j (by t4omega), f11 j (by t4omega)])
  obtain ⟨s13, f13, v13⟩ := lshW_spec p w12 t1 q0 (q0 + p) 2 0 (by t4omega) (by decide) (by decide)
    (by rw [s12]; t4omega) (by rw [s12]; t4omega) (by t4omega)
  generalize lshW w12 t1 q0 (q0 + p) 2 0 = w13 at s13 f13 v13 ⊢
  rw [s12] at s13; rw [h12q0, UInt64.toNat_zero, Nat.add_zero] at v13
  change natOfWindow w13 t1 (p + 1) = (c1 + c3 + c5) * 4 at v13
  have h13q0 : natOfWindow w13 q0 p = c1 + c3 + c5 := by
    rw [← h12q0]; exact natOfWindow_eq_of_agree (fun j _ _ => f13 j (by t4omega))
  have hP1 : (2 ^ 64) ^ p < (2 ^ 64) ^ (p + 1) := by
    rw [Nat.pow_succ]
    have hm := Nat.mul_lt_mul_of_pos_left (show 1 < 2 ^ 64 by decide) (Nat.pow_pos (Nat.two_pow_pos 64) (n := p))
    rw [Nat.mul_one] at hm; exact hm
  obtain ⟨s14, f14, v14⟩ := addInW_exact p w13 t1 q0 (q0 + p) (t1 + p + 1) (p + 1) rfl (by t4omega)
    (Nat.le_succ p) (by rw [s13]; t4omega) (by rw [s13]; t4omega) (by t4omega) (by rw [v13, h13q0]; t4omega)
  generalize addInW w13 t1 q0 (q0 + p) (t1 + p + 1) 0 = w14 at s14 f14 v14 ⊢
  rw [s13] at s14; rw [v13, h13q0] at v14
  have h14W1 : natOfWindow w14 q2 p = c3 + 5 * c5 := by
    rw [← h10W1]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f14 j (by t4omega), f13 j (by t4omega), f12 j (by t4omega), f11 j (by t4omega)])
  obtain ⟨s15, f15, v15⟩ := subInW_exact p w14 t1 q2 (q2 + p) (t1 + p + 1) (p + 1) rfl (by t4omega)
    (Nat.le_succ p) (by rw [s14]; t4omega) (by rw [s14]; t4omega) (by t4omega) (by rw [v14, h14W1]; t4omega)
  generalize subInW w14 t1 q2 (q2 + p) (t1 + p + 1) 0 = w15 at s15 f15 v15 ⊢
  rw [s14] at s15; rw [v14, h14W1] at v15
  have h15W2 : natOfWindow w15 rh p = 5 * c1 + c3 := by
    rw [← h12W2]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f15 j (by t4omega), f14 j (by t4omega), f13 j (by t4omega)])
  obtain ⟨s16, f16, v16⟩ := subInW_exact p w15 t1 rh (rh + p) (t1 + p + 1) (p + 1) rfl (by t4omega)
    (Nat.le_succ p) (by rw [s15]; t4omega) (by rw [s15]; t4omega) (by t4omega) (by rw [v15, h15W2]; t4omega)
  generalize subInW w15 t1 rh (rh + p) (t1 + p + 1) 0 = w16 at s16 f16 v16 ⊢
  rw [s15] at s16; rw [v15, h15W2] at v16
  obtain ⟨s17, f17, v17⟩ := divExact3InW_spec (p + 1) w16 t1 (t1 + p + 1) (by t4omega)
    (by rw [s16]; t4omega) (by rw [v16]; t4omega)
  generalize divExact3InW w16 t1 (t1 + p + 1) = w17 at s17 f17 v17 ⊢
  rw [s16] at s17; rw [v16] at v17
  have h17c3_hi : natOfWindow w17 t1 (p + 1) = c3 := by t4omega
  have h17c3 : natOfWindow w17 t1 p = c3 := by
    rw [natOfWindow_low_of_lt w17 t1 p (p + 1) (Nat.le_succ p) (by rw [h17c3_hi]; t4omega), h17c3_hi]
  have h17W1 : natOfWindow w17 q2 p = c3 + 5 * c5 := by
    rw [← h14W1]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f17 j (by t4omega), f16 j (by t4omega), f15 j (by t4omega)])
  have h17_fr : ∀ j, j < t1 ∨ (t1 + p + 1 ≤ j ∧ j < q2) ∨ (q2 + p ≤ j ∧ j < rh) ∨ rh + p ≤ j →
      limbAt w17 j = limbAt w8 j := fun j hj => by
    rw [f17 j (by t4omega), f16 j (by t4omega), f15 j (by t4omega), f14 j (by t4omega),
      f13 j (by t4omega), f12 j (by t4omega), f11 j (by t4omega), f10 j (by t4omega),
      f9 j (by t4omega)]
  have h17q0 : natOfWindow w17 q0 p = c1 + c3 + c5 := by
    rw [← hq0]; exact natOfWindow_eq_of_agree (fun j _ _ => h17_fr j (by t4omega))
  clear s9 f9 v9 s10 f10 v10 h10W1 h10q0 h10rh s11 f11 v11 s12 f12 v12 h12W2 h12q0
    s13 f13 v13 h13q0 hP1 s14 f14 v14 h14W1 s15 f15 v15 h15W2 s16 f16 v16 f17 v17 h17c3_hi
  obtain ⟨s18, f18, v18⟩ := subInW_exact p w17 q2 t1 (t1 + p) (q2 + p) p rfl rfl (Nat.le_refl _)
    (by rw [s17]; t4omega) (by rw [s17]; t4omega) (by t4omega) (by rw [h17W1, h17c3]; t4omega)
  generalize subInW w17 q2 t1 (t1 + p) (q2 + p) 0 = w18 at s18 f18 v18 ⊢
  rw [s17] at s18; rw [h17W1, h17c3] at v18
  obtain ⟨s19, f19, v19⟩ := divExact5InW_spec p w18 q2 (q2 + p) rfl (by rw [s18]; t4omega)
    (by rw [v18]; t4omega)
  generalize divExact5InW w18 q2 (q2 + p) = w19 at s19 f19 v19 ⊢
  rw [s18] at s19; rw [v18] at v19
  have h19c5 : natOfWindow w19 q2 p = c5 := by t4omega
  have h19q0 : natOfWindow w19 q0 p = c1 + c3 + c5 := by
    rw [← h17q0]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f19 j (by t4omega), f18 j (by t4omega)])
  have h19c3 : natOfWindow w19 t1 p = c3 := by
    rw [← h17c3]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f19 j (by t4omega), f18 j (by t4omega)])
  obtain ⟨s20, f20, v20⟩ := subInW_exact p w19 q0 t1 (t1 + p) (q0 + p) p rfl rfl (Nat.le_refl _)
    (by rw [s19]; t4omega) (by rw [s19]; t4omega) (by t4omega) (by rw [h19q0, h19c3]; t4omega)
  generalize subInW w19 q0 t1 (t1 + p) (q0 + p) 0 = w20 at s20 f20 v20 ⊢
  rw [s19] at s20; rw [h19q0, h19c3] at v20
  have h20c5 : natOfWindow w20 q2 p = c5 := by
    rw [← h19c5]; exact natOfWindow_eq_of_agree (fun j _ _ => f20 j (by t4omega))
  obtain ⟨s21, f21, v21⟩ := subInW_exact p w20 q0 q2 (q2 + p) (q0 + p) p rfl rfl (Nat.le_refl _)
    (by rw [s20]; t4omega) (by rw [s20]; t4omega) (by t4omega) (by rw [v20, h20c5]; t4omega)
  generalize subInW w20 q0 q2 (q2 + p) (q0 + p) 0 = w21 at s21 f21 v21 ⊢
  rw [s20] at s21; rw [v20, h20c5] at v21
  have h21c3 : natOfWindow w21 t1 p = c3 := by
    rw [← h19c3]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f21 j (by t4omega), f20 j (by t4omega)])
  obtain ⟨s22, f22, v22⟩ := copyW_spec p w21 rh t1 (t1 + p) (by t4omega) (by rw [s21]; t4omega)
    (by rw [s21]; t4omega) (by t4omega)
  generalize copyW w21 rh t1 (t1 + p) = w22 at s22 f22 v22 ⊢
  rw [s21] at s22; rw [h21c3] at v22
  have hkeep : ∀ j, j < t1 ∨ (t1 + p + 1 ≤ j ∧ j < q0) ∨ (q0 + p ≤ j ∧ j < q2) ∨
      (q2 + p ≤ j ∧ j < rh) ∨ rh + p ≤ j → limbAt w22 j = limbAt w8 j := by
    intro j hj
    rw [f22 j (by t4omega), f21 j (by t4omega), f20 j (by t4omega), f19 j (by t4omega),
      f18 j (by t4omega), h17_fr j (by t4omega)]
  refine ⟨s22, ?_, ?_, ?_, ?_, ?_, v22⟩
  · intro j hj; exact hkeep j (by t4omega)
  · rw [← hp0]; exact natOfWindow_eq_of_agree (fun j _ _ => hkeep j (by t4omega))
  · rw [show natOfWindow w22 q0 p = natOfWindow w21 q0 p from
      natOfWindow_eq_of_agree (fun j _ _ => f22 j (by t4omega)), v21]; t4omega
  · rw [← hp2]; exact natOfWindow_eq_of_agree (fun j _ _ => hkeep j (by t4omega))
  · rw [← h20c5]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f22 j (by t4omega), f21 j (by t4omega)])

/-- **`toom4InterpOdd` solves `(c₁, c₃, c₅)`** from `(c₂, D₁, c₄, U₂, rₕ)`. -/
theorem toom4InterpOdd_spec (w : Array UInt64) (d k l6 r t1 : Nat)
    (c0 c1 c2 c3 c4 c5 c6 : Nat)
    (hl6 : l6 ≤ 2 * k) (hd : d + 6 * k + l6 ≤ t1)
    (ht1r : t1 + (2 * k + 2) + 1 ≤ r) (hw : r + 5 * (2 * k + 2) ≤ w.size)
    (hc0 : natOfWindow w d (2 * k) = c0) (hc6 : natOfWindow w (d + 6 * k) l6 = c6)
    (hp0 : natOfWindow w r (2 * k + 2) = c2)
    (hq0 : natOfWindow w (r + (2 * k + 2)) (2 * k + 2) = c1 + c3 + c5)
    (hp2 : natOfWindow w (r + 2 * (2 * k + 2)) (2 * k + 2) = c4)
    (hq2 : natOfWindow w (r + 3 * (2 * k + 2)) (2 * k + 2) = c1 + 4 * c3 + 16 * c5)
    (hrh : natOfWindow w (r + 4 * (2 * k + 2)) (2 * k + 2) =
      64 * c0 + 32 * c1 + 16 * c2 + 8 * c3 + 4 * c4 + 2 * c5 + c6)
    (hbound : 256 * (c0 + c1 + c2 + c3 + c4 + c5 + c6) < (2 ^ 64) ^ (2 * k + 2)) :
    let p := 2 * k + 2
    let w' := toom4InterpOdd w d k l6 r t1
    w'.size = w.size ∧
    (∀ j, j < t1 ∨ (t1 + p + 1 ≤ j ∧ j < r) ∨ r + 5 * p ≤ j → limbAt w' j = limbAt w j) ∧
    natOfWindow w' r p = c2 ∧
    natOfWindow w' (r + p) p = c1 ∧
    natOfWindow w' (r + 2 * p) p = c4 ∧
    natOfWindow w' (r + 3 * p) p = c5 ∧
    natOfWindow w' (r + 4 * p) p = c3 := by
  dsimp only
  rw [toom4InterpOdd_eq_phases]
  obtain ⟨s1, f1, vvh⟩ := interpOddVh_spec w d k l6 r t1 c0 c1 c2 c3 c4 c5 c6
    hl6 hd ht1r hw hc0 hc6 hp0 hp2 hrh hbound
  generalize interpOddVh w d k l6 r t1 = w8 at s1 f1 vvh ⊢
  have h8p0 : natOfWindow w8 r (2 * k + 2) = c2 := by
    rw [← hp0]; exact natOfWindow_eq_of_agree (fun j _ _ => f1 j (by t4omega))
  have h8q0 : natOfWindow w8 (r + (2 * k + 2)) (2 * k + 2) = c1 + c3 + c5 := by
    rw [← hq0]; exact natOfWindow_eq_of_agree (fun j _ _ => f1 j (by t4omega))
  have h8p2 : natOfWindow w8 (r + 2 * (2 * k + 2)) (2 * k + 2) = c4 := by
    rw [← hp2]; exact natOfWindow_eq_of_agree (fun j _ _ => f1 j (by t4omega))
  have h8q2 : natOfWindow w8 (r + 3 * (2 * k + 2)) (2 * k + 2) = c1 + 4 * c3 + 16 * c5 := by
    rw [← hq2]; exact natOfWindow_eq_of_agree (fun j _ _ => f1 j (by t4omega))
  obtain ⟨s2, f2, o2, o1, o4, o5, o3⟩ := interpOddSolve_spec w8 k r t1 c1 c2 c3 c4 c5
    ht1r (by rw [s1]; exact hw) h8p0 h8q0 h8p2 h8q2 vvh (by t4omega)
  exact ⟨by rw [s2, s1], fun j hj => by rw [f2 j hj, f1 j (by t4omega)], o2, o1, o4, o5, o3⟩

end IxMP.Mpn
