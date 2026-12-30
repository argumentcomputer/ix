import IxMP.Mpn.Proof.Toom4Base
import IxMP.Mpn.Proof.WorkShift

/-!
# Toom-4 even interpolation specification (`IxMP.Mpn.Proof.Toom4InterpEven`)

Proves `toom4InterpEven_spec`: solves `(c₂, D₁, c₄, U₂)` from `p1, |m1|, p2, |m2|, rh`.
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

private theorem toom4_pm_step (w1 : Array UInt64) (p0 q0 t1 p : Nat) (same : Bool)
    (pVal mAbs evenV oddV : Nat)
    (hp0q0 : q0 = p0 + p)
    (hd1 : t1 + p ≤ p0 ∨ p0 + p ≤ t1) (hd2 : t1 + p ≤ q0 ∨ q0 + p ≤ t1)
    (hw : t1 + p ≤ w1.size ∧ q0 + p ≤ w1.size)
    (hp0 : natOfWindow w1 p0 p = pVal) (hq0 : natOfWindow w1 q0 p = mAbs)
    (ht1 : natOfWindow w1 t1 p = pVal)
    (he : (if same = true then pVal + mAbs else pVal - mAbs) = 2 * evenV)
    (ho : (if same = true then pVal - mAbs else pVal + mAbs) = 2 * oddV)
    (hmle : mAbs ≤ pVal) (hfit : pVal + mAbs < (2 ^ 64) ^ p) :
    let w2 := if same = true then
        subInW (addInW w1 p0 q0 (q0 + p) (p0 + p) 0) t1 q0 (q0 + p) (t1 + p) 0
      else
        subInW (addInW w1 t1 q0 (q0 + p) (t1 + p) 0) p0 q0 (q0 + p) (p0 + p) 0
    w2.size = w1.size ∧
    (∀ j, (j < t1 ∨ t1 + p ≤ j) → (j < p0 ∨ p0 + p ≤ j) → limbAt w2 j = limbAt w1 j) ∧
    natOfWindow w2 p0 p = 2 * evenV ∧
    natOfWindow w2 t1 p = 2 * oddV := by
  cases same with
  | true =>
    dsimp only
    simp only [ite_true] at he ho ⊢
    obtain ⟨sa, fa, va⟩ := addInW_exact p w1 p0 q0 (q0 + p) (p0 + p) p rfl rfl (Nat.le_refl _)
      (by t4omega) (by t4omega) (by t4omega) (by rw [hp0, hq0]; exact hfit)
    rw [hp0, hq0] at va
    have hqt : natOfWindow (addInW w1 p0 q0 (q0 + p) (p0 + p) 0) q0 p = mAbs := by
      rw [← hq0]; exact natOfWindow_eq_of_agree (fun j _ _ => fa j (by t4omega))
    have htt : natOfWindow (addInW w1 p0 q0 (q0 + p) (p0 + p) 0) t1 p = pVal := by
      rw [← ht1]; exact natOfWindow_eq_of_agree (fun j _ _ => fa j (by t4omega))
    obtain ⟨sb, fb, vb⟩ := subInW_exact p (addInW w1 p0 q0 (q0 + p) (p0 + p) 0)
      t1 q0 (q0 + p) (t1 + p) p rfl rfl (Nat.le_refl _) (by rw [sa]; t4omega)
      (by rw [sa]; t4omega) (hd2.imp (by t4omega) id) (by rw [hqt, htt]; exact hmle)
    rw [hqt, htt] at vb
    refine ⟨by rw [sb, sa], fun j j1 j2 => ?_, ?_, by rw [vb, ho]⟩
    · rw [fb j j1, fa j j2]
    · rw [← he, ← va]; exact natOfWindow_eq_of_agree (fun j _ _ => fb j (by t4omega))
  | false =>
    dsimp only
    simp only [Bool.false_eq_true, ite_false] at he ho ⊢
    obtain ⟨sa, fa, va⟩ := addInW_exact p w1 t1 q0 (q0 + p) (t1 + p) p rfl rfl (Nat.le_refl _)
      (by t4omega) (by t4omega) (hd2.imp (by t4omega) id) (by rw [ht1, hq0]; exact hfit)
    rw [ht1, hq0] at va
    have hqt : natOfWindow (addInW w1 t1 q0 (q0 + p) (t1 + p) 0) q0 p = mAbs := by
      rw [← hq0]; exact natOfWindow_eq_of_agree (fun j _ _ => fa j (by t4omega))
    have hrt : natOfWindow (addInW w1 t1 q0 (q0 + p) (t1 + p) 0) p0 p = pVal := by
      rw [← hp0]; exact natOfWindow_eq_of_agree (fun j _ _ => fa j (by t4omega))
    obtain ⟨sb, fb, vb⟩ := subInW_exact p (addInW w1 t1 q0 (q0 + p) (t1 + p) 0)
      p0 q0 (q0 + p) (p0 + p) p rfl rfl (Nat.le_refl _) (by rw [sa]; t4omega)
      (by rw [sa]; t4omega) (by t4omega) (by rw [hqt, hrt]; exact hmle)
    rw [hqt, hrt] at vb
    refine ⟨by rw [sb, sa], fun j j1 j2 => ?_, by rw [vb, he], ?_⟩
    · rw [fb j j2, fa j j1]
    · rw [← ho, ← va]; exact natOfWindow_eq_of_agree (fun j _ _ => fb j (by t4omega))

private def interpEvenPm1 (w : Array UInt64) (d k l6 r t1 : Nat) (same1 : Bool) : Array UInt64 :=
  let p := 2 * k + 2
  let p0 := r
  let q0 := r + p
  let c6 := d + 6 * k
  let w := copyW w t1 p0 (p0 + p)
  let w := if same1 then
      let w := addInW w p0 q0 (q0 + p) (p0 + p) 0
      subInW w t1 q0 (q0 + p) (t1 + p) 0
    else
      let w := addInW w t1 q0 (q0 + p) (t1 + p) 0
      subInW w p0 q0 (q0 + p) (p0 + p) 0
  let w := rshInW w p0 (p0 + p) 1
  let w := subInW w p0 d (d + 2 * k) (p0 + p) 0
  let w := subInW w p0 c6 (c6 + l6) (p0 + p) 0
  let w := rshInW w t1 (t1 + p) 1
  copyW w q0 t1 (t1 + p)

private def interpEvenPm2 (w : Array UInt64) (d k l6 r t1 t2 : Nat) (same2 : Bool) : Array UInt64 :=
  let p := 2 * k + 2
  let p2 := r + 2 * p
  let q2 := r + 3 * p
  let c6 := d + 6 * k
  let w := copyW w t1 p2 (p2 + p)
  let w := if same2 then
      let w := addInW w p2 q2 (q2 + p) (p2 + p) 0
      subInW w t1 q2 (q2 + p) (t1 + p) 0
    else
      let w := addInW w t1 q2 (q2 + p) (t1 + p) 0
      subInW w p2 q2 (q2 + p) (p2 + p) 0
  let w := rshInW w p2 (p2 + p) 1
  let w := subInW w p2 d (d + 2 * k) (p2 + p) 0
  let w := lshW w t2 c6 (c6 + l6) 6 0
  let w := subInW w p2 t2 (t2 + l6 + 1) (p2 + p) 0
  let w := rshInW w p2 (p2 + p) 2
  let w := rshInW w t1 (t1 + p) 2
  copyW w q2 t1 (t1 + p)

private def interpEvenSolve (w : Array UInt64) (k r : Nat) : Array UInt64 :=
  let p := 2 * k + 2
  let p0 := r
  let p2 := r + 2 * p
  let w := subInW w p2 p0 (p0 + p) (p2 + p) 0
  let w := divExact3InW w p2 (p2 + p)
  subInW w p0 p2 (p2 + p) (p0 + p) 0

private theorem toom4InterpEven_eq_phases (w : Array UInt64) (d k l6 r t1 t2 : Nat) (same1 same2 : Bool) :
    toom4InterpEven w d k l6 r t1 t2 same1 same2 =
      interpEvenSolve (interpEvenPm2 (interpEvenPm1 w d k l6 r t1 same1) d k l6 r t1 t2 same2) k r := rfl

set_option maxHeartbeats 1500000 in
private theorem interpEvenPm1_spec (w : Array UInt64) (d k l6 r t1 : Nat) (same1 : Bool)
    (c0 c1 c2 c3 c4 c5 c6 m1Abs : Nat)
    (hl6 : l6 ≤ 2 * k) (hd : d + 6 * k + l6 ≤ t1) (ht1r : t1 + (2 * k + 2) + 1 ≤ r)
    (hw : r + 2 * (2 * k + 2) ≤ w.size)
    (hc0 : natOfWindow w d (2 * k) = c0) (hc6 : natOfWindow w (d + 6 * k) l6 = c6)
    (hp1 : natOfWindow w r (2 * k + 2) = c0 + c1 + c2 + c3 + c4 + c5 + c6)
    (hm1 : natOfWindow w (r + (2 * k + 2)) (2 * k + 2) = m1Abs)
    (hs1e : (if same1 then (c0 + c1 + c2 + c3 + c4 + c5 + c6) + m1Abs
      else (c0 + c1 + c2 + c3 + c4 + c5 + c6) - m1Abs) = 2 * (c0 + c2 + c4 + c6))
    (hs1o : (if same1 then (c0 + c1 + c2 + c3 + c4 + c5 + c6) - m1Abs
      else (c0 + c1 + c2 + c3 + c4 + c5 + c6) + m1Abs) = 2 * (c1 + c3 + c5))
    (hm1le : m1Abs ≤ c0 + c1 + c2 + c3 + c4 + c5 + c6)
    (hb1 : 256 * (c0 + c1 + c2 + c3 + c4 + c5 + c6) < (2 ^ 64) ^ (2 * k + 2)) :
    let p := 2 * k + 2
    let w' := interpEvenPm1 w d k l6 r t1 same1
    w'.size = w.size ∧
    (∀ j, (j < t1 ∨ t1 + p ≤ j) → (j < r ∨ r + 2 * p ≤ j) → limbAt w' j = limbAt w j) ∧
    natOfWindow w' r p = c2 + c4 ∧
    natOfWindow w' (r + p) p = c1 + c3 + c5 := by
  unfold interpEvenPm1
  dsimp only
  generalize hp' : 2 * k + 2 = p at *
  generalize hq0' : r + p = q0 at *
  generalize hC6' : d + 6 * k = C6 at *
  have h1 : (1 : UInt64).toNat = 1 := rfl
  obtain ⟨s1, f1, v1⟩ := copyW_spec p w t1 r q0 (by t4omega) (by t4omega) (by t4omega) (by t4omega)
  generalize copyW w t1 r q0 = w1 at s1 f1 v1 ⊢
  rw [hp1] at v1
  have h1p0 : natOfWindow w1 r p = c0 + c1 + c2 + c3 + c4 + c5 + c6 := by
    rw [← hp1]; exact natOfWindow_eq_of_agree (fun j _ _ => f1 j (by t4omega))
  have h1q0 : natOfWindow w1 q0 p = m1Abs := by
    rw [← hm1]; exact natOfWindow_eq_of_agree (fun j _ _ => f1 j (by t4omega))
  obtain ⟨s2, f2, v2e, v2o⟩ := toom4_pm_step w1 r q0 t1 p same1
    (c0 + c1 + c2 + c3 + c4 + c5 + c6) m1Abs (c0 + c2 + c4 + c6) (c1 + c3 + c5)
    hq0'.symm (by t4omega) (by t4omega) ⟨by rw [s1]; t4omega, by rw [s1]; t4omega⟩
    h1p0 h1q0 v1 hs1e hs1o hm1le (by t4omega)
  rw [hq0'] at s2 f2 v2e v2o
  generalize (if same1 = true then subInW (addInW w1 r q0 (q0 + p) q0 0) t1 q0 (q0 + p) (t1 + p) 0
    else subInW (addInW w1 t1 q0 (q0 + p) (t1 + p) 0) r q0 (q0 + p) q0 0) = w2 at s2 f2 v2e v2o ⊢
  rw [s1] at s2
  have f2' : ∀ j, (j < t1 ∨ t1 + p ≤ j) → (j < r ∨ r + 2 * p ≤ j) → limbAt w2 j = limbAt w j :=
    fun j j1 j2 => by rw [f2 j j1 (by t4omega), f1 j j1]
  obtain ⟨s3, f3, v3⟩ := rshInW_spec p w2 r q0 1 (by t4omega) (by decide) (by rw [s2]; t4omega)
  generalize rshInW w2 r q0 1 = w3 at s3 f3 v3 ⊢
  rw [s2] at s3; rw [v2e, h1] at v3
  have h3c0 : natOfWindow w3 d (2 * k) = c0 := by
    rw [← hc0]; exact natOfWindow_eq_of_agree (fun j _ _ => by rw [f3 j (by t4omega), f2' j (by t4omega) (by t4omega)])
  obtain ⟨s4, f4, v4⟩ := subInW_exact (2 * k) w3 r d (d + 2 * k) q0 p rfl (by t4omega) (by t4omega)
    (by rw [s3]; t4omega) (by rw [s3]; t4omega) (by t4omega) (by rw [h3c0, v3]; t4omega)
  generalize subInW w3 r d (d + 2 * k) q0 0 = w4 at s4 f4 v4 ⊢
  rw [s3] at s4; rw [h3c0, v3] at v4
  have h4c6 : natOfWindow w4 C6 l6 = c6 := by
    rw [← hc6]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f4 j (by t4omega), f3 j (by t4omega), f2' j (by t4omega) (by t4omega)])
  obtain ⟨s5, f5, v5⟩ := subInW_exact l6 w4 r C6 (C6 + l6) q0 p rfl (by t4omega) (by t4omega)
    (by rw [s4]; t4omega) (by rw [s4]; t4omega) (by t4omega) (by rw [h4c6, v4]; t4omega)
  generalize subInW w4 r C6 (C6 + l6) q0 0 = w5 at s5 f5 v5 ⊢
  rw [s4] at s5; rw [h4c6, v4] at v5
  have h5t1 : natOfWindow w5 t1 p = 2 * (c1 + c3 + c5) := by
    rw [← v2o]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f5 j (by t4omega), f4 j (by t4omega), f3 j (by t4omega)])
  obtain ⟨s6, f6, v6⟩ := rshInW_spec p w5 t1 (t1 + p) 1 (by t4omega) (by decide) (by rw [s5]; t4omega)
  generalize rshInW w5 t1 (t1 + p) 1 = w6 at s6 f6 v6 ⊢
  rw [s5] at s6; rw [h5t1, h1] at v6
  obtain ⟨s7, f7, v7⟩ := copyW_spec p w6 q0 t1 (t1 + p) (by t4omega) (by rw [s6]; t4omega)
    (by rw [s6]; t4omega) (by t4omega)
  generalize copyW w6 q0 t1 (t1 + p) = w7 at s7 f7 v7 ⊢
  rw [s6] at s7; rw [v6] at v7
  refine ⟨s7, ?_, ?_, by t4omega⟩
  · intro j j1 j2
    rw [f7 j (by t4omega), f6 j j1, f5 j (by t4omega), f4 j (by t4omega), f3 j (by t4omega),
      f2' j j1 j2]
  · rw [show natOfWindow w7 r p = natOfWindow w5 r p from
      natOfWindow_eq_of_agree (fun j _ _ => by rw [f7 j (by t4omega), f6 j (by t4omega)]), v5]
    t4omega

set_option maxHeartbeats 1500000 in
private theorem interpEvenPm2_spec (w7 : Array UInt64) (d k l6 r t1 t2 : Nat) (same2 : Bool)
    (c0 c1 c2 c3 c4 c5 c6 m2Abs : Nat)
    (hl6 : l6 ≤ 2 * k) (hd : d + 6 * k + l6 ≤ t1)
    (ht12 : t1 + (2 * k + 2) + 1 ≤ t2) (ht2r : t2 + (2 * k + 2) + 1 ≤ r)
    (hw : r + 4 * (2 * k + 2) ≤ w7.size)
    (hc0 : natOfWindow w7 d (2 * k) = c0) (hc6 : natOfWindow w7 (d + 6 * k) l6 = c6)
    (hp2 : natOfWindow w7 (r + 2 * (2 * k + 2)) (2 * k + 2) =
      c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5 + 64 * c6)
    (hm2 : natOfWindow w7 (r + 3 * (2 * k + 2)) (2 * k + 2) = m2Abs)
    (hs2e : (if same2 then (c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5 + 64 * c6) + m2Abs
      else (c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5 + 64 * c6) - m2Abs) =
      2 * (c0 + 4 * c2 + 16 * c4 + 64 * c6))
    (hs2o : (if same2 then (c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5 + 64 * c6) - m2Abs
      else (c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5 + 64 * c6) + m2Abs) =
      4 * (c1 + 4 * c3 + 16 * c5))
    (hm2le : m2Abs ≤ c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5 + 64 * c6)
    (hb2 : 256 * (c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5 + 64 * c6) < (2 ^ 64) ^ (2 * k + 2)) :
    let p := 2 * k + 2
    let w' := interpEvenPm2 w7 d k l6 r t1 t2 same2
    w'.size = w7.size ∧
    (∀ j, (j < t1 ∨ t1 + p ≤ j) → (j < t2 ∨ t2 + l6 < j) → (j < r + 2 * p ∨ r + 4 * p ≤ j) →
      limbAt w' j = limbAt w7 j) ∧
    natOfWindow w' (r + 2 * p) p = c2 + 4 * c4 ∧
    natOfWindow w' (r + 3 * p) p = c1 + 4 * c3 + 16 * c5 := by
  unfold interpEvenPm2
  dsimp only
  generalize hp' : 2 * k + 2 = p at *
  generalize hp2' : r + 2 * p = p2 at *
  generalize hq2' : r + 3 * p = q2 at *
  generalize hC6' : d + 6 * k = C6 at *
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have h2 : (2 : UInt64).toNat = 2 := rfl
  obtain ⟨s8, f8, v8⟩ := copyW_spec p w7 t1 p2 (p2 + p) (by t4omega) (by t4omega) (by t4omega) (by t4omega)
  generalize copyW w7 t1 p2 (p2 + p) = w8 at s8 f8 v8 ⊢
  rw [hp2] at v8
  have h8p2 : natOfWindow w8 p2 p = c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5 + 64 * c6 := by
    rw [← hp2]; exact natOfWindow_eq_of_agree (fun j _ _ => f8 j (by t4omega))
  have h8q2 : natOfWindow w8 q2 p = m2Abs := by
    rw [← hm2]; exact natOfWindow_eq_of_agree (fun j _ _ => f8 j (by t4omega))
  obtain ⟨s9, f9, v9e, v9o⟩ := toom4_pm_step w8 p2 q2 t1 p same2
    (c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5 + 64 * c6) m2Abs
    (c0 + 4 * c2 + 16 * c4 + 64 * c6) (2 * (c1 + 4 * c3 + 16 * c5))
    (by t4omega) (by t4omega) (by t4omega) ⟨by rw [s8]; t4omega, by rw [s8]; t4omega⟩
    h8p2 h8q2 v8 hs2e (by rw [hs2o]; t4omega) hm2le (by t4omega)
  generalize (if same2 = true then subInW (addInW w8 p2 q2 (q2 + p) (p2 + p) 0) t1 q2 (q2 + p) (t1 + p) 0
    else subInW (addInW w8 t1 q2 (q2 + p) (t1 + p) 0) p2 q2 (q2 + p) (p2 + p) 0) = w9 at s9 f9 v9e v9o ⊢
  rw [s8] at s9
  rw [show 2 * (2 * (c1 + 4 * c3 + 16 * c5)) = 4 * (c1 + 4 * c3 + 16 * c5) by t4omega] at v9o
  obtain ⟨s10, f10, v10⟩ := rshInW_spec p w9 p2 (p2 + p) 1 (by t4omega) (by decide) (by rw [s9]; t4omega)
  generalize rshInW w9 p2 (p2 + p) 1 = w10 at s10 f10 v10 ⊢
  rw [s9] at s10; rw [v9e, h1] at v10
  have h10c0 : natOfWindow w10 d (2 * k) = c0 := by
    rw [← hc0]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f10 j (by t4omega), f9 j (by t4omega) (by t4omega), f8 j (by t4omega)])
  obtain ⟨s11, f11, v11⟩ := subInW_exact (2 * k) w10 p2 d (d + 2 * k) (p2 + p) p rfl (by t4omega)
    (by t4omega) (by rw [s10]; t4omega) (by rw [s10]; t4omega) (by t4omega) (by rw [h10c0, v10]; t4omega)
  generalize subInW w10 p2 d (d + 2 * k) (p2 + p) 0 = w11 at s11 f11 v11 ⊢
  rw [s10] at s11; rw [h10c0, v10] at v11
  have h11c6 : natOfWindow w11 C6 l6 = c6 := by
    rw [← hc6]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f11 j (by t4omega), f10 j (by t4omega), f9 j (by t4omega) (by t4omega), f8 j (by t4omega)])
  obtain ⟨s12, f12, v12⟩ := lshW_spec l6 w11 t2 C6 (C6 + l6) 6 0 rfl (by decide) (by decide)
    (by rw [s11]; t4omega) (by rw [s11]; t4omega) (by t4omega)
  generalize lshW w11 t2 C6 (C6 + l6) 6 0 = w12 at s12 f12 v12 ⊢
  rw [s11] at s12; rw [h11c6, UInt64.toNat_zero, Nat.add_zero] at v12
  change natOfWindow w12 t2 (l6 + 1) = c6 * 64 at v12
  have h12p2 : natOfWindow w12 p2 p = 4 * c2 + 16 * c4 + 64 * c6 := by
    have : natOfWindow w12 p2 p = natOfWindow w11 p2 p :=
      natOfWindow_eq_of_agree (fun j _ _ => f12 j (by t4omega))
    rw [this, v11]; t4omega
  obtain ⟨s13, f13, v13⟩ := subInW_exact (l6 + 1) w12 p2 t2 (t2 + l6 + 1) (p2 + p) p (by t4omega)
    (by t4omega) (by t4omega) (by rw [s12]; t4omega) (by rw [s12]; t4omega) (by t4omega) (by rw [h12p2, v12]; t4omega)
  generalize subInW w12 p2 t2 (t2 + l6 + 1) (p2 + p) 0 = w13 at s13 f13 v13 ⊢
  rw [s12] at s13; rw [h12p2, v12] at v13
  obtain ⟨s14, f14, v14⟩ := rshInW_spec p w13 p2 (p2 + p) 2 (by t4omega) (by decide) (by rw [s13]; t4omega)
  generalize rshInW w13 p2 (p2 + p) 2 = w14 at s14 f14 v14 ⊢
  rw [s13] at s14; rw [v13, h2] at v14
  have h14t1 : natOfWindow w14 t1 p = 4 * (c1 + 4 * c3 + 16 * c5) := by
    rw [← v9o]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f14 j (by t4omega), f13 j (by t4omega), f12 j (by t4omega), f11 j (by t4omega), f10 j (by t4omega)])
  obtain ⟨s15, f15, v15⟩ := rshInW_spec p w14 t1 (t1 + p) 2 (by t4omega) (by decide) (by rw [s14]; t4omega)
  generalize rshInW w14 t1 (t1 + p) 2 = w15 at s15 f15 v15 ⊢
  rw [s14] at s15; rw [h14t1, h2] at v15
  obtain ⟨s16, f16, v16⟩ := copyW_spec p w15 q2 t1 (t1 + p) (by t4omega) (by rw [s15]; t4omega)
    (by rw [s15]; t4omega) (by t4omega)
  generalize copyW w15 q2 t1 (t1 + p) = w16 at s16 f16 v16 ⊢
  rw [s15] at s16; rw [v15] at v16
  refine ⟨s16, ?_, ?_, by t4omega⟩
  · intro j j1 j2 j3
    rw [f16 j (by t4omega), f15 j j1, f14 j (by t4omega), f13 j (by t4omega), f12 j j2,
      f11 j (by t4omega), f10 j (by t4omega), f9 j j1 (by t4omega), f8 j j1]
  · rw [show natOfWindow w16 p2 p = natOfWindow w14 p2 p from
      natOfWindow_eq_of_agree (fun j _ _ => by rw [f16 j (by t4omega), f15 j (by t4omega)]), v14]
    t4omega

private theorem interpEvenSolve_spec (w16 : Array UInt64) (k r : Nat) (c2 c4 : Nat)
    (hw : r + 3 * (2 * k + 2) ≤ w16.size)
    (hp0 : natOfWindow w16 r (2 * k + 2) = c2 + c4)
    (hp2 : natOfWindow w16 (r + 2 * (2 * k + 2)) (2 * k + 2) = c2 + 4 * c4) :
    let p := 2 * k + 2
    let w' := interpEvenSolve w16 k r
    w'.size = w16.size ∧
    (∀ j, (j < r ∨ r + p ≤ j) → (j < r + 2 * p ∨ r + 3 * p ≤ j) → limbAt w' j = limbAt w16 j) ∧
    natOfWindow w' r p = c2 ∧
    natOfWindow w' (r + 2 * p) p = c4 := by
  unfold interpEvenSolve
  dsimp only
  generalize hp' : 2 * k + 2 = p at *
  generalize hq0' : r + p = q0 at *
  generalize hp2' : r + 2 * p = p2 at *
  obtain ⟨s17, f17, v17⟩ := subInW_exact p w16 p2 r q0 (p2 + p) p hq0'.symm rfl (Nat.le_refl _)
    (by t4omega) (by t4omega) (by t4omega) (by rw [hp0, hp2]; t4omega)
  generalize subInW w16 p2 r q0 (p2 + p) 0 = w17 at s17 f17 v17 ⊢
  rw [hp0, hp2] at v17
  obtain ⟨s18, f18, v18⟩ := divExact3InW_spec p w17 p2 (p2 + p) rfl (by rw [s17]; t4omega) (by rw [v17]; t4omega)
  generalize divExact3InW w17 p2 (p2 + p) = w18 at s18 f18 v18 ⊢
  rw [s17] at s18; rw [v17] at v18
  have h18c4 : natOfWindow w18 p2 p = c4 := by t4omega
  have h18p0 : natOfWindow w18 r p = c2 + c4 := by
    rw [← hp0]; exact natOfWindow_eq_of_agree (fun j _ _ => by rw [f18 j (by t4omega), f17 j (by t4omega)])
  obtain ⟨s19, f19, v19⟩ := subInW_exact p w18 r p2 (p2 + p) q0 p rfl hq0'.symm (Nat.le_refl _)
    (by rw [s18]; t4omega) (by rw [s18]; t4omega) (by t4omega) (by rw [h18p0, h18c4]; t4omega)
  generalize subInW w18 r p2 (p2 + p) q0 0 = w19 at s19 f19 v19 ⊢
  rw [s18] at s19; rw [h18p0, h18c4] at v19
  refine ⟨s19, fun j j1 j2 => by rw [f19 j (by t4omega), f18 j (by t4omega), f17 j (by t4omega)], by t4omega, ?_⟩
  rw [← h18c4]; exact natOfWindow_eq_of_agree (fun j _ _ => f19 j (by t4omega))

/-- **`toom4InterpEven` solves `(c₂, D₁, c₄, U₂)`** from `p1, |m1|, p2, |m2|, rh`. -/
theorem toom4InterpEven_spec (w : Array UInt64) (d k l6 r t1 t2 : Nat) (same1 same2 : Bool)
    (c0 c1 c2 c3 c4 c5 c6 m1Abs m2Abs : Nat)
    (hl6 : l6 ≤ 2 * k) (hd : d + 6 * k + l6 ≤ t1)
    (ht12 : t1 + (2 * k + 2) + 1 ≤ t2) (ht2r : t2 + (2 * k + 2) + 1 ≤ r)
    (hw : r + 5 * (2 * k + 2) ≤ w.size)
    (hc0 : natOfWindow w d (2 * k) = c0) (hc6 : natOfWindow w (d + 6 * k) l6 = c6)
    (hp1 : natOfWindow w r (2 * k + 2) = c0 + c1 + c2 + c3 + c4 + c5 + c6)
    (hm1 : natOfWindow w (r + (2 * k + 2)) (2 * k + 2) = m1Abs)
    (hs1e : (if same1 then (c0 + c1 + c2 + c3 + c4 + c5 + c6) + m1Abs
      else (c0 + c1 + c2 + c3 + c4 + c5 + c6) - m1Abs) = 2 * (c0 + c2 + c4 + c6))
    (hs1o : (if same1 then (c0 + c1 + c2 + c3 + c4 + c5 + c6) - m1Abs
      else (c0 + c1 + c2 + c3 + c4 + c5 + c6) + m1Abs) = 2 * (c1 + c3 + c5))
    (hm1le : m1Abs ≤ c0 + c1 + c2 + c3 + c4 + c5 + c6)
    (hp2 : natOfWindow w (r + 2 * (2 * k + 2)) (2 * k + 2) =
      c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5 + 64 * c6)
    (hm2 : natOfWindow w (r + 3 * (2 * k + 2)) (2 * k + 2) = m2Abs)
    (hs2e : (if same2 then (c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5 + 64 * c6) + m2Abs
      else (c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5 + 64 * c6) - m2Abs) =
      2 * (c0 + 4 * c2 + 16 * c4 + 64 * c6))
    (hs2o : (if same2 then (c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5 + 64 * c6) - m2Abs
      else (c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5 + 64 * c6) + m2Abs) =
      4 * (c1 + 4 * c3 + 16 * c5))
    (hm2le : m2Abs ≤ c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5 + 64 * c6)
    (hbound : 256 * (c0 + c1 + c2 + c3 + c4 + c5 + c6) < (2 ^ 64) ^ (2 * k + 2) ∧
      256 * (c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5 + 64 * c6) < (2 ^ 64) ^ (2 * k + 2)) :
    let p := 2 * k + 2
    let w' := toom4InterpEven w d k l6 r t1 t2 same1 same2
    w'.size = w.size ∧
    (∀ j, j < t1 ∨ (t1 + p + 1 ≤ j ∧ j < t2) ∨ (t2 + p + 1 ≤ j ∧ j < r) ∨ r + 5 * p ≤ j →
      limbAt w' j = limbAt w j) ∧
    natOfWindow w' r p = c2 ∧
    natOfWindow w' (r + p) p = c1 + c3 + c5 ∧
    natOfWindow w' (r + 2 * p) p = c4 ∧
    natOfWindow w' (r + 3 * p) p = c1 + 4 * c3 + 16 * c5 ∧
    natOfWindow w' (r + 4 * p) p = natOfWindow w (r + 4 * p) p := by
  dsimp only
  rw [toom4InterpEven_eq_phases]
  obtain ⟨s1, f1, v1s, v1d⟩ := interpEvenPm1_spec w d k l6 r t1 same1 c0 c1 c2 c3 c4 c5 c6 m1Abs
    hl6 hd (by t4omega) (by t4omega) hc0 hc6 hp1 hm1 hs1e hs1o hm1le hbound.1
  generalize interpEvenPm1 w d k l6 r t1 same1 = w7 at s1 f1 v1s v1d ⊢
  have h7c0 : natOfWindow w7 d (2 * k) = c0 := by
    rw [← hc0]; exact natOfWindow_eq_of_agree (fun j _ _ => f1 j (by t4omega) (by t4omega))
  have h7c6 : natOfWindow w7 (d + 6 * k) l6 = c6 := by
    rw [← hc6]; exact natOfWindow_eq_of_agree (fun j _ _ => f1 j (by t4omega) (by t4omega))
  have h7p2 : natOfWindow w7 (r + 2 * (2 * k + 2)) (2 * k + 2) =
      c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5 + 64 * c6 := by
    rw [← hp2]; exact natOfWindow_eq_of_agree (fun j _ _ => f1 j (by t4omega) (by t4omega))
  have h7m2 : natOfWindow w7 (r + 3 * (2 * k + 2)) (2 * k + 2) = m2Abs := by
    rw [← hm2]; exact natOfWindow_eq_of_agree (fun j _ _ => f1 j (by t4omega) (by t4omega))
  obtain ⟨s2, f2, v2t, v2u⟩ := interpEvenPm2_spec w7 d k l6 r t1 t2 same2 c0 c1 c2 c3 c4 c5 c6 m2Abs
    hl6 hd ht12 ht2r (by rw [s1]; t4omega) h7c0 h7c6 h7p2 h7m2 hs2e hs2o hm2le hbound.2
  generalize interpEvenPm2 w7 d k l6 r t1 t2 same2 = w16 at s2 f2 v2t v2u ⊢
  rw [s1] at s2
  have h16p0 : natOfWindow w16 r (2 * k + 2) = c2 + c4 := by
    rw [← v1s]; exact natOfWindow_eq_of_agree (fun j _ _ => f2 j (by t4omega) (by t4omega) (by t4omega))
  have h16q0 : natOfWindow w16 (r + (2 * k + 2)) (2 * k + 2) = c1 + c3 + c5 := by
    rw [← v1d]; exact natOfWindow_eq_of_agree (fun j _ _ => f2 j (by t4omega) (by t4omega) (by t4omega))
  obtain ⟨s3, f3, v3c2, v3c4⟩ := interpEvenSolve_spec w16 k r c2 c4 (by rw [s2]; t4omega) h16p0 v2t
  refine ⟨by rw [s3, s2], ?_, v3c2, ?_, v3c4, ?_, ?_⟩
  · intro j hj
    rw [f3 j (by t4omega) (by t4omega), f2 j (by t4omega) (by t4omega) (by t4omega), f1 j (by t4omega) (by t4omega)]
  · rw [← h16q0]; exact natOfWindow_eq_of_agree (fun j _ _ => f3 j (by t4omega) (by t4omega))
  · rw [← v2u]; exact natOfWindow_eq_of_agree (fun j _ _ => f3 j (by t4omega) (by t4omega))
  · exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f3 j (by t4omega) (by t4omega), f2 j (by t4omega) (by t4omega) (by t4omega), f1 j (by t4omega) (by t4omega)])

end IxMP.Mpn
