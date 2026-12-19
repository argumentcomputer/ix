import IxMP.Mpn.Toom3
import IxMP.Mpn.Proof.Karatsuba
import IxMP.Mpn.Proof.WorkShift

/-!
# Toom-3 multiplies (`IxMP.Mpn.Proof.Toom3`)

`mulTW_spec`: for all thresholds `t2`, `t3`, `mulTW t2 t3 w d a b n m s` satisfies `MulPost` under
`MulPre` (the hypotheses and conclusion of `mulKW_spec`). The Toom-3 node chains `toomEval_spec`
(the evaluations at `1`, `2`, `½`), the five sub-products, `toomInterp_spec` (the interpolation,
every value a non-negative combination of the coefficients) and `toomCombine_spec`; the Karatsuba and
unbalanced branches are `mulKW`'s, with `mulTW` for the sub-products. The polynomial identities are
`toom_ident` (by `grind`).
-/

set_option autoImplicit false

namespace IxMP.Mpn

open IxMP.Spec

set_option hygiene false in
local macro "somega" : tactic =>
  `(tactic| first
    | rfl
    | assumption
    | exact Nat.le_refl _
    | exact Nat.zero_le _
    | (try clear hda; try clear hdb; try clear hj1; try clear hj2; try clear hj3; try clear hj4
       try clear hc0; try clear hc1; try clear hc2; try clear hc3; try clear hc4
       try clear hr1; try clear hr2; try clear hrh
       try clear v1; try clear v2; try clear v3; try clear v4; try clear v5
       try clear v6; try clear v7; try clear v8; try clear v9; try clear v9'
       try clear v10; try clear v11; try clear v12; try clear v12'; try clear v13
       try clear v14; try clear v15; try clear v16; try clear v17; try clear v18; try clear v19
       try clear hc4'; try clear hr2'; try clear hc0'; try clear h16c4; try clear hc0''
       try clear hrh'; try clear hc4''; try clear hs1; try clear hs2; try clear hU
       try clear hs1'; try clear hsh; try clear hV; try clear hU'; try clear hC2
       try clear hU''; try clear hC3; try clear hs1''; try clear hC2'; try clear hC3'
       try clear e; try clear e1; try clear e2; try clear e3
       try clear s1; try clear s2; try clear s3; try clear s4; try clear s5
       try clear s6; try clear s7; try clear s8; try clear s9; try clear s10
       try clear s11; try clear s12; try clear s13; try clear s14; try clear s15
       try clear s16; try clear s17; try clear s18; try clear s19
       try clear hxA0; try clear hxA1; try clear hxA2; try clear hxB0; try clear hxB1; try clear hxB2
       try clear ea1; try clear ea2; try clear eah; try clear eb1; try clear eb2; try clear ebh
       try clear ea1'; try clear ea2'; try clear eah'; try clear hA2w1; try clear hA0w5
       try clear hx2'; try clear he2v4; try clear hx1'; try clear hehv8; try clear hx2''; try clear hA2w9
       try clear hc0w2; try clear hdst2; try clear hc2s; try clear hc2hi; try clear hAB
       try clear hz0; try clear hz2; try clear hM; try clear v3a; try clear v3b
       try clear hX0; try clear hX1; try clear hX2; try clear hH; try clear hL
       try clear hc0w7; try clear hc4w7; try clear hc0w8; try clear hc4w8
       try clear hAval; try clear hBval; try clear hABlt; try clear hc2b
       try clear hbound; try clear h9; try clear hsumA; try clear hsumB
       try clear hXX; try clear hP; try clear hX; try clear i1; try clear i2; try clear i3
       try clear hA0; try clear hA1; try clear hA2; try clear hB0; try clear hB1; try clear hB2
       try clear hla; try clear hlb; try clear hpos; try clear hQ; try clear hQ1
       try clear hB3; try clear hB4; try clear hlo2; try clear hfit2; try clear hlk; try clear hK
       try clear hY; try clear hAsplit; try clear hval; try clear hmn
       try clear f1; try clear f2; try clear f3; try clear f4; try clear f5
       try clear f6; try clear f7; try clear f8; try clear f9; try clear f10
       try clear f11; try clear f12; try clear f13; try clear f14; try clear f15
       try clear f16; try clear f17; try clear f18; try clear f19
       try clear op1; try clear op2; try clear op5; try clear op6
       try clear hop1; try clear hop2; try clear hop3; try clear hop4
       try clear hw5e; try clear hw6e; try clear hw7e; try clear keep2; try clear keep24; try clear keepA
       try clear hfr; try clear hop; try clear hw1w; try clear hw2w
       try clear hs2'; try clear hsh'; try clear h1; try clear h2; try clear e1v; try clear e2v
       try clear c1; try clear cT; try clear c2; try clear c3; try clear c4; try clear hh; try clear hk
       try clear w19; try clear w18; try clear w17; try clear w16; try clear w15
       try clear w14; try clear w13; try clear w12; try clear w11; try clear w10
       try clear w9; try clear w8; try clear w7; try clear w6; try clear w5
       try clear w4; try clear w3; try clear w2; try clear w1
       omega -splitDisjunctions -splitNatSub -splitNatAbs -splitMinMax)
    | (try clear hc0; try clear hc1; try clear hc2; try clear hc3; try clear hc4
       try clear hr1; try clear hr2; try clear hrh
       try clear v1; try clear v2; try clear v3; try clear v4; try clear v5
       try clear v6; try clear v7; try clear v8; try clear v9; try clear v9'
       try clear v10; try clear v11; try clear v12; try clear v12'; try clear v13
       try clear v14; try clear v15; try clear v16; try clear v17; try clear v18; try clear v19
       try clear hc4'; try clear hr2'; try clear hc0'; try clear h16c4; try clear hc0''
       try clear hrh'; try clear hc4''; try clear hs1; try clear hs2; try clear hU
       try clear hs1'; try clear hsh; try clear hV; try clear hU'; try clear hC2
       try clear hU''; try clear hC3; try clear hs1''; try clear hC2'; try clear hC3'
       try clear e; try clear e1; try clear e2; try clear e3
       try clear s1; try clear s2; try clear s3; try clear s4; try clear s5
       try clear s6; try clear s7; try clear s8; try clear s9; try clear s10
       try clear s11; try clear s12; try clear s13; try clear s14; try clear s15
       try clear s16; try clear s17; try clear s18; try clear s19
       try clear hxA0; try clear hxA1; try clear hxA2; try clear hxB0; try clear hxB1; try clear hxB2
       try clear ea1; try clear ea2; try clear eah; try clear eb1; try clear eb2; try clear ebh
       try clear ea1'; try clear ea2'; try clear eah'; try clear hA2w1; try clear hA0w5
       try clear hx2'; try clear he2v4; try clear hx1'; try clear hehv8; try clear hA2w9
       try clear hc0w2; try clear hdst2; try clear hc2s; try clear hc2hi; try clear hAB
       try clear hz0; try clear hz2; try clear hM; try clear v3a; try clear v3b
       try clear hX0; try clear hX1; try clear hX2; try clear hH; try clear hL
       try clear hc0w7; try clear hc4w7; try clear hc0w8; try clear hc4w8
       try clear hAval; try clear hBval; try clear hABlt; try clear hc2b
       try clear hbound; try clear h9; try clear hsumA; try clear hsumB
       try clear hXX; try clear hP; try clear hX; try clear i1; try clear i2; try clear i3
       try clear hA0; try clear hA1; try clear hA2; try clear hB0; try clear hB1; try clear hB2
       try clear hla; try clear hlb; try clear hpos; try clear hQ; try clear hQ1
       try clear hB3; try clear hB4; try clear hlo2; try clear hfit2; try clear hlk; try clear hK
       try clear hY; try clear hAsplit; try clear hval; try clear hmn
       try clear f1; try clear f2; try clear f3; try clear f4; try clear f5
       try clear f6; try clear f7; try clear f8; try clear f9; try clear f10
       try clear f11; try clear f12; try clear f13; try clear f14; try clear f15
       try clear f16; try clear f17; try clear f18; try clear f19
       try clear w1; try clear w2; try clear w3; try clear w4; try clear w5
       try clear w6; try clear w7; try clear w8; try clear w9; try clear w10
       try clear w11; try clear w12; try clear w13; try clear w14; try clear w15
       try clear w16; try clear w17; try clear w18; try clear w19
       try clear op1; try clear op2; try clear op5; try clear op6
       try clear hop1; try clear hop2; try clear hop3; try clear hop4
       try clear hw5e; try clear hw6e; try clear hw7e; try clear keep2; try clear keep24; try clear keepA
       try clear hfr; try clear hop; try clear hw1w; try clear hw2w
       try clear hs2'; try clear hsh'; try clear hx2''
       try clear c1; try clear cT; try clear c2; try clear c3; try clear c4
       try clear hh; try clear h1; try clear h2; try clear e1v; try clear e2v
       try clear w19; try clear w18; try clear w17; try clear w16; try clear w15
       first | omega -splitDisjunctions -splitNatSub | omega -splitDisjunctions | omega)
    | (try clear f1; try clear f2; try clear f3; try clear f4; try clear f5
       try clear f6; try clear f7; try clear f8; try clear f9; try clear f10
       try clear f11; try clear f12; try clear f13; try clear f14; try clear f15
       try clear f16; try clear f17; try clear f18; try clear f19
       try clear s1; try clear s2; try clear s3; try clear s4; try clear s5
       try clear s6; try clear s7; try clear s8; try clear s9; try clear s10
       try clear s11; try clear s12; try clear s13; try clear s14; try clear s15
       try clear s16; try clear s17; try clear s18; try clear s19
       try clear op1; try clear op2; try clear op5; try clear op6
       try clear hop1; try clear hop2; try clear hop3; try clear hop4
       try clear hw5e; try clear hw6e; try clear hw7e; try clear keep2; try clear keep24; try clear keepA
       try clear hfr; try clear hop; try clear hw1w; try clear hw2w
       try clear c1; try clear cT; try clear c2; try clear c3; try clear c4
       try clear h1; try clear h2; try clear e1v; try clear e2v
       try clear hxA0; try clear hxA1; try clear hxA2; try clear hxB0; try clear hxB1; try clear hxB2
       try clear ea1; try clear ea2; try clear eah; try clear eb1; try clear eb2; try clear ebh
       try clear ea1'; try clear ea2'; try clear eah'; try clear hA2w1; try clear hA0w5
       try clear hx2'; try clear he2v4; try clear hx1'; try clear hehv8; try clear hx2''; try clear hA2w9
       first | omega -splitDisjunctions -splitNatSub | omega -splitDisjunctions | omega)
    | omega)

/-! ## Exact in-place addition and subtraction, in one statement -/

/-- `addInW` when the sum fits the window: size, frame and value. -/
theorem addInW_exact (n : Nat) (w : Array UInt64) (d b e f m : Nat) (he : e = b + n)
    (hf : f = d + m) (hnm : n ≤ m) (hfw : f ≤ w.size) (hew : e ≤ w.size) (hdb : d ≤ b ∨ e ≤ d)
    (hlt : natOfWindow w d m + natOfWindow w b n < (2 ^ 64) ^ m) :
    (addInW w d b e f 0).size = w.size ∧
    (∀ j, j < d ∨ d + m ≤ j → limbAt (addInW w d b e f 0) j = limbAt w j) ∧
    natOfWindow (addInW w d b e f 0) d m = natOfWindow w d m + natOfWindow w b n := by
  obtain ⟨s1, f1, _⟩ := addInW_spec n w d b e f m 0 he hf hnm (by decide) hfw hew hdb
  have v1 := natOfWindow_addInW n w d b e f m 0 he hf hnm (by decide) hfw hew hdb
    (by rw [UInt64.toNat_zero, Nat.add_zero]; exact hlt)
  rw [UInt64.toNat_zero, Nat.add_zero] at v1
  exact ⟨s1, f1, v1⟩

/-- `subInW` when the subtrahend is at most the window: size, frame and value. -/
theorem subInW_exact (n : Nat) (w : Array UInt64) (d b e f m : Nat) (he : e = b + n)
    (hf : f = d + m) (hnm : n ≤ m) (hfw : f ≤ w.size) (hew : e ≤ w.size) (hdb : d ≤ b ∨ e ≤ d)
    (hle : natOfWindow w b n ≤ natOfWindow w d m) :
    (subInW w d b e f 0).size = w.size ∧
    (∀ j, j < d ∨ d + m ≤ j → limbAt (subInW w d b e f 0) j = limbAt w j) ∧
    natOfWindow (subInW w d b e f 0) d m = natOfWindow w d m - natOfWindow w b n := by
  obtain ⟨s1, f1, _⟩ := subInW_spec n w d b e f m 0 he hf hnm (by decide) hfw hew hdb
  have v1 := natOfWindow_subInW n w d b e f m 0 he hf hnm (by decide) hfw hew hdb
    (by rw [UInt64.toNat_zero, Nat.add_zero]; exact hle)
  rw [UInt64.toNat_zero, Nat.sub_zero] at v1
  exact ⟨s1, f1, v1⟩

/-- `lshW` by `s` bits with no carry in: size, frame and value. -/
theorem lshW_exact (n : Nat) (w : Array UInt64) (d a e : Nat) (s : UInt64) (he : e = a + n)
    (hs : s.toNat < 64) (hd : d + n < w.size) (hew : e ≤ w.size) (hda : d ≤ a ∨ e ≤ d) :
    (lshW w d a e s 0).size = w.size ∧
    (∀ j, j < d ∨ d + n < j → limbAt (lshW w d a e s 0) j = limbAt w j) ∧
    natOfWindow (lshW w d a e s 0) d (n + 1) = natOfWindow w a n * 2 ^ s.toNat := by
  obtain ⟨s1, f1, v1⟩ := lshW_spec n w d a e s 0 he hs (by rw [UInt64.toNat_zero]; exact Nat.two_pow_pos _)
    hd hew hda
  rw [UInt64.toNat_zero, Nat.add_zero] at v1
  exact ⟨s1, f1, v1⟩

/-! ## The polynomial identities -/

/-- **The values of the product polynomial at `1`, `2`, `½` (scaled) and at `X`.** -/
theorem toom_ident (a0 a1 a2 b0 b1 b2 X : Nat) :
    (a0 + a1 + a2) * (b0 + b1 + b2) =
      a0 * b0 + (a0 * b1 + a1 * b0) + (a0 * b2 + a1 * b1 + a2 * b0) + (a1 * b2 + a2 * b1) + a2 * b2 ∧
    (a0 + 2 * a1 + 4 * a2) * (b0 + 2 * b1 + 4 * b2) =
      a0 * b0 + 2 * (a0 * b1 + a1 * b0) + 4 * (a0 * b2 + a1 * b1 + a2 * b0) +
        8 * (a1 * b2 + a2 * b1) + 16 * (a2 * b2) ∧
    (4 * a0 + 2 * a1 + a2) * (4 * b0 + 2 * b1 + b2) =
      16 * (a0 * b0) + 8 * (a0 * b1 + a1 * b0) + 4 * (a0 * b2 + a1 * b1 + a2 * b0) +
        2 * (a1 * b2 + a2 * b1) + a2 * b2 ∧
    (a0 + X * a1 + X * X * a2) * (b0 + X * b1 + X * X * b2) =
      a0 * b0 + X * (a0 * b1 + a1 * b0) + X * X * (a0 * b2 + a1 * b1 + a2 * b0) +
        X * X * X * (a1 * b2 + a2 * b1) + X * X * X * X * (a2 * b2) := by
  have hgen (x0 x1 x2 y0 y1 y2 t : Nat) :
      (x0 + t * x1 + t * t * x2) * (y0 + t * y1 + t * t * y2) =
        x0 * y0 + t * (x0 * y1 + x1 * y0) + t * t * (x0 * y2 + x1 * y1 + x2 * y0) +
          t * t * t * (x1 * y2 + x2 * y1) + t * t * t * t * (x2 * y2) := by
    simp only [Nat.add_mul, Nat.mul_add]
    have t1 : x0 * (t * y1) = t * (x0 * y1) := by ac_rfl
    have t2 : x0 * (t * t * y2) = t * t * (x0 * y2) := by ac_rfl
    have t3 : t * x1 * y0 = t * (x1 * y0) := by ac_rfl
    have t4 : t * x1 * (t * y1) = t * t * (x1 * y1) := by ac_rfl
    have t5 : t * x1 * (t * t * y2) = t * t * t * (x1 * y2) := by ac_rfl
    have t6 : t * t * x2 * y0 = t * t * (x2 * y0) := by ac_rfl
    have t7 : t * t * x2 * (t * y1) = t * t * t * (x2 * y1) := by ac_rfl
    have t8 : t * t * x2 * (t * t * y2) = t * t * t * t * (x2 * y2) := by ac_rfl
    rw [t1, t2, t3, t4, t5, t6, t7, t8]; somega
  refine ⟨?_, ?_, ?_, hgen a0 a1 a2 b0 b1 b2 X⟩
  · simpa only [Nat.one_mul] using hgen a0 a1 a2 b0 b1 b2 1
  · exact hgen a0 a1 a2 b0 b1 b2 2
  · have hr := hgen a2 a1 a0 b2 b1 b0 2
    have e1 : 4 * a0 + 2 * a1 + a2 = a2 + 2 * a1 + 2 * 2 * a0 := by somega
    have e2 : 4 * b0 + 2 * b1 + b2 = b2 + 2 * b1 + 2 * 2 * b0 := by somega
    rw [e1, e2, hr]; somega

/-! ## The evaluations -/

/-- **`toomEval` evaluates one operand at `1`, `2` and `½` (scaled by 4)**: with `x₀ = w[a, k)`,
`x₁ = w[a + k, k)`, `x₂ = w[a + 2k, l)` (`l ≤ k`) below the slots, it leaves `x₀ + x₁ + x₂` in
`w[e1, k + 1)`, `x₀ + 2x₁ + 4x₂` in `w[e1 + 2(k + 1), k + 1)` and `4x₀ + 2x₁ + x₂` in
`w[e1 + 4(k + 1), k + 1)`, writing only those three slots and the temporary `w[t, k + 1)`. -/
theorem toomEval_spec (w : Array UInt64) (a k l e1 t : Nat) (hl : l ≤ k)
    (ha : a + 2 * k + l ≤ e1) (ht : e1 + 5 * (k + 1) ≤ t) (hw : t + (k + 1) ≤ w.size) :
    (toomEval w a k l e1 (e1 + 2 * (k + 1)) (e1 + 4 * (k + 1)) t).size = w.size ∧
    (∀ j, (j < e1 ∨ e1 + (k + 1) ≤ j) → (j < e1 + 2 * (k + 1) ∨ e1 + 3 * (k + 1) ≤ j) →
      (j < e1 + 4 * (k + 1) ∨ e1 + 5 * (k + 1) ≤ j) → (j < t ∨ t + (k + 1) ≤ j) →
      limbAt (toomEval w a k l e1 (e1 + 2 * (k + 1)) (e1 + 4 * (k + 1)) t) j = limbAt w j) ∧
    natOfWindow (toomEval w a k l e1 (e1 + 2 * (k + 1)) (e1 + 4 * (k + 1)) t) e1 (k + 1) =
      natOfWindow w a k + natOfWindow w (a + k) k + natOfWindow w (a + 2 * k) l ∧
    natOfWindow (toomEval w a k l e1 (e1 + 2 * (k + 1)) (e1 + 4 * (k + 1)) t) (e1 + 2 * (k + 1))
        (k + 1) =
      natOfWindow w a k + 2 * natOfWindow w (a + k) k + 4 * natOfWindow w (a + 2 * k) l ∧
    natOfWindow (toomEval w a k l e1 (e1 + 2 * (k + 1)) (e1 + 4 * (k + 1)) t) (e1 + 4 * (k + 1))
        (k + 1) =
      4 * natOfWindow w a k + 2 * natOfWindow w (a + k) k + natOfWindow w (a + 2 * k) l := by
  unfold toomEval
  dsimp only
  generalize hE2 : e1 + 2 * (k + 1) = e2
  generalize hEh : e1 + 4 * (k + 1) = eh
  have hX0 := natOfWindow_lt w a k
  have hX1 := natOfWindow_lt w (a + k) k
  have hX2 := natOfWindow_lt w (a + 2 * k) l
  have hlk : (2 ^ 64) ^ l ≤ (2 ^ 64) ^ k := Nat.pow_le_pow_right (Nat.two_pow_pos 64) hl
  have hK : (2 ^ 64) ^ (k + 1) = (2 ^ 64) ^ k * 2 ^ 64 := Nat.pow_succ (2 ^ 64) k
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have h2 : (2 : UInt64).toNat = 2 := rfl
  -- 1: e1 := x₀ + x₁
  obtain ⟨s1, f1, _, v1⟩ := addW_spec k w e1 a (a + k) (a + k) 0 rfl (by decide) (by somega)
    (by somega) (by somega) (by somega) (by somega)
  generalize addW w e1 a (a + k) (a + k) 0 = w1 at s1 f1 v1 ⊢
  have op1 : ∀ off len, off + len ≤ e1 → natOfWindow w1 off len = natOfWindow w off len :=
    fun off len h => natOfWindow_eq_of_agree (fun j _ _ => f1 j (by somega))
  rw [UInt64.toNat_zero, Nat.add_zero, Nat.mul_comm] at v1
  rw [← natOfWindow_succ_high] at v1
  -- 2: e1 += x₂
  have hA2w1 := op1 (a + 2 * k) l (by somega)
  obtain ⟨s2, f2, v2⟩ := addInW_exact l w1 e1 (a + 2 * k) (a + 2 * k + l) (e1 + k + 1) (k + 1)
    rfl (by somega) (by somega) (by rw [s1]; somega) (by rw [s1]; somega) (by somega)
    (by rw [v1, hA2w1]; somega)
  generalize addInW w1 e1 (a + 2 * k) (a + 2 * k + l) (e1 + k + 1) 0 = w2 at s2 f2 v2 ⊢
  rw [s1] at s2
  rw [v1, hA2w1] at v2
  have op2 : ∀ off len, off + len ≤ e1 → natOfWindow w2 off len = natOfWindow w off len :=
    fun off len h => by
      rw [← op1 off len h]; exact natOfWindow_eq_of_agree (fun j _ _ => f2 j (by somega))
  -- 3: e2 := 2 x₁
  obtain ⟨s3, f3, v3⟩ := lshW_exact k w2 e2 (a + k) (a + 2 * k) 1 (by somega) (by decide)
    (by rw [s2]; somega) (by rw [s2]; somega) (by somega)
  generalize lshW w2 e2 (a + k) (a + 2 * k) 1 0 = w3 at s3 f3 v3 ⊢
  rw [s2] at s3
  rw [op2 (a + k) k (by somega), h1] at v3
  -- 4: t := 4 x₂
  obtain ⟨s4, f4, v4⟩ := lshW_exact l w3 t (a + 2 * k) (a + 2 * k + l) 2 rfl (by decide)
    (by rw [s3]; somega) (by rw [s3]; somega) (by somega)
  generalize lshW w3 t (a + 2 * k) (a + 2 * k + l) 2 0 = w4 at s4 f4 v4 ⊢
  rw [s3] at s4
  have hx2' : natOfWindow w3 (a + 2 * k) l = natOfWindow w (a + 2 * k) l := by
    rw [← op2 (a + 2 * k) l (by somega)]
    exact natOfWindow_eq_of_agree (fun j _ _ => f3 j (by somega))
  rw [hx2', h2] at v4
  -- 5: e2 += 4 x₂
  have he2v4 : natOfWindow w4 e2 (k + 1) = natOfWindow w (a + k) k * 2 ^ 1 := by
    rw [← v3]; exact natOfWindow_eq_of_agree (fun j _ _ => f4 j (by somega))
  obtain ⟨s5, f5, v5⟩ := addInW_exact (l + 1) w4 e2 t (t + l + 1) (e2 + k + 1) (k + 1)
    (by somega) (by somega) (by somega) (by rw [s4]; somega) (by rw [s4]; somega)
    (by somega) (by rw [he2v4, v4]; somega)
  generalize addInW w4 e2 t (t + l + 1) (e2 + k + 1) 0 = w5 at s5 f5 v5 ⊢
  rw [s4] at s5
  rw [he2v4, v4] at v5
  have op5 : ∀ off len, off + len ≤ e1 → natOfWindow w5 off len = natOfWindow w off len :=
    fun off len h => by
      rw [← op2 off len h]
      exact natOfWindow_eq_of_agree (fun j _ _ => by
        rw [f5 j (by somega), f4 j (by somega), f3 j (by somega)])
  -- 6: e2 += x₀
  have hA0w5 := op5 a k (by somega)
  obtain ⟨s6, f6, v6⟩ := addInW_exact k w5 e2 a (a + k) (e2 + k + 1) (k + 1) rfl (by somega)
    (by somega) (by rw [s5]; somega) (by rw [s5]; somega) (by somega)
    (by rw [v5, hA0w5]; somega)
  generalize addInW w5 e2 a (a + k) (e2 + k + 1) 0 = w6 at s6 f6 v6 ⊢
  rw [s5] at s6
  rw [v5, hA0w5] at v6
  have op6 : ∀ off len, off + len ≤ e1 → natOfWindow w6 off len = natOfWindow w off len :=
    fun off len h => by
      rw [← op5 off len h]; exact natOfWindow_eq_of_agree (fun j _ _ => f6 j (by somega))
  -- 7: eh := 4 x₀
  obtain ⟨s7, f7, v7⟩ := lshW_exact k w6 eh a (a + k) 2 rfl (by decide)
    (by rw [s6]; somega) (by rw [s6]; somega) (by somega)
  generalize lshW w6 eh a (a + k) 2 0 = w7 at s7 f7 v7 ⊢
  rw [s6] at s7
  rw [op6 a k (by somega), h2] at v7
  -- 8: t := 2 x₁
  obtain ⟨s8, f8, v8⟩ := lshW_exact k w7 t (a + k) (a + 2 * k) 1 (by somega) (by decide)
    (by rw [s7]; somega) (by rw [s7]; somega)
    (by somega)
  generalize lshW w7 t (a + k) (a + 2 * k) 1 0 = w8 at s8 f8 v8 ⊢
  rw [s7] at s8
  have hx1' : natOfWindow w7 (a + k) k = natOfWindow w (a + k) k := by
    rw [← op6 (a + k) k (by somega)]
    exact natOfWindow_eq_of_agree (fun j _ _ => f7 j (by somega))
  rw [hx1', h1] at v8
  -- 9: eh += 2 x₁
  have hehv8 : natOfWindow w8 eh (k + 1) = natOfWindow w a k * 2 ^ 2 := by
    rw [← v7]; exact natOfWindow_eq_of_agree (fun j _ _ => f8 j (by somega))
  obtain ⟨s9, f9, v9⟩ := addInW_exact (k + 1) w8 eh t (t + k + 1) (eh + k + 1) (k + 1)
    (by somega) (by somega) (by somega) (by rw [s8]; somega)
    (by rw [s8]; somega) (by somega) (by rw [hehv8, v8]; somega)
  generalize addInW w8 eh t (t + k + 1) (eh + k + 1) 0 = w9 at s9 f9 v9 ⊢
  rw [s8] at s9
  rw [hehv8, v8] at v9
  -- 10: eh += x₂
  have hx2'' : natOfWindow w9 (a + 2 * k) l = natOfWindow w (a + 2 * k) l := by
    rw [← op6 (a + 2 * k) l (by somega)]
    exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f9 j (by somega), f8 j (by somega), f7 j (by somega)])
  obtain ⟨s10, f10, v10⟩ := addInW_exact l w9 eh (a + 2 * k) (a + 2 * k + l) (eh + k + 1) (k + 1)
    rfl (by somega) (by somega) (by rw [s9]; somega)
    (by rw [s9]; somega) (by somega) (by rw [v9, hx2'']; somega)
  generalize addInW w9 eh (a + 2 * k) (a + 2 * k + l) (eh + k + 1) 0 = r at s10 f10 v10 ⊢
  rw [v9, hx2''] at v10
  refine ⟨by rw [s10, s9], ?_, ?_, ?_, ?_⟩
  · intro j hj1 hj2 hj3 hj4
    have gj1 : j < e1 ∨ e1 + (k + 1) ≤ j := hj1
    have gj1' : j < e1 ∨ e1 + k < j := by clear hj2 hj3 hj4; somega
    have gj2 : j < e2 ∨ e2 + (k + 1) ≤ j := by clear hj1 hj3 hj4; somega
    have gj2' : j < e2 ∨ e2 + k < j := by clear hj1 hj3 hj4; somega
    have gj3 : j < eh ∨ eh + (k + 1) ≤ j := by clear hj1 hj2 hj4; somega
    have gj3' : j < eh ∨ eh + k < j := by clear hj1 hj2 hj4; somega
    have gj4 : j < t ∨ t + l < j := by clear hj1 hj2 hj3; somega
    have gj4' : j < t ∨ t + k < j := by clear hj1 hj2 hj3; somega
    rw [f10 j gj3, f9 j gj3, f8 j gj4', f7 j gj3', f6 j gj2,
      f5 j gj2, f4 j gj4, f3 j gj2', f2 j gj1, f1 j gj1']
  · have e1v : natOfWindow r e1 (k + 1) = natOfWindow w2 e1 (k + 1) :=
      natOfWindow_eq_of_agree (fun j _ _ => by
        rw [f10 j (by somega), f9 j (by somega), f8 j (by somega), f7 j (by somega), f6 j (by somega),
          f5 j (by somega), f4 j (by somega), f3 j (by somega)])
    rw [e1v, v2]
  · have e2v : natOfWindow r e2 (k + 1) = natOfWindow w6 e2 (k + 1) :=
      natOfWindow_eq_of_agree (fun j _ _ => by
        rw [f10 j (by somega), f9 j (by somega), f8 j (by somega), f7 j (by somega)])
    rw [e2v, v6]
    somega
  · rw [v10]
    somega

/-! ## The interpolation -/

set_option maxHeartbeats 1000000 in
/-- **`toomInterp` interpolates**: with `c₀` in `w[d, 2k)`, `c₄` in `w[d + 4k, l4)` and `r₁, r₂, rₕ` (the
values at `1`, `2`, `½` scaled) in `w[r, p)`, `w[r + p, p)`, `w[r + 2p, p)` (`p = 2k + 2`), it leaves `c₁`
in `w[r, p)`, `c₃` in `w[r + p, p)` and `c₂` in `w[t1 + p + 1, p)`, writing only `w[t1, t1 + 2p + 2)` and
`w[r, r + 3p)`. Every intermediate value is a non-negative combination of the `cᵢ`, so every in-place
subtraction is exact. -/
private theorem toomInterpStrip_spec (w : Array UInt64) (d k l4 r t1 : Nat) (c0 c1 c2 c3 c4 : Nat)
    (hl4 : l4 ≤ 2 * k) (hd : d + 4 * k + l4 ≤ t1)
    (ht : t1 + (2 * k + 2) ≤ r) (hw : r + 3 * (2 * k + 2) ≤ w.size)
    (hc0 : natOfWindow w d (2 * k) = c0) (hc4 : natOfWindow w (d + 4 * k) l4 = c4)
    (hr1 : natOfWindow w r (2 * k + 2) = c0 + c1 + c2 + c3 + c4)
    (hr2 : natOfWindow w (r + (2 * k + 2)) (2 * k + 2) = c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4)
    (hrh : natOfWindow w (r + 2 * (2 * k + 2)) (2 * k + 2) =
      16 * c0 + 8 * c1 + 4 * c2 + 2 * c3 + c4) :
    (toomInterpStrip w d k l4 r t1).size = w.size ∧
    (∀ j, (j < t1 ∨ t1 + (2 * k + 2) ≤ j) → (j < r ∨ r + 3 * (2 * k + 2) ≤ j) →
      limbAt (toomInterpStrip w d k l4 r t1) j = limbAt w j) ∧
    natOfWindow (toomInterpStrip w d k l4 r t1) r (2 * k + 2) = c1 + c2 + c3 ∧
    natOfWindow (toomInterpStrip w d k l4 r t1) (r + (2 * k + 2)) (2 * k + 2) =
      2 * c1 + 4 * c2 + 8 * c3 ∧
    natOfWindow (toomInterpStrip w d k l4 r t1) (r + 2 * (2 * k + 2)) (2 * k + 2) =
      8 * c1 + 4 * c2 + 2 * c3 := by
  unfold toomInterpStrip
  dsimp only
  generalize hp : 2 * k + 2 = p at *
  generalize hR2 : r + p = R2 at *
  generalize hRH : r + 2 * p = RH at *
  generalize hC4 : d + 4 * k = C4 at *
  have h4 : (4 : UInt64).toNat = 4 := rfl
  obtain ⟨s1, f1, v1⟩ := subInW_exact (2 * k) w r d (d + 2 * k) R2 p rfl (by somega) (by somega)
    (by somega) (by somega) (by somega) (by rw [hc0, hr1]; somega)
  generalize subInW w r d (d + 2 * k) R2 0 = w1 at s1 f1 v1 ⊢
  rw [hc0, hr1] at v1
  have hc4' : natOfWindow w1 C4 l4 = c4 := by
    rw [← hc4]; exact natOfWindow_eq_of_agree (fun j _ _ => f1 j (by somega))
  obtain ⟨s2, f2, v2⟩ := subInW_exact l4 w1 r C4 (C4 + l4) R2 p rfl (by somega) (by somega)
    (by rw [s1]; somega) (by rw [s1]; somega) (by somega) (by rw [hc4', v1]; somega)
  generalize subInW w1 r C4 (C4 + l4) R2 0 = w2 at s2 f2 v2 ⊢
  rw [s1] at s2; rw [hc4', v1] at v2
  have keep2 : ∀ off len, (off + len ≤ t1 ∨ r + p ≤ off) →
      natOfWindow w2 off len = natOfWindow w off len := fun off len h =>
    natOfWindow_eq_of_agree (fun j _ _ => by rw [f2 j (by somega), f1 j (by somega)])
  obtain ⟨s3, f3, v3⟩ := lshW_exact l4 w2 t1 C4 (C4 + l4) 4 rfl (by decide)
    (by rw [s2]; somega) (by rw [s2]; somega) (by somega)
  generalize lshW w2 t1 C4 (C4 + l4) 4 0 = w3 at s3 f3 v3 ⊢
  rw [s2] at s3; rw [keep2 C4 l4 (by somega), hc4, h4] at v3
  have hr2' : natOfWindow w3 R2 p = c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 := by
    rw [← hr2, ← keep2 R2 p (by somega)]
    exact natOfWindow_eq_of_agree (fun j _ _ => f3 j (by somega))
  have hc0' : natOfWindow w3 d (2 * k) = c0 := by
    rw [← hc0, ← keep2 d (2 * k) (by somega)]
    exact natOfWindow_eq_of_agree (fun j _ _ => f3 j (by somega))
  obtain ⟨s4, f4, v4⟩ := subInW_exact (2 * k) w3 R2 d (d + 2 * k) (R2 + p) p rfl rfl (by somega)
    (by rw [s3]; somega) (by rw [s3]; somega) (by somega) (by rw [hc0', hr2']; somega)
  generalize subInW w3 R2 d (d + 2 * k) (R2 + p) 0 = w4 at s4 f4 v4 ⊢
  rw [s3] at s4; rw [hc0', hr2'] at v4
  have h16c4 : natOfWindow w4 t1 (l4 + 1) = c4 * 2 ^ 4 := by
    rw [← v3]; exact natOfWindow_eq_of_agree (fun j _ _ => f4 j (by somega))
  obtain ⟨s5, f5, v5⟩ := subInW_exact (l4 + 1) w4 R2 t1 (t1 + l4 + 1) (R2 + p) p (by somega) rfl
    (by somega) (by rw [s4]; somega) (by rw [s4]; somega) (by somega) (by rw [h16c4, v4]; somega)
  generalize subInW w4 R2 t1 (t1 + l4 + 1) (R2 + p) 0 = w5 at s5 f5 v5 ⊢
  rw [s4] at s5; rw [h16c4, v4] at v5
  have hc0'' : natOfWindow w5 d (2 * k) = c0 := by
    rw [← hc0']
    exact natOfWindow_eq_of_agree (fun j _ _ => by rw [f5 j (by somega), f4 j (by somega)])
  obtain ⟨s6, f6, v6⟩ := lshW_exact (2 * k) w5 t1 d (d + 2 * k) 4 rfl (by decide)
    (by rw [s5]; somega) (by rw [s5]; somega) (by somega)
  generalize lshW w5 t1 d (d + 2 * k) 4 0 = w6 at s6 f6 v6 ⊢
  rw [s5] at s6; rw [hc0'', h4] at v6
  have hrh' : natOfWindow w6 RH p = 16 * c0 + 8 * c1 + 4 * c2 + 2 * c3 + c4 := by
    rw [← hrh, ← keep2 RH p (by somega)]
    exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f6 j (by somega), f5 j (by somega), f4 j (by somega), f3 j (by somega)])
  obtain ⟨s7, f7, v7⟩ := subInW_exact (2 * k + 1) w6 RH t1 (t1 + 2 * k + 1) (RH + p) p (by somega) rfl
    (by somega) (by rw [s6]; somega) (by rw [s6]; somega) (by somega) (by rw [v6, hrh']; somega)
  generalize subInW w6 RH t1 (t1 + 2 * k + 1) (RH + p) 0 = w7 at s7 f7 v7 ⊢
  rw [s6] at s7; rw [v6, hrh'] at v7
  have hc4'' : natOfWindow w7 C4 l4 = c4 := by
    rw [← hc4, ← keep2 C4 l4 (by somega)]
    exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f7 j (by somega), f6 j (by somega), f5 j (by somega), f4 j (by somega), f3 j (by somega)])
  obtain ⟨s8, f8, v8⟩ := subInW_exact l4 w7 RH C4 (C4 + l4) (RH + p) p rfl rfl (by somega)
    (by rw [s7]; somega) (by rw [s7]; somega) (by somega) (by rw [hc4'', v7]; somega)
  generalize subInW w7 RH C4 (C4 + l4) (RH + p) 0 = w8 at s8 f8 v8 ⊢
  rw [s7] at s8; rw [hc4'', v7] at v8
  refine ⟨s8, ?_, ?_, ?_, by rw [v8]; somega⟩
  · intro j hj1 hj2
    rw [f8 j (by somega), f7 j (by somega), f6 j (by somega), f5 j (by somega), f4 j (by somega),
      f3 j (by somega), f2 j (by somega), f1 j (by somega)]
  · have e : natOfWindow w8 r p = natOfWindow w2 r p := natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f8 j (by somega), f7 j (by somega), f6 j (by somega), f5 j (by somega), f4 j (by somega),
        f3 j (by somega)])
    rw [e, v2]; somega
  · have e : natOfWindow w8 R2 p = natOfWindow w5 R2 p := natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f8 j (by somega), f7 j (by somega), f6 j (by somega)])
    rw [e, v5]; somega

private theorem toomInterpSolve_spec (w : Array UInt64) (k r t1 : Nat) (c1 c2 c3 : Nat)
    (ht : t1 + 2 * (2 * k + 2) + 2 ≤ r) (hw : r + 3 * (2 * k + 2) ≤ w.size)
    (hs1 : natOfWindow w r (2 * k + 2) = c1 + c2 + c3)
    (hs2 : natOfWindow w (r + (2 * k + 2)) (2 * k + 2) = 2 * c1 + 4 * c2 + 8 * c3)
    (hsh : natOfWindow w (r + 2 * (2 * k + 2)) (2 * k + 2) = 8 * c1 + 4 * c2 + 2 * c3)
    (hbound : 8 * (c1 + c2 + c3) < (2 ^ 64) ^ (2 * k + 2)) :
    (toomInterpSolve w k r t1 (t1 + (2 * k + 2) + 1)).size = w.size ∧
    (∀ j, (j < t1 ∨ t1 + 2 * (2 * k + 2) + 2 ≤ j) → (j < r ∨ r + 3 * (2 * k + 2) ≤ j) →
      limbAt (toomInterpSolve w k r t1 (t1 + (2 * k + 2) + 1)) j = limbAt w j) ∧
    natOfWindow (toomInterpSolve w k r t1 (t1 + (2 * k + 2) + 1)) r (2 * k + 2) = c1 ∧
    natOfWindow (toomInterpSolve w k r t1 (t1 + (2 * k + 2) + 1)) (r + (2 * k + 2)) (2 * k + 2) = c3 ∧
    natOfWindow (toomInterpSolve w k r t1 (t1 + (2 * k + 2) + 1)) (t1 + (2 * k + 2) + 1)
      (2 * k + 2) = c2 := by
  unfold toomInterpSolve
  dsimp only
  generalize hp : 2 * k + 2 = p at *
  generalize hR2 : r + p = R2 at *
  generalize hRH : r + 2 * p = RH at *
  generalize hT2 : t1 + p + 1 = T2 at *
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have h3 : (3 : UInt64).toNat = 3 := rfl
  obtain ⟨s9, f9, v9⟩ := lshW_exact p w t1 r R2 1 (by somega) (by decide)
    (by somega) (by somega) (by somega)
  generalize lshW w t1 r R2 1 0 = w9 at s9 f9 v9 ⊢
  rw [hs1, h1] at v9
  have v9' : natOfWindow w9 t1 p = (c1 + c2 + c3) * 2 := by
    rw [natOfWindow_low_of_lt w9 t1 p (p + 1) (by somega) (by rw [v9]; somega), v9, Nat.pow_one]
  have hs2' : natOfWindow w9 R2 p = 2 * c1 + 4 * c2 + 8 * c3 := by
    rw [← hs2]; exact natOfWindow_eq_of_agree (fun j _ _ => f9 j (by somega))
  obtain ⟨s10, f10, v10⟩ := subInW_exact p w9 R2 t1 (t1 + p) (R2 + p) p rfl rfl (Nat.le_refl p)
    (by rw [s9]; somega) (by rw [s9]; somega) (by somega) (by rw [v9', hs2']; somega)
  generalize subInW w9 R2 t1 (t1 + p) (R2 + p) 0 = w10 at s10 f10 v10 ⊢
  rw [s9] at s10; rw [v9', hs2'] at v10
  obtain ⟨s11, f11, v11⟩ := rshInW_spec p w10 R2 (R2 + p) 1 rfl (by decide) (by rw [s10]; somega)
  generalize rshInW w10 R2 (R2 + p) 1 = w11 at s11 f11 v11 ⊢
  rw [s10] at s11; rw [v10, h1, Nat.pow_one] at v11
  have hU : natOfWindow w11 R2 p = c2 + 3 * c3 := by rw [v11]; somega
  have hs1' : natOfWindow w11 r p = c1 + c2 + c3 := by
    rw [← hs1]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f11 j (by somega), f10 j (by somega), f9 j (by somega)])
  obtain ⟨s12, f12, v12⟩ := lshW_exact p w11 T2 r R2 3 (by somega) (by decide)
    (by rw [s11]; somega) (by rw [s11]; somega) (by somega)
  generalize lshW w11 T2 r R2 3 0 = w12 at s12 f12 v12 ⊢
  rw [s11] at s12; rw [hs1', h3] at v12
  have v12' : natOfWindow w12 T2 p = 8 * (c1 + c2 + c3) := by
    rw [natOfWindow_low_of_lt w12 T2 p (p + 1) (by somega) (by rw [v12]; somega), v12]; somega
  have hsh' : natOfWindow w12 RH p = 8 * c1 + 4 * c2 + 2 * c3 := by
    rw [← hsh]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f12 j (by somega), f11 j (by somega), f10 j (by somega), f9 j (by somega)])
  obtain ⟨s13, f13, v13⟩ := subInW_exact p w12 T2 RH (RH + p) (T2 + p) p rfl rfl (Nat.le_refl p)
    (by rw [s12]; somega) (by rw [s12]; somega) (by somega) (by rw [v12', hsh']; somega)
  generalize subInW w12 T2 RH (RH + p) (T2 + p) 0 = w13 at s13 f13 v13 ⊢
  rw [s12] at s13; rw [v12', hsh'] at v13
  obtain ⟨s14, f14, v14⟩ := rshInW_spec p w13 T2 (T2 + p) 1 rfl (by decide) (by rw [s13]; somega)
  generalize rshInW w13 T2 (T2 + p) 1 = w14 at s14 f14 v14 ⊢
  rw [s13] at s14; rw [v13, h1, Nat.pow_one] at v14
  have hV : natOfWindow w14 T2 p = 2 * c2 + 3 * c3 := by rw [v14]; somega
  have hU' : natOfWindow w14 R2 p = c2 + 3 * c3 := by
    rw [← hU]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f14 j (by somega), f13 j (by somega), f12 j (by somega)])
  obtain ⟨s15, f15, v15⟩ := subInW_exact p w14 T2 R2 (R2 + p) (T2 + p) p rfl rfl (Nat.le_refl p)
    (by rw [s14]; somega) (by rw [s14]; somega) (by somega) (by rw [hU', hV]; somega)
  generalize subInW w14 T2 R2 (R2 + p) (T2 + p) 0 = w15 at s15 f15 v15 ⊢
  rw [s14] at s15; rw [hU', hV] at v15
  have hC2 : natOfWindow w15 T2 p = c2 := by rw [v15]; somega
  have hU'' : natOfWindow w15 R2 p = c2 + 3 * c3 := by
    rw [← hU']; exact natOfWindow_eq_of_agree (fun j _ _ => f15 j (by somega))
  obtain ⟨s16, f16, v16⟩ := subInW_exact p w15 R2 T2 (T2 + p) (R2 + p) p rfl rfl (Nat.le_refl p)
    (by rw [s15]; somega) (by rw [s15]; somega) (by somega) (by rw [hC2, hU'']; somega)
  generalize subInW w15 R2 T2 (T2 + p) (R2 + p) 0 = w16 at s16 f16 v16 ⊢
  rw [s15] at s16; rw [hC2, hU''] at v16
  obtain ⟨s17, f17, v17⟩ := divExact3InW_spec p w16 R2 (R2 + p) rfl
    (by rw [s16]; somega) (by rw [v16]; somega)
  generalize divExact3InW w16 R2 (R2 + p) = w17 at s17 f17 v17 ⊢
  rw [s16] at s17; rw [v16] at v17
  have hC3 : natOfWindow w17 R2 p = c3 := by somega
  have hs1'' : natOfWindow w17 r p = c1 + c2 + c3 := by
    rw [← hs1']; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f17 j (by somega), f16 j (by somega), f15 j (by somega), f14 j (by somega),
        f13 j (by somega), f12 j (by somega)])
  have hC2' : natOfWindow w17 T2 p = c2 := by
    rw [← hC2]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f17 j (by somega), f16 j (by somega)])
  obtain ⟨s18, f18, v18⟩ := subInW_exact p w17 r T2 (T2 + p) R2 p rfl (by somega) (Nat.le_refl p)
    (by rw [s17]; somega) (by rw [s17]; somega) (by somega) (by rw [hC2', hs1'']; somega)
  generalize subInW w17 r T2 (T2 + p) R2 0 = w18 at s18 f18 v18 ⊢
  rw [s17] at s18; rw [hC2', hs1''] at v18
  have hC3' : natOfWindow w18 R2 p = c3 := by
    rw [← hC3]; exact natOfWindow_eq_of_agree (fun j _ _ => f18 j (by somega))
  obtain ⟨s19, f19, v19⟩ := subInW_exact p w18 r R2 (R2 + p) R2 p rfl (by somega) (Nat.le_refl p)
    (by rw [s18]; somega) (by rw [s18]; somega) (by somega) (by rw [hC3', v18]; somega)
  generalize subInW w18 r R2 (R2 + p) R2 0 = w19 at s19 f19 v19 ⊢
  rw [s18] at s19; rw [hC3', v18] at v19
  refine ⟨s19, ?_, by rw [v19]; somega, ?_, ?_⟩
  · intro j hj1 hj2
    rw [f19 j (by somega), f18 j (by somega), f17 j (by somega), f16 j (by somega), f15 j (by somega),
      f14 j (by somega), f13 j (by somega), f12 j (by somega), f11 j (by somega), f10 j (by somega),
      f9 j (by somega)]
  · rw [← hC3']; exact natOfWindow_eq_of_agree (fun j _ _ => f19 j (by somega))
  · rw [← hC2']; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f19 j (by somega), f18 j (by somega)])

theorem toomInterp_spec (w : Array UInt64) (d k l4 r t1 : Nat) (c0 c1 c2 c3 c4 : Nat)
    (hl4 : l4 ≤ 2 * k) (hd : d + 4 * k + l4 ≤ t1)
    (ht : t1 + 2 * (2 * k + 2) + 2 ≤ r) (hw : r + 3 * (2 * k + 2) ≤ w.size)
    (hc0 : natOfWindow w d (2 * k) = c0) (hc4 : natOfWindow w (d + 4 * k) l4 = c4)
    (hr1 : natOfWindow w r (2 * k + 2) = c0 + c1 + c2 + c3 + c4)
    (hr2 : natOfWindow w (r + (2 * k + 2)) (2 * k + 2) = c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4)
    (hrh : natOfWindow w (r + 2 * (2 * k + 2)) (2 * k + 2) =
      16 * c0 + 8 * c1 + 4 * c2 + 2 * c3 + c4)
    (hbound : 8 * (c1 + c2 + c3) < (2 ^ 64) ^ (2 * k + 2)) :
    (toomInterp w d k l4 r t1 (t1 + (2 * k + 2) + 1)).size = w.size ∧
    (∀ j, (j < t1 ∨ t1 + 2 * (2 * k + 2) + 2 ≤ j) → (j < r ∨ r + 3 * (2 * k + 2) ≤ j) →
      limbAt (toomInterp w d k l4 r t1 (t1 + (2 * k + 2) + 1)) j = limbAt w j) ∧
    natOfWindow (toomInterp w d k l4 r t1 (t1 + (2 * k + 2) + 1)) r (2 * k + 2) = c1 ∧
    natOfWindow (toomInterp w d k l4 r t1 (t1 + (2 * k + 2) + 1)) (r + (2 * k + 2)) (2 * k + 2) = c3 ∧
    natOfWindow (toomInterp w d k l4 r t1 (t1 + (2 * k + 2) + 1)) (t1 + (2 * k + 2) + 1)
      (2 * k + 2) = c2 := by
  unfold toomInterp
  obtain ⟨sa, fa, vs1, vs2, vsh⟩ := toomInterpStrip_spec w d k l4 r t1 c0 c1 c2 c3 c4
    hl4 hd (by omega) hw hc0 hc4 hr1 hr2 hrh
  obtain ⟨sb, fb, vc1, vc3, vc2⟩ := toomInterpSolve_spec _ k r t1 c1 c2 c3
    ht (by rw [sa]; exact hw) vs1 vs2 vsh hbound
  exact ⟨sb.trans sa, fun j h1 h2 => (fb j h1 h2).trans (fa j (by omega) h2), vc1, vc3, vc2⟩

/-! ## The recombination -/

/-- **`toomCombine` recombines**: with `c₀` in `w[d, 2k)`, `c₄` in `w[d + 4k, n + m - 4k)`, `c₁` in `w[r, p)`,
`c₃` in `w[r + p, p)` and `c₂` in `w[t2, p)` (`p = 2k + 2`, `c₂ < B^{2k+1}`), and the value
`c₀ + Xc₁ + X²c₂ + X³c₃ + X⁴c₄` (`X = B^k`) below `B^{n+m}`, it leaves that value in `w[d, n + m)`, writing
only there. -/
theorem toomCombine_spec (w : Array UInt64) (d n m k r t2 : Nat) (c0 c1 c2 c3 c4 : Nat)
    (hk : 4 * k + 2 ≤ n + m) (hd : d + (n + m) ≤ t2) (ht : t2 + (2 * k + 2) ≤ r)
    (hw : r + 2 * (2 * k + 2) ≤ w.size)
    (hc0 : natOfWindow w d (2 * k) = c0) (hc4 : natOfWindow w (d + 4 * k) (n + m - 4 * k) = c4)
    (hc1 : natOfWindow w r (2 * k + 2) = c1) (hc3 : natOfWindow w (r + (2 * k + 2)) (2 * k + 2) = c3)
    (hc2 : natOfWindow w t2 (2 * k + 2) = c2) (hc2b : c2 < (2 ^ 64) ^ (2 * k + 1))
    (hAB : c0 + (2 ^ 64) ^ k * c1 + (2 ^ 64) ^ k * (2 ^ 64) ^ k * c2 +
      (2 ^ 64) ^ k * (2 ^ 64) ^ k * (2 ^ 64) ^ k * c3 +
      (2 ^ 64) ^ k * (2 ^ 64) ^ k * (2 ^ 64) ^ k * (2 ^ 64) ^ k * c4 < (2 ^ 64) ^ (n + m)) :
    (toomCombine w d n m k r t2).size = w.size ∧
    (∀ j, j < d ∨ d + (n + m) ≤ j → limbAt (toomCombine w d n m k r t2) j = limbAt w j) ∧
    natOfWindow (toomCombine w d n m k r t2) d (n + m) =
      c0 + (2 ^ 64) ^ k * c1 + (2 ^ 64) ^ k * (2 ^ 64) ^ k * c2 +
        (2 ^ 64) ^ k * (2 ^ 64) ^ k * (2 ^ 64) ^ k * c3 +
        (2 ^ 64) ^ k * (2 ^ 64) ^ k * (2 ^ 64) ^ k * (2 ^ 64) ^ k * c4 := by
  unfold toomCombine
  dsimp only
  -- the powers
  generalize hX : (2 ^ 64) ^ k = X at hAB ⊢
  have hQ : (2 ^ 64) ^ (2 * k) = X * X := by rw [← hX, ← Nat.pow_add]; congr 1; somega
  have hQ1 : (2 ^ 64) ^ (2 * k + 1) = X * X * 2 ^ 64 := by rw [Nat.pow_succ, hQ]
  have hB1 : (2 ^ 64) ^ (n + m) = X * (2 ^ 64) ^ (n + m - k) := by
    rw [← hX, ← Nat.pow_add]; congr 1; somega
  have hB3 : (2 ^ 64) ^ (n + m) = X * X * X * (2 ^ 64) ^ (n + m - 3 * k) := by
    rw [← hX, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; somega
  have hB4 : (2 ^ 64) ^ (n + m) = X * X * X * X * (2 ^ 64) ^ (n + m - 4 * k) := by
    rw [← hX, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; somega
  -- c₂ = its low 2k limbs + B^{2k} · its limb 2k
  have hc2s : natOfWindow w t2 (2 * k) + X * X * natOfWindow w (t2 + 2 * k) 1 = c2 := by
    have h1 := natOfWindow_add w t2 (2 * k) 1
    rw [hQ] at h1
    rw [← h1, natOfWindow_low_of_lt w t2 (2 * k + 1) (2 * k + 2) (by somega) (by rw [hc2]; exact hc2b),
      hc2]
  have hlo2 := natOfWindow_lt w t2 (2 * k)
  rw [hQ] at hlo2
  -- 1: w[d + 2k, 2k) := c₂ mod B^{2k}
  obtain ⟨s1, f1, v1⟩ := copyW_spec (2 * k) w (d + 2 * k) t2 (t2 + 2 * k) rfl (by somega) (by somega)
    (by somega)
  generalize copyW w (d + 2 * k) t2 (t2 + 2 * k) = w1 at s1 f1 v1 ⊢
  have keep1 : ∀ off len, (off + len ≤ d + 2 * k ∨ d + 4 * k ≤ off) →
      natOfWindow w1 off len = natOfWindow w off len := fun off len h =>
    natOfWindow_eq_of_agree (fun j _ _ => f1 j (by somega))
  -- 2: w[d + 4k, …) += c₂'s limb 2k
  have hc2hi : natOfWindow w1 (t2 + 2 * k) 1 = natOfWindow w (t2 + 2 * k) 1 :=
    keep1 (t2 + 2 * k) 1 (by somega)
  have hc4' : natOfWindow w1 (d + 4 * k) (n + m - 4 * k) = c4 := by
    rw [keep1 (d + 4 * k) (n + m - 4 * k) (by somega), hc4]
  generalize hH : natOfWindow w (t2 + 2 * k) 1 = H at hc2s hc2hi
  generalize hL : natOfWindow w t2 (2 * k) = L at hc2s hlo2 v1
  have hfit2 : c4 + H < (2 ^ 64) ^ (n + m - 4 * k) := by
    have hq : X * X * H ≤ c2 := by somega
    have hq2 : X * X * (X * X * H) ≤ X * X * c2 := Nat.mul_le_mul_left _ hq
    apply Nat.lt_of_mul_lt_mul_left (a := X * X * X * X)
    rw [← hB4]
    have e1 : X * X * X * X * (c4 + H) = X * X * X * X * c4 + X * X * (X * X * H) := by
      rw [Nat.mul_add]; congr 1; ac_rfl
    rw [e1]
    have hm : 0 ≤ X * c1 + X * X * X * c3 := Nat.zero_le _
    somega
  obtain ⟨s2, f2, v2⟩ := addInW_exact 1 w1 (d + 4 * k) (t2 + 2 * k) (t2 + 2 * k + 1) (d + n + m)
    (n + m - 4 * k) rfl (by somega) (by somega) (by rw [s1]; somega) (by rw [s1]; somega) (by somega)
    (by rw [hc4', hc2hi]; exact hfit2)
  generalize addInW w1 (d + 4 * k) (t2 + 2 * k) (t2 + 2 * k + 1) (d + n + m) 0 = w2
    at s2 f2 v2 ⊢
  rw [hc4', hc2hi] at v2
  -- the destination now holds c₀ + X²c₂ + X⁴c₄
  have hdst2 : natOfWindow w2 d (n + m) = c0 + X * X * c2 + X * X * X * X * c4 := by
    have hs := natOfWindow_add w2 d (2 * k) (2 * k + (n + m - 4 * k))
    have hs' := natOfWindow_add w2 (d + 2 * k) (2 * k) (n + m - 4 * k)
    have e1 : 2 * k + (2 * k + (n + m - 4 * k)) = n + m := by somega
    have e2 : d + 2 * k + 2 * k = d + 4 * k := by somega
    rw [e1] at hs
    rw [e2, v2] at hs'
    have h0 : natOfWindow w2 d (2 * k) = c0 := by
      rw [← hc0, ← keep1 d (2 * k) (by somega)]
      exact natOfWindow_eq_of_agree (fun j _ _ => f2 j (by somega))
    have hmid : natOfWindow w2 (d + 2 * k) (2 * k) = L := by
      rw [← v1]; exact natOfWindow_eq_of_agree (fun j _ _ => f2 j (by somega))
    rw [hs, hs', h0, hmid, hQ, ← hc2s]
    simp only [Nat.mul_add]
    have ha : X * X * (X * X * c4) = X * X * X * X * c4 := by ac_rfl
    rw [ha]; somega
  -- 3: w[d + k, …) += c₁
  have hc1' : natOfWindow w2 r (2 * k + 2) = c1 := by
    rw [← hc1]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f2 j (by somega), f1 j (by somega)])
  have hsplit3 := natOfWindow_add w2 d k (n + m - k)
  have e3 : k + (n + m - k) = n + m := by somega
  rw [e3, hdst2] at hsplit3
  have hfit3 : natOfWindow w2 (d + k) (n + m - k) + natOfWindow w2 r (2 * k + 2) <
      (2 ^ 64) ^ (n + m - k) := by
    rw [hc1']
    apply Nat.lt_of_mul_lt_mul_left (a := X)
    rw [← hB1, Nat.mul_add]
    have hXk : (2 ^ 64) ^ k = X := hX
    rw [hXk] at hsplit3
    have hm : 0 ≤ X * X * X * c3 := Nat.zero_le _
    somega
  obtain ⟨s3, f3, v3⟩ := addInW_exact (2 * k + 2) w2 (d + k) r (r + (2 * k + 2)) (d + n + m)
    (n + m - k) rfl (by somega) (by somega) (by rw [s2, s1]; somega) (by rw [s2, s1]; somega) (by somega)
    hfit3
  generalize addInW w2 (d + k) r (r + (2 * k + 2)) (d + n + m) 0 = w3 at s3 f3 v3 ⊢
  rw [hc1'] at v3
  have hdst3 : natOfWindow w3 d (n + m) = c0 + X * c1 + X * X * c2 + X * X * X * X * c4 := by
    have hs := natOfWindow_add w3 d k (n + m - k)
    rw [e3, v3] at hs
    have hlo : natOfWindow w3 d k = natOfWindow w2 d k :=
      natOfWindow_eq_of_agree (fun j _ _ => f3 j (by somega))
    rw [hs, hlo, hX, Nat.mul_add]
    rw [hX] at hsplit3
    somega
  -- 4: w[d + 3k, …) += c₃ (its low `min p (n + m - 3k)` limbs, which are all of it)
  have hc3' : natOfWindow w3 (r + (2 * k + 2)) (2 * k + 2) = c3 := by
    rw [← hc3]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f3 j (by somega), f2 j (by somega), f1 j (by somega)])
  have hc3b : c3 < (2 ^ 64) ^ (min (2 * k + 2) (n + m - 3 * k)) := by
    rcases Nat.le_total (2 * k + 2) (n + m - 3 * k) with h | h
    · rw [Nat.min_eq_left h, ← hc3]; exact natOfWindow_lt w (r + (2 * k + 2)) (2 * k + 2)
    · rw [Nat.min_eq_right h]
      apply Nat.lt_of_mul_lt_mul_left (a := X * X * X)
      rw [← hB3]
      have hm : 0 ≤ c0 + X * c1 + X * X * c2 + X * X * X * X * c4 := Nat.zero_le _
      somega
  have hc3'' : natOfWindow w3 (r + (2 * k + 2)) (min (2 * k + 2) (n + m - 3 * k)) = c3 := by
    rw [natOfWindow_low_of_lt w3 (r + (2 * k + 2)) _ (2 * k + 2) (Nat.min_le_left _ _)
      (by rw [hc3']; exact hc3b), hc3']
  have hsplit4 := natOfWindow_add w3 d (3 * k) (n + m - 3 * k)
  have e4 : 3 * k + (n + m - 3 * k) = n + m := by somega
  have hX3 : (2 ^ 64) ^ (3 * k) = X * X * X := by
    rw [← hX, ← Nat.pow_add, ← Nat.pow_add]; congr 1; somega
  rw [e4, hdst3, hX3] at hsplit4
  have hfit4 : natOfWindow w3 (d + 3 * k) (n + m - 3 * k) +
      natOfWindow w3 (r + (2 * k + 2)) (min (2 * k + 2) (n + m - 3 * k)) < (2 ^ 64) ^ (n + m - 3 * k) := by
    rw [hc3'']
    apply Nat.lt_of_mul_lt_mul_left (a := X * X * X)
    rw [← hB3, Nat.mul_add]
    somega
  obtain ⟨s4, f4, v4⟩ := addInW_exact (min (2 * k + 2) (n + m - 3 * k)) w3 (d + 3 * k)
    (r + (2 * k + 2)) (r + (2 * k + 2) + min (2 * k + 2) (n + m - 3 * k)) (d + n + m) (n + m - 3 * k)
    rfl (by somega) (Nat.min_le_right _ _) (by rw [s3, s2, s1]; somega)
    (by rw [s3, s2, s1]; have := Nat.min_le_left (2 * k + 2) (n + m - 3 * k); somega) (by somega) hfit4
  generalize addInW w3 (d + 3 * k) (r + (2 * k + 2))
    (r + (2 * k + 2) + min (2 * k + 2) (n + m - 3 * k)) (d + n + m) 0 = w4 at s4 f4 v4 ⊢
  rw [hc3''] at v4
  refine ⟨by rw [s4, s3, s2, s1], ?_, ?_⟩
  · intro j hj
    rw [f4 j (by somega), f3 j (by somega), f2 j (by somega), f1 j (by somega)]
  · have hs := natOfWindow_add w4 d (3 * k) (n + m - 3 * k)
    rw [e4, v4, hX3] at hs
    have hlo : natOfWindow w4 d (3 * k) = natOfWindow w3 d (3 * k) :=
      natOfWindow_eq_of_agree (fun j _ _ => f4 j (by somega))
    rw [hs, hlo, Nat.mul_add]
    somega

/-- `toomEval_spec` with the slots as parameters. -/
theorem toomEval_spec' (w : Array UInt64) (a k l e1 e2 eh t : Nat) (he2 : e2 = e1 + 2 * (k + 1))
    (heh : eh = e1 + 4 * (k + 1)) (hl : l ≤ k) (ha : a + 2 * k + l ≤ e1)
    (ht : e1 + 5 * (k + 1) ≤ t) (hw : t + (k + 1) ≤ w.size) :
    (toomEval w a k l e1 e2 eh t).size = w.size ∧
    (∀ j, (j < e1 ∨ e1 + (k + 1) ≤ j) → (j < e2 ∨ e2 + (k + 1) ≤ j) →
      (j < eh ∨ eh + (k + 1) ≤ j) → (j < t ∨ t + (k + 1) ≤ j) →
      limbAt (toomEval w a k l e1 e2 eh t) j = limbAt w j) ∧
    natOfWindow (toomEval w a k l e1 e2 eh t) e1 (k + 1) =
      natOfWindow w a k + natOfWindow w (a + k) k + natOfWindow w (a + 2 * k) l ∧
    natOfWindow (toomEval w a k l e1 e2 eh t) e2 (k + 1) =
      natOfWindow w a k + 2 * natOfWindow w (a + k) k + 4 * natOfWindow w (a + 2 * k) l ∧
    natOfWindow (toomEval w a k l e1 e2 eh t) eh (k + 1) =
      4 * natOfWindow w a k + 2 * natOfWindow w (a + k) k + natOfWindow w (a + 2 * k) l := by
  subst he2 heh
  obtain ⟨h1, h2, h3, h4, h5⟩ := toomEval_spec w a k l e1 t hl ha ht hw
  exact ⟨h1, fun j hj1 hj2 hj3 hj4 => h2 j hj1 (by somega) (by somega) hj4, h3, h4, h5⟩

/-- A three-part split of a window: `w[a, n) = x₀ + X x₁ + X² x₂` with `X = B^k`, `n = 2k + l`. -/
theorem natOfWindow_three (w : Array UInt64) (a k l : Nat) :
    natOfWindow w a (2 * k + l) = natOfWindow w a k + (2 ^ 64) ^ k * natOfWindow w (a + k) k +
      (2 ^ 64) ^ k * (2 ^ 64) ^ k * natOfWindow w (a + 2 * k) l := by
  have h1 := natOfWindow_add w a k (k + l)
  have h2 := natOfWindow_add w (a + k) k l
  have e1 : k + (k + l) = 2 * k + l := by somega
  have e2 : a + k + k = a + 2 * k := by somega
  rw [e1] at h1
  rw [e2] at h2
  rw [h1, h2, Nat.mul_add, Nat.mul_assoc]
  somega

/-- A product of two values below `3 B^k`. -/
theorem lt_nine (x y X : Nat) (hx : x < 3 * X) (hy : y < 3 * X) : x * y < 9 * (X * X) := by
  have hX : 0 < 3 * X := Nat.lt_of_le_of_lt (Nat.zero_le _) hx
  calc x * y ≤ x * (3 * X) := Nat.mul_le_mul_left x (Nat.le_of_lt hy)
    _ < 3 * X * (3 * X) := Nat.mul_lt_mul_of_pos_right hx hX
    _ = 9 * (X * X) := by
      calc 3 * X * (3 * X) = 3 * 3 * (X * X) := by ac_rfl
        _ = 9 * (X * X) := rfl


theorem mul_lt_sq (x y X : Nat) (hx : x < X) (hy : y < X) : x * y < X * X := by
  have hX : 0 < X := Nat.lt_of_le_of_lt (Nat.zero_le _) hx
  calc x * y ≤ x * X := Nat.mul_le_mul_left x (Nat.le_of_lt hy)
    _ < X * X := Nat.mul_lt_mul_of_pos_right hx hX

/-! ## The Toom-3 node -/

set_option maxHeartbeats 2000000 in
/-- **A Toom-3 node computes the product**, given that its five sub-products do (`hsub`, the induction
hypothesis of `mulTW_post` at smaller sizes). -/
private theorem toomNode_finish (w w7 : Array UInt64) (d a b n m s k r X A0 A1 A2 B0 B1 B2 : Nat)
    (hs7 : w7.size = w.size)
    (hf7 : ∀ j, j < s → (j < d ∨ d + (n + m) ≤ j) → limbAt w7 j = limbAt w j)
    (hr : s + 7 * (k + 1) = r) (hX : (2 ^ 64) ^ k = X) (hpos : 0 < X)
    (_hk1 : 1 ≤ k) (hn3 : n ≤ 3 * k) (hnm : m ≤ n) (ck : 2 * k < m)
    (hd : d + (n + m) ≤ s) (cs : s + 13 * k + 13 ≤ w.size)
    (hA0 : A0 < X) (hA1 : A1 < X) (hA2 : A2 < (2 ^ 64) ^ (n - 2 * k))
    (hB0 : B0 < X) (hB1 : B1 < X) (hB2 : B2 < (2 ^ 64) ^ (m - 2 * k))
    (hla : (2 ^ 64) ^ (n - 2 * k) ≤ X) (hlb : (2 ^ 64) ^ (m - 2 * k) ≤ X)
    (hxA0 : natOfWindow w a k = A0) (hxA1 : natOfWindow w (a + k) k = A1)
    (hxA2 : natOfWindow w (a + 2 * k) (n - 2 * k) = A2)
    (hxB0 : natOfWindow w b k = B0) (hxB1 : natOfWindow w (b + k) k = B1)
    (hxB2 : natOfWindow w (b + 2 * k) (m - 2 * k) = B2)
    (hc0w7 : natOfWindow w7 d (2 * k) = A0 * B0)
    (hc4w7 : natOfWindow w7 (d + 4 * k) (n - 2 * k + (m - 2 * k)) = A2 * B2)
    (hr1 : natOfWindow w7 r (2 * k + 2) =
      A0 * B0 + (A0 * B1 + A1 * B0) + (A0 * B2 + A1 * B1 + A2 * B0) +
        (A1 * B2 + A2 * B1) + A2 * B2)
    (hr2 : natOfWindow w7 (r + (2 * k + 2)) (2 * k + 2) =
      A0 * B0 + 2 * (A0 * B1 + A1 * B0) + 4 * (A0 * B2 + A1 * B1 + A2 * B0) +
        8 * (A1 * B2 + A2 * B1) + 16 * (A2 * B2))
    (v7 : natOfWindow w7 (r + 2 * (2 * k + 2)) (2 * k + 2) =
      16 * (A0 * B0) + 8 * (A0 * B1 + A1 * B0) + 4 * (A0 * B2 + A1 * B1 + A2 * B0) +
        2 * (A1 * B2 + A2 * B1) + A2 * B2) :
    MulPost w (toomCombine (toomInterp w7 d k (n - 2 * k + (m - 2 * k)) r s (s + (2 * k + 2) + 1))
      d n m k r (s + (2 * k + 2) + 1)) d a b n m s := by
  have hXX : 1 ≤ X * X := by
    have := Nat.mul_le_mul (Nat.succ_le_of_lt hpos) (Nat.succ_le_of_lt hpos); omega
  have hsumA : A0 + A1 + A2 < 3 * X := by omega
  have hsumB : B0 + B1 + B2 < 3 * X := by omega
  have h9 := lt_nine _ _ X hsumA hsumB
  rw [(toom_ident A0 A1 A2 B0 B1 B2 X).1] at h9
  have hP : (2 ^ 64) ^ (2 * k + 2) = X * X * (2 ^ 64) ^ 2 := by
    rw [show 2 * k + 2 = k + k + 2 by omega, Nat.pow_add, Nat.pow_add, hX]
  have hbound : 8 * ((A0 * B1 + A1 * B0) + (A0 * B2 + A1 * B1 + A2 * B0) + (A1 * B2 + A2 * B1)) <
      (2 ^ 64) ^ (2 * k + 2) := by
    rw [hP]; omega
  obtain ⟨s8, f8, i1, i3, i2⟩ := toomInterp_spec w7 d k (n - 2 * k + (m - 2 * k)) r s (A0 * B0)
    (A0 * B1 + A1 * B0) (A0 * B2 + A1 * B1 + A2 * B0) (A1 * B2 + A2 * B1) (A2 * B2) (by somega)
    (by somega) (by somega) (by rw [hs7]; somega) hc0w7 hc4w7 hr1 hr2 v7 hbound
  generalize toomInterp w7 d k (n - 2 * k + (m - 2 * k)) r s (s + (2 * k + 2) + 1) = w8
    at s8 f8 i1 i3 i2 ⊢
  have hc0w8 : natOfWindow w8 d (2 * k) = A0 * B0 := by
    rw [← hc0w7]; exact natOfWindow_eq_of_agree (fun j _ _ => f8 j (by somega) (by somega))
  have hc4w8 : natOfWindow w8 (d + 4 * k) (n + m - 4 * k) = A2 * B2 := by
    rw [show n + m - 4 * k = n - 2 * k + (m - 2 * k) by somega, ← hc4w7]
    exact natOfWindow_eq_of_agree (fun j _ _ => f8 j (by somega) (by somega))
  have hc2b : A0 * B2 + A1 * B1 + A2 * B0 < (2 ^ 64) ^ (2 * k + 1) := by
    have p1 := mul_lt_sq A0 B2 X hA0 (by omega)
    have p2 := mul_lt_sq A1 B1 X hA1 hB1
    have p3 := mul_lt_sq A2 B0 X (by omega) hB0
    rw [show 2 * k + 1 = k + k + 1 by somega, Nat.pow_succ, Nat.pow_add, hX]
    omega
  have hAval : natOfWindow w a n = A0 + X * A1 + X * X * A2 := by
    rw [← hxA0, ← hxA1, ← hxA2, ← hX, ← natOfWindow_three, show 2 * k + (n - 2 * k) = n by somega]
  have hBval : natOfWindow w b m = B0 + X * B1 + X * X * B2 := by
    rw [← hxB0, ← hxB1, ← hxB2, ← hX, ← natOfWindow_three, show 2 * k + (m - 2 * k) = m by somega]
  have hABlt : (A0 + X * A1 + X * X * A2) * (B0 + X * B1 + X * X * B2) < (2 ^ 64) ^ (n + m) := by
    rw [← hAval, ← hBval]
    exact mul_lt_pow _ _ n m (natOfWindow_lt w a n) (natOfWindow_lt w b m)
  rw [(toom_ident A0 A1 A2 B0 B1 B2 X).2.2.2, ← hX] at hABlt
  obtain ⟨s9, f9, v9⟩ := toomCombine_spec w8 d n m k r (s + (2 * k + 2) + 1) (A0 * B0)
    (A0 * B1 + A1 * B0) (A0 * B2 + A1 * B1 + A2 * B0) (A1 * B2 + A2 * B1) (A2 * B2) (by somega)
    (by somega) (by somega) (by rw [s8, hs7]; somega) hc0w8 hc4w8 i1 i3 i2 hc2b hABlt
  refine ⟨by rw [s9, s8, hs7], ?_, ?_⟩
  · intro j hj1 hj2
    rw [f9 j hj2, f8 j (by somega) (by somega), hf7 j hj1 hj2]
  · rw [v9, hX, ← (toom_ident A0 A1 A2 B0 B1 B2 X).2.2.2, hAval, hBval]

theorem toomNode_post (step : Array UInt64 → Nat → Nat → Nat → Nat → Nat → Nat → Array UInt64)
    (w : Array UInt64) (d a b n m s k : Nat)
    (hsub : ∀ (w : Array UInt64) (d a b n' m' s : Nat),
      MulPre w d a b n' m' s → MulPost w (step w d a b n' m' s) d a b n' m' s)
    (hp : MulPre w d a b n m s) (hnm : m ≤ n) (hk : (n + 2) / 3 = k) (ck : 2 * k < m)
    (cs : s + 13 * k + 13 ≤ w.size) :
    MulPost w (toomCombine (toomInterp
      (step (step (step (toomEval (toomEval
        (step (step w d a b k k s) (d + 4 * k) (a + 2 * k) (b + 2 * k) (n - 2 * k)
          (m - 2 * k) s)
        a k (n - 2 * k) s (s + 2 * (k + 1)) (s + 4 * (k + 1)) (s + 6 * (k + 1)))
        b k (m - 2 * k) (s + (k + 1)) (s + 3 * (k + 1)) (s + 5 * (k + 1)) (s + 6 * (k + 1)))
        (s + 7 * (k + 1)) s (s + (k + 1)) (k + 1) (k + 1) (s + 7 * (k + 1) + 3 * (2 * k + 2)))
        (s + 7 * (k + 1) + (2 * k + 2)) (s + 2 * (k + 1)) (s + 3 * (k + 1)) (k + 1) (k + 1)
        (s + 7 * (k + 1) + 3 * (2 * k + 2)))
        (s + 7 * (k + 1) + 2 * (2 * k + 2)) (s + 4 * (k + 1)) (s + 5 * (k + 1)) (k + 1) (k + 1)
        (s + 7 * (k + 1) + 3 * (2 * k + 2)))
      d k (n - 2 * k + (m - 2 * k)) (s + 7 * (k + 1)) s (s + (2 * k + 2) + 1))
      d n m k (s + 7 * (k + 1)) (s + (2 * k + 2) + 1)) d a b n m s := by
  obtain ⟨hm0, hd, ha, hb, hs, hda, hdb⟩ := hp
  have hk1 : 1 ≤ k := by somega
  have hn3 : n ≤ 3 * k := by somega
  generalize hr : s + 7 * (k + 1) = r
  -- the operand parts
  have hpos : 0 < (2 ^ 64) ^ k := Nat.lt_of_le_of_lt (Nat.zero_le _) (natOfWindow_lt w a k)
  generalize hX : (2 ^ 64) ^ k = X at hpos
  have hla : (2 ^ 64) ^ (n - 2 * k) ≤ X := by
    rw [← hX]; exact Nat.pow_le_pow_right (Nat.two_pow_pos 64) (by somega)
  have hlb : (2 ^ 64) ^ (m - 2 * k) ≤ X := by
    rw [← hX]; exact Nat.pow_le_pow_right (Nat.two_pow_pos 64) (by somega)
  have hA0 := natOfWindow_lt w a k
  have hA1 := natOfWindow_lt w (a + k) k
  have hA2 := natOfWindow_lt w (a + 2 * k) (n - 2 * k)
  have hB0 := natOfWindow_lt w b k
  have hB1 := natOfWindow_lt w (b + k) k
  have hB2 := natOfWindow_lt w (b + 2 * k) (m - 2 * k)
  rw [hX] at hA0 hA1 hB0 hB1
  generalize hxA0 : natOfWindow w a k = A0 at hA0
  generalize hxA1 : natOfWindow w (a + k) k = A1 at hA1
  generalize hxA2 : natOfWindow w (a + 2 * k) (n - 2 * k) = A2 at hA2
  generalize hxB0 : natOfWindow w b k = B0 at hB0
  generalize hxB1 : natOfWindow w (b + k) k = B1 at hB1
  generalize hxB2 : natOfWindow w (b + 2 * k) (m - 2 * k) = B2 at hB2
  -- c₀ = a₀ b₀, c₄ = a₂ b₂ into the destination
  obtain ⟨s1, f1, v1⟩ := hsub w d a b k k s
    ⟨by somega, by somega, by somega, by somega, hs, by somega, by somega⟩
  generalize step w d a b k k s = w1 at s1 f1 v1 ⊢
  rw [hxA0, hxB0] at v1
  obtain ⟨s2, f2, v2⟩ := hsub w1 (d + 4 * k) (a + 2 * k) (b + 2 * k) (n - 2 * k) (m - 2 * k) s
    ⟨by somega, by somega, by somega, by somega, by rw [s1]; exact hs, by somega, by somega⟩
  generalize step w1 (d + 4 * k) (a + 2 * k) (b + 2 * k) (n - 2 * k) (m - 2 * k) s = w2
    at s2 f2 v2 ⊢
  rw [s1] at s2
  have hop1 : ∀ off len, off + len ≤ s → (off + len ≤ d ∨ d + (n + m) ≤ off) →
      natOfWindow w1 off len = natOfWindow w off len := fun off len h1 h2 =>
    natOfWindow_eq_of_agree (fun j _ _ => f1 j (by somega) (by somega))
  have hop2 : ∀ off len, off + len ≤ s → (off + len ≤ d ∨ d + (n + m) ≤ off) →
      natOfWindow w2 off len = natOfWindow w off len := fun off len h1 h2 =>
    natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f2 j (by somega) (by somega), f1 j (by somega) (by somega)])
  rw [hop1 (a + 2 * k) (n - 2 * k) (by somega) (by somega),
    hop1 (b + 2 * k) (m - 2 * k) (by somega) (by somega), hxA2, hxB2] at v2
  have hc0w2 : natOfWindow w2 d (2 * k) = A0 * B0 := by
    rw [← v1, show k + k = 2 * k by somega]
    exact natOfWindow_eq_of_agree (fun j _ _ => f2 j (by somega) (by somega))
  -- the evaluations
  obtain ⟨s3, f3, ea1, ea2, eah⟩ := toomEval_spec' w2 a k (n - 2 * k) s (s + 2 * (k + 1))
    (s + 4 * (k + 1)) (s + 6 * (k + 1)) rfl rfl (by somega) (by somega) (by somega)
    (by rw [s2]; somega)
  generalize toomEval w2 a k (n - 2 * k) s (s + 2 * (k + 1)) (s + 4 * (k + 1))
    (s + 6 * (k + 1)) = w3 at s3 f3 ea1 ea2 eah ⊢
  rw [s2] at s3
  rw [hop2 a k (by somega) (by somega), hop2 (a + k) k (by somega) (by somega),
    hop2 (a + 2 * k) (n - 2 * k) (by somega) (by somega), hxA0, hxA1, hxA2] at ea1 ea2 eah
  have hop3 : ∀ off len, off + len ≤ s → (off + len ≤ d ∨ d + (n + m) ≤ off) →
      natOfWindow w3 off len = natOfWindow w off len := fun off len h1 h2 => by
    rw [← hop2 off len h1 h2]
    exact natOfWindow_eq_of_agree (fun j _ _ => f3 j (by somega) (by somega) (by somega) (by somega))
  obtain ⟨s4, f4, eb1, eb2, ebh⟩ := toomEval_spec' w3 b k (m - 2 * k) (s + (k + 1))
    (s + 3 * (k + 1)) (s + 5 * (k + 1)) (s + 6 * (k + 1)) (by somega) (by somega) (by somega)
    (by somega) (by somega) (by rw [s3]; somega)
  generalize toomEval w3 b k (m - 2 * k) (s + (k + 1)) (s + 3 * (k + 1)) (s + 5 * (k + 1))
    (s + 6 * (k + 1)) = w4 at s4 f4 eb1 eb2 ebh ⊢
  rw [s3] at s4
  rw [hop3 b k (by somega) (by somega), hop3 (b + k) k (by somega) (by somega),
    hop3 (b + 2 * k) (m - 2 * k) (by somega) (by somega), hxB0, hxB1, hxB2] at eb1 eb2 ebh
  have keepA : ∀ off, (off = s ∨ off = s + 2 * (k + 1) ∨ off = s + 4 * (k + 1)) →
      natOfWindow w4 off (k + 1) = natOfWindow w3 off (k + 1) := fun off h =>
    natOfWindow_eq_of_agree (fun j _ _ => f4 j (by somega) (by somega) (by somega) (by somega))
  have ea1' : natOfWindow w4 s (k + 1) = A0 + A1 + A2 := by rw [keepA s (by somega), ea1]
  have ea2' : natOfWindow w4 (s + 2 * (k + 1)) (k + 1) = A0 + 2 * A1 + 4 * A2 := by
    rw [keepA _ (by somega), ea2]
  have eah' : natOfWindow w4 (s + 4 * (k + 1)) (k + 1) = 4 * A0 + 2 * A1 + A2 := by
    rw [keepA _ (by somega), eah]
  have hop4 : ∀ off len, off + len ≤ s → (off + len ≤ d ∨ d + (n + m) ≤ off) →
      natOfWindow w4 off len = natOfWindow w off len := fun off len h1 h2 => by
    rw [← hop3 off len h1 h2]
    exact natOfWindow_eq_of_agree (fun j _ _ => f4 j (by somega) (by somega) (by somega) (by somega))
  -- the three products at 1, 2, ½
  obtain ⟨s5, f5, v5⟩ := hsub w4 r s (s + (k + 1)) (k + 1) (k + 1) (r + 3 * (2 * k + 2))
    ⟨by somega, by somega, by somega, by somega, by rw [s4]; somega, by somega, by somega⟩
  generalize step w4 r s (s + (k + 1)) (k + 1) (k + 1) (r + 3 * (2 * k + 2)) = w5
    at s5 f5 v5 ⊢
  rw [s4] at s5
  rw [ea1', eb1, show k + 1 + (k + 1) = 2 * k + 2 by somega] at v5
  have hw5e : ∀ off len, off + len ≤ r → natOfWindow w5 off len = natOfWindow w4 off len :=
    fun off len h => natOfWindow_eq_of_agree (fun j _ _ => f5 j (by somega) (by somega))
  obtain ⟨s6, f6, v6⟩ := hsub w5 (r + (2 * k + 2)) (s + 2 * (k + 1)) (s + 3 * (k + 1)) (k + 1)
    (k + 1) (r + 3 * (2 * k + 2))
    ⟨by somega, by somega, by somega, by somega, by rw [s5]; somega, by somega, by somega⟩
  generalize step w5 (r + (2 * k + 2)) (s + 2 * (k + 1)) (s + 3 * (k + 1)) (k + 1)
    (k + 1) (r + 3 * (2 * k + 2)) = w6 at s6 f6 v6 ⊢
  rw [s5] at s6
  rw [hw5e _ _ (by somega), hw5e _ _ (by somega), ea2', eb2,
    show k + 1 + (k + 1) = 2 * k + 2 by somega] at v6
  have hw6e : ∀ off len, off + len ≤ r → natOfWindow w6 off len = natOfWindow w4 off len :=
    fun off len h => by
      rw [← hw5e off len h]
      exact natOfWindow_eq_of_agree (fun j _ _ => f6 j (by somega) (by somega))
  obtain ⟨s7, f7, v7⟩ := hsub w6 (r + 2 * (2 * k + 2)) (s + 4 * (k + 1)) (s + 5 * (k + 1)) (k + 1)
    (k + 1) (r + 3 * (2 * k + 2))
    ⟨by somega, by somega, by somega, by somega, by rw [s6]; somega, by somega,
      by somega⟩
  generalize step w6 (r + 2 * (2 * k + 2)) (s + 4 * (k + 1)) (s + 5 * (k + 1)) (k + 1)
    (k + 1) (r + 3 * (2 * k + 2)) = w7 at s7 f7 v7 ⊢
  rw [hw6e _ _ (by somega), hw6e _ _ (by somega), eah', ebh,
    show k + 1 + (k + 1) = 2 * k + 2 by somega] at v7
  have hw7e : ∀ off len, off + len ≤ r → natOfWindow w7 off len = natOfWindow w4 off len :=
    fun off len h => by
      rw [← hw6e off len h]
      exact natOfWindow_eq_of_agree (fun j _ _ => f7 j (by somega) (by somega))
  have hr1 : natOfWindow w7 r (2 * k + 2) = (A0 + A1 + A2) * (B0 + B1 + B2) := by
    rw [← v5]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f7 j (by somega) (by somega), f6 j (by somega) (by somega)])
  have hr2 : natOfWindow w7 (r + (2 * k + 2)) (2 * k + 2) =
      (A0 + 2 * A1 + 4 * A2) * (B0 + 2 * B1 + 4 * B2) := by
    rw [← v6]; exact natOfWindow_eq_of_agree (fun j _ _ => f7 j (by somega) (by somega))
  rw [(toom_ident A0 A1 A2 B0 B1 B2 X).1] at hr1
  rw [(toom_ident A0 A1 A2 B0 B1 B2 X).2.1] at hr2
  rw [(toom_ident A0 A1 A2 B0 B1 B2 X).2.2.1] at v7
  have keep24 : ∀ off len, off + len ≤ s → natOfWindow w4 off len = natOfWindow w2 off len :=
    fun off len h => natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f4 j (by somega) (by somega) (by somega) (by somega),
        f3 j (by somega) (by somega) (by somega) (by somega)])
  have hc0w7 : natOfWindow w7 d (2 * k) = A0 * B0 := by
    rw [hw7e d (2 * k) (by somega), keep24 d (2 * k) (by somega), hc0w2]
  have hc4w7 : natOfWindow w7 (d + 4 * k) (n - 2 * k + (m - 2 * k)) = A2 * B2 := by
    rw [hw7e _ _ (by somega), keep24 _ _ (by somega), v2]
  exact toomNode_finish w w7 d a b n m s k r X A0 A1 A2 B0 B1 B2
    (by rw [s7, s6])
    (fun j hj1 hj2 => by
      clear hda hdb
      have jr : j < r + 3 * (2 * k + 2) := by somega
      have js6 : j < s + 6 * (k + 1) ∨ s + 6 * (k + 1) + (k + 1) ≤ j := Or.inl (by somega)
      rw [f7 j jr (Or.inl (by somega)), f6 j jr (Or.inl (by somega)),
        f5 j jr (Or.inl (by somega)),
        f4 j (Or.inl (by somega)) (Or.inl (by somega)) (Or.inl (by somega)) js6,
        f3 j (Or.inl hj1) (Or.inl (by somega)) (Or.inl (by somega)) js6,
        f2 j hj1 (by somega), f1 j hj1 (by somega)])
    hr hX hpos hk1 hn3 hnm ck hd cs hA0 hA1 hA2 hB0 hB1 hB2 hla hlb
    hxA0 hxA1 hxA2 hxB0 hxB1 hxB2 hc0w7 hc4w7 hr1 hr2 v7

/-! ## The product -/

set_option maxHeartbeats 1000000 in
private theorem mulTWFuel_post (t2 t3 : Nat) : ∀ (fuel : Nat) (w : Array UInt64) (d a b n m s : Nat),
    MulPre w d a b n m s → MulPost w (mulTWFuel t2 t3 fuel w d a b n m s) d a b n m s := by
  intro fuel
  induction fuel with
  | zero => intro w d a b n m s hp; exact mulBaseW_post w d a b n m s hp
  | succ fuel ih =>
    intro w d a b n m s hp
    have hp0 := hp
    obtain ⟨hm0, hd, ha, hb, hs, hda, hdb⟩ := hp0
    rw [mulTWFuel]
    by_cases c1 : n < m ∨ m < 2 ∨ m < t2
    · rw [ite_eq_left (by simp only [Bool.or_eq_true, decide_eq_true_eq]; somega)]
      exact mulBaseW_post w d a b n m s hp
    rw [ite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq]; somega)]
    have hnm : m ≤ n := by somega
    have hm2 : 2 ≤ m := by somega
    by_cases cT : t3 ≤ m ∧ 2 * ((n + 2) / 3) < m ∧ s + 13 * ((n + 2) / 3) + 13 ≤ w.size
    · rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; somega)]
      dsimp only
      obtain ⟨_, ck, cs⟩ := cT
      exact toomNode_post (mulTWFuel t2 t3 fuel) w d a b n m s ((n + 2) / 3) ih hp hnm rfl ck cs
    rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; somega)]
    by_cases c2 : (n + 1) / 2 < m
    · rw [ite_eq_left c2]
      by_cases c3 : s + 4 * ((n + 1) / 2) + 1 ≤ w.size
      · rw [ite_eq_left c3]
        dsimp only
        generalize hh : (n + 1) / 2 = h at c2 c3 ⊢
        have hh1 : 1 ≤ h := by somega
        have hn2 : n ≤ 2 * h := by somega
        have hhn : h ≤ n := by somega
        obtain ⟨s1, f1, v1⟩ := ih w d a b h h s
          ⟨by somega, by somega, by somega, by somega, hs, by somega, by somega⟩
        generalize mulTWFuel t2 t3 fuel w d a b h h s = w1 at s1 f1 v1 ⊢
        obtain ⟨s2, f2, v2⟩ := ih w1 (d + 2 * h) (a + h) (b + h) (n - h) (m - h) s
          ⟨by somega, by somega, by somega, by somega, by rw [s1]; exact hs, by somega, by somega⟩
        generalize mulTWFuel t2 t3 fuel w1 (d + 2 * h) (a + h) (b + h) (n - h) (m - h) s = w2
          at s2 f2 v2 ⊢
        obtain ⟨s3, f3, v3a, v3b⟩ := karaDiffs_spec w2 a b h (n - h) (m - h) s (by somega) (by somega)
          (by somega) (by somega) (by rw [s2, s1]; somega)
        generalize karaDiffs w2 a b h (n - h) (m - h) s = w3 at s3 f3 v3a v3b ⊢
        obtain ⟨s4, f4, v4⟩ := ih w3 (s + 2 * h + 1) s (s + h) h h (s + 4 * h + 1)
          ⟨by somega, by somega, by somega, by somega, by rw [s3, s2, s1]; somega, by somega, by somega⟩
        generalize mulTWFuel t2 t3 fuel w3 (s + 2 * h + 1) s (s + h) h h (s + 4 * h + 1) = w4
          at s4 f4 v4 ⊢
        have hfr : ∀ j, j < s → (j < d ∨ d + (n + m) ≤ j) → limbAt w4 j = limbAt w j := by
          intro j hj1 hj2
          rw [f4 j (by somega) (by somega), f3 j (by somega), f2 j hj1 (by somega), f1 j hj1 (by somega)]
        have hop : ∀ (off len : Nat), off + len ≤ s → (off + len ≤ d ∨ d + (n + m) ≤ off) →
            natOfWindow w4 off len = natOfWindow w off len := fun off len h1 h2 =>
          natOfWindow_eq_of_agree (fun j _ _ => hfr j (by somega) (by somega))
        have hw1w : ∀ (off len : Nat), off + len ≤ s → (off + len ≤ d ∨ d + (n + m) ≤ off) →
            natOfWindow w1 off len = natOfWindow w off len := fun off len h1 h2 =>
          natOfWindow_eq_of_agree (fun j _ _ => f1 j (by somega) (by somega))
        have hw2w : ∀ (off len : Nat), off + len ≤ s → (off + len ≤ d ∨ d + (n + m) ≤ off) →
            natOfWindow w2 off len = natOfWindow w off len := fun off len h1 h2 =>
          natOfWindow_eq_of_agree (fun j _ _ => by
            rw [f2 j (by somega) (by somega), f1 j (by somega) (by somega)])
        have hz0 : natOfWindow w4 d (2 * h) = natOfWindow w4 a h * natOfWindow w4 b h := by
          have e1 : natOfWindow w4 d (2 * h) = natOfWindow w1 d (2 * h) :=
            natOfWindow_eq_of_agree (fun j _ _ => by
              rw [f4 j (by somega) (by somega), f3 j (by somega), f2 j (by somega) (by somega)])
          have e2 : h + h = 2 * h := by somega
          rw [e1, ← e2, v1, hop a h (by somega) (by somega), hop b h (by somega) (by somega)]
        have hz2 : natOfWindow w4 (d + 2 * h) (n - h + (m - h)) =
            natOfWindow w4 (a + h) (n - h) * natOfWindow w4 (b + h) (m - h) := by
          have e1 : natOfWindow w4 (d + 2 * h) (n - h + (m - h)) =
              natOfWindow w2 (d + 2 * h) (n - h + (m - h)) :=
            natOfWindow_eq_of_agree (fun j _ _ => by
              rw [f4 j (by somega) (by somega), f3 j (by somega)])
          rw [e1, v2, hw1w (a + h) (n - h) (by somega) (by somega),
            hw1w (b + h) (m - h) (by somega) (by somega), hop (a + h) (n - h) (by somega) (by somega),
            hop (b + h) (m - h) (by somega) (by somega)]
        have hM : natOfWindow w4 (s + 2 * h + 1) (2 * h) =
            adiff (natOfWindow w4 a h) (natOfWindow w4 (a + h) (n - h)) *
              adiff (natOfWindow w4 b h) (natOfWindow w4 (b + h) (m - h)) := by
          have e2 : h + h = 2 * h := by somega
          rw [e2] at v4
          rw [v4, v3a, v3b, hw2w a h (by somega) (by somega),
            hw2w (a + h) (n - h) (by somega) (by somega), hw2w b h (by somega) (by somega),
            hw2w (b + h) (m - h) (by somega) (by somega), hop a h (by somega) (by somega),
            hop (a + h) (n - h) (by somega) (by somega), hop b h (by somega) (by somega),
            hop (b + h) (m - h) (by somega) (by somega)]
        obtain ⟨s5, f5, v5⟩ := karaCombine_spec w4 d a b n m s h hh hnm c2 hd (by somega) (by somega)
          (by rw [s4, s3, s2, s1]; exact c3) hz0 hz2 hM
        refine ⟨by rw [s5, s4, s3, s2, s1], ?_, ?_⟩
        · intro j hj1 hj2
          rw [f5 j hj1 hj2, hfr j hj1 hj2]
        · rw [v5, hop a n (by somega) (by somega), hop b m (by somega) (by somega)]
      · rw [ite_eq_right c3]
        exact mulBaseW_post w d a b n m s hp
    · rw [ite_eq_right c2]
      by_cases c3 : s + 2 * m ≤ w.size
      · rw [ite_eq_left c3]
        dsimp only
        have hmn : m < n := by somega
        have h1 : MulPost w (if m ≤ n - m then mulTWFuel t2 t3 fuel w (d + m) (a + m) b (n - m) m s
            else mulTWFuel t2 t3 fuel w (d + m) b (a + m) m (n - m) s) (d + m) (a + m) b (n - m) m s := by
          by_cases c4 : m ≤ n - m
          · rw [ite_eq_left c4]
            exact ih w (d + m) (a + m) b (n - m) m s
              ⟨by somega, by somega, by somega, by somega, hs, by somega, by somega⟩
          · rw [ite_eq_right c4]
            obtain ⟨t1, t2', t3'⟩ := ih w (d + m) b (a + m) m (n - m) s
              ⟨by somega, by somega, by somega, by somega, hs, by somega, by somega⟩
            refine ⟨t1, fun j hj1 hj2 => t2' j hj1 (by somega), ?_⟩
            rw [Nat.add_comm (n - m) m, t3', Nat.mul_comm]
        obtain ⟨s1, f1, v1⟩ := h1
        generalize (if m ≤ n - m then mulTWFuel t2 t3 fuel w (d + m) (a + m) b (n - m) m s
            else mulTWFuel t2 t3 fuel w (d + m) b (a + m) m (n - m) s) = w1 at s1 f1 v1 ⊢
        obtain ⟨s2, f2, v2⟩ := ih w1 s a b m m (s + 2 * m)
          ⟨by somega, by somega, by somega, by somega, by rw [s1]; somega, by somega, by somega⟩
        generalize mulTWFuel t2 t3 fuel w1 s a b m m (s + 2 * m) = w2 at s2 f2 v2 ⊢
        have hw1w : ∀ (off len : Nat), off + len ≤ s → (off + len ≤ d ∨ d + (n + m) ≤ off) →
            natOfWindow w1 off len = natOfWindow w off len := fun off len h1 h2 =>
          natOfWindow_eq_of_agree (fun j _ _ => f1 j (by somega) (by somega))
        have hX : natOfWindow w2 (d + m) n = natOfWindow w (a + m) (n - m) * natOfWindow w b m := by
          have e1 : natOfWindow w2 (d + m) n = natOfWindow w1 (d + m) n :=
            natOfWindow_eq_of_agree (fun j _ _ => f2 j (by somega) (by somega))
          have e2 : n - m + m = n := by somega
          rw [e2] at v1
          rw [e1, v1]
        have hY : natOfWindow w2 s (2 * m) = natOfWindow w a m * natOfWindow w b m := by
          have e2 : m + m = 2 * m := by somega
          rw [← e2, v2, hw1w a m (by somega) (by somega), hw1w b m (by somega) (by somega)]
        have hAsplit := natOfWindow_add w a m (n - m)
        have e3 : m + (n - m) = n := by somega
        rw [e3] at hAsplit
        have hAB : natOfWindow w a n * natOfWindow w b m < (2 ^ 64) ^ (n + m) :=
          mul_lt_pow _ _ n m (natOfWindow_lt w a n) (natOfWindow_lt w b m)
        have hval : natOfWindow w2 s (2 * m) + (2 ^ 64) ^ m * natOfWindow w2 (d + m) n =
            natOfWindow w a n * natOfWindow w b m := by
          rw [hX, hY, hAsplit, Nat.add_mul, Nat.mul_assoc]
        obtain ⟨s3, f3, v3⟩ := blockCombine_spec w2 d n m s (by somega) hd
          (by rw [s2, s1]; somega) (by rw [hval]; exact hAB)
        refine ⟨by rw [s3, s2, s1], ?_, ?_⟩
        · intro j hj1 hj2
          rw [f3 j hj2, f2 j (by somega) (by somega), f1 j hj1 (by somega)]
        · rw [v3, hval]
      · rw [ite_eq_right c3]
        exact mulBaseW_post w d a b n m s hp

/-- **Toom-3 (with Karatsuba) multiplies**, for all thresholds. -/
theorem mulTW_post (t2 t3 : Nat) (_K : Nat) (w : Array UInt64) (d a b n m s : Nat) (_hK : n + m < _K)
    (hp : MulPre w d a b n m s) : MulPost w (mulTW t2 t3 w d a b n m s) d a b n m s :=
  mulTWFuel_post t2 t3 (n + m) w d a b n m s hp

/-- **Toom-3 (with Karatsuba) multiplies** (`mulTWFuel_post` at `n + m`). -/
theorem mulTW_spec (t2 t3 : Nat) (w : Array UInt64) (d a b n m s : Nat) (hp : MulPre w d a b n m s) :
    MulPost w (mulTW t2 t3 w d a b n m s) d a b n m s :=
  mulTWFuel_post t2 t3 (n + m) w d a b n m s hp

end IxMP.Mpn
