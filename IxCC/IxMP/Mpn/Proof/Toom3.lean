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
  refine ⟨by grind, by grind, by grind, by grind⟩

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
  obtain ⟨s1, f1, _, v1⟩ := addW_spec k w e1 a (a + k) (a + k) 0 rfl (by decide) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  generalize hw1 : addW w e1 a (a + k) (a + k) 0 = w1 at s1 f1 v1 ⊢
  have op1 : ∀ off len, off + len ≤ e1 → natOfWindow w1 off len = natOfWindow w off len :=
    fun off len h => natOfWindow_eq_of_agree (fun j _ _ => f1 j (by omega))
  rw [UInt64.toNat_zero, Nat.add_zero, Nat.mul_comm] at v1
  rw [← natOfWindow_succ_high] at v1
  -- 2: e1 += x₂
  have hA2w1 := op1 (a + 2 * k) l (by omega)
  obtain ⟨s2, f2, v2⟩ := addInW_exact l w1 e1 (a + 2 * k) (a + 2 * k + l) (e1 + k + 1) (k + 1)
    rfl (by omega) (by omega) (by rw [s1]; omega) (by rw [s1]; omega) (by omega)
    (by rw [v1, hA2w1]; omega)
  generalize hw2 : addInW w1 e1 (a + 2 * k) (a + 2 * k + l) (e1 + k + 1) 0 = w2 at s2 f2 v2 ⊢
  rw [v1, hA2w1] at v2
  have op2 : ∀ off len, off + len ≤ e1 → natOfWindow w2 off len = natOfWindow w off len :=
    fun off len h => by
      rw [← op1 off len h]; exact natOfWindow_eq_of_agree (fun j _ _ => f2 j (by omega))
  -- 3: e2 := 2 x₁
  obtain ⟨s3, f3, v3⟩ := lshW_exact k w2 e2 (a + k) (a + 2 * k) 1 (by omega) (by decide)
    (by rw [s2, s1]; omega) (by rw [s2, s1]; omega) (by omega)
  generalize hw3 : lshW w2 e2 (a + k) (a + 2 * k) 1 0 = w3 at s3 f3 v3 ⊢
  rw [op2 (a + k) k (by omega), h1] at v3
  -- 4: t := 4 x₂
  obtain ⟨s4, f4, v4⟩ := lshW_exact l w3 t (a + 2 * k) (a + 2 * k + l) 2 rfl (by decide)
    (by rw [s3, s2, s1]; omega) (by rw [s3, s2, s1]; omega) (by omega)
  generalize hw4 : lshW w3 t (a + 2 * k) (a + 2 * k + l) 2 0 = w4 at s4 f4 v4 ⊢
  have hx2' : natOfWindow w3 (a + 2 * k) l = natOfWindow w (a + 2 * k) l := by
    rw [← op2 (a + 2 * k) l (by omega)]
    exact natOfWindow_eq_of_agree (fun j _ _ => f3 j (by omega))
  rw [hx2', h2] at v4
  -- 5: e2 += 4 x₂
  have he2v4 : natOfWindow w4 e2 (k + 1) = natOfWindow w (a + k) k * 2 ^ 1 := by
    rw [← v3]; exact natOfWindow_eq_of_agree (fun j _ _ => f4 j (by omega))
  obtain ⟨s5, f5, v5⟩ := addInW_exact (l + 1) w4 e2 t (t + l + 1) (e2 + k + 1) (k + 1)
    (by omega) (by omega) (by omega) (by rw [s4, s3, s2, s1]; omega) (by rw [s4, s3, s2, s1]; omega)
    (by omega) (by rw [he2v4, v4]; omega)
  generalize hw5 : addInW w4 e2 t (t + l + 1) (e2 + k + 1) 0 = w5 at s5 f5 v5 ⊢
  rw [he2v4, v4] at v5
  have op5 : ∀ off len, off + len ≤ e1 → natOfWindow w5 off len = natOfWindow w off len :=
    fun off len h => by
      rw [← op2 off len h]
      exact natOfWindow_eq_of_agree (fun j _ _ => by
        rw [f5 j (by omega), f4 j (by omega), f3 j (by omega)])
  -- 6: e2 += x₀
  have hA0w5 := op5 a k (by omega)
  obtain ⟨s6, f6, v6⟩ := addInW_exact k w5 e2 a (a + k) (e2 + k + 1) (k + 1) rfl (by omega)
    (by omega) (by rw [s5, s4, s3, s2, s1]; omega) (by rw [s5, s4, s3, s2, s1]; omega) (by omega)
    (by rw [v5, hA0w5]; omega)
  generalize hw6 : addInW w5 e2 a (a + k) (e2 + k + 1) 0 = w6 at s6 f6 v6 ⊢
  rw [v5, hA0w5] at v6
  have op6 : ∀ off len, off + len ≤ e1 → natOfWindow w6 off len = natOfWindow w off len :=
    fun off len h => by
      rw [← op5 off len h]; exact natOfWindow_eq_of_agree (fun j _ _ => f6 j (by omega))
  -- 7: eh := 4 x₀
  obtain ⟨s7, f7, v7⟩ := lshW_exact k w6 eh a (a + k) 2 rfl (by decide)
    (by rw [s6, s5, s4, s3, s2, s1]; omega) (by rw [s6, s5, s4, s3, s2, s1]; omega) (by omega)
  generalize hw7 : lshW w6 eh a (a + k) 2 0 = w7 at s7 f7 v7 ⊢
  rw [op6 a k (by omega), h2] at v7
  -- 8: t := 2 x₁
  obtain ⟨s8, f8, v8⟩ := lshW_exact k w7 t (a + k) (a + 2 * k) 1 (by omega) (by decide)
    (by rw [s7, s6, s5, s4, s3, s2, s1]; omega) (by rw [s7, s6, s5, s4, s3, s2, s1]; omega)
    (by omega)
  generalize hw8 : lshW w7 t (a + k) (a + 2 * k) 1 0 = w8 at s8 f8 v8 ⊢
  have hx1' : natOfWindow w7 (a + k) k = natOfWindow w (a + k) k := by
    rw [← op6 (a + k) k (by omega)]
    exact natOfWindow_eq_of_agree (fun j _ _ => f7 j (by omega))
  rw [hx1', h1] at v8
  -- 9: eh += 2 x₁
  have hehv8 : natOfWindow w8 eh (k + 1) = natOfWindow w a k * 2 ^ 2 := by
    rw [← v7]; exact natOfWindow_eq_of_agree (fun j _ _ => f8 j (by omega))
  obtain ⟨s9, f9, v9⟩ := addInW_exact (k + 1) w8 eh t (t + k + 1) (eh + k + 1) (k + 1)
    (by omega) (by omega) (by omega) (by rw [s8, s7, s6, s5, s4, s3, s2, s1]; omega)
    (by rw [s8, s7, s6, s5, s4, s3, s2, s1]; omega) (by omega) (by rw [hehv8, v8]; omega)
  generalize hw9 : addInW w8 eh t (t + k + 1) (eh + k + 1) 0 = w9 at s9 f9 v9 ⊢
  rw [hehv8, v8] at v9
  -- 10: eh += x₂
  have hx2'' : natOfWindow w9 (a + 2 * k) l = natOfWindow w (a + 2 * k) l := by
    rw [← op6 (a + 2 * k) l (by omega)]
    exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f9 j (by omega), f8 j (by omega), f7 j (by omega)])
  obtain ⟨s10, f10, v10⟩ := addInW_exact l w9 eh (a + 2 * k) (a + 2 * k + l) (eh + k + 1) (k + 1)
    rfl (by omega) (by omega) (by rw [s9, s8, s7, s6, s5, s4, s3, s2, s1]; omega)
    (by rw [s9, s8, s7, s6, s5, s4, s3, s2, s1]; omega) (by omega) (by rw [v9, hx2'']; omega)
  generalize hw10 : addInW w9 eh (a + 2 * k) (a + 2 * k + l) (eh + k + 1) 0 = r at s10 f10 v10 ⊢
  rw [v9, hx2''] at v10
  refine ⟨by rw [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1], ?_, ?_, ?_, ?_⟩
  · intro j hj1 hj2 hj3 hj4
    rw [f10 j (by omega), f9 j (by omega), f8 j (by omega), f7 j (by omega), f6 j (by omega),
      f5 j (by omega), f4 j (by omega), f3 j (by omega), f2 j (by omega), f1 j (by omega)]
  · have e1v : natOfWindow r e1 (k + 1) = natOfWindow w2 e1 (k + 1) :=
      natOfWindow_eq_of_agree (fun j _ _ => by
        rw [f10 j (by omega), f9 j (by omega), f8 j (by omega), f7 j (by omega), f6 j (by omega),
          f5 j (by omega), f4 j (by omega), f3 j (by omega)])
    rw [e1v, v2]
  · have e2v : natOfWindow r e2 (k + 1) = natOfWindow w6 e2 (k + 1) :=
      natOfWindow_eq_of_agree (fun j _ _ => by
        rw [f10 j (by omega), f9 j (by omega), f8 j (by omega), f7 j (by omega)])
    rw [e2v, v6]
    omega
  · rw [v10]
    omega

/-! ## The interpolation -/

set_option maxHeartbeats 1000000 in
/-- **`toomInterp` interpolates**: with `c₀` in `w[d, 2k)`, `c₄` in `w[d + 4k, l4)` and `r₁, r₂, rₕ` (the
values at `1`, `2`, `½` scaled) in `w[r, p)`, `w[r + p, p)`, `w[r + 2p, p)` (`p = 2k + 2`), it leaves `c₁`
in `w[r, p)`, `c₃` in `w[r + p, p)` and `c₂` in `w[t1 + p + 1, p)`, writing only `w[t1, t1 + 2p + 2)` and
`w[r, r + 3p)`. Every intermediate value is a non-negative combination of the `cᵢ`, so every in-place
subtraction is exact. -/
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
  dsimp only
  generalize hp : 2 * k + 2 = p at *
  generalize hR2 : r + p = R2 at *
  generalize hRH : r + 2 * p = RH at *
  generalize hC4 : d + 4 * k = C4 at *
  generalize hT2 : t1 + p + 1 = T2 at *
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have h3 : (3 : UInt64).toNat = 3 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  -- 1, 2: r₁ − c₀ − c₄ = s₁
  obtain ⟨s1, f1, v1⟩ := subInW_exact (2 * k) w r d (d + 2 * k) R2 p rfl (by omega) (by omega)
    (by omega) (by omega) (by omega) (by rw [hc0, hr1]; omega)
  generalize hw1 : subInW w r d (d + 2 * k) R2 0 = w1 at s1 f1 v1 ⊢
  rw [hc0, hr1] at v1
  have hc4' : natOfWindow w1 C4 l4 = c4 := by
    rw [← hc4]; exact natOfWindow_eq_of_agree (fun j _ _ => f1 j (by omega))
  obtain ⟨s2, f2, v2⟩ := subInW_exact l4 w1 r C4 (C4 + l4) R2 p rfl (by omega) (by omega)
    (by rw [s1]; omega) (by rw [s1]; omega) (by omega) (by rw [hc4', v1]; omega)
  generalize hw2 : subInW w1 r C4 (C4 + l4) R2 0 = w2 at s2 f2 v2 ⊢
  rw [hc4', v1] at v2
  -- the windows below `t1` (c₀, c₄) never change; neither do r₂, rₕ until they are written
  have keep2 : ∀ off len, (off + len ≤ t1 ∨ r + p ≤ off) →
      natOfWindow w2 off len = natOfWindow w off len := fun off len h =>
    natOfWindow_eq_of_agree (fun j _ _ => by rw [f2 j (by omega), f1 j (by omega)])
  -- 3: t1 := 16 c₄
  obtain ⟨s3, f3, v3⟩ := lshW_exact l4 w2 t1 C4 (C4 + l4) 4 rfl (by decide)
    (by rw [s2, s1]; omega) (by rw [s2, s1]; omega) (by omega)
  generalize hw3 : lshW w2 t1 C4 (C4 + l4) 4 0 = w3 at s3 f3 v3 ⊢
  rw [keep2 C4 l4 (by omega), hc4, h4] at v3
  -- 4, 5: r₂ − c₀ − 16 c₄ = s₂
  have hr2' : natOfWindow w3 R2 p = c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 := by
    rw [← hr2, ← keep2 R2 p (by omega)]
    exact natOfWindow_eq_of_agree (fun j _ _ => f3 j (by omega))
  have hc0' : natOfWindow w3 d (2 * k) = c0 := by
    rw [← hc0, ← keep2 d (2 * k) (by omega)]
    exact natOfWindow_eq_of_agree (fun j _ _ => f3 j (by omega))
  obtain ⟨s4, f4, v4⟩ := subInW_exact (2 * k) w3 R2 d (d + 2 * k) (R2 + p) p rfl rfl (by omega)
    (by rw [s3, s2, s1]; omega) (by rw [s3, s2, s1]; omega) (by omega) (by rw [hc0', hr2']; omega)
  generalize hw4 : subInW w3 R2 d (d + 2 * k) (R2 + p) 0 = w4 at s4 f4 v4 ⊢
  rw [hc0', hr2'] at v4
  have h16c4 : natOfWindow w4 t1 (l4 + 1) = c4 * 2 ^ 4 := by
    rw [← v3]; exact natOfWindow_eq_of_agree (fun j _ _ => f4 j (by omega))
  obtain ⟨s5, f5, v5⟩ := subInW_exact (l4 + 1) w4 R2 t1 (t1 + l4 + 1) (R2 + p) p (by omega) rfl
    (by omega) (by rw [s4, s3, s2, s1]; omega) (by rw [s4, s3, s2, s1]; omega) (by omega)
    (by rw [h16c4, v4]; omega)
  generalize hw5 : subInW w4 R2 t1 (t1 + l4 + 1) (R2 + p) 0 = w5 at s5 f5 v5 ⊢
  rw [h16c4, v4] at v5
  -- 6: t1 := 16 c₀
  have hc0'' : natOfWindow w5 d (2 * k) = c0 := by
    rw [← hc0', ]
    exact natOfWindow_eq_of_agree (fun j _ _ => by rw [f5 j (by omega), f4 j (by omega)])
  obtain ⟨s6, f6, v6⟩ := lshW_exact (2 * k) w5 t1 d (d + 2 * k) 4 rfl (by decide)
    (by rw [s5, s4, s3, s2, s1]; omega) (by rw [s5, s4, s3, s2, s1]; omega) (by omega)
  generalize hw6 : lshW w5 t1 d (d + 2 * k) 4 0 = w6 at s6 f6 v6 ⊢
  rw [hc0'', h4] at v6
  -- 7, 8: rₕ − 16 c₀ − c₄ = sₕ
  have hrh' : natOfWindow w6 RH p = 16 * c0 + 8 * c1 + 4 * c2 + 2 * c3 + c4 := by
    rw [← hrh, ← keep2 RH p (by omega)]
    exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f6 j (by omega), f5 j (by omega), f4 j (by omega), f3 j (by omega)])
  obtain ⟨s7, f7, v7⟩ := subInW_exact (2 * k + 1) w6 RH t1 (t1 + 2 * k + 1) (RH + p) p (by omega) rfl
    (by omega) (by rw [s6, s5, s4, s3, s2, s1]; omega) (by rw [s6, s5, s4, s3, s2, s1]; omega)
    (by omega) (by rw [v6, hrh']; omega)
  generalize hw7 : subInW w6 RH t1 (t1 + 2 * k + 1) (RH + p) 0 = w7 at s7 f7 v7 ⊢
  rw [v6, hrh'] at v7
  have hc4'' : natOfWindow w7 C4 l4 = c4 := by
    rw [← hc4, ← keep2 C4 l4 (by omega)]
    exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f7 j (by omega), f6 j (by omega), f5 j (by omega), f4 j (by omega), f3 j (by omega)])
  obtain ⟨s8, f8, v8⟩ := subInW_exact l4 w7 RH C4 (C4 + l4) (RH + p) p rfl rfl (by omega)
    (by rw [s7, s6, s5, s4, s3, s2, s1]; omega) (by rw [s7, s6, s5, s4, s3, s2, s1]; omega)
    (by omega) (by rw [hc4'', v7]; omega)
  generalize hw8 : subInW w7 RH C4 (C4 + l4) (RH + p) 0 = w8 at s8 f8 v8 ⊢
  rw [hc4'', v7] at v8
  -- 9, 10, 11: u = (s₂ − 2 s₁) / 2
  have hs1 : natOfWindow w8 r p = c1 + c2 + c3 := by
    have e : natOfWindow w8 r p = natOfWindow w2 r p := natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f8 j (by omega), f7 j (by omega), f6 j (by omega), f5 j (by omega), f4 j (by omega),
        f3 j (by omega)])
    rw [e, v2]; omega
  obtain ⟨s9, f9, v9⟩ := lshW_exact p w8 t1 r R2 1 (by omega) (by decide)
    (by rw [s8, s7, s6, s5, s4, s3, s2, s1]; omega) (by rw [s8, s7, s6, s5, s4, s3, s2, s1]; omega)
    (by omega)
  generalize hw9 : lshW w8 t1 r R2 1 0 = w9 at s9 f9 v9 ⊢
  rw [hs1, h1] at v9
  have v9' : natOfWindow w9 t1 p = (c1 + c2 + c3) * 2 := by
    rw [natOfWindow_low_of_lt w9 t1 p (p + 1) (by omega) (by rw [v9]; omega), v9, Nat.pow_one]
  have hs2 : natOfWindow w9 R2 p = 2 * c1 + 4 * c2 + 8 * c3 := by
    have e : natOfWindow w9 R2 p = natOfWindow w5 R2 p := natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f9 j (by omega), f8 j (by omega), f7 j (by omega), f6 j (by omega)])
    rw [e, v5]; omega
  obtain ⟨s10, f10, v10⟩ := subInW_exact p w9 R2 t1 (t1 + p) (R2 + p) p rfl rfl (Nat.le_refl p)
    (by rw [s9, s8, s7, s6, s5, s4, s3, s2, s1]; omega)
    (by rw [s9, s8, s7, s6, s5, s4, s3, s2, s1]; omega) (by omega) (by rw [v9', hs2]; omega)
  generalize hw10 : subInW w9 R2 t1 (t1 + p) (R2 + p) 0 = w10 at s10 f10 v10 ⊢
  rw [v9', hs2] at v10
  obtain ⟨s11, f11, v11⟩ := rshInW_spec p w10 R2 (R2 + p) 1 rfl (by decide)
    (by rw [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]; omega)
  generalize hw11 : rshInW w10 R2 (R2 + p) 1 = w11 at s11 f11 v11 ⊢
  rw [v10, h1, Nat.pow_one] at v11
  have hU : natOfWindow w11 R2 p = c2 + 3 * c3 := by rw [v11]; omega
  -- 12, 13, 14: v = (8 s₁ − sₕ) / 2
  have hs1' : natOfWindow w11 r p = c1 + c2 + c3 := by
    rw [← hs1]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f11 j (by omega), f10 j (by omega), f9 j (by omega)])
  obtain ⟨s12, f12, v12⟩ := lshW_exact p w11 T2 r R2 3 (by omega) (by decide)
    (by rw [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]; omega)
    (by rw [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]; omega) (by omega)
  generalize hw12 : lshW w11 T2 r R2 3 0 = w12 at s12 f12 v12 ⊢
  rw [hs1', h3] at v12
  have v12' : natOfWindow w12 T2 p = 8 * (c1 + c2 + c3) := by
    rw [natOfWindow_low_of_lt w12 T2 p (p + 1) (by omega) (by rw [v12]; omega), v12]; omega
  have hsh : natOfWindow w12 RH p = 8 * c1 + 4 * c2 + 2 * c3 := by
    have e : natOfWindow w12 RH p = natOfWindow w8 RH p := natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f12 j (by omega), f11 j (by omega), f10 j (by omega), f9 j (by omega)])
    rw [e, v8]; omega
  obtain ⟨s13, f13, v13⟩ := subInW_exact p w12 T2 RH (RH + p) (T2 + p) p rfl rfl (Nat.le_refl p)
    (by rw [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]; omega)
    (by rw [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]; omega) (by omega)
    (by rw [v12', hsh]; omega)
  generalize hw13 : subInW w12 T2 RH (RH + p) (T2 + p) 0 = w13 at s13 f13 v13 ⊢
  rw [v12', hsh] at v13
  obtain ⟨s14, f14, v14⟩ := rshInW_spec p w13 T2 (T2 + p) 1 rfl (by decide)
    (by rw [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]; omega)
  generalize hw14 : rshInW w13 T2 (T2 + p) 1 = w14 at s14 f14 v14 ⊢
  rw [v13, h1, Nat.pow_one] at v14
  have hV : natOfWindow w14 T2 p = 2 * c2 + 3 * c3 := by rw [v14]; omega
  -- 15: c₂ = v − u
  have hU' : natOfWindow w14 R2 p = c2 + 3 * c3 := by
    rw [← hU]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f14 j (by omega), f13 j (by omega), f12 j (by omega)])
  obtain ⟨s15, f15, v15⟩ := subInW_exact p w14 T2 R2 (R2 + p) (T2 + p) p rfl rfl (Nat.le_refl p)
    (by rw [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]; omega)
    (by rw [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]; omega) (by omega)
    (by rw [hU', hV]; omega)
  generalize hw15 : subInW w14 T2 R2 (R2 + p) (T2 + p) 0 = w15 at s15 f15 v15 ⊢
  rw [hU', hV] at v15
  have hC2 : natOfWindow w15 T2 p = c2 := by rw [v15]; omega
  -- 16, 17: c₃ = (u − c₂) / 3
  have hU'' : natOfWindow w15 R2 p = c2 + 3 * c3 := by
    rw [← hU']; exact natOfWindow_eq_of_agree (fun j _ _ => f15 j (by omega))
  obtain ⟨s16, f16, v16⟩ := subInW_exact p w15 R2 T2 (T2 + p) (R2 + p) p rfl rfl (Nat.le_refl p)
    (by rw [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]; omega)
    (by rw [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]; omega) (by omega)
    (by rw [hC2, hU'']; omega)
  generalize hw16 : subInW w15 R2 T2 (T2 + p) (R2 + p) 0 = w16 at s16 f16 v16 ⊢
  rw [hC2, hU''] at v16
  obtain ⟨s17, f17, v17⟩ := divExact3InW_spec p w16 R2 (R2 + p) rfl
    (by rw [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]; omega)
    (by rw [v16]; omega)
  generalize hw17 : divExact3InW w16 R2 (R2 + p) = w17 at s17 f17 v17 ⊢
  rw [v16] at v17
  have hC3 : natOfWindow w17 R2 p = c3 := by omega
  -- 18, 19: c₁ = s₁ − c₂ − c₃
  have hs1'' : natOfWindow w17 r p = c1 + c2 + c3 := by
    rw [← hs1']; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f17 j (by omega), f16 j (by omega), f15 j (by omega), f14 j (by omega),
        f13 j (by omega), f12 j (by omega)])
  have hC2' : natOfWindow w17 T2 p = c2 := by
    rw [← hC2]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f17 j (by omega), f16 j (by omega)])
  obtain ⟨s18, f18, v18⟩ := subInW_exact p w17 r T2 (T2 + p) R2 p rfl (by omega) (Nat.le_refl p)
    (by rw [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]; omega)
    (by rw [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]; omega)
    (by omega) (by rw [hC2', hs1'']; omega)
  generalize hw18 : subInW w17 r T2 (T2 + p) R2 0 = w18 at s18 f18 v18 ⊢
  rw [hC2', hs1''] at v18
  have hC3' : natOfWindow w18 R2 p = c3 := by
    rw [← hC3]; exact natOfWindow_eq_of_agree (fun j _ _ => f18 j (by omega))
  obtain ⟨s19, f19, v19⟩ := subInW_exact p w18 r R2 (R2 + p) R2 p rfl (by omega) (Nat.le_refl p)
    (by rw [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]; omega)
    (by rw [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]; omega)
    (by omega) (by rw [hC3', v18]; omega)
  generalize hw19 : subInW w18 r R2 (R2 + p) R2 0 = w19 at s19 f19 v19 ⊢
  rw [hC3', v18] at v19
  refine ⟨by rw [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2,
    s1], ?_, by rw [v19]; omega, ?_, ?_⟩
  · intro j hj1 hj2
    rw [f19 j (by omega), f18 j (by omega), f17 j (by omega), f16 j (by omega), f15 j (by omega),
      f14 j (by omega), f13 j (by omega), f12 j (by omega), f11 j (by omega), f10 j (by omega),
      f9 j (by omega), f8 j (by omega), f7 j (by omega), f6 j (by omega), f5 j (by omega),
      f4 j (by omega), f3 j (by omega), f2 j (by omega), f1 j (by omega)]
  · rw [← hC3']; exact natOfWindow_eq_of_agree (fun j _ _ => f19 j (by omega))
  · rw [← hC2']; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f19 j (by omega), f18 j (by omega)])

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
  have hQ : (2 ^ 64) ^ (2 * k) = X * X := by rw [← hX, ← Nat.pow_add]; congr 1; omega
  have hQ1 : (2 ^ 64) ^ (2 * k + 1) = X * X * 2 ^ 64 := by rw [Nat.pow_succ, hQ]
  have hB1 : (2 ^ 64) ^ (n + m) = X * (2 ^ 64) ^ (n + m - k) := by
    rw [← hX, ← Nat.pow_add]; congr 1; omega
  have hB3 : (2 ^ 64) ^ (n + m) = X * X * X * (2 ^ 64) ^ (n + m - 3 * k) := by
    rw [← hX, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have hB4 : (2 ^ 64) ^ (n + m) = X * X * X * X * (2 ^ 64) ^ (n + m - 4 * k) := by
    rw [← hX, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  -- c₂ = its low 2k limbs + B^{2k} · its limb 2k
  have hc2s : natOfWindow w t2 (2 * k) + X * X * natOfWindow w (t2 + 2 * k) 1 = c2 := by
    have h1 := natOfWindow_add w t2 (2 * k) 1
    rw [hQ] at h1
    rw [← h1, natOfWindow_low_of_lt w t2 (2 * k + 1) (2 * k + 2) (by omega) (by rw [hc2]; exact hc2b),
      hc2]
  have hlo2 := natOfWindow_lt w t2 (2 * k)
  rw [hQ] at hlo2
  -- 1: w[d + 2k, 2k) := c₂ mod B^{2k}
  obtain ⟨s1, f1, v1⟩ := copyW_spec (2 * k) w (d + 2 * k) t2 (t2 + 2 * k) rfl (by omega) (by omega)
    (by omega)
  generalize hw1 : copyW w (d + 2 * k) t2 (t2 + 2 * k) = w1 at s1 f1 v1 ⊢
  have keep1 : ∀ off len, (off + len ≤ d + 2 * k ∨ d + 4 * k ≤ off) →
      natOfWindow w1 off len = natOfWindow w off len := fun off len h =>
    natOfWindow_eq_of_agree (fun j _ _ => f1 j (by omega))
  -- 2: w[d + 4k, …) += c₂'s limb 2k
  have hc2hi : natOfWindow w1 (t2 + 2 * k) 1 = natOfWindow w (t2 + 2 * k) 1 :=
    keep1 (t2 + 2 * k) 1 (by omega)
  have hc4' : natOfWindow w1 (d + 4 * k) (n + m - 4 * k) = c4 := by
    rw [keep1 (d + 4 * k) (n + m - 4 * k) (by omega), hc4]
  generalize hH : natOfWindow w (t2 + 2 * k) 1 = H at hc2s hc2hi
  generalize hL : natOfWindow w t2 (2 * k) = L at hc2s hlo2 v1
  have hfit2 : c4 + H < (2 ^ 64) ^ (n + m - 4 * k) := by
    have hq : X * X * H ≤ c2 := by omega
    have hq2 : X * X * (X * X * H) ≤ X * X * c2 := Nat.mul_le_mul_left _ hq
    apply Nat.lt_of_mul_lt_mul_left (a := X * X * X * X)
    rw [← hB4]
    have e1 : X * X * X * X * (c4 + H) = X * X * X * X * c4 + X * X * (X * X * H) := by grind
    rw [e1]
    have hm : 0 ≤ X * c1 + X * X * X * c3 := Nat.zero_le _
    omega
  obtain ⟨s2, f2, v2⟩ := addInW_exact 1 w1 (d + 4 * k) (t2 + 2 * k) (t2 + 2 * k + 1) (d + n + m)
    (n + m - 4 * k) rfl (by omega) (by omega) (by rw [s1]; omega) (by rw [s1]; omega) (by omega)
    (by rw [hc4', hc2hi]; exact hfit2)
  generalize hw2 : addInW w1 (d + 4 * k) (t2 + 2 * k) (t2 + 2 * k + 1) (d + n + m) 0 = w2
    at s2 f2 v2 ⊢
  rw [hc4', hc2hi] at v2
  -- the destination now holds c₀ + X²c₂ + X⁴c₄
  have hdst2 : natOfWindow w2 d (n + m) = c0 + X * X * c2 + X * X * X * X * c4 := by
    have hs := natOfWindow_add w2 d (2 * k) (2 * k + (n + m - 4 * k))
    have hs' := natOfWindow_add w2 (d + 2 * k) (2 * k) (n + m - 4 * k)
    have e1 : 2 * k + (2 * k + (n + m - 4 * k)) = n + m := by omega
    have e2 : d + 2 * k + 2 * k = d + 4 * k := by omega
    rw [e1] at hs
    rw [e2, v2] at hs'
    have h0 : natOfWindow w2 d (2 * k) = c0 := by
      rw [← hc0, ← keep1 d (2 * k) (by omega)]
      exact natOfWindow_eq_of_agree (fun j _ _ => f2 j (by omega))
    have hmid : natOfWindow w2 (d + 2 * k) (2 * k) = L := by
      rw [← v1]; exact natOfWindow_eq_of_agree (fun j _ _ => f2 j (by omega))
    rw [hs, hs', h0, hmid, hQ, ← hc2s]
    grind
  -- 3: w[d + k, …) += c₁
  have hc1' : natOfWindow w2 r (2 * k + 2) = c1 := by
    rw [← hc1]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f2 j (by omega), f1 j (by omega)])
  have hsplit3 := natOfWindow_add w2 d k (n + m - k)
  have e3 : k + (n + m - k) = n + m := by omega
  rw [e3, hdst2] at hsplit3
  have hfit3 : natOfWindow w2 (d + k) (n + m - k) + natOfWindow w2 r (2 * k + 2) <
      (2 ^ 64) ^ (n + m - k) := by
    rw [hc1']
    apply Nat.lt_of_mul_lt_mul_left (a := X)
    rw [← hB1, Nat.mul_add]
    have hXk : (2 ^ 64) ^ k = X := hX
    rw [hXk] at hsplit3
    have hm : 0 ≤ X * X * X * c3 := Nat.zero_le _
    omega
  obtain ⟨s3, f3, v3⟩ := addInW_exact (2 * k + 2) w2 (d + k) r (r + (2 * k + 2)) (d + n + m)
    (n + m - k) rfl (by omega) (by omega) (by rw [s2, s1]; omega) (by rw [s2, s1]; omega) (by omega)
    hfit3
  generalize hw3 : addInW w2 (d + k) r (r + (2 * k + 2)) (d + n + m) 0 = w3 at s3 f3 v3 ⊢
  rw [hc1'] at v3
  have hdst3 : natOfWindow w3 d (n + m) = c0 + X * c1 + X * X * c2 + X * X * X * X * c4 := by
    have hs := natOfWindow_add w3 d k (n + m - k)
    rw [e3, v3] at hs
    have hlo : natOfWindow w3 d k = natOfWindow w2 d k :=
      natOfWindow_eq_of_agree (fun j _ _ => f3 j (by omega))
    rw [hs, hlo, hX, Nat.mul_add]
    rw [hX] at hsplit3
    omega
  -- 4: w[d + 3k, …) += c₃ (its low `min p (n + m - 3k)` limbs, which are all of it)
  have hc3' : natOfWindow w3 (r + (2 * k + 2)) (2 * k + 2) = c3 := by
    rw [← hc3]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f3 j (by omega), f2 j (by omega), f1 j (by omega)])
  have hc3b : c3 < (2 ^ 64) ^ (min (2 * k + 2) (n + m - 3 * k)) := by
    rcases Nat.le_total (2 * k + 2) (n + m - 3 * k) with h | h
    · rw [Nat.min_eq_left h, ← hc3]; exact natOfWindow_lt w (r + (2 * k + 2)) (2 * k + 2)
    · rw [Nat.min_eq_right h]
      apply Nat.lt_of_mul_lt_mul_left (a := X * X * X)
      rw [← hB3]
      have hm : 0 ≤ c0 + X * c1 + X * X * c2 + X * X * X * X * c4 := Nat.zero_le _
      omega
  have hc3'' : natOfWindow w3 (r + (2 * k + 2)) (min (2 * k + 2) (n + m - 3 * k)) = c3 := by
    rw [natOfWindow_low_of_lt w3 (r + (2 * k + 2)) _ (2 * k + 2) (Nat.min_le_left _ _)
      (by rw [hc3']; exact hc3b), hc3']
  have hsplit4 := natOfWindow_add w3 d (3 * k) (n + m - 3 * k)
  have e4 : 3 * k + (n + m - 3 * k) = n + m := by omega
  have hX3 : (2 ^ 64) ^ (3 * k) = X * X * X := by
    rw [← hX, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  rw [e4, hdst3, hX3] at hsplit4
  have hfit4 : natOfWindow w3 (d + 3 * k) (n + m - 3 * k) +
      natOfWindow w3 (r + (2 * k + 2)) (min (2 * k + 2) (n + m - 3 * k)) < (2 ^ 64) ^ (n + m - 3 * k) := by
    rw [hc3'']
    apply Nat.lt_of_mul_lt_mul_left (a := X * X * X)
    rw [← hB3, Nat.mul_add]
    omega
  obtain ⟨s4, f4, v4⟩ := addInW_exact (min (2 * k + 2) (n + m - 3 * k)) w3 (d + 3 * k)
    (r + (2 * k + 2)) (r + (2 * k + 2) + min (2 * k + 2) (n + m - 3 * k)) (d + n + m) (n + m - 3 * k)
    rfl (by omega) (Nat.min_le_right _ _) (by rw [s3, s2, s1]; omega)
    (by rw [s3, s2, s1]; have := Nat.min_le_left (2 * k + 2) (n + m - 3 * k); omega) (by omega) hfit4
  generalize hw4 : addInW w3 (d + 3 * k) (r + (2 * k + 2))
    (r + (2 * k + 2) + min (2 * k + 2) (n + m - 3 * k)) (d + n + m) 0 = w4 at s4 f4 v4 ⊢
  rw [hc3''] at v4
  refine ⟨by rw [s4, s3, s2, s1], ?_, ?_⟩
  · intro j hj
    rw [f4 j (by omega), f3 j (by omega), f2 j (by omega), f1 j (by omega)]
  · have hs := natOfWindow_add w4 d (3 * k) (n + m - 3 * k)
    rw [e4, v4, hX3] at hs
    have hlo : natOfWindow w4 d (3 * k) = natOfWindow w3 d (3 * k) :=
      natOfWindow_eq_of_agree (fun j _ _ => f4 j (by omega))
    rw [hs, hlo, Nat.mul_add]
    omega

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
  exact ⟨h1, fun j hj1 hj2 hj3 hj4 => h2 j hj1 (by omega) (by omega) hj4, h3, h4, h5⟩

/-- A three-part split of a window: `w[a, n) = x₀ + X x₁ + X² x₂` with `X = B^k`, `n = 2k + l`. -/
theorem natOfWindow_three (w : Array UInt64) (a k l : Nat) :
    natOfWindow w a (2 * k + l) = natOfWindow w a k + (2 ^ 64) ^ k * natOfWindow w (a + k) k +
      (2 ^ 64) ^ k * (2 ^ 64) ^ k * natOfWindow w (a + 2 * k) l := by
  have h1 := natOfWindow_add w a k (k + l)
  have h2 := natOfWindow_add w (a + k) k l
  have e1 : k + (k + l) = 2 * k + l := by omega
  have e2 : a + k + k = a + 2 * k := by omega
  rw [e1] at h1
  rw [e2] at h2
  rw [h1, h2, Nat.mul_add, Nat.mul_assoc]
  omega

/-- A product of two values below `3 B^k`. -/
theorem lt_nine (x y X : Nat) (hx : x < 3 * X) (hy : y < 3 * X) : x * y < 9 * (X * X) := by
  have hX : 0 < 3 * X := Nat.lt_of_le_of_lt (Nat.zero_le _) hx
  calc x * y ≤ x * (3 * X) := Nat.mul_le_mul_left x (Nat.le_of_lt hy)
    _ < 3 * X * (3 * X) := Nat.mul_lt_mul_of_pos_right hx hX
    _ = 9 * (X * X) := by grind


theorem mul_lt_sq (x y X : Nat) (hx : x < X) (hy : y < X) : x * y < X * X := by
  have hX : 0 < X := Nat.lt_of_le_of_lt (Nat.zero_le _) hx
  calc x * y ≤ x * X := Nat.mul_le_mul_left x (Nat.le_of_lt hy)
    _ < X * X := Nat.mul_lt_mul_of_pos_right hx hX

/-! ## The Toom-3 node -/

set_option maxHeartbeats 2000000 in
/-- **A Toom-3 node computes the product**, given that its five sub-products do (`hsub`, the induction
hypothesis of `mulTW_post` at smaller sizes). -/
theorem toomNode_post (t2 t3 : Nat) (w : Array UInt64) (d a b n m s k : Nat)
    (hsub : ∀ (w : Array UInt64) (d a b n' m' s : Nat), n' + m' < n + m →
      MulPre w d a b n' m' s → MulPost w (mulTW t2 t3 w d a b n' m' s) d a b n' m' s)
    (hp : MulPre w d a b n m s) (hnm : m ≤ n) (hk : (n + 2) / 3 = k) (ck : 2 * k < m)
    (cs : s + 13 * k + 13 ≤ w.size) :
    MulPost w (toomCombine (toomInterp
      (mulTW t2 t3 (mulTW t2 t3 (mulTW t2 t3 (toomEval (toomEval
        (mulTW t2 t3 (mulTW t2 t3 w d a b k k s) (d + 4 * k) (a + 2 * k) (b + 2 * k) (n - 2 * k)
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
  have hk1 : 1 ≤ k := by omega
  have hn3 : n ≤ 3 * k := by omega
  generalize hr : s + 7 * (k + 1) = r
  -- the operand parts
  have hpos : 0 < (2 ^ 64) ^ k := Nat.lt_of_le_of_lt (Nat.zero_le _) (natOfWindow_lt w a k)
  generalize hX : (2 ^ 64) ^ k = X at hpos
  have hla : (2 ^ 64) ^ (n - 2 * k) ≤ X := by
    rw [← hX]; exact Nat.pow_le_pow_right (Nat.two_pow_pos 64) (by omega)
  have hlb : (2 ^ 64) ^ (m - 2 * k) ≤ X := by
    rw [← hX]; exact Nat.pow_le_pow_right (Nat.two_pow_pos 64) (by omega)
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
  have hid := toom_ident A0 A1 A2 B0 B1 B2 X
  -- c₀ = a₀ b₀, c₄ = a₂ b₂ into the destination
  obtain ⟨s1, f1, v1⟩ := hsub w d a b k k s (by omega)
    ⟨by omega, by omega, by omega, by omega, hs, by omega, by omega⟩
  generalize hw1 : mulTW t2 t3 w d a b k k s = w1 at s1 f1 v1 ⊢
  rw [hxA0, hxB0] at v1
  obtain ⟨s2, f2, v2⟩ := hsub w1 (d + 4 * k) (a + 2 * k) (b + 2 * k) (n - 2 * k) (m - 2 * k) s
    (by omega) ⟨by omega, by omega, by omega, by omega, by rw [s1]; exact hs, by omega, by omega⟩
  generalize hw2 : mulTW t2 t3 w1 (d + 4 * k) (a + 2 * k) (b + 2 * k) (n - 2 * k) (m - 2 * k) s = w2
    at s2 f2 v2 ⊢
  have hop1 : ∀ off len, off + len ≤ s → (off + len ≤ d ∨ d + (n + m) ≤ off) →
      natOfWindow w1 off len = natOfWindow w off len := fun off len h1 h2 =>
    natOfWindow_eq_of_agree (fun j _ _ => f1 j (by omega) (by omega))
  have hop2 : ∀ off len, off + len ≤ s → (off + len ≤ d ∨ d + (n + m) ≤ off) →
      natOfWindow w2 off len = natOfWindow w off len := fun off len h1 h2 =>
    natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f2 j (by omega) (by omega), f1 j (by omega) (by omega)])
  rw [hop1 (a + 2 * k) (n - 2 * k) (by omega) (by omega),
    hop1 (b + 2 * k) (m - 2 * k) (by omega) (by omega), hxA2, hxB2] at v2
  have hc0w2 : natOfWindow w2 d (2 * k) = A0 * B0 := by
    rw [← v1, show k + k = 2 * k by omega]
    exact natOfWindow_eq_of_agree (fun j _ _ => f2 j (by omega) (by omega))
  -- the evaluations
  obtain ⟨s3, f3, ea1, ea2, eah⟩ := toomEval_spec' w2 a k (n - 2 * k) s (s + 2 * (k + 1))
    (s + 4 * (k + 1)) (s + 6 * (k + 1)) rfl rfl (by omega) (by omega) (by omega)
    (by rw [s2, s1]; omega)
  generalize hw3 : toomEval w2 a k (n - 2 * k) s (s + 2 * (k + 1)) (s + 4 * (k + 1))
    (s + 6 * (k + 1)) = w3 at s3 f3 ea1 ea2 eah ⊢
  rw [hop2 a k (by omega) (by omega), hop2 (a + k) k (by omega) (by omega),
    hop2 (a + 2 * k) (n - 2 * k) (by omega) (by omega), hxA0, hxA1, hxA2] at ea1 ea2 eah
  have hop3 : ∀ off len, off + len ≤ s → (off + len ≤ d ∨ d + (n + m) ≤ off) →
      natOfWindow w3 off len = natOfWindow w off len := fun off len h1 h2 => by
    rw [← hop2 off len h1 h2]
    exact natOfWindow_eq_of_agree (fun j _ _ => f3 j (by omega) (by omega) (by omega) (by omega))
  obtain ⟨s4, f4, eb1, eb2, ebh⟩ := toomEval_spec' w3 b k (m - 2 * k) (s + (k + 1))
    (s + 3 * (k + 1)) (s + 5 * (k + 1)) (s + 6 * (k + 1)) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by rw [s3, s2, s1]; omega)
  generalize hw4 : toomEval w3 b k (m - 2 * k) (s + (k + 1)) (s + 3 * (k + 1)) (s + 5 * (k + 1))
    (s + 6 * (k + 1)) = w4 at s4 f4 eb1 eb2 ebh ⊢
  rw [hop3 b k (by omega) (by omega), hop3 (b + k) k (by omega) (by omega),
    hop3 (b + 2 * k) (m - 2 * k) (by omega) (by omega), hxB0, hxB1, hxB2] at eb1 eb2 ebh
  have keepA : ∀ off, (off = s ∨ off = s + 2 * (k + 1) ∨ off = s + 4 * (k + 1)) →
      natOfWindow w4 off (k + 1) = natOfWindow w3 off (k + 1) := fun off h =>
    natOfWindow_eq_of_agree (fun j _ _ => f4 j (by omega) (by omega) (by omega) (by omega))
  have ea1' : natOfWindow w4 s (k + 1) = A0 + A1 + A2 := by rw [keepA s (by omega), ea1]
  have ea2' : natOfWindow w4 (s + 2 * (k + 1)) (k + 1) = A0 + 2 * A1 + 4 * A2 := by
    rw [keepA _ (by omega), ea2]
  have eah' : natOfWindow w4 (s + 4 * (k + 1)) (k + 1) = 4 * A0 + 2 * A1 + A2 := by
    rw [keepA _ (by omega), eah]
  have hop4 : ∀ off len, off + len ≤ s → (off + len ≤ d ∨ d + (n + m) ≤ off) →
      natOfWindow w4 off len = natOfWindow w off len := fun off len h1 h2 => by
    rw [← hop3 off len h1 h2]
    exact natOfWindow_eq_of_agree (fun j _ _ => f4 j (by omega) (by omega) (by omega) (by omega))
  -- the three products at 1, 2, ½
  obtain ⟨s5, f5, v5⟩ := hsub w4 r s (s + (k + 1)) (k + 1) (k + 1) (r + 3 * (2 * k + 2)) (by omega)
    ⟨by omega, by omega, by omega, by omega, by rw [s4, s3, s2, s1]; omega, by omega, by omega⟩
  generalize hw5 : mulTW t2 t3 w4 r s (s + (k + 1)) (k + 1) (k + 1) (r + 3 * (2 * k + 2)) = w5
    at s5 f5 v5 ⊢
  rw [ea1', eb1, show k + 1 + (k + 1) = 2 * k + 2 by omega] at v5
  have hw5e : ∀ off len, off + len ≤ r → natOfWindow w5 off len = natOfWindow w4 off len :=
    fun off len h => natOfWindow_eq_of_agree (fun j _ _ => f5 j (by omega) (by omega))
  obtain ⟨s6, f6, v6⟩ := hsub w5 (r + (2 * k + 2)) (s + 2 * (k + 1)) (s + 3 * (k + 1)) (k + 1)
    (k + 1) (r + 3 * (2 * k + 2)) (by omega)
    ⟨by omega, by omega, by omega, by omega, by rw [s5, s4, s3, s2, s1]; omega, by omega, by omega⟩
  generalize hw6 : mulTW t2 t3 w5 (r + (2 * k + 2)) (s + 2 * (k + 1)) (s + 3 * (k + 1)) (k + 1)
    (k + 1) (r + 3 * (2 * k + 2)) = w6 at s6 f6 v6 ⊢
  rw [hw5e _ _ (by omega), hw5e _ _ (by omega), ea2', eb2,
    show k + 1 + (k + 1) = 2 * k + 2 by omega] at v6
  have hw6e : ∀ off len, off + len ≤ r → natOfWindow w6 off len = natOfWindow w4 off len :=
    fun off len h => by
      rw [← hw5e off len h]
      exact natOfWindow_eq_of_agree (fun j _ _ => f6 j (by omega) (by omega))
  obtain ⟨s7, f7, v7⟩ := hsub w6 (r + 2 * (2 * k + 2)) (s + 4 * (k + 1)) (s + 5 * (k + 1)) (k + 1)
    (k + 1) (r + 3 * (2 * k + 2)) (by omega)
    ⟨by omega, by omega, by omega, by omega, by rw [s6, s5, s4, s3, s2, s1]; omega, by omega,
      by omega⟩
  generalize hw7 : mulTW t2 t3 w6 (r + 2 * (2 * k + 2)) (s + 4 * (k + 1)) (s + 5 * (k + 1)) (k + 1)
    (k + 1) (r + 3 * (2 * k + 2)) = w7 at s7 f7 v7 ⊢
  rw [hw6e _ _ (by omega), hw6e _ _ (by omega), eah', ebh,
    show k + 1 + (k + 1) = 2 * k + 2 by omega] at v7
  have hw7e : ∀ off len, off + len ≤ r → natOfWindow w7 off len = natOfWindow w4 off len :=
    fun off len h => by
      rw [← hw6e off len h]
      exact natOfWindow_eq_of_agree (fun j _ _ => f7 j (by omega) (by omega))
  have hr1 : natOfWindow w7 r (2 * k + 2) = (A0 + A1 + A2) * (B0 + B1 + B2) := by
    rw [← v5]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f7 j (by omega) (by omega), f6 j (by omega) (by omega)])
  have hr2 : natOfWindow w7 (r + (2 * k + 2)) (2 * k + 2) =
      (A0 + 2 * A1 + 4 * A2) * (B0 + 2 * B1 + 4 * B2) := by
    rw [← v6]; exact natOfWindow_eq_of_agree (fun j _ _ => f7 j (by omega) (by omega))
  rw [hid.1] at hr1
  rw [hid.2.1] at hr2
  rw [hid.2.2.1] at v7
  have keep24 : ∀ off len, off + len ≤ s → natOfWindow w4 off len = natOfWindow w2 off len :=
    fun off len h => natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f4 j (by omega) (by omega) (by omega) (by omega),
        f3 j (by omega) (by omega) (by omega) (by omega)])
  have hc0w7 : natOfWindow w7 d (2 * k) = A0 * B0 := by
    rw [hw7e d (2 * k) (by omega), keep24 d (2 * k) (by omega), hc0w2]
  have hc4w7 : natOfWindow w7 (d + 4 * k) (n - 2 * k + (m - 2 * k)) = A2 * B2 := by
    rw [hw7e _ _ (by omega), keep24 _ _ (by omega), v2]
  -- the bound on the interpolation's values
  have hXX : 1 ≤ X * X := by
    have := Nat.mul_le_mul (Nat.succ_le_of_lt hpos) (Nat.succ_le_of_lt hpos); omega
  have hsumA : A0 + A1 + A2 < 3 * X := by omega
  have hsumB : B0 + B1 + B2 < 3 * X := by omega
  have h9 := lt_nine _ _ X hsumA hsumB
  rw [hid.1] at h9
  have hP : (2 ^ 64) ^ (2 * k + 2) = X * X * (2 ^ 64) ^ 2 := by
    rw [show 2 * k + 2 = k + k + 2 by omega, Nat.pow_add, Nat.pow_add, hX]
  have hbound : 8 * ((A0 * B1 + A1 * B0) + (A0 * B2 + A1 * B1 + A2 * B0) + (A1 * B2 + A2 * B1)) <
      (2 ^ 64) ^ (2 * k + 2) := by
    rw [hP]; omega
  -- the interpolation
  obtain ⟨s8, f8, i1, i3, i2⟩ := toomInterp_spec w7 d k (n - 2 * k + (m - 2 * k)) r s (A0 * B0)
    (A0 * B1 + A1 * B0) (A0 * B2 + A1 * B1 + A2 * B0) (A1 * B2 + A2 * B1) (A2 * B2) (by omega)
    (by omega) (by omega) (by rw [s7, s6, s5, s4, s3, s2, s1]; omega) hc0w7 hc4w7 hr1 hr2 v7 hbound
  generalize hw8 : toomInterp w7 d k (n - 2 * k + (m - 2 * k)) r s (s + (2 * k + 2) + 1) = w8
    at s8 f8 i1 i3 i2 ⊢
  have hc0w8 : natOfWindow w8 d (2 * k) = A0 * B0 := by
    rw [← hc0w7]; exact natOfWindow_eq_of_agree (fun j _ _ => f8 j (by omega) (by omega))
  have hc4w8 : natOfWindow w8 (d + 4 * k) (n + m - 4 * k) = A2 * B2 := by
    rw [show n + m - 4 * k = n - 2 * k + (m - 2 * k) by omega, ← hc4w7]
    exact natOfWindow_eq_of_agree (fun j _ _ => f8 j (by omega) (by omega))
  -- the recombination
  have hc2b : A0 * B2 + A1 * B1 + A2 * B0 < (2 ^ 64) ^ (2 * k + 1) := by
    have p1 := mul_lt_sq A0 B2 X hA0 (by omega)
    have p2 := mul_lt_sq A1 B1 X hA1 hB1
    have p3 := mul_lt_sq A2 B0 X (by omega) hB0
    rw [show 2 * k + 1 = k + k + 1 by omega, Nat.pow_succ, Nat.pow_add, hX]
    omega
  have hAval : natOfWindow w a n = A0 + X * A1 + X * X * A2 := by
    rw [← hxA0, ← hxA1, ← hxA2, ← hX, ← natOfWindow_three, show 2 * k + (n - 2 * k) = n by omega]
  have hBval : natOfWindow w b m = B0 + X * B1 + X * X * B2 := by
    rw [← hxB0, ← hxB1, ← hxB2, ← hX, ← natOfWindow_three, show 2 * k + (m - 2 * k) = m by omega]
  have hABlt : (A0 + X * A1 + X * X * A2) * (B0 + X * B1 + X * X * B2) < (2 ^ 64) ^ (n + m) := by
    rw [← hAval, ← hBval]
    exact mul_lt_pow _ _ n m (natOfWindow_lt w a n) (natOfWindow_lt w b m)
  rw [hid.2.2.2] at hABlt
  rw [← hX] at hABlt
  obtain ⟨s9, f9, v9⟩ := toomCombine_spec w8 d n m k r (s + (2 * k + 2) + 1) (A0 * B0)
    (A0 * B1 + A1 * B0) (A0 * B2 + A1 * B1 + A2 * B0) (A1 * B2 + A2 * B1) (A2 * B2) (by omega)
    (by omega) (by omega) (by rw [s8, s7, s6, s5, s4, s3, s2, s1]; omega) hc0w8 hc4w8 i1 i3 i2
    hc2b hABlt
  refine ⟨by rw [s9, s8, s7, s6, s5, s4, s3, s2, s1], ?_, ?_⟩
  · intro j hj1 hj2
    rw [f9 j hj2, f8 j (by omega) (by omega), f7 j (by omega) (by omega), f6 j (by omega) (by omega),
      f5 j (by omega) (by omega), f4 j (by omega) (by omega) (by omega) (by omega),
      f3 j (by omega) (by omega) (by omega) (by omega), f2 j hj1 (by omega), f1 j hj1 (by omega)]
  · rw [v9, hX, ← hid.2.2.2, hAval, hBval]

/-! ## The product -/

set_option maxHeartbeats 1000000 in
/-- **Toom-3 (with Karatsuba) multiplies**, for all thresholds: under `MulPre`,
`mulTW t2 t3 w d a b n m s` satisfies `MulPost`. -/
theorem mulTW_post (t2 t3 : Nat) : ∀ (K : Nat) (w : Array UInt64) (d a b n m s : Nat), n + m < K →
    MulPre w d a b n m s → MulPost w (mulTW t2 t3 w d a b n m s) d a b n m s := by
  intro K
  induction K with
  | zero => intro w d a b n m s hK; exact absurd hK (Nat.not_lt_zero _)
  | succ K ih =>
    intro w d a b n m s hK hp
    have hp0 := hp
    obtain ⟨hm0, hd, ha, hb, hs, hda, hdb⟩ := hp0
    rw [mulTW]
    by_cases c1 : n < m ∨ m < 2 ∨ m < t2
    · rw [ite_eq_left (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)]
      exact mulBaseW_post w d a b n m s hp
    rw [ite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)]
    have hnm : m ≤ n := by omega
    have hm2 : 2 ≤ m := by omega
    by_cases cT : t3 ≤ m ∧ 2 * ((n + 2) / 3) < m ∧ s + 13 * ((n + 2) / 3) + 13 ≤ w.size
    · rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]
      dsimp only
      obtain ⟨_, ck, cs⟩ := cT
      exact toomNode_post t2 t3 w d a b n m s ((n + 2) / 3)
        (fun w' d' a' b' n' m' s' hlt hp' => ih w' d' a' b' n' m' s' (by omega) hp') hp hnm rfl ck cs
    rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]
    by_cases c2 : (n + 1) / 2 < m
    · rw [ite_eq_left c2]
      by_cases c3 : s + 4 * ((n + 1) / 2) + 1 ≤ w.size
      · rw [ite_eq_left c3]
        dsimp only
        generalize hh : (n + 1) / 2 = h at c2 c3 ⊢
        have hh1 : 1 ≤ h := by omega
        have hn2 : n ≤ 2 * h := by omega
        have hhn : h ≤ n := by omega
        obtain ⟨s1, f1, v1⟩ := ih w d a b h h s (by omega)
          ⟨by omega, by omega, by omega, by omega, hs, by omega, by omega⟩
        generalize hw1 : mulTW t2 t3 w d a b h h s = w1 at s1 f1 v1 ⊢
        obtain ⟨s2, f2, v2⟩ := ih w1 (d + 2 * h) (a + h) (b + h) (n - h) (m - h) s (by omega)
          ⟨by omega, by omega, by omega, by omega, by rw [s1]; exact hs, by omega, by omega⟩
        generalize hw2 : mulTW t2 t3 w1 (d + 2 * h) (a + h) (b + h) (n - h) (m - h) s = w2
          at s2 f2 v2 ⊢
        obtain ⟨s3, f3, v3a, v3b⟩ := karaDiffs_spec w2 a b h (n - h) (m - h) s (by omega) (by omega)
          (by omega) (by omega) (by rw [s2, s1]; omega)
        generalize hw3 : karaDiffs w2 a b h (n - h) (m - h) s = w3 at s3 f3 v3a v3b ⊢
        obtain ⟨s4, f4, v4⟩ := ih w3 (s + 2 * h + 1) s (s + h) h h (s + 4 * h + 1) (by omega)
          ⟨by omega, by omega, by omega, by omega, by rw [s3, s2, s1]; omega, by omega, by omega⟩
        generalize hw4 : mulTW t2 t3 w3 (s + 2 * h + 1) s (s + h) h h (s + 4 * h + 1) = w4
          at s4 f4 v4 ⊢
        have hfr : ∀ j, j < s → (j < d ∨ d + (n + m) ≤ j) → limbAt w4 j = limbAt w j := by
          intro j hj1 hj2
          rw [f4 j (by omega) (by omega), f3 j (by omega), f2 j hj1 (by omega), f1 j hj1 (by omega)]
        have hop : ∀ (off len : Nat), off + len ≤ s → (off + len ≤ d ∨ d + (n + m) ≤ off) →
            natOfWindow w4 off len = natOfWindow w off len := fun off len h1 h2 =>
          natOfWindow_eq_of_agree (fun j _ _ => hfr j (by omega) (by omega))
        have hw1w : ∀ (off len : Nat), off + len ≤ s → (off + len ≤ d ∨ d + (n + m) ≤ off) →
            natOfWindow w1 off len = natOfWindow w off len := fun off len h1 h2 =>
          natOfWindow_eq_of_agree (fun j _ _ => f1 j (by omega) (by omega))
        have hw2w : ∀ (off len : Nat), off + len ≤ s → (off + len ≤ d ∨ d + (n + m) ≤ off) →
            natOfWindow w2 off len = natOfWindow w off len := fun off len h1 h2 =>
          natOfWindow_eq_of_agree (fun j _ _ => by
            rw [f2 j (by omega) (by omega), f1 j (by omega) (by omega)])
        have hz0 : natOfWindow w4 d (2 * h) = natOfWindow w4 a h * natOfWindow w4 b h := by
          have e1 : natOfWindow w4 d (2 * h) = natOfWindow w1 d (2 * h) :=
            natOfWindow_eq_of_agree (fun j _ _ => by
              rw [f4 j (by omega) (by omega), f3 j (by omega), f2 j (by omega) (by omega)])
          have e2 : h + h = 2 * h := by omega
          rw [e1, ← e2, v1, hop a h (by omega) (by omega), hop b h (by omega) (by omega)]
        have hz2 : natOfWindow w4 (d + 2 * h) (n - h + (m - h)) =
            natOfWindow w4 (a + h) (n - h) * natOfWindow w4 (b + h) (m - h) := by
          have e1 : natOfWindow w4 (d + 2 * h) (n - h + (m - h)) =
              natOfWindow w2 (d + 2 * h) (n - h + (m - h)) :=
            natOfWindow_eq_of_agree (fun j _ _ => by
              rw [f4 j (by omega) (by omega), f3 j (by omega)])
          rw [e1, v2, hw1w (a + h) (n - h) (by omega) (by omega),
            hw1w (b + h) (m - h) (by omega) (by omega), hop (a + h) (n - h) (by omega) (by omega),
            hop (b + h) (m - h) (by omega) (by omega)]
        have hM : natOfWindow w4 (s + 2 * h + 1) (2 * h) =
            adiff (natOfWindow w4 a h) (natOfWindow w4 (a + h) (n - h)) *
              adiff (natOfWindow w4 b h) (natOfWindow w4 (b + h) (m - h)) := by
          have e2 : h + h = 2 * h := by omega
          rw [e2] at v4
          rw [v4, v3a, v3b, hw2w a h (by omega) (by omega),
            hw2w (a + h) (n - h) (by omega) (by omega), hw2w b h (by omega) (by omega),
            hw2w (b + h) (m - h) (by omega) (by omega), hop a h (by omega) (by omega),
            hop (a + h) (n - h) (by omega) (by omega), hop b h (by omega) (by omega),
            hop (b + h) (m - h) (by omega) (by omega)]
        obtain ⟨s5, f5, v5⟩ := karaCombine_spec w4 d a b n m s h hh hnm c2 hd (by omega) (by omega)
          (by rw [s4, s3, s2, s1]; exact c3) hz0 hz2 hM
        refine ⟨by rw [s5, s4, s3, s2, s1], ?_, ?_⟩
        · intro j hj1 hj2
          rw [f5 j hj1 hj2, hfr j hj1 hj2]
        · rw [v5, hop a n (by omega) (by omega), hop b m (by omega) (by omega)]
      · rw [ite_eq_right c3]
        exact mulBaseW_post w d a b n m s hp
    · rw [ite_eq_right c2]
      by_cases c3 : s + 2 * m ≤ w.size
      · rw [ite_eq_left c3]
        dsimp only
        have hmn : m < n := by omega
        have h1 : MulPost w (if m ≤ n - m then mulTW t2 t3 w (d + m) (a + m) b (n - m) m s
            else mulTW t2 t3 w (d + m) b (a + m) m (n - m) s) (d + m) (a + m) b (n - m) m s := by
          by_cases c4 : m ≤ n - m
          · rw [ite_eq_left c4]
            exact ih w (d + m) (a + m) b (n - m) m s (by omega)
              ⟨by omega, by omega, by omega, by omega, hs, by omega, by omega⟩
          · rw [ite_eq_right c4]
            obtain ⟨t1, t2', t3'⟩ := ih w (d + m) b (a + m) m (n - m) s (by omega)
              ⟨by omega, by omega, by omega, by omega, hs, by omega, by omega⟩
            refine ⟨t1, fun j hj1 hj2 => t2' j hj1 (by omega), ?_⟩
            rw [Nat.add_comm (n - m) m, t3', Nat.mul_comm]
        obtain ⟨s1, f1, v1⟩ := h1
        generalize hw1 : (if m ≤ n - m then mulTW t2 t3 w (d + m) (a + m) b (n - m) m s
            else mulTW t2 t3 w (d + m) b (a + m) m (n - m) s) = w1 at s1 f1 v1 ⊢
        obtain ⟨s2, f2, v2⟩ := ih w1 s a b m m (s + 2 * m) (by omega)
          ⟨by omega, by omega, by omega, by omega, by rw [s1]; omega, by omega, by omega⟩
        generalize hw2 : mulTW t2 t3 w1 s a b m m (s + 2 * m) = w2 at s2 f2 v2 ⊢
        have hw1w : ∀ (off len : Nat), off + len ≤ s → (off + len ≤ d ∨ d + (n + m) ≤ off) →
            natOfWindow w1 off len = natOfWindow w off len := fun off len h1 h2 =>
          natOfWindow_eq_of_agree (fun j _ _ => f1 j (by omega) (by omega))
        have hX : natOfWindow w2 (d + m) n = natOfWindow w (a + m) (n - m) * natOfWindow w b m := by
          have e1 : natOfWindow w2 (d + m) n = natOfWindow w1 (d + m) n :=
            natOfWindow_eq_of_agree (fun j _ _ => f2 j (by omega) (by omega))
          have e2 : n - m + m = n := by omega
          rw [e2] at v1
          rw [e1, v1]
        have hY : natOfWindow w2 s (2 * m) = natOfWindow w a m * natOfWindow w b m := by
          have e2 : m + m = 2 * m := by omega
          rw [← e2, v2, hw1w a m (by omega) (by omega), hw1w b m (by omega) (by omega)]
        have hAsplit := natOfWindow_add w a m (n - m)
        have e3 : m + (n - m) = n := by omega
        rw [e3] at hAsplit
        have hAB : natOfWindow w a n * natOfWindow w b m < (2 ^ 64) ^ (n + m) :=
          mul_lt_pow _ _ n m (natOfWindow_lt w a n) (natOfWindow_lt w b m)
        have hval : natOfWindow w2 s (2 * m) + (2 ^ 64) ^ m * natOfWindow w2 (d + m) n =
            natOfWindow w a n * natOfWindow w b m := by
          rw [hX, hY, hAsplit, Nat.add_mul, Nat.mul_assoc]
        obtain ⟨s3, f3, v3⟩ := blockCombine_spec w2 d n m s (by omega) hd
          (by rw [s2, s1]; omega) (by rw [hval]; exact hAB)
        refine ⟨by rw [s3, s2, s1], ?_, ?_⟩
        · intro j hj1 hj2
          rw [f3 j hj2, f2 j (by omega) (by omega), f1 j hj1 (by omega)]
        · rw [v3, hval]
      · rw [ite_eq_right c3]
        exact mulBaseW_post w d a b n m s hp

/-- **Toom-3 (with Karatsuba) multiplies** (`mulTW_post` at the measure of its arguments). -/
theorem mulTW_spec (t2 t3 : Nat) (w : Array UInt64) (d a b n m s : Nat) (hp : MulPre w d a b n m s) :
    MulPost w (mulTW t2 t3 w d a b n m s) d a b n m s :=
  mulTW_post t2 t3 (n + m + 1) w d a b n m s (Nat.lt_succ_self _) hp

end IxMP.Mpn
