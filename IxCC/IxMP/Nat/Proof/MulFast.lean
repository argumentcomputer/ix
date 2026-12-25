import IxMP.Nat.MulFast
import IxMP.Nat.Proof.Mul
import IxMP.Nat.Proof.Bits
import IxMP.Mpn.Proof.Toom3
import IxMP.Mpn.Proof.Toom4
import IxMP.Mpn.Proof.NttMul
import IxMP.Mpn.Proof.Sqr

/-!
# Subquadratic multiplication of naturals is multiplication (`IxMP.Nat.Proof.MulFast`)

* `size_workBufferWith`, `workBufferWith_operands`, `size_sqrBufferWith`, `sqrBufferWith_operand`
* `natOfLimbs_mulFastLimbs3`, `natOfLimbs_mulFastLimbs4`, `toNat_mulFast`, `toNat_sqrFast`
  — all unconditional, strictly standard axioms.
-/

set_option autoImplicit false

namespace IxMP.Natural

open IxMP.Spec

/-- **The limbs of `appendFrom acc b i`**: those of `acc`, then `b[i ..]`. -/
theorem limbAt_appendFrom (b : Array UInt64) : ∀ (k : Nat) (acc : Array UInt64) (i : Nat),
    b.size - i = k → ∀ j, limbAt (appendFrom acc b i) j =
      if j < acc.size then limbAt acc j else limbAt b (j - acc.size + i) := by
  intro k
  induction k with
  | zero =>
    intro acc i hk j
    rw [appendFrom, dite_eq_right (show ¬ i < b.size by omega)]
    by_cases hj : j < acc.size
    · rw [ite_eq_left hj]
    · rw [ite_eq_right hj, limbAt_of_le (Nat.le_of_not_lt hj),
        limbAt_of_le (a := b) (i := j - acc.size + i) (by omega)]
  | succ k ih =>
    intro acc i hk j
    have hi : i < b.size := by omega
    rw [appendFrom, dite_eq_left hi, ih (acc.push b[i]) (i + 1) (by omega) j, Array.size_push]
    by_cases hj : j < acc.size
    · rw [ite_eq_left (by omega : j < acc.size + 1), ite_eq_left hj, limbAt_push,
        ite_eq_right (by omega : j ≠ acc.size)]
    · rw [ite_eq_right hj]
      by_cases hj2 : j = acc.size
      · rw [ite_eq_left (by omega : j < acc.size + 1), limbAt_push, ite_eq_left hj2, hj2,
          Nat.sub_self, Nat.zero_add, limbAt_of_lt hi]
      · rw [ite_eq_right (by omega : ¬ j < acc.size + 1)]
        congr 1
        omega

/-- Appending keeps every window of what it is appended to. -/
theorem natOfWindow_appendFrom_low (acc b : Array UInt64) (off len : Nat)
    (h : off + len ≤ acc.size) :
    natOfWindow (appendFrom acc b 0) off len = natOfWindow acc off len :=
  natOfWindow_congr (fun i _ => by
    rw [limbAt_appendFrom b b.size acc 0 (Nat.sub_zero _), ite_eq_left (by omega : off + i < acc.size)])

/-- The appended array is the window just above what it is appended to. -/
theorem natOfWindow_appendFrom_high (acc b : Array UInt64) :
    natOfWindow (appendFrom acc b 0) acc.size b.size = natOfLimbs b.toList := by
  rw [natOfLimbs_toList]
  exact natOfWindow_congr (fun i _ => by
    rw [limbAt_appendFrom b b.size acc 0 (Nat.sub_zero _), ite_eq_right (by omega : ¬ acc.size + i < acc.size)]
    congr 1
    omega)

theorem size_appendFrom0 (acc b : Array UInt64) :
    (appendFrom acc b 0).size = acc.size + b.size := by
  rw [size_appendFrom b b.size acc 0 (Nat.sub_zero _), Nat.sub_zero]

theorem size_zeroPush (z : UInt64) (q : Nat) (dst : Array UInt64) :
    (zeroPush dst z q).size = dst.size + q := by
  have h := congrArg List.length (toList_zeroPush z q dst)
  simp only [Array.length_toList, List.length_append, List.length_replicate] at h
  exact h

theorem limbAt_zeroPush_low (z : UInt64) (q : Nat) (dst : Array UInt64) (j : Nat) (hj : j < dst.size) :
    limbAt (zeroPush dst z q) j = limbAt dst j := by
  induction q generalizing dst with
  | zero => rfl
  | succ q ih =>
    rw [zeroPush, ih (dst.push z) (by rw [Array.size_push]; omega), limbAt_push, ite_eq_right (by omega)]

private theorem natOfWindow_zeroPush_low (z : UInt64) (q : Nat) (dst : Array UInt64) (off len : Nat)
    (h : off + len ≤ dst.size) :
    natOfWindow (zeroPush dst z q) off len = natOfWindow dst off len :=
  natOfWindow_congr (fun i hi => limbAt_zeroPush_low z q dst (off + i) (by omega))

/-- The size of `workBufferWith cap a b` when `2n + 2m ≤ cap`: `cap`. -/
theorem size_workBufferWith_ge (cap : Nat) (a b : Array UInt64)
    (hcap : 2 * a.size + 2 * b.size ≤ cap) :
    (workBufferWith cap a b).size = cap := by
  unfold workBufferWith
  dsimp only
  rw [size_zeroPush, size_appendFrom0, size_appendFrom0, size_zeroPush]
  have h0 : (Array.emptyWithCapacity cap : Array UInt64).size = 0 := rfl
  omega

/-- The size of `workBuffer a b`: `7n + 2m`. -/
theorem size_workBuffer (a b : Array UInt64) :
    (workBuffer a b).size = 7 * a.size + 2 * b.size :=
  size_workBufferWith_ge _ a b (by omega)

/-- The size of `toomBuffer a b`: `10n + 2m`. -/
theorem size_toomBuffer (a b : Array UInt64) :
    (toomBuffer a b).size = 10 * a.size + 2 * b.size :=
  size_workBufferWith_ge _ a b (by omega)

/-- The size of `toom4Buffer a b`: `12n + 2m`. -/
theorem size_toom4Buffer (a b : Array UInt64) :
    (toom4Buffer a b).size = 12 * a.size + 2 * b.size :=
  size_workBufferWith_ge _ a b (by omega)

/-- `workBufferWith cap a b` holds `a` at `n + m` and `b` at `2n + m`. -/
theorem workBufferWith_operands (cap : Nat) (a b : Array UInt64) :
    natOfWindow (workBufferWith cap a b) (a.size + b.size) a.size = natOfLimbs a.toList ∧
    natOfWindow (workBufferWith cap a b) (2 * a.size + b.size) b.size = natOfLimbs b.toList := by
  unfold workBufferWith
  dsimp only
  set_option pp.all false in
  have h0 : (Array.emptyWithCapacity cap : Array UInt64).size = 0 := rfl
  generalize (UInt64.ofNat cap - UInt64.ofNat cap) = z
  generalize hW2 : zeroPush (Array.emptyWithCapacity cap) z (a.size + b.size) = W2
  have hs2 : W2.size = a.size + b.size := by rw [← hW2, size_zeroPush, h0]; omega
  generalize hW3 : appendFrom W2 a 0 = W3
  have hs3 : W3.size = 2 * a.size + b.size := by rw [← hW3, size_appendFrom0, hs2]; omega
  generalize hW4 : appendFrom W3 b 0 = W4
  have hs4 : W4.size = 2 * a.size + 2 * b.size := by rw [← hW4, size_appendFrom0, hs3]; omega
  refine ⟨?_, ?_⟩
  · rw [natOfWindow_zeroPush_low z _ W4 _ _ (by omega), ← hW4,
      natOfWindow_appendFrom_low W3 b _ _ (by omega), ← hW3, ← hs2]
    exact natOfWindow_appendFrom_high W2 a
  · rw [natOfWindow_zeroPush_low z _ W4 _ _ (by omega), ← hW4, ← hs3]
    exact natOfWindow_appendFrom_high W3 b

/-- The work buffer holds `a` at `n + m` and `b` at `2n + m`. -/
theorem workBuffer_operands (a b : Array UInt64) :
    natOfWindow (workBuffer a b) (a.size + b.size) a.size = natOfLimbs a.toList ∧
    natOfWindow (workBuffer a b) (2 * a.size + b.size) b.size = natOfLimbs b.toList :=
  workBufferWith_operands _ a b

/-- The Toom-3 work buffer holds `a` at `n + m` and `b` at `2n + m`. -/
theorem toomBuffer_operands (a b : Array UInt64) :
    natOfWindow (toomBuffer a b) (a.size + b.size) a.size = natOfLimbs a.toList ∧
    natOfWindow (toomBuffer a b) (2 * a.size + b.size) b.size = natOfLimbs b.toList :=
  workBufferWith_operands _ a b

/-- The Toom-4 work buffer holds `a` at `n + m` and `b` at `2n + m`. -/
theorem toom4Buffer_operands (a b : Array UInt64) :
    natOfWindow (toom4Buffer a b) (a.size + b.size) a.size = natOfLimbs a.toList ∧
    natOfWindow (toom4Buffer a b) (2 * a.size + b.size) b.size = natOfLimbs b.toList :=
  workBufferWith_operands _ a b

/-- The value of `popTo w k`. -/
theorem natOfLimbs_popTo (w : Array UInt64) (k : Nat) (hk : k ≤ w.size) :
    natOfLimbs (popTo w k).toList = natOfWindow w 0 k := by
  obtain ⟨h1, h2⟩ := popTo_spec k w.size w rfl hk
  rw [natOfLimbs_toList, h1]
  exact natOfWindow_congr (fun i hi => h2 (0 + i) (by omega))

theorem eqLimbsLoop_sound (a b : Array UInt64) (hsz : a.size = b.size) :
    ∀ (k i : Nat), a.size - i = k → eqLimbsLoop a b i = true →
      ∀ j, i ≤ j → j < a.size → limbAt a j = limbAt b j := by
  intro k
  induction k with
  | zero => intro i hk _ j hij hj; omega
  | succ k ih =>
    intro i hk heq j hij hj
    have h1 : i < a.size := by omega
    have h2 : i < b.size := by omega
    rw [eqLimbsLoop, dite_eq_left h1, dite_eq_left h2] at heq
    by_cases hbeq : ((a[i]'h1).toNat == (b[i]'h2).toNat) = true
    · rw [ite_eq_left hbeq] at heq
      by_cases hji : j = i
      · subst hji
        rw [limbAt_of_lt h1, limbAt_of_lt h2]
        exact UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (eq_of_beq hbeq))
      · exact ih (i + 1) (by omega) heq j (by omega) hj
    · rw [ite_eq_right hbeq] at heq
      cases heq

theorem eqLimbs_sound (a b : Array UInt64) (h : eqLimbs a b = true) :
    natOfLimbs a.toList = natOfLimbs b.toList := by
  unfold eqLimbs at h
  by_cases hsz : (a.size == b.size) = true
  · rw [ite_eq_left hsz] at h
    have hs : a.size = b.size := eq_of_beq hsz
    rw [natOfLimbs_toList, natOfLimbs_toList, hs]
    exact natOfWindow_congr (fun i hi => by
      rw [Nat.zero_add]
      exact eqLimbsLoop_sound a b hs a.size 0 (Nat.sub_zero _) h i (Nat.zero_le _) (by omega))
  · rw [ite_eq_right hsz] at h
    cases h

private theorem natOfLimbs_single_mul (a b : Array UInt64) (hb1 : b.size = 1) :
    let m := b[0]'(by omega)
    natOfLimbs (if m = 0 then Array.emptyWithCapacity 0 else if m = 1 then a else Mpn.mul1Push a m).toList =
      natOfLimbs a.toList * natOfLimbs b.toList := by
  dsimp only
  have hbpos : 0 < b.size := by omega
  have hbv : natOfLimbs b.toList = (b[0]'hbpos).toNat := by
    rw [natOfLimbs_toList, hb1, natOfWindow_succ, natOfWindow_zero, limbAt_of_lt hbpos]
    all_goals omega
  rw [hbv]
  by_cases hm0 : (b[0]'hbpos) = 0
  · rw [ite_eq_left hm0, hm0, UInt64.toNat_zero, Nat.mul_zero,
        natOfLimbs_of_size_zero (Array.emptyWithCapacity 0) rfl]
  · rw [ite_eq_right hm0]
    by_cases hm1 : (b[0]'hbpos) = 1
    · rw [ite_eq_left hm1, hm1, UInt64.toNat_one, Nat.mul_one]
    · rw [ite_eq_right hm1]
      exact (Mpn.mul1Push_spec a (b[0]'hbpos)).2

/-- **`mulFastLimbs3` multiplies**, for all constants and any limb arrays. -/
theorem natOfLimbs_mulFastLimbs3 (top thr t3 : Nat) (a b : Array UInt64) :
    natOfLimbs (mulFastLimbs3 top thr t3 a b).toList = natOfLimbs a.toList * natOfLimbs b.toList := by
  unfold mulFastLimbs3
  by_cases hb0 : b.size = 0
  · rw [dite_eq_left hb0, natOfLimbs_of_size_zero b hb0, Nat.mul_zero,
        natOfLimbs_of_size_zero (Array.emptyWithCapacity 0) rfl]
  · rw [dite_eq_right hb0]
    by_cases hb1 : b.size = 1
    · rw [dite_eq_left hb1]; exact natOfLimbs_single_mul a b hb1
    · rw [dite_eq_right hb1]
      by_cases hs : b.size < top ∨ b.size < 2
      · rw [ite_eq_left (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)]
        exact natOfLimbs_mulLimbs a b
      · rw [ite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)]
        dsimp only
        by_cases ht : b.size < t3
        · rw [ite_eq_left ht]
          have hws := size_workBuffer a b
          obtain ⟨hA, hB⟩ := workBuffer_operands a b
          obtain ⟨s1, _, v1⟩ := Mpn.mulTW_spec thr t3 (workBuffer a b) 0 (a.size + b.size)
            (2 * a.size + b.size) a.size b.size (2 * a.size + 2 * b.size)
            ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
          rw [natOfLimbs_popTo _ _ (by rw [s1, hws]; omega), v1, hA, hB]
        · rw [ite_eq_right ht]
          have hws := size_toomBuffer a b
          obtain ⟨hA, hB⟩ := toomBuffer_operands a b
          obtain ⟨s1, _, v1⟩ := Mpn.mulTW_spec thr t3 (toomBuffer a b) 0 (a.size + b.size)
            (2 * a.size + b.size) a.size b.size (2 * a.size + 2 * b.size)
            ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
          rw [natOfLimbs_popTo _ _ (by rw [s1, hws]; omega), v1, hA, hB]

/-- **`mulFastLimbs` multiplies**, for all constants and any limb arrays. -/
theorem natOfLimbs_mulFastLimbs (top thr : Nat) (a b : Array UInt64) :
    natOfLimbs (mulFastLimbs top thr a b).toList = natOfLimbs a.toList * natOfLimbs b.toList :=
  natOfLimbs_mulFastLimbs3 top thr toom3Threshold a b

/-- **`mulFastWith3 top thr t3` is multiplication**, for all constants. -/
theorem toNat_mulFastWith3 (top thr t3 : Nat) (x y : Natural) :
    (mulFastWith3 top thr t3 x y).toNat = x.toNat * y.toNat := by
  unfold mulFastWith3
  split
  · rw [toNat_ofLimbs, natOfLimbs_mulFastLimbs3]; all_goals rfl
  · rw [toNat_ofLimbs, natOfLimbs_mulFastLimbs3, Nat.mul_comm]; all_goals rfl

/-- **`mulFastWith top thr` is multiplication**, for all constants. -/
theorem toNat_mulFastWith (top thr : Nat) (x y : Natural) :
    (mulFastWith top thr x y).toNat = x.toNat * y.toNat :=
  toNat_mulFastWith3 top thr toom3Threshold x y

/-! ## Squaring -/

/-- The size of `sqrBufferWith cap a` when `3n ≤ cap`: `cap`. -/
theorem size_sqrBufferWith_ge (cap : Nat) (a : Array UInt64) (hcap : 3 * a.size ≤ cap) :
    (sqrBufferWith cap a).size = cap := by
  unfold sqrBufferWith
  dsimp only
  rw [size_zeroPush, size_appendFrom0, size_zeroPush]
  have h0 : (Array.emptyWithCapacity cap : Array UInt64).size = 0 := rfl
  omega

/-- The size of `sqrBuffer a`: `8n`. -/
theorem size_sqrBuffer (a : Array UInt64) : (sqrBuffer a).size = 8 * a.size :=
  size_sqrBufferWith_ge _ a (by omega)

/-- The size of `toomSqrBuffer a`: `10n`. -/
theorem size_toomSqrBuffer (a : Array UInt64) : (toomSqrBuffer a).size = 10 * a.size :=
  size_sqrBufferWith_ge _ a (by omega)

/-- The size of `toom4SqrBuffer a`: `10n`. -/
theorem size_toom4SqrBuffer (a : Array UInt64) : (toom4SqrBuffer a).size = 10 * a.size :=
  size_sqrBufferWith_ge _ a (by omega)

/-- `sqrBufferWith cap a` holds `a` at offset `2n`. -/
theorem sqrBufferWith_operand (cap : Nat) (a : Array UInt64) :
    natOfWindow (sqrBufferWith cap a) (2 * a.size) a.size = natOfLimbs a.toList := by
  unfold sqrBufferWith
  dsimp only
  have h0 : (Array.emptyWithCapacity cap : Array UInt64).size = 0 := rfl
  generalize (UInt64.ofNat cap - UInt64.ofNat cap) = z
  generalize hW2 : zeroPush (Array.emptyWithCapacity cap) z (2 * a.size) = W2
  have hs2 : W2.size = 2 * a.size := by rw [← hW2, size_zeroPush, h0]; omega
  generalize hW3 : appendFrom W2 a 0 = W3
  have hs3 : W3.size = 3 * a.size := by rw [← hW3, size_appendFrom0, hs2]; omega
  rw [natOfWindow_zeroPush_low z _ W3 _ _ (by omega), ← hW3, ← hs2]
  exact natOfWindow_appendFrom_high W2 a

theorem sqrBuffer_operand (a : Array UInt64) :
    natOfWindow (sqrBuffer a) (2 * a.size) a.size = natOfLimbs a.toList :=
  sqrBufferWith_operand _ a

theorem toomSqrBuffer_operand (a : Array UInt64) :
    natOfWindow (toomSqrBuffer a) (2 * a.size) a.size = natOfLimbs a.toList :=
  sqrBufferWith_operand _ a

theorem toom4SqrBuffer_operand (a : Array UInt64) :
    natOfWindow (toom4SqrBuffer a) (2 * a.size) a.size = natOfLimbs a.toList :=
  sqrBufferWith_operand _ a

/-- **`sqrFastLimbs3` squares**, for all constants and any limb array. -/
theorem natOfLimbs_sqrFastLimbs3 (top thr t3 : Nat) (a : Array UInt64) :
    natOfLimbs (sqrFastLimbs3 top thr t3 a).toList = natOfLimbs a.toList * natOfLimbs a.toList := by
  unfold sqrFastLimbs3
  by_cases hs : a.size < top ∨ a.size < 2
  · rw [ite_eq_left (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)]
    exact natOfLimbs_mulLimbs a a
  · rw [ite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)]
    by_cases ht : a.size < t3
    · rw [ite_eq_left ht]
      have hws := size_sqrBuffer a
      have hA := sqrBuffer_operand a
      obtain ⟨s1, _, v1⟩ := Mpn.sqrTW_spec thr t3 (sqrBuffer a) 0 (2 * a.size) a.size (3 * a.size)
        ⟨by omega, by omega, by omega, by omega⟩
      rw [natOfLimbs_popTo _ _ (by rw [s1, hws]; omega), v1, hA]
    · rw [ite_eq_right ht]
      have hws := size_toomSqrBuffer a
      have hA := toomSqrBuffer_operand a
      obtain ⟨s1, _, v1⟩ := Mpn.sqrTW_spec thr t3 (toomSqrBuffer a) 0 (2 * a.size) a.size
        (3 * a.size) ⟨by omega, by omega, by omega, by omega⟩
      rw [natOfLimbs_popTo _ _ (by rw [s1, hws]; omega), v1, hA]

/-- **`sqrFastLimbs` squares**, for all constants and any limb array. -/
theorem natOfLimbs_sqrFastLimbs (top thr : Nat) (a : Array UInt64) :
    natOfLimbs (sqrFastLimbs top thr a).toList = natOfLimbs a.toList * natOfLimbs a.toList :=
  natOfLimbs_sqrFastLimbs3 top thr toom3SqrThreshold a

theorem toNat_sqrFastWith3 (top thr t3 : Nat) (x : Natural) :
    (sqrFastWith3 top thr t3 x).toNat = x.toNat * x.toNat := by
  unfold sqrFastWith3; rw [toNat_ofLimbs, natOfLimbs_sqrFastLimbs3]; all_goals rfl

theorem toNat_sqrFastWith (top thr : Nat) (x : Natural) :
    (sqrFastWith top thr x).toNat = x.toNat * x.toNat :=
  toNat_sqrFastWith3 top thr toom3SqrThreshold x

private theorem canNttMul_bound (n m : Nat) (h : Mpn.canNttMul n m = true) : n + m ≤ 2 ^ 28 := by
  unfold Mpn.canNttMul at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  simpa only [show (1 <<< 28 : Nat) = 2 ^ 28 by decide] using h.2

/-- **`sqrFastLimbs4` squares**, unconditionally for all thresholds. -/
theorem natOfLimbs_sqrFastLimbs4 (top thr t3 t4 : Nat) (a : Array UInt64) :
    natOfLimbs (sqrFastLimbs4 top thr t3 t4 a).toList = natOfLimbs a.toList * natOfLimbs a.toList := by
  unfold sqrFastLimbs4
  by_cases hs : a.size < top ∨ a.size < 2
  · rw [ite_eq_left (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)]
    exact natOfLimbs_mulLimbs a a
  · rw [ite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)]
    by_cases ht3 : a.size < t3
    · rw [ite_eq_left ht3]
      have hws := size_sqrBuffer a
      have hA := sqrBuffer_operand a
      obtain ⟨s1, _, v1⟩ := Mpn.sqrTW_spec thr t3 (sqrBuffer a) 0 (2 * a.size) a.size (3 * a.size)
        ⟨by omega, by omega, by omega, by omega⟩
      rw [natOfLimbs_popTo _ _ (by rw [s1, hws]; omega), v1, hA]
    · rw [ite_eq_right ht3]
      by_cases ht4 : a.size < t4
      · rw [ite_eq_left ht4]
        have hws := size_toomSqrBuffer a
        have hA := toomSqrBuffer_operand a
        obtain ⟨s1, _, v1⟩ := Mpn.sqrTW_spec thr t3 (toomSqrBuffer a) 0 (2 * a.size) a.size
          (3 * a.size) ⟨by omega, by omega, by omega, by omega⟩
        rw [natOfLimbs_popTo _ _ (by rw [s1, hws]; omega), v1, hA]
      · rw [ite_eq_right ht4]
        by_cases hntt : a.size < Mpn.nttMulThreshold ∨ !Mpn.canNttMul a.size a.size = true
        · rw [ite_eq_left (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hntt)]
          have hws := size_toom4SqrBuffer a
          have hA := toom4SqrBuffer_operand a
          obtain ⟨s1, _, v1⟩ := Mpn.sqrT4W_spec thr t3 t4 (toom4SqrBuffer a) 0 (2 * a.size) a.size
            (3 * a.size) ⟨by omega, by omega, by omega, by omega⟩
          rw [natOfLimbs_popTo _ _ (by rw [s1, hws]; omega), v1, hA]
        · rw [ite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hntt)]
          have hcan : Mpn.canNttMul a.size a.size = true := by
            cases hq : Mpn.canNttMul a.size a.size
            · exfalso; apply hntt; right; rw [hq]; rfl
            · rfl
          have hle : 2 * a.size ≤ 2 ^ 28 := by
            have := canNttMul_bound a.size a.size hcan
            omega
          exact (Mpn.nttSqrLimbs_spec a hle).2

/-- **`mulFastLimbs4` multiplies**, unconditionally for all thresholds. -/
theorem natOfLimbs_mulFastLimbs4 (top thr t3 t4 : Nat) (a b : Array UInt64) :
    natOfLimbs (mulFastLimbs4 top thr t3 t4 a b).toList = natOfLimbs a.toList * natOfLimbs b.toList := by
  unfold mulFastLimbs4
  by_cases hb0 : b.size = 0
  · rw [dite_eq_left hb0, natOfLimbs_of_size_zero b hb0, Nat.mul_zero,
        natOfLimbs_of_size_zero (Array.emptyWithCapacity 0) rfl]
  · rw [dite_eq_right hb0]
    by_cases hb1 : b.size = 1
    · rw [dite_eq_left hb1]; exact natOfLimbs_single_mul a b hb1
    · rw [dite_eq_right hb1]
      by_cases hs : b.size < top ∨ b.size < 2
      · rw [ite_eq_left (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)]
        exact natOfLimbs_mulLimbs a b
      · rw [ite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)]
        dsimp only
        by_cases ht3 : b.size < t3
        · rw [ite_eq_left ht3]
          have hws := size_workBuffer a b
          obtain ⟨hA, hB⟩ := workBuffer_operands a b
          obtain ⟨s1, _, v1⟩ := Mpn.mulTW_spec thr t3 (workBuffer a b) 0 (a.size + b.size)
            (2 * a.size + b.size) a.size b.size (2 * a.size + 2 * b.size)
            ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
          rw [natOfLimbs_popTo _ _ (by rw [s1, hws]; omega), v1, hA, hB]
        · rw [ite_eq_right ht3]
          by_cases ht4 : b.size < t4
          · rw [ite_eq_left ht4]
            have hws := size_toomBuffer a b
            obtain ⟨hA, hB⟩ := toomBuffer_operands a b
            obtain ⟨s1, _, v1⟩ := Mpn.mulTW_spec thr t3 (toomBuffer a b) 0 (a.size + b.size)
              (2 * a.size + b.size) a.size b.size (2 * a.size + 2 * b.size)
              ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
            rw [natOfLimbs_popTo _ _ (by rw [s1, hws]; omega), v1, hA, hB]
          · rw [ite_eq_right ht4]
            by_cases hntt : b.size < Mpn.nttMulThreshold ∨ !Mpn.canNttMul a.size b.size = true
            · rw [ite_eq_left (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hntt)]
              have hws := size_toom4Buffer a b
              obtain ⟨hA, hB⟩ := toom4Buffer_operands a b
              obtain ⟨s1, _, v1⟩ := Mpn.mulT4W_spec thr t3 t4 (toom4Buffer a b) 0 (a.size + b.size)
                (2 * a.size + b.size) a.size b.size (2 * a.size + 2 * b.size)
                ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
              rw [natOfLimbs_popTo _ _ (by rw [s1, hws]; omega), v1, hA, hB]
            · rw [ite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hntt)]
              have hcan : Mpn.canNttMul a.size b.size = true := by
                cases hq : Mpn.canNttMul a.size b.size
                · exfalso; apply hntt; right; rw [hq]; rfl
                · rfl
              have hle : a.size + b.size ≤ 2 ^ 28 := canNttMul_bound a.size b.size hcan
              exact (Mpn.nttMulLimbs_spec a b hle).2

/-- **`mulFastWith4` is multiplication**, for all constants. -/
theorem toNat_mulFastWith4 (top thr t3 t4 : Nat) (x y : Natural) :
    (mulFastWith4 top thr t3 t4 x y).toNat = x.toNat * y.toNat := by
  unfold mulFastWith4
  by_cases hsq : (y.limbs.size = x.limbs.size && t3 ≤ x.limbs.size && eqLimbs x.limbs y.limbs) = true
  · rw [ite_eq_left hsq]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsq
    rw [toNat_ofLimbs, natOfLimbs_sqrFastLimbs4]
    unfold toNat
    rw [eqLimbs_sound x.limbs y.limbs hsq.2]
  · rw [ite_eq_right hsq]
    split
    · rw [toNat_ofLimbs, natOfLimbs_mulFastLimbs4]; all_goals rfl
    · rw [toNat_ofLimbs, natOfLimbs_mulFastLimbs4, Nat.mul_comm]; all_goals rfl

/-- **`mulFast` is multiplication.** -/
theorem toNat_mulFast (x y : Natural) : (mulFast x y).toNat = x.toNat * y.toNat :=
  toNat_mulFastWith4 mulBufferThreshold karatsubaThreshold toom3Threshold toom4Threshold x y

/-- **`mul` is multiplication.** -/
theorem toNat_mul (x y : Natural) : (mul x y).toNat = x.toNat * y.toNat := toNat_mulFast x y

theorem toNat_hMul (x y : Natural) : (x * y).toNat = x.toNat * y.toNat := toNat_mul x y

/-- **`sqrFast` squares.** -/
theorem toNat_sqrFast (x : Natural) : (sqrFast x).toNat = x.toNat * x.toNat := by
  unfold sqrFast; rw [toNat_ofLimbs, natOfLimbs_sqrFastLimbs4]; all_goals rfl

end IxMP.Natural
