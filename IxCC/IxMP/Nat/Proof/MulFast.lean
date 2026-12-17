import IxMP.Nat.MulFast
import IxMP.Nat.Proof.Mul
import IxMP.Mpn.Proof.Toom3
import IxMP.Mpn.Proof.Sqr

/-!
# Subquadratic multiplication of naturals is multiplication (`IxMP.Nat.Proof.MulFast`)

* `natOfLimbs_mulFastLimbs`: for all constants `top`, `thr` and any limb arrays, `mulFastLimbs top thr a b`
  denotes the product;
* `toNat_mulFastWith`: `(mulFastWith top thr x y).toNat = x.toNat * y.toNat`, all `top`, `thr`;
* `toNat_mulFast`: `(mulFast x y).toNat = x.toNat * y.toNat`, no side condition.

The work buffer holds copies of the operands at `n + m` and `2n + m` (`appendFrom` keeps the limbs it
is appended to and puts the appended array's limbs after them: `limbAt_appendFrom`); `mulTW_spec` /
`sqrTW_spec` give the product/square in `w[0, …)`; `popTo` keeps exactly those limbs (`popTo_spec`).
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


/-- The size of `workBufferWith cap a b`: `7n + 2m`. -/
theorem size_workBufferWith (cap : Nat) (a b : Array UInt64) :
    (workBufferWith cap a b).size = 7 * a.size + 2 * b.size := by
  unfold workBufferWith
  simp only [size_appendFrom0]
  have h0 : (Array.emptyWithCapacity cap : Array UInt64).size = 0 := rfl
  omega

/-- The size of the work buffer: `7n + 2m`. -/
theorem size_workBuffer (a b : Array UInt64) :
    (workBuffer a b).size = 7 * a.size + 2 * b.size :=
  size_workBufferWith _ a b

/-- `workBufferWith cap a b` holds `a` at `n + m` and `b` at `2n + m`. -/
theorem workBufferWith_operands (cap : Nat) (a b : Array UInt64) :
    natOfWindow (workBufferWith cap a b) (a.size + b.size) a.size = natOfLimbs a.toList ∧
    natOfWindow (workBufferWith cap a b) (2 * a.size + b.size) b.size = natOfLimbs b.toList := by
  unfold workBufferWith
  dsimp only
  generalize hE : (Array.emptyWithCapacity cap : Array UInt64) = E
  have hE0 : E.size = 0 := by rw [← hE]; rfl
  generalize hW2 : appendFrom (appendFrom E a 0) b 0 = W2
  have hs2 : W2.size = a.size + b.size := by rw [← hW2, size_appendFrom0, size_appendFrom0, hE0]; omega
  generalize hW3 : appendFrom W2 a 0 = W3
  have hs3 : W3.size = 2 * a.size + b.size := by rw [← hW3, size_appendFrom0, hs2]; omega
  generalize hW4 : appendFrom W3 b 0 = W4
  have hs4 : W4.size = 2 * a.size + 2 * b.size := by rw [← hW4, size_appendFrom0, hs3]; omega
  have hlow : ∀ (off len : Nat), off + len ≤ W4.size →
      natOfWindow (appendFrom (appendFrom (appendFrom (appendFrom (appendFrom W4 a 0) a 0) a 0) a 0) a 0)
        off len = natOfWindow W4 off len := by
    intro off len hol
    have h1 : off + len ≤ (appendFrom W4 a 0).size := by rw [size_appendFrom0]; omega
    have h2 : off + len ≤ (appendFrom (appendFrom W4 a 0) a 0).size := by
      rw [size_appendFrom0, size_appendFrom0]; omega
    have h3 : off + len ≤ (appendFrom (appendFrom (appendFrom W4 a 0) a 0) a 0).size := by
      rw [size_appendFrom0, size_appendFrom0, size_appendFrom0]; omega
    have h4 : off + len ≤ (appendFrom (appendFrom (appendFrom (appendFrom W4 a 0) a 0) a 0) a 0).size := by
      rw [size_appendFrom0, size_appendFrom0, size_appendFrom0, size_appendFrom0]; omega
    rw [natOfWindow_appendFrom_low _ _ _ _ h4, natOfWindow_appendFrom_low _ _ _ _ h3,
      natOfWindow_appendFrom_low _ _ _ _ h2, natOfWindow_appendFrom_low _ _ _ _ h1,
      natOfWindow_appendFrom_low _ _ _ _ hol]
  refine ⟨?_, ?_⟩
  · rw [hlow (a.size + b.size) a.size (by omega), ← hW4,
      natOfWindow_appendFrom_low W3 b (a.size + b.size) a.size (by omega), ← hW3, ← hs2]
    exact natOfWindow_appendFrom_high W2 a
  · rw [hlow (2 * a.size + b.size) b.size (by omega), ← hW4, ← hs3]
    exact natOfWindow_appendFrom_high W3 b

/-- The work buffer holds `a` at `n + m` and `b` at `2n + m`. -/
theorem workBuffer_operands (a b : Array UInt64) :
    natOfWindow (workBuffer a b) (a.size + b.size) a.size = natOfLimbs a.toList ∧
    natOfWindow (workBuffer a b) (2 * a.size + b.size) b.size = natOfLimbs b.toList :=
  workBufferWith_operands _ a b

/-- The value of `popTo w k` (`popTo` and `popTo_spec` are in `IxMP.Nat.Basic`, shared with division). -/
theorem natOfLimbs_popTo (w : Array UInt64) (k : Nat) (hk : k ≤ w.size) :
    natOfLimbs (popTo w k).toList = natOfWindow w 0 k := by
  obtain ⟨h1, h2⟩ := popTo_spec k w.size w rfl hk
  rw [natOfLimbs_toList, h1]
  exact natOfWindow_congr (fun i hi => h2 (0 + i) (by omega))


/-- The size of the Toom-3 work buffer: `10n + 2m`. -/
theorem size_toomBuffer (a b : Array UInt64) :
    (toomBuffer a b).size = 10 * a.size + 2 * b.size := by
  unfold toomBuffer
  rw [size_appendFrom0, size_appendFrom0, size_appendFrom0, size_workBufferWith]
  omega

/-- The Toom-3 work buffer holds `a` at `n + m` and `b` at `2n + m`, like `workBuffer`. -/
theorem toomBuffer_operands (a b : Array UInt64) :
    natOfWindow (toomBuffer a b) (a.size + b.size) a.size = natOfLimbs a.toList ∧
    natOfWindow (toomBuffer a b) (2 * a.size + b.size) b.size = natOfLimbs b.toList := by
  obtain ⟨hA, hB⟩ := workBufferWith_operands (10 * a.size + 2 * b.size) a b
  have hws := size_workBufferWith (10 * a.size + 2 * b.size) a b
  have low : ∀ off len, off + len ≤ (workBufferWith (10 * a.size + 2 * b.size) a b).size →
      natOfWindow (toomBuffer a b) off len =
        natOfWindow (workBufferWith (10 * a.size + 2 * b.size) a b) off len := by
    intro off len h
    unfold toomBuffer
    rw [natOfWindow_appendFrom_low _ _ _ _ (by rw [size_appendFrom0, size_appendFrom0]; omega),
      natOfWindow_appendFrom_low _ _ _ _ (by rw [size_appendFrom0]; omega),
      natOfWindow_appendFrom_low _ _ _ _ h]
  exact ⟨by rw [low _ _ (by omega), hA], by rw [low _ _ (by omega), hB]⟩

/-- **`mulFastLimbs3` multiplies**, for all constants and any limb arrays. -/
theorem natOfLimbs_mulFastLimbs3 (top thr t3 : Nat) (a b : Array UInt64) :
    natOfLimbs (mulFastLimbs3 top thr t3 a b).toList = natOfLimbs a.toList * natOfLimbs b.toList := by
  unfold mulFastLimbs3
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
  · rw [toNat_ofLimbs, natOfLimbs_mulFastLimbs3]
    all_goals rfl
  · rw [toNat_ofLimbs, natOfLimbs_mulFastLimbs3, Nat.mul_comm]
    all_goals rfl

/-- **`mulFastWith top thr` is multiplication**, for all constants. -/
theorem toNat_mulFastWith (top thr : Nat) (x y : Natural) :
    (mulFastWith top thr x y).toNat = x.toNat * y.toNat :=
  toNat_mulFastWith3 top thr toom3Threshold x y

/-- **`mulFast` is multiplication.** -/
theorem toNat_mulFast (x y : Natural) : (mulFast x y).toNat = x.toNat * y.toNat :=
  toNat_mulFastWith mulBufferThreshold karatsubaThreshold x y

/-- **`mul` is multiplication.** -/
theorem toNat_mul (x y : Natural) : (mul x y).toNat = x.toNat * y.toNat := toNat_mulFast x y

theorem toNat_hMul (x y : Natural) : (x * y).toNat = x.toNat * y.toNat := toNat_mul x y

/-! ## Squaring -/


/-- The size of `sqrBufferWith cap a`: `8n`. -/
theorem size_sqrBufferWith (cap : Nat) (a : Array UInt64) :
    (sqrBufferWith cap a).size = 8 * a.size := by
  unfold sqrBufferWith
  simp only [size_appendFrom0]
  have h0 : (Array.emptyWithCapacity cap : Array UInt64).size = 0 := rfl
  omega

/-- The size of `sqrBuffer a`: `8n`. -/
theorem size_sqrBuffer (a : Array UInt64) : (sqrBuffer a).size = 8 * a.size :=
  size_sqrBufferWith _ a

/-- `sqrBufferWith cap a` holds `a` at offset `2n`. -/
theorem sqrBufferWith_operand (cap : Nat) (a : Array UInt64) :
    natOfWindow (sqrBufferWith cap a) (2 * a.size) a.size = natOfLimbs a.toList := by
  unfold sqrBufferWith
  dsimp only
  generalize hE : (Array.emptyWithCapacity cap : Array UInt64) = E
  have hE0 : E.size = 0 := by rw [← hE]; rfl
  generalize hW2 : appendFrom (appendFrom E a 0) a 0 = W2
  have hs2 : W2.size = 2 * a.size := by rw [← hW2, size_appendFrom0, size_appendFrom0, hE0]; omega
  generalize hW3 : appendFrom W2 a 0 = W3
  have hs3 : W3.size = 3 * a.size := by rw [← hW3, size_appendFrom0, hs2]; omega
  have h1 : 2 * a.size + a.size ≤ (appendFrom W3 a 0).size := by rw [size_appendFrom0]; omega
  have h2 : 2 * a.size + a.size ≤ (appendFrom (appendFrom W3 a 0) a 0).size := by
    rw [size_appendFrom0, size_appendFrom0]; omega
  have h3 : 2 * a.size + a.size ≤ (appendFrom (appendFrom (appendFrom W3 a 0) a 0) a 0).size := by
    rw [size_appendFrom0, size_appendFrom0, size_appendFrom0]; omega
  have h4 : 2 * a.size + a.size ≤
      (appendFrom (appendFrom (appendFrom (appendFrom W3 a 0) a 0) a 0) a 0).size := by
    rw [size_appendFrom0, size_appendFrom0, size_appendFrom0, size_appendFrom0]; omega
  rw [natOfWindow_appendFrom_low _ _ _ _ h4, natOfWindow_appendFrom_low _ _ _ _ h3,
    natOfWindow_appendFrom_low _ _ _ _ h2, natOfWindow_appendFrom_low _ _ _ _ h1,
    natOfWindow_appendFrom_low _ _ _ _ (by omega), ← hW3, ← hs2]
  exact natOfWindow_appendFrom_high W2 a

/-- `sqrBuffer a` holds `a` at offset `2n`. -/
theorem sqrBuffer_operand (a : Array UInt64) :
    natOfWindow (sqrBuffer a) (2 * a.size) a.size = natOfLimbs a.toList :=
  sqrBufferWith_operand _ a

/-- The size of `toomSqrBuffer a`: `10n`. -/
theorem size_toomSqrBuffer (a : Array UInt64) : (toomSqrBuffer a).size = 10 * a.size := by
  unfold toomSqrBuffer
  rw [size_appendFrom0, size_appendFrom0, size_sqrBufferWith]
  omega

/-- `toomSqrBuffer a` holds `a` at offset `2n`. -/
theorem toomSqrBuffer_operand (a : Array UInt64) :
    natOfWindow (toomSqrBuffer a) (2 * a.size) a.size = natOfLimbs a.toList := by
  have hws := size_sqrBufferWith (10 * a.size) a
  unfold toomSqrBuffer
  rw [natOfWindow_appendFrom_low _ _ _ _ (by rw [size_appendFrom0]; omega),
    natOfWindow_appendFrom_low _ _ _ _ (by omega)]
  exact sqrBufferWith_operand _ a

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

/-- **`sqrFastWith3 top thr t3` squares**, for all constants. -/
theorem toNat_sqrFastWith3 (top thr t3 : Nat) (x : Natural) :
    (sqrFastWith3 top thr t3 x).toNat = x.toNat * x.toNat := by
  unfold sqrFastWith3
  rw [toNat_ofLimbs, natOfLimbs_sqrFastLimbs3]
  all_goals rfl

/-- **`sqrFastWith top thr` squares**, for all constants. -/
theorem toNat_sqrFastWith (top thr : Nat) (x : Natural) :
    (sqrFastWith top thr x).toNat = x.toNat * x.toNat :=
  toNat_sqrFastWith3 top thr toom3SqrThreshold x

/-- **`sqrFast` squares.** -/
theorem toNat_sqrFast (x : Natural) : (sqrFast x).toNat = x.toNat * x.toNat :=
  toNat_sqrFastWith sqrBufferThreshold karatsubaSqrThreshold x

end IxMP.Natural
