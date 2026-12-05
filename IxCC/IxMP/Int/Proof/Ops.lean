import IxMP.Int.Ops
import IxMP.Int.Proof.Basic
import IxMP.Nat.Proof.Add
import IxMP.Nat.Proof.Sub
import IxMP.Nat.Proof.Cmp
import IxMP.Nat.Proof.MulFast

/-!
# The integer operations are Lean's (`IxMP.Int.Proof.Ops`)

Each operation of `IxMP.Int.Ops` equals Lean's `Int` function, with no side condition:
`toInt_neg`, `toNat_natAbs`, `toInt_ofNat`, `toInt_negSucc`, `toNat_toNatural`, `toInt_add`,
`toInt_sub`, `toInt_mul`, `cmp_eq`, `beq_eq`, `blt_eq`, `ble_eq`, `nonneg_eq`.
-/

set_option autoImplicit false

namespace IxMP.Integer

open IxMP.Spec

/-- **Negation** is `Int.neg`. -/
theorem toInt_neg (x : Integer) : (neg x).toInt = -x.toInt := by
  unfold neg
  rw [toInt_mk', toInt_def]
  cases x.isNeg
  · rfl
  · show ((x.mag.toNat : Nat) : Int) = -(-((x.mag.toNat : Nat) : Int))
    rw [Int.neg_neg]

/-- **`natAbs`** is `Int.natAbs`. -/
theorem toNat_natAbs (x : Integer) : (natAbs x).toNat = x.toInt.natAbs :=
  (natAbs_toInt x).symm

/-- **`ofNat`** is `Int.ofNat`. -/
theorem toInt_ofNat (v : Nat) : (ofNat v).toInt = Int.ofNat v := by
  unfold ofNat
  rw [toInt_ofNatural, Natural.toNat_ofNat]
  rfl

/-- **`negSucc`** is `Int.negSucc`. -/
theorem toInt_negSucc (v : Nat) : (negSucc v).toInt = Int.negSucc v := by
  unfold negSucc
  rw [toInt_mk', signed_true, Natural.toNat_ofNat, Int.negSucc_eq]
  omega

/-- **`toNatural`** is `Int.toNat`. -/
theorem toNat_toNatural (x : Integer) : (toNatural x).toNat = x.toInt.toNat := by
  unfold toNatural
  rw [toInt_def]
  cases x.isNeg
  · rfl
  · show (Natural.sub x.mag x.mag).toNat = (-((x.mag.toNat : Nat) : Int)).toNat
    rw [Natural.toNat_sub, Nat.sub_self]
    omega

/-- The general addition is `Int.add`. -/
theorem toInt_addGen (x y : Integer) : (addGen x y).toInt = x.toInt + y.toInt := by
  unfold addGen
  rw [toInt_def x, toInt_def y]
  cases hx : x.isNeg <;> cases hy : y.isNeg
  · show (mk' false (Natural.add x.mag y.mag)).toInt = _
    rw [toInt_mk', Natural.toNat_add]
    simp only [signed_false]
    omega
  · show (match Natural.cmp x.mag y.mag with
      | .lt => mk' true (Natural.sub y.mag x.mag)
      | _ => mk' false (Natural.sub x.mag y.mag)).toInt = _
    rw [Natural.cmp_eq]
    cases h : compare x.mag.toNat y.mag.toNat
    · have := Nat.compare_eq_lt.mp h
      rw [toInt_mk', Natural.toNat_sub]
      simp only [signed_true, signed_false]
      omega
    · have := Nat.compare_eq_eq.mp h
      rw [toInt_mk', Natural.toNat_sub]
      simp only [signed_true, signed_false]
      omega
    · have := Nat.compare_eq_gt.mp h
      rw [toInt_mk', Natural.toNat_sub]
      simp only [signed_true, signed_false]
      omega
  · show (match Natural.cmp x.mag y.mag with
      | .lt => mk' false (Natural.sub y.mag x.mag)
      | _ => mk' true (Natural.sub x.mag y.mag)).toInt = _
    rw [Natural.cmp_eq]
    cases h : compare x.mag.toNat y.mag.toNat
    · have := Nat.compare_eq_lt.mp h
      rw [toInt_mk', Natural.toNat_sub]
      simp only [signed_true, signed_false]
      omega
    · have := Nat.compare_eq_eq.mp h
      rw [toInt_mk', Natural.toNat_sub]
      simp only [signed_true, signed_false]
      omega
    · have := Nat.compare_eq_gt.mp h
      rw [toInt_mk', Natural.toNat_sub]
      simp only [signed_true, signed_false]
      omega
  · show (mk' true (Natural.add x.mag y.mag)).toInt = _
    rw [toInt_mk', Natural.toNat_add]
    simp only [signed_true]
    omega

/-- The general subtraction is `Int.sub`. -/
theorem toInt_subGen (x y : Integer) : (subGen x y).toInt = x.toInt - y.toInt := by
  unfold subGen
  rw [toInt_def x, toInt_def y]
  cases hx : x.isNeg <;> cases hy : y.isNeg
  · show (match Natural.cmp x.mag y.mag with
      | .lt => mk' true (Natural.sub y.mag x.mag)
      | _ => mk' false (Natural.sub x.mag y.mag)).toInt = _
    rw [Natural.cmp_eq]
    cases h : compare x.mag.toNat y.mag.toNat
    · have := Nat.compare_eq_lt.mp h
      rw [toInt_mk', Natural.toNat_sub]
      simp only [signed_true, signed_false]
      omega
    · have := Nat.compare_eq_eq.mp h
      rw [toInt_mk', Natural.toNat_sub]
      simp only [signed_false]
      omega
    · have := Nat.compare_eq_gt.mp h
      rw [toInt_mk', Natural.toNat_sub]
      simp only [signed_false]
      omega
  · show (mk' false (Natural.add x.mag y.mag)).toInt = _
    rw [toInt_mk', Natural.toNat_add]
    simp only [signed_true, signed_false]
    omega
  · show (mk' true (Natural.add x.mag y.mag)).toInt = _
    rw [toInt_mk', Natural.toNat_add]
    simp only [signed_true, signed_false]
    omega
  · show (match Natural.cmp x.mag y.mag with
      | .lt => mk' false (Natural.sub y.mag x.mag)
      | _ => mk' true (Natural.sub x.mag y.mag)).toInt = _
    rw [Natural.cmp_eq]
    cases h : compare x.mag.toNat y.mag.toNat
    · have := Nat.compare_eq_lt.mp h
      rw [toInt_mk', Natural.toNat_sub]
      simp only [signed_true, signed_false]
      omega
    · have := Nat.compare_eq_eq.mp h
      rw [toInt_mk', Natural.toNat_sub]
      simp only [signed_true]
      omega
    · have := Nat.compare_eq_gt.mp h
      rw [toInt_mk', Natural.toNat_sub]
      simp only [signed_true]
      omega

/-- The general multiplication is `Int.mul`. -/
theorem toInt_mulGen (x y : Integer) : (mulGen x y).toInt = x.toInt * y.toInt := by
  unfold mulGen
  rw [toInt_mk', Natural.toNat_mulFast, toInt_def x, toInt_def y]
  cases x.isNeg <;> cases y.isNeg
  · show ((x.mag.toNat * y.mag.toNat : Nat) : Int) =
      ((x.mag.toNat : Nat) : Int) * ((y.mag.toNat : Nat) : Int)
    rw [Int.natCast_mul]
  · show -((x.mag.toNat * y.mag.toNat : Nat) : Int) =
      ((x.mag.toNat : Nat) : Int) * -((y.mag.toNat : Nat) : Int)
    rw [Int.natCast_mul, Int.mul_neg]
  · show -((x.mag.toNat * y.mag.toNat : Nat) : Int) =
      -((x.mag.toNat : Nat) : Int) * ((y.mag.toNat : Nat) : Int)
    rw [Int.natCast_mul, Int.neg_mul]
  · show ((x.mag.toNat * y.mag.toNat : Nat) : Int) =
      -((x.mag.toNat : Nat) : Int) * -((y.mag.toNat : Nat) : Int)
    rw [Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg]

/-! ## The one-limb fast path -/

/-- A one-limb natural is its limb, as an indexed read (lane M's `Natural.toNat_of_size_one` states it
with `limbAt`). -/
theorem natural_toNat_of_size_one (m : Natural) (h1 : m.limbs.size = 1)
    (h0 : 0 < m.limbs.size) : m.toNat = (m.limbs[0]'h0).toNat := by
  unfold Natural.toNat
  rw [natOfLimbs_toList, h1, natOfWindow_succ, natOfWindow_zero, limbAt_of_lt h0]
  omega

theorem toNat_ofLimbs_one (d : UInt64) :
    (Natural.ofLimbs ((Array.emptyWithCapacity 1).push d)).toNat = d.toNat := by
  rw [Natural.toNat_ofLimbs]
  simp

theorem toNat_ofLimbs_two (s c : UInt64) :
    (Natural.ofLimbs (((Array.emptyWithCapacity 2).push s).push c)).toNat =
      s.toNat + 2 ^ 64 * c.toNat := by
  rw [Natural.toNat_ofLimbs]
  simp

/-- The two limbs of a one-limb sum. -/
theorem add_two_limbs (a b : UInt64) :
    (a + b).toNat + 2 ^ 64 * (Word.addCarryOut a b 0).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Word.addCarryOut_toNat, UInt64.toNat_zero]
  have h0 : carryOf 0 = 0 := rfl
  rw [h0, Nat.add_zero]
  exact Nat.mod_add_div _ _

/-- The two limbs of a one-limb product. -/
theorem mul_two_limbs (a b : UInt64) :
    (a * b).toNat + 2 ^ 64 * (Word.mulWideHi a b).toNat = a.toNat * b.toNat := by
  rw [UInt64.toNat_mul, Word.mulWideHi_toNat]
  exact Nat.mod_add_div _ _

/-- `i` or `-i`. -/
def flipIf (f : Bool) (i : Int) : Int := if f then -i else i

theorem flipIf_false (i : Int) : flipIf false i = i := rfl

theorem flipIf_true (i : Int) : flipIf true i = -i := rfl

theorem signed_bne (s f : Bool) (m : Nat) : signed (s != f) m = flipIf f (signed s m) := by
  cases s <;> cases f
  · rfl
  · rfl
  · rfl
  · show ((m : Nat) : Int) = -(-((m : Nat) : Int))
    rw [Int.neg_neg]

/-- **The one-limb sum or difference**: `x + y` (`flip = false`) or `x - y` (`flip = true`). -/
theorem toInt_addOne (x y : Integer) (flip : Bool) (hx : 0 < x.mag.limbs.size)
    (hy : 0 < y.mag.limbs.size) (h1 : x.mag.limbs.size = 1) (h2 : y.mag.limbs.size = 1) :
    (addOne x y flip hx hy).toInt = x.toInt + flipIf flip y.toInt := by
  have hA := natural_toNat_of_size_one x.mag h1 hx
  have hB := natural_toNat_of_size_one y.mag h2 hy
  rw [toInt_def x, toInt_def y, ← signed_bne, hA, hB]
  unfold addOne
  generalize x.mag.limbs[0]'hx = a
  generalize y.mag.limbs[0]'hy = b
  generalize (y.isNeg != flip) = t
  generalize x.isNeg = s
  split
  · rename_i hs
    have hst : s = t := beq_iff_eq.mp hs
    subst hst
    dsimp only
    rw [toInt_mk', toNat_ofLimbs_two, add_two_limbs]
    cases s
    · simp only [signed_false]
      omega
    · simp only [signed_true]
      omega
  · rename_i hs
    have hst : s ≠ t := fun e => hs (beq_iff_eq.mpr e)
    dsimp only
    split
    · rename_i hab
      have hab' := UInt64.lt_iff_toNat_lt.mp hab
      rw [toInt_mk', toNat_ofLimbs_one,
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt hab'))]
      cases s <;> cases t
      · exact absurd rfl hst
      · simp only [signed_true, signed_false]
        omega
      · simp only [signed_true, signed_false]
        omega
      · exact absurd rfl hst
    · rename_i hab
      have hab' : b.toNat ≤ a.toNat := Nat.le_of_not_lt (fun h => hab (UInt64.lt_iff_toNat_lt.mpr h))
      rw [toInt_mk', toNat_ofLimbs_one,
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hab')]
      cases s <;> cases t
      · exact absurd rfl hst
      · simp only [signed_true, signed_false]
        omega
      · simp only [signed_true, signed_false]
        omega
      · exact absurd rfl hst

/-- **The one-limb product.** -/
theorem toInt_mulOne (x y : Integer) (hx : 0 < x.mag.limbs.size) (hy : 0 < y.mag.limbs.size)
    (h1 : x.mag.limbs.size = 1) (h2 : y.mag.limbs.size = 1) :
    (mulOne x y hx hy).toInt = x.toInt * y.toInt := by
  have hA := natural_toNat_of_size_one x.mag h1 hx
  have hB := natural_toNat_of_size_one y.mag h2 hy
  have hm : (mulOne x y hx hy).toInt = (mulGen x y).toInt := by
    unfold mulOne mulGen
    dsimp only
    rw [toInt_mk', toInt_mk', toNat_ofLimbs_two, mul_two_limbs, Natural.toNat_mulFast, hA, hB]
  rw [hm, toInt_mulGen]

/-- **Addition** is `Int.add`. -/
theorem toInt_add (x y : Integer) : (add x y).toInt = x.toInt + y.toInt := by
  unfold add
  split
  · rename_i hx
    split
    · rename_i hy
      rw [toInt_addOne x y false _ _ hx hy, flipIf_false]
    · exact toInt_addGen x y
  · exact toInt_addGen x y

/-- **Subtraction** is `Int.sub`. -/
theorem toInt_sub (x y : Integer) : (sub x y).toInt = x.toInt - y.toInt := by
  unfold sub
  split
  · rename_i hx
    split
    · rename_i hy
      rw [toInt_addOne x y true _ _ hx hy, flipIf_true, Int.sub_eq_add_neg]
    · exact toInt_subGen x y
  · exact toInt_subGen x y

/-- **Multiplication** is `Int.mul`. -/
theorem toInt_mul (x y : Integer) : (mul x y).toInt = x.toInt * y.toInt := by
  unfold mul
  split
  · rename_i hx
    split
    · rename_i hy
      exact toInt_mulOne x y _ _ hx hy
    · exact toInt_mulGen x y
  · exact toInt_mulGen x y

/-- **Comparison** is Lean's `compare` on `Int`. -/
theorem cmp_eq (x y : Integer) : cmp x y = compare x.toInt y.toInt := by
  unfold cmp
  rw [toInt_def x, toInt_def y]
  cases hx : x.isNeg <;> cases hy : y.isNeg
  · show Natural.cmp x.mag y.mag = _
    rw [Natural.cmp_eq]
    cases h : compare x.mag.toNat y.mag.toNat
    · exact (Int.compare_eq_lt.mpr (by have := Nat.compare_eq_lt.mp h; simp only [signed_false]; omega)).symm
    · exact (Int.compare_eq_eq.mpr (by have := Nat.compare_eq_eq.mp h; simp only [signed_false]; omega)).symm
    · exact (Int.compare_eq_gt.mpr (by have := Nat.compare_eq_gt.mp h; simp only [signed_false]; omega)).symm
  · have := pos_of_isNeg hy
    exact (Int.compare_eq_gt.mpr (by simp only [signed_true, signed_false]; omega)).symm
  · have := pos_of_isNeg hx
    exact (Int.compare_eq_lt.mpr (by simp only [signed_true, signed_false]; omega)).symm
  · show Natural.cmp y.mag x.mag = _
    rw [Natural.cmp_eq]
    cases h : compare y.mag.toNat x.mag.toNat
    · exact (Int.compare_eq_lt.mpr (by have := Nat.compare_eq_lt.mp h; simp only [signed_true]; omega)).symm
    · exact (Int.compare_eq_eq.mpr (by have := Nat.compare_eq_eq.mp h; simp only [signed_true]; omega)).symm
    · exact (Int.compare_eq_gt.mpr (by have := Nat.compare_eq_gt.mp h; simp only [signed_true]; omega)).symm

/-- **Equality test** is `Int.decEq`. -/
theorem beq_eq (x y : Integer) : beq x y = decide (x.toInt = y.toInt) := by
  unfold beq
  rw [cmp_eq]
  cases h : compare x.toInt y.toInt
  · have := Int.compare_eq_lt.mp h
    exact (decide_eq_false (by omega)).symm
  · exact (decide_eq_true (Int.compare_eq_eq.mp h)).symm
  · have := Int.compare_eq_gt.mp h
    exact (decide_eq_false (by omega)).symm

/-- **`<` test** is `Int.decLt`. -/
theorem blt_eq (x y : Integer) : blt x y = decide (x.toInt < y.toInt) := by
  unfold blt
  rw [cmp_eq]
  cases h : compare x.toInt y.toInt
  · exact (decide_eq_true (Int.compare_eq_lt.mp h)).symm
  · have := Int.compare_eq_eq.mp h
    exact (decide_eq_false (by omega)).symm
  · have := Int.compare_eq_gt.mp h
    exact (decide_eq_false (by omega)).symm

/-- **`≤` test** is `Int.decLe`. -/
theorem ble_eq (x y : Integer) : ble x y = decide (x.toInt ≤ y.toInt) := by
  unfold ble
  rw [cmp_eq]
  cases h : compare x.toInt y.toInt
  · have := Int.compare_eq_lt.mp h
    exact (decide_eq_true (by omega)).symm
  · have := Int.compare_eq_eq.mp h
    exact (decide_eq_true (by omega)).symm
  · have := Int.compare_eq_gt.mp h
    exact (decide_eq_false (by omega)).symm

/-- **`0 ≤ x` test** is `Int.decNonneg`. -/
theorem nonneg_eq (x : Integer) : nonneg x = decide (0 ≤ x.toInt) := by
  unfold nonneg
  have h := isNeg_iff x
  cases hx : x.isNeg
  · exact (decide_eq_true (by have := (not_congr h).mp (by rw [hx]; exact Bool.false_ne_true); omega)).symm
  · exact (decide_eq_false (by have := h.mp hx; omega)).symm

theorem toInt_hNeg (x : Integer) : (-x).toInt = -x.toInt := toInt_neg x
theorem toInt_hAdd (x y : Integer) : (x + y).toInt = x.toInt + y.toInt := toInt_add x y
theorem toInt_hSub (x y : Integer) : (x - y).toInt = x.toInt - y.toInt := toInt_sub x y
theorem toInt_hMul (x y : Integer) : (x * y).toInt = x.toInt * y.toInt := toInt_mul x y

end IxMP.Integer
