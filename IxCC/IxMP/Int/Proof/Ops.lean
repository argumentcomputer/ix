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

/-- **Addition** is `Int.add`. -/
theorem toInt_add (x y : Integer) : (add x y).toInt = x.toInt + y.toInt := by
  unfold add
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

/-- **Subtraction** is `Int.sub`. -/
theorem toInt_sub (x y : Integer) : (sub x y).toInt = x.toInt - y.toInt := by
  unfold sub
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
      simp only [signed_true, signed_false]
      omega
    · have := Nat.compare_eq_gt.mp h
      rw [toInt_mk', Natural.toNat_sub]
      simp only [signed_true, signed_false]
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
      simp only [signed_true, signed_false]
      omega
    · have := Nat.compare_eq_gt.mp h
      rw [toInt_mk', Natural.toNat_sub]
      simp only [signed_true, signed_false]
      omega

/-- **Multiplication** is `Int.mul`. -/
theorem toInt_mul (x y : Integer) : (mul x y).toInt = x.toInt * y.toInt := by
  unfold mul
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
