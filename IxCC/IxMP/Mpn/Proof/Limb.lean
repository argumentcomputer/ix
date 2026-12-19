import IxMP.Mpn.Add
import IxMP.Mpn.Sub

/-!
# One limb of an addition or a subtraction (`IxMP.Mpn.Proof.Limb`)

The arithmetic facts about the loop bodies of `IxMP.Mpn.Add` and `IxMP.Mpn.Sub`: with a carry (or
borrow) of 0 or 1, the carry (borrow) out is again 0 or 1, both for the two-compare form (`add_limb`,
`sub_limb`) and for `IxMP.Word`'s components the loops use since W-b (`addCarry_limb`,
`subBorrow_limb`). Stated on exactly the terms the loop bodies build, so that the loop proofs use them
after unfolding the `let`s.
-/

set_option autoImplicit false

namespace IxMP.Mpn

theorem u64_toNat_lt (x : UInt64) : x.toNat < 2 ^ 64 := x.toBitVec.isLt

theorem u64_toNat_sub (a b : UInt64) : (a - b).toNat = (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 :=
  UInt64.toNat_sub a b

theorem toNat_ite01 (p : Prop) [Decidable p] :
    (if p then (1 : UInt64) else 0).toNat = if p then 1 else 0 := by
  by_cases h : p
  · rw [ite_eq_left h, ite_eq_left h]; rfl
  · rw [ite_eq_right h, ite_eq_right h]; rfl

theorem toNat_add01 (p q : Prop) [Decidable p] [Decidable q] :
    ((if p then (1 : UInt64) else 0) + (if q then (1 : UInt64) else 0)).toNat =
      (if p then 1 else 0) + (if q then 1 else 0) := by
  rw [UInt64.toNat_add, toNat_ite01, toNat_ite01]
  apply Nat.mod_eq_of_lt
  split <;> split <;> omega

/-- **One limb of an addition**: `x + y + c` with `c ≤ 1` is the low word plus `2^64` times the carry
of the two compares, which is at most 1. -/
theorem add_limb (x y c : UInt64) (hc : c.toNat ≤ 1) :
    (x + y + c).toNat +
        ((if x + y < x then (1 : UInt64) else 0) +
          (if x + y + c < x + y then (1 : UInt64) else 0)).toNat * 2 ^ 64 =
      x.toNat + y.toNat + c.toNat ∧
    ((if x + y < x then (1 : UInt64) else 0) +
        (if x + y + c < x + y then (1 : UInt64) else 0)).toNat ≤ 1 := by
  have hx := u64_toNat_lt x
  have hy := u64_toNat_lt y
  have hs : (x + y).toNat = (x.toNat + y.toNat) % 2 ^ 64 := UInt64.toNat_add x y
  have hr : (x + y + c).toNat = ((x + y).toNat + c.toNat) % 2 ^ 64 := UInt64.toNat_add (x + y) c
  rw [toNat_add01]
  by_cases h1 : x + y < x
  · have h1' := UInt64.lt_iff_toNat_lt.mp h1
    rw [ite_eq_left h1]
    by_cases h2 : x + y + c < x + y
    · have h2' := UInt64.lt_iff_toNat_lt.mp h2
      rw [ite_eq_left h2]
      omega
    · have h2' := mt UInt64.lt_iff_toNat_lt.mpr h2
      rw [ite_eq_right h2]
      omega
  · have h1' := mt UInt64.lt_iff_toNat_lt.mpr h1
    rw [ite_eq_right h1]
    by_cases h2 : x + y + c < x + y
    · have h2' := UInt64.lt_iff_toNat_lt.mp h2
      rw [ite_eq_left h2]
      omega
    · have h2' := mt UInt64.lt_iff_toNat_lt.mpr h2
      rw [ite_eq_right h2]
      omega

/-- **One limb of a subtraction**: `x - y - c` with `c ≤ 1`, plus `y + c`, is `x` plus `2^64` times the
borrow of the two compares, which is at most 1. -/
theorem sub_limb (x y c : UInt64) (hc : c.toNat ≤ 1) :
    (x - y - c).toNat + y.toNat + c.toNat =
      x.toNat +
        ((if x < y then (1 : UInt64) else 0) + (if x - y < c then (1 : UInt64) else 0)).toNat *
          2 ^ 64 ∧
    ((if x < y then (1 : UInt64) else 0) + (if x - y < c then (1 : UInt64) else 0)).toNat ≤ 1 := by
  have hx := u64_toNat_lt x
  have hy := u64_toNat_lt y
  have hc' := u64_toNat_lt c
  have hd : (x - y).toNat = (2 ^ 64 - y.toNat + x.toNat) % 2 ^ 64 := u64_toNat_sub x y
  have hr : (x - y - c).toNat = (2 ^ 64 - c.toNat + (x - y).toNat) % 2 ^ 64 :=
    u64_toNat_sub (x - y) c
  have hdl := u64_toNat_lt (x - y)
  rw [toNat_add01]
  by_cases h1 : x < y
  · have h1' := UInt64.lt_iff_toNat_lt.mp h1
    rw [ite_eq_left h1]
    by_cases h2 : x - y < c
    · have h2' := UInt64.lt_iff_toNat_lt.mp h2
      rw [ite_eq_left h2]
      omega
    · have h2' := mt UInt64.lt_iff_toNat_lt.mpr h2
      rw [ite_eq_right h2]
      omega
  · have h1' := mt UInt64.lt_iff_toNat_lt.mpr h1
    rw [ite_eq_right h1]
    by_cases h2 : x - y < c
    · have h2' := UInt64.lt_iff_toNat_lt.mp h2
      rw [ite_eq_left h2]
      omega
    · have h2' := mt UInt64.lt_iff_toNat_lt.mpr h2
      rw [ite_eq_right h2]
      omega

/-- Adding 1 to a limb wraps exactly at `2^64 - 1`, detected by the compare `x + 1 < x`. -/
theorem inc_limb (x : UInt64) :
    (x + 1).toNat + (if x + 1 < x then 1 else 0) * 2 ^ 64 = x.toNat + 1 := by
  have hx := u64_toNat_lt x
  have hr : (x + 1).toNat = (x.toNat + (1 : UInt64).toNat) % 2 ^ 64 := UInt64.toNat_add x 1
  have h1 : (1 : UInt64).toNat = 1 := rfl
  rw [h1] at hr
  by_cases h : x + 1 < x
  · have h' := UInt64.lt_iff_toNat_lt.mp h
    rw [ite_eq_left h]
    omega
  · have h' := mt UInt64.lt_iff_toNat_lt.mpr h
    rw [ite_eq_right h]
    omega

/-- Subtracting 1 from a limb wraps exactly at `0`, detected by the compare `x < x - 1`. -/
theorem dec_limb (x : UInt64) :
    (x - 1).toNat + 1 = x.toNat + (if x < x - 1 then 1 else 0) * 2 ^ 64 := by
  have hx := u64_toNat_lt x
  have hr : (x - 1).toNat = (2 ^ 64 - (1 : UInt64).toNat + x.toNat) % 2 ^ 64 := u64_toNat_sub x 1
  have h1 : (1 : UInt64).toNat = 1 := rfl
  rw [h1] at hr
  by_cases h : x < x - 1
  · have h' := UInt64.lt_iff_toNat_lt.mp h
    rw [ite_eq_left h]
    omega
  · have h' := mt UInt64.lt_iff_toNat_lt.mpr h
    rw [ite_eq_right h]
    omega

/-- `C · (2^64)^(m+1) = 2^64 · (C · (2^64)^m)`: the shape the loop proofs need. -/
theorem mul_pow_succ (C m : Nat) : C * (2 ^ 64) ^ (m + 1) = 2 ^ 64 * (C * (2 ^ 64) ^ m) := by
  rw [Nat.pow_succ, Nat.mul_comm ((2 ^ 64) ^ m) (2 ^ 64), Nat.mul_left_comm]


/-- `add_limb` on the loop's carry helper. -/
theorem addHi_spec (x y c : UInt64) (hc : c.toNat ≤ 1) :
    (x + y + c).toNat + (addHi x y c).toNat * 2 ^ 64 = x.toNat + y.toNat + c.toNat ∧
    (addHi x y c).toNat ≤ 1 :=
  add_limb x y c hc

/-- `sub_limb` on the loop's borrow helper. -/
theorem subHi_spec (x y c : UInt64) (hc : c.toNat ≤ 1) :
    (x - y - c).toNat + y.toNat + c.toNat = x.toNat + (subHi x y c).toNat * 2 ^ 64 ∧
    (subHi x y c).toNat ≤ 1 :=
  sub_limb x y c hc

/-- **One limb of an addition, word form** (the loops' carries since W-b): `IxMP.Word.addCarry_spec`
with a carry in of 0 or 1. -/
theorem addCarry_limb (x y c : UInt64) (hc : c.toNat ≤ 1) :
    (IxMP.Word.addCarryLo x y c).toNat + (IxMP.Word.addCarryOut x y c).toNat * 2 ^ 64 =
      x.toNat + y.toNat + c.toNat ∧
    (IxMP.Word.addCarryOut x y c).toNat ≤ 1 := by
  refine ⟨?_, IxMP.Word.addCarryOut_le_one x y c⟩
  rw [IxMP.Word.addCarry_spec, IxMP.Spec.carryOf_of_le_one hc]

/-- **One limb of a subtraction, word form**: `IxMP.Word.subBorrow_spec` with a borrow in of 0 or 1. -/
theorem subBorrow_limb (x y c : UInt64) (hc : c.toNat ≤ 1) :
    (IxMP.Word.subBorrowLo x y c).toNat + y.toNat + c.toNat =
      x.toNat + (IxMP.Word.subBorrowOut x y c).toNat * 2 ^ 64 ∧
    (IxMP.Word.subBorrowOut x y c).toNat ≤ 1 := by
  have h := IxMP.Word.subBorrow_spec x y c
  rw [IxMP.Spec.carryOf_of_le_one hc] at h
  refine ⟨h, ?_⟩
  rw [IxMP.Word.subBorrowOut_toNat]
  split <;> omega

end IxMP.Mpn
