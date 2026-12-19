import IxMP.Mpn.Mul
import IxMP.Mpn.Proof.Limb

/-!
# One limb of a multiply-add (`IxMP.Mpn.Proof.MulLimb`)

The arithmetic of one step of `mul1`, `addMul1`, `subMul1` and the rows: with a full-limb carry in,
the low word and the carry limb out (never wrapping) are the exact result. The low words
(`mulLow`, `addMulLow`, `subMulLow`) and the carry limbs (`mulCarry`, `addMulCarry`, `subMulCarry`)
are named; each is definitionally the expression its loop builds from `IxMP.Word`'s components
(`mulWideHi`/`mulWideLo`, `addCarryLo`/`addCarryOut`, `subBorrowLo`/`subBorrowOut`, carry in `0`).
-/

set_option autoImplicit false

namespace IxMP.Mpn

open IxMP.Word in
/-- The low word of one `mul1` step: `x * m + c` modulo `2^64`. -/
def mulLow (x m c : UInt64) : UInt64 := addCarryLo (mulWideLo x m) c 0

open IxMP.Word in
/-- The carry limb out of one `mul1` step: `x * m + c` over `2^64`. -/
def mulCarry (x m c : UInt64) : UInt64 := mulWideHi x m + addCarryOut (mulWideLo x m) c 0

open IxMP.Word in
/-- The low word of one `addMul1` step: `x * m + d + c` modulo `2^64`. -/
def addMulLow (x m d c : UInt64) : UInt64 := addCarryLo (addCarryLo (mulWideLo x m) d 0) c 0

open IxMP.Word in
/-- The carry limb out of one `addMul1` step: `x * m + d + c` over `2^64`. -/
def addMulCarry (x m d c : UInt64) : UInt64 :=
  mulWideHi x m + addCarryOut (mulWideLo x m) d 0 + addCarryOut (addCarryLo (mulWideLo x m) d 0) c 0

open IxMP.Word in
/-- The low word of one `subMul1` step: `d - (x * m + c)` modulo `2^64`. -/
def subMulLow (x m d c : UInt64) : UInt64 := subBorrowLo d (addCarryLo (mulWideLo x m) c 0) 0

open IxMP.Word in
/-- The borrow limb out of one `subMul1` step. -/
def subMulCarry (x m d c : UInt64) : UInt64 :=
  mulWideHi x m + addCarryOut (mulWideLo x m) c 0 + subBorrowOut d (addCarryLo (mulWideLo x m) c 0) 0

theorem mulWide_le (x m : UInt64) : x.toNat * m.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := by
  have hx := u64_toNat_lt x
  have hm := u64_toNat_lt m
  exact Nat.mul_le_mul (by omega) (by omega)

theorem carryOf_zero_word : IxMP.Spec.carryOf (0 : UInt64).toNat = 0 := by
  rw [UInt64.toNat_zero]
  exact IxMP.Spec.carryOf_of_le_one (Nat.zero_le 1)

/-- **One limb of `mul1`.** -/
theorem mul_limb (x m c : UInt64) :
    (mulLow x m c).toNat + (mulCarry x m c).toNat * 2 ^ 64 = x.toNat * m.toNat + c.toNat := by
  have hspec := IxMP.Word.mulWide_spec x m
  have hP := mulWide_le x m
  have hl := u64_toNat_lt (IxMP.Word.mulWideLo x m)
  have hh := u64_toNat_lt (IxMP.Word.mulWideHi x m)
  have hc := u64_toNat_lt c
  unfold mulLow mulCarry
  simp only [UInt64.toNat_add, IxMP.Word.addCarryLo_toNat, IxMP.Word.addCarryOut_toNat,
    carryOf_zero_word]
  omega

/-- **One limb of `addMul1`.** -/
theorem addMul_limb (x m d c : UInt64) :
    (addMulLow x m d c).toNat + (addMulCarry x m d c).toNat * 2 ^ 64 =
      x.toNat * m.toNat + d.toNat + c.toNat := by
  have hspec := IxMP.Word.mulWide_spec x m
  have hP := mulWide_le x m
  have hl := u64_toNat_lt (IxMP.Word.mulWideLo x m)
  have hh := u64_toNat_lt (IxMP.Word.mulWideHi x m)
  have hd := u64_toNat_lt d
  have hc := u64_toNat_lt c
  unfold addMulLow addMulCarry
  simp only [UInt64.toNat_add, IxMP.Word.addCarryLo_toNat, IxMP.Word.addCarryOut_toNat,
    carryOf_zero_word]
  omega

/-- **One limb of `subMul1`.** -/
theorem subMul_limb (x m d c : UInt64) :
    (subMulLow x m d c).toNat + x.toNat * m.toNat + c.toNat =
      d.toNat + (subMulCarry x m d c).toNat * 2 ^ 64 := by
  have hspec := IxMP.Word.mulWide_spec x m
  have hP := mulWide_le x m
  have hl := u64_toNat_lt (IxMP.Word.mulWideLo x m)
  have hh := u64_toNat_lt (IxMP.Word.mulWideHi x m)
  have hd := u64_toNat_lt d
  have hc := u64_toNat_lt c
  unfold subMulLow subMulCarry
  simp only [UInt64.toNat_add, IxMP.Word.addCarryLo_toNat, IxMP.Word.addCarryOut_toNat,
    IxMP.Word.subBorrowLo_toNat, IxMP.Word.subBorrowOut_toNat, carryOf_zero_word]
  split <;> omega

end IxMP.Mpn
