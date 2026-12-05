import IxMP.Mpn.Mul
import IxMP.Mpn.Proof.Limb

/-!
# One limb of a multiply-add (`IxMP.Mpn.Proof.MulLimb`)

The arithmetic of one step of `mul1`, `addMul1` and `subMul1`: with a full-limb carry in, the low word
and the carry limb out (never wrapping) are the exact result. The carry limbs are named
(`mulCarry`, `addMulCarry`, `subMulCarry`); each is definitionally the expression its loop builds.
-/

set_option autoImplicit false

namespace IxMP.Mpn

/-- The carry limb out of one `mul1` step: `x * m + c` over `2^64`. -/
def mulCarry (x m c : UInt64) : UInt64 :=
  IxMP.Word.mulWideHi x m +
    (if IxMP.Word.mulWideLo x m + c < IxMP.Word.mulWideLo x m then 1 else 0)

/-- The carry limb out of one `addMul1` step: `x * m + d + c` over `2^64`. -/
def addMulCarry (x m d c : UInt64) : UInt64 :=
  IxMP.Word.mulWideHi x m +
    (if IxMP.Word.mulWideLo x m + d < IxMP.Word.mulWideLo x m then 1 else 0) +
    (if IxMP.Word.mulWideLo x m + d + c < IxMP.Word.mulWideLo x m + d then 1 else 0)

/-- The borrow limb out of one `subMul1` step. -/
def subMulCarry (x m d c : UInt64) : UInt64 :=
  IxMP.Word.mulWideHi x m +
    (if IxMP.Word.mulWideLo x m + c < IxMP.Word.mulWideLo x m then 1 else 0) +
    (if d < IxMP.Word.mulWideLo x m + c then 1 else 0)

theorem mulWide_le (x m : UInt64) : x.toNat * m.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := by
  have hx := u64_toNat_lt x
  have hm := u64_toNat_lt m
  exact Nat.mul_le_mul (by omega) (by omega)

/-- **One limb of `mul1`.** -/
theorem mul_limb (x m c : UInt64) :
    (IxMP.Word.mulWideLo x m + c).toNat + (mulCarry x m c).toNat * 2 ^ 64 =
      x.toNat * m.toNat + c.toNat := by
  have hspec := IxMP.Word.mulWide_spec x m
  have hP := mulWide_le x m
  have hl := u64_toNat_lt (IxMP.Word.mulWideLo x m)
  have hh := u64_toNat_lt (IxMP.Word.mulWideHi x m)
  have hc := u64_toNat_lt c
  have hr : (IxMP.Word.mulWideLo x m + c).toNat =
      ((IxMP.Word.mulWideLo x m).toNat + c.toNat) % 2 ^ 64 := UInt64.toNat_add _ _
  unfold mulCarry
  rw [UInt64.toNat_add (IxMP.Word.mulWideHi x m) _, toNat_ite01]
  split
  · rename_i h1
    have h1' := UInt64.lt_iff_toNat_lt.mp h1
    omega
  · rename_i h1
    have h1' := mt UInt64.lt_iff_toNat_lt.mpr h1
    omega

/-- **One limb of `addMul1`.** -/
theorem addMul_limb (x m d c : UInt64) :
    (IxMP.Word.mulWideLo x m + d + c).toNat + (addMulCarry x m d c).toNat * 2 ^ 64 =
      x.toNat * m.toNat + d.toNat + c.toNat := by
  have hspec := IxMP.Word.mulWide_spec x m
  have hP := mulWide_le x m
  have hl := u64_toNat_lt (IxMP.Word.mulWideLo x m)
  have hh := u64_toNat_lt (IxMP.Word.mulWideHi x m)
  have hd := u64_toNat_lt d
  have hc := u64_toNat_lt c
  have hs : (IxMP.Word.mulWideLo x m + d).toNat =
      ((IxMP.Word.mulWideLo x m).toNat + d.toNat) % 2 ^ 64 := UInt64.toNat_add _ _
  have hr : (IxMP.Word.mulWideLo x m + d + c).toNat =
      ((IxMP.Word.mulWideLo x m + d).toNat + c.toNat) % 2 ^ 64 := UInt64.toNat_add _ _
  have hsl := u64_toNat_lt (IxMP.Word.mulWideLo x m + d)
  unfold addMulCarry
  rw [UInt64.toNat_add (IxMP.Word.mulWideHi x m + _) _, UInt64.toNat_add (IxMP.Word.mulWideHi x m) _,
    toNat_ite01, toNat_ite01]
  split <;> split <;> rename_i h1 h2
  · have h1' := UInt64.lt_iff_toNat_lt.mp h1
    have h2' := UInt64.lt_iff_toNat_lt.mp h2
    omega
  · have h1' := UInt64.lt_iff_toNat_lt.mp h1
    have h2' := mt UInt64.lt_iff_toNat_lt.mpr h2
    omega
  · have h1' := mt UInt64.lt_iff_toNat_lt.mpr h1
    have h2' := UInt64.lt_iff_toNat_lt.mp h2
    omega
  · have h1' := mt UInt64.lt_iff_toNat_lt.mpr h1
    have h2' := mt UInt64.lt_iff_toNat_lt.mpr h2
    omega

/-- **One limb of `subMul1`.** -/
theorem subMul_limb (x m d c : UInt64) :
    (d - (IxMP.Word.mulWideLo x m + c)).toNat + x.toNat * m.toNat + c.toNat =
      d.toNat + (subMulCarry x m d c).toNat * 2 ^ 64 := by
  have hspec := IxMP.Word.mulWide_spec x m
  have hP := mulWide_le x m
  have hl := u64_toNat_lt (IxMP.Word.mulWideLo x m)
  have hh := u64_toNat_lt (IxMP.Word.mulWideHi x m)
  have hd := u64_toNat_lt d
  have hc := u64_toNat_lt c
  have ht : (IxMP.Word.mulWideLo x m + c).toNat =
      ((IxMP.Word.mulWideLo x m).toNat + c.toNat) % 2 ^ 64 := UInt64.toNat_add _ _
  have htl := u64_toNat_lt (IxMP.Word.mulWideLo x m + c)
  have hr : (d - (IxMP.Word.mulWideLo x m + c)).toNat =
      (2 ^ 64 - (IxMP.Word.mulWideLo x m + c).toNat + d.toNat) % 2 ^ 64 := u64_toNat_sub _ _
  unfold subMulCarry
  rw [UInt64.toNat_add (IxMP.Word.mulWideHi x m + _) _, UInt64.toNat_add (IxMP.Word.mulWideHi x m) _,
    toNat_ite01, toNat_ite01]
  split <;> split <;> rename_i h1 h2
  · have h1' := UInt64.lt_iff_toNat_lt.mp h1
    have h2' := UInt64.lt_iff_toNat_lt.mp h2
    omega
  · have h1' := UInt64.lt_iff_toNat_lt.mp h1
    have h2' := mt UInt64.lt_iff_toNat_lt.mpr h2
    omega
  · have h1' := mt UInt64.lt_iff_toNat_lt.mpr h1
    have h2' := UInt64.lt_iff_toNat_lt.mp h2
    omega
  · have h1' := mt UInt64.lt_iff_toNat_lt.mpr h1
    have h2' := mt UInt64.lt_iff_toNat_lt.mpr h2
    omega

end IxMP.Mpn
