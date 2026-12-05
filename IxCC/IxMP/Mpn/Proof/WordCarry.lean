import IxMP.Word
import IxMP.Mpn.Proof.Limb

/-!
# The kernels' carries are the word layer's (`IxMP.Mpn.Proof.WordCarry`)

With a carry (borrow) of 0 or 1, lane P's `IxMP.Word.addCarryLo/Out` and `subBorrowLo/Out` are the
expressions the kernels' loops compute (`x + y + c` and `addHi`, `x - y - c` and `subHi`). So a kernel
can switch its carries to the word layer (the form lane W's stage W-b pins to `adc`/`sbb`) by
rewriting with these equations, with no theorem statement changing. Today the `let` form is live
(as fast or faster on the certified route; `notes/mpn.md`).
-/

set_option autoImplicit false

namespace IxMP.Mpn

theorem carryBit_of_le_one (c : UInt64) (h : c.toNat ≤ 1) : IxMP.Word.carryBit c = c := by
  have hc : c = 0 ∨ c = 1 := by
    rcases Nat.lt_or_ge c.toNat 1 with h0 | h1
    · left
      exact UInt64.toNat_inj.mp (by rw [UInt64.toNat_zero]; omega)
    · right
      exact UInt64.toNat_inj.mp (by rw [UInt64.toNat_one]; omega)
  rcases hc with h0 | h1
  · rw [h0]; first | decide | rfl
  · rw [h1]; first | decide | rfl

theorem addCarryLo_eq (x y c : UInt64) (h : c.toNat ≤ 1) :
    IxMP.Word.addCarryLo x y c = x + y + c := by
  unfold IxMP.Word.addCarryLo
  rw [carryBit_of_le_one c h]

theorem addCarryOut_eq (x y c : UInt64) (h : c.toNat ≤ 1) :
    IxMP.Word.addCarryOut x y c = addHi x y c := by
  unfold IxMP.Word.addCarryOut addHi
  rw [carryBit_of_le_one c h]

theorem subBorrowLo_eq (x y c : UInt64) (h : c.toNat ≤ 1) :
    IxMP.Word.subBorrowLo x y c = x - y - c := by
  unfold IxMP.Word.subBorrowLo
  rw [carryBit_of_le_one c h]

theorem subBorrowOut_eq (x y c : UInt64) (h : c.toNat ≤ 1) :
    IxMP.Word.subBorrowOut x y c = subHi x y c := by
  unfold IxMP.Word.subBorrowOut subHi
  rw [carryBit_of_le_one c h]

end IxMP.Mpn
