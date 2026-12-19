import IxMP.Word
import IxCC.BigNat.LimbOps
import IxCC.Src.Word

/-!
# The word layer and the compiler's limb operations (`IxMP.Bridge.LimbOps`)

Two facts about each function of `IxMP.Word`:

1. **It computes what the corresponding `IxCC.BigNat.LimbOps` primitive computes**
   (`addCarryLo_eq_limbOps`, …), with IxMP's carry word `c` as the `Bool` `c != 0`. So every proof
   about the library that uses the `LimbOps` specifications carries over.
2. **It computes the compiler's meaning of the corresponding limb-component operation**
   (`IxCC.Src.WordOp.eval` / `eval3` at `.w64`: `addCarryLo_eval3`, …). This is the statement a pin
   of the function to that operation needs (lane W): the pinned constant's own body and the
   compiler's rule agree on every word.
-/

set_option autoImplicit false

namespace IxMP.Bridge

open IxMP.Spec IxMP.Word
open IxCC.Src (WordOp WordResult Width)

theorem carryOf_toNat_bne (c : UInt64) : (c != 0).toNat = carryOf c.toNat := by
  unfold carryOf
  by_cases h : c.toNat = 0
  · have hc : c = 0 := UInt64.toNat_inj.mp (h.trans UInt64.toNat_zero.symm)
    rw [ite_eq_left h]
    subst hc
    decide
  · have hc : (c != 0) = true := by
      rw [bne_iff_ne]
      intro hc
      exact h ((congrArg UInt64.toNat hc).trans UInt64.toNat_zero)
    rw [ite_eq_right h, hc, Bool.toNat_true]

theorem carryOf_eq_beq (c : Nat) : carryOf c = if c == 0 then 0 else 1 := by
  unfold carryOf
  by_cases h : c = 0
  · rw [ite_eq_left h, ite_eq_left (beq_iff_eq.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (fun hc => h (beq_iff_eq.mp hc))]

/-! ## Against `IxCC.BigNat.LimbOps` -/

theorem addCarryLo_eq_limbOps (a b c : UInt64) :
    addCarryLo a b c = (IxCC.BigNat.addCarry64 a b (c != 0)).1 := by
  apply UInt64.toNat_inj.mp
  have h := IxCC.BigNat.addCarry64_spec a b (c != 0)
  have hl := UInt64.toNat_lt (IxCC.BigNat.addCarry64 a b (c != 0)).1
  rw [carryOf_toNat_bne] at h
  rw [addCarryLo_toNat]
  omega

theorem addCarryOut_eq_limbOps (a b c : UInt64) :
    (addCarryOut a b c).toNat = (IxCC.BigNat.addCarry64 a b (c != 0)).2.toNat := by
  have h := IxCC.BigNat.addCarry64_spec a b (c != 0)
  have hl := UInt64.toNat_lt (IxCC.BigNat.addCarry64 a b (c != 0)).1
  rw [carryOf_toNat_bne] at h
  rw [addCarryOut_toNat]
  omega

theorem subBorrowLo_eq_limbOps (a b c : UInt64) :
    subBorrowLo a b c = (IxCC.BigNat.subBorrow64 a b (c != 0)).1 := by
  apply UInt64.toNat_inj.mp
  have h := IxCC.BigNat.subBorrow64_spec a b (c != 0)
  have hl := UInt64.toNat_lt (IxCC.BigNat.subBorrow64 a b (c != 0)).1
  have hb := UInt64.toNat_lt b
  have hk1 := carryOf_le_one c.toNat
  have ho : (IxCC.BigNat.subBorrow64 a b (c != 0)).2.toNat ≤ 1 := by
    cases (IxCC.BigNat.subBorrow64 a b (c != 0)).2 <;> decide
  rw [carryOf_toNat_bne] at h
  rw [subBorrowLo_toNat]
  omega

theorem subBorrowOut_eq_limbOps (a b c : UInt64) :
    (subBorrowOut a b c).toNat = (IxCC.BigNat.subBorrow64 a b (c != 0)).2.toNat := by
  have h := IxCC.BigNat.subBorrow64_spec a b (c != 0)
  have hl := UInt64.toNat_lt (IxCC.BigNat.subBorrow64 a b (c != 0)).1
  have hb := UInt64.toNat_lt b
  have hk1 := carryOf_le_one c.toNat
  have ho : (IxCC.BigNat.subBorrow64 a b (c != 0)).2.toNat ≤ 1 := by
    cases (IxCC.BigNat.subBorrow64 a b (c != 0)).2 <;> decide
  rw [carryOf_toNat_bne] at h
  rw [subBorrowOut_toNat]
  split <;> omega

theorem mulWideLo_eq_limbOps (a b : UInt64) : mulWideLo a b = (IxCC.BigNat.mulWide64 a b).1 := by
  apply UInt64.toNat_inj.mp
  have h := IxCC.BigNat.mulWide64_spec a b
  have hl := UInt64.toNat_lt (IxCC.BigNat.mulWide64 a b).1
  rw [mulWideLo_toNat]
  omega

theorem mulWideHi_eq_limbOps (a b : UInt64) : mulWideHi a b = (IxCC.BigNat.mulWide64 a b).2 := by
  apply UInt64.toNat_inj.mp
  have h := IxCC.BigNat.mulWide64_spec a b
  have hl := UInt64.toNat_lt (IxCC.BigNat.mulWide64 a b).1
  rw [mulWideHi_toNat]
  omega

theorem divWideQ_eq_limbOps (hi lo d : UInt64) (h : hi < d) :
    divWideQ hi lo d h = (IxCC.BigNat.divWide64 hi lo d h).1 := by
  apply UInt64.toNat_inj.mp
  rw [divWideQ_toNat, IxCC.BigNat.divWide64_fst]

theorem divWideR_eq_limbOps (hi lo d : UInt64) (h : hi < d) :
    divWideR hi lo d h = (IxCC.BigNat.divWide64 hi lo d h).2 := by
  apply UInt64.toNat_inj.mp
  rw [divWideR_toNat, IxCC.BigNat.divWide64_snd]

theorem clz_eq_limbOps (x : UInt64) : clz x = IxCC.BigNat.clz64 x := by
  apply UInt64.toNat_inj.mp
  rw [clz_toNat]
  by_cases hx : x = 0
  · rw [hx, IxCC.BigNat.clz64_zero]
    rfl
  · have hx' : x.toNat ≠ 0 := fun h0 => hx (UInt64.toNat_inj.mp (h0.trans UInt64.toNat_zero.symm))
    rw [ite_eq_right hx', IxCC.BigNat.clz64_toNat_of_ne_zero x hx]

/-! ## Against the compiler's limb-component operations -/

theorem addCarryLo_eval3 (a b c : UInt64) :
    WordOp.eval3 .w64 .addCarryLo a.toNat b.toNat c.toNat =
      some (.word .w64 (addCarryLo a b c).toNat) := by
  rw [addCarryLo_toNat, carryOf_eq_beq]
  rfl

theorem addCarryOut_eval3 (a b c : UInt64) :
    WordOp.eval3 .w64 .addCarryOut a.toNat b.toNat c.toNat =
      some (.word .w64 (addCarryOut a b c).toNat) := by
  have ha := UInt64.toNat_lt a
  have hb := UInt64.toNat_lt b
  have hk1 := carryOf_le_one c.toNat
  have hk := carryOf_eq_beq c.toNat
  rw [addCarryOut_toNat]
  show some (WordResult.word .w64
      (if 2 ^ 64 ≤ a.toNat + b.toNat + (if c.toNat == 0 then 0 else 1) then 1 else 0)) = _
  rw [← hk]
  congr 2
  split <;> omega

theorem subBorrowLo_eval3 (a b c : UInt64) :
    WordOp.eval3 .w64 .subBorrowLo a.toNat b.toNat c.toNat =
      some (.word .w64 (subBorrowLo a b c).toNat) := by
  have ha := UInt64.toNat_lt a
  have hb := UInt64.toNat_lt b
  have hk1 := carryOf_le_one c.toNat
  have hk := carryOf_eq_beq c.toNat
  rw [subBorrowLo_toNat]
  show some (WordResult.word .w64
      (if a.toNat < b.toNat + (if c.toNat == 0 then 0 else 1)
        then 2 ^ 64 + a.toNat - (b.toNat + (if c.toNat == 0 then 0 else 1))
        else a.toNat - (b.toNat + (if c.toNat == 0 then 0 else 1)))) = _
  rw [← hk]
  congr 2
  split <;> omega

theorem subBorrowOut_eval3 (a b c : UInt64) :
    WordOp.eval3 .w64 .subBorrowOut a.toNat b.toNat c.toNat =
      some (.word .w64 (subBorrowOut a b c).toNat) := by
  rw [subBorrowOut_toNat, carryOf_eq_beq]
  rfl

theorem mulWideLo_eval (a b : UInt64) :
    WordOp.eval .w64 .mulWideLo a.toNat b.toNat = .word .w64 (mulWideLo a b).toNat := by
  rw [mulWideLo_toNat]
  rfl

theorem mulWideHi_eval (a b : UInt64) :
    WordOp.eval .w64 .mulWideHi a.toNat b.toNat = .word .w64 (mulWideHi a b).toNat := by
  rw [mulWideHi_toNat]
  rfl

theorem divWideQ_eval3 (hi lo d : UInt64) (h : hi < d) :
    WordOp.eval3 .w64 .divWideQ hi.toNat lo.toNat d.toNat =
      some (.word .w64 (divWideQ hi lo d h).toNat) := by
  rw [divWideQ_toNat]
  show (if hi.toNat < d.toNat then _ else none) = _
  rw [ite_eq_left (show hi.toNat < d.toNat from h)]
  rfl

theorem divWideR_eval3 (hi lo d : UInt64) (h : hi < d) :
    WordOp.eval3 .w64 .divWideR hi.toNat lo.toNat d.toNat =
      some (.word .w64 (divWideR hi lo d h).toNat) := by
  rw [divWideR_toNat]
  show (if hi.toNat < d.toNat then _ else none) = _
  rw [ite_eq_left (show hi.toNat < d.toNat from h)]
  rfl

theorem clz_eval (x : UInt64) :
    WordOp.eval .w64 .clz64 x.toNat 0 = .word .w64 (clz x).toNat := by
  rw [clz_toNat]
  by_cases h : x.toNat = 0
  · rw [ite_eq_left h]
    show WordResult.word .w64 (if x.toNat == 0 then 64 else 63 - Nat.log2 x.toNat) = _
    rw [ite_eq_left (beq_iff_eq.mpr h)]
  · rw [ite_eq_right h]
    show WordResult.word .w64 (if x.toNat == 0 then 64 else 63 - Nat.log2 x.toNat) = _
    rw [ite_eq_right (fun hc => h (beq_iff_eq.mp hc))]

end IxMP.Bridge
