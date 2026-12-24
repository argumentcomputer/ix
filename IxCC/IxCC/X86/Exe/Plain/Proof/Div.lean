import IxCC.X86.Exe.Plain.Proof.Blocks

/-! # Wide division for the shell's decimal printing

`div r` with a nonzero high half: the 128-bit dividend `rdx:rax` divided by `r`, which cannot
fault while `rdx < r`. Printing a natural held in limbs divides the limbs, most significant
first, carrying each remainder into the high half of the next division
(`Plain.divLimbs_spec`). -/

set_option autoImplicit false

namespace IxCC.X86.Exe.Plain

open IxCC.X86
open IxCC.X86.Encode (instructionOperation execute_linear)

/-- `div r` (64-bit unsigned divide of `rdx:rax`: `rax := dividend / r`, `rdx := dividend % r`)
when `rdx < r`. -/
theorem exec_div128 (s : ByteEval.State) (r : GPR) (len : Nat)
    (hhi : (s.core.readReg .rdx).toNat < (s.core.readReg r).toNat) :
    ∃ fl, ByteEval.execute ⟨instructionOperation (.op (Op.divM .w64) [.reg r]), len⟩ s =
      .ok ⟨let d := (s.core.readReg .rdx).toNat * 2 ^ 64 + (s.core.readReg .rax).toNat
          (s.core.setReg .rax (UInt64.ofNat (d / (s.core.readReg r).toNat))).setReg
            .rdx (UInt64.ofNat (d % (s.core.readReg r).toNat)),
        s.rip + UInt64.ofNat len, fl⟩ := by
  rw [instructionOperation, execute_linear rfl]
  simp only [Op.exec, Op.run, Op.inputs, Op.stage, desc, Op.divM, Table.divDesc, Table.rmSlot,
    Table.divSem, Role.reads, Role.writes, readSlots, readImplicits, writeSlots,
    writeImplicits, Arg.load, Except.mapError, bind, Except.bind, pure, Except.pure, Core.writeReg,
    Width.bits, IxCC.X86.Exe.Process.truncate64, List.filterMap_cons, List.filterMap_nil, List.cons_append,
    List.nil_append, List.headD, List.tail, ↓reduceIte]
  have hcond : (((s.core.readReg r).toNat == 0) ||
      decide ((s.core.readReg r).toNat ≤ (s.core.readReg .rdx).toNat)) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    omega
  rw [hcond]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, rfl⟩

end IxCC.X86.Exe.Plain
