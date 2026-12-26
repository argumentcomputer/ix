import IxCC.X86.Vec16
import IxCC.X86.Table.Exec
import IxCC.X86.Table.Safe
import IxCC.X86.Constructors

/-!
# Row execution and footprint lemmas for `X86.Vec16` (`X86.Vec16Proof`)

Row-level `Op.exec` and `Op.reads`/`Op.writes` footprint lemmas for 16-byte
scratch-XMM SSE2 operations (`Vec16Op`), separated from `X86.Vec16` so syntax
and compiler modules (`Xv.Syntax`, `Xv.Select.*`) do not pull in `X86.Table.Exec`
or `X86.Table.Safe`. -/

namespace IxCC.X86

namespace Vec16Op

private theorem flags_merge_unchanged (fl : ByteEval.Flags) :
    ByteEval.Flags.merge (fun _ => .unchanged) fl {} = fl := by
  cases fl; rfl

theorem exec_pxor_self (core : Core) (fl : ByteEval.Flags) :
    Op.pxorRR.exec [.xmm .xmm0, .xmm .xmm0] core fl = .ok (core.setXmm .xmm0 0, fl) := by
  simp [Op.exec, Op.run, Op.pxorRR, desc, Table.vecBinDesc, Table.vecBinSem, Table.xmmSlot,
    readVecSlots, writeVecSlots, Arg.loadVec, Arg.storeVec, RegVal.asVec, Core.readXmm, Core.setXmm,
    Except.mapError, bind, Except.bind, pure, Except.pure, flags_merge_unchanged, BitVec.xor_self]

theorem exec_movdquLoad (r : XMM) (m : MemAddr) (core : Core) (fl : ByteEval.Flags) {v : Vec128}
    (hr : core.memory.read128? (m.eval core) = .ok v) :
    Op.movdquLoad.exec [.xmm r, .mem m.normalize] core fl = .ok (core.setXmm r v, fl) := by
  simp [Op.exec, Op.run, Op.movdquLoad, desc, Table.movdquDesc, Table.vecMoveSem, Table.xmmSlot,
    Table.mem128Slot, readVecSlots, writeVecSlots, Arg.loadVec, Arg.storeVec, RegVal.asVec,
    hr, Except.mapError, bind, Except.bind, pure, Except.pure, flags_merge_unchanged]

theorem exec_movdquStore (m : MemAddr) (r : XMM) (core : Core) (fl : ByteEval.Flags) {mem' : Memory}
    (hw : core.memory.write128? (m.eval core) (core.readXmm r) = .ok mem') :
    Op.movdquStore.exec [.mem m.normalize, .xmm r] core fl = .ok ({ core with memory := mem' }, fl) := by
  simp [Op.exec, Op.run, Op.movdquStore, desc, Table.movdquDesc, Table.vecMoveSem, Table.xmmSlot,
    Table.mem128Slot, readVecSlots, writeVecSlots, Arg.loadVec, Arg.storeVec, RegVal.asVec,
    hw, Except.mapError, bind, Except.bind, pure, Except.pure, flags_merge_unchanged]

theorem exec_binRow (op : Vec16Op)
    (hbin : op = .xor16 ∨ op = .and16 ∨ op = .or16 ∨ op = .add8x16 ∨ op = .add32x4)
    (core : Core) (fl : ByteEval.Flags) :
    op.binRow.exec [.xmm .xmm0, .xmm .xmm1] core fl =
      .ok (core.setXmm .xmm0 (op.applyBin (core.readXmm .xmm0) (core.readXmm .xmm1)), fl) := by
  rcases hbin with rfl | rfl | rfl | rfl | rfl <;>
    simp [Op.exec, Op.run, binRow, applyBin, Op.pxorRR, Op.pandRR, Op.porRR, Op.paddbRR, Op.padddRR,
      desc, Table.vecBinDesc, Table.vecBinSem, Table.xmmSlot, readVecSlots, writeVecSlots,
      Arg.loadVec, Arg.storeVec, RegVal.asVec, Core.readXmm, Core.setXmm,
      Except.mapError, bind, Except.bind, pure, Except.pure, flags_merge_unchanged]

theorem pxor_foot (r₁ r₂ : XMM) (core : Core) :
    Op.reads Op.pxorRR [.xmm r₁, .xmm r₂] core = [] ∧
      Op.writes Op.pxorRR [.xmm r₁, .xmm r₂] core = [] := by
  simp [Op.reads, Op.writes, Op.pops, Op.pushes, Op.pxorRR, desc, Table.vecBinDesc, Table.xmmSlot,
    slotReads, slotWrites, Arg.accessBytes]

theorem binRow_foot (op : Vec16Op) (r₁ r₂ : XMM) (core : Core) :
    Op.reads op.binRow [.xmm r₁, .xmm r₂] core = [] ∧
      Op.writes op.binRow [.xmm r₁, .xmm r₂] core = [] := by
  cases op <;>
    simp [binRow, Op.reads, Op.writes, Op.pops, Op.pushes, Op.pxorRR, Op.pandRR, Op.porRR,
      Op.paddbRR, Op.padddRR, desc, Table.vecBinDesc, Table.xmmSlot, slotReads, slotWrites, Arg.accessBytes]

theorem movdquLoad_foot (r : XMM) (m : MemAddr) (core : Core) :
    Op.reads Op.movdquLoad [.xmm r, .mem m.normalize] core = [⟨m.eval core, 16⟩] ∧
      Op.writes Op.movdquLoad [.xmm r, .mem m.normalize] core = [] := by
  simp [Op.reads, Op.writes, Op.pops, Op.pushes, Op.movdquLoad, desc, Table.movdquDesc, Table.xmmSlot,
    Table.mem128Slot, slotReads, slotWrites, Arg.accessBytes, Slot.bytes]

theorem movdquStore_foot (m : MemAddr) (r : XMM) (core : Core) :
    Op.reads Op.movdquStore [.mem m.normalize, .xmm r] core = [] ∧
      Op.writes Op.movdquStore [.mem m.normalize, .xmm r] core = [⟨m.eval core, 16⟩] := by
  simp [Op.reads, Op.writes, Op.pops, Op.pushes, Op.movdquStore, desc, Table.movdquDesc, Table.xmmSlot,
    Table.mem128Slot, slotReads, slotWrites, Arg.accessBytes, Slot.bytes]

theorem readXmm_setXmm (core : Core) (r r' : XMM) (v : Vec128) :
    (core.setXmm r v).readXmm r' = if r' = r then v else core.readXmm r' := by
  simp [Core.setXmm, Core.readXmm, XMMRegisters.set]

theorem readReg_setXmm (core : Core) (r : XMM) (v : Vec128) (g : GPR) :
    (core.setXmm r v).readReg g = core.readReg g := rfl

theorem eval_setXmm (core : Core) (r : XMM) (v : Vec128) (m : MemAddr) :
    m.eval (core.setXmm r v) = m.eval core := rfl

end Vec16Op

end IxCC.X86
