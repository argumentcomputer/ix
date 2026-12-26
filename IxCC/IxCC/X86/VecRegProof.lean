import IxCC.X86.VecReg
import IxCC.X86.Vec16Proof

/-!
# Row execution and footprint lemmas for `X86.VecReg` (`X86.VecRegProof`)

Row-level `Op.exec` and `Op.reads`/`Op.writes` footprint lemmas for
register-resident 128-bit XMM vector operations, separated from `X86.VecReg`
so syntax and compiler modules do not pull in `X86.Table.Exec` or
`X86.Table.Safe`. -/

namespace IxCC.X86

namespace VecReg

private theorem flags_merge_unchanged (fl : ByteEval.Flags) :
    ByteEval.Flags.merge (fun _ => .unchanged) fl {} = fl := by
  cases fl; rfl

theorem exec_vzero (dst : XMM) (core : Core) (fl : ByteEval.Flags) :
    Op.pxorRR.exec [.xmm dst, .xmm dst] core fl = .ok (core.setXmm dst 0, fl) := by
  simp [Op.exec, Op.run, Op.pxorRR, desc, Table.vecBinDesc, Table.vecBinSem, Table.xmmSlot,
    readVecSlots, writeVecSlots, Arg.loadVec, Arg.storeVec, RegVal.asVec, Core.readXmm, Core.setXmm,
    Except.mapError, bind, Except.bind, pure, Except.pure, flags_merge_unchanged, BitVec.xor_self]

theorem exec_vmov (dst src : XMM) (core : Core) (fl : ByteEval.Flags) :
    Op.movdqaRR.exec [.xmm dst, .xmm src] core fl = .ok (core.setXmm dst (core.readXmm src), fl) := by
  simp [Op.exec, Op.run, Op.movdqaRR, desc, Table.movdqaDesc, Table.vecMoveSem, Table.xmmSlot,
    readVecSlots, writeVecSlots, Arg.loadVec, Arg.storeVec, RegVal.asVec, Core.readXmm, Core.setXmm,
    Except.mapError, bind, Except.bind, pure, Except.pure, flags_merge_unchanged]

theorem vmov_foot (dst src : XMM) (core : Core) :
    Op.reads Op.movdqaRR [.xmm dst, .xmm src] core = [] ∧
      Op.writes Op.movdqaRR [.xmm dst, .xmm src] core = [] := by
  simp [Op.reads, Op.writes, Op.pops, Op.pushes, Op.movdqaRR, desc, Table.movdqaDesc, Table.xmmSlot,
    slotReads, slotWrites, Arg.accessBytes]

theorem exec_vbin (op : VecBinOp) (dst src : XMM) (core : Core) (fl : ByteEval.Flags) :
    op.row.exec [.xmm dst, .xmm src] core fl =
      .ok (core.setXmm dst (op.apply (core.readXmm dst) (core.readXmm src)), fl) := by
  cases op <;>
    simp [VecBinOp.row, VecBinOp.apply, Op.exec, Op.run,
      Op.pxorRR, Op.porRR, Op.pandRR, Op.paddbRR, Op.padddRR, Op.paddqRR,
      Op.psubbRR, Op.psubdRR, Op.punpckldqRR, Op.punpckhdqRR,
      Op.pcmpeqbRR, Op.pcmpeqdRR, Op.pshufbRR,
      desc, Table.vecBinDesc, Table.pshufbDesc, Table.vecBinSem, Table.xmmSlot,
      readVecSlots, writeVecSlots, Arg.loadVec, Arg.storeVec, RegVal.asVec, Core.readXmm, Core.setXmm,
      Except.mapError, bind, Except.bind, pure, Except.pure, flags_merge_unchanged]

theorem vbin_foot (op : VecBinOp) (dst src : XMM) (core : Core) :
    Op.reads op.row [.xmm dst, .xmm src] core = [] ∧
      Op.writes op.row [.xmm dst, .xmm src] core = [] := by
  cases op <;>
    simp [VecBinOp.row, Op.reads, Op.writes, Op.pops, Op.pushes,
      Op.pxorRR, Op.porRR, Op.pandRR, Op.paddbRR, Op.padddRR, Op.paddqRR,
      Op.psubbRR, Op.psubdRR, Op.punpckldqRR, Op.punpckhdqRR,
      Op.pcmpeqbRR, Op.pcmpeqdRR, Op.pshufbRR,
      desc, Table.vecBinDesc, Table.pshufbDesc, Table.xmmSlot,
      slotReads, slotWrites, Arg.accessBytes]

theorem exec_vshift (op : VecShiftOp) (dst : XMM) (imm : UInt8) (core : Core) (fl : ByteEval.Flags) :
    op.row.exec [.xmm dst, .imm (signExtend8 imm)] core fl =
      .ok (core.setXmm dst (op.apply (core.readXmm dst) imm), fl) := by
  cases op <;>
    simp [VecShiftOp.row, VecShiftOp.apply, Op.exec, Op.run, Op.pslldMI8, Op.psrldMI8,
      desc, Table.vecShift32Desc, Table.vecShiftSem, Table.xmmSlot, Table.immSlot,
      readVecSlots, writeVecSlots, Arg.loadVec, Arg.storeVec, RegVal.asVec, Core.readXmm, Core.setXmm,
      Except.mapError, bind, Except.bind, pure, Except.pure, flags_merge_unchanged]

theorem vshift_foot (op : VecShiftOp) (dst : XMM) (imm : UInt8) (core : Core) :
    Op.reads op.row [.xmm dst, .imm (signExtend8 imm)] core = [] ∧
      Op.writes op.row [.xmm dst, .imm (signExtend8 imm)] core = [] := by
  cases op <;>
    simp [VecShiftOp.row, Op.reads, Op.writes, Op.pops, Op.pushes, Op.pslldMI8, Op.psrldMI8,
      desc, Table.vecShift32Desc, Table.xmmSlot, Table.immSlot, slotReads, slotWrites, Arg.accessBytes]

theorem exec_vpshufd (dst src : XMM) (imm : UInt8) (core : Core) (fl : ByteEval.Flags) :
    Op.pshufdRMI8.exec [.xmm dst, .xmm src, .imm (signExtend8 imm)] core fl =
      .ok (core.setXmm dst (Table.vecShuf32 (core.readXmm src) (signExtend8 imm)), fl) := by
  simp [Op.exec, Op.run, Op.pshufdRMI8, desc, Table.pshufdDesc, Table.vecShiftSem,
    Table.xmmSlot, Table.immSlot, readVecSlots, writeVecSlots, Arg.loadVec, Arg.storeVec,
    RegVal.asVec, Core.readXmm, Core.setXmm,
    Except.mapError, bind, Except.bind, pure, Except.pure, flags_merge_unchanged]

theorem vpshufd_foot (dst src : XMM) (imm : UInt8) (core : Core) :
    Op.reads Op.pshufdRMI8 [.xmm dst, .xmm src, .imm (signExtend8 imm)] core = [] ∧
      Op.writes Op.pshufdRMI8 [.xmm dst, .xmm src, .imm (signExtend8 imm)] core = [] := by
  simp [Op.reads, Op.writes, Op.pops, Op.pushes, Op.pshufdRMI8, desc, Table.pshufdDesc,
    Table.xmmSlot, Table.immSlot, slotReads, slotWrites, Arg.accessBytes]

theorem exec_vmovdFromGpr (dst : XMM) (src : GPR) (core : Core) (fl : ByteEval.Flags) :
    Op.movdLoad.exec [.xmm dst, .reg src] core fl =
      .ok (core.setXmm dst (BitVec.ofNat 128 ((core.readReg src) &&& 0xffffffff).toNat), fl) := by
  simp [Op.exec, Op.run, Op.movdLoad, desc, Table.movdDesc, Table.vecMovdToXmmSem,
    Table.xmmSlot, Table.rmSlot, readVecSlots, writeVecSlots, Arg.loadVec, Arg.storeVec,
    RegVal.asVec, Core.readReg, Core.setXmm,
    Except.mapError, bind, Except.bind, pure, Except.pure, flags_merge_unchanged]

theorem vmovdFromGpr_foot (dst : XMM) (src : GPR) (core : Core) :
    Op.reads Op.movdLoad [.xmm dst, .reg src] core = [] ∧
      Op.writes Op.movdLoad [.xmm dst, .reg src] core = [] := by
  simp [Op.reads, Op.writes, Op.pops, Op.pushes, Op.movdLoad, desc, Table.movdDesc,
    Table.xmmSlot, Table.rmSlot, slotReads, slotWrites, Arg.accessBytes]

theorem exec_vmovdToGpr (dst : GPR) (src : XMM) (core : Core) (fl : ByteEval.Flags) :
    Op.movdStore.exec [.reg dst, .xmm src] core fl =
      .ok (core.setReg dst (Width.w32.truncate (UInt64.ofNat (Table.vecLane32 (core.readXmm src) 0).toNat)), fl) := by
  simp [Op.exec, Op.run, Op.movdStore, desc, Table.movdDesc, Table.vecMovdFromXmmSem,
    Table.xmmSlot, Table.rmSlot, readVecSlots, writeVecSlots, Arg.loadVec, Arg.storeVec,
    Core.writeReg, RegVal.asWord, Core.readXmm, Core.setReg,
    Except.mapError, bind, Except.bind, pure, Except.pure, flags_merge_unchanged]

theorem vmovdToGpr_foot (dst : GPR) (src : XMM) (core : Core) :
    Op.reads Op.movdStore [.reg dst, .xmm src] core = [] ∧
      Op.writes Op.movdStore [.reg dst, .xmm src] core = [] := by
  simp [Op.reads, Op.writes, Op.pops, Op.pushes, Op.movdStore, desc, Table.movdDesc,
    Table.xmmSlot, Table.rmSlot, slotReads, slotWrites, Arg.accessBytes]

theorem exec_vmovqFromGpr (dst : XMM) (src : GPR) (core : Core) (fl : ByteEval.Flags) :
    Op.movqLoad.exec [.xmm dst, .reg src] core fl =
      .ok (core.setXmm dst (Vec128.ofWords (core.readReg src) 0), fl) := by
  simp [Op.exec, Op.run, Op.movqLoad, desc, Table.movqDesc, Table.vecMovqToXmmSem,
    Table.xmmSlot, Table.rmSlot, readVecSlots, writeVecSlots, Arg.loadVec, Arg.storeVec,
    RegVal.asVec, Core.readReg, Core.setXmm,
    Except.mapError, bind, Except.bind, pure, Except.pure, flags_merge_unchanged]

theorem vmovqFromGpr_foot (dst : XMM) (src : GPR) (core : Core) :
    Op.reads Op.movqLoad [.xmm dst, .reg src] core = [] ∧
      Op.writes Op.movqLoad [.xmm dst, .reg src] core = [] := by
  simp [Op.reads, Op.writes, Op.pops, Op.pushes, Op.movqLoad, desc, Table.movqDesc,
    Table.xmmSlot, Table.rmSlot, slotReads, slotWrites, Arg.accessBytes]

theorem exec_vmovqToGpr (dst : GPR) (src : XMM) (core : Core) (fl : ByteEval.Flags) :
    Op.movqStore.exec [.reg dst, .xmm src] core fl =
      .ok (core.setReg dst (core.readXmm src).lo, fl) := by
  simp [Op.exec, Op.run, Op.movqStore, desc, Table.movqDesc, Table.vecMovqFromXmmSem,
    Table.xmmSlot, Table.rmSlot, readVecSlots, writeVecSlots, Arg.loadVec, Arg.storeVec,
    Core.writeReg, RegVal.asWord, Core.readXmm, Core.setReg,
    Except.mapError, bind, Except.bind, pure, Except.pure, flags_merge_unchanged]

theorem vmovqToGpr_foot (dst : GPR) (src : XMM) (core : Core) :
    Op.reads Op.movqStore [.reg dst, .xmm src] core = [] ∧
      Op.writes Op.movqStore [.reg dst, .xmm src] core = [] := by
  simp [Op.reads, Op.writes, Op.pops, Op.pushes, Op.movqStore, desc, Table.movqDesc,
    Table.xmmSlot, Table.rmSlot, slotReads, slotWrites, Arg.accessBytes]

theorem exec_vpmovmskb (dst : GPR) (src : XMM) (core : Core) (fl : ByteEval.Flags) :
    Op.pmovmskbRM.exec [.reg dst, .xmm src] core fl =
      .ok (core.setReg dst (Width.w32.truncate (Table.vecMovMask8 (core.readXmm src))), fl) := by
  simp [Op.exec, Op.run, Op.pmovmskbRM, desc, Table.pmovmskbDesc, Table.vecMovMask8Sem,
    Table.xmmSlot, Table.regSlot, readVecSlots, writeVecSlots, Arg.loadVec, Arg.storeVec,
    Core.writeReg, RegVal.asWord, Core.readXmm, Core.setReg,
    Except.mapError, bind, Except.bind, pure, Except.pure, flags_merge_unchanged]

theorem vpmovmskb_foot (dst : GPR) (src : XMM) (core : Core) :
    Op.reads Op.pmovmskbRM [.reg dst, .xmm src] core = [] ∧
      Op.writes Op.pmovmskbRM [.reg dst, .xmm src] core = [] := by
  simp [Op.reads, Op.writes, Op.pops, Op.pushes, Op.pmovmskbRM, desc, Table.pmovmskbDesc,
    Table.xmmSlot, Table.regSlot, slotReads, slotWrites, Arg.accessBytes]

end VecReg

end IxCC.X86
