import IxCC.X86.Vec16

/-!
# Register-resident 128-bit XMM vector operations (`X86.VecReg`)

Shared register-file sidecar (`Xmms`), certified 128-bit vector opcodes,
pure semantics, row emission, and row-level execution/footprint lemmas for
register-resident SSE2/SSSE3 instructions over `xmm0..xmm15`:

- `vload128` / `vstore128` (`movdqu xmm, [m]` / `movdqu [m], xmm`)
- `vmov` (`movdqa dst, src`) and `vzero` (`pxor dst, dst`)
- binary ops (`pxor`, `por`, `pand`, `paddb`, `paddd`, `paddq`, `psubb`,
  `psubd`, `punpckldq`, `punpckhdq`, `pcmpeqb`, `pcmpeqd`, `pshufb`)
- packed 32-bit immediate shifts (`pslld`, `psrld`)
- packed 32-bit shuffle (`pshufd`)
- GPR ↔ XMM transfers (`movd`, `movq`, `pmovmskb`)

Every operation lowers to a single certified `X86.Op` row in `Op.rows` and
leaves all flags unchanged. -/

namespace IxCC.X86

/-! ## XMM register-file sidecar -/

def xmmIndex : XMM → Nat
  | .xmm0 => 0  | .xmm1 => 1  | .xmm2 => 2  | .xmm3 => 3
  | .xmm4 => 4  | .xmm5 => 5  | .xmm6 => 6  | .xmm7 => 7
  | .xmm8 => 8  | .xmm9 => 9  | .xmm10 => 10 | .xmm11 => 11
  | .xmm12 => 12 | .xmm13 => 13 | .xmm14 => 14 | .xmm15 => 15

theorem xmmIndex_lt (r : XMM) : xmmIndex r < 16 := by
  cases r <;> decide

theorem xmmIndex_inj {a b : XMM} (h : xmmIndex a = xmmIndex b) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

/-- Partial 128-bit XMM register state (`none` is unknown / dead across calls). -/
abbrev Xmms := Array (Option Vec128)

namespace Xmms

def empty : Xmms := Array.replicate 16 none

def get (xs : Xmms) (r : XMM) : Option Vec128 := (xs[xmmIndex r]?).join

def set (xs : Xmms) (r : XMM) (v : Option Vec128) : Xmms := xs.set! (xmmIndex r) v

def clear (xs : Xmms) (r : XMM) : Xmms := xs.set r none

theorem size_empty : empty.size = 16 := by simp [empty]

theorem size_set (xs : Xmms) (r : XMM) (v : Option Vec128) :
    (xs.set r v).size = xs.size := by
  simp [set]

theorem size_clear (xs : Xmms) (r : XMM) :
    (xs.clear r).size = xs.size := size_set xs r none

theorem get_empty (r : XMM) : empty.get r = none := by
  simp [empty, get, xmmIndex_lt r]

theorem get_set (xs : Xmms) (hsz : xs.size = 16) (r r' : XMM) (v : Option Vec128) :
    (xs.set r v).get r' = if r' = r then v else xs.get r' := by
  have hr : xmmIndex r < xs.size := hsz ▸ xmmIndex_lt r
  have hr' : xmmIndex r' < xs.size := hsz ▸ xmmIndex_lt r'
  simp only [set, get]
  rw [Array.set!_eq_setIfInBounds]
  by_cases h : r' = r
  · subst h
    have hlt : xmmIndex r' < (xs.setIfInBounds (xmmIndex r') v).size := by simpa using hr'
    rw [Array.getElem?_eq_getElem hlt, Array.getElem_setIfInBounds_self]
    simp
  · have hne : xmmIndex r ≠ xmmIndex r' := fun e => h (xmmIndex_inj e).symm
    have hlt : xmmIndex r' < (xs.setIfInBounds (xmmIndex r) v).size := by simpa using hr'
    rw [Array.getElem?_eq_getElem hlt, Array.getElem?_eq_getElem hr',
      Array.getElem_setIfInBounds_ne (hj := hr') (h := hne)]
    simp [h]

theorem get_clear (xs : Xmms) (hsz : xs.size = 16) (r r' : XMM) :
    (xs.clear r).get r' = if r' = r then none else xs.get r' :=
  get_set xs hsz r r' none

end Xmms

/-! ## Additional certified 128-bit `Op` shorthands -/

namespace Op

def pshufdRMI8 : Op := { mn := .pshufd, w := .w64, form := .RMI8 }
def movdLoad : Op := { mn := .movd, w := .w32, form := .RM }
def movdStore : Op := { mn := .movd, w := .w32, form := .MR }
def movqLoad : Op := { mn := .movq, w := .w64, form := .RM }
def movqStore : Op := { mn := .movq, w := .w64, form := .MR }

end Op

/-! ## Register-resident binary and shift opcodes -/

inductive VecBinOp where
  | pxor | por | pand
  | paddb | paddd | paddq
  | psubb | psubd
  | punpckldq | punpckhdq
  | pcmpeqb | pcmpeqd
  | pshufb
  deriving DecidableEq, Repr, Inhabited

namespace VecBinOp

def text : VecBinOp → String
  | .pxor => "pxor"
  | .por => "por"
  | .pand => "pand"
  | .paddb => "paddb"
  | .paddd => "paddd"
  | .paddq => "paddq"
  | .psubb => "psubb"
  | .psubd => "psubd"
  | .punpckldq => "punpckldq"
  | .punpckhdq => "punpckhdq"
  | .pcmpeqb => "pcmpeqb"
  | .pcmpeqd => "pcmpeqd"
  | .pshufb => "pshufb"

def apply : VecBinOp → Vec128 → Vec128 → Vec128
  | .pxor, a, b => a ^^^ b
  | .por, a, b => a ||| b
  | .pand, a, b => a &&& b
  | .paddb, a, b => Table.vecAdd8 a b
  | .paddd, a, b => Table.vecAdd32 a b
  | .paddq, a, b => Table.vecAdd64 a b
  | .psubb, a, b => Table.vecSub8 a b
  | .psubd, a, b => Table.vecSub32 a b
  | .punpckldq, a, b => Table.vecUnpackLo32 a b
  | .punpckhdq, a, b => Table.vecUnpackHi32 a b
  | .pcmpeqb, a, b => Table.vecEq8 a b
  | .pcmpeqd, a, b => Table.vecEq32 a b
  | .pshufb, a, b => Table.vecShufB a b

def row : VecBinOp → Op
  | .pxor => Op.pxorRR
  | .por => Op.porRR
  | .pand => Op.pandRR
  | .paddb => Op.paddbRR
  | .paddd => Op.padddRR
  | .paddq => Op.paddqRR
  | .psubb => Op.psubbRR
  | .psubd => Op.psubdRR
  | .punpckldq => Op.punpckldqRR
  | .punpckhdq => Op.punpckhdqRR
  | .pcmpeqb => Op.pcmpeqbRR
  | .pcmpeqd => Op.pcmpeqdRR
  | .pshufb => Op.pshufbRR

end VecBinOp

inductive VecShiftOp where
  | pslld | psrld
  deriving DecidableEq, Repr, Inhabited

namespace VecShiftOp

def text : VecShiftOp → String
  | .pslld => "pslld"
  | .psrld => "psrld"

def apply : VecShiftOp → Vec128 → UInt8 → Vec128
  | .pslld, a, imm => Table.vecShl32 a (signExtend8 imm)
  | .psrld, a, imm => Table.vecShr32 a (signExtend8 imm)

def row : VecShiftOp → Op
  | .pslld => Op.pslldMI8
  | .psrld => Op.psrldMI8

end VecShiftOp

/-! ## Row execution and footprint lemmas -/

namespace VecReg

private theorem flags_merge_unchanged (fl : ByteEval.Flags) :
    ByteEval.Flags.merge (fun _ => .unchanged) fl {} = fl := by
  cases fl; rfl

theorem signExtend8_toUInt8 (b : UInt8) : (signExtend8 b).toUInt8 = b := by
  apply UInt8.eq_of_toBitVec_eq
  unfold signExtend8
  split <;> simp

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
