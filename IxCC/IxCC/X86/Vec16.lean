import IxCC.X86.Table.Exec
import IxCC.X86.Table.Safe
import IxCC.X86.Table.Index
import IxCC.X86.StreamEffects
import IxCC.X86.Constructors

/-!
# Scratch-XMM 16-byte SSE2 operations (`X86.Vec16`)

Shared syntax, memory semantics, certified SSE2 row emission, and row-level
execution/footprint lemmas for 16-byte scratch-register (`xmm0`/`xmm1`) memory
operations:
- `zero16`:  `pxor xmm0, xmm0; movdqu [dst], xmm0`
- `copy16`:  `movdqu xmm0, [src1]; movdqu [dst], xmm0`
- `xor16`:   `movdqu xmm0, [src1]; movdqu xmm1, [src2]; pxor xmm0, xmm1; movdqu [dst], xmm0`
- `and16`:   `movdqu xmm0, [src1]; movdqu xmm1, [src2]; pand xmm0, xmm1; movdqu [dst], xmm0`
- `or16`:    `movdqu xmm0, [src1]; movdqu xmm1, [src2]; por  xmm0, xmm1; movdqu [dst], xmm0`
- `add8x16`: `movdqu xmm0, [src1]; movdqu xmm1, [src2]; paddb xmm0, xmm1; movdqu [dst], xmm0`
- `add32x4`: `movdqu xmm0, [src1]; movdqu xmm1, [src2]; paddd xmm0, xmm1; movdqu [dst], xmm0`

All reads precede the single unaligned 16-byte store (`movdqu`), so the
semantics is exact even under arbitrary aliasing between `dst`, `src1`, and
`src2`. Only caller-saved scratch registers `xmm0` and `xmm1` are touched;
all 16 GPRs and all flags are preserved. -/

namespace IxCC.X86

inductive Vec16Op where
  | zero16
  | copy16
  | xor16
  | and16
  | or16
  | add8x16
  | add32x4
  deriving DecidableEq, Repr, Inhabited

namespace Vec16Op

def text : Vec16Op → String
  | .zero16 => "zero16"
  | .copy16 => "copy16"
  | .xor16 => "xor16"
  | .and16 => "and16"
  | .or16 => "or16"
  | .add8x16 => "add8x16"
  | .add32x4 => "add32x4"

def applyBin : Vec16Op → Vec128 → Vec128 → Vec128
  | .xor16, a, b => a ^^^ b
  | .and16, a, b => a &&& b
  | .or16, a, b => a ||| b
  | .add8x16, a, b => Table.vecAdd8 a b
  | .add32x4, a, b => Table.vecAdd32 a b
  | _, a, _ => a

def binRow : Vec16Op → Op
  | .xor16 => Op.pxorRR
  | .and16 => Op.pandRR
  | .or16 => Op.porRR
  | .add8x16 => Op.paddbRR
  | .add32x4 => Op.padddRR
  | _ => Op.pxorRR

/-- Memory semantics of a 16-byte scratch-XMM operation: all 16-byte reads
happen before the 16-byte write. Returns `none` on missing operand or denied
memory access. -/
def eval (op : Vec16Op) (mem : Memory) (dst : Word) (src1 src2 : Option Word) : Option Memory :=
  match op with
  | .zero16 =>
      match src1, src2 with
      | none, none =>
          match mem.write128? dst 0 with
          | .ok m' => some m'
          | .error _ => none
      | _, _ => none
  | .copy16 =>
      match src1, src2 with
      | some s1, none =>
          match mem.read128? s1 with
          | .ok v =>
              match mem.write128? dst v with
              | .ok m' => some m'
              | .error _ => none
          | .error _ => none
      | _, _ => none
  | .xor16 | .and16 | .or16 | .add8x16 | .add32x4 =>
      match src1, src2 with
      | some s1, some s2 =>
          match mem.read128? s1, mem.read128? s2 with
          | .ok v1, .ok v2 =>
              match mem.write128? dst (op.applyBin v1 v2) with
              | .ok m' => some m'
              | .error _ => none
          | _, _ => none
      | _, _ => none

/-- Emit the 2 or 4 certified baseline SSE2 `(Op, List Arg)` rows for `op`.
Addresses are normalized so every emitted memory operand satisfies `MemAddr.valid`. -/
def emitRows (op : Vec16Op) (dst : MemAddr) (src1 src2 : Option MemAddr) : Option (List (Op × List Arg)) :=
  match op with
  | .zero16 =>
      match src1, src2 with
      | none, none =>
          some [(Op.pxorRR, [.xmm .xmm0, .xmm .xmm0]),
                (Op.movdquStore, [.mem dst.normalize, .xmm .xmm0])]
      | _, _ => none
  | .copy16 =>
      match src1, src2 with
      | some s1, none =>
          some [(Op.movdquLoad, [.xmm .xmm0, .mem s1.normalize]),
                (Op.movdquStore, [.mem dst.normalize, .xmm .xmm0])]
      | _, _ => none
  | .xor16 | .and16 | .or16 | .add8x16 | .add32x4 =>
      match src1, src2 with
      | some s1, some s2 =>
          some [(Op.movdquLoad, [.xmm .xmm0, .mem s1.normalize]),
                (Op.movdquLoad, [.xmm .xmm1, .mem s2.normalize]),
                (op.binRow, [.xmm .xmm0, .xmm .xmm1]),
                (Op.movdquStore, [.mem dst.normalize, .xmm .xmm0])]
      | _, _ => none

/-! ## Row execution and footprint lemmas -/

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
