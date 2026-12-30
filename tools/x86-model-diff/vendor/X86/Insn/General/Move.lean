-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.ReadWrite
public import X86.Sem.Fault
public import X86.Arith.Scalar

/-! Data transfer. -/

@[expose] public section
namespace X86.Insn
open Sem

variable {size : Size}

def CfcmovOperands.taken : CfcmovOperands size → Sem Unit
  | .toReg dst src | .select dst _ src => do writeGprZx dst (← src.read)
  | .toMem dst src => do writeMem size dst (← readGpr size src)

def CfcmovOperands.skipped : CfcmovOperands size → Sem Unit
  | .toReg dst _ => setGpr dst 0#64
  | .toMem _ _ => pure ()
  | .select dst other _ => do writeGprZx dst (← readGpr size other)

/-- The linear address must be aligned. SDM 2 MOVDIR64B names the offset, which may fault too. -/
def requireLine (a : Address) : Sem Unit := do
  requireAligned a 64
  whenShownIf .movdir64bOffsetAligned ((← effectiveAddress a).toNat % 64 != 0) (misalignedGp a 64)

def EnqcmdOp.require : EnqcmdOp → Sem Unit
  | .enqcmd => do gpIf (!(← regs).pasidValid)
  | .enqcmds => requireCpl0

def EnqcmdOp.reserved (command : Bits 512) : EnqcmdOp → Nat
  | .enqcmd => command.field 0 32
  | .enqcmds => command.field 20 11

def EnqcmdOp.run (op : EnqcmdOp) (dst src : Address) : Sem Unit := do
  op.require
  let command : Sem Unit := do gpIf (op.reserved (← readWide .bytewise 512 src) != 0)
  let destination : Sem Unit := do
    requireAligned dst 64
    void (locateMem dst 64 .write)
  whenShown .enqcmdTargetFirst destination
  command
  destination
  setOnlyFlag .zf true

def Move.run : Move → Sem Unit
  | .mov _ p => do p.left.write (← p.readRight)
  | .extend sign size dst _ src => do
    writeGpr size.size dst (sign.extend size.bits (← src.read))
  | .cwd size => do  -- CWD CDQ CQO
    writeGpr size.size .rdx (Bits.sshiftRight (← readGpr size.size .rax) size.bits)
  | .movrs size dst src => do writeReg dst (← readMem size src)
  | .movbeLoad size dst src => do writeGpr size.size dst (reverseLanes 8 (← src.read))
  | .movbeStore size dst src => do
    writeMem size.size dst (reverseLanes 8 (← readGpr size.size src))
  | .bswap .b16 dst => do writeGpr .b16 dst ((← undefinedResult .bswap16 16) [(← gpr dst).toNat])
  | .bswap size dst => do writeGpr size.size dst (reverseLanes 8 (← readGpr size.size dst))
  | .xlat seg addressSize => do
    let index := Bits.zext 64 (← readGpr .b8 .rax)
    writeGpr .b8 .rax (← readMem .b8 ⟨seg, .regs (some .rbx) none, index, addressSize⟩)
  | .lea size dst src => do
    writeGpr size.size dst (Bits.zext size.bits (← effectiveAddress src))
  | .cmovcc cond size dst src => do
    let taken := cond.holds (← regs).flags
    let skip ← if taken then pure false else shows .cmovSkipsLoad
    let old ← readGpr size.size dst.left
    let new ← if skip then pure old else src.read
    dst.write size.size (if taken then new else old)
  | .cfcmovcc cond _ move => do if cond.holds (← regs).flags then move.taken else move.skipped
  | .movnti size dst src => do
    let loc ← locateMem dst size.bytes .write
    storeAs .nonTemporal .nonTemporal loc (← readGpr size.size src)
  | .movdiri size dst src => do
    let loc ← locateMem dst size.bytes .write
    storeAs .direct .nonTemporal loc (← readGpr size.size src)
  | .movdir64b base src => do
    let dst := Address.inReg .es base src.addressSize
    whenShown .movdir64bAlignmentFirst (requireLine dst)
    let line ← readWide .ordinary 512 src
    requireLine dst
    storeAs .direct .nonTemporal (← locateMem dst 64 .write) line
  | .enqcmd op dst src => op.run (.inReg .es dst src.addressSize) src
  | .nop => pure ()
  | .ud2 => ud

end X86.Insn
