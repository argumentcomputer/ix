-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.System.KernelEntry

/-! Far transfers, software interrupts and system calls. -/

@[expose] public section
namespace X86.Insn
open Sem

def FarInstr.run : FarInstr → Sem Unit
  | .jmpFar _ target => target.follow farJump
  | .callFar size target => target.follow (farCall size.size)
  | .retFar size popBytes => farReturn size.size popBytes
  | .int vector => execInt (.software .interrupt vector)
  | .int3 => softwareInterrupt .int3
  | .int1 => softwareInterrupt .int1
  | .into => do when (← regs).flags.of (softwareInterrupt .into)
  | .bound size index bounds => do
    let x ← readGpr size.size index
    let lower := do
      let low ← readMem size.size bounds
      whenQuirk .lowerBoundFirst (raiseIf (Bits.slt x low) .boundRange)
      pure low
    let upper := do
      raiseIf (Bits.slt (← readMem size.size (bounds.plus size.size.bytes)) x) .boundRange
    raiseIf (Bits.slt x (← inTurn .partOrderFree lower upper).1) .boundRange
  | .iret size => execIret size.size
  | .syscall => execSyscall
  | .sysenter => execSysenter

end X86.Insn
