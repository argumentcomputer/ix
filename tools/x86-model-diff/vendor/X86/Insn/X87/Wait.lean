-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.Breakpoint

/-! Reporting a pending x87 exception. -/

@[expose] public section
namespace X86.Insn
open Sem

/-- End the delay after STI or a load of SS. A trap that it held back may be taken. -/
def endDelayForX87 : Sem Unit := do
  let start ← startRegs
  persist fun r => { r with interruptShadow := .none }
  whenShownIf .errorSignalFree (start.systemFlags.tf && start.interruptShadow == .movSs)
    (raise (.debug .singleStep))
  memoryBreakpoint

/-- Wait before this instruction for an interrupt or an outside signal. -/
def ferrFreeze : Sem Unit := do
  endDelayForX87
  stop (.waiting false)

def raiseX87Error : Sem Unit := do
  whenShownIf .x87ErrorEndsDelay ((← startRegs).interruptShadow != .none) do
    endDelayForX87
    lift (.exit .resume)
  raise .x87Error

/-- Report an x87 exception that an earlier instruction left pending. Without CR0.NE a signal from
outside decides whether it is ignored. SDM 1 8.7.2, APM 1 6.8.6.3. -/
def x87Wait : Sem Unit := do
  let r ← regs
  when r.x87.pending (if r.cr0.ne then raiseX87Error else maybe ferrFreeze)

end X86.Insn
