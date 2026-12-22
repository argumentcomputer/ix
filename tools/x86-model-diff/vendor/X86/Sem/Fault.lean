-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.Sem
public import X86.State.Mode

/-! Common faults and checks. Privilege level 0 is the kernel and 3 is user code. -/

@[expose] public section
namespace X86.Sem

abbrev ud {α : Type} : Sem α := raise .invalidOpcode

abbrev udIf (b : Bool) : Sem Unit := raiseIf b .invalidOpcode

abbrev nmIf (disabled : Bool) : Sem Unit := raiseIf disabled .deviceNotAvailable

abbrev alignmentFault {α : Type} : Sem α := raise (.alignmentCheck false)

abbrev gp {α : Type} : Sem α := raise (.generalProtection .zero)

def gpIf (violated : Bool) : Sem Unit := raiseIf violated (.generalProtection .zero)

/-- For values the manuals neither clearly allow nor clearly refuse. -/
def mayGpIf (doubtful : Bool) : Sem Unit := when doubtful (maybe gp)

def requireCpl0 : Sem Unit := do gpIf ((← regs).cpl != ring0)

def requireTsc : Sem Unit := do when (← regs).cr4.tsd requireCpl0

abbrev stuckIf (b : Bool) : Sem Unit := when b (stuck .system)

def stuckUnless (b : Bool) : Sem Unit := stuckIf !b

def udIn8086Mode : Sem Unit := do udIf (← regs).in8086Mode

/-- Under a hypervisor outside the model, user code may fault on privilege before #UD. -/
def mayRequireCpl0 : Sem Unit := do when ((← cpu).has .hypervisor) (maybe requireCpl0)

def udWithoutVm : Sem Unit := do
  mayRequireCpl0
  ud

/-- A hypervisor may pass on the exit of an instruction that it hides. -/
def udUnlessHidden : Sem Unit := do if (← cpu).has .hypervisor then maybe udWithoutVm else ud

/-- Under a hypervisor the real EFER.SVME is set, so a kernel need not fault where SVM is off.
What it does instead is not modelled. -/
def checkHiddenSvm : Sem Unit := do
  let r ← regs
  when ((← cpu).has .hypervisor && r.cpl == ring0 && !r.efer.svme) (maybe (stuck .system))

def orStuck {α : Type} : Option α → Sem α
  | some a => pure a
  | none => stuck .system

def requireCanonical (v : Bits 64) : Sem (Bits 64) := do
  gpIf (!(← cpu).canonical v)
  pure v

/-- Fault if XFD disables one of the state components `needed`. SDM 1 13.14. -/
def checkXfd (needed : Bits 64) : Sem Unit := do
  let disabled := needed &&& (← regs).xfd
  raiseIf (disabled != 0#64) (.xfd disabled)

end X86.Sem
