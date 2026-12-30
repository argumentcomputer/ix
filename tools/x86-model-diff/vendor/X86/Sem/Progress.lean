-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.Registers
public import X86.State.Mode

/-! Instructions that stop, or finish in several rounds. -/

@[expose] public section
namespace X86.Sem

/-- The delay after STI or a load of SS may last until the next instruction is finished. -/
def unfinishedShadow : Sem InterruptShadow := do
  let start := (← startRegs).interruptShadow
  if start == .none then pure .none else anyOf .none [start]

/-- Save all but RIP and RF, so a later fault restarts with the progress made. -/
def commitProgress : Sem Unit := do
  let r ← regs
  let shadow ← unfinishedShadow
  ask (.persist fun saved =>
    { r with rip := saved.rip, interruptShadow := shadow, systemFlags.rf := saved.systemFlags.rf })

/-- Point the working registers at the same instruction again. -/
def restart : Sem Unit := do
  let start ← startRegs
  let shadow ← unfinishedShadow
  modifyRegs fun r => { r with rip := start.rip, interruptShadow := shadow }

def halt : Sem Unit := do
  commit
  stop .halted

def wait (masked : Bool) : Sem Unit := do
  commit
  stop (.waiting masked)

/-- `m` is skipped if a debug trap is due, and may be skipped if one is perhaps due. When
stepping, `stopsStepped` decides. -/
def unlessTrapped (stopsStepped : Sem Bool) (m : Sem Unit) : Sem Unit := do
  let r ← regs
  let untouched := if r.stepsInstructions then stopsStepped else pure true
  when (!r.trapDue) do when (← if r.trapPending then anyBool else untouched) m

def setResumeFlag : Sem Unit := setSystemFlags fun f => { f with rf := true }

abbrev clearResumeFlag : Sem Unit := setSystemFlags fun f => { f with rf := false }

/-- Set RF, also for a fault or exit that follows. -/
abbrev persistResumeFlag : Sem Unit :=
  persist fun r => { r with systemFlags.rf := true }

/-- Stop an instruction that is partly done, to run it again. RF is set (SDM 3B 20.3.1.1, APM 2
3.1.6), or on AMD may stay clear. -/
def suspendInstruction : Sem Unit := do
  when ((← startRegs).systemFlags.rf || !(← shows .suspendKeepsRf)) setResumeFlag
  restart

end X86.Sem
