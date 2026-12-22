-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.ApicRules
public import X86.Sem.Sem

/-! Reading and writing registers, flags and the interrupt controller. -/

@[expose] public section
namespace X86.Sem

def gpr (g : Gpr) : Sem (Bits 64) := do return (← regs).gpr.get g

def setGpr (g : Gpr) (v : Bits 64) : Sem Unit := modifyRegs fun r => { r with gpr := r.gpr.set g v }

def setFlags (f : Flags → Flags) : Sem Unit := modifyRegs fun r => { r with flags := f r.flags }

def setFlag (flag : Flag) (b : Bool) : Sem Unit := setFlags fun f => f.set b flag

/-- Give `flags` any values, or the processor's own function of the old flags, the width and the
operands. -/
def undefine (u : ChipResult) {n : Nat} (operands : List (Bits n)) (flags : List Flag) :
    Sem Unit := do
  if ← shows (.free u) then Sem.forM (fun flag => do setFlag flag (← anyBool)) flags else do
    let inputs := (← startRegs).flags.toBits.toNat :: n :: operands.map Bits.toNat
    let own := Flags.ofBits ((← cpu).result u 64 inputs)
    Sem.forM (fun flag => setFlag flag (own.get flag)) flags

def setOnlyFlag (flag : Flag) (b : Bool) : Sem Unit := setFlags (Flags.only flag b)

def forgetUpperHalf (g : Gpr) : Sem Unit := do setGpr g ((← gpr g).splice 32 (← anyBits 32))

def usuallyKeepUpperHalves (d : Choice) : Sem Unit := do
  whenShown d (Sem.forM forgetUpperHalf [.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi])

def setSystemFlags (f : SystemFlags → SystemFlags) : Sem Unit :=
  modifyRegs fun r => { r with systemFlags := f r.systemFlags }

def setRflags (v : Bits 64) : Sem Unit :=
  modifyRegs fun r => { r with flags := .ofBits v, systemFlags := .ofBits v }

def setUintr (f : Uintr → Uintr) : Sem Unit := modifyRegs fun r => { r with uintr := f r.uintr }

def writeApic (f : Apic → Apic) : Sem Unit := ask (.writeApic f)

def writeEoi : Sem Unit := do
  let a ← ask .readApic
  writeApic Apic.eoi
  let level := a.isr.highest.filter fun vector => a.tmr.bit vector.toNat
  when (!a.suppressEoiBroadcast) (Sem.forM (fun vector => askPlatform (.eoi vector)) level.toList)

def setMonitored (line : Loc) : Sem Unit := modifyRegs fun r => { r with monitored := line }

/-- Write the task priority. The write races with an offered interrupt that it newly masks. -/
def setTpr (v : Bits 8) : Sem Unit := do
  let old := (← regs).cr8
  modifyRegs fun r => { r with cr8 := priorityClass v }
  writeApic fun a =>
    let offered := a.deliverable.map priorityClass
    let raced := (a.raced || offered.any (Bits.ult old)) &&
      offered.all fun x => Bits.ule x (priorityClass v)
    { a with
      subPriority := v.slice 0 4, priorityRaced := raced, priorityReset := false
      priorityMoved := false }

end X86.Sem
