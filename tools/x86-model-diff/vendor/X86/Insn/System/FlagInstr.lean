-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.System.Virtual8086
public import X86.Sem.Progress

/-! Flag control. Privilege guards some of the flags. -/

@[expose] public section
namespace X86.Insn
open Sem

/-- Only privileged enough code can change these. -/
def keepGuardedFlags (r : Regs) (popped : SystemFlags) : SystemFlags :=
  let guarded := if r.cpl == ring0 then popped else r.systemFlags
  { popped with
    vm := r.systemFlags.vm, iopl := guarded.iopl, vif := guarded.vif, vip := guarded.vip
    ie := if r.ioPrivileged then popped.ie else r.systemFlags.ie }

/-- Load the low `size` bits of RFLAGS. -/
def restoreFlags (size : Size) (popped : Bits 64) : Sem Unit := do
  let r ← regs
  setRflags (r.rflags.splice 0 (Bits.zext size.bits popped))
  setSystemFlags (keepGuardedFlags r)

/-- POPF, and IRET in the 8086 modes, ignore the popped VIF and VIP. -/
def popFlags (keepsTf : Choice) (size : Size) (popped : Bits 64) : Sem Unit := do
  let old := (← regs).systemFlags
  restoreFlags size popped
  setSystemFlags fun f => { f with vif := old.vif, vip := old.vip }
  restoreVirtualFlag keepsTf (.ofBits popped)

def delayAfterSti : Sem Unit := do
  let r ← regs
  let unblocked := !r.nmiBlocked && r.virt.gif && !r.cr4.fred && !r.virt.inGuest
  let passed ← if ← showsIf .nmiAfterSti unblocked then do pure (← ask .readApic).nmiPending
    else pure false
  when (!passed) (modifyRegs fun s => { s with interruptShadow := .sti })

def setInterruptFlag (on : Bool) : Sem Unit := do
  let r ← regs
  if r.ioPrivileged then do
    setSystemFlags fun f => { f with ie := on }
    when (on && !r.systemFlags.ie) delayAfterSti
  else do
    gpIf (!r.virtualInterrupts)
    setVirtualFlag on

def FlagInstr.run : FlagInstr → Sem Unit
  | .clc => setFlag .cf false
  | .stc => setFlag .cf true
  | .cmc => setFlags fun f => { f with cf := !f.cf }
  | .cld => setFlags fun f => { f with df := false }
  | .std => setFlags fun f => { f with df := true }
  | .cli => setInterruptFlag false
  | .sti => setInterruptFlag true
  | .lahf => do writeReg (.high .ah) (Bits.zext 8 (← regs).rflags)
  | .sahf => do
    let loaded := Flags.ofBits (Bits.zext 64 (← readReg (.high .ah)))
    setFlags fun f => { loaded with of := f.of, df := f.df }
  | .salc => do writeGpr .b8 .rax (-Bits.ofBool 8 (← regs).flags.cf)
  | .pushf size => do
    checkFlagAccess size.size
    pushValue (Bits.zext size.bits (← regs).pushfImage)
  | .popf size => do
    beforeFault (checkFlagAccess size.size)
      (whenQuirk .refusedPopfReads (void (stackWord size.size 0)))
    popFlags .vifPopfKeepsTf size.size (Bits.zext 64 (← popValue size.bits))
    clearResumeFlag

end X86.Insn
