-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.System.FarTransfer

/-! ERETS and ERETU return from an event delivered with FRED. Neither serializes. SDM 3A 8.4,
2A ERETS and ERETU. -/

@[expose] public section
namespace X86.Insn
open Sem

/-- `cs` and `ss` carry more bits above the selectors. -/
structure EventFrame where
  (rip cs rflags rsp ss : Bits 64)

namespace EventFrame

def level (f : EventFrame) : StackLevel := f.cs.slice 16 2
def awaitsEndbranch (f : EventFrame) : Bool := f.cs.bit 18
def followsSti (f : EventFrame) : Bool := f.ss.bit 16
def endsCall (f : EventFrame) : Bool := f.ss.bit 17
def endsNmi (f : EventFrame) : Bool := f.ss.bit 18

/-- Word `i` above the error code. -/
def word (i : Nat) (valid : Bits 64 → Bool) : Sem (Bits 64) := do
  let x ← stackWord .b64 (8 * i)
  gpIf (!valid x)
  pure x

def validFlags (x : Bits 64) : Bool :=
  (Flags.ofBits x).toBits ||| { SystemFlags.ofBits x with vm := false }.toBits == x

/-- Each word may be checked before the others are read. -/
def read (rip cs rflags ss : Bits 64 → Bool) : Sem EventFrame := do
  stuckUnless (← quirk .fredDocumented)
  let flags := word 3 fun x => validFlags x && rflags x
  let stack := par (word 4 fun _ => true) (word 5 fun x => x.slice 19 13 == 0#13 && ss x)
  let ((rip, cs), rflags, rsp, ss) ← par (par (word 1 rip) (word 2 cs)) (par flags stack)
  pure ⟨rip, cs, rflags, rsp, ss⟩

/-- The single-step trap of a system call or INT n comes after the return. -/
def finish (f : EventFrame) : Sem Unit := do
  setRflags f.rflags
  modifyRegs fun r => { r with nmiBlocked := r.nmiBlocked && !f.endsNmi }
  when (f.endsCall && (← regs).systemFlags.tf) singleStepTrap

end EventFrame

/-- A return to a lower level must leave this level's shadow stack empty. -/
def resumeShadow (f : EventFrame) : Sem Unit := do
  let r ← regs
  let level := r.fred.config.level
  raiseIf (r.ssp.toNat % 8 != 0) (.controlProtection .farReturn)
  let ssp ← popShadowFrame r (f.cs.slice 16 48)
  gpIf (!(← cpu).canonical ssp)
  raiseIf (Bits.ult f.level level && r.fredSsp level != r.ssp + 24#64)
    (.controlProtection .farReturn)
  setSsp ssp

def execErets : Sem Unit := do
  let r ← startRegs
  let f ← EventFrame.read (Segmentation.canonical r)
    (fun x => x >>> 19 == 0#64 && x.slice 0 16 == r.cs.selector.toBits) (fun _ => true)
    (fun x => x.slice 0 16 == r.ss.selector.toBits)
  jump f.rip
  when r.shadowActive (resumeShadow f)
  setGpr .rsp f.rsp
  when (Bits.ult f.level r.fred.config.level) (modifyRegs (setFred (·.atLevel f.level)))
  when f.awaitsEndbranch waitUnlessSuppressed
  when (f.followsSti && (SystemFlags.ofBits f.rflags).ie && r.interruptShadow != .sti)
    (modifyRegs fun s => { s with interruptShadow := .sti })
  f.finish

/-- The selectors SYSRET would load need no descriptors. -/
def loadUserSegments (cs ss : Selector) : Sem Unit := do
  let r ← regs
  let usual := fun (s : Selector) k => s.toBits == (r.star.user.plus k).toBits
  if usual ss 1#13 && (usual cs 0#13 || usual cs 2#13) then do
    setCode (if usual cs 0#13 then .flatCode32 cs ring3 else .flatCode64 cs ring3) ring3
    setSegment .ss (.flatData ss ring3)
  else do
    modifyRegs fun s => { s with cpl := ring3 }
    let (code, stack) ← parLocking (returnCode cs) (loadStack ss)
    setCode code ring3
    setSegment .ss stack

def execEretu : Sem Unit := do
  let old ← regs
  gpIf (old.fred.config.level != 0#2)
  let f ← EventFrame.read (fun _ => true) (fun x => x >>> 16 == 0#64 && x.slice 0 2 == ring3)
    (fun x => (SystemFlags.ofBits x).iopl == ring0) (fun x => x.slice 0 2 == ring3)
  loadUserSegments (.ofBits (f.cs.slice 0 16)) (.ofBits (f.ss.slice 0 16))
  let r ← regs
  jump (r.addressWidth.wrap f.rip)
  when r.shadowActive (setSsp (r.cet.plSsp.get ring3))
  gpIf (← regs).sspTooHigh
  raiseIf (old.shadowActive && old.ssp != old.fredSsp 0#2) (.controlProtection .farReturn)
  setGpr .rsp (r.addressWidth.wrap f.rsp)
  swapGs
  f.finish

end X86.Insn
