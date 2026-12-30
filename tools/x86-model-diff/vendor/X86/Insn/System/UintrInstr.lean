-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.ApicMsr
public import X86.Syntax.System
public import X86.Insn.General.SegmentInstr

/-! Masking, sending and returning from user interrupts. SDM 3A 9.6 to 9.8. -/

@[expose] public section
namespace X86.Insn
open Sem

/-- A mismatch may be reported as a near return (Intel erratum SPR58). -/
def popShadowReturn (rip : Bits 64) : Sem Unit := do
  when ((← loadShadow 64 (← regs).ssp) != rip) do
    raise (.controlProtection (← anyOf .farReturn [.nearReturn]))
  addSsp 8#64

/-- The flags that belong to the kernel are kept. With `uiretUif`, user interrupts stay masked if
bit 1 is clear. -/
def loadUserFlags (v : Bits 64) : Sem Unit := do
  let g := SystemFlags.ofBits v
  let enabled := v.bit 1 || !(← cpu).has .uiretUif
  setFlags fun _ => .ofBits v
  setSystemFlags fun f => { f with tf := g.tf, nt := g.nt, rf := g.rf, ac := g.ac, id := g.id }
  setUintr fun u => { u with uif := enabled }

def execUiret : Sem Unit := do
  let (rip, rflags, rsp) ← par (stackWord .b64 0) (par (stackWord .b64 8) (stackWord .b64 16))
  jump rip
  when (← regs).shadowActive (popShadowReturn rip)
  loadUserFlags rflags
  setGpr .rsp rsp

/-- A receiver's descriptor. Bit 0 says that a notification is on its way and bit 1 suppresses
them. The upper half is the set of posted vectors. SDM 3A Table 9-1. -/
abbrev Upid := Bits 128

def Upid.valid (d : Upid) : Bool := d.slice 2 14 == 0#14 && d.slice 24 8 == 0#8

def Upid.wantsNotification (d : Upid) : Bool := d.slice 0 2 == 0#2

def Upid.notificationVector (d : Upid) : Bits 8 := d.slice 16 8

/-- An invalid descriptor is left as it is. -/
def Upid.post (d : Upid) (vector : Nat) : Upid :=
  if d.valid then d ||| Bits.ofFlags 128 [(0, d.wantsNotification), (64 + vector, true)] else d

/-- In xAPIC mode an ID has 8 bits, and FFH is a broadcast. SDM 2 SENDUIPI, 3A 13.6.2.1. -/
def Upid.destination (d : Upid) (x2Mode : Bool) : Bits 32 :=
  if x2Mode then d.slice 32 32
  else if d.slice 40 8 == 0xFF#8 then Bits.allOnes 32 else Bits.zext 32 (d.slice 40 8)

/-- The notification is a command to the interrupt controller. -/
def Upid.notify (d : Upid) : Sem Unit := do
  let a ← ask .readApic
  ApicMsr.icr.write (d.destination a.x2Mode ++ Bits.zext 32 d.notificationVector)

/-- Below level 3, the AC flag may let these accesses reach user pages. SDM 3A 4.2. -/
def locateForSend (la : Bits 64) (kind : AccessKind) : Sem Loc := do
  let r ← regs
  let explicit := if r.systemFlags.ac && !r.inUserMode then [Privilege.supervisor true] else []
  locateLinear r la 16 ⟨kind, ← anyOf .implicit explicit, .b64⟩ gp

/-- An entry of the target table. SDM 3A 9.8. -/
abbrev Uitte := Bits 128

/-- The valid bit is set, reserved bits are clear and the descriptor is aligned. -/
def Uitte.valid (e : Uitte) : Bool := e.slice 0 8 == 1#8 && e.slice 14 56 == 0#56

def Uitte.vector (e : Uitte) : Nat := e.field 8 6

def Uitte.upidAddress (e : Uitte) : Bits 64 := e.lane 64 1

def execSenduipi (notify : Upid → Sem Unit) (index : Bits 64) : Sem Unit := do
  let u := (← regs).uintr
  udIf (!u.maySend)
  gpIf (Bits.ult (Bits.zext 64 u.uittSize) index)
  let loc ← locateForSend ((u.uittAddr &&& ~~~15#64) + (index <<< 4)) .read
  let entry ← loadAs .bytewise 128 loc
  gpIf (!Uitte.valid entry)
  let receiver ← locateForSend (Uitte.upidAddress entry) .write
  let old ← implicitRmw receiver (Upid.post · (Uitte.vector entry))
  gpIf (!Upid.valid old)
  when (Upid.wantsNotification old) (notify old)

def UintrInstr.run (i : UintrInstr) : Sem Unit := do
  let r ← regs
  udIf (!r.cr4.uintr)
  match i with
  | .clui => setUintr fun u => { u with uif := false }
  | .stui => setUintr fun u => { u with uif := true }
  | .testui => setOnlyFlag .cf r.uintr.uif
  | .uiret => execUiret
  | .senduipi index => execSenduipi Upid.notify (r.gpr.get index)

end X86.Insn
