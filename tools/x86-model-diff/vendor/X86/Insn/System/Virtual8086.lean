-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.System.FarTransfer

/-! Virtual-8086 mode runs real-mode code at level 3. Without I/O privilege, instructions that use
the interrupt flag fault, or with CR4.VME use a virtual flag. SDM 3B 23.2 and 23.3, APM 2 8.10. -/

@[expose] public section
namespace X86
open Sem

/-- A map of 256 bits ends where the port map starts. A clear bit keeps INT n in this mode.
The offset wraps at 4 GB. -/
def Tss.redirects (task : Tss) (vector : Bits 8) : Sem Bool := do
  let ports ← task.table.ioMapBase
  let offset := Bits.ofNat 32 (ports.toNat + vector.toNat / 8) - 32#32
  let byte ← task.table.read 8 offset.toNat (.generalProtection .zero)
  pure (!byte.bit (vector.toNat % 8))

namespace Insn

def checkFlagAccess (size : Size) : Sem Unit := do
  let r ← regs
  gpIf (r.ioplSensitive && !(r.cr4.vme && size == .b16))

def setVirtualFlag (on : Bool) : Sem Unit := do
  gpIf (on && (← regs).systemFlags.vip)
  setSystemFlags fun f => { f with vif := on }

def restoreVirtualFlag (keepsTf : Choice) (popped : SystemFlags) : Sem Unit := do
  when (← regs).ioplSensitive do
    gpIf popped.tf
    setVirtualFlag popped.ie
    whenShownIf keepsTf (← startRegs).systemFlags.tf
      (setSystemFlags fun f => { f with tf := true })

/-- A 16-bit task has no map (SDM 3A 10.6), but chips read one. Only Intel's obey what they read. -/
def Vme.redirects (vector : Bits 8) : Sem Bool := do
  let task ← Tss.current
  if task.size == .b32 then task.redirects vector
  else if ← shows .narrowTaskMapFree then do
    maybe gp
    pure false
  else do quirkIf .narrowTaskRedirects (← task.redirects vector)

def Vme.takes (vector : Bits 8) : Sem Bool := do
  let r ← regs
  if r.inV86Mode && r.cr4.vme then redirects vector else pure false

/-- The program's vector table is at linear 0. Neither manual gives the privilege of the read. -/
def Vme.entry (vector : Bits 8) : Sem (Bits 32) := do
  let ac := (← regs).systemFlags.ac
  let privilege ← if ← shows .v86VectorReadFree then anyOf Privilege.user [.supervisor ac]
    else pure .implicit
  load 32 (← lift (Physical.locate (Bits.zext 64 (vector ++ 0#2)) 4 ⟨.read, privilege, .b32⟩))

/-- Stay in the program and enter the handler that its vector table names. -/
def Vme.deliver (vector : Bits 8) : Sem Unit := do
  let r ← regs
  notifyHost (.delivering (.software .interrupt vector) r.rip)
  let frame ← Delivery.savedFrame (.software .interrupt vector) r.cs.selector
  Delivery.enter8086 { frame with rflags := r.pushfImage } (entry vector)
  setSystemFlags fun f =>
    { f with tf := false, ie := f.ie && r.ioplSensitive, vif := f.vif && !r.ioplSensitive }
  notifyHost .delivered

/-- SDM 2A IRET checks the offset and APM 3 IRET cuts it. -/
def virtualTarget : Sem (Regs → Regs) := do
  let v ← stackWord .b32 0
  gpIf (← showsIf .wideV86TargetRefused (v >>> 16 != 0#64))
  pure fun r => { r with rip := v &&& 0xFFFF#64 }

def virtualSegment (seg : Seg) (slot : Nat) : Sem (Regs → Regs) := do
  let s ← if ← quirkIf .v86SegmentsWide (4 <ᵇ slot) then do
      pure (.ofBits (Bits.zext 16 (← stackWord .b32 (4 * slot))))
    else stackSelector .b32 (4 * slot)
  pure fun r => r.setSegment seg (.v86 s)

/-- The frame of IRET continues with ESP and five selectors. SDM 2A IRET loads the `flags` before
it reads them, and APM 3 IRET after. Only the SDM refuses user CET. -/
def iretToV86 (flags : SystemFlags) : Sem Unit := do
  let old ← regs
  let allowed := do
    when old.userCetEnabled (if ← quirk .narrowCetDiffers then maybe gp else gp)
  let stack : Sem (Regs → Regs) := do
    let v ← stackWord .b32 12
    pure fun r => { r with gpr := r.gpr.set .rsp v }
  let segments := [(Seg.ss, 4), (.es, 5), (.ds, 6), (.fs, 7), (.gs, 8)]
  let reader := if ← anyBool then { old with systemFlags := { flags with vm := false } } else old
  let frame := allInTurn .frameFaultsReorder
    ([virtualSegment .cs 1, virtualTarget]
      ++ (stack :: segments.map fun x => virtualSegment x.1 x.2).map (withRegs reader))
  Sem.forM modifyRegs (← par allowed frame).2
  raiseIf (old.shadowActive && old.ssp.toNat % 8 != 0) (.controlProtection .farReturn)
  when old.shadowActive (freeToken old old.ssp)
  modifyRegs fun r => { r with cpl := ring3 }

end Insn
end X86
