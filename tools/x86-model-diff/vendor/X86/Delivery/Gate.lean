-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Delivery.EventKind
public import X86.Sem.ShadowFrame
public import X86.Sem.SegmentLoad

/-! What every mode of delivery shares: the table entry that names a handler, and the frame saved
for it. -/

@[expose] public section
namespace X86
open Sem

/-- An interrupt or trap gate: the IDT entry of a handler. -/
structure Gate where
  selector : Selector
  target : Bits 64
  /-- A trap gate leaves the interrupt flag as it was. -/
  isTrap : Bool
  /-- A dedicated stack from 1 to 7, only in long mode, or 0 for the usual one. -/
  stack : Bits 3

def Gate.ofEntry (r : Regs) (g upper : Descriptor) : Gate :=
  { selector := g.gateSelector, target := g.gateTarget r upper
    isTrap := g.hasType r Descriptor.trapGate
    stack := if r.efer.lma then g.bits.slice 32 3 else 0#3 }

/-- The level at which a handler runs when it is entered from level `cpl`. -/
def Segment.handlerLevel (cs : Segment) (cpl : Bits 2) : Bits 2 :=
  if cs.conforming then cpl else cs.dpl

/-- What delivery saves and IRET restores. -/
structure ReturnFrame where
  rip : Bits 64
  cs : Selector
  rflags : Bits 64
  rsp : Bits 64
  ss : Selector

/-- Lowest address first. -/
def ReturnFrame.words (f : ReturnFrame) : List (Bits 64) :=
  [f.rip, Bits.zext 64 f.cs.toBits, f.rflags, f.rsp, Bits.zext 64 f.ss.toBits]

/-- `r` with the saved return address, which differs only after a double fault. -/
def ReturnFrame.interrupted (f : ReturnFrame) (r : Regs) : Regs :=
  { r with rip := f.rip, cs.selector := f.cs }

def Sem.frameFault {α : Type} (code : ErrorCode) : Exception → Sem α
  | .stackFault _ => raise (.stackFault code)
  | e => raise (e.withExternal code.external)

/-- For one push of a transfer to level `cpl` through a gate. CR4.SMAP bars the kernel from user
pages unless the AC flag is set, and neither manual says whether the flag covers these pushes.
It usually does, unless `ignoresAc`. -/
def Sem.framePrivilege (ignoresAc : Bool) (cpl : Bits 2) : Sem Privilege := do
  let r ← regs
  if cpl == ring3 then pure .user
  else if ← usuallyIf .gateRightsFree ignoresAc (r.cr4.smap && r.systemFlags.ac) then
    pure .implicit
  else pure (.supervisor r.systemFlags.ac)

/-- The stack slot `i` places below the stack pointer, for a push through a gate. -/
def Sem.frameSlot (ignoresAc : Bool) (n i : Nat) : Sem Loc := do
  let r ← regs
  let la ← linearAligned .ss (← stackOffset (-Bits.ofNat 64 (i * (n / 8)))) (n / 8) .write
  lift (Physical.locate la (n / 8) ⟨.write, ← framePrivilege ignoresAc r.cpl, r.addressWidth⟩)

/-- Push the frame of a transfer through a gate. A full stack reports `code`. After the old stack
come `copied` parameters. -/
def Sem.pushGateFrame {n : Nat} (code : ErrorCode) (copied : Nat)
    (frame : List (Sem (MoveSource n))) (target : Bits 64) : Sem Unit := do
  let inOrder ← shows .framePushedInOrder
  let ignoresAc ← quirk .gateCopiesIgnoreAc
  let slot := fun i =>
    onFault (frameSlot (ignoresAc && 2 <ᵇ i && i ≤ᵇ 2 + copied) n i) (frameFault code)
  onFault (pushTo inOrder slot frame (checkTarget target)) fun e =>
    raise (e.withExternal code.external)

namespace Delivery

def reportsFetch (acc : Access) : Sem Bool := do
  let r ← regs
  if ← showsIf .fetchBitNeedsNxe (!(r.efer.nxe && r.cr4.pae)) then anyBool
  else pure (acc.isFetch && ((r.efer.nxe && r.cr4.pae) || r.cr4.smep))

/-- SDM 3A 5.7, APM 2 8.4.2. -/
def pageFaultCode (acc : Access) (cause : PageFaultCause) : Sem (Bits 64) := do
  pure (Bits.ofFlags 64
    [(0, cause != .notPresent), (1, acc.stores), (2, acc.isUser), (3, cause == .reservedBit),
     (4, ← reportsFetch acc), (5, cause == .protectionKey), (6, acc.isShadow),
     (15, cause == .notEnclave)])

def errorCode : Interrupt → Sem (Option (Bits 64))
  | .exception (.invalidTss c) | .exception (.segmentNotPresent c) | .exception (.stackFault c)
  | .exception (.generalProtection c) => pure (some c.toBits)
  | .exception .doubleFault => pure (some 0#64)
  | .injected x => pure (x.errorCode.map (Bits.zext 64))
  | .exception (.alignmentCheck external) => pure (some (Bits.ofBool 64 external))
  | .exception (.controlProtection cause) => pure (some cause.toBits)
  | .exception (.pageFault _ acc cause) => do return some (← pageFaultCode acc cause)
  | .exception .divideError | .exception (.debug _) | .exception .boundRange
  | .exception .invalidOpcode | .exception .deviceNotAvailable | .exception (.xfd _)
  | .exception .x87Error | .exception .simdError | .exception .virtualization
  | .software _ _ | .external _ | .nmi _ => pure none

/-- A fault that may come from receiving a user interrupt, which leaves RF as it is. `notified`
says that the access to the descriptor could have raised it, `long` that 64-bit code was running. -/
def mayKeepResumeFlag (r : Regs) (notified long : Bool) : Bool :=
  r.cr4.uintr && (notified || (long && r.uintr.pending && r.uintr.uif && r.inUserMode))

/-- A switch of tasks may have raised the fault in the new task. -/
def mayBeInNewTask (r : Regs) : Bool := !r.efer.lma && r.cr0.ts && r.delivering.isSome

def faultResumeFlag (mayClear notified : Bool) : Sem Bool := do
  let r ← regs
  let start ← startRegs
  let mayKeep := mayBeInNewTask start || mayKeepResumeFlag r notified start.in64BitMode
  if ← showsIf .faultClearsRf mayClear then pure false
  else if mayKeep then anyOf true [r.systemFlags.rf] else pure true

def usualResumeFlag (kept : Bool) : Sem Bool := do
  if ← shows .trapResumeFlagFree then anyBool else do pure ((← regs).systemFlags.rf && kept)

/-- Faults save RF as 1. A double fault, a #GP, a page fault in a system table, or one that a switch
of tasks may cause, may save 0. One in a new task, or from receiving a user interrupt, may keep RF.
The manuals differ on traps. SDM 3B 20.3.1.1, APM 2 3.1.6. -/
def savedResumeFlag : Interrupt → Sem Bool
  | .exception .doubleFault => faultResumeFlag true true
  | .exception (.invalidTss _) => faultResumeFlag true false
  | .exception (.segmentNotPresent _) | .exception (.stackFault _)
  | .exception (.alignmentCheck _) => do
    faultResumeFlag (!(← regs).efer.lma) false
  | .exception (.pageFault address acc _) => do
    let mayClear := acc.privilege == .implicit || mayBeInNewTask (← startRegs)
    faultResumeFlag mayClear (address >>> 4 == (← regs).uintr.upidAddr >>> 4)
  | .exception (.generalProtection code) => faultResumeFlag true code.external
  | .exception (.debug .memory) => do
    if (← regs).systemFlags.rf then pure true else shows .trapResumeFlagFree
  | .exception (.debug .taskSwitch) => do
    if (← regs).systemFlags.rf then anyBool else shows .debugTrapsInexact
  | .exception (.debug .registerAccess) => do usualResumeFlag (!(← shows .gdFaultClearsRf))
  | .exception (.debug _) => usualResumeFlag true
  | .exception _ => faultResumeFlag false false
  | _ => do return (← regs).systemFlags.rf

/-- Under `doubleFaultFrameFree` a double fault saves any return address. -/
def savedFrame (e : Interrupt) (cs : Selector) : Sem ReturnFrame := do
  let r ← regs
  let flags := { r.systemFlags with rf := ← savedResumeFlag e }
  let frame : ReturnFrame :=
    ⟨r.rip, cs, r.flags.toBits ||| flags.toBits, r.gpr.get .rsp, r.ss.selector⟩
  match e with
  | .exception .doubleFault => do
    if ← shows .doubleFaultFrameFree then do
      pure { frame with rip := ← anyBits 64, cs := .ofBits (← anyBits 16) }
    else pure frame
  | _ => pure frame

def writeWords (privilege : Sem Privilege) (refused : Sem Unit) (top : Bits 64)
    (words : List (Bits 64)) (guard : Sem Unit) : Sem Unit := do
  let slot := fun (k : Nat) => do
    locateLinear (← regs) (top + Bits.ofNat 64 (8 * k)) 8 ⟨.write, ← privilege, .b64⟩ refused
  storeFrame (← shows .framePushedInOrder)
    (words.zipIdx.reverse.map fun x => do return ⟨.value x.1, ← slot x.2⟩) guard

/-- Check the first 8 bytes of an IDT entry. -/
def admitGate (e : Interrupt) (code : ErrorCode) (g : Descriptor) : Sem Descriptor := do
  let r ← regs
  let handles := [Descriptor.interruptGate, Descriptor.trapGate].any (g.hasType r) || g.isTaskGate r
  raiseIf (!handles || (e.isSoftware && Bits.ult g.dpl r.cpl)) (.generalProtection code)
  raiseIf (!g.present) (.segmentNotPresent code)
  pure g

def mayMarkExternal {α : Type} (e : Interrupt) (m : Sem α) : Sem α :=
  onFault m fun fault => do raise (fault.withExternal (e.setsExt && (← anyBool)))

/-- `push` the frame and save it on the shadow stack. In long mode the pushes change no register,
and the lookup of a `dedicated` shadow stack may come anywhere among them. A user-mode handler's
shadow stack is not modelled in long mode. -/
def saveFrames (e : Interrupt) (old : Regs) (size : Size) (dedicated : Sem (Option (Bits 64)))
    (push : Sem Unit) : Sem Unit := do
  let r ← regs
  stuckIf (r.efer.lma && r.shadowActive && r.inUserMode)
  let lookup := mayMarkExternal e dedicated
  let shadow := fun stack => mayMarkExternal e (enterShadow old size stack)
  if ← showsIf .shadowFrameFirst r.shadowActive then do
    shadow (← lookup)
    push
  else if r.efer.lma && r.shadowActive then do shadow (← par (scratch push) lookup).2
  else do
    push
    shadow none

def startHandler (gate : Gate) : Sem Unit := do
  setSystemFlags fun f =>
    { f with tf := false, nt := false, rf := false, vm := false
             ie := f.ie && gate.isTrap }
  modifyRegs fun s => { s with rip := gate.target }
  setTracker .waiting

end Delivery
end X86
