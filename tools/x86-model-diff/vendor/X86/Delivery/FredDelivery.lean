-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.Breakpoint
public import X86.Delivery.Gate

/-! Delivery with CR4.FRED set. Every event goes to one of two entry points, for user and for
kernel code, and the frame says which event it was. SDM 3A 8.3. -/

@[expose] public section
namespace X86
open Sem

def Sem.setFred (f : Fred → Fred) (r : Regs) : Regs := { r with fred := f r.fred }

def Regs.fredSsp (r : Regs) (level : StackLevel) : Bits 64 :=
  let own := [(1#2, r.fred.ssp1), (2#2, r.fred.ssp2), (3#2, r.fred.ssp3)]
  (own.lookup level).getD (r.cet.plSsp.get ring0)

/-- The bits of DR6 for `cause` alone. -/
def DebugCause.alone (cause : DebugCause) (hits : Bits 4) (busLock : Bool) : Bits 64 :=
  let d := cause.record (.ofBits 0#64) hits
  Bits.zext 64 d.hits ||| Bits.ofFlags 64 [(11, busLock), (13, d.bd), (14, d.bs)]

namespace Fred

def isCall : Interrupt → Bool
  | .software .interrupt _ | .software .systemCall _ => true
  | _ => false

def eventLevel (f : Fred) : Interrupt → StackLevel
  | .external _ => f.config.interruptLevel
  | e => if isCall e then 0#2 else f.stklvls.lane 2 e.vector.toNat

def debugData (cause : DebugCause) : Sem (Bits 64) := do
  let start ← startRegs
  let hits := (← currentHits start cause) &&& (← regs).debug.dr6.hits
  pure (cause.alone hits start.busLockDue)

def eventData : Interrupt → Sem (Bits 64)
  | .exception (.pageFault address _ _) => pure address
  | .exception (.xfd components) => pure components
  | .exception (.debug cause) => debugData cause
  | .nmi sources => do return if (← cpu).has .nmiSource then Bits.zext 64 sources else 0#64
  | _ => pure 0#64

/-- Whether the frame records the delay after STI. SDM 3A 8.3.2.1 and 8.3.5 agree only on
hardware exceptions. -/
def followsSti (e : Interrupt) (nested : Bool) : Sem Bool := do
  if (← startRegs).interruptShadow != .sti then pure false
  else if (e.kind == .hardwareException && !nested) || (← regs).virt.injected.isSome then pure true
  else if e.isNmi then usually .fredDropsStiDelay true
  else anyBool

def marksNestedException (r : Regs) (e : Interrupt) (nested : Bool) : Bool :=
  nested && (!e.isDoubleFault || r.virt.injected.isSome)

/-- The bits saved above SS. The length is zero unless an instruction asked for the event. -/
def eventInfo (e : Interrupt) (nested delayed : Bool) : Sem (Bits 48) := do
  let r ← regs
  let length := Bits.zext 4 (r.rip - (← startRegs).rip)
  let origin := Bits.ofFlags 8 [(5, r.in64BitMode), (6, marksNestedException r e nested)]
  pure (length ++ origin ++ Bits.ofNat 4 e.kind.number ++ Bits.zext 16 e.vector ++
    Bits.ofFlags 16 [(0, delayed), (1, isCall e), (2, e.kind == .nmi)])

/-- The bits saved above CS. -/
def kernelInfo (r : Regs) : Bits 48 :=
  if r.inUserMode then 0#48
  else Bits.zext 48 (Bits.ofBool 1 r.awaitsEndbranch ++ r.fred.config.level)

/-- The level of the stack to switch to, if any. -/
def newStack (r : Regs) (e : Interrupt) (nested : Bool) : Option StackLevel :=
  let level := r.fred.eventLevel e
  if r.inUserMode then some (if nested || e.isDoubleFault then level else 0#2)
  else if Bits.ult r.fred.config.level level then some level
  else none

/-- The new stack's pointer, or the current one less `skippedLines` and aligned down to 64. -/
def stackTop (r : Regs) : Option StackLevel → Bits 64
  | some level => r.fred.rsp.get level
  | none => (r.gpr.get .rsp - Bits.zext 64 (r.fred.config.skippedLines ++ 0#6)) &&& ~~~63#64

/-- SDM 3A 8.3.4 and 8.3.5 give different error codes for a misaligned shadow stack. -/
def switchShadow (e : Interrupt) : Option StackLevel → Sem Unit
  | some level => do
    let ssp := (← regs).fredSsp level
    when (ssp.bit 2) do raise (.generalProtection ⟨.none, e.setsExt && (← anyBool)⟩)
    setSsp ssp
  | none => do when (← regs).fred.config.skipsSlot (addSsp (-8#64))

def saveShadow (old : Regs) (external : Bool) : Sem Unit :=
  if old.inUserMode then saveUserSsp old
  else onFault (pushShadowFrame old (kernelInfo old) false) fun e => raise (e.withExternal external)

/-- Pending debug traps are dropped. -/
def startHandler (rip rsp : Bits 64) (level : StackLevel) : Sem Unit := do
  setGpr .rsp rsp
  setRflags 0#64
  setTracker .idle
  modifyRegs (resetDue false)
  modifyRegs (setFred (·.atLevel level))
  modifyRegs fun r => { r with rip := rip, interruptShadow := .none, delivering := none }

/-- Events in user code enter at the start of the handler page, others 256 bytes in. -/
def enter (e : Interrupt) : Sem Unit := do
  stuckUnless (← quirk .fredDocumented)
  let r ← regs
  let nested := ((← startRegs).delivering.isSome && !e.isNmi)
    || r.virt.injected.any (·.nestedException)
  let delayed ← followsSti e nested
  let info ← eventInfo e nested delayed
  persist fun s =>
    { s with
      interruptShadow := if delayed then .sti else .none, delivering := some e.exceptionClass }
  let code := e.faultCode .none
  let entry := r.fred.config.handlerPage ++ (if r.inUserMode then 0#12 else 0x100#12)
  let stack := newStack r e nested
  let top := stackTop r stack - 64#64
  raiseIf (!Segmentation.canonical r entry) (.generalProtection code)
  let frame ← Delivery.savedFrame e r.cs.selector
  let data := (r.virt.injected.map (·.data)).getD (← eventData e)
  when r.inUserMode (setCode (.flatCode64 r.star.kernel ring0) ring0)
  when (← regs).shadowActive (switchShadow e stack)
  Delivery.writeWords (pure .implicit) (raise (.stackFault code)) top
    [(← Delivery.errorCode e).getD 0#64, frame.rip, kernelInfo r ++ frame.cs.toBits, frame.rflags,
     ← gpr .rsp, info ++ frame.ss.toBits, data, 0#64]
    (pure ())
  when r.shadowActive (saveShadow (frame.interrupted r) code.external)
  when r.inUserMode do
    setSegment .ss (.flatData ((← regs).cs.selector.plus 1#13) ring0)
    swapGs
  startHandler entry top (stack.getD r.fred.config.level)

end Fred
end X86
