-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.Icr
public import X86.Msr.Masks

/-! The timer and the other local sources of interrupts. SDM 3A 13.5, APM 2 16.4. -/

@[expose] public section
namespace X86.Insn
open Sem
namespace Lvt

/-- Every entry has a vector, a status bit (12) and a mask (16). -/
def basicBits : Bits 64 := 0x110FF#64

def modeBits : Bits 64 := 0x700#64

/-- Polarity (13), a second status bit (14) and trigger (15). -/
def pinBits : Bits 64 := 0xE000#64

/-- Writing an illegal vector may be an error, even if the source is masked. -/
def checkVector (v : Bits 64) : Sem Unit :=
  when (DeliveryMode.of v == .fixed && !legalVector (v.slice 0 8))
    (maybe (Icr.report .receivedIllegal))

def setCountdown (f : Countdown → Countdown) : Sem Unit :=
  writeApic fun a => { a with timer.countdown := f a.timer.countdown }

/-- Entering or leaving deadline mode disarms the timer. -/
def changeMode (periodic toDeadline : Bool) : Countdown → Countdown
  | .counting _ initial current =>
    if toDeadline then .deadline 0#64 else .counting periodic initial current
  | .deadline time => if toDeadline then .deadline time else .counting periodic 0#32 0#32

/-- An interrupt on its way may take the new vector, and is then lost if that is illegal. The vector
acts first, then the mask, then the mode. -/
def writeTimer (v : Bits 64) : Sem Unit := do
  let entry := LvtEntry.ofBits v
  let periodic := v.bit 17
  let tscDeadline := v.bit 18
  stuckUnless (entry.mode == .fixed && !(periodic && tscDeadline))
  let follows ← anyBool
  writeApic fun a =>
    let alarm := a.timerPending.map fun old => if follows then entry.vector else old
    { a with timer.vector := entry.vector, timerPending := alarm.filter legalVector }
  writeApic fun a => { a with timer.masked := entry.masked || !a.enabled }
  setCountdown (changeMode periodic tscDeadline)
  checkVector v

/-- Bit 12 reports whether an interrupt is on its way. -/
def timerBits (a : Apic) (periodic isDeadline : Bool) : Bits 64 :=
  Bits.zext 64 a.timer.vector ||| Bits.ofFlags 64
    [(12, a.timerPending.isSome), (16, a.timer.masked), (17, periodic), (18, isDeadline)]

def startCount (n : Bits 32) : Countdown → Countdown
  | .counting periodic _ _ => .counting periodic n n
  | c => c

def setDeadline (time : Bits 64) : Countdown → Countdown
  | .deadline _ => .deadline time
  | c => c

/-- The timer may raise an extra interrupt, which leaves the deadline set, or be due early. -/
def writeDeadline (time : Bits 64) : Sem Unit := do
  let t := (← ask .readApic).timer
  let armed := (setDeadline time t.countdown).hasDeadline
  whenShownIf .deadlineWriteInterrupts (armed && !t.masked && legalVector t.vector) do
    writeApic fun a => { a.admitTimer with timerPending := some t.vector }
    Icr.post .timer (.one (← cpu).apicId)
  let early ← if ← showsIf .deadlineWriteInterrupts armed then anyUpTo (time.toNat - 1) else pure 0
  writeApic fun a => { a with timerEarly := Bits.ofNat 64 early }
  setCountdown (setDeadline (time - Bits.ofNat 64 early))

/-- A count in its last step wraps to the largest value. -/
def underflow : Countdown → Countdown
  | .counting periodic initial current =>
    .counting periodic initial (if current == 1#32 then Bits.allOnes 32 else current)
  | c => c

def writeDivider (v : Bits 4) : Sem Unit := do
  writeApic fun a => { a with divider := v }
  whenShown .lastCountFree (setCountdown underflow)

/-- A count may be seen at zero before it reloads. On AMD the initial value may read as one more,
against APM 2 16.4.1. -/
def readCount (periodic : Bool) (initial current : Bits 32) : Sem (Bits 64) := do
  let idle ← anyBoolIf (periodic && current == initial)
  let over ← anyBoolIf ((← quirk .amdApic) && current == initial && current != 0#32)
  if ← showsIf .lastCountFree (current == 1#32) then do
    anyOf ((← anyWithin (bitsBelow 32)).setBit 31 true) [0#64, 2#64]
  else pure (if idle then 0#64 else Bits.zext 64 (current + Bits.ofBool 32 over))

/-- Deadline mode may leave any initial count behind, so a zero count reads as anything. -/
def readInitial : Countdown → Sem (Bits 64)
  | .counting _ initial _ => do
    if initial == 0#32 && (← cpu).has .tscDeadline then anyWithin (bitsBelow 32)
    else pure (Bits.zext 64 initial)
  | .deadline _ => anyWithin (bitsBelow 32)

/-- The bits a source sets by itself. The counters mask themselves. -/
def statusBits (s : LvtSource) : Bits 64 :=
  Bits.ofFlags 64 [(12, true), (14, s == .lint0 || s == .lint1), (16, s == .counters)]

/-- When the mask was lost is not tracked. -/
def losesMask (s : LvtSource) : Sem Bool := showsIf .pinsLoseMask (s == .lint0 || s == .lint1)

def read (a : Apic) (s : LvtSource) : Sem (Bits 64) := do
  let entry := a.lvt.get s
  let lost ← losesMask s
  let seen := { entry with masked := entry.masked && !lost }
  pure (seen.toBits ||| (← anyWithin (statusBits s)))

def maskIf (off : Bool) (e : LvtEntry) : LvtEntry := { e with masked := e.masked || off }

def extraModes (c : CpuModel) : LvtSource → List DeliveryMode
  | .lint0 | .lint1 => if c.hasQuirk .amdApic then [.extInt] else [.init, .extInt]
  | .extended _ => [.extInt]
  | _ => []

/-- An illegal vector for errors is not modelled. -/
def write (v : Bits 64) (s : LvtSource) : Sem Unit := do
  let entry := maskIf (!(← ask .readApic).enabled) (.ofBits v)
  let defined := (.fixed :: .smi :: .nmi :: extraModes (← cpu) s).contains entry.mode
  mayGpIf (!defined)
  stuckUnless ((entry.masked && !(← losesMask s)) || (defined && entry.mode != .smi))
  stuckUnless (entry.masked || s != .error || entry.mode != .fixed || legalVector entry.vector)
  writeApic fun a => { a with lvt := a.lvt.set s entry }
  checkVector v

end Lvt
end X86.Insn
