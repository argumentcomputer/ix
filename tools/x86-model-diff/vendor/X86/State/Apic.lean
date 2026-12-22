-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Bits
public import X86.Base.Table

/-! Each processor has an interrupt controller (APIC). It collects interrupts from devices, other
processors and its own timer as a set of requested vectors. A vector's priority class is its top
four bits. Its registers are MSRs in x2APIC mode. In xAPIC mode they are device memory, which is
not modelled.
SDM 3A 13.5, 13.8 and 13.12, APM 2 16.4, 16.6 and 16.11. -/

@[expose] public section
namespace X86

/-- The sender of a `level` interrupt is told when software ends it. -/
inductive Trigger | edge | level
  deriving DecidableEq

inductive ApicSignal
  | fixed (vector : Bits 8) (trigger : Trigger)
  /-- From an external controller, past the priority rules. -/
  | extInt (vector : Bits 8)
  /-- The vector only tells sources apart. -/
  | nmi (vector : Bits 8)
  | init
  /-- Start running at this page. -/
  | sipi (page : Bits 8)
  /-- The timer's pending interrupt, if any, is requested. -/
  | timer
  /-- Asks an AMD guest to look at its virtual controller. APM 2 15.29.8.2. -/
  | doorbell
  deriving DecidableEq

/-- The signals that start a processor. -/
def ApicSignal.boots : ApicSignal → Bool
  | .init | .sipi _ => true
  | .fixed _ _ | .extInt _ | .nmi _ | .timer | .doorbell => false

inductive Destination
  | one (apicId : Bits 32)
  /-- A group of 16 processors, and a set of its members. -/
  | cluster (logical : Bits 32)
  | all
  | allBut (apicId : Bits 32)

/-- A cluster number above one member bit. -/
def logicalId (apicId : Bits 32) : Bits 32 := apicId.slice 4 16 ++ 1#16 <<< apicId.field 0 4

def Destination.includes (apicId : Bits 32) : Destination → Bool
  | .one i => i == apicId
  | .cluster d => d.slice 16 16 == apicId.slice 4 16 && d.bit (apicId.field 0 4)
  | .all => true
  | .allBut i => i != apicId

structure ApicMessage where
  signal : ApicSignal
  dest : Destination

inductive Countdown
  | counting (periodic : Bool) (initial current : Bits 32)
  | deadline (time : Bits 64)

structure Timer where
  countdown : Countdown
  vector : Bits 8
  masked : Bool

/-- Intel's timer that makes a guest exit, set by the processor's clock. SDM 3C 28.5.1. -/
inductive PreemptionTimer
  | stopped | expired
  | due (time : Nat)
  deriving DecidableEq

/-- The timers of a processor. Each takes its own steps. -/
inductive TimerKind
  | apic | preemption

/-- Sources of interrupts next to the processor. They act as devices. -/
inductive LvtSource
  | thermal | counters | lint0 | lint1 | error
  /-- Intel: hardware errors that were corrected. -/
  | cmci
  /-- AMD: further sources. -/
  | extended (n : Bits 3)
  deriving DecidableEq, Hashable

inductive DeliveryMode | fixed | lowest | smi | reserved | nmi | init | sipi | extInt
  deriving DecidableEq

/-- Bits 8 to 10 of a command or of the entry for a source. -/
def DeliveryMode.of {n : Nat} (x : Bits n) : DeliveryMode :=
  List.getD [fixed, lowest, smi, reserved, nmi, init, sipi, extInt] (x.field 8 3) reserved

def DeliveryMode.toBits : DeliveryMode → Bits 3
  | .fixed => 0#3
  | .lowest => 1#3
  | .smi => 2#3
  | .reserved => 3#3
  | .nmi => 4#3
  | .init => 5#3
  | .sipi => 6#3
  | .extInt => 7#3

/-- How a source interrupts. SDM 3A 13.5.1, APM 2 16.4. -/
structure LvtEntry where
  vector : Bits 8
  mode : DeliveryMode
  masked : Bool
  /-- How a pin is sensed; stored only. -/
  (activeLow levelSensed : Bool)

def LvtEntry.toBits (e : LvtEntry) : Bits 64 :=
  let switches := Bits.ofFlags 64 [(13, e.activeLow), (15, e.levelSensed), (16, e.masked)]
  (switches.splice 0 e.vector).splice 8 e.mode.toBits

def LvtEntry.ofBits (x : Bits 64) : LvtEntry :=
  { vector := x.slice 0 8, mode := .of x, masked := x.bit 16
    activeLow := x.bit 13, levelSensed := x.bit 15 }

def LvtEntry.initial : LvtEntry :=
  { vector := 0#8, mode := .fixed, masked := true, activeLow := false, levelSensed := false }

inductive ApicError | notAccepted | lowestRefused | sentIllegal | receivedIllegal

/-- The position in the error register. -/
def ApicError.bit : ApicError → Nat
  | .notAccepted => 2
  | .lowestRefused => 4
  | .sentIllegal => 5
  | .receivedIllegal => 6

abbrev VectorSet := Bits 256

def VectorSet.highest (x : VectorSet) : Option (Bits 8) :=
  if x == 0#256 then none else some (Bits.ofNat 8 x.toNat.log2)

def priorityClass (vector : Bits 8) : Bits 4 := vector.slice 4 4

/-- The controller refuses the lowest class. -/
def legalVector (vector : Bits 8) : Bool := priorityClass vector != 0#4

/-- `offered`, `priorityRaced`, `priorityReset`, `priorityMoved` and `timerEarly` are not registers:
they record history that decides which outcomes are open. -/
structure Apic where
  /-- Waiting to be taken by the processor. -/
  irr : VectorSet
  /-- Taken by the processor and not yet ended by software. -/
  isr : VectorSet
  /-- Last requested with a `level` trigger. -/
  tmr : VectorSet
  /-- Next in line, whatever the task priority, when another request came. Serving a request
  clears the set. -/
  offered : VectorSet
  extIntPending : Option (Bits 8)
  (nmiPending initPending : Bool)
  /-- The sources seen since the last non-maskable interrupt was taken. SDM 3A 7.7.3. -/
  nmiSources : Bits 16
  /-- The last startup signal since INIT arrived. -/
  sipiVector : Option (Bits 8)
  /-- After INIT this processor boots at once; the others wait for a startup signal. -/
  bsp : Bool
  x2Mode : Bool
  /-- Bit 8 of the spurious-vector register. -/
  enabled : Bool
  spuriousVector : Bits 8
  /-- The low half of the priority register, which has no effect; CR8 is the high half. -/
  subPriority : Bits 4
  /-- A new priority masked the interrupt being signalled, or INIT dropped it. -/
  priorityRaced : Bool
  /-- The priority has not been written since INIT. -/
  priorityReset : Bool
  /-- A write through CR8 may still be on its way to the priority register. -/
  priorityMoved : Bool
  /-- Devices are not told when a `level` interrupt ends. -/
  suppressEoiBroadcast : Bool
  timer : Timer
  /-- How long before the written deadline the timer is due. -/
  timerEarly : Bits 64
  /-- The vector of a timer interrupt on its way. -/
  timerPending : Option (Bits 8)
  preemptionTimer : PreemptionTimer
  doorbell : Bool
  /-- How each local source interrupts. -/
  lvt : Table LvtSource LvtEntry
  /-- The errors since the error register was last written, and those it shows. -/
  (newErrors esr : Bits 8)
  /-- The timer's rate; stored only. -/
  divider : Bits 4
  /-- A hint for lowest-priority delivery; stored only. -/
  focusOff : Bool

namespace Apic

/-- Enabled and in x2APIC mode, with nothing pending and the timer stopped. -/
def idle : Apic :=
  { irr := 0#256, isr := 0#256, tmr := 0#256, offered := 0#256, nmiPending := false
    extIntPending := none, initPending := false, sipiVector := none, bsp := false
    x2Mode := true, enabled := true, spuriousVector := 0xFF#8, subPriority := 0#4
    priorityRaced := false, priorityReset := false, priorityMoved := false, nmiSources := 0#16
    timer := { countdown := .counting false 0#32 0#32, vector := 0#8, masked := true }
    timerEarly := 0#64, timerPending := none, preemptionTimer := .stopped, doorbell := false
    lvt := Table.const .initial, newErrors := 0#8, esr := 0#8
    suppressEoiBroadcast := false, divider := 0#4, focusOff := false }

end Apic
end X86
