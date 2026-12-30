-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.Fault
public import X86.Sem.Registers

/-! Sending interrupts. A command holds a vector, a delivery mode and a destination.
SDM 3A 13.5.3, 13.6.1 and 13.12.9, APM 2 16.5 and 16.13. -/

@[expose] public section
namespace X86.Insn
open Sem

inductive Shorthand | none | self | allIncludingSelf | allExcludingSelf
  deriving DecidableEq

namespace Icr

def vector (v : Bits 64) : Bits 8 := v.slice 0 8
def logical (v : Bits 64) : Bool := v.bit 11
def asserts (v : Bits 64) : Bool := v.bit 14
def levelTriggered (v : Bits 64) : Bool := v.bit 15
def toAll (v : Bits 64) : Bool := v.bit 19
def target (v : Bits 64) : Bits 32 := v.slice 32 32

def shorthand (v : Bits 64) : Shorthand :=
  match toAll v, v.bit 18 with
  | false, false => .none
  | false, true => .self
  | true, false => .allIncludingSelf
  | true, true => .allExcludingSelf

def destination (own : Bits 32) (v : Bits 64) : Destination :=
  match shorthand v with
  | .none =>
    if target v == Bits.allOnes 32 then .all
    else if logical v then .cluster (target v)
    else .one (target v)
  | .self => .one own
  | .allIncludingSelf => .all
  | .allExcludingSelf => .allBut own

def toSelf (v : Bits 64) : Bits 64 := v.setBit 18 true

def post (s : ApicSignal) (d : Destination) : Sem Unit := askPlatform (.ipi ⟨s, d⟩)

def report (e : ApicError) : Sem Unit := writeApic (·.fail e)

/-- A level-triggered command usually acts as an edge, or sends nothing if it lowers the level.
Broadcasts and rarer modes may differ. -/
def oddLevel (v : Bits 64) : Sem Bool :=
  let broadcast := toAll v || target v == Bits.allOnes 32
  if !broadcast && [.fixed, .nmi].contains (DeliveryMode.of v) then showsBare .apicCornersFree
  else anyBool

/-- A request for level triggering is followed or, as Intel documents, ignored. -/
def trigger (v : Bits 64) : Sem Trigger :=
  if levelTriggered v then do pure (if ← oddLevel v then .level else .edge) else pure .edge

/-- A disabled controller may still take its own interrupt. An illegal vector may stay unsent. -/
def sendFixed (v : Bits 64) : Sem Unit := do
  let own := (← cpu).apicId
  let dest := destination own v
  let t ← trigger v
  when (dest.includes own && !(← ask .readApic).enabled)
    (maybe (writeApic (·.admit (vector v) t)))
  if legalVector (vector v) then post (.fixed (vector v) t) dest else do
    report .sentIllegal
    maybe (post (.fixed (vector v) t) dest)

/-- The short forms that include the sender are valid only for ordinary interrupts. -/
def sendSpecial (v : Bits 64) (s : ApicSignal) : Sem Unit := do
  let own := (← cpu).apicId
  if shorthand v == .none || shorthand v == .allExcludingSelf then post s (destination own v)
  else do
    maybe gp
    maybe (post s (.one own))
    when (shorthand v == .allIncludingSelf) (maybe (post s (.allBut own)))

/-- A mode that x2APIC reserves. At most one destination is reached; after a broadcast it may be
the sender. -/
def sendToLowest (v : Bits 64) : Sem Unit := do
  maybe gp
  when (!legalVector (vector v)) (maybe (report .sentIllegal))
  let chosen ← anyBits 32
  when (!(← quirk .amdApic)) (maybe (report .lowestRefused))
  when (shorthand v == .allExcludingSelf || (destination (← cpu).apicId v).includes chosen)
    (post (.fixed (vector v) (← trigger v)) (.one chosen))

/-- The vector of INIT must be zero. A startup signal may be lost. -/
def sendAs (v : Bits 64) : DeliveryMode → Sem Unit
  | .fixed => sendFixed v
  | .nmi => sendSpecial v (.nmi (vector v))
  | .init => if vector v == 0#8 then sendSpecial v .init else stuck .system
  | .sipi => unlessShown .startupUnordered (sendSpecial v (.sipi (vector v)))
  | .lowest => sendToLowest v
  | .smi | .reserved | .extInt => stuck .system

/-- Chips compare only the low bits of a target: at least 25 on AMD, and on Intel 15, or 11 of a
cluster's number. Intel reserves the largest ID, so it and its cluster count as wide too.
SDM 3A 13.12.1.3 and 13.12.10.1. -/
def wideTarget (amd : Bool) (v : Bits 64) : Bool :=
  let first := if amd then 0x2000000#32 else if logical v then 0x7FF0000#32 else 0x7FFF#32
  shorthand v == .none && target v != Bits.allOnes 32 && !Bits.ult (target v) first

/-- A command to lower a level may send nothing. -/
def send (v : Bits 64) : Sem Unit := do
  stuckIf (wideTarget (← quirk .amdApic) v)
  if !levelTriggered v || asserts v then sendAs v (.of v)
  else if DeliveryMode.of v == .init then whenShown .initLowered (sendAs v .init)
  else do when (← oddLevel v) (sendAs v (.of v))

/-- The request is recorded at once. SDM 3A 13.12.11, APM 2 16.15. A disabled controller may
refuse it. -/
def sendToSelf (x : Bits 8) : Sem Unit := do
  let enabled := (← ask .readApic).enabled
  when (!enabled) do gpIf (← showsBare .apicCornersFree)
  if enabled && legalVector x then writeApic (·.request x .edge)
  else sendFixed (toSelf (Bits.zext 64 x))

end Icr
end X86.Insn
