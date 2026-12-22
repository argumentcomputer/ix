-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.Fault
public import X86.Msr.Masks

/-! How a platform MSR treats reads and writes. A bit that a rule does not mention is optional:
changing it may fault, be ignored or succeed. -/

@[expose] public section
namespace X86.Insn
open Sem

inductive MsrAccess
  | readWrite | readOnly | writeOnly
  /-- Clearing a bit always succeeds. -/
  | clearable
  /-- Read-only once bit 0 is set. -/
  | lockable
  /-- A write may fault, since firmware may lock the register. -/
  | guarded
  /-- Any access may fault, for reasons that are not modelled. -/
  | uncertain
  deriving DecidableEq

structure MsrRule where
  access : MsrAccess
  /-- Bits that accept any value. -/
  writable : Bits 64
  /-- Bits that read as anything, unless in `alwaysClear`. A write takes their old value as zero. -/
  volatile : Bits 64
  /-- Bits that fault if set. -/
  reserved : Bits 64
  /-- Bits whose change is not modelled. -/
  unmodelled : Bits 64

/-- Both ends are included. -/
structure MsrRange where
  (first last : Nat)

def MsrRange.one (index : Nat) : MsrRange := ⟨index, index⟩

/-- Register `k` of each group of `size` registers. -/
def MsrRange.each (x : MsrRange) (size k : Nat) : List MsrRange :=
  (List.range ((x.last + 1 - x.first) / size)).map fun i => .one (x.first + size * i + k)

def MsrRange.contains (x : MsrRange) (index : Nat) : Bool := x.first ≤ᵇ index && index ≤ᵇ x.last

abbrev MsrTable := List (MsrRule × List MsrRange)

/-- Both vendors have these, with different bits. -/
def specCtrl : Nat := 0x48
def predCmd : Nat := 0x49

namespace MsrRule

/-- Bits outside `defined` are reserved. -/
def control (writable defined : Bits 64) : MsrRule :=
  { access := .readWrite, writable := writable, volatile := 0#64, reserved := ~~~defined
    unmodelled := 0#64 }

def constant : MsrRule := { control everyBit everyBit with access := .readOnly }

/-- Reads as anything. A write faults or is ignored. -/
def status : MsrRule := { constant with volatile := everyBit }

def command (writable defined : Bits 64) : MsrRule :=
  { control writable defined with access := .writeOnly, volatile := everyBit }

/-- A counter or hint, which hardware may change. -/
def gauge (writable : Bits 64) : MsrRule := { control writable everyBit with volatile := everyBit }

/-- Hardware may change only the writable bits. -/
def enables (writable : Bits 64) : MsrRule :=
  { gauge writable with access := .clearable, volatile := writable }

/-- No effect on execution while the `active` bits are clear. -/
def inertUnless (active : Bits 64) : MsrRule :=
  { gauge 0#64 with access := .uncertain, unmodelled := active }

def inert : MsrRule := inertUnless 0#64

/-- Bits other than the `known` ones may have effects. -/
def partlyKnown (writable known : Bits 64) : MsrRule :=
  { control writable everyBit with unmodelled := ~~~(writable ||| known) }

/-- What a counter counts. Some processors reserve pin control (19) and any thread (21). -/
def eventSelect : MsrRule := gauge (bitsBelow 32 &&& ~~~bitsAt [19, 21])

def accepting (rule : MsrRule) (bits : Bits 64) : MsrRule :=
  { rule with writable := rule.writable ||| bits }

/-- Bits that no modelled write sets. -/
def alwaysClear (rule : MsrRule) : Bits 64 := rule.reserved ||| (rule.volatile &&& rule.unmodelled)

/-- The value, without the faults of a read. If the platform holds none, only the bits that are
always clear are known. -/
def observe (rule : MsrRule) (held : Option (Bits 64)) : Sem (Bits 64) := do
  let unsettled := if held.isSome then rule.volatile else everyBit
  pure ((← disturb unsettled (held.getD 0#64)) &&& ~~~rule.alwaysClear)

def read (rule : MsrRule) (held : Option (Bits 64)) : Sem (Bits 64) := do
  gpIf (rule.access == .writeOnly)
  mayGpIf (rule.access == .uncertain)
  rule.observe held

/-- Faults if the register cannot hold `v`. -/
def admit (rule : MsrRule) (v : Bits 64) : Sem Unit := do
  gpIf (v &&& rule.reserved != 0#64)
  mayGpIf (!Bits.subsetOf v rule.writable)

/-- The value kept when `v` is written over `old`. -/
def accept (rule : MsrRule) (old v : Bits 64) : Sem (Bits 64) := do
  let changed := v ^^^ (old &&& ~~~rule.volatile)
  let tried := if rule.access == .clearable then changed &&& v else changed
  let doubtful := tried &&& ~~~rule.writable
  let checked := !(← showsIf .commandBitsUnchecked (rule.access == .writeOnly))
  gpIf ((v &&& rule.reserved != 0#64 && checked) || (rule.access == .lockable && old.bit 0))
  stuckUnless (changed &&& rule.unmodelled == 0#64)
  mayGpIf (doubtful != 0#64 || [.guarded, .uncertain].contains rule.access)
  disturb doubtful v

/-- If the platform holds no value, the old one is unknown, so where bits are unmodelled even
writing the value just read may get stuck. -/
def write (rule : MsrRule) (index : Bits 32) (held : Option (Bits 64)) (v : Bits 64) : Sem Unit :=
  if rule.access == .readOnly then maybe gp else do
    askPlatform (.writeMsr index (← rule.accept (← rule.observe held) v))

end MsrRule
end X86.Insn
