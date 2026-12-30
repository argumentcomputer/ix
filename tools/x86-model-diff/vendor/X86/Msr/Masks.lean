-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.Fault

/-! Masks for system registers. -/

@[expose] public section
namespace X86

/-- The bits whose feature is present. -/
def CpuModel.bitsFor (c : CpuModel) (bits : List (Nat × Feature)) : Bits 64 :=
  Bits.ofFlags 64 (bits.map fun x => (x.1, c.has x.2))

/-- A physical address whose low `zeros` bits are clear. -/
def CpuModel.aligned (c : CpuModel) (zeros : Nat) (a : Bits 64) : Bool :=
  a.field 0 zeros == 0 && a >>> c.physBits == 0#64

namespace Insn
open Sem

/-- Clear the `unused` bits of a value written to an MSR; Intel faults if any is set. -/
def dropUnused (v unused : Bits 64) : Sem (Bits 64) := do
  gpIf (v &&& unused != 0#64 && (← quirk .msrBitsReserved))
  pure (v &&& ~~~unused)

def everyBit : Bits 64 := Bits.allOnes 64

def high32 : Bits 64 := everyBit <<< 32

def bitsBelow (n : Nat) : Bits 64 := ~~~(everyBit <<< n)

def bitsAt (positions : List Nat) : Bits 64 := Bits.ofFlags 64 (positions.map fun i => (i, true))

def anyWithin (bits : Bits 64) : Sem (Bits 64) := do return (← anyBits 64) &&& bits

/-- `v` with any of `bits` flipped. -/
def disturb (bits v : Bits 64) : Sem (Bits 64) :=
  if bits == 0#64 then pure v else do pure (v ^^^ (← anyWithin bits))

end Insn
end X86
