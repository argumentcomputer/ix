-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Bits

/-! The control structure of VMX, and what is fixed about it. SDM 3C 27. -/

@[expose] public section
namespace X86

/-- Field values, by the number that VMREAD and VMWRITE take. -/
abbrev VmcsFields := List (Nat × Bits 64)

structure Vmcs where
  fields : VmcsFields
  launched : Bool

/-- The bytes of a VMCS page after its 8-byte header. -/
abbrev VmcsImage := Bits 32704

/-- What is fixed about a processor's VMX. -/
structure VmxSupport where
  /-- The MSRs from 480H to 493H. -/
  capability : (index : Nat) → Bits 64
  /-- The bits of a field that are stored. A field with none does not exist. -/
  kept : (field : Nat) → Bits 64
  /-- Other numbers that VMREAD and VMWRITE accept. Intel erratum SPR153. -/
  undocumented : (field : Nat) → Bool
  /-- The layout of a VMCS in memory, which is not documented. An image that VMCLEAR could not
  have left reads as launched. SDM 3C 27.2 and 27.11.3. -/
  read : VmcsImage → Vmcs
  /-- The image that VMCLEAR leaves. `VmxSupport.Reads` says that it reads as not launched. -/
  write : Vmcs → (old : VmcsImage) → VmcsImage

def VmxSupport.absent : VmxSupport :=
  { capability := fun _ => 0#64, kept := fun _ => 0#64, undocumented := fun _ => false
    read := fun _ => { fields := [], launched := true }, write := fun _ old => old }

end X86
