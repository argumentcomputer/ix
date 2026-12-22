-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Address

/-! What a processor holds while it runs an SVM guest. APM 2 15.5. -/

@[expose] public section
namespace X86

/-- The first half of a VMCB page. The rest holds records, such as the branch stack that an exit
saves, which nothing modelled reads. -/
abbrev Vmcb := Bits 16384

/-- The pages that identify a virtual processor under AVIC: the guest's table of processors and
nested root, and its own backing page. -/
structure AvicPages where
  (table root backing : Nat)
  deriving DecidableEq

/-- They share the table or the root. Processors of one guest may use copies of one of the two. -/
def AvicPages.sameGuest (a b : AvicPages) : Bool := a.table == b.table || a.root == b.root

structure SvmGuest where
  (address saveArea : PAddr)
  /-- The controls in force, and the host's registers in the same layout. -/
  (vmcb host : Vmcb)
  /-- VMRUN has yet to deliver the injected event, or a #GP. -/
  owesEvent : Bool
  /-- A hypervisor lets interrupts exit in an interrupt shadow, and NMIs even if blocked. -/
  exitsEarly : Bool
  /-- PAUSE instructions left before one exits. -/
  pauses : Nat
  /-- The offset and loaded value of each field that VMRUN could not load as written. -/
  adjusted : List (Nat × Bits 64)
  /-- The highest request at AVIC's last look, and the interrupt that it found deliverable. -/
  (seen offered : Option (Bits 8))
  /-- What AVIC remembers of PPR, and of the class in service. -/
  level : Bits 8
  busy : Bits 4

end X86
