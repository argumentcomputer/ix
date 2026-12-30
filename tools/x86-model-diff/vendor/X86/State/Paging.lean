-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.State.Control
public import X86.State.GuestSpace

/-! The registers that address translation reads. SDM 3A 5.1, APM 2 5.1. -/

@[expose] public section
namespace X86

structure Paging where
  cr0 : Cr0
  cr3 : Cr3
  cr4 : Cr4
  efer : Efer
  pat : Bits 64
  (pkru pkrs : Bits 32)
  inGuest : Bool
  guest : GuestSpace

/-- Paging of 32-bit addresses through 8-byte entries. -/
def Paging.usesPae (r : Paging) : Bool := r.cr0.pg && r.cr4.pae && !r.efer.lma

/-- The current address space. -/
def Paging.pcid (r : Paging) : Bits 12 := if r.cr4.pcide then r.cr3.low else 0#12

/-- The index of the memory type of the root page table. -/
def Paging.rootType (r : Paging) : Nat :=
  if r.cr4.pcide || r.usesPae then 0 else r.cr3.cacheBits.toNat

def Paging.space (r : Paging) : Option GuestSpace := if r.inGuest then some r.guest else none

def Paging.nested (r : Paging) : Option NestedPaging := r.space.bind (·.nested)

def Paging.usesNpt (r : Paging) : Bool :=
  match r.nested with
  | some (.npt _ _) => true
  | _ => false

end X86
