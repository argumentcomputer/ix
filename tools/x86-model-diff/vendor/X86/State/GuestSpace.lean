-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Bits

/-! The address space of a guest: the ASID of its cached translations and the second page table, if
any, which maps the guest's physical addresses to real ones. SDM 3C 31.1 and 31.3, APM 2 15.16 and
15.25. -/

@[expose] public section
namespace X86

/-- The host's paging controls, as they were at entry. -/
structure HostPaging where
  (lma la57 pae pse nxe cd : Bool)
  pat : Bits 64
  deriving DecidableEq

def HostPaging.sameMode (a b : HostPaging) : Bool :=
  a.lma == b.lma && a.la57 == b.la57 && a.pae == b.pae

structure EptControls where
  /-- From the EPT pointer: five levels, accessed and dirty flags, checks of the kernel's shadow
  stacks, and write-back tables. -/
  (fiveLevels accessedDirty shadowStacks writeBack : Bool)
  /-- Separate execute permissions for user and kernel pages. -/
  modeBased : Bool
  /-- A separate permission to set flags in the guest's tables. -/
  pagingWrite : Bool
  /-- What the processor supports. -/
  (executeOnly pages2m pages1g : Bool)
  deriving DecidableEq

structure NptControls where
  /-- Read-only guest page tables (ROGPT), the guest-mode execute trap (GMET), which stops the
  kernel from running user pages, and checks of supervisor shadow stacks (SSS). -/
  (rogpt gmet sss : Bool)
  deriving DecidableEq

/-- The second page table. -/
inductive NestedPaging
  | ept (root : Nat) (controls : EptControls)
  | npt (cr3 : Bits 64) (controls : NptControls)
  deriving DecidableEq

/-- One use of a guest-physical page: by whom, through which linear page, and whether for code. -/
structure GuestUse where
  asid : Bits 32
  eptRoot : Option Nat
  pcid : Bits 12
  linear : Option Nat
  code : Bool
  frame : Nat
  deriving DecidableEq

/-- The page that stands for a guest's interrupt controller, by its number before or after the
second table. SDM 3C 32.4, APM 2 15.29.3. -/
inductive ApicPage
  | guest (frame backing : Nat)
  | host (frame : Nat)
  deriving DecidableEq

structure GuestSpace where
  /-- The ASID, or on Intel the VPID. -/
  asid : Bits 32
  nested : Option NestedPaging
  host : HostPaging
  /-- The top entries of PAE paging as last loaded, under EPT. -/
  pdptes : List (Bits 64)
  /-- How many pages may still be logged as dirty, counted at entry, if they are logged. -/
  logRoom : Option Nat
  /-- The use that the second table refused, until the exit is over. -/
  refused : Option GuestUse
  apicPage : Option ApicPage
  /-- Walks made under other ASIDs may miss `apicPage` too. -/
  sharesMisses : Bool
  deriving DecidableEq

def GuestSpace.blank : GuestSpace :=
  { asid := 0#32, nested := none, host := ⟨false, false, false, false, false, false, 0#64⟩
    pdptes := [], logRoom := none, refused := none, apicPage := none, sharesMisses := false }

end X86
