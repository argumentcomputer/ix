-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Config.Config
public import X86.Base.Size
public import X86.State.GuestSpace

/-! Programs use linear (virtual) addresses. Translation maps one to a physical address or
refuses with a page fault. Processors cache translations until told to invalidate them. -/

@[expose] public section
namespace X86

/-! ## Accesses -/

inductive AccessKind
  | read | write | execute | shadowRead | shadowWrite
  deriving DecidableEq

inductive Privilege
  | user
  /-- With the AC flag set, CR4.SMAP does not keep its data accesses from user pages. -/
  | supervisor (ac : Bool)
  /-- A supervisor access the processor makes for itself, such as to a descriptor table. -/
  | implicit
  deriving DecidableEq

structure Access where
  kind : AccessKind
  privilege : Privilege
  /-- The width at which the addresses of its bytes wrap. -/
  width : Size32Up
  deriving DecidableEq

/-- An ordinary write needs a dirty page. A shadow-stack page is dirty already. -/
def Access.needsDirty (a : Access) : Bool := a.kind == .write

def Access.isFetch (a : Access) : Bool := a.kind == .execute
def Access.isShadow (a : Access) : Bool := a.kind == .shadowRead || a.kind == .shadowWrite
def Access.stores (a : Access) : Bool := a.kind == .write || a.kind == .shadowWrite
def Access.isUser (a : Access) : Bool := a.privilege == .user

/-- An address to translate. -/
inductive Lookup
  | linear (la : Bits 64) (acc : Access)
  | physical (a : PAddr) (kind : AccessKind)

def Lookup.linear? : Lookup → Option (Bits 64 × Access)
  | .linear la acc => some (la, acc)
  | .physical _ _ => none

/-! ## Faults in the host's tables for a guest -/

/-- Why a guest-physical address is used. -/
inductive GuestAccessKind
  /-- It is the translation of a linear address, whose page has these permissions in the guest. -/
  | page (user writable executable : Bool)
  /-- As `page`, in a large page and with no second table. -/
  | largePage
  /-- It holds an entry of the guest's page tables. -/
  | table
  /-- No linear address is involved. -/
  | direct
  deriving DecidableEq

structure GuestAccess where
  address : PAddr
  access : Access
  purpose : GuestAccessKind
  /-- The memory type that the guest asks for, as a PAT value. -/
  type : Byte
  deriving DecidableEq

inductive NestedFaultCause
  | notPresent | misconfigured | permissions
  /-- A flag must be set, and the log of dirty pages is full. -/
  | logFull
  /-- A misplaced table, or a misplaced or unflushed controller page: stuck. -/
  | misplaced
  /-- The access is allowed, but is to the page of the guest's interrupt controller. -/
  | apicPage
  /-- The instruction has used up the time that the host allows. -/
  | timedOut
  deriving DecidableEq

/-- A refusal by the second page table. SDM 3C 30.2.1, APM 2 15.25.6. -/
structure NestedFault where
  target : GuestAccess
  cause : NestedFaultCause
  /-- What every entry read allows. `user` is Intel's right to execute user pages. -/
  (readable writable executable user : Bool)
  /-- The page is marked for the kernel's shadow stacks. -/
  shadow : Bool
  /-- Bit 63 of the last entry read, if any. -/
  suppressVe : Option Bool
  deriving DecidableEq

/-! ## Answers to a translation -/

inductive PageFaultCause
  | notPresent | reservedBit | permissions | protectionKey | notEnclave
  /-- By the host's tables for a guest. It unwinds like a page fault and then exits. -/
  | nested (fault : NestedFault)
  deriving DecidableEq

inductive Translation
  | ok (a : PAddr)
  | pageFault (cause : PageFaultCause)
  | unmodelled

/-! ## Invalidation -/

/-- A set of ASIDs, or on Intel VPIDs. The host has 0. -/
inductive Asids
  | all | allButZero
  | only (asid : Bits 32)
  deriving DecidableEq

def Asids.has (asid : Bits 32) : Asids → Bool
  | .all => true
  | .allButZero => asid != 0#32
  | .only x => x == asid

/-- What a flush does to a guest that has a second page table. -/
inductive NestedReach
  | nothing | guestTables | bothTables
  deriving DecidableEq

/-- What to drop in address spaces chosen by ASID. `none` matches everything. -/
structure TlbFlush where
  /-- Addresses whose pages go, and addresses whose cached tables go. -/
  (pages tables : Option (List (Bits 64)))
  pcid : Option (Bits 12)
  globals : Bool
  /-- Whether 4 MiB pages go. -/
  widePages : Bool
  asids : Asids
  nested : NestedReach
  deriving DecidableEq

/-- A change to the cached translations. -/
inductive TlbOp
  /-- One address of the current context (address space), even if its page is global. -/
  | invlpg (la : Bits 64)
  /-- One address of a context, unless its page is global. -/
  | invpcidAddress (pcid : Bits 12) (la : Bits 64)
  /-- One context, except global pages. -/
  | invpcidContext (pcid : Bits 12)
  | flush (f : TlbFlush)
  | dropAllButGlobal
  | dropAll
  /-- Lookups that failed, or that used an entry not yet marked accessed. -/
  | dropFailedWalks
  /-- Copies of the top entries of PAE paging, which the operations above keep. -/
  | dropPdptes
  /-- Adds copies of the top entries, as they were loaded. -/
  | addPdptes (top : List (Bits 64))
  /-- Adds copies that follow the new EFER.NXE and PAT register. -/
  | newControls
  /-- What a page fault drops when it is raised. -/
  | faulted (la : Bits 64) (acc : Access)
  /-- All that came from one EPT root, or from any. -/
  | invept (root : Option PAddr)
  /-- A guest starts to run: `dropFailedWalks` and `dropPdptes`. Its other walks then follow the
  controls and the APIC page that it enters with. -/
  | vmEntry
  /-- What is held does not refuse this use again. -/
  | settle (site : GuestUse)

end X86
