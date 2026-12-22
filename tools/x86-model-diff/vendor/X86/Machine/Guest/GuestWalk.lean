-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Tlb
public import X86.Machine.Guest.NestedWalk

/-! Walks of a guest's own tables: whose they are, and what they need of the second table. -/

@[expose] public section
namespace X86

/-- What a guest's walk is filed under, with the mode it was made in. -/
structure WalkOwner where
  asid : Bits 32
  eptRoot : Option PAddr
  /-- There is a second table. -/
  nested : Bool
  /-- The top level, or nothing if paging was off. -/
  mode : Option PageLevel
  /-- The page of the interrupt controller, without a second table. -/
  apicPage : Option ApicPage
  deriving DecidableEq

/-- An access that a lookup makes through the second table, and whether it is the last. -/
structure NestedAccess where
  target : GuestAccess
  final : Bool

/-- The walks that lead to a page. A guest may have paging off, or no second table. -/
structure WalkPair where
  first : Option Walk
  second : Option NestedWalk

def WalkPair.permits (x : WalkPair) (r : Paging) (acc : Access) : Bool :=
  let purpose := GuestAccessKind.page (x.first.all (·.permissions.user)) true true
  x.first.all (·.permits r acc) && x.second.all (·.allows ⟨0, acc, purpose, writeBackType⟩)

def NestedPaging.eptRoot : NestedPaging → Option PAddr
  | .ept root _ => some root
  | .npt _ _ => none

def Paging.usesEpt (r : Paging) : Bool := (r.nested.bind (·.eptRoot)).isSome

/-- The top entries of PAE paging come from registers only. SDM 3C 31.3.1. -/
def Paging.holdsPdptes (r : Paging) : Bool := r.usesEpt && r.usesPae

def Paging.owner (r : Paging) : WalkOwner :=
  { asid := r.asid, eptRoot := r.nested.bind (·.eptRoot), nested := r.nested.isSome
    mode := if r.cr0.pg then some (Walk.topLevel r) else none
    apicPage := r.apicPage.filter fun _ => r.nested.isNone }

def Lookup.site (q : Lookup) (r : Paging) (a : PAddr) : GuestUse :=
  { asid := r.asid, eptRoot := r.owner.eptRoot, pcid := r.pcid
    linear := q.linear?.map (·.1.toNat / pageBytes), code := q.linear?.any (·.2.isFetch)
    frame := a / pageBytes }

def WalkOwner.sameKey (a b : WalkOwner) : Bool := a.asid == b.asid && a.eptRoot == b.eptRoot

/-- Registers in which addresses are as wide as in the owner's mode. -/
def WalkOwner.view (o : WalkOwner) (r : Paging) : Paging :=
  { r with efer.lma := o.mode == some .pml4 || o.mode == some .pml5
           cr4.la57 := o.mode == some .pml5 }

def WalkOwner.reachedBy (o : WalkOwner) (r : Paging) : TlbOp → Bool
  | .flush f =>
    f.asids.has o.asid && (!o.nested || f.nested != .nothing) && (o.mode.isSome || f.pages.isNone)
  | _ => o.asid == r.asid && o.mode.isSome

/-- Only the running guest's top entries are pinned. SDM 3C 31.4.3.1, APM 2 15.16.1. -/
def WalkOwner.drops (o : WalkOwner) (w : Walk) (r : Paging) : TlbOp → Bool
  | .invept root => o.eptRoot.any fun own => root.all (· == own)
  | .newControls => o.asid == r.asid && o.mode.isNone && r.cr0.pg
  | v => o.reachedBy r v &&
    if r.inGuest && o == r.owner then w.droppedBy r v else w.matchedBy (o.view r) v

/-- Whether reading a guest's table counts as a write. SDM 3C 31.3.5, APM 2 15.25.5. -/
def NestedPaging.readsAsWrite : NestedPaging → Bool
  | .ept _ c => c.accessedDirty
  | .npt _ c => !c.rogpt

/-- Write-back if it was so when found, else the type that its PAT index now selects, with
uncached in place of write-back. -/
def PhysFrame.patType (f : PhysFrame) (r : Paging) : Byte :=
  let now := Bits.lane r.pat 8 f.type
  if f.writeBack then writeBackType else if now == writeBackType then 0#8 else now

def GuestAccess.ofTable (r : Paging) (a : PAddr) (marks : Bool) (type : Byte) : GuestAccess :=
  let kind := if marks || r.nested.any (·.readsAsWrite) then AccessKind.write else .read
  ⟨a, ⟨kind, .user, .b64⟩, .table, type⟩

/-- The entry that gave `w` lacks a flag that the access needs. -/
def Walk.unmarked (w : Walk) (r : Paging) (acc : Access) : Bool :=
  match w.result with
  | .table _ => !w.permissions.accessed
  | .page page =>
    (w.faultCause r acc).isNone && (!w.permissions.accessed || (acc.needsDirty && !page.dirty))
  | .failed _ => false

def Walk.isCleanPage (w : Walk) : Bool :=
  match w.result with
  | .page page => !page.dirty
  | _ => false

/-- A page whose accessed or dirty flag is clear. -/
def Walk.lacksFlag (w : Walk) : Bool :=
  match w.result with
  | .page page => !(page.dirty && w.permissions.accessed)
  | _ => false

def Walk.endsOnApic (w : Walk) (r : Paging) : Bool :=
  match w.result with
  | .page page => r.onApicAccessPage page.base
  | _ => false

/-- Under EPT, an exit drops the clean page of its linear address. SDM 3C 31.4.3.1. -/
def WalkOwner.settle (o : WalkOwner) (w : Walk) (r : Paging) (site : GuestUse) : Walk :=
  let la := Bits.ofNat 64 (site.linear.getD 0 * pageBytes)
  if site.linear.isSome && o.eptRoot.isSome && o.eptRoot == site.eptRoot && o.asid == site.asid
    && (w.global || w.pcid == site.pcid) && w.isCleanPage
    && w.tag == Walk.tagOf (o.view r) la w.shift
  then { w with dropped := ⟨Walk.tagOf (o.view r) la 12, site.code⟩ :: w.dropped } else w

/-- The access through the second table that the walk needs next. Under EPT a page may fault in the
second table before its own flags are set. -/
def Walk.nestedAccess (w : Walk) (cpu : CpuModel) (r : Paging) (la : Bits 64) (acc : Access) :
    Option NestedAccess :=
  match w.result with
  | .table table =>
    if r.holdsPdptes && w.level == .paePdpt then none
    else some ⟨.ofTable r (w.entryAddress table la) (marks := false) (table.patType r), false⟩
  | .page page =>
    let purpose := if r.nested.isNone && w.shift != 12 then GuestAccessKind.largePage
      else .page w.permissions.user w.permissions.writable w.permissions.executable
    let marked :=
      w.permissions.accessed && (page.dirty || !acc.needsDirty || Tlb.staysClean cpu page)
    if w.keeps (part r la acc) && (w.faultCause r acc).isNone && (marked || r.usesEpt)
    then some ⟨⟨w.target page la, acc, purpose, page.patType r⟩, marked⟩ else none
  | .failed _ => none

def MemEvent.moved (f : PAddr → PAddr) : MemEvent → MemEvent
  | .walkRead faults bytes => .walkRead faults (bytes.map fun x => (f x.1, x.2))
  | .walkUpdate changes => .walkUpdate (changes.map fun x => { x with addr := f x.addr })
  | e => e

def MemEvent.tableAccess (r : Paging) : MemEvent → GuestAccess
  | .walkUpdate changes => .ofTable r ((changes.map (·.addr)).headD 0) (marks := true) writeBackType
  | .walkRead _ bytes => .ofTable r (bytes.loc.headD 0) (marks := false) writeBackType
  | _ => .ofTable r 0 (marks := false) writeBackType

/-- The answer reaches the page, so it waits for the guest's own flags. SDM 3C 32.4.1. -/
def Translation.reachesPage : Translation → Bool
  | .ok _ => true
  | .pageFault (.nested f) => f.reachesApic
  | _ => false

def Translation.isPageFault : Translation → Bool
  | .pageFault _ => true
  | _ => false

/-- A table that is read may be written next. -/
def GuestAccess.asWrite (x : GuestAccess) (r : Paging) : GuestAccess :=
  if x.purpose.isTable then GuestAccess.ofTable r x.address (marks := true) writeBackType else x

end X86
