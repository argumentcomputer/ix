-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Guest.NestedEntry

/-! Lookups in the second page table. AMD's has the format of the host's page tables; Intel's has
its own. SDM 3C 31.3, APM 2 15.25. -/

@[expose] public section
namespace X86

/-- What is known about the guest-physical addresses whose upper bits equal `tag`. -/
structure NestedWalk where
  owner : NestedOwner
  level : PageLevel
  tag : Nat
  permissions : Permissions
  readable : Bool
  result : WalkResult
  /-- The last entry read. -/
  last : PageEntry
  /-- The uses that have exited since the first entry was read. -/
  settled : List GuestUse
  /-- The guest that read the last entry, and the page of its interrupt controller. -/
  readerAsid : Bits 32
  apicPage : Option ApicPage

namespace NestedWalk

def start (owner : NestedOwner) (level : PageLevel) (found : WalkResult) : NestedWalk :=
  { owner := owner, level := level, tag := 0, permissions := ⟨true, true, true, true, true⟩
    readable := true, result := found, last := 0#64, settled := [], readerAsid := 0#32
    apicPage := none }

def rootOf (r : Paging) (s : GuestSpace) : NestedPaging → NestedWalk
  | .ept root c =>
    start (.ept root c) (if c.fiveLevels then .pml5 else .pml4) (.table ⟨root, 0, c.writeBack⟩)
  | .npt cr3 c =>
    let w := Walk.root { s.host.view r with cr3 := .ofBits cr3 }
    start (.npt s.asid c s.host) w.level w.result

/-- The walk that has read nothing, if there is a second table. -/
def root (r : Paging) : Option NestedWalk := r.space.bind fun s => s.nested.map (rootOf r s)

def shift (w : NestedWalk) : Nat :=
  match w.result with
  | .table _ => w.level.shift + w.level.indexBits
  | _ => w.level.shift

def failed (w : NestedWalk) : Bool :=
  match w.result with
  | .failed _ => true
  | _ => false

def covers (w : NestedWalk) (a : PAddr) : Bool := w.tag == a / 2 ^ w.shift

def entryAddress (w : NestedWalk) (table : PhysFrame) (a : PAddr) : PAddr :=
  table.base + w.level.entryBytes * (a / 2 ^ w.level.shift % 2 ^ w.level.indexBits)

def entry (w : NestedWalk) (table : PhysFrame) (a : PAddr) : Loc :=
  List.range' (w.entryAddress table a) w.level.entryBytes

def follow (w : NestedWalk) (cpu : CpuModel) (r : Paging) (e : PageEntry) :
    PageLevel × WalkResult :=
  match w.owner with
  | .ept _ c => c.follow cpu w.level e
  | .npt _ _ host =>
    if e.setsReservedAddress cpu then (w.level, .failed (reserved := true))
    else e.follow cpu (host.view r) w.level

def meet (w : NestedWalk) (e : PageEntry) : Permissions :=
  match w.owner with
  | .ept _ c => c.meet e w.permissions
  | .npt _ _ _ => w.permissions.meet e w.level

def next (w : NestedWalk) (cpu : CpuModel) (r : Paging) (a : PAddr) (e : PageEntry) : NestedWalk :=
  let x := e.trim w.level
  { owner := w.owner, tag := a / 2 ^ w.level.shift, permissions := w.meet x, last := x
    readable := w.readable && w.owner.readable x, settled := w.settled
    readerAsid := r.asid, apicPage := r.apicPage
    level := (w.follow cpu r x).1, result := (w.follow cpu r x).2 }

def accessed (w : NestedWalk) : NestedWalk :=
  { w with permissions.accessed := true }

def dirtied (w : NestedWalk) (page : Page) : NestedWalk :=
  { w.accessed with result := .page { page with dirty := true } }

/-- File the walk under `o` if that only turns EPT's flags off, which needs no flush.
SDM 3C 31.4.3.4. -/
def adopted (w : NestedWalk) (o : NestedOwner) : NestedWalk :=
  if w.owner == o || w.owner.withoutAccessedDirty != o then w else
  match w.result with
  | .page page => { w.dirtied page with owner := o }
  | _ => { w with owner := o }

def checksShadow (w : NestedWalk) : Bool :=
  match w.owner with
  | .ept _ c => c.shadowStacks
  | .npt _ c _ => c.sss

def shadow (w : NestedWalk) : Bool :=
  w.checksShadow && match w.owner with
    | .ept _ _ => EptEntry.shadowStack w.last
    | .npt _ _ _ =>
      let leaf := w.level == .pt || (w.last.large && [.pd, .pdpt].contains w.level)
      leaf && w.last.noExecute && !w.last.user

def userPage : GuestAccessKind → Bool
  | .page user _ _ => user
  | .largePage | .table | .direct => true

/-- AMD needs the user bit, unless GMET or SSS gives it another meaning. -/
def allowsRead (w : NestedWalk) : Bool :=
  match w.owner with
  | .ept _ _ => w.readable
  | .npt _ c _ => w.permissions.user || c.gmet || c.sss

def allowsFetch (w : NestedWalk) (userPage userMode : Bool) : Bool :=
  match w.owner with
  | .ept _ c => if c.modeBased && userPage then w.permissions.user else w.permissions.executable
  | .npt _ c _ =>
    w.permissions.executable && w.allowsRead && !(c.gmet && w.permissions.user && !userMode)

def takesFlags (w : NestedWalk) : Bool :=
  match w.owner with
  | .ept _ c => w.permissions.writableAbove && c.takesFlags w.level w.last
  | .npt _ _ _ => false

/-- SDM 3C 31.3.3.2, APM 2 15.25.7, 15.25.13 and 15.25.14. -/
def permits (w : NestedWalk) (x : GuestAccess) : Bool :=
  if x.access.isFetch then w.allowsFetch (userPage x.purpose) x.access.isUser
  else if x.access.isShadow && !x.access.isUser && w.checksShadow then
    w.readable && w.permissions.writableAbove && w.shadow
  else w.allowsRead &&
    (w.permissions.writable || !x.access.stores || (x.purpose.isTable && w.takesFlags))

def target (w : NestedWalk) (page : Page) (a : PAddr) : PAddr := page.base + a % 2 ^ w.level.shift

def endsOn (w : NestedWalk) (apic : Option ApicPage) (a : PAddr) : Bool :=
  match w.result with
  | .page page => apic == some (.host (w.target page a / pageBytes))
  | _ => false

/-- A guest's table on a small APIC-access page is never read. SDM 3C 32.4.6.1. -/
def tableOnApic (w : NestedWalk) (x : GuestAccess) : Bool :=
  x.purpose.isTable && w.level == .pt && w.endsOn w.apicPage x.address

def allows (w : NestedWalk) (x : GuestAccess) : Bool := w.permits x && !w.tableOnApic x

/-- The access may mark the page dirty. Under ROGPT that holds for a guest's table even if it is
read-only. -/
def setsDirty (w : NestedWalk) (x : GuestAccess) : Bool :=
  w.permits x || match w.owner with
    | .ept _ _ => false
    | .npt _ c _ => c.rogpt && x.purpose.isTable && w.allowsRead

def settle (w : NestedWalk) (site : GuestUse) : NestedWalk :=
  if w.covers (site.frame * pageBytes) then { w with settled := site :: w.settled } else w

/-- A violation does not recur (SDM 3C 31.4.3.4), yet what the walk allows may still be cached. -/
def faultCause (w : NestedWalk) (x : GuestAccess) (site : GuestUse) : Option NestedFaultCause :=
  if w.settled.contains site then none else
  match w.result with
  | .table _ => none
  | .failed reserved => some (if reserved then .misconfigured else .notPresent)
  | .page _ => if w.allows x then none else some (if w.permits x then .apicPage else .permissions)

def lacksFlag (w : NestedWalk) (x : GuestAccess) : Bool :=
  match w.result with
  | .table _ => w.owner.isEpt && !w.permissions.accessed
  | .page page => (w.owner.isEpt && !w.permissions.accessed) || (x.access.stores && !page.dirty)
  | .failed _ => false

def fault (w : NestedWalk) (x : GuestAccess) (cause : NestedFaultCause) : Translation :=
  .pageFault (.nested
    { target := x, cause := cause, shadow := w.shadow, suppressVe := some w.last.msb
      readable := w.readable, writable := w.permissions.writable
      executable := w.permissions.executable, user := w.permissions.user })

/-- The page that the walk lets the access use now. -/
def serves (w : NestedWalk) (x : GuestAccess) : Option Page :=
  match w.result with
  | .page page =>
    if w.permissions.accessed && w.allows x && (page.dirty || !x.access.stores) then some page
    else none
  | _ => none

def ignoresPat (w : NestedWalk) : Bool :=
  match w.owner with
  | .ept _ _ => EptEntry.ignoresPat w.last
  | .npt _ _ _ => false

def missesApic (w : NestedWalk) (r : Paging) : Bool :=
  w.level != .pt || (w.apicPage != r.apicPage &&
    ((w.readerAsid == r.asid && r.asid != 0#32) || r.space.any (·.sharesMisses)))

/-- The answer for a page that the walk `serves`. Large pages and older walks miss Intel's
APIC-access page. SDM 3C 31.3.7.2 and 32.4.5, APM 2 15.25.8, AMD erratum 1308. -/
def address (w : NestedWalk) (page : Page) (isRam : PAddr → Bool) (r : Paging) (x : GuestAccess) :
    Translation :=
  let a := w.target page x.address
  if r.onApicAccessPage a && !w.missesApic r then w.fault x .apicPage
  else if !isRam a then .unmodelled
  else if [r.apicPage, w.apicPage].any (·.any (·.redirects x)) then
    w.fault x (if w.apicPage == r.apicPage then .apicPage else .misplaced)
  else if !r.cr0.cd && page.writeBack && (x.type == writeBackType || w.ignoresPat) then .ok a
  else .unmodelled

/-- An address too wide for the table. SDM 3C 31.3.2. -/
def beyond (x : GuestAccess) : Translation :=
  .pageFault (.nested
    { target := x, cause := .notPresent, shadow := false, suppressVe := none
      readable := false, writable := false, executable := false, user := false })

/-- The guest-physical address through which code at `a` could be fetched, by the guest's user code
or its kernel. -/
def source (w : NestedWalk) (a : PAddr) : Option PAddr :=
  match w.result with
  | .page page =>
    if (w.allowsFetch (userPage := true) (userMode := true)
        || w.allowsFetch (userPage := false) (userMode := false))
      && page.base ≤ᵇ a && a <ᵇ page.base + 2 ^ w.level.shift
    then some (w.tag * 2 ^ w.level.shift + (a - page.base)) else none
  | _ => none

/-- Only a flush that spares nothing of the guest is sure to reach the second table.
SDM 3C 31.4.3, APM 2 15.16.1. -/
def droppedBy (w : NestedWalk) (v : TlbOp) : Bool :=
  match v, w.owner with
  | .dropFailedWalks, _ => w.failed || !w.permissions.accessed
  | .invept root, .ept own _ => root.all (· == own)
  | .flush f, .npt asid _ _ =>
    f.asids.has asid && f.nested == .bothTables && f.globals
      && f.pages.isNone && f.tables.isNone && f.pcid.isNone
  | _, _ => false

end NestedWalk
end X86
