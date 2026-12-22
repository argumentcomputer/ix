-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.State.Paging
public import X86.Config.Quirk
public import X86.Machine.PageEntry
public import X86.State.Translation

/-! Paging maps linear (virtual) addresses to physical ones through a radix tree in memory. CR3
points at the root; most tables have 512 eight-byte entries, indexed by nine address bits. An entry
gives the next table or a page, with rights. A `Walk` is a partial lookup, and `next` extends it
by one entry. SDM 3A 5.3 to 5.7, APM 2 5.2 to 5.6. -/

@[expose] public section
namespace X86

/-! ## Partial lookups -/

/-- Each field is true if it holds of every entry read so far. -/
structure Permissions where
  (writable user executable accessed : Bool)
  /-- Holds of every entry but the last. -/
  writableAbove : Bool

structure PhysFrame where
  base : PAddr
  /-- An index into the PAT register. -/
  type : Nat
  /-- The index named ordinary cached memory when the frame was found. -/
  writeBack : Bool

structure Page extends PhysFrame where
  /-- Shared by all address spaces. -/
  global : Bool
  /-- The page's own entry allows writes, whatever the entries above it say. -/
  writable : Bool
  dirty : Bool
  /-- Selects two bits of PKRU or PKRS that can deny access. -/
  key : Bits 4

inductive WalkResult
  | table (frame : PhysFrame)
  | page (page : Page)
  | failed (reserved : Bool)

/-- A 4 KiB piece of a page, for fetches or for data. Each may be cached on its own. -/
structure PagePart where
  number : Nat
  code : Bool
  deriving DecidableEq

/-- What is known about the addresses whose upper bits equal `tag`. -/
structure Walk where
  /-- The address space it was made in. -/
  pcid : Bits 12
  /-- The level of the table found, or else of the last table read. -/
  level : PageLevel
  tag : Nat
  permissions : Permissions
  result : WalkResult
  /-- The parts that page faults have dropped. -/
  dropped : List PagePart
  /-- A shootdown has dropped it, yet it may be used until the shootdown ends. -/
  stale : Bool
  /-- The parts for which a lookup failed while it, or a walk above it, was held. -/
  failures : List PagePart

/-! ## Rights -/

def Permissions.meet (g : Permissions) (e : PageEntry) (level : PageLevel) : Permissions :=
  if level == .paePdpt then g else
  { writable := g.writable && e.writable, user := g.user && e.user
    executable := g.executable && !e.noExecute
    accessed := g.accessed && e.accessed, writableAbove := g.writable }

def checksWrite (r : Paging) (acc : Access) : Bool := acc.stores && (acc.isUser || r.cr0.wp)

/-- Whether the kernel is barred from user pages. -/
def guardsUserPages (r : Paging) (acc : Access) : Bool :=
  if acc.isFetch then r.cr4.smep else r.cr4.smap && acc.privilege != .supervisor (ac := true)

def Permissions.deny (g : Permissions) (r : Paging) (acc : Access) : Bool :=
  (if acc.isUser then !g.user else g.user && guardsUserPages r acc)
    || (checksWrite r acc && !g.writable)
    || (acc.isFetch && !g.executable)

/-- A shadow-stack page is dirty, and read-only by its last entry alone. -/
def Permissions.denyShadow (g : Permissions) (dirty : Bool) (acc : Access) : Bool :=
  g.user != acc.isUser || g.writable || !g.writableAbove || !dirty

def Permissions.keyDenies (g : Permissions) (key : Bits 4) (r : Paging) (acc : Access) : Bool :=
  let disabled := Bits.lane (if g.user then r.pkru else r.pkrs) 2 key.toNat
  (if g.user then r.cr4.pke else r.cr4.pks) && r.efer.lma && !acc.isFetch
    && (disabled.bit 0 || (checksWrite r acc && disabled.bit 1))

/-! ## Memory types -/

/-- The PAT value for ordinary cached memory. -/
abbrev writeBackType : Byte := 6#8

/-- Looks the index up in the PAT register. SDM 3A 14.12. -/
def PhysFrame.typed (r : Paging) (base : PAddr) (type : Nat) : PhysFrame :=
  { base := base, type := type, writeBack := !r.cr0.cd && Bits.lane r.pat 8 type == writeBackType }

/-- The same frame, if its index no longer names ordinary cached memory. -/
def PhysFrame.retyped (f : PhysFrame) (r : Paging) : Option PhysFrame :=
  let now := typed r f.base f.type
  if f.writeBack && !now.writeBack then some now else none

def WalkResult.retyped (r : Paging) : WalkResult → Option WalkResult
  | .table frame => (frame.retyped r).map .table
  | .page leaf =>
    (leaf.toPhysFrame.retyped r).map fun frame => .page { leaf with toPhysFrame := frame }
  | .failed _ => none

/-! ## Reading one entry -/

def PageLevel.allowsLarge (cpu : CpuModel) : PageLevel → Bool
  | .pd => true
  | .pdpt => cpu.has .page1gb
  | _ => false

def PageEntry.isLarge (e : PageEntry) (r : Paging) (level : PageLevel) : Bool :=
  e.large && (r.cr4.pse || !level.is32)

def PageEntry.reserved32 (e : PageEntry) (cpu : CpuModel) (r : Paging) (level : PageLevel) : Bool :=
  let width := if cpu.has .pse36 then cpu.physBits else 32
  level == .pd32 && e.isLarge r level && (e.bit 21 || 2 ^ width ≤ᵇ e.pageBase level)

/-- Bits 1, 2, 5 to 8 and 63. SDM 3A 5.4.1. -/
abbrev pdpteReserved : PageEntry := 0x80000000000001E6#64

/-- The entry sets a bit that must be zero. In the 8-byte entry of a large page, these include the
bits from 13 up to the start of its address. -/
def PageEntry.hasReservedBit (e : PageEntry) (cpu : CpuModel) (r : Paging) (level : PageLevel) :
    Bool :=
  if level.is32 then e.reserved32 cpu r level else
  e.frame cpu.physBits != 0
    || (!r.efer.lma && e.field 52 11 != 0)
    || (level == .paePdpt && e &&& pdpteReserved != 0#64)
    || (e.noExecute && !r.efer.nxe)
    || (level != .pt && e.large && (!level.allowsLarge cpu || e.frame 13 != e.frame level.shift))
    || ((level == .pml4 || level == .pml5) && e.global && cpu.hasQuirk .topLevelGlobalReserved)

def PageEntry.page (e : PageEntry) (r : Paging) (level : PageLevel) : Page :=
  { toPhysFrame := .typed r (e.pageBase level) (e.pageType level)
    global := e.global && r.cr4.pge, writable := e.writable, dirty := e.dirty, key := e.key }

/-- Where an entry of a table at `level` leads. -/
def PageEntry.follow (e : PageEntry) (cpu : CpuModel) (r : Paging) (level : PageLevel) :
    PageLevel × WalkResult :=
  if !e.present then (level, .failed (reserved := false))
  else if e.hasReservedBit cpu r level then (level, .failed (reserved := true))
  else match level.below, e.isLarge r level with
    | some lower, false => (lower, .table (.typed r (e.frame 12) e.tableType))
    | _, _ => (level, .page (e.page r level))

namespace Walk

/-! ## Walking -/

def tagOf (r : Paging) (la : Bits 64) (shift : Nat) : Nat :=
  Bits.field la shift ((if r.efer.lma then r.cr4.linearBits else 32) - shift)

def topLevel (r : Paging) : PageLevel :=
  if r.efer.lma then (if r.cr4.la57 then .pml5 else .pml4)
  else if r.cr4.pae then .paePdpt else .pd32

def topTable (r : Paging) : PAddr :=
  match topLevel r with
  | .paePdpt => r.cr3.toBits.field 5 27 * 32
  | .pd32 => r.cr3.frame.field 0 20 * pageBytes
  | _ => r.cr3.frame.toNat * pageBytes

/-- The walk that has read nothing. -/
def root (r : Paging) : Walk :=
  { pcid := r.pcid, level := topLevel r, tag := 0
    permissions := ⟨true, true, true, true, true⟩
    result := .table (.typed r (topTable r) r.rootType)
    dropped := [], stale := false, failures := [] }

/-- The address of the next entry to read for `la`. -/
def entryAddress (w : Walk) (table : PhysFrame) (la : Bits 64) : PAddr :=
  table.base + w.level.entryBytes * Bits.field la w.level.shift w.level.indexBits

def entry (w : Walk) (table : PhysFrame) (la : Bits 64) : Loc :=
  List.range' (w.entryAddress table la) w.level.entryBytes

def next (w : Walk) (cpu : CpuModel) (r : Paging) (la : Bits 64) (e : PageEntry) : Walk :=
  let x := e.trim w.level
  { pcid := w.pcid, tag := tagOf r la w.level.shift, permissions := w.permissions.meet x w.level
    level := (x.follow cpu r w.level).1, result := (x.follow cpu r w.level).2
    dropped := [], stale := false, failures := w.failures }

/-! ## What a walk answers -/

/-- The walk covers `2 ^ shift` bytes. -/
def shift (w : Walk) : Nat :=
  match w.result with
  | .table _ => w.level.shift + w.level.indexBits
  | _ => w.level.shift

def global (w : Walk) : Bool :=
  match w.result with
  | .page page => page.global
  | _ => false

def failed (w : Walk) : Bool :=
  match w.result with
  | .failed _ => true
  | _ => false

def current (w : Walk) (r : Paging) : Bool := w.global || w.pcid == r.pcid

def covers (w : Walk) (r : Paging) (la : Bits 64) : Bool :=
  w.current r && w.tag == tagOf r la w.shift

/-- Why the walk refuses the access, if it does. -/
def faultCause (w : Walk) (r : Paging) (acc : Access) : Option PageFaultCause :=
  match w.result with
  | .table _ => none
  | .failed reserved => some (if reserved then .reservedBit else .notPresent)
  | .page page =>
    let denied :=
      if acc.isShadow then w.permissions.denyShadow page.dirty acc else w.permissions.deny r acc
    if w.permissions.keyDenies page.key r acc then some .protectionKey
    else if denied then some .permissions
    else none

def permits (w : Walk) (r : Paging) (acc : Access) : Bool :=
  w.permissions.accessed && (w.faultCause r acc).isNone

def target (w : Walk) (page : Page) (la : Bits 64) : PAddr :=
  page.base + Bits.field la 0 w.level.shift

def address (w : Walk) (page : Page) (isRam : PAddr → Bool) (la : Bits 64) : Translation :=
  let a := w.target page la
  if page.writeBack && isRam a then .ok a else .unmodelled

/-- Code at physical address `a` could be fetched through this walk, at some privilege level. The
entries need not be marked accessed yet. -/
def executes (w : Walk) (r : Paging) (a : PAddr) : Bool :=
  match w.result with
  | .page page =>
    w.current r && w.permissions.executable
      && page.base ≤ᵇ a && a <ᵇ page.base + 2 ^ w.level.shift
  | _ => false

/-! ## Caching and invalidation -/

def part (r : Paging) (la : Bits 64) (acc : Access) : PagePart := ⟨tagOf r la 12, acc.isFetch⟩

def keeps (w : Walk) (x : PagePart) : Bool := !w.dropped.contains x

/-- What is left without one part. Only pages are cached in parts. -/
def without (w : Walk) (x : PagePart) : Option Walk :=
  match w.result with
  | .page _ => some { w with dropped := x :: w.dropped }
  | _ => none

/-- What stays of a dropped walk until the shootdown ends. -/
def lingering (w : Walk) : Option Walk :=
  match w.result with
  | .page _ => some { w with stale := true }
  | _ => none

/-- A copy that follows the current EFER.NXE and PAT register, if they make the walk executable
or its memory no longer write-back. SDM 3A 5.9.3 and 5.10.2.2. -/
def reread (w : Walk) (r : Paging) : Option Walk :=
  let now := { w with permissions.executable := w.permissions.executable || !r.efer.nxe }
  match w.result.retyped r with
  | some x => some { now with result := x }
  | none => if w.permissions.executable || r.efer.nxe then none else some now

/-- A copy of a `paePdpt` entry, present or not. It may last until CR3 is loaded, and may also be
read again at any time. SDM 3A 5.4.1, APM 2 5.5.3 and 15.25.10. -/
def pinned (w : Walk) (r : Paging) : Bool :=
  r.usesPae && w.shift == PageLevel.paePdpt.shift && !r.usesNpt

/-- A page fault concerns the unpinned walks for its address that keep the part, but not a global
page from another context that allows the access. -/
def faultedBy (w : Walk) (r : Paging) (la : Bits 64) (acc : Access) : Bool :=
  !w.pinned r && w.covers r la && w.keeps (part r la acc)
    && (w.pcid == r.pcid || (w.faultCause r acc).isSome)

/-- The walk for top entry `k`, which was checked when it was loaded. -/
def ofPdpte (r : Paging) (e : PageEntry) (k : Nat) : Walk :=
  if e.present
  then { root r with level := .pd, tag := k, result := .table (.typed r (e.frame 12) e.tableType) }
  else { root r with tag := k, result := .failed (reserved := false) }

/-- The paging mode can translate the address. -/
def translatable (r : Paging) (la : Bits 64) : Bool :=
  if r.efer.lma then canonicalAt r.cr4.linearBits la else la >>> 32 == 0#64

/-- The walk is in a context that `f` names, and covers one of the addresses. -/
def among (w : Walk) (r : Paging) (f : TlbFlush) (addresses : Option (List (Bits 64))) : Bool :=
  (if w.global then f.globals else f.pcid.all (· == w.pcid))
    && addresses.all (·.any fun la => translatable r la && w.tag == tagOf r la w.shift)

/-- Besides the page at `la`, INVLPG matches the current PCID's walks that did not reach a page, or
with AMD's EFER.TCE only those for `la`. SDM 3A 5.10.4.1, APM 2 5.5.3. -/
def matchedBy (w : Walk) (r : Paging) (v : TlbOp) : Bool :=
  match v, w.result with
  | .invlpg la, .page _ => w.covers r la
  | .invlpg la, _ => if r.efer.tce then w.covers r la else w.pcid == r.pcid
  | .invpcidAddress pcid la, _ => !w.global && w.pcid == pcid && w.tag == tagOf r la w.shift
  | .invpcidContext pcid, _ => !w.global && w.pcid == pcid
  | .flush f, .page _ => w.among r f f.pages && (f.widePages || w.level != .pd32)
  | .flush f, _ => w.among r f f.tables
  | .dropAllButGlobal, _ => !w.global
  | .dropAll, _ => true
  | .dropFailedWalks, _ => w.failed || !w.permissions.accessed
  | .dropPdptes, _ | .addPdptes _, _ | .newControls, _ | .invept _, _ | .vmEntry, _
  | .settle _, _ | .faulted _ _, _ => false

def droppedBy (w : Walk) (r : Paging) : TlbOp → Bool
  | .dropPdptes => w.pinned r
  | v => !w.pinned r && w.matchedBy r v

end Walk
end X86
