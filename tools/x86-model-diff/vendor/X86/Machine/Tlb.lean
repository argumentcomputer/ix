-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Memory
public import X86.Machine.Walk

/-! A processor remembers page lookups and may use them after the tables change, until software
invalidates them. Finished lookups (the TLB), cached upper levels and lookups in progress are one
list of walks. The processor also writes the tables: it sets an entry's accessed flag before
using it and its dirty flag before a write. SDM 3A 5.8 and 5.10, APM 2 5.4.2 and 5.5. -/

@[expose] public section
namespace X86

abbrev Tlb := List Walk

namespace Tlb

/-! ## Held walks -/

/-- A failed lookup is noted in the walks that it concerns. Only `afterFault` drops them for it. -/
def noteFault (t : Tlb) (r : Paging) (la : Bits 64) (acc : Access) : Tlb :=
  let x := Walk.part r la acc
  t.map fun w =>
    if w.faultedBy r la acc then { w with failures := x :: w.failures.erase x } else w

/-- A page fault that is raised drops the walks that noted it (SDM 3A 5.10.4.1, APM 2 5.5.3). Chips
may keep every part of a page but the one that faulted. -/
def afterFault (t : Tlb) (r : Paging) (la : Bits 64) (acc : Access) : Tlb :=
  let x := Walk.part r la acc
  t.filterMap fun w =>
    if w.faultedBy r la acc && w.failures.contains x then w.without x else some w

def change (t : Tlb) (r : Paging) : TlbOp → Tlb
  | .newControls => t ++ t.filterMap (·.reread r)
  | .addPdptes top => t ++ top.zipIdx.map fun x => .ofPdpte r x.1 x.2
  | .faulted la acc => t.afterFault r la acc
  | v => t.filter fun w => !w.droppedBy r v

/-- The walks usable for `la`. -/
def lookup (t : Tlb) (r : Paging) (la : Bits 64) : List Walk :=
  if r.cr0.pg then (Walk.root r :: t).filter (·.covers r la) else []

/-- A cached walk lets code run at this address, or paging is off. -/
def executable (t : Tlb) (isRam : PAddr → Bool) (r : Paging) (a : PAddr) : Bool :=
  isRam a && (!r.cr0.pg || t.any (·.executes r a))

/-- The entries that a walk for `la` may read next, with their levels. -/
def entries (t : Tlb) (r : Paging) (la : Bits 64) : List (PAddr × PageLevel) :=
  (t.lookup r la).filterMap fun w =>
    match w.result with
    | .table table => some (w.entryAddress table la, w.level)
    | _ => none

/-- Finished walks for `la`, and the cacheable addresses to which they lead. -/
def targets (t : Tlb) (r : Paging) (la : Bits 64) : List (Walk × PAddr) :=
  (t.lookup r la).filterMap fun w =>
    match w.result with
    | .page page =>
      if w.permissions.accessed && page.writeBack then some (w, w.target page la) else none
    | _ => none

/-! ## Walking and translating -/

def read (faults : Bool) (loc : Loc) (e : PageEntry) : MemEvent := .walkRead faults (loc.place e)

def markEvent (loc : Loc) (e : PageEntry) (f : PageEntry → PageEntry) : MemEvent :=
  .walkUpdate (loc.change e (f e))

variable (p : Profile) (cpu : CpuModel) (r : Paging) (t : Tlb) in
/-- At any time and for any address, the walker may read the entry below a table it holds, or
mark that entry accessed. -/
inductive Fill : MemEvent → Tlb → Prop
  | extend (w : Walk) (table : PhysFrame) (la : Bits 64) (e : PageEntry)
      (held : w ∈ t.lookup r la) (reached : w.result = .table table)
      (valid : (w.next cpu r la e).failed = false) :
      Fill (read (faults := false) (w.entry table la) e) (w.next cpu r la e :: t)
  | setAccessed (w : Walk) (table : PhysFrame) (la : Bits 64) (e : PageEntry)
      (held : w ∈ t.lookup r la) (reached : w.result = .table table)
      (valid : (w.next cpu r la e).failed = false)
      (above : w.permissions.accessed)
      (clear : (w.next cpu r la e).permissions.accessed = false) :
      Fill (markEvent (w.entry table la) e PageEntry.setAccessed)
        (w.next cpu r la e.setAccessed :: t)
  /-- As `extend`, but the entry fails the walk and the failed walk is kept. It needs
  `earlyWalkFault` unless `w.level` is `.paePdpt`. -/
  | failEarly (w : Walk) (table : PhysFrame) (la : Bits 64) (e : PageEntry)
      (allowed : p.allows .earlyWalkFault || w.level == .paePdpt)
      (held : w ∈ t.lookup r la) (reached : w.result = .table table)
      (invalid : (w.next cpu r la e).failed) :
      Fill (read (faults := false) (w.entry table la) e) (w.next cpu r la e :: t)

def unpagedAddress (isRam : PAddr → Bool) (r : Paging) (la : Bits 64) : Translation :=
  if !r.cr0.cd && isRam la.toNat then .ok la.toNat else .unmodelled

/-- An Intel processor with CET marks no read-only entry while CR0.WP is set. SDM 3A 5.8. -/
def sparesReadOnly (cpu : CpuModel) : Bool :=
  cpu.hasQuirk .readOnlyStaysClean && (cpu.has .cetSs || cpu.has .cetIbt)

/-- On a processor that `sparesReadOnly`, a write that a clear CR0.WP lets through need not mark a
read-only page. -/
def staysClean (cpu : CpuModel) (page : Page) : Bool := sparesReadOnly cpu && !page.writable

variable (p : Profile) (cpu : CpuModel) (isRam : PAddr → Bool) (r : Paging) (la : Bits 64)
    (acc : Access) (t : Tlb) in
/-- Answers to a request to translate `la`. -/
inductive Translate : Option MemEvent → Translation → Tlb → Prop
  | unpaged (off : r.cr0.pg = false) : Translate none (unpagedAddress isRam r la) t
  /-- A held table is not in write-back RAM. It may be on the path to any address, since `Fill` may
  read it. SDM 3A 5.10.3.1, APM 2 5.5.3. -/
  | tableOutsideRam (w : Walk) (table : PhysFrame) (other : Bits 64)
      (held : w ∈ t.lookup r other) (reached : w.result = .table table)
      (outside : (table.writeBack && isRam table.base) = false) :
      Translate none .unmodelled t
  /-- A held walk allows the access. -/
  | hit (w : Walk) (page : Page)
      (held : w ∈ t.lookup r la) (reached : w.result = .page page)
      (kept : w.keeps (Walk.part r la acc)) (permits : w.permits r acc)
      (marked : page.dirty || !acc.needsDirty || staysClean cpu page) :
      Translate none (w.address page isRam la) t
  /-- The last entry is read and marked dirty in the step that answers a write. -/
  | setDirty (w last : Walk) (table : PhysFrame) (page : Page) (e : PageEntry)
      (held : w ∈ t.lookup r la) (reached : w.result = .table table)
      (write : acc.needsDirty) (clear : e.dirty = false)
      (step : last = w.next cpu r la e.setDirty) (leaf : last.result = .page page)
      (permits : last.permits r acc) :
      Translate (some (markEvent (w.entry table la) e PageEntry.setDirty))
        (last.address page isRam la) (last :: t)
  /-- The entry below a held table refuses the access. -/
  | fault (w : Walk) (table : PhysFrame) (e : PageEntry) (cause : PageFaultCause)
      (held : w ∈ t.lookup r la) (reached : w.result = .table table)
      (refused : (w.next cpu r la e).faultCause r acc = some cause) :
      Translate (some (read (!acc.isFetch) (w.entry table la) e))
        (.pageFault cause) (t.noteFault r la acc)
  /-- A held walk refuses the access, whatever the tables now say. -/
  | stalePermissions (w : Walk) (cause : PageFaultCause)
      (allowed : p.allows .spuriousPageFault)
      (held : w ∈ t.lookup r la) (valid : w.failed = false)
      (kept : w.keeps (Walk.part r la acc)) (refused : w.faultCause r acc = some cause) :
      Translate none (.pageFault cause) (t.noteFault r la acc)
  /-- As `stalePermissions`, for a held walk that failed. It refuses a fetch, or any access if the
  walk is `pinned`. -/
  | staleFailure (w : Walk) (cause : PageFaultCause)
      (held : w ∈ t.lookup r la) (invalid : w.failed)
      (usable : acc.isFetch || w.pinned r)
      (refused : w.faultCause r acc = some cause) :
      Translate none (.pageFault cause) (t.noteFault r la acc)

def markable (cpu : CpuModel) (r : Paging) (acc : Access) (e : PageEntry) : Bool :=
  e.writable || !(acc.stores && r.cr0.wp) || !sparesReadOnly cpu

/-- The choice that allows marking dirty before the write, by whether the walk `now` through the
marked entry permits it. SDM 3A 5.8, first note. -/
def marking (now : Walk) (r : Paging) (acc : Access) : Choice :=
  if now.permits r acc then .dirtyMarkedApart else .refusingEntryMarked

/-- The walk `old` counts as dirty if the marked entry maps the same page and is still writable. -/
def afterSetDirty (t : Tlb) (old : Walk) (page : Page) (level : PageLevel) (marked : Page) : Tlb :=
  if old.level == level && page.base == marked.base && marked.writable
  then { old with result := .page { page with dirty := true } } :: t else t

variable (p : Profile) (cpu : CpuModel) (r : Paging) (la : Bits 64) (acc : Access) (t : Tlb) in
/-- While a write waits for its translation, an entry for its address may be marked dirty.
SDM 3A 5.8. -/
inductive SetDirty : MemEvent → Tlb → Prop
  | dirty (old w : Walk) (table : PhysFrame) (page now : Page) (e : PageEntry)
      (allowed : p.allows (marking (w.next cpu r la e.setDirty) r acc))
      (oldHeld : old ∈ t.lookup r la) (oldReached : old.result = .page page)
      (write : acc.needsDirty) (permits : (old.faultCause r acc).isNone)
      (kept : old.keeps (Walk.part r la acc))
      (unmarked : (page.dirty && old.permissions.accessed) = false)
      (held : w ∈ t.lookup r la) (reached : w.result = .table table)
      (above : w.permissions.accessed) (leaf : (w.next cpu r la e).result = .page now)
      (marks : markable cpu r acc e) :
      SetDirty (markEvent (w.entry table la) e PageEntry.setDirty)
        (t.afterSetDirty old page w.level now)

end Tlb
end X86
