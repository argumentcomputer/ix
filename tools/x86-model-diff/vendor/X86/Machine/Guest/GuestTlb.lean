-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Guest.GuestWalk

/-! Cached translations of guests. Walks of a guest's own tables follow the rules of `Tlb` and
hold guest-physical addresses; each use of such an address goes through a held walk of the second
table. A pair stands for an entry that chips cache combined, so a walk is dropped only when every
entry built from it must go. After a fault in the second table the walks stay, but they do not
refuse the same use again. SDM 3C 31.4, APM 2 15.16. -/

@[expose] public section
namespace X86

structure GuestTlb where
  linear : List (WalkOwner × Walk)
  nested : List NestedWalk
  /-- The pages marked dirty since the entry, latest first, if the host logs them. -/
  log : List PAddr

namespace GuestTlb

def empty : GuestTlb := ⟨[], [], []⟩

def pdpteWalks (r : Paging) : Tlb :=
  let entries := (r.space.map (·.pdptes)).getD []
  if r.holdsPdptes then (List.range 4).map fun k => .ofPdpte r (entries.getD k 0#64) k
  else []

/-- The walks of the running guest. -/
def walks (g : GuestTlb) (r : Paging) : Tlb :=
  pdpteWalks r ++ (g.linear.filter (·.1 == r.owner)).map (·.2)

def setWalks (g : GuestTlb) (r : Paging) (t : Tlb) : GuestTlb :=
  let kept := t.filter fun w => !(r.holdsPdptes && w.pinned r)
  { g with linear := kept.map (fun w => (r.owner, w)) ++ g.linear.filter (·.1 != r.owner) }

def add (g : GuestTlb) (w : NestedWalk) : GuestTlb := { g with nested := w :: g.nested }

def logFull (g : GuestTlb) (r : Paging) : Bool :=
  (r.space.bind (·.logRoom)).any (· ≤ᵇ g.log.length)

/-- Flags are set from the top down, and not while the log is full. SDM 3C 31.3.6. -/
def marksBelow (g : GuestTlb) (r : Paging) (w : NestedWalk) : Bool :=
  w.permissions.accessed && !g.logFull r

/-- As `marksBelow`, but AMD sets accessed flags even while the log is full. APM 2 15.25.15. -/
def accessesBelow (g : GuestTlb) (r : Paging) (w : NestedWalk) : Bool :=
  if w.owner.isEpt then g.marksBelow r w else w.permissions.accessed

def logging (g : GuestTlb) (r : Paging) (x : GuestAccess) (page : Page) : GuestTlb :=
  if page.dirty || (r.space.bind (·.logRoom)).isNone then g
  else { g with log := (x.address - x.address % pageBytes) :: g.log }

def faultCause (g : GuestTlb) (r : Paging) (w : NestedWalk) (x : GuestAccess) (site : GuestUse) :
    Option NestedFaultCause :=
  (w.faultCause x site).or
    (if g.logFull r && w.lacksFlag (x.asWrite r) then some .logFull else none)

def drop (g : GuestTlb) (r : Paging) (v : TlbOp) : GuestTlb :=
  { g with linear := g.linear.filter fun x => !x.1.drops x.2 r v
           nested := g.nested.filter fun w => !w.droppedBy v }

def reread (g : GuestTlb) (r : Paging) : GuestTlb :=
  g.setWalks r ((g.walks r).change r .newControls)

def adopt (g : GuestTlb) : Option NestedWalk → GuestTlb
  | some root => { g with nested := g.nested.map (·.adopted root.owner) }
  | none => g

/-- After a change of the APIC-access page walks pass to the new owner, but for those that end on
the new page. SDM 3C 31.4.3.3, 31.4.3.4 and 32.4.5. -/
def followApic (g : GuestTlb) (r : Paging) : GuestTlb :=
  let moves := fun (x : WalkOwner × Walk) =>
    { x.1 with apicPage := r.owner.apicPage } == r.owner && !x.2.endsOnApic r
  { g with linear := g.linear.map fun x => if moves x then (r.owner, x.2) else x }

def apply (g : GuestTlb) (r : Paging) : TlbOp → GuestTlb
  | .newControls => (g.drop r .newControls).reread r
  | .addPdptes top =>
    if r.inGuest then g.setWalks r ((g.walks r).change r (.addPdptes top)) else g
  | .faulted la acc => if r.inGuest then g.setWalks r ((g.walks r).afterFault r la acc) else g
  | .vmEntry =>
    let kept := ((g.followApic r).drop r .dropPdptes).drop r .dropFailedWalks
    (kept.reread r).adopt (NestedWalk.root r)
  | .settle site =>
    { g with linear := g.linear.map fun x => (x.1, x.1.settle x.2 r site)
             nested := g.nested.map (·.settle site) }
  | v => g.drop r v

/-- One walk stands for what a guest caches while its paging is off. -/
def change (g : GuestTlb) (r : Paging) (v : TlbOp) : GuestTlb :=
  if !r.inGuest then { g.apply r v with log := [] }
  else if r.cr0.pg then g.apply r v else (g.apply r v).setWalks r [Walk.root r]

/-- Something is held under the current ASID or root that was made in another mode.
SDM 3C 31.4.3.4, APM 2 15.16. -/
def clashes (g : GuestTlb) (r : Paging) : Bool :=
  g.linear.any (fun x => x.1.sameKey r.owner && x.1 != r.owner) ||
    (NestedWalk.root r).any fun root =>
      g.nested.any fun w => w.owner.sameKey root.owner && w.owner != root.owner

def current (g : GuestTlb) (r : Paging) : List NestedWalk :=
  (NestedWalk.root r).toList.flatMap fun root => (root :: g.nested).filter (·.owner == root.owner)

def lookup (g : GuestTlb) (r : Paging) (a : PAddr) : List NestedWalk :=
  (g.current r).filter (·.covers a)

/-- Where an access to a guest's table may land. -/
def places (g : GuestTlb) (r : Paging) (e : MemEvent) : List MemEvent :=
  let x := e.tableAccess r
  if r.nested.isNone then [e] else
    (g.lookup r x.address).filterMap fun w => (w.serves x).map fun page => e.moved (w.target page)

/-- Under EPT, the guest's entry for a page lacks a flag. To set it, Intel's processors write to
every table on the way. -/
def setsFlag (r : Paging) (needs : List NestedAccess) : Bool :=
  r.usesEpt && needs.any fun x => !x.final && !x.target.purpose.isTable

def tableWrites (r : Paging) (needs : List NestedAccess) : List NestedAccess :=
  (needs.filter fun x => x.target.purpose.isTable && setsFlag r needs).map fun x =>
    ⟨x.target.asWrite r, false⟩

def nestedAccesses (g : GuestTlb) (cpu : CpuModel) (r : Paging) : Lookup → List NestedAccess
  | .physical a kind =>
    [{ target := ⟨a, ⟨kind, .implicit, .b64⟩, .direct, writeBackType⟩, final := true }]
  | .linear la acc =>
    let needs := ((g.walks r).lookup r la).filterMap (·.nestedAccess cpu r la acc)
    if r.cr0.pg then needs ++ tableWrites r needs
    else [{ target := ⟨la.toNat, acc, .page true true true, writeBackType⟩, final := true }]

/-- The accesses for which a page of the second table may be marked dirty. -/
def uses (g : GuestTlb) (cpu : CpuModel) (r : Paging) (q : Lookup) : List GuestAccess :=
  (g.nestedAccesses cpu r q).map (·.target.asWrite r)

def mustWrite (g : GuestTlb) (cpu : CpuModel) (r : Paging) (la : Bits 64) (acc : Access) (w : Walk)
    (e : PageEntry) : Bool :=
  w.permissions.accessed && w.level != .paePdpt
    && ((w.next cpu r la e).unmarked r acc ||
      setsFlag r (g.nestedAccesses cpu r (.linear la acc)))

def placesOf (g : GuestTlb) (r : Paging) (needs : List NestedAccess) :
    Option MemEvent → List (Option MemEvent)
  | some e =>
    if needs.any (·.target.address == (e.tableAccess r).address) then (g.places r e).map some
    else []
  | none => [none]

def executable (g : GuestTlb) (isRam : PAddr → Bool) (r : Paging) (a : PAddr) : Bool :=
  let sources := if r.nested.isNone then [a] else (g.current r).filterMap (·.source a)
  isRam a && sources.any ((g.walks r).executable (fun _ => true) r)

/-- The cacheable addresses at which a guest-physical one may lie. -/
def hostAddresses (g : GuestTlb) (r : Paging) (a : PAddr) : List (Option NestedWalk × PAddr) :=
  if r.nested.isNone then [(none, a)] else (g.lookup r a).filterMap fun w =>
    match w.result with
    | .page page =>
      if w.permissions.accessed && page.writeBack then some (some w, w.target page a) else none
    | _ => none

def nestedEntries (g : GuestTlb) (r : Paging) (a : PAddr) : List (PAddr × PageLevel) :=
  (g.lookup r a).filterMap fun w =>
    match w.result with
    | .table table => some (w.entryAddress table a, w.level)
    | _ => none

/-- As `Tlb.entries`, in both tables. -/
def entries (g : GuestTlb) (cpu : CpuModel) (r : Paging) (la : Bits 64) (acc : Access) :
    List (PAddr × PageLevel) :=
  ((g.walks r).entries r la).flatMap (fun x => (g.hostAddresses r x.1).map fun y => (y.2, x.2))
    ++ (g.nestedAccesses cpu r (.linear la acc)).flatMap fun x => g.nestedEntries r x.target.address

def targets (g : GuestTlb) (r : Paging) (la : Bits 64) : List (WalkPair × PAddr) :=
  let paged : List (Option Walk × PAddr) :=
    ((g.walks r).targets r la).map fun x => (some x.1, x.2)
  (if r.cr0.pg then paged else [(none, la.toNat)]).flatMap fun x =>
    (g.hostAddresses r x.2).map fun y => (WalkPair.mk x.1 y.1, y.2)

end GuestTlb
end X86
