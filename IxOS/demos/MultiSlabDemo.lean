/-!
# Multi-Slab Dynamic Heap Growth & Cross-SIP Defragmentation Demo (`MultiSlabDemo.lean`)

Compiled **100% from Lean to native x86-64 `.ixsip`** via
`ix` -> replay-verified `ixcc --ixos` -> `ixos-compile pack` (ZERO C compiler!).

Demonstrates Path 2 end-to-end:
1. **`burstActor` (`:actor`):** Allocates a **12,000-cell (`~288 KiB`, 5-slab)** live `UList`
   (far past the old 64 KiB single-slab limit!), sums it (`72006000`), drops the big list while
   keeping a small live heap-allocated `UList` (`[10, 20, 30]`) created on slab 5 inside
   `BurstState`, then yields. `ixosd`'s boundary compaction evacuates `BurstState` + `[10, 20, 30]`
   back into slab 0 and frees all 4 extra slabs via `ixos_slab_free` while the actor is still
   alive — allowing a sibling SIP to immediately reuse those exact physical slabs inside an
   8-slab total pool! On resume, `burstActor` verifies `sumList small == 60` and runs a second
   10,000-cell (`~240 KiB`, 4-slab) burst (`50005000`).
2. **`bigListSum` & `bigListSummary` (`:pure`):** Multi-slab standalone pure functions returning
   both an immediate scalar (`72006000`) and a heap-allocated `ListSummary` constructor evacuated
   from slab 5 into a `PF_R` frozen arena, invoked by `pureCallerActor`.
3. **`oomActor` (`:actor`):** Adversarial quota control allocating 20,000 live cells (~8 slabs)
   inside a 3-slab quota account -> fails closed with `.heap` OOM (`exit 65`) and 100% slab
   reclamation.
-/

namespace MultiSlabMod

inductive UList where
  | nil
  | cons (head : UInt64) (tail : UList)

inductive ListSummary where
  | mk (count total : UInt64)

inductive ActorEvent (A B : Type) where
  | init
  | okWord  (val : UInt64)
  | okObj   (obj : A) (info : UInt64)
  | err     (code : UInt64)
  | okReply (rep : B) (info : UInt64)

inductive ActorStep (S Out : Type) where
  | exit       (code : UInt64)
  | yield      (next : S)
  | log        (code v0 v1 : UInt64) (next : S)
  | sendFrozen (chanIdx : UInt64) (val : Out) (next : S)
  | sendOwned  (chanIdx : UInt64) (val : Out) (next : S)
  | recv       (chanIdx : UInt64) (next : S)
  | callWord   (slotIdx arg retOwned : UInt64) (next : S)
  | callFrozen (slotIdx : UInt64) (val : Out) (retOwned : UInt64) (next : S)
  | callOwned  (slotIdx : UInt64) (val : Out) (retOwned : UInt64) (next : S)

/-- Tail-recursively construct a live `UList` of `n` cons cells (`n * 24` bytes simultaneously live). -/
private def buildList (n : UInt64) (acc : UList) : UList :=
  match _ : n.toNat with
  | 0 => acc
  | _ + 1 => buildList (n - 1) (UList.cons n acc)
termination_by n.toNat
decreasing_by
  have hle : (1 : UInt64) ≤ n := by
    change (1 : UInt64).toNat ≤ n.toNat
    simp; omega
  have hsub : (n - 1).toNat = n.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le n 1 hle]
    simp
  omega

/-- Tail-recursively sum all elements of a live `UList` (`1 + 2 + ... + n = n*(n+1)/2`). -/
private def sumList (xs : UList) (acc : UInt64) : UInt64 :=
  match xs with
  | UList.nil => acc
  | UList.cons h t => sumList t (acc + h)

/-- Standalone `EntryKind.pure` multi-slab kernel (`Nat -> Nat`): allocates `n` live cons cells
across multiple slabs and returns their sum as an immediate `Nat`. -/
def bigListSum (n : Nat) : Nat :=
  let xs := buildList n.toUInt64 UList.nil
  (sumList xs 0).toNat

/-- Standalone `EntryKind.pure` multi-slab kernel (`Nat -> ListSummary`): allocates `n` live
cons cells across multiple slabs and returns a heap-allocated `ListSummary` constructor (sitting
in an extra slab, evacuated cleanly by `ixos_pure_entry`!). -/
def bigListSummary (n : Nat) : ListSummary :=
  let nu := n.toUInt64
  let xs := buildList nu UList.nil
  let total := sumList xs 0
  ListSummary.mk nu total

inductive BurstState where
  | init
  | afterBurst1 (sum1 : UInt64) (saved : UList)
  | afterYield  (sum1 : UInt64) (saved : UList)
  | done

/-- Persistent-heap multi-slab actor exercising dynamic slab growth (> 288 KiB live heap),
live heap-state boundary compaction (shrinking 5 slabs -> 1 slab while keeping heap-allocated
`saved = [10, 20, 30]` alive), cross-SIP physical slab reuse on yield, and a second burst! -/
def burstActor (st : BurstState) (_ev : ActorEvent UInt64 UInt64) :
    ActorStep BurstState UInt64 :=
  match st with
  | BurstState.init =>
    let big := buildList 12000 UList.nil
    let s1 := sumList big 0
    -- Allocated AFTER the 12,000-cell burst (so on slab 5!) and kept live across compaction:
    let saved := UList.cons 10 (UList.cons 20 (UList.cons 30 UList.nil))
    ActorStep.log 301 s1 12000 (BurstState.afterBurst1 s1 saved)
  | BurstState.afterBurst1 s1 saved =>
    ActorStep.yield (BurstState.afterYield s1 saved)
  | BurstState.afterYield s1 saved =>
    let check := sumList saved 0
    let big2 := buildList 10000 UList.nil
    let s2 := sumList big2 0
    ActorStep.log 302 s2 (s1 + s2 + check) BurstState.done
  | BurstState.done =>
    ActorStep.exit 0

inductive CallerState where
  | init
  | waitSum
  | waitSummary (sumVal : UInt64)
  | done

/-- Pure-Lean actor invoking multi-slab `:pure` `bigListSum` (slot 0) and `bigListSummary`
(slot 1), verifying both immediate and evacuated heap-object returns across SIP boundaries! -/
def pureCallerActor (st : CallerState) (ev : ActorEvent ListSummary ListSummary) :
    ActorStep CallerState UInt64 :=
  match st with
  | CallerState.init =>
    ActorStep.callWord 0 12000 0 CallerState.waitSum
  | CallerState.waitSum =>
    match ev with
    | ActorEvent.okWord s =>
      ActorStep.callWord 1 12000 0 (CallerState.waitSummary s)
    | _ => ActorStep.exit 91
  | CallerState.waitSummary sumVal =>
    match ev with
    | ActorEvent.okObj (ListSummary.mk cnt tot) _ =>
      match (sumVal ^^^ tot).toNat with
      | 0 => ActorStep.log 303 tot cnt CallerState.done
      | _ + 1 => ActorStep.exit 92
    | _ => ActorStep.exit 93
  | CallerState.done =>
    ActorStep.exit 0

inductive OomState where
  | init
  | done

/-- Adversarial quota-OOM actor: attempts a 20,000-cell (~480 KiB, 8-slab) live allocation.
Under `--quota 3`, MUST fail closed with `.heap` OOM (`exit 65`) and reclaim 100% of slabs! -/
def oomActor (st : OomState) (_ev : ActorEvent UInt64 UInt64) :
    ActorStep OomState UInt64 :=
  match st with
  | OomState.init =>
    let huge := buildList 20000 UList.nil
    let s := sumList huge 0
    ActorStep.log 399 s 20000 OomState.done
  | OomState.done =>
    ActorStep.exit 0

end MultiSlabMod
