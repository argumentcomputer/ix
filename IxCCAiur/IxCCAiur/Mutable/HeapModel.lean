import IxCC.Own.Plain.Semantics
import IxCC.Own.Plain.Proof.Arrays
import IxCC.Own.Plain.Proof.Owned.Reach
import Aiur.Library.U32.Goldilocks

/-! # 1-Bit Sticky-Sharing Perceus + Leaking Physical Heap Simulation Model

This module formalizes the abstract 1-bit Perceus + Leaking physical RAM model (`PhysState`)
with sticky 1-bit sharing (`shared : Bool`, where `false` = Unique / `Field 0`, `true` = Shared /
`Field 1`), append-only allocation (zero free lists), zero-write `dec` / `dropSlot`, and
zero-write unique `reset`, and proves exact forward and backward simulation against the
certified Perceus RC and FBIP abstract heap semantics in `IxCC.Own.Heap`, `IxCC.Own.Rc`, and
`IxCC.Own.Plain.Semantics`.

Key components:
1. **1-Bit Sticky-Sharing Physical RAM (`SizeClass`, `PhysVal`, `PhysBody`, `PhysCell`, `PhysState`):**
   Executable, total, pure operations mirroring the 1-bit Mutable-Aiur runtime 1-for-1:
   `allocCell`, `markSharedAddr`, `markShared` (`rcInc`), `markSharedList` (`rcIncList`),
   `reuseInPlace`, `resetCell`, `reuseSlot`, and `ensureUnique`.
   Leaking `dec` and `dropSlot` are no-ops (`st' = st`).
2. **Simulation Invariant (`ValRel`, `BodyRel`, `SlotRel`, `SimHeap`):**
   Maps every normal live dynamic logical cell `l` injectively via `φ : Nat → Option Nat` to an
   in-bounds physical address `a < st.cells.length` holding `.live sh pb` with `BodyRel φ b pb`
   and soundness implication `sh = false → rc = 1` (so false sharing `rc = 1 ∧ sh = true` is
   permitted and handled soundly everywhere), while tracking active reset-slot shells via
   `ψ : Nat → Option (Option Nat)` (disjoint from `φ`, allowing zero-write unique reset and
   false-shared `slot = none`).
3. **Core Soundness & Monotonicity Theorems:**
   - `SimHeap.empty`: empty logical heap refines `PhysState.empty`.
   - `simHeap_alloc`: append-only unique allocation refines `Own.Heap.alloc .rc`.
   - `simHeap_markShared_mono`, `simHeap_markSharedList_mono`: marking any physical values shared
     preserves `SimHeap` unconditionally (even without logical increments, handling false sharing).
   - `simHeap_inc`, `simHeap_inc_backward`, `simHeap_incList`, `simHeap_incList_backward`:
     1-bit `markShared` / `markSharedList` refine `Own.Rc.inc` / `Own.Plain.incList`.
   - `simHeap_dropAll`, `simHeap_dropAll_heapOk`: recursive logical `dropAll` preserves `SimHeap`
     with ZERO physical mutation (`st' = st`) and ZERO fuel.
   - `simHeap_reuseInPlace`, `simHeap_reuseInPlace_of_old`, `simHeap_reuseAlloc_of_old`,
     `simHeap_repoint_unique`: FBIP in-place reuse and false-sharing fresh-allocation bridges.
   - `simHeap_reset`, `simHeap_reset_backward`, `simHeap_reuseSlot`, `simHeap_reuseSlot_backward`,
     `simHeap_dropSlot`, `simHeap_ensureUnique`: exact simulation of `evalResetMask`,
     `evalReuseVal`, `evalDropVal`, and `evalEnsureUnique`, covering BOTH true uniqueness AND
     false sharing (`rc = 1 ∧ sh = true`).
   - `simHeap_ctor_eq`, `simHeap_readback_field_eq`, `goldilocks_shared_bit_distinct`.
4. **1-Bit Dynamic Array Primitives & CoW / In-Place Reuse:**
   - Total, fuel-free physical array operations (`physArrBody`, `PhysState.placeInPlace`,
     `PhysState.placeCopy`, `PhysState.placeEmpty`, `PhysState.allocListStep`,
     `PhysState.allocList`, `PhysVal.asArr`, `PhysVal.asList`, `physPModel`,
     `PhysState.uniqueBody`, `PhysState.inPlace`, `PhysState.placeArr`, `PhysState.evalArr`).
   - Optimized CoW & `replicate` backward theorems (`simHeap_replicate_opt_backward`,
     `simHeap_replicate_one_opt_backward`, `simHeap_push_empty_opt_backward`,
     `simHeap_set_cow_backward`, `simHeap_push_cow_backward`, `simHeap_pop_cow_backward`)
     unified across all `rc ≥ 1` with `sh = true` (both false-shared and truly-shared).
   - End-to-end forward and backward simulation (`simHeap_evalArr`, `simHeap_evalArr_backward`)
     with ZERO fuel.
-/

set_option autoImplicit false

namespace IxCCAiur.Mutable.HeapModel

open IxCC.Own
open IxCC.Own.Rc
open IxCC.Own.Plain

/-! ## 1. 1-Bit Sticky-Sharing Physical RAM -/

/-- Abstract physical value: either a non-location immediate (`lit`, `ctor0`, `erased`)
or a mutable RAM address pointing to a `PhysCell`. -/
inductive PhysVal where
  | imm (v : RVal)
  | ptr (addr : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Physical constructor cell payload: constructor descriptor and physical field values. -/
structure PhysBody where
  ctor : IxCC.Fir.CtorInfo
  fields : List PhysVal
  deriving DecidableEq, Repr, Inhabited

/-- Physical cell size-class bucket:
- `small`: dynamic arrays (`CtorKey.arr`) and constructors with arity ≤ 2;
- `medium`: non-array constructors with arity 3..5;
- `large`: non-array constructors with arity ≥ 6. -/
inductive SizeClass where
  | small
  | medium
  | large
  deriving DecidableEq, Repr, Inhabited

/-- Size class of a constructor descriptor. -/
def sizeClassOfCtor (ctor : IxCC.Fir.CtorInfo) : SizeClass :=
  if ctor.key == .arr || ctor.arity ≤ 2 then .small
  else if ctor.arity ≤ 5 then .medium
  else .large

/-- Size class of a physical cell payload. -/
def sizeClassOfBody (pb : PhysBody) : SizeClass :=
  sizeClassOfCtor pb.ctor

/-- Physical 1-bit Perceus RAM cell: always live, tagged with a sticky 1-bit `shared : Bool`
flag (`false` = Unique / field `0`, `true` = Shared / field `1`) and constructor payload `body`.
Cells are never freed to a free list (leaking model). -/
inductive PhysCell where
  | live (shared : Bool) (body : PhysBody)
  deriving DecidableEq, Repr, Inhabited

/-- Size class of a physical cell. -/
def PhysCell.sizeClass : PhysCell → SizeClass
  | .live _ pb => sizeClassOfBody pb

/-- Physical mutable RAM state: flat append-only cell array (zero free lists). -/
structure PhysState where
  cells : List PhysCell
  deriving DecidableEq, Repr, Inhabited

/-- Empty physical RAM state (no cells). -/
def PhysState.empty : PhysState := ⟨[]⟩

/-- Size class of the cell at address `a`, if in bounds. -/
def PhysState.cellSizeClass (st : PhysState) (a : Nat) : Option SizeClass :=
  (st.cells[a]?).map PhysCell.sizeClass

/-- Allocate a fresh unique (`shared = false`) cell with body `b` at `st.cells.length`. -/
def PhysState.allocCell (st : PhysState) (b : PhysBody) : Nat × PhysState :=
  (st.cells.length, { cells := st.cells ++ [.live false b] })

@[simp] theorem PhysState.allocCell_fst (st : PhysState) (b : PhysBody) :
    (st.allocCell b).1 = st.cells.length := rfl

@[simp] theorem PhysState.allocCell_snd_cells (st : PhysState) (b : PhysBody) :
    (st.allocCell b).2.cells = st.cells ++ [.live false b] := rfl

@[simp] theorem PhysState.allocCell_length (st : PhysState) (b : PhysBody) :
    (st.allocCell b).2.cells.length = st.cells.length + 1 := by
  simp [PhysState.allocCell]

/-- Mark cell address `a` as sticky-shared (`shared := true`). Performs 0 writes when `a` is
already shared or out of bounds. -/
def PhysState.markSharedAddr (st : PhysState) (a : Nat) : PhysState :=
  match st.cells[a]? with
  | some (.live false b) => { cells := st.cells.set a (.live true b) }
  | _ => st

/-- Mark a physical value as sticky-shared (no-op on immediates or already-shared cells). -/
def PhysState.markShared (st : PhysState) : PhysVal → PhysState
  | .imm _ => st
  | .ptr a => st.markSharedAddr a

/-- Mark every physical value in `vs` as sticky-shared, left to right. -/
def PhysState.markSharedList (st : PhysState) : List PhysVal → PhysState
  | [] => st
  | v :: vs => (st.markShared v).markSharedList vs

/-- Alias for `PhysState.markShared` (1-bit sticky RC increment, count-independent). -/
abbrev PhysState.rcInc (st : PhysState) (v : PhysVal) : PhysState :=
  st.markShared v

/-- Alias for `PhysState.markSharedList`. -/
abbrev PhysState.rcIncList (st : PhysState) (vs : List PhysVal) : PhysState :=
  st.markSharedList vs

/-- FBIP in-place reuse: overwrite cell `a` directly with a unique cell `.live false b`
(0 allocations). -/
def PhysState.reuseInPlace (st : PhysState) (a : Nat) (b : PhysBody) : PhysState :=
  { cells := st.cells.set a (.live false b) }

/-- Physical 1-bit `reset` on value `v` with live-field pattern list `fields`:
- unique pointer (`shared = false`): returns `(some a, st)` with 0 writes, 0 dead-field decs,
  and 0 shell writes;
- shared pointer (`shared = true`): marks all live fields shared and returns `(none, st')` with
  0 writes to cell `a`;
- immediate / out-of-bounds: returns `(none, st)`. -/
def PhysState.resetCell (st : PhysState) (v : PhysVal)
    (fields : List (Option IxCC.Fir.Var)) : Option Nat × PhysState :=
  match v with
  | .ptr a =>
    match st.cells[a]? with
    | some (.live false _) => (some a, st)
    | some (.live true pb) =>
      let liveFields := (pb.fields.zip fields).filterMap fun (pv, opt) =>
        if opt.isSome then some pv else none
      (none, st.markSharedList liveFields)
    | none => (none, st)
  | .imm _ => (none, st)

/-- Physical 1-bit `reuse` of an optional reset slot:
- `some a` with matching size class: reuses `a` in place (`reuseInPlace a b`, 0 allocations);
- `none` or cross-class `some a`: allocates a fresh unique cell (`allocCell b`, leaking `a`). -/
def PhysState.reuseSlot (st : PhysState) (slot : Option Nat) (b : PhysBody) :
    Nat × PhysState :=
  match slot with
  | some a =>
    match st.cells[a]? with
    | some (.live _ oldB) =>
      if sizeClassOfBody oldB == sizeClassOfBody b then
        (a, st.reuseInPlace a b)
      else
        st.allocCell b
    | none => st.allocCell b
  | none => st.allocCell b

/-- Physical 1-bit `ensureUnique`:
- immediates and already-unique cells (`shared = false`): O(1) no-op;
- shared cells (`shared = true`): marks all fields shared and allocates a fresh unique clone
  (0 writes to cell `a`). -/
def PhysState.ensureUnique (st : PhysState) (v : PhysVal) : PhysVal × PhysState :=
  match v with
  | .ptr a =>
    match st.cells[a]? with
    | some (.live false _) => (.ptr a, st)
    | some (.live true pb) =>
      let st₁ := st.markSharedList pb.fields
      let (a', st₂) := st₁.allocCell pb
      (.ptr a', st₂)
    | none => (.ptr a, st)
  | .imm w => (.imm w, st)

/-! ### Basic Structural Properties of 1-Bit Physical Operations -/

@[simp] theorem PhysState.markSharedAddr_length (st : PhysState) (a : Nat) :
    (st.markSharedAddr a).cells.length = st.cells.length := by
  unfold PhysState.markSharedAddr
  cases st.cells[a]? with
  | none => rfl
  | some c => cases c with | live sh b => cases sh <;> simp

@[simp] theorem PhysState.markShared_length (st : PhysState) (v : PhysVal) :
    (st.markShared v).cells.length = st.cells.length := by
  cases v with
  | imm _ => rfl
  | ptr a => exact st.markSharedAddr_length a

@[simp] theorem PhysState.markSharedList_length (st : PhysState) (vs : List PhysVal) :
    (st.markSharedList vs).cells.length = st.cells.length := by
  induction vs generalizing st with
  | nil => rfl
  | cons v vs ih => simp [PhysState.markSharedList, ih]

theorem PhysState.markSharedAddr_of_true {st : PhysState} {a : Nat} {b : PhysBody}
    (hc : st.cells[a]? = some (.live true b)) :
    st.markSharedAddr a = st := by
  simp [PhysState.markSharedAddr, hc]

theorem PhysState.markSharedAddr_getElem?_self {st : PhysState} {a : Nat} {sh : Bool} {b : PhysBody}
    (hc : st.cells[a]? = some (.live sh b)) :
    (st.markSharedAddr a).cells[a]? = some (.live true b) := by
  have ha : a < st.cells.length := (List.getElem?_eq_some_iff.mp hc).1
  cases sh with
  | false => simp [PhysState.markSharedAddr, hc, List.getElem?_set_self ha]
  | true => simp [PhysState.markSharedAddr, hc]

theorem PhysState.markSharedAddr_getElem?_ne (st : PhysState) {a k : Nat} (hne : a ≠ k) :
    (st.markSharedAddr a).cells[k]? = st.cells[k]? := by
  unfold PhysState.markSharedAddr
  cases st.cells[a]? with
  | none => rfl
  | some c =>
    cases c with
    | live sh b =>
      cases sh with
      | false => exact List.getElem?_set_ne hne
      | true => rfl

theorem PhysState.markSharedAddr_idempotent (st : PhysState) (a : Nat) :
    (st.markSharedAddr a).markSharedAddr a = st.markSharedAddr a := by
  cases hc : st.cells[a]? with
  | none => simp [PhysState.markSharedAddr, hc]
  | some c =>
    cases c with
    | live sh b =>
      have hc' := st.markSharedAddr_getElem?_self hc
      exact PhysState.markSharedAddr_of_true hc'

theorem PhysState.markShared_idempotent (st : PhysState) (v : PhysVal) :
    (st.markShared v).markShared v = st.markShared v := by
  cases v with
  | imm _ => rfl
  | ptr a => exact st.markSharedAddr_idempotent a

theorem PhysState.markSharedAddr_body_preserved {st : PhysState} {a k : Nat} {sh : Bool}
    {b : PhysBody} (hc : st.cells[k]? = some (.live sh b)) :
    ∃ sh', (st.markSharedAddr a).cells[k]? = some (.live sh' b) ∧ (sh = true → sh' = true) := by
  by_cases h : a = k
  · subst h
    exact ⟨true, st.markSharedAddr_getElem?_self hc, fun _ => rfl⟩
  · rw [st.markSharedAddr_getElem?_ne h]
    exact ⟨sh, hc, fun h' => h'⟩

theorem PhysState.markShared_body_preserved {st : PhysState} {v : PhysVal} {k : Nat} {sh : Bool}
    {b : PhysBody} (hc : st.cells[k]? = some (.live sh b)) :
    ∃ sh', (st.markShared v).cells[k]? = some (.live sh' b) ∧ (sh = true → sh' = true) := by
  cases v with
  | imm _ => exact ⟨sh, hc, fun h => h⟩
  | ptr a => exact st.markSharedAddr_body_preserved hc

theorem PhysState.markSharedList_body_preserved {st : PhysState} {vs : List PhysVal} {k : Nat}
    {sh : Bool} {b : PhysBody} (hc : st.cells[k]? = some (.live sh b)) :
    ∃ sh', (st.markSharedList vs).cells[k]? = some (.live sh' b) ∧ (sh = true → sh' = true) := by
  induction vs generalizing st sh with
  | nil => exact ⟨sh, hc, fun h => h⟩
  | cons v vs ih =>
    obtain ⟨sh₁, hc₁, hmono₁⟩ := st.markShared_body_preserved hc
    obtain ⟨sh₂, hc₂, hmono₂⟩ := ih hc₁
    exact ⟨sh₂, hc₂, fun ht => hmono₂ (hmono₁ ht)⟩

theorem PhysState.markSharedList_append (st : PhysState) (xs ys : List PhysVal) :
    st.markSharedList (xs ++ ys) = (st.markSharedList xs).markSharedList ys := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih => exact ih (st.markShared x)

theorem PhysState.markSharedList_replicate_succ (st : PhysState) (v : PhysVal) :
    ∀ n : Nat, st.markSharedList (List.replicate (n + 1) v) = st.markShared v
  | 0 => rfl
  | n + 1 => by
    change (st.markShared v).markSharedList (List.replicate (n + 1) v) = st.markShared v
    rw [PhysState.markSharedList_replicate_succ, st.markShared_idempotent]

@[simp] theorem PhysState.reuseInPlace_length (st : PhysState) (a : Nat) (b : PhysBody) :
    (st.reuseInPlace a b).cells.length = st.cells.length := by
  simp [PhysState.reuseInPlace]

@[simp] theorem PhysState.resetCell_length (st : PhysState) (v : PhysVal)
    (fields : List (Option IxCC.Fir.Var)) :
    (st.resetCell v fields).2.cells.length = st.cells.length := by
  unfold PhysState.resetCell
  cases v with
  | imm _ => rfl
  | ptr a =>
    cases hc : st.cells[a]? with
    | none => simp [hc]
    | some c => cases c with | live sh pb => cases sh <;> simp [hc]

theorem PhysState.reuseSlot_length_le (st : PhysState) (slot : Option Nat) (b : PhysBody) :
    st.cells.length ≤ (st.reuseSlot slot b).2.cells.length ∧
    (st.reuseSlot slot b).2.cells.length ≤ st.cells.length + 1 := by
  unfold PhysState.reuseSlot
  cases slot with
  | none => simp
  | some a =>
    cases hc : st.cells[a]? with
    | none => simp [hc]
    | some c =>
      cases c with
      | live _ oldB =>
        simp only [hc]
        split <;> simp

theorem PhysState.ensureUnique_length_le (st : PhysState) (v : PhysVal) :
    st.cells.length ≤ (st.ensureUnique v).2.cells.length ∧
    (st.ensureUnique v).2.cells.length ≤ st.cells.length + 1 := by
  unfold PhysState.ensureUnique
  cases v with
  | imm _ => simp
  | ptr a =>
    cases hc : st.cells[a]? with
    | none => simp [hc]
    | some c =>
      cases c with
      | live sh pb =>
        cases sh <;> simp [hc]

/-! ## 2. 1-Bit Simulation Relation (`ValRel`, `BodyRel`, `SlotRel`, `SimHeap`) -/

/-- Value correspondence between abstract `Own.RVal` and physical `PhysVal` under address map `φ`. -/
def ValRel (φ : Nat → Option Nat) : RVal → PhysVal → Prop
  | .loc l, .ptr a => φ l = some a
  | .lit x, .imm w => w = .lit x
  | .ctor0 c, .imm w => w = .ctor0 c
  | .erased, .imm w => w = .erased
  | _, _ => False

/-- Body correspondence: identical constructor descriptor and pointwise `ValRel` on fields. -/
def BodyRel (φ : Nat → Option Nat) (b : Body) (pb : PhysBody) : Prop :=
  pb.ctor = b.ctor ∧ List.Forall₂ (ValRel φ) b.fields pb.fields

/-- Reset-slot correspondence under slot map `ψ : Nat → Option (Option Nat)`:
- a live logical reset shell `.loc l` matches `opt : Option Nat` when `ψ l = some opt`
  (`some a` for a physically unique reset cell, `none` for a false-shared reset);
- `.erased` matches `none`. -/
def SlotRel (ψ : Nat → Option (Option Nat)) : RVal → Option Nat → Prop
  | .loc l, opt => ψ l = some opt
  | .erased, none => True
  | _, _ => False

/-- Core 1-bit Perceus + Leaking heap simulation invariant linking `H : Own.Heap false` to
`st : PhysState` via:
- `φ : Nat → Option Nat`: injective map from normal live dynamic cells to in-bounds physical
  addresses with `BodyRel φ b pb` and uniqueness soundness `(sh = false → rc = 1)`.
- `ψ : Nat → Option (Option Nat)`: map from live reset-slot shell cells (`rc = 1`) to optional
  owned physical cell addresses (`some a` when unique, `none` when false-shared), strictly
  disjoint from `φ` and injective on `some a`. -/
structure SimHeap (H : Heap false) (st : PhysState)
    (φ : Nat → Option Nat) (ψ : Nat → Option (Option Nat)) : Prop where
  live_mapped : ∀ l rc b, H.cell? l = some (.live rc .dyn b) →
    (∃ a sh pb, φ l = some a ∧ ψ l = none ∧ a < st.cells.length ∧
      st.cells[a]? = some (.live sh pb) ∧ BodyRel φ b pb ∧ (sh = false → rc = 1)) ∨
    (φ l = none ∧ ∃ opt, ψ l = some opt ∧ rc = 1 ∧
      (∀ a, opt = some a → ∃ sh pb, a < st.cells.length ∧ st.cells[a]? = some (.live sh pb)))
  only_live_val : ∀ l a, φ l = some a →
    ∃ rc b, H.cell? l = some (.live rc .dyn b)
  only_live_slot : ∀ l opt, ψ l = some opt →
    ∃ b, H.cell? l = some (.live 1 .dyn b)
  inj_val : ∀ l₁ l₂ a, φ l₁ = some a → φ l₂ = some a → l₁ = l₂
  inj_slot : ∀ l₁ l₂ a, ψ l₁ = some (some a) → ψ l₂ = some (some a) → l₁ = l₂
  disjoint : ∀ l₁ l₂ a, φ l₁ = some a → ψ l₂ = some (some a) → False

/-! ## 3. Basic Structural Lemmas -/

theorem SimHeap.empty :
    SimHeap ({} : Heap false) PhysState.empty (fun _ => none) (fun _ => none) where
  live_mapped := by intro l rc b h; simp [Heap.cell?] at h
  only_live_val := by intro l a h; cases h
  only_live_slot := by intro l opt h; cases h
  inj_val := by intro l₁ l₂ a h; cases h
  inj_slot := by intro l₁ l₂ a h; cases h
  disjoint := by intro l₁ l₂ a h; cases h

theorem ValRel.of_agree {φ φ' : Nat → Option Nat} {v : RVal} {pv : PhysVal}
    (h : ValRel φ v pv) (hagree : ∀ l, v = .loc l → φ' l = φ l) : ValRel φ' v pv := by
  cases v <;> cases pv <;> simp only [ValRel] at h ⊢
  · rw [hagree _ rfl]; exact h
  · exact h
  · exact h
  · exact h

theorem ValRel.of_imm {φ : Nat → Option Nat} {v : RVal} (h : v.isImm = true) :
    ValRel φ v (.imm v) := by
  cases v <;> simp [RVal.isImm, ValRel] at h ⊢

theorem ValRel.imm_eq {φ : Nat → Option Nat} {v : RVal} {pv : PhysVal}
    (h : ValRel φ v pv) (hi : v.isImm = true) : pv = .imm v := by
  cases v <;> cases pv <;> simp [RVal.isImm, ValRel] at h hi ⊢ <;> exact h

theorem ValRel.loc_iff {φ : Nat → Option Nat} {l : Nat} {pv : PhysVal} :
    ValRel φ (.loc l) pv ↔ ∃ a, pv = .ptr a ∧ φ l = some a := by
  cases pv with
  | imm _ => simp [ValRel]
  | ptr a => simp [ValRel]

theorem ValRel.list_of_agree {φ φ' : Nat → Option Nat} {vs : List RVal} {pvs : List PhysVal}
    (h : List.Forall₂ (ValRel φ) vs pvs)
    (hagree : ∀ l, RVal.loc l ∈ vs → φ' l = φ l) :
    List.Forall₂ (ValRel φ') vs pvs := by
  induction h with
  | nil => exact .nil
  | cons hv _ ih =>
    refine .cons (hv.of_agree fun l he => hagree l (by simp [he])) ?_
    exact ih fun l hm => hagree l (List.mem_cons_of_mem _ hm)

theorem BodyRel.of_agree {φ φ' : Nat → Option Nat} {b : Body} {pb : PhysBody}
    (h : BodyRel φ b pb) (hagree : ∀ l, RVal.loc l ∈ b.fields → φ' l = φ l) :
    BodyRel φ' b pb :=
  ⟨h.1, ValRel.list_of_agree h.2 hagree⟩

/-- Updating `φ` at an unused location `l ∉ b.fields` preserves `BodyRel`. -/
theorem bodyRel_congr_unused {φ : Nat → Option Nat} {l : Nat} {val : Option Nat}
    {b : Body} {pb : PhysBody}
    (h : BodyRel φ b pb) (hunused : RVal.loc l ∉ b.fields) :
    BodyRel (Function.update φ l val) b pb :=
  h.of_agree fun k hk => by
    have hkl : k ≠ l := fun he => hunused (he ▸ hk)
    exact Function.update_of_ne hkl val φ

theorem SimHeap.live_at {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)}
    (hsim : SimHeap H st φ ψ) {l rc a : Nat} {b : Body}
    (hc : H.cell? l = some (.live rc .dyn b)) (hφ : φ l = some a) :
    ∃ sh pb, ψ l = none ∧ a < st.cells.length ∧ st.cells[a]? = some (.live sh pb) ∧
      BodyRel φ b pb ∧ (sh = false → rc = 1) := by
  rcases hsim.live_mapped l rc b hc with
    ⟨a', sh, pb, hφ', hψ, hlt, hcell, hbody, huniq⟩ | ⟨hφNone, _⟩
  · rw [hφ] at hφ'; cases hφ'
    exact ⟨sh, pb, hψ, hlt, hcell, hbody, huniq⟩
  · rw [hφ] at hφNone; cases hφNone

theorem SimHeap.slot_at {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)}
    (hsim : SimHeap H st φ ψ) {l a : Nat} {b : Body}
    (hc : H.cell? l = some (.live 1 .dyn b)) (hψ : ψ l = some (some a)) :
    ∃ sh pb, φ l = none ∧ a < st.cells.length ∧ st.cells[a]? = some (.live sh pb) := by
  rcases hsim.live_mapped l 1 b hc with
    ⟨_, _, _, _, hψNone, _, _, _, _⟩ | ⟨hφNone, opt, hψ', _, hopt⟩
  · rw [hψ] at hψNone; cases hψNone
  · rw [hψ] at hψ'; cases hψ'
    obtain ⟨sh, pb, hlt, hcell⟩ := hopt a rfl
    exact ⟨sh, pb, hφNone, hlt, hcell⟩

theorem SimHeap.val_slot_disjoint_dom {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)}
    (hsim : SimHeap H st φ ψ) {l a : Nat} (hφ : φ l = some a) : ψ l = none := by
  obtain ⟨rc, b, hc⟩ := hsim.only_live_val l a hφ
  obtain ⟨_, _, hψ, _, _, _, _⟩ := hsim.live_at hc hφ
  exact hψ

theorem SimHeap.slot_val_disjoint_dom {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)}
    (hsim : SimHeap H st φ ψ) {l : Nat} {opt : Option Nat} (hψ : ψ l = some opt) : φ l = none := by
  cases hφ : φ l with
  | none => rfl
  | some a =>
    have hψNone := hsim.val_slot_disjoint_dom hφ
    rw [hψ] at hψNone; cases hψNone

theorem SimHeap.lt_size {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)}
    (hsim : SimHeap H st φ ψ) {l a : Nat} (hφ : φ l = some a) : l < H.size := by
  obtain ⟨rc, b, hc⟩ := hsim.only_live_val l a hφ
  exact (Array.getElem?_eq_some_iff.mp hc).1

theorem SimHeap.slot_lt_size {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)}
    (hsim : SimHeap H st φ ψ) {l : Nat} {opt : Option Nat} (hψ : ψ l = some opt) : l < H.size := by
  obtain ⟨b, hc⟩ := hsim.only_live_slot l opt hψ
  exact (Array.getElem?_eq_some_iff.mp hc).1

theorem SimHeap.fresh_unmapped {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)}
    (hsim : SimHeap H st φ ψ) : φ H.size = none := by
  cases hφ : φ H.size with
  | none => rfl
  | some a => exact absurd (hsim.lt_size hφ) (Nat.lt_irrefl _)

theorem SimHeap.fresh_slot_unmapped {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)}
    (hsim : SimHeap H st φ ψ) : ψ H.size = none := by
  cases hψ : ψ H.size with
  | none => rfl
  | some opt => exact absurd (hsim.slot_lt_size hψ) (Nat.lt_irrefl _)

theorem SimHeap.addr_lt_length {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)}
    (hsim : SimHeap H st φ ψ) {l a : Nat} (hφ : φ l = some a) : a < st.cells.length := by
  obtain ⟨rc, b, hc⟩ := hsim.only_live_val l a hφ
  obtain ⟨_, _, _, hlt, _, _, _⟩ := hsim.live_at hc hφ
  exact hlt

theorem SimHeap.slot_addr_lt_length {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)}
    (hsim : SimHeap H st φ ψ) {l a : Nat} (hψ : ψ l = some (some a)) : a < st.cells.length := by
  obtain ⟨b, hc⟩ := hsim.only_live_slot l (some a) hψ
  obtain ⟨_, _, _, hlt, _⟩ := hsim.slot_at hc hψ
  exact hlt

theorem SimHeap.valRel_ne_fresh {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)}
    (hsim : SimHeap H st φ ψ) {v : RVal} {pv : PhysVal}
    (hv : ValRel φ v pv) : v ≠ .loc H.size := by
  intro he; subst he
  obtain ⟨a, _, hφ⟩ := ValRel.loc_iff.mp hv
  rw [hsim.fresh_unmapped] at hφ; cases hφ

theorem SimHeap.list_avoids_fresh {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)}
    (hsim : SimHeap H st φ ψ) {vs : List RVal} {pvs : List PhysVal}
    (h : List.Forall₂ (ValRel φ) vs pvs) : RVal.loc H.size ∉ vs := by
  induction h with
  | nil => simp
  | cons hv _ ih =>
    intro hm
    rcases List.mem_cons.mp hm with he | hm
    · exact hsim.valRel_ne_fresh hv he.symm
    · exact ih hm

theorem SimHeap.valRel_of_submap {H : Heap false} {H' : Heap false} {st st' : PhysState}
    {φ φ' : Nat → Option Nat} {ψ ψ' : Nat → Option (Option Nat)}
    (hsim : SimHeap H st φ ψ) (hsim' : SimHeap H' st' φ' ψ')
    (hsub : ∀ k a, φ' k = some a → φ k = some a)
    (hsubSlot : ∀ k opt, ψ' k = some opt → ψ k = some opt)
    {v : RVal} {pv : PhysVal}
    (hv : ValRel φ v pv)
    (hlive : ∀ l, v = .loc l → 0 < dynCount H' l) :
    ValRel φ' v pv := by
  cases v with
  | loc l =>
    obtain ⟨a, rfl, hφl⟩ := ValRel.loc_iff.mp hv
    have hd := hlive l rfl
    cases hc : H'.cell? l with
    | none => simp [dynCount, hc] at hd
    | some c =>
      cases c with
      | dead => simp [dynCount, hc] at hd
      | live rc m b =>
        cases m with
        | static => simp [dynCount, hc] at hd
        | dyn =>
          rcases hsim'.live_mapped l rc b hc with
            ⟨a', _, _, hφ'l, _, _, _, _, _⟩ | ⟨_, opt, hψ'l, _, _⟩
          · have heq := hsub l a' hφ'l
            rw [hφl] at heq; cases heq; exact hφ'l
          · have hψl := hsubSlot l opt hψ'l
            have hψNone := hsim.val_slot_disjoint_dom hφl
            rw [hψl] at hψNone; cases hψNone
  | lit _ | ctor0 _ | erased =>
    exact hv.of_agree (fun _ h => by cases h)

/-- Any step that preserves `SimHeap`, `ReachablePreserved H H' ext`, and submap stability below
`H.size` (on both `φ` and `ψ`) preserves the physical addresses of all locations reachable from
`ext` in `H`. -/
theorem reachable_addr_preserved {H H' : Heap false} {st st' : PhysState}
    {φ φ' : Nat → Option Nat} {ψ ψ' : Nat → Option (Option Nat)}
    {ext : Nat → Nat} {roots : List RVal}
    (hsim : SimHeap H st φ ψ)
    (hsim' : SimHeap H' st' φ' ψ')
    (hbal : Balance H ext roots)
    (hsub : ∀ k a, k < H.size → φ' k = some a → φ k = some a)
    (hsubSlot : ∀ k opt, k < H.size → ψ' k = some opt → ψ k = some opt)
    (hreach : ReachablePreserved H H' ext) :
    ∀ l, ReachableFrom H ext (.loc l) → φ' l = φ l := by
  intro l hr
  have hdyn : 0 < dynCount H l := hr.canDup hbal
  cases hcl : H.cell? l with
  | none => simp [dynCount, hcl] at hdyn
  | some c =>
    cases c with
    | dead => simp [dynCount, hcl] at hdyn
    | live rc m b =>
      cases m with
      | static => simp [dynCount, hcl] at hdyn
      | dyn =>
        have hlt : l < H.size := (Array.getElem?_eq_some_iff.mp hcl).1
        obtain ⟨rc', hcl'⟩ := hreach.2 l rc .dyn b hr hcl
        cases hφl : φ l with
        | some a =>
          have hψNone := hsim.val_slot_disjoint_dom hφl
          rcases hsim'.live_mapped l rc' b hcl' with
            ⟨a', _, _, hφ'l, _, _, _, _, _⟩ | ⟨_, opt, hψ'l, _, _⟩
          · have heq := hsub l a' hlt hφ'l
            rw [hφl] at heq; cases heq; exact hφ'l
          · have hψl := hsubSlot l opt hlt hψ'l
            rw [hψl] at hψNone; cases hψNone
        | none =>
          cases hφ'l : φ' l with
          | none => rfl
          | some a' =>
            have heq := hsub l a' hlt hφ'l
            rw [hφl] at heq; cases heq

/-! ## 4. Allocation (`simHeap_alloc`) & False-Sharing Re-pointing (`simHeap_repoint_unique`) -/

/-- Append-only physical `allocCell` refines `Own.Heap.alloc .rc`, preserving `SimHeap`, `ψ`,
and all existing `ValRel` witnesses, with `st'.cells.length = st.cells.length + 1`. -/
theorem simHeap_alloc {H : Heap false} {st st' : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)}
    {b : Body} {pb : PhysBody} {a : Nat}
    (hsim : SimHeap H st φ ψ) (hb : BodyRel φ b pb)
    (halloc : st.allocCell pb = (a, st')) :
    let φ' := Function.update φ H.size (some a)
    SimHeap (H.alloc .rc b).2 st' φ' ψ ∧
    ValRel φ' (H.alloc .rc b).1 (.ptr a) ∧
    (∀ v pv, ValRel φ v pv → ValRel φ' v pv) ∧
    st'.cells.length = st.cells.length + 1 := by
  simp only [PhysState.allocCell, Prod.mk.injEq] at halloc
  obtain ⟨rfl, rfl⟩ := halloc
  have hval_ext : ∀ (v : RVal) (pv : PhysVal),
      ValRel φ v pv → ValRel (Function.update φ H.size (some st.cells.length)) v pv := by
    intro v pv hv
    refine hv.of_agree fun l he => ?_
    have hne : l ≠ H.size := fun h => hsim.valRel_ne_fresh hv (by rw [he, h])
    exact Function.update_of_ne hne (some st.cells.length) φ
  have hbody_ext : ∀ (b₀ : Body) (pb₀ : PhysBody),
      BodyRel φ b₀ pb₀ → BodyRel (Function.update φ H.size (some st.cells.length)) b₀ pb₀ := by
    intro b₀ pb₀ hbr
    refine hbr.of_agree fun l hm => ?_
    have hne : l ≠ H.size := fun h => hsim.list_avoids_fresh hbr.2 (h ▸ hm)
    exact Function.update_of_ne hne (some st.cells.length) φ
  have hcell_alloc : ∀ k, (H.alloc .rc b).2.cell? k =
      if k = H.size then some (.live 1 .dyn b) else H.cell? k := by
    intro k
    simp only [Heap.alloc, Heap.cell?, Array.getElem?_push, Heap.size, AllocPol.mode]
    by_cases hk : k = H.cells.size <;> simp [hk]
  refine ⟨?_, by simp only [Heap.alloc, Heap.size, ValRel, Function.update_self],
    hval_ext, by simp⟩
  refine
    { live_mapped := by
        intro l rc bl hc
        rw [hcell_alloc] at hc
        by_cases hl : l = H.size
        · subst hl
          simp only [ite_true, Option.some.injEq, Cell.live.injEq] at hc
          obtain ⟨rfl, _, rfl⟩ := hc
          refine Or.inl ⟨st.cells.length, false, pb, Function.update_self H.size _ φ,
            hsim.fresh_slot_unmapped, by simp, by simp, hbody_ext b pb hb, fun _ => rfl⟩
        · rw [ite_eq_right hl] at hc
          rcases hsim.live_mapped l rc bl hc with
            ⟨al, shl, pbl, hφl, hψl, hltl, hcelll, hbodyl, huniql⟩ |
            ⟨hφNone, opt, hψl, hrc1, hopt⟩
          · refine Or.inl ⟨al, shl, pbl, by rw [Function.update_of_ne hl, hφl], hψl,
              by simp; omega, by rw [List.getElem?_append_left hltl]; exact hcelll,
              hbody_ext bl pbl hbodyl, huniql⟩
          · refine Or.inr ⟨by rw [Function.update_of_ne hl, hφNone], opt, hψl, hrc1, ?_⟩
            intro al hal
            obtain ⟨shl, pbl, hltl, hcelll⟩ := hopt al hal
            exact ⟨shl, pbl, by simp; omega, by rw [List.getElem?_append_left hltl]; exact hcelll⟩
      only_live_val := by
        intro l al hφ'
        by_cases hl : l = H.size
        · subst hl; exact ⟨1, b, by rw [hcell_alloc]; simp⟩
        · rw [Function.update_of_ne hl] at hφ'
          obtain ⟨rc, bl, hc⟩ := hsim.only_live_val l al hφ'
          exact ⟨rc, bl, by rw [hcell_alloc, ite_eq_right hl]; exact hc⟩
      only_live_slot := by
        intro l opt hψl
        have hlt : l < H.size := hsim.slot_lt_size hψl
        obtain ⟨bl, hc⟩ := hsim.only_live_slot l opt hψl
        exact ⟨bl, by rw [hcell_alloc, ite_eq_right (Nat.ne_of_lt hlt)]; exact hc⟩
      inj_val := by
        intro l₁ l₂ al h₁ h₂
        by_cases hl₁ : l₁ = H.size <;> by_cases hl₂ : l₂ = H.size
        · rw [hl₁, hl₂]
        · subst hl₁
          rw [Function.update_self] at h₁
          rw [Function.update_of_ne hl₂] at h₂
          cases h₁
          exact False.elim (Nat.lt_irrefl _ (hsim.addr_lt_length h₂))
        · subst hl₂
          rw [Function.update_of_ne hl₁] at h₁
          rw [Function.update_self] at h₂
          cases h₂
          exact False.elim (Nat.lt_irrefl _ (hsim.addr_lt_length h₁))
        · rw [Function.update_of_ne hl₁] at h₁
          rw [Function.update_of_ne hl₂] at h₂
          exact hsim.inj_val l₁ l₂ al h₁ h₂
      inj_slot := hsim.inj_slot
      disjoint := by
        intro l₁ l₂ al hφ' hψ₂
        by_cases hl₁ : l₁ = H.size
        · subst hl₁
          rw [Function.update_self] at hφ'
          cases hφ'
          exact Nat.lt_irrefl _ (hsim.slot_addr_lt_length hψ₂)
        · rw [Function.update_of_ne hl₁] at hφ'
          exact hsim.disjoint l₁ l₂ al hφ' hψ₂ }

/-- **False-sharing re-pointing lemma (`simHeap_repoint_unique`):**
When an exclusively owned unique cell `l` (`H.cell? l = some (.live 1 .dyn b)`, `φ l = some a`)
is cloned physically into a fresh unique cell `(aNew, st') = st.allocCell pb` (leaking `a`),
re-pointing `φ' := Function.update φ l (some aNew)` preserves `SimHeap H st' φ' ψ`, all
surviving `ValRel` witnesses outside `l`, and all addresses reachable from `ext`. -/
theorem simHeap_repoint_unique {H : Heap false} {st st' : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)} {ext : Nat → Nat}
    {l a aNew : Nat} {b : Body} {pb : PhysBody} {rest : List RVal}
    (hsim : SimHeap H st φ ψ)
    (hc : H.cell? l = some (.live 1 .dyn b))
    (hφl : φ l = some a)
    (hb : Balance H ext (.loc l :: rest))
    (hbody : BodyRel φ b pb)
    (halloc : st.allocCell pb = (aNew, st')) :
    let φ' := Function.update φ l (some aNew)
    SimHeap H st' φ' ψ ∧
    ValRel φ' (.loc l) (.ptr aNew) ∧
    (∀ u pu, ValRel φ u pu → (ExternalRoot ext u ∨ u ∈ rest) → ValRel φ' u pu) ∧
    (∀ k, ReachableFrom H ext (.loc k) → φ' k = φ k) ∧
    st'.cells.length = st.cells.length + 1 := by
  simp only [PhysState.allocCell, Prod.mk.injEq] at halloc
  obtain ⟨rfl, rfl⟩ := halloc
  obtain ⟨hextL, hrefsRestL, hedgeL, hrefsFieldsL, _, _, _⟩ := reuse_exclusive hc hb
  have hψl : ψ l = none := hsim.val_slot_disjoint_dom hφl
  have hnoL_self : RVal.loc l ∉ b.fields := refsIn_eq_zero hrefsFieldsL
  have hbody' : BodyRel (Function.update φ l (some st.cells.length)) b pb :=
    bodyRel_congr_unused hbody hnoL_self
  refine ⟨?_, by simp only [ValRel, Function.update_self], ?_, ?_, by simp⟩
  · refine
      { live_mapped := by
          intro k rck bk hck
          by_cases hkl : k = l
          · subst hkl
            rw [hc] at hck
            simp only [Option.some.injEq, Cell.live.injEq] at hck
            obtain ⟨rfl, _, rfl⟩ := hck
            exact Or.inl ⟨st.cells.length, false, pb, Function.update_self k _ φ, hψl,
              by simp, by simp, hbody', fun _ => rfl⟩
          · rcases hsim.live_mapped k rck bk hck with
              ⟨ak, shk, pbk, hφk, hψk, hltk, hcellk, hbodyk, huniqk⟩ |
              ⟨hφNone, opt, hψk, hrc1, hopt⟩
            · have havoidL : RVal.loc l ∉ bk.fields := fields_avoid hedgeL hck
              exact Or.inl ⟨ak, shk, pbk, by rw [Function.update_of_ne hkl, hφk], hψk,
                by simp; omega, by rw [List.getElem?_append_left hltk]; exact hcellk,
                bodyRel_congr_unused hbodyk havoidL, huniqk⟩
            · refine Or.inr ⟨by rw [Function.update_of_ne hkl, hφNone], opt, hψk, hrc1, ?_⟩
              intro ak hak
              obtain ⟨shk, pbk, hltk, hcellk⟩ := hopt ak hak
              exact ⟨shk, pbk, by simp; omega, by rw [List.getElem?_append_left hltk]; exact hcellk⟩
        only_live_val := by
          intro k ak hφ'
          by_cases hkl : k = l
          · subst hkl; exact ⟨1, b, hc⟩
          · rw [Function.update_of_ne hkl] at hφ'
            exact hsim.only_live_val k ak hφ'
        only_live_slot := hsim.only_live_slot
        inj_val := by
          intro l₁ l₂ ak h₁ h₂
          by_cases hl₁ : l₁ = l <;> by_cases hl₂ : l₂ = l
          · rw [hl₁, hl₂]
          · subst hl₁
            rw [Function.update_self] at h₁
            rw [Function.update_of_ne hl₂] at h₂
            cases h₁
            exact False.elim (Nat.lt_irrefl _ (hsim.addr_lt_length h₂))
          · subst hl₂
            rw [Function.update_of_ne hl₁] at h₁
            rw [Function.update_self] at h₂
            cases h₂
            exact False.elim (Nat.lt_irrefl _ (hsim.addr_lt_length h₁))
          · rw [Function.update_of_ne hl₁] at h₁
            rw [Function.update_of_ne hl₂] at h₂
            exact hsim.inj_val l₁ l₂ ak h₁ h₂
        inj_slot := hsim.inj_slot
        disjoint := by
          intro l₁ l₂ ak hφ' hψ₂
          by_cases hl₁ : l₁ = l
          · subst hl₁
            rw [Function.update_self] at hφ'
            cases hφ'
            exact Nat.lt_irrefl _ (hsim.slot_addr_lt_length hψ₂)
          · rw [Function.update_of_ne hl₁] at hφ'
            exact hsim.disjoint l₁ l₂ ak hφ' hψ₂ }
  · intro u pu hu hsurv
    refine hu.of_agree fun k hk => ?_
    have hkl : k ≠ l := by
      intro he; subst he; subst hk
      rcases hsurv with hext | hmem
      · simp [ExternalRoot, hextL] at hext
      · exact refsIn_eq_zero hrefsRestL hmem
    exact Function.update_of_ne hkl _ φ
  · intro k hr
    have hkl : k ≠ l := by
      intro he; subst he
      cases hr with
      | imm himm => exact himm k rfl
      | root h => omega
      | field _ hck hm =>
        have hnoL : RVal.loc k ∉ _ := fields_avoid hedgeL hck
        exact hnoL hm
    exact Function.update_of_ne hkl _ φ

/-! ## 5. Monotonic 1-Bit Sharing & Reference Count Increments -/

/-- Marking ANY physical address shared preserves `SimHeap` unconditionally (no change to `H`,
`φ`, or `ψ`). -/
theorem simHeap_markSharedAddr_mono {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)}
    (hsim : SimHeap H st φ ψ) (addr : Nat) :
    SimHeap H (st.markSharedAddr addr) φ ψ where
  live_mapped := by
    intro l rc b hc
    rcases hsim.live_mapped l rc b hc with
      ⟨a, sh, pb, hφl, hψl, hlt, hcell, hbody, huniq⟩ |
      ⟨hφNone, opt, hψl, hrc1, hopt⟩
    · by_cases h : addr = a
      · subst h
        exact Or.inl ⟨addr, true, pb, hφl, hψl, by simpa using hlt,
          st.markSharedAddr_getElem?_self hcell, hbody, fun hf => by cases hf⟩
      · exact Or.inl ⟨a, sh, pb, hφl, hψl, by simpa using hlt,
          by rw [st.markSharedAddr_getElem?_ne h]; exact hcell, hbody, huniq⟩
    · refine Or.inr ⟨hφNone, opt, hψl, hrc1, ?_⟩
      intro a ha
      obtain ⟨sh, pb, hlt, hcell⟩ := hopt a ha
      obtain ⟨sh', hcell', _⟩ := st.markSharedAddr_body_preserved (a := addr) hcell
      exact ⟨sh', pb, by simpa using hlt, hcell'⟩
  only_live_val := hsim.only_live_val
  only_live_slot := hsim.only_live_slot
  inj_val := hsim.inj_val
  inj_slot := hsim.inj_slot
  disjoint := hsim.disjoint

/-- Marking ANY physical value shared preserves `SimHeap` unconditionally. -/
theorem simHeap_markShared_mono {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)}
    (hsim : SimHeap H st φ ψ) (pv : PhysVal) :
    SimHeap H (st.markShared pv) φ ψ := by
  cases pv with
  | imm _ => exact hsim
  | ptr a => exact simHeap_markSharedAddr_mono hsim a

/-- Marking ANY list of physical values shared preserves `SimHeap` unconditionally. -/
theorem simHeap_markSharedList_mono {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)}
    (hsim : SimHeap H st φ ψ) (pvs : List PhysVal) :
    SimHeap H (st.markSharedList pvs) φ ψ := by
  induction pvs generalizing st with
  | nil => exact hsim
  | cons pv pvs ih => exact ih (simHeap_markShared_mono hsim pv)

/-- Physical 1-bit `markShared` refines `Own.Rc.inc` (for every count `n : Nat`) with identical
`φ`, `ψ`, and `cells.length`. -/
theorem simHeap_inc {H H' : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)} {v : RVal} {pv : PhysVal} {n : Nat}
    (hsim : SimHeap H st φ ψ) (hv : ValRel φ v pv)
    (hinc : IxCC.Own.Rc.inc H v n = some H') :
    SimHeap H' (st.markShared pv) φ ψ ∧ (st.markShared pv).cells.length = st.cells.length := by
  refine ⟨?_, st.markShared_length pv⟩
  cases v with
  | lit _ | ctor0 _ | erased =>
    have hpv : pv = .imm _ := hv.imm_eq rfl
    subst hpv
    simp only [IxCC.Own.Rc.inc, IxCC.Own.Rc.changeCount, Option.some.injEq] at hinc
    subst hinc
    exact hsim
  | loc l =>
    obtain ⟨a, rfl, hφl⟩ := ValRel.loc_iff.mp hv
    obtain ⟨rc, b, hc⟩ := hsim.only_live_val l a hφl
    obtain ⟨sh, pb, hψl, ha, hcell, hbody, _⟩ := hsim.live_at hc hφl
    have hl : l < H.size := (Array.getElem?_eq_some_iff.mp hc).1
    simp only [IxCC.Own.Rc.inc, IxCC.Own.Rc.changeCount, hc] at hinc
    by_cases hrc : rc = 0
    · simp [hrc] at hinc
    · have hrcn : rc + n ≠ 0 := by omega
      simp only [beq_iff_eq, hrc, hrcn, ite_false, bind, Option.bind, Option.some.injEq] at hinc
      subst hinc
      refine
        { live_mapped := by
            intro k rck bk hck
            rw [setCell_cell H l _ hl k] at hck
            by_cases hk : l = k
            · subst hk
              simp only [ite_true, Option.some.injEq, Cell.live.injEq] at hck
              obtain ⟨rfl, _, rfl⟩ := hck
              exact Or.inl ⟨a, true, pb, hφl, hψl, by simpa using ha,
                st.markSharedAddr_getElem?_self hcell, hbody, fun hf => by cases hf⟩
            · rw [ite_eq_right hk] at hck
              rcases hsim.live_mapped k rck bk hck with
                ⟨ak, shk, pbk, hφk, hψk, hltk, hcellk, hbodyk, huniqk⟩ |
                ⟨hφNone, opt, hψk, hrc1, hopt⟩
              · have hne : a ≠ ak := fun he => hk (hsim.inj_val l k a hφl (he ▸ hφk))
                exact Or.inl ⟨ak, shk, pbk, hφk, hψk, by simpa using hltk,
                  by simp only [PhysState.markShared]; rw [st.markSharedAddr_getElem?_ne hne]; exact hcellk,
                  hbodyk, huniqk⟩
              · refine Or.inr ⟨hφNone, opt, hψk, hrc1, ?_⟩
                intro ak hak
                obtain ⟨shk, pbk, hltk, hcellk⟩ := hopt ak hak
                obtain ⟨shk', hcellk', _⟩ := st.markSharedAddr_body_preserved (a := a) hcellk
                exact ⟨shk', pbk, by simpa using hltk, hcellk'⟩
          only_live_val := by
            intro k ak hφk
            by_cases hk : l = k
            · subst hk
              exact ⟨rc + n, b, by rw [setCell_cell H l _ hl l]; simp⟩
            · obtain ⟨rck, bk, hck⟩ := hsim.only_live_val k ak hφk
              exact ⟨rck, bk, by rw [setCell_cell H l _ hl k, ite_eq_right hk]; exact hck⟩
          only_live_slot := by
            intro k opt hψk
            have hk : l ≠ k := by
              intro he; subst he; rw [hψl] at hψk; cases hψk
            obtain ⟨bk, hck⟩ := hsim.only_live_slot k opt hψk
            exact ⟨bk, by rw [setCell_cell H l _ hl k, ite_eq_right hk]; exact hck⟩
          inj_val := hsim.inj_val
          inj_slot := hsim.inj_slot
          disjoint := hsim.disjoint }

/-- Backward counterpart of `simHeap_inc` under `CanDup H v`. -/
theorem simHeap_inc_backward {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)}
    {v : RVal} {pv : PhysVal} {n : Nat}
    (hsim : SimHeap H st φ ψ) (hv : ValRel φ v pv) (hdup : CanDup H v) :
    ∃ H', IxCC.Own.Rc.inc H v n = some H' ∧
      SimHeap H' (st.markShared pv) φ ψ ∧
      (st.markShared pv).cells.length = st.cells.length := by
  have hinc : ∃ H', IxCC.Own.Rc.inc H v n = some H' := by
    cases v with
    | lit _ | ctor0 _ | erased => exact ⟨H, rfl⟩
    | loc l =>
      simp only [CanDup] at hdup
      cases hc : H.cell? l with
      | none => simp [dynCount, hc] at hdup
      | some c =>
        cases c with
        | dead => simp [dynCount, hc] at hdup
        | live rc m b =>
          cases m with
          | static => simp [dynCount, hc] at hdup
          | dyn => exact ⟨_, inc_dyn hc (by simpa [dynCount, hc] using hdup) n⟩
  obtain ⟨H', hH'⟩ := hinc
  obtain ⟨hsim', hlen⟩ := simHeap_inc hsim hv hH'
  exact ⟨H', hH', hsim', hlen⟩

/-- Physical 1-bit `markSharedList` refines `Own.Plain.incList` with identical `φ`, `ψ`, and
`cells.length`. -/
theorem simHeap_incList {H H' : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)}
    {vs : List RVal} {pvs : List PhysVal}
    (hsim : SimHeap H st φ ψ) (hvs : List.Forall₂ (ValRel φ) vs pvs)
    (hinc : incList H vs = some H') :
    SimHeap H' (st.markSharedList pvs) φ ψ ∧
    (st.markSharedList pvs).cells.length = st.cells.length := by
  refine ⟨?_, st.markSharedList_length pvs⟩
  induction hvs generalizing H st with
  | nil =>
    simp only [incList, Option.some.injEq] at hinc
    subst hinc; exact hsim
  | @cons x px xs pxs hv hrest ih =>
    simp only [incList, bind, Option.bind] at hinc
    cases hi : IxCC.Own.Rc.inc H x 1 with
    | none => simp [hi] at hinc
    | some H₁ =>
      rw [hi] at hinc
      exact ih (simHeap_inc hsim hv hi).1 hinc

theorem inc_preserves_cell_body {H H' : Heap false} {v : RVal} {n : Nat}
    (hinc : IxCC.Own.Rc.inc H v n = some H') :
    H'.size = H.size ∧
    (∀ k rc b, H.cell? k = some (.live rc .dyn b) →
      ∃ rc', rc ≤ rc' ∧ H'.cell? k = some (.live rc' .dyn b)) ∧
    (∀ k, dynCount H k ≤ dynCount H' k) := by
  cases v with
  | loc l =>
    simp only [IxCC.Own.Rc.inc, IxCC.Own.Rc.changeCount] at hinc
    cases hc : H.cell? l with
    | none => simp [hc] at hinc
    | some c =>
      rw [hc] at hinc
      cases c with
      | dead => simp at hinc
      | live rcm m bm =>
        cases m with
        | static =>
          simp only [Option.some.injEq] at hinc; subst hinc
          exact ⟨rfl, fun _ rc _ h => ⟨rc, Nat.le_refl _, h⟩, fun _ => Nat.le_refl _⟩
        | dyn =>
          by_cases hrc : rcm = 0
          · simp [hrc] at hinc
          · have hrcn : rcm + n ≠ 0 := by omega
            simp only [beq_iff_eq, hrc, hrcn, ite_false, bind, Option.bind, Option.some.injEq] at hinc
            subst hinc
            have hl : l < H.size := (Array.getElem?_eq_some_iff.mp hc).1
            refine ⟨setCell_size H l _, ?_, ?_⟩
            · intro k rc b hck
              rw [setCell_cell H l _ hl k]
              by_cases hlk : l = k
              · subst hlk
                rw [hc] at hck
                simp only [Option.some.injEq, Cell.live.injEq] at hck
                obtain ⟨rfl, _, rfl⟩ := hck
                exact ⟨rcm + n, by omega, by simp⟩
              · rw [ite_eq_right hlk]; exact ⟨rc, Nat.le_refl _, hck⟩
            · intro k
              simp only [dynCount, setCell_cell H l _ hl k]
              by_cases hlk : l = k
              · subst hlk; simp [hc]
              · simp [hlk]
  | lit _ | ctor0 _ | erased =>
    simp only [IxCC.Own.Rc.inc, IxCC.Own.Rc.changeCount, Option.some.injEq] at hinc
    subst hinc
    exact ⟨rfl, fun _ rc _ h => ⟨rc, Nat.le_refl _, h⟩, fun _ => Nat.le_refl _⟩

theorem incList_preserves_cell_body {H H' : Heap false} {xs : List RVal}
    (hinc : incList H xs = some H') :
    H'.size = H.size ∧
    (∀ k rc b, H.cell? k = some (.live rc .dyn b) →
      ∃ rc', rc ≤ rc' ∧ H'.cell? k = some (.live rc' .dyn b)) ∧
    (∀ k, dynCount H k ≤ dynCount H' k) := by
  induction xs generalizing H with
  | nil =>
    simp only [incList, Option.some.injEq] at hinc; subst hinc
    exact ⟨rfl, fun _ rc _ h => ⟨rc, Nat.le_refl _, h⟩, fun _ => Nat.le_refl _⟩
  | cons x xs ih =>
    simp only [incList, bind, Option.bind] at hinc
    cases hi : IxCC.Own.Rc.inc H x 1 with
    | none => simp [hi] at hinc
    | some H₁ =>
      rw [hi] at hinc
      obtain ⟨hs₁, hb₁, hd₁⟩ := inc_preserves_cell_body hi
      obtain ⟨hs₂, hb₂, hd₂⟩ := ih hinc
      refine ⟨hs₂.trans hs₁, ?_, fun k => Nat.le_trans (hd₁ k) (hd₂ k)⟩
      intro k rc b hck
      obtain ⟨rc₁, hle₁, hck₁⟩ := hb₁ k rc b hck
      obtain ⟨rc₂, hle₂, hck₂⟩ := hb₂ k rc₁ b hck₁
      exact ⟨rc₂, Nat.le_trans hle₁ hle₂, hck₂⟩

/-- Backward counterpart of `simHeap_incList` when every value in `vs` is `CanDup`. -/
theorem simHeap_incList_backward {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)}
    {vs : List RVal} {pvs : List PhysVal}
    (hsim : SimHeap H st φ ψ) (hvs : List.Forall₂ (ValRel φ) vs pvs)
    (hdup : ∀ v ∈ vs, CanDup H v) :
    ∃ H', incList H vs = some H' ∧
      SimHeap H' (st.markSharedList pvs) φ ψ ∧
      (st.markSharedList pvs).cells.length = st.cells.length := by
  induction hvs generalizing H st with
  | nil => exact ⟨H, rfl, hsim, rfl⟩
  | @cons x px xs pxs hv hrest ih =>
    have hx : CanDup H x := hdup x List.mem_cons_self
    obtain ⟨H₁, hi, hsim₁, _⟩ := simHeap_inc_backward (n := 1) hsim hv hx
    have hdyn := (inc_preserves_cell_body hi).2.2
    have hdup₁ : ∀ u ∈ xs, CanDup H₁ u := by
      intro u hu
      have hdu := hdup u (List.mem_cons_of_mem _ hu)
      cases u with
      | loc l => simp only [CanDup] at hdu ⊢; have := hdyn l; omega
      | lit _ | ctor0 _ | erased => trivial
    obtain ⟨H₂, hi₂, hsim₂, _⟩ := ih hsim₁ hdup₁
    exact ⟨H₂, by simp [incList, hi, hi₂], hsim₂, st.markSharedList_length (px :: pxs)⟩

theorem incList_balance {H : Heap false} {ext : Nat → Nat} {pending xs : List RVal}
    (hb : Balance H ext pending) (hdup : ∀ u ∈ xs, CanDup H u) :
    ∃ H', incList H xs = some H' ∧ Balance H' ext (xs ++ pending) := by
  induction xs generalizing H pending with
  | nil => exact ⟨H, rfl, hb⟩
  | cons x xs ih =>
    have hx : CanDup H x := hdup x (by simp)
    obtain ⟨H₁, hi, hb₁, _⟩ := inc_root hb hx
    have hdyn := (inc_preserves_cell_body hi).2.2
    have hdup₁ : ∀ u ∈ xs, CanDup H₁ u := by
      intro u hu
      have hdu := hdup u (List.mem_cons_of_mem _ hu)
      cases u with
      | loc l => simp only [CanDup] at hdu ⊢; have := hdyn l; omega
      | lit _ | ctor0 _ | erased => trivial
    obtain ⟨H₂, hi₂, hb₂⟩ := ih hb₁ hdup₁
    refine ⟨H₂, by simp [incList, hi, hi₂], ?_⟩
    intro k
    have h2 := hb₂ k
    rw [refsIn_append] at h2
    simp only [List.cons_append, refsIn] at h2 ⊢
    rw [refsIn_append]
    omega

theorem reachablePreserved_incN {H H' : Heap false} {ext : Nat → Nat} {v : RVal} {n : Nat}
    (hinc : IxCC.Own.Rc.inc H v n = some H') :
    ReachablePreserved H H' ext := by
  obtain ⟨hsz, hcb, _⟩ := inc_preserves_cell_body hinc
  refine ⟨by omega, fun l rc m b _ hc => ?_⟩
  cases m with
  | dyn =>
    obtain ⟨rc', _, hc'⟩ := hcb l rc b hc
    exact ⟨rc', hc'⟩
  | static =>
    cases v with
    | lit _ | ctor0 _ | erased =>
      simp only [IxCC.Own.Rc.inc, changeCount, Option.some.injEq] at hinc
      subst hinc; exact ⟨rc, hc⟩
    | loc k =>
      cases hck : H.cell? k with
      | none => simp [IxCC.Own.Rc.inc, changeCount, hck] at hinc
      | some ck =>
        cases ck with
        | dead => simp [IxCC.Own.Rc.inc, changeCount, hck] at hinc
        | live rck mk bk =>
          cases mk with
          | static =>
            simp only [IxCC.Own.Rc.inc, changeCount, hck, Option.some.injEq] at hinc
            subst hinc; exact ⟨rc, hc⟩
          | dyn =>
            by_cases hz : rck = 0
            · simp [IxCC.Own.Rc.inc, changeCount, hck, hz] at hinc
            · have hk : k < H.size := (Array.getElem?_eq_some_iff.mp hck).1
              rw [inc_dyn hck (by omega) n, Option.some.injEq] at hinc
              subst hinc
              have hne : k ≠ l := by
                intro he; subst he; rw [hc] at hck; cases hck
              rw [setCell_cell H k _ hk l, ite_eq_right hne]
              exact ⟨rc, hc⟩

theorem reachablePreserved_incList {H H' : Heap false} {ext : Nat → Nat} {xs : List RVal}
    (hinc : incList H xs = some H') :
    ReachablePreserved H H' ext := by
  induction xs generalizing H with
  | nil =>
    simp only [incList, Option.some.injEq] at hinc; subst hinc
    exact ReachablePreserved.refl H ext
  | cons x xs ih =>
    simp only [incList, bind, Option.bind] at hinc
    cases hi : IxCC.Own.Rc.inc H x 1 with
    | none => simp [hi] at hinc
    | some H₁ =>
      rw [hi] at hinc
      exact (ReachablePreserved.inc hi).trans (ih hinc)

/-! ## 6. FBIP In-Place Reuse & False-Sharing Reuse-via-Alloc -/

/-- **FBIP In-Place Reuse Theorem:**
Reusing a unique dynamic cell `l` (`rc = 1`, `φ l = some a`) for a new body `b'` in
`Own.Rc.reuseCell` is refined by `st.reuseInPlace a pb'` at the EXACT same physical address `a`
with ZERO allocations (`st'.cells.length = st.cells.length`) and unchanged `ψ`. -/
theorem simHeap_reuseInPlace {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)} {ext : Nat → Nat}
    {l a : Nat} {b b' : Body} {pb' : PhysBody} {rest : List RVal}
    (hsim : SimHeap H st φ ψ)
    (hc : H.cell? l = some (.live 1 .dyn b))
    (hb : Balance H ext (.loc l :: rest))
    (hφl : φ l = some a)
    (hbody' : BodyRel (Function.update (Function.update φ l none) H.size (some a)) b' pb') :
    let φ' := Function.update (Function.update φ l none) H.size (some a)
    let st' := st.reuseInPlace a pb'
    ∃ H', reuseCell H l b' = some (.loc H.size, H') ∧
      SimHeap H' st' φ' ψ ∧
      st'.cells.length = st.cells.length := by
  have hl : l < H.size := (Array.getElem?_eq_some_iff.mp hc).1
  obtain ⟨_, _, hedgeL, _, _, hedgeS, _⟩ := reuse_exclusive hc hb
  have ha : a < st.cells.length := hsim.addr_lt_length hφl
  have hψl : ψ l = none := hsim.val_slot_disjoint_dom hφl
  refine ⟨reusedHeap H l b', reuseCell_some hc, ?_, by simp [PhysState.reuseInPlace]⟩
  refine
    { live_mapped := by
        intro k rck bk hck
        rw [reusedHeap_cell hl b' k] at hck
        by_cases hks : k = H.size
        · subst hks
          simp only [ite_true, Option.some.injEq, Cell.live.injEq] at hck
          obtain ⟨rfl, _, rfl⟩ := hck
          refine Or.inl ⟨a, false, pb', Function.update_self H.size (some a) (Function.update φ l none),
            hsim.fresh_slot_unmapped, by simpa [PhysState.reuseInPlace] using ha,
            by simp [PhysState.reuseInPlace, List.getElem?_set_self ha], hbody', fun _ => rfl⟩
        · rw [ite_eq_right hks] at hck
          by_cases hkl : l = k
          · simp [hkl] at hck
          · rw [ite_eq_right hkl] at hck
            rcases hsim.live_mapped k rck bk hck with
              ⟨ak, shk, pbk, hφk, hψk, hltk, hcellk, hbodyk, huniqk⟩ |
              ⟨hφNone, opt, hψk, hrc1, hopt⟩
            · have hne : a ≠ ak := fun he => hkl (hsim.inj_val l k a hφl (he ▸ hφk))
              have hkl' : k ≠ l := Ne.symm hkl
              have havoidL : RVal.loc l ∉ bk.fields := fields_avoid hedgeL hck
              have havoidS : RVal.loc H.size ∉ bk.fields := fields_avoid hedgeS hck
              refine Or.inl ⟨ak, shk, pbk,
                by rw [Function.update_of_ne hks, Function.update_of_ne hkl', hφk], hψk,
                by simpa [PhysState.reuseInPlace] using hltk,
                by simp only [PhysState.reuseInPlace]; rw [List.getElem?_set_ne hne]; exact hcellk,
                hbodyk.of_agree fun j hj => ?_, huniqk⟩
              have hjs : j ≠ H.size := fun h => havoidS (h ▸ hj)
              have hjl : j ≠ l := fun h => havoidL (h ▸ hj)
              rw [Function.update_of_ne hjs, Function.update_of_ne hjl]
            · refine Or.inr ⟨by rw [Function.update_of_ne hks, Function.update_of_ne (Ne.symm hkl),
                hφNone], opt, hψk, hrc1, ?_⟩
              intro ak hak
              subst hak
              have hne : a ≠ ak := fun he => hsim.disjoint l k a hφl (he ▸ hψk)
              obtain ⟨shk, pbk, hltk, hcellk⟩ := hopt ak rfl
              exact ⟨shk, pbk, by simpa [PhysState.reuseInPlace] using hltk,
                by simp only [PhysState.reuseInPlace]; rw [List.getElem?_set_ne hne]; exact hcellk⟩
      only_live_val := by
        intro k ak hφ'
        by_cases hks : k = H.size
        · subst hks; exact ⟨1, b', reusedHeap_new H l b'⟩
        · rw [Function.update_of_ne hks] at hφ'
          by_cases hkl : k = l
          · subst hkl; rw [Function.update_self] at hφ'; cases hφ'
          · rw [Function.update_of_ne hkl] at hφ'
            obtain ⟨rck, bk, hck⟩ := hsim.only_live_val k ak hφ'
            refine ⟨rck, bk, ?_⟩
            rw [reusedHeap_cell hl b' k, ite_eq_right hks, ite_eq_right (Ne.symm hkl)]
            exact hck
      only_live_slot := by
        intro k opt hψk
        have hlt : k < H.size := hsim.slot_lt_size hψk
        have hkl : l ≠ k := by intro he; subst he; rw [hψl] at hψk; cases hψk
        obtain ⟨bk, hck⟩ := hsim.only_live_slot k opt hψk
        refine ⟨bk, ?_⟩
        rw [reusedHeap_cell hl b' k, ite_eq_right (Nat.ne_of_lt hlt), ite_eq_right hkl]
        exact hck
      inj_val := by
        intro k₁ k₂ ak h₁ h₂
        by_cases h₁s : k₁ = H.size <;> by_cases h₂s : k₂ = H.size
        · rw [h₁s, h₂s]
        · subst h₁s
          rw [Function.update_self] at h₁
          rw [Function.update_of_ne h₂s] at h₂
          by_cases h₂l : k₂ = l
          · subst h₂l; rw [Function.update_self] at h₂; cases h₂
          · rw [Function.update_of_ne h₂l] at h₂
            cases h₁; exact False.elim (h₂l (hsim.inj_val k₂ l a h₂ hφl))
        · subst h₂s
          rw [Function.update_of_ne h₁s] at h₁
          rw [Function.update_self] at h₂
          by_cases h₁l : k₁ = l
          · subst h₁l; rw [Function.update_self] at h₁; cases h₁
          · rw [Function.update_of_ne h₁l] at h₁
            cases h₂; exact False.elim (h₁l (hsim.inj_val k₁ l a h₁ hφl))
        · rw [Function.update_of_ne h₁s] at h₁
          rw [Function.update_of_ne h₂s] at h₂
          by_cases h₁l : k₁ = l
          · subst h₁l; rw [Function.update_self] at h₁; cases h₁
          · by_cases h₂l : k₂ = l
            · subst h₂l; rw [Function.update_self] at h₂; cases h₂
            · rw [Function.update_of_ne h₁l] at h₁
              rw [Function.update_of_ne h₂l] at h₂
              exact hsim.inj_val k₁ k₂ ak h₁ h₂
      inj_slot := hsim.inj_slot
      disjoint := by
        intro k₁ k₂ ak hφ' hψ₂
        by_cases h₁s : k₁ = H.size
        · subst h₁s
          rw [Function.update_self] at hφ'; cases hφ'
          exact hsim.disjoint l k₂ a hφl hψ₂
        · rw [Function.update_of_ne h₁s] at hφ'
          by_cases h₁l : k₁ = l
          · subst h₁l; rw [Function.update_self] at hφ'; cases hφ'
          · rw [Function.update_of_ne h₁l] at hφ'
            exact hsim.disjoint k₁ k₂ ak hφ' hψ₂ }

/-- Convenience corollary of `simHeap_reuseInPlace` when `b'` is related under the pre-reuse map
`φ` and avoids `.loc l`. -/
theorem simHeap_reuseInPlace_of_old {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)} {ext : Nat → Nat}
    {l a : Nat} {b b' : Body} {pb' : PhysBody} {rest : List RVal}
    (hsim : SimHeap H st φ ψ)
    (hc : H.cell? l = some (.live 1 .dyn b))
    (hb : Balance H ext (.loc l :: rest))
    (hφl : φ l = some a)
    (hbody' : BodyRel φ b' pb')
    (hnoL : RVal.loc l ∉ b'.fields) :
    let φ' := Function.update (Function.update φ l none) H.size (some a)
    let st' := st.reuseInPlace a pb'
    ∃ H', reuseCell H l b' = some (.loc H.size, H') ∧
      SimHeap H' st' φ' ψ ∧
      st'.cells.length = st.cells.length := by
  have hnoS : RVal.loc H.size ∉ b'.fields := hsim.list_avoids_fresh hbody'.2
  have hbodyNew : BodyRel (Function.update (Function.update φ l none) H.size (some a)) b' pb' :=
    hbody'.of_agree fun j hj => by
      have hjs : j ≠ H.size := fun h => hnoS (h ▸ hj)
      have hjl : j ≠ l := fun h => hnoL (h ▸ hj)
      rw [Function.update_of_ne hjs, Function.update_of_ne hjl]
  exact simHeap_reuseInPlace hsim hc hb hφl hbodyNew

/-- **False-sharing reuse-via-alloc bridge (`simHeap_reuseAlloc_of_old`):**
When logical `reuseCell H l b'` kills unique cell `l` (`φ l = some a`, e.g. false-shared
`sh = true`) and allocates logical `H.size`, while physical execution leaks `a` and allocates a
fresh unique cell `(aNew, st') = st.allocCell pb'`, mapping `l ↦ none` and `H.size ↦ some aNew`
preserves `SimHeap` and `ψ`. -/
theorem simHeap_reuseAlloc_of_old {H : Heap false} {st st' : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)} {ext : Nat → Nat}
    {l a aNew : Nat} {b b' : Body} {pb' : PhysBody} {rest : List RVal}
    (hsim : SimHeap H st φ ψ)
    (hc : H.cell? l = some (.live 1 .dyn b))
    (hb : Balance H ext (.loc l :: rest))
    (hφl : φ l = some a)
    (hbody' : BodyRel φ b' pb')
    (hnoL : RVal.loc l ∉ b'.fields)
    (halloc : st.allocCell pb' = (aNew, st')) :
    let φ' := Function.update (Function.update φ l none) H.size (some aNew)
    ∃ H', reuseCell H l b' = some (.loc H.size, H') ∧
      SimHeap H' st' φ' ψ ∧
      st'.cells.length = st.cells.length + 1 := by
  simp only [PhysState.allocCell, Prod.mk.injEq] at halloc
  obtain ⟨rfl, rfl⟩ := halloc
  have hl : l < H.size := (Array.getElem?_eq_some_iff.mp hc).1
  obtain ⟨_, _, hedgeL, _, _, hedgeS, _⟩ := reuse_exclusive hc hb
  have hψl : ψ l = none := hsim.val_slot_disjoint_dom hφl
  have hnoS : RVal.loc H.size ∉ b'.fields := hsim.list_avoids_fresh hbody'.2
  have hbodyNew : BodyRel (Function.update (Function.update φ l none) H.size (some st.cells.length))
      b' pb' :=
    hbody'.of_agree fun j hj => by
      have hjs : j ≠ H.size := fun h => hnoS (h ▸ hj)
      have hjl : j ≠ l := fun h => hnoL (h ▸ hj)
      rw [Function.update_of_ne hjs, Function.update_of_ne hjl]
  refine ⟨reusedHeap H l b', reuseCell_some hc, ?_, by simp⟩
  refine
    { live_mapped := by
        intro k rck bk hck
        rw [reusedHeap_cell hl b' k] at hck
        by_cases hks : k = H.size
        · subst hks
          simp only [ite_true, Option.some.injEq, Cell.live.injEq] at hck
          obtain ⟨rfl, _, rfl⟩ := hck
          exact Or.inl ⟨st.cells.length, false, pb',
            Function.update_self H.size (some st.cells.length) (Function.update φ l none),
            hsim.fresh_slot_unmapped, by simp, by simp, hbodyNew, fun _ => rfl⟩
        · rw [ite_eq_right hks] at hck
          by_cases hkl : l = k
          · simp [hkl] at hck
          · rw [ite_eq_right hkl] at hck
            rcases hsim.live_mapped k rck bk hck with
              ⟨ak, shk, pbk, hφk, hψk, hltk, hcellk, hbodyk, huniqk⟩ |
              ⟨hφNone, opt, hψk, hrc1, hopt⟩
            · have havoidL : RVal.loc l ∉ bk.fields := fields_avoid hedgeL hck
              have havoidS : RVal.loc H.size ∉ bk.fields := fields_avoid hedgeS hck
              refine Or.inl ⟨ak, shk, pbk,
                by rw [Function.update_of_ne hks, Function.update_of_ne (Ne.symm hkl), hφk], hψk,
                by simp; omega, by rw [List.getElem?_append_left hltk]; exact hcellk,
                hbodyk.of_agree fun j hj => ?_, huniqk⟩
              have hjs : j ≠ H.size := fun h => havoidS (h ▸ hj)
              have hjl : j ≠ l := fun h => havoidL (h ▸ hj)
              rw [Function.update_of_ne hjs, Function.update_of_ne hjl]
            · refine Or.inr ⟨by rw [Function.update_of_ne hks, Function.update_of_ne (Ne.symm hkl),
                hφNone], opt, hψk, hrc1, ?_⟩
              intro ak hak
              obtain ⟨shk, pbk, hltk, hcellk⟩ := hopt ak hak
              exact ⟨shk, pbk, by simp; omega, by rw [List.getElem?_append_left hltk]; exact hcellk⟩
      only_live_val := by
        intro k ak hφ'
        by_cases hks : k = H.size
        · subst hks; exact ⟨1, b', reusedHeap_new H l b'⟩
        · rw [Function.update_of_ne hks] at hφ'
          by_cases hkl : k = l
          · subst hkl; rw [Function.update_self] at hφ'; cases hφ'
          · rw [Function.update_of_ne hkl] at hφ'
            obtain ⟨rck, bk, hck⟩ := hsim.only_live_val k ak hφ'
            refine ⟨rck, bk, ?_⟩
            rw [reusedHeap_cell hl b' k, ite_eq_right hks, ite_eq_right (Ne.symm hkl)]
            exact hck
      only_live_slot := by
        intro k opt hψk
        have hlt : k < H.size := hsim.slot_lt_size hψk
        have hkl : l ≠ k := by intro he; subst he; rw [hψl] at hψk; cases hψk
        obtain ⟨bk, hck⟩ := hsim.only_live_slot k opt hψk
        refine ⟨bk, ?_⟩
        rw [reusedHeap_cell hl b' k, ite_eq_right (Nat.ne_of_lt hlt), ite_eq_right hkl]
        exact hck
      inj_val := by
        intro k₁ k₂ ak h₁ h₂
        by_cases h₁s : k₁ = H.size <;> by_cases h₂s : k₂ = H.size
        · rw [h₁s, h₂s]
        · subst h₁s
          rw [Function.update_self] at h₁
          rw [Function.update_of_ne h₂s] at h₂
          by_cases h₂l : k₂ = l
          · subst h₂l; rw [Function.update_self] at h₂; cases h₂
          · rw [Function.update_of_ne h₂l] at h₂
            cases h₁; exact False.elim (Nat.lt_irrefl _ (hsim.addr_lt_length h₂))
        · subst h₂s
          rw [Function.update_of_ne h₁s] at h₁
          rw [Function.update_self] at h₂
          by_cases h₁l : k₁ = l
          · subst h₁l; rw [Function.update_self] at h₁; cases h₁
          · rw [Function.update_of_ne h₁l] at h₁
            cases h₂; exact False.elim (Nat.lt_irrefl _ (hsim.addr_lt_length h₁))
        · rw [Function.update_of_ne h₁s] at h₁
          rw [Function.update_of_ne h₂s] at h₂
          by_cases h₁l : k₁ = l
          · subst h₁l; rw [Function.update_self] at h₁; cases h₁
          · by_cases h₂l : k₂ = l
            · subst h₂l; rw [Function.update_self] at h₂; cases h₂
            · rw [Function.update_of_ne h₁l] at h₁
              rw [Function.update_of_ne h₂l] at h₂
              exact hsim.inj_val k₁ k₂ ak h₁ h₂
      inj_slot := hsim.inj_slot
      disjoint := by
        intro k₁ k₂ ak hφ' hψ₂
        by_cases h₁s : k₁ = H.size
        · subst h₁s
          rw [Function.update_self] at hφ'; cases hφ'
          exact Nat.lt_irrefl _ (hsim.slot_addr_lt_length hψ₂)
        · rw [Function.update_of_ne h₁s] at hφ'
          by_cases h₁l : k₁ = l
          · subst h₁l; rw [Function.update_self] at hφ'; cases hφ'
          · rw [Function.update_of_ne h₁l] at hφ'
            exact hsim.disjoint k₁ k₂ ak hφ' hψ₂ }

/-! ## 7. Leaking No-Op Recursive Release (`simHeap_dropAll`) -/

theorem dropAll_nil (H : Heap false) : dropAll H [] = some H := by
  rw [dropAll.eq_def]

theorem dropAll_cons_step {H H₁ : Heap false} {v : RVal} {ps ps₁ : List RVal}
    (hstep : releaseOne H v ps = some (H₁, ps₁)) :
    dropAll H (v :: ps) = dropAll H₁ ps₁ := by
  rw [dropAll.eq_def]
  dsimp only
  split <;> simp_all

theorem dropAll_cons_none {H : Heap false} {v : RVal} {ps : List RVal}
    (hstep : releaseOne H v ps = none) :
    dropAll H (v :: ps) = none := by
  rw [dropAll.eq_def]
  dsimp only
  split <;> simp_all

theorem dropAll_imms (H : Heap false) (vs : List RVal) (himms : ∀ v ∈ vs, v.isImm = true) :
    dropAll H vs = some H := by
  induction vs with
  | nil => exact dropAll_nil H
  | cons v vs ih =>
    have hv : v.isImm = true := himms v (by simp)
    have hstep : releaseOne H v vs = some (H, vs) := by
      cases v <;> simp [RVal.isImm, releaseOne] at hv ⊢
    rw [dropAll_cons_step hstep]
    exact ih fun u hu => himms u (List.mem_cons_of_mem _ hu)

/-- A unique dynamic cell owned exclusively by `external` (`ext l > 0`) is never modified
during `dropAll H pending`. -/
theorem dropAll_preserves_unique_external (H : Heap false) (pending : List RVal)
    {H' : Heap false} {ext : Nat → Nat} {l : Nat} {b : Body}
    (hb : Balance H ext pending)
    (hc : H.cell? l = some (.live 1 .dyn b))
    (hext : 0 < ext l)
    (hdrop : dropAll H pending = some H') :
    H'.cell? l = some (.live 1 .dyn b) := by
  match hpend : pending with
  | [] =>
    rw [dropAll_nil] at hdrop; cases hdrop; exact hc
  | v :: ps =>
    cases hstep : releaseOne H v ps with
    | none => rw [dropAll_cons_none hstep] at hdrop; cases hdrop
    | some p =>
      rcases p with ⟨H₁, ps₁⟩
      rw [dropAll_cons_step hstep] at hdrop
      have hbl := hb l
      have hdyn : dynCount H l = 1 := by simp [dynCount, hc]
      rw [hdyn] at hbl
      have href0 : refsIn l (v :: ps) = 0 := by omega
      have hvne : v ≠ .loc l := by intro he; subst he; simp [refsIn] at href0
      have hb₁ : Balance H₁ ext ps₁ := by
        obtain ⟨H₁', ps₁', hstep', hb₁'⟩ := releaseOne_balance hb
        rw [hstep] at hstep'; cases hstep'; exact hb₁'
      have hc₁ : H₁.cell? l = some (.live 1 .dyn b) := by
        cases v with
        | loc k =>
          have hkl : k ≠ l := fun h => hvne (by rw [h])
          cases hck : H.cell? k with
          | none => simp [releaseOne, hck] at hstep
          | some ck =>
            cases ck with
            | dead => simp [releaseOne, hck] at hstep
            | live rck mk bk =>
              cases mk with
              | static =>
                simp only [releaseOne, hck, Option.some.injEq, Prod.mk.injEq] at hstep
                obtain ⟨rfl, rfl⟩ := hstep; exact hc
              | dyn =>
                have hklt : k < H.size := (Array.getElem?_eq_some_iff.mp hck).1
                cases rck with
                | zero => simp [releaseOne, hck] at hstep
                | succ rck =>
                  cases rck with
                  | zero =>
                    simp only [releaseOne, hck, Option.some.injEq, Prod.mk.injEq] at hstep
                    obtain ⟨rfl, rfl⟩ := hstep
                    rw [setCell_cell H k .dead hklt l, ite_eq_right hkl]; exact hc
                  | succ rck =>
                    simp only [releaseOne, hck, Option.some.injEq, Prod.mk.injEq] at hstep
                    obtain ⟨rfl, rfl⟩ := hstep
                    rw [setCell_cell H k _ hklt l, ite_eq_right hkl]; exact hc
        | lit _ | ctor0 _ | erased =>
          simp only [releaseOne, Option.some.injEq, Prod.mk.injEq] at hstep
          obtain ⟨rfl, rfl⟩ := hstep; exact hc
      exact dropAll_preserves_unique_external H₁ ps₁ hb₁ hc₁ hext hdrop
termination_by (mass H, pending.length)
decreasing_by
  have hd := Prod.lex_def.mp (releaseOne_decreases hstep)
  apply Prod.lex_def.mpr
  rcases hd with hd | ⟨he, hd⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨he, by omega⟩

theorem balance_split_pending {H : Heap false} {ext : Nat → Nat} {xs ys : List RVal}
    (hb : Balance H ext (xs ++ ys)) :
    Balance H (fun k => ext k + refsIn k ys) xs := by
  intro k
  have h := hb k
  rw [refsIn_append] at h
  simp only []
  omega

theorem balance_merge_pending {H : Heap false} {ext : Nat → Nat} {ys : List RVal}
    (hb : Balance H (fun k => ext k + refsIn k ys) []) :
    Balance H ext ys := by
  intro k
  have h := hb k
  simp only [refsIn] at h
  omega

/-- Single `releaseOne` step preserves `SimHeap` with ZERO physical mutation (`st' = st`). -/
theorem simHeap_releaseOne {H H' : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)}
    {ext : Nat → Nat} {v : RVal} {ps ps' : List RVal}
    (hsim : SimHeap H st φ ψ)
    (hb : Balance H ext (v :: ps))
    (hstep : releaseOne H v ps = some (H', ps')) :
    ∃ φ' ψ',
      SimHeap H' st φ' ψ' ∧
      (∀ k a, φ' k = some a → φ k = some a) ∧
      (∀ k opt, ψ' k = some opt → ψ k = some opt) ∧
      (∀ k rc b, H'.cell? k = some (.live rc .dyn b) → φ' k = φ k ∧ ψ' k = ψ k) := by
  cases v with
  | lit _ | ctor0 _ | erased =>
    simp only [releaseOne, Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    exact ⟨φ, ψ, hsim, fun _ _ h => h, fun _ _ h => h, fun _ _ _ _ => ⟨rfl, rfl⟩⟩
  | loc l =>
    cases hc : H.cell? l with
    | none => simp [releaseOne, hc] at hstep
    | some c =>
      cases c with
      | dead => simp [releaseOne, hc] at hstep
      | live rc m b =>
        cases m with
        | static =>
          simp only [releaseOne, hc, Option.some.injEq, Prod.mk.injEq] at hstep
          obtain ⟨rfl, rfl⟩ := hstep
          exact ⟨φ, ψ, hsim, fun _ _ h => h, fun _ _ h => h, fun _ _ _ _ => ⟨rfl, rfl⟩⟩
        | dyn =>
          have hl : l < H.size := (Array.getElem?_eq_some_iff.mp hc).1
          cases rc with
          | zero => simp [releaseOne, hc] at hstep
          | succ rc =>
            cases rc with
            | zero =>
              -- Final drop (rc = 1 → dead): unmap `l` from both `φ` and `ψ`, leave `st` untouched!
              simp only [releaseOne, hc, Option.some.injEq, Prod.mk.injEq] at hstep
              obtain ⟨rfl, rfl⟩ := hstep
              have hedgeL : edgeCount H l = 0 := by
                have hbl := hb l
                simp only [dynCount, hc, refsIn, ite_true] at hbl
                omega
              refine ⟨Function.update φ l none, Function.update ψ l none, ?_, ?_, ?_, ?_⟩
              · refine
                  { live_mapped := by
                      intro k rck bk hck
                      rw [setCell_cell H l .dead hl k] at hck
                      by_cases hkl : l = k
                      · simp [hkl] at hck
                      · rw [ite_eq_right hkl] at hck
                        have hkl' : k ≠ l := Ne.symm hkl
                        rcases hsim.live_mapped k rck bk hck with
                          ⟨ak, shk, pbk, hφk, hψk, hltk, hcellk, hbodyk, huniqk⟩ |
                          ⟨hφNone, opt, hψk, hrc1, hopt⟩
                        · have havoidL : RVal.loc l ∉ bk.fields := fields_avoid hedgeL hck
                          exact Or.inl ⟨ak, shk, pbk,
                            by rw [Function.update_of_ne hkl', hφk],
                            by rw [Function.update_of_ne hkl', hψk],
                            hltk, hcellk, bodyRel_congr_unused hbodyk havoidL, huniqk⟩
                        · exact Or.inr ⟨by rw [Function.update_of_ne hkl', hφNone], opt,
                            by rw [Function.update_of_ne hkl', hψk], hrc1, hopt⟩
                    only_live_val := by
                      intro k ak hφk
                      by_cases hkl : k = l
                      · subst hkl; simp at hφk
                      · rw [Function.update_of_ne hkl] at hφk
                        obtain ⟨rck, bk, hck⟩ := hsim.only_live_val k ak hφk
                        exact ⟨rck, bk, by rw [setCell_cell H l .dead hl k, ite_eq_right (Ne.symm hkl)]; exact hck⟩
                    only_live_slot := by
                      intro k opt hψk
                      by_cases hkl : k = l
                      · subst hkl; simp at hψk
                      · rw [Function.update_of_ne hkl] at hψk
                        obtain ⟨bk, hck⟩ := hsim.only_live_slot k opt hψk
                        exact ⟨bk, by rw [setCell_cell H l .dead hl k, ite_eq_right (Ne.symm hkl)]; exact hck⟩
                    inj_val := by
                      intro k₁ k₂ ak h₁ h₂
                      by_cases h₁l : k₁ = l
                      · subst h₁l; simp at h₁
                      · by_cases h₂l : k₂ = l
                        · subst h₂l; simp at h₂
                        · rw [Function.update_of_ne h₁l] at h₁
                          rw [Function.update_of_ne h₂l] at h₂
                          exact hsim.inj_val k₁ k₂ ak h₁ h₂
                    inj_slot := by
                      intro k₁ k₂ ak h₁ h₂
                      by_cases h₁l : k₁ = l
                      · subst h₁l; simp at h₁
                      · by_cases h₂l : k₂ = l
                        · subst h₂l; simp at h₂
                        · rw [Function.update_of_ne h₁l] at h₁
                          rw [Function.update_of_ne h₂l] at h₂
                          exact hsim.inj_slot k₁ k₂ ak h₁ h₂
                    disjoint := by
                      intro k₁ k₂ ak h₁ h₂
                      by_cases h₁l : k₁ = l
                      · subst h₁l; simp at h₁
                      · by_cases h₂l : k₂ = l
                        · subst h₂l; simp at h₂
                        · rw [Function.update_of_ne h₁l] at h₁
                          rw [Function.update_of_ne h₂l] at h₂
                          exact hsim.disjoint k₁ k₂ ak h₁ h₂ }
              · intro k ak hφk
                by_cases hkl : k = l
                · subst hkl; simp at hφk
                · rwa [Function.update_of_ne hkl] at hφk
              · intro k opt hψk
                by_cases hkl : k = l
                · subst hkl; simp at hψk
                · rwa [Function.update_of_ne hkl] at hψk
              · intro k rck bk hck
                have hkl : k ≠ l := by
                  intro he; subst he
                  rw [setCell_cell H k .dead hl k] at hck; simp at hck
                exact ⟨Function.update_of_ne hkl none φ, Function.update_of_ne hkl none ψ⟩
            | succ rc =>
              -- Shared drop (rc + 2 → rc + 1): cell `l` MUST already have `sh = true`, so `st`,
              -- `φ`, and `ψ` are ALL unchanged!
              simp only [releaseOne, hc, Option.some.injEq, Prod.mk.injEq] at hstep
              obtain ⟨rfl, rfl⟩ := hstep
              rcases hsim.live_mapped l (rc + 2) b hc with
                ⟨a, sh, pb, hφl, hψl, ha, hcell, hbody, huniq⟩ | ⟨_, _, _, hrc1, _⟩
              · have hsh : sh = true := by
                  cases sh with
                  | true => rfl
                  | false => exact absurd (huniq rfl) (by omega)
                subst hsh
                refine ⟨φ, ψ, ?_, fun _ _ h => h, fun _ _ h => h, fun _ _ _ _ => ⟨rfl, rfl⟩⟩
                exact
                  { live_mapped := by
                      intro k rck bk hck
                      rw [setCell_cell H l _ hl k] at hck
                      by_cases hkl : l = k
                      · subst hkl
                        simp only [ite_true, Option.some.injEq, Cell.live.injEq] at hck
                        obtain ⟨rfl, _, rfl⟩ := hck
                        exact Or.inl ⟨a, true, pb, hφl, hψl, ha, hcell, hbody, fun hf => by cases hf⟩
                      · rw [ite_eq_right hkl] at hck
                        exact hsim.live_mapped k rck bk hck
                    only_live_val := by
                      intro k ak hφk
                      by_cases hkl : l = k
                      · subst hkl
                        exact ⟨rc + 1, b, by rw [setCell_cell H l _ hl l]; simp⟩
                      · obtain ⟨rck, bk, hck⟩ := hsim.only_live_val k ak hφk
                        exact ⟨rck, bk, by rw [setCell_cell H l _ hl k, ite_eq_right hkl]; exact hck⟩
                    only_live_slot := by
                      intro k opt hψk
                      have hkl : l ≠ k := by intro he; subst he; rw [hψl] at hψk; cases hψk
                      obtain ⟨bk, hck⟩ := hsim.only_live_slot k opt hψk
                      exact ⟨bk, by rw [setCell_cell H l _ hl k, ite_eq_right hkl]; exact hck⟩
                    inj_val := hsim.inj_val
                    inj_slot := hsim.inj_slot
                    disjoint := hsim.disjoint }
              · omega

private theorem dropAll_live_preserved (H : Heap false) (vs : List RVal) {H' : Heap false}
    (hdrop : dropAll H vs = some H') :
    ∀ k rc' b, H'.cell? k = some (.live rc' .dyn b) →
      ∃ rc, H.cell? k = some (.live rc .dyn b) := by
  match hvs : vs with
  | [] =>
    rw [dropAll_nil] at hdrop; cases hdrop
    intro k rc' b h; exact ⟨rc', h⟩
  | v :: ps =>
    cases hstep : releaseOne H v ps with
    | none => rw [dropAll_cons_none hstep] at hdrop; cases hdrop
    | some p =>
      rcases p with ⟨H₁, ps₁⟩
      rw [dropAll_cons_step hstep] at hdrop
      intro k rc' b hk'
      obtain ⟨rc₁, hk₁⟩ := dropAll_live_preserved H₁ ps₁ hdrop k rc' b hk'
      cases v with
      | lit _ | ctor0 _ | erased =>
        simp only [releaseOne, Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep; exact ⟨rc₁, hk₁⟩
      | loc l =>
        cases hc : H.cell? l with
        | none => simp [releaseOne, hc] at hstep
        | some c =>
          cases c with
          | dead => simp [releaseOne, hc] at hstep
          | live rcl ml bl =>
            cases ml with
            | static =>
              simp only [releaseOne, hc, Option.some.injEq, Prod.mk.injEq] at hstep
              obtain ⟨rfl, rfl⟩ := hstep; exact ⟨rc₁, hk₁⟩
            | dyn =>
              have hl : l < H.size := (Array.getElem?_eq_some_iff.mp hc).1
              cases rcl with
              | zero => simp [releaseOne, hc] at hstep
              | succ rcl =>
                cases rcl with
                | zero =>
                  simp only [releaseOne, hc, Option.some.injEq, Prod.mk.injEq] at hstep
                  obtain ⟨rfl, rfl⟩ := hstep
                  rw [setCell_cell H l .dead hl k] at hk₁
                  by_cases hlk : l = k
                  · simp [hlk] at hk₁
                  · rw [ite_eq_right hlk] at hk₁; exact ⟨rc₁, hk₁⟩
                | succ rcl =>
                  simp only [releaseOne, hc, Option.some.injEq, Prod.mk.injEq] at hstep
                  obtain ⟨rfl, rfl⟩ := hstep
                  rw [setCell_cell H l _ hl k] at hk₁
                  by_cases hlk : l = k
                  · subst hlk
                    simp only [ite_true, Option.some.injEq, Cell.live.injEq] at hk₁
                    obtain ⟨_, _, rfl⟩ := hk₁
                    exact ⟨rcl + 2, hc⟩
                  · rw [ite_eq_right hlk] at hk₁; exact ⟨rc₁, hk₁⟩
termination_by (mass H, vs.length)
decreasing_by
  have hd := Prod.lex_def.mp (releaseOne_decreases hstep)
  apply Prod.lex_def.mpr
  rcases hd with hd | ⟨he, hd⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨he, by omega⟩

/-- **Complete Leaking Release Simulation (`simHeap_dropAll`):**
Under `Balance H ext vs` and `SimHeap H st φ ψ`, logical `Own.Rc.dropAll H vs` succeeds and
preserves `SimHeap` with the **EXACT SAME physical state `st`** (zero writes, zero allocations,
zero fuel), preserving `φ` and `ψ` on every surviving live cell and every cell reachable from
`ext`. -/
theorem simHeap_dropAll (H : Heap false) (vs : List RVal)
    {st : PhysState} {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)}
    {ext : Nat → Nat}
    (hsim : SimHeap H st φ ψ)
    (hb : Balance H ext vs) :
    ∃ H' φ' ψ',
      dropAll H vs = some H' ∧
      SimHeap H' st φ' ψ' ∧
      Balance H' ext [] ∧
      (∀ k a, φ' k = some a → φ k = some a) ∧
      (∀ k opt, ψ' k = some opt → ψ k = some opt) ∧
      (∀ k rc b, H'.cell? k = some (.live rc .dyn b) → φ' k = φ k ∧ ψ' k = ψ k) ∧
      ReachablePreserved H H' ext ∧
      (∀ l, ReachableFrom H ext (.loc l) → φ' l = φ l) := by
  match hvs : vs with
  | [] =>
    refine ⟨H, φ, ψ, dropAll_nil H, hsim, hb, fun _ _ h => h, fun _ _ h => h,
      fun _ _ _ _ => ⟨rfl, rfl⟩, ReachablePreserved.refl H ext, fun _ _ => rfl⟩
  | v :: ps =>
    obtain ⟨H₁, ps₁, hstep, hb₁⟩ := releaseOne_balance hb
    obtain ⟨φ₁, ψ₁, hsim₁, hsub₁, hsubS₁, hlive₁⟩ := simHeap_releaseOne hsim hb hstep
    obtain ⟨H', φ', ψ', hdrop₁, hsim', hb', hsub₂, hsubS₂, hlive₂, _, _⟩ :=
      simHeap_dropAll H₁ ps₁ hsim₁ hb₁
    have hdrop : dropAll H (v :: ps) = some H' := by rw [dropAll_cons_step hstep]; exact hdrop₁
    have hsub : ∀ k a, φ' k = some a → φ k = some a := fun k a h => hsub₁ k a (hsub₂ k a h)
    have hsubS : ∀ k opt, ψ' k = some opt → ψ k = some opt := fun k opt h => hsubS₁ k opt (hsubS₂ k opt h)
    have hreach : ReachablePreserved H H' ext := ReachablePreserved.dropAll H (v :: ps) hb hdrop
    have haddr := reachable_addr_preserved hsim hsim' hb
      (fun k a _ h => hsub k a h) (fun k opt _ h => hsubS k opt h) hreach
    refine ⟨H', φ', ψ', hdrop, hsim', hb', hsub, hsubS, ?_, hreach, haddr⟩
    intro k rc b hck
    obtain ⟨hφ2, hψ2⟩ := hlive₂ k rc b hck
    obtain ⟨rc₁, hck₁⟩ := dropAll_live_preserved H₁ ps₁ hdrop₁ k rc b hck
    obtain ⟨hφ1, hψ1⟩ := hlive₁ k rc₁ b hck₁
    exact ⟨hφ2.trans hφ1, hψ2.trans hψ1⟩
termination_by (mass H, vs.length)
decreasing_by
  have hd := Prod.lex_def.mp (releaseOne_decreases hstep)
  apply Prod.lex_def.mpr
  rcases hd with hd | ⟨he, hd⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨he, by omega⟩

theorem simHeap_dropAll_heapOk {H : Heap false} {vs : List RVal}
    {st : PhysState} {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)}
    {ext : Nat → Nat}
    (hsim : SimHeap H st φ ψ)
    (hok : HeapOk H)
    (hb : Balance H ext vs) :
    ∃ H' φ' ψ',
      dropAll H vs = some H' ∧
      SimHeap H' st φ' ψ' ∧
      Balance H' ext [] ∧
      HeapOk H' := by
  obtain ⟨H', φ', ψ', hdrop, hsim', hb', _, _, _, _, _⟩ := simHeap_dropAll H vs hsim hb
  obtain ⟨H'', hdrop'', _, hok'⟩ := dropAll_heapOk H vs hb hok
  rw [hdrop] at hdrop''; cases hdrop''
  exact ⟨H', φ', ψ', hdrop, hsim', hb', hok'⟩

/-! ## 8. 1-Bit Plain-RC Operations (`reset`, `reuseSlot`, `dropSlot`, `ensureUnique`) -/

theorem forall₂_filterMap_zipIdx {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys)
    (p : Nat → Bool) (k : Nat) :
    List.Forall₂ R
      ((xs.zipIdx k).filterMap fun (u, j) => if p j then some u else none)
      ((ys.zipIdx k).filterMap fun (u, j) => if p j then some u else none) := by
  induction h generalizing k with
  | nil => simp [List.zipIdx]
  | cons hxy _ ih =>
    simp only [List.zipIdx_cons, List.filterMap_cons]
    cases hp : p k
    · exact ih (k + 1)
    · exact .cons hxy (ih (k + 1))

theorem refsIn_filterMap_zipIdx_partition (l : Nat) (p : Nat → Bool)
    (xs : List RVal) (k : Nat) :
    refsIn l ((xs.zipIdx k).filterMap fun (u, j) => if p j then some u else none) +
    refsIn l ((xs.zipIdx k).filterMap fun (u, j) => if !p j then some u else none) =
    refsIn l xs := by
  induction xs generalizing k with
  | nil => simp [refsIn]
  | cons x xs ih =>
    cases hp : p k <;> simp [List.zipIdx_cons, refsIn, hp, ← ih (k + 1)] <;> omega

theorem mem_of_mem_filterMap_zipIdx {α : Type} {xs : List α} {p : Nat → Bool} {k : Nat} {u : α}
    (h : u ∈ (xs.zipIdx k).filterMap fun (x, j) => if p j then some x else none) : u ∈ xs := by
  induction xs generalizing k with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.zipIdx_cons, List.filterMap_cons] at h
    cases hp : p k <;> simp only [hp] at h
    · exact List.mem_cons_of_mem _ (ih h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

theorem refsIn_imms (k : Nat) {vs : List RVal} (himms : ∀ u ∈ vs, u.isImm = true) :
    refsIn k vs = 0 := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have hv : v.isImm = true := himms v (by simp)
    have hne : v ≠ .loc k := by cases v <;> simp [RVal.isImm] at hv ⊢
    simp [refsIn, hne, ih fun u hu => himms u (List.mem_cons_of_mem _ hu)]

theorem resetShell_fields_imm (ctor : IxCC.Fir.CtorInfo) :
    ∀ u ∈ (resetShell ctor).fields, u.isImm = true := by
  intro u hu
  simp only [resetShell, List.mem_replicate] at hu
  rw [hu.2]; rfl

private theorem testBit_fieldsMask_zero (fields : List (Option IxCC.Fir.Var)) :
    Nat.testBit (fieldsMask fields) 0 =
      match fields with | some _ :: _ => true | _ => false := by
  cases fields with
  | nil => rfl
  | cons o rest =>
    cases o with
    | none =>
      simp only [fieldsMask, Nat.testBit_zero]
      have : (2 * fieldsMask rest) % 2 = 0 := by omega
      simp [this]
    | some _ =>
      simp only [fieldsMask, Nat.testBit_zero]
      have : (1 + 2 * fieldsMask rest) % 2 = 1 := by omega
      simp [this]

private theorem testBit_fieldsMask_succ (o : Option IxCC.Fir.Var)
    (rest : List (Option IxCC.Fir.Var)) (j : Nat) :
    Nat.testBit (fieldsMask (o :: rest)) (j + 1) = Nat.testBit (fieldsMask rest) j := by
  cases o with
  | none =>
    simp only [fieldsMask, Nat.testBit_succ]
    congr 1
    omega
  | some _ =>
    simp only [fieldsMask, Nat.testBit_succ]
    congr 1
    omega

private theorem filterMap_zipIdx_shift {α : Type} (xs : List α) (p : Nat → Bool) (k : Nat) :
    (xs.zipIdx (k + 1)).filterMap (fun (x, j) => if p j then some x else none) =
    (xs.zipIdx k).filterMap (fun (x, j) => if p (j + 1) then some x else none) := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.zipIdx_cons, List.filterMap_cons]
    cases p (k + 1) <;> simp [ih]

/-- Exact equivalence between zipping `xs` with `fields : List (Option Var)` and indexing `xs`
against `fieldsMask fields` (for ALL lengths). -/
theorem filterMap_zip_eq_filterMap_zipIdx_fieldsMask {α : Type} :
    ∀ (xs : List α) (fields : List (Option IxCC.Fir.Var)),
      (xs.zip fields).filterMap (fun (x, opt) => if opt.isSome then some x else none) =
      (xs.zipIdx 0).filterMap (fun (x, j) => if Nat.testBit (fieldsMask fields) j then some x else none)
  | [], _ => by simp [List.zipIdx]
  | x :: xs, [] => by
    simp only [List.zip_nil_right, List.filterMap_nil, fieldsMask, List.zipIdx_cons,
      Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, List.filterMap_cons]
    have hzero : ∀ (ys : List α) (k : Nat),
        (ys.zipIdx k).filterMap (fun _ => (none : Option α)) = [] := by
      intro ys; induction ys with
      | nil => intro _; rfl
      | cons y ys ih => intro k; simp [ih]
    exact (hzero xs 1).symm
  | x :: xs, o :: rest => by
    simp only [List.zip_cons_cons, List.filterMap_cons, List.zipIdx_cons]
    rw [testBit_fieldsMask_zero (o :: rest), filterMap_zipIdx_shift]
    have hfun : (fun (p : α × Nat) =>
        if Nat.testBit (fieldsMask (o :: rest)) (p.2 + 1) then some p.1 else none) =
      (fun (p : α × Nat) =>
        if Nat.testBit (fieldsMask rest) p.2 then some p.1 else none) := by
      funext ⟨y, j⟩
      rw [testBit_fieldsMask_succ]
    rw [hfun]
    cases o with
    | none => simpa using filterMap_zip_eq_filterMap_zipIdx_fieldsMask xs rest
    | some _ => simpa using filterMap_zip_eq_filterMap_zipIdx_fieldsMask xs rest

/-- Helper: registering a unique logical reset shell `H.size` (`reusedHeap H l (resetShell ctor)`)
into slot map `ψ` (owning `opt` — either `some a` on unique reset or `none` on false-shared
reset) while unmapping `l` from `φ`. -/
private theorem simHeap_reset_shell_step {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)} {ext : Nat → Nat}
    {l a : Nat} {b : Body} {ctor : IxCC.Fir.CtorInfo} {rest : List RVal}
    {opt : Option Nat}
    (hsim : SimHeap H st φ ψ)
    (hc : H.cell? l = some (.live 1 .dyn b))
    (hb : Balance H ext (.loc l :: rest))
    (hφl : φ l = some a)
    (hopt : ∀ a', opt = some a' → a' = a) :
    let φ₁ := Function.update φ l none
    let ψ₁ := Function.update ψ H.size (some opt)
    SimHeap (reusedHeap H l (resetShell ctor)) st φ₁ ψ₁ := by
  have hl : l < H.size := (Array.getElem?_eq_some_iff.mp hc).1
  obtain ⟨_, _, hedgeL, _, _, hedgeS, _⟩ := reuse_exclusive hc hb
  obtain ⟨sh, pb, hψl, ha, hcellA, _, _⟩ := hsim.live_at hc hφl
  refine
    { live_mapped := by
        intro k rck bk hck
        rw [reusedHeap_cell hl (resetShell ctor) k] at hck
        by_cases hks : k = H.size
        · subst hks
          simp only [ite_true, Option.some.injEq, Cell.live.injEq] at hck
          obtain ⟨rfl, _, rfl⟩ := hck
          refine Or.inr ⟨by rw [Function.update_of_ne (Nat.ne_of_gt hl), hsim.fresh_unmapped],
            opt, Function.update_self H.size (some opt) ψ, rfl, ?_⟩
          intro a' ha'
          have heq := hopt a' ha'
          subst heq
          exact ⟨sh, pb, ha, hcellA⟩
        · rw [ite_eq_right hks] at hck
          by_cases hkl : l = k
          · simp [hkl] at hck
          · rw [ite_eq_right hkl] at hck
            have hkl' : k ≠ l := Ne.symm hkl
            rcases hsim.live_mapped k rck bk hck with
              ⟨ak, shk, pbk, hφk, hψk, hltk, hcellk, hbodyk, huniqk⟩ |
              ⟨hφNone, optk, hψk, hrc1, hoptk⟩
            · have havoidL : RVal.loc l ∉ bk.fields := fields_avoid hedgeL hck
              exact Or.inl ⟨ak, shk, pbk,
                by rw [Function.update_of_ne hkl', hφk],
                by rw [Function.update_of_ne hks, hψk],
                hltk, hcellk, bodyRel_congr_unused hbodyk havoidL, huniqk⟩
            · exact Or.inr ⟨by rw [Function.update_of_ne hkl', hφNone], optk,
                by rw [Function.update_of_ne hks, hψk], hrc1, hoptk⟩
      only_live_val := by
        intro k ak hφk
        by_cases hkl : k = l
        · subst hkl; rw [Function.update_self] at hφk; cases hφk
        · rw [Function.update_of_ne hkl] at hφk
          have hlt : k < H.size := hsim.lt_size hφk
          obtain ⟨rck, bk, hck⟩ := hsim.only_live_val k ak hφk
          exact ⟨rck, bk, by rw [reusedHeap_cell hl _ k, ite_eq_right (Nat.ne_of_lt hlt),
            ite_eq_right (Ne.symm hkl)]; exact hck⟩
      only_live_slot := by
        intro k optk hψk
        by_cases hks : k = H.size
        · subst hks; exact ⟨resetShell ctor, reusedHeap_new H l (resetShell ctor)⟩
        · rw [Function.update_of_ne hks] at hψk
          have hkl : l ≠ k := by intro he; subst he; rw [hψl] at hψk; cases hψk
          obtain ⟨bk, hck⟩ := hsim.only_live_slot k optk hψk
          exact ⟨bk, by rw [reusedHeap_cell hl _ k, ite_eq_right hks, ite_eq_right hkl]; exact hck⟩
      inj_val := by
        intro k₁ k₂ ak h₁ h₂
        by_cases h₁l : k₁ = l
        · subst h₁l; rw [Function.update_self] at h₁; cases h₁
        · by_cases h₂l : k₂ = l
          · subst h₂l; rw [Function.update_self] at h₂; cases h₂
          · rw [Function.update_of_ne h₁l] at h₁
            rw [Function.update_of_ne h₂l] at h₂
            exact hsim.inj_val k₁ k₂ ak h₁ h₂
      inj_slot := by
        intro k₁ k₂ ak h₁ h₂
        by_cases h₁s : k₁ = H.size <;> by_cases h₂s : k₂ = H.size
        · rw [h₁s, h₂s]
        · subst h₁s
          rw [Function.update_self] at h₁
          rw [Function.update_of_ne h₂s] at h₂
          cases h₁
          have heq := hopt ak rfl; subst heq
          exact False.elim (hsim.disjoint l k₂ ak hφl h₂)
        · subst h₂s
          rw [Function.update_of_ne h₁s] at h₁
          rw [Function.update_self] at h₂
          cases h₂
          have heq := hopt ak rfl; subst heq
          exact False.elim (hsim.disjoint l k₁ ak hφl h₁)
        · rw [Function.update_of_ne h₁s] at h₁
          rw [Function.update_of_ne h₂s] at h₂
          exact hsim.inj_slot k₁ k₂ ak h₁ h₂
      disjoint := by
        intro k₁ k₂ ak hφ' hψ'
        by_cases h₁l : k₁ = l
        · subst h₁l; rw [Function.update_self] at hφ'; cases hφ'
        · rw [Function.update_of_ne h₁l] at hφ'
          by_cases h₂s : k₂ = H.size
          · subst h₂s
            rw [Function.update_self] at hψ'; cases hψ'
            have heq := hopt ak rfl; subst heq
            exact h₁l (hsim.inj_val k₁ l ak hφ' hφl)
          · rw [Function.update_of_ne h₂s] at hψ'
            exact hsim.disjoint k₁ k₂ ak hφ' hψ' }

/-- **Forward simulation of `Own.Plain.evalResetMask` by 1-bit `PhysState.resetCell`:**
- `rc = 1, shared = false` (true unique): returns `(some a, st)` with 0 writes, 0 decs, 0 shell
  writes, matching `sv = .loc H.size` (`SlotRel ψ' (.loc H.size) (some a)`);
- `rc = 1, shared = true` (false sharing): marks live fields shared and returns `(none, st')`,
  matching `sv = .loc H.size` (`SlotRel ψ' (.loc H.size) none`);
- `rc ≥ 2` (truly shared, `shared = true`): marks live fields shared and returns `(none, st')`,
  matching `sv = .erased` (`SlotRel ψ' .erased none`);
- immediate (`v.isImm = true`): returns `(none, st)`, matching `sv = .erased`.
In ALL cases `st'.cells.length = st.cells.length` (ZERO allocations!). -/
theorem simHeap_reset {ρ : Env} {H H' : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)} {ext : Nat → Nat}
    {x : IxCC.Fir.Var} {v sv : RVal} {pv : PhysVal} {ctor : IxCC.Fir.CtorInfo}
    {fields : List (Option IxCC.Fir.Var)} {uniq : Bool} {rest : List RVal}
    (hsim : SimHeap H st φ ψ)
    (hx : ρ.get? x = some v)
    (hv : ValRel φ v pv)
    (hb : Balance H ext (v :: rest))
    (heval : evalResetMask ρ H x ctor (fieldsMask fields) uniq = .ok (sv, H')) :
    let (slot, st') := st.resetCell pv fields
    ∃ φ' ψ',
      SimHeap H' st' φ' ψ' ∧
      SlotRel ψ' sv slot ∧
      st'.cells.length = st.cells.length ∧
      (∀ l₀, sv = .loc l₀ → H'.cell? l₀ = some (.live 1 .dyn (resetShell ctor))) ∧
      (∀ k a, k < H.size → φ' k = some a → φ k = some a) ∧
      (∀ k opt, k < H.size → ψ' k = some opt → ψ k = some opt) ∧
      (∀ k rc b, H'.cell? k = some (.live rc .dyn b) → k < H.size → φ' k = φ k ∧ ψ' k = ψ k) ∧
      ReachablePreserved H H' ext ∧
      (∀ k, ReachableFrom H ext (.loc k) → φ' k = φ k) ∧
      (∀ l rc b, v = .loc l → H.cell? l = some (.live rc .dyn b) →
        let liveFields := (b.fields.zipIdx).filterMap fun (u, j) =>
          if Nat.testBit (fieldsMask fields) j then some u else none
        Balance H' ext (sv :: (liveFields ++ rest)) ∧
        ∀ u pu, ValRel φ u pu → (ExternalRoot ext u ∨ u ∈ liveFields ∨ u ∈ rest) →
          ValRel φ' u pu) := by
  cases v with
  | lit _ | ctor0 _ | erased =>
    have hpv : pv = .imm _ := hv.imm_eq rfl
    subst hpv
    simp only [evalResetMask, hx] at heval
    split at heval
    · cases heval
    · split at heval
      · cases heval
      · simp only [IxCC.Sem.Result.ok.injEq, Prod.mk.injEq] at heval
        obtain ⟨rfl, rfl⟩ := heval
        exact ⟨φ, ψ, hsim, trivial, rfl, (fun _ h => by cases h),
          fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ _ _ => ⟨rfl, rfl⟩,
          ReachablePreserved.refl H ext, fun _ _ => rfl, fun _ _ _ h => by cases h⟩
  | loc l =>
    obtain ⟨a, rfl, hφl⟩ := ValRel.loc_iff.mp hv
    have hdynPos : 0 < dynCount H l := by
      have hbl := hb l; simp [refsIn] at hbl; omega
    obtain ⟨rc, b, hc⟩ := hsim.only_live_val l a hφl
    have hrcPos : 0 < rc := by simpa [dynCount, hc] using hdynPos
    obtain ⟨sh, pb, hψl, ha, hcellA, hbody, huniqSh⟩ := hsim.live_at hc hφl
    simp only [evalResetMask, hx, hc] at heval
    by_cases hfls : ctor.fieldless = true
    · simp [hfls] at heval
    · simp only [hfls, Bool.false_eq_true, ite_false] at heval
      cases rc with
      | zero => omega
      | succ rc =>
        cases rc with
        | zero =>
          -- Logical unique path (rc = 1): handles BOTH sh = false (unique) and sh = true (false sharing!)
          let mask := fieldsMask fields
          let deadFields := (b.fields.zipIdx).filterMap fun (u, j) =>
            if !Nat.testBit mask j then some u else none
          let liveFields := (b.fields.zipIdx).filterMap fun (u, j) =>
            if Nat.testBit mask j then some u else none
          have hmassEq : ∀ k, refsIn k (b.fields ++ rest) =
              refsIn k ((resetShell ctor).fields ++ (b.fields ++ rest)) := by
            intro k
            rw [refsIn_append, refsIn_append, refsIn_imms k (resetShell_fields_imm ctor),
              Nat.zero_add, refsIn_append]
          obtain ⟨H₁, hreuse, hb₁⟩ := reuseCell_balance hc hb hmassEq
          have hH₁Eq : H₁ = reusedHeap H l (resetShell ctor) :=
            (reuseCell_of_some hc hreuse).2
          simp only [hreuse] at heval
          have hbDead : Balance H₁ (fun k => ext k + refsIn k (.loc H.size :: (liveFields ++ rest)))
              deadFields := by
            intro k
            have h1 := hb₁ k
            have hpart := refsIn_filterMap_zipIdx_partition k (fun j => Nat.testBit mask j) b.fields 0
            simp only [refsIn, refsIn_append] at h1 ⊢
            have hpart' : refsIn k liveFields + refsIn k deadFields = refsIn k b.fields := hpart
            omega
          -- Unified step for st_mid = (st.resetCell (.ptr a) fields).2 and slot = (st.resetCell (.ptr a) fields).1
          have hstMid : SimHeap H (st.resetCell (.ptr a) fields).2 φ ψ ∧
              (∀ a', (st.resetCell (.ptr a) fields).1 = some a' → a' = a) := by
            cases sh with
            | false =>
              simp only [PhysState.resetCell, hcellA]
              exact ⟨hsim, fun a' h => (Option.some.inj h).symm⟩
            | true =>
              simp only [PhysState.resetCell, hcellA]
              exact ⟨simHeap_markSharedList_mono hsim _, fun _ h => by cases h⟩
          have hsim₁ : SimHeap H₁ (st.resetCell (.ptr a) fields).2
              (Function.update φ l none)
              (Function.update ψ H.size (some (st.resetCell (.ptr a) fields).1)) :=
            hH₁Eq ▸ simHeap_reset_shell_step hstMid.1 hc hb hφl hstMid.2
          obtain ⟨H₂, φ₂, ψ₂, hdrop, hsim₂, hb₂ext, hsub₂, hsubS₂, hlive₂, hreach₂, _⟩ :=
            simHeap_dropAll H₁ deadFields hsim₁ hbDead
          have hH₂Eq : sv = .loc H.size ∧ H₂ = H' := by
            change IxCC.Sem.Result.ofOption ((dropAll H₁ deadFields).map (RVal.loc H.size, ·)) =
              IxCC.Sem.Result.ok (sv, H') at heval
            rw [hdrop] at heval
            simp only [Option.map_some, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.ok.injEq,
              Prod.mk.injEq] at heval
            exact ⟨heval.1.symm, heval.2⟩
          obtain ⟨rfl, rfl⟩ := hH₂Eq
          have hcellH₁ : H₁.cell? H.size = some (.live 1 .dyn (resetShell ctor)) := by
            rw [hH₁Eq]; exact reusedHeap_new H l (resetShell ctor)
          have hcellH₂ : H₂.cell? H.size = some (.live 1 .dyn (resetShell ctor)) :=
            dropAll_preserves_unique_external H₁ deadFields hbDead hcellH₁
              (by simp [refsIn]) hdrop
          have hslotRel : SlotRel ψ₂ (.loc H.size) (st.resetCell (.ptr a) fields).1 := by
            have hEq := (hlive₂ H.size 1 (resetShell ctor) hcellH₂).2
            simpa [SlotRel, Function.update_self] using hEq
          have hb₂ : Balance H₂ ext (.loc H.size :: (liveFields ++ rest)) :=
            balance_merge_pending hb₂ext
          have hsubLt : ∀ k ak, k < H.size → φ₂ k = some ak → φ k = some ak := by
            intro k ak _ hkx
            have h1 := hsub₂ k ak hkx
            by_cases hkl : k = l
            · subst hkl; rw [Function.update_self] at h1; cases h1
            · rwa [Function.update_of_ne hkl] at h1
          have hsubSLt : ∀ k optk, k < H.size → ψ₂ k = some optk → ψ k = some optk := by
            intro k optk hlt hkx
            have h1 := hsubS₂ k optk hkx
            rwa [Function.update_of_ne (Nat.ne_of_lt hlt)] at h1
          have hliveLt : ∀ k rck bk, H₂.cell? k = some (.live rck .dyn bk) → k < H.size →
              φ₂ k = φ k ∧ ψ₂ k = ψ k := by
            intro k rck bk hck hlt
            obtain ⟨hφ2, hψ2⟩ := hlive₂ k rck bk hck
            obtain ⟨rc₁, hck₁⟩ := dropAll_live_preserved H₁ deadFields hdrop k rck bk hck
            have hkl : k ≠ l := by
              intro he; subst he
              rw [hH₁Eq, reusedHeap_cell (hsim.lt_size hφl) _ k,
                ite_eq_right (Nat.ne_of_lt (hsim.lt_size hφl))] at hck₁
              simp at hck₁
            rw [Function.update_of_ne hkl] at hφ2
            rw [Function.update_of_ne (Nat.ne_of_lt hlt)] at hψ2
            exact ⟨hφ2, hψ2⟩
          have hreach : ReachablePreserved H H₂ ext :=
            (ReachablePreserved.reuseCell hc hb hreuse).trans
              (hreach₂.mono_ext (fun k => by omega))
          have haddr := reachable_addr_preserved hsim hsim₂ hb hsubLt hsubSLt hreach
          obtain ⟨hextL, hrefsRestL, _, hrefsFieldsL, _, _, _⟩ := reuse_exclusive hc hb
          have hnoL : RVal.loc l ∉ b.fields := refsIn_eq_zero hrefsFieldsL
          have hsurv : ∀ u pu, ValRel φ u pu →
              (ExternalRoot ext u ∨ u ∈ liveFields ∨ u ∈ rest) → ValRel φ₂ u pu := by
            intro u pu hu hsu
            have huNeL : u ≠ .loc l := by
              intro he; subst he
              rcases hsu with hext | hmem | hmem
              · simp [ExternalRoot, hextL] at hext
              · exact hnoL (mem_of_mem_filterMap_zipIdx (xs := b.fields)
                  (p := fun j => Nat.testBit mask j) (k := 0) hmem)
              · exact refsIn_eq_zero hrefsRestL hmem
            have hu₁ : ValRel (Function.update φ l none) u pu := hu.of_agree fun k hk => by
              have hkl : k ≠ l := fun h => huNeL (by rw [hk, h])
              exact Function.update_of_ne hkl none φ
            refine hsim₁.valRel_of_submap hsim₂ hsub₂ hsubS₂ hu₁ fun k hk => ?_
            subst hk
            have h2 := hb₂ k
            rcases hsu with hext | hmem | hmem
            · simp only [ExternalRoot] at hext; omega
            · have hp := refsIn_pos hmem; simp only [refsIn, refsIn_append] at h2; omega
            · have hp := refsIn_pos hmem; simp only [refsIn, refsIn_append] at h2; omega
          refine ⟨φ₂, ψ₂, hsim₂, hslotRel, st.resetCell_length (.ptr a) fields,
            (fun l₀ hl₀ => by cases hl₀; exact hcellH₂), hsubLt, hsubSLt, hliveLt,
            hreach, haddr, ?_⟩
          intro l₀ rc₀ b₀ hl₀ hc₀
          cases hl₀; rw [hc] at hc₀
          simp only [Option.some.injEq, Cell.live.injEq] at hc₀
          obtain ⟨_, _, rfl⟩ := hc₀
          exact ⟨hb₂, hsurv⟩
        | succ rc =>
          -- Logical shared path (rc + 2): `sh` MUST be `true`!
          have hsh : sh = true := by
            cases sh with
            | true => rfl
            | false => exact absurd (huniqSh rfl) (by omega)
          subst hsh
          by_cases huniq : uniq = true
          · simp [huniq] at heval
          · have huniqF : uniq = false := Bool.eq_false_iff.mpr huniq
            simp only [huniqF, Bool.false_eq_true, ite_false] at heval
            let mask := fieldsMask fields
            let liveFields := (b.fields.zipIdx).filterMap fun (u, j) =>
              if Nat.testBit mask j then some u else none
            let pLiveFields := (pb.fields.zipIdx).filterMap fun (u, j) =>
              if Nat.testBit mask j then some u else none
            have hpLiveEq : (pb.fields.zip fields).filterMap
                (fun (pv, opt) => if opt.isSome then some pv else none) = pLiveFields :=
              filterMap_zip_eq_filterMap_zipIdx_fieldsMask pb.fields fields
            have hdup : ∀ u ∈ liveFields, CanDup H u := fun u hu =>
              canDup_field hb hc (mem_of_mem_filterMap_zipIdx (xs := b.fields)
                (p := fun j => Nat.testBit mask j) (k := 0) hu)
            obtain ⟨H₁, hincL, hb₁⟩ := incList_balance hb hdup
            have hforLive : List.Forall₂ (ValRel φ) liveFields pLiveFields :=
              forall₂_filterMap_zipIdx hbody.2 (fun j => Nat.testBit mask j) 0
            obtain ⟨hsim₁, hlen₁⟩ := simHeap_incList hsim hforLive hincL
            obtain ⟨rc₁, hrcLe, hc₁⟩ := (incList_preserves_cell_body hincL).2.1 l (rc + 2) b hc
            obtain ⟨rc₁', hrc₁Eq⟩ : ∃ r, rc₁ = r + 2 := ⟨rc₁ - 2, by omega⟩
            subst hrc₁Eq
            have hdrop : dropAll H₁ [.loc l] = some (setCell H₁ l (.live (rc₁' + 1) .dyn b)) := by
              have hstep : releaseOne H₁ (.loc l) [] =
                  some (setCell H₁ l (.live (rc₁' + 1) .dyn b), []) := by
                simp [releaseOne, hc₁]
              rw [dropAll_cons_step hstep, dropAll_nil]
            have hliveEq : (b.fields.zipIdx.filterMap fun x =>
                if (fieldsMask fields).testBit x.2 = true then some x.1 else none) = liveFields := rfl
            rw [hliveEq, hincL] at heval
            simp only [hdrop, Option.map_some, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.ok.injEq,
              Prod.mk.injEq] at heval
            obtain ⟨rfl, rfl⟩ := heval
            have hb₁' : Balance H₁ (fun k => ext k + refsIn k (liveFields ++ rest)) [.loc l] := by
              intro k
              have h1 := hb₁ k
              rw [refsIn_append] at h1
              simp only [refsIn, refsIn_append] at h1 ⊢
              omega
            obtain ⟨H₂, φ₂, ψ₂, hdrop₂, hsim₂, hb₂ext, hsub₂, hsubS₂, hlive₂, hreach₂, _⟩ :=
              simHeap_dropAll H₁ [.loc l] hsim₁ hb₁'
            rw [hdrop, Option.some.injEq] at hdrop₂; subst hdrop₂
            have hb₂ : Balance (setCell H₁ l (.live (rc₁' + 1) .dyn b)) ext
                (.erased :: (liveFields ++ rest)) := by
              simpa [Balance, refsIn] using balance_merge_pending hb₂ext
            -- Note: `l` stays live (`rc₁' + 1`), so `φ₂ = φ` and `ψ₂ = ψ`!
            have hφ₂Eq : φ₂ = φ := by
              funext k
              cases hφk : φ k with
              | none =>
                cases hφ'k : φ₂ k with
                | none => rfl
                | some a' => have := hsub₂ k a' hφ'k; rw [hφk] at this; cases this
              | some ak =>
                obtain ⟨rck, bk, hck⟩ := hsim.only_live_val k ak hφk
                obtain ⟨rck₁, _, hck₁⟩ := (incList_preserves_cell_body hincL).2.1 k rck bk hck
                have hck₂ : (setCell H₁ l (.live (rc₁' + 1) .dyn b)).cell? k =
                    some (.live (if l = k then rc₁' + 1 else rck₁) .dyn bk) := by
                  have hl₁ : l < H₁.size := (Array.getElem?_eq_some_iff.mp hc₁).1
                  rw [setCell_cell H₁ l _ hl₁ k]
                  by_cases hlk : l = k
                  · subst hlk; rw [hc₁] at hck₁
                    simp only [Option.some.injEq, Cell.live.injEq] at hck₁
                    obtain ⟨_, _, rfl⟩ := hck₁; simp
                  · rw [ite_eq_right hlk, ite_eq_right hlk]; exact hck₁
                rw [(hlive₂ k _ bk hck₂).1, hφk]
            have hψ₂Eq : ψ₂ = ψ := by
              funext k
              cases hψk : ψ k with
              | none =>
                cases hψ'k : ψ₂ k with
                | none => rfl
                | some opt' => have := hsubS₂ k opt' hψ'k; rw [hψk] at this; cases this
              | some optk =>
                obtain ⟨bk, hck⟩ := hsim.only_live_slot k optk hψk
                obtain ⟨rck₁, _, hck₁⟩ := (incList_preserves_cell_body hincL).2.1 k 1 bk hck
                have hlk : l ≠ k := by intro he; subst he; rw [hψl] at hψk; cases hψk
                have hl₁ : l < H₁.size := (Array.getElem?_eq_some_iff.mp hc₁).1
                have hck₂ : (setCell H₁ l (.live (rc₁' + 1) .dyn b)).cell? k =
                    some (.live rck₁ .dyn bk) := by
                  rw [setCell_cell H₁ l _ hl₁ k, ite_eq_right hlk]; exact hck₁
                rw [(hlive₂ k rck₁ bk hck₂).2, hψk]
            rw [hφ₂Eq, hψ₂Eq] at hsim₂
            have hreach : ReachablePreserved H (setCell H₁ l (.live (rc₁' + 1) .dyn b)) ext :=
              (reachablePreserved_incList hincL).trans (hreach₂.mono_ext (fun k => by omega))
            simp only [PhysState.resetCell, hcellA, hpLiveEq]
            refine ⟨φ, ψ, hsim₂, trivial, hlen₁, (fun _ h => by cases h),
              fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ _ _ => ⟨rfl, rfl⟩,
              hreach, fun _ _ => rfl, ?_⟩
            intro l₀ rc₀ b₀ hl₀ hc₀
            cases hl₀; rw [hc] at hc₀
            simp only [Option.some.injEq, Cell.live.injEq] at hc₀
            obtain ⟨_, _, rfl⟩ := hc₀
            exact ⟨hb₂, fun _ _ hu _ => hu⟩

/-- **Backward simulation of 1-bit `PhysState.resetCell` to `Own.Plain.evalResetMask`:**
handles both unique (`shared = false → some a`) and shared (`shared = true → none`, including
false sharing when `rc = 1`!) with zero allocations and zero fuel. -/
theorem simHeap_reset_backward {ρ : Env} {H : Heap false} {st st' : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)} {ext : Nat → Nat}
    {x : IxCC.Fir.Var} {v : RVal} {pv : PhysVal} {ctor : IxCC.Fir.CtorInfo}
    {fields : List (Option IxCC.Fir.Var)} {uniq : Bool} {slot : Option Nat} {rest : List RVal}
    (hsim : SimHeap H st φ ψ)
    (hx : ρ.get? x = some v)
    (hv : ValRel φ v pv)
    (hfls : ctor.fieldless = false)
    (hb : Balance H ext (v :: rest))
    (huniq : uniq = true → ∀ l rc b, v = .loc l → H.cell? l = some (.live rc .dyn b) → rc = 1)
    (himm : v.isImm = true → uniq = false ∧ fieldsMask fields = 0)
    (hphys : st.resetCell pv fields = (slot, st')) :
    ∃ sv H' φ' ψ',
      evalResetMask ρ H x ctor (fieldsMask fields) uniq = .ok (sv, H') ∧
      SimHeap H' st' φ' ψ' ∧
      SlotRel ψ' sv slot ∧
      st'.cells.length = st.cells.length ∧
      (∀ l₀, sv = .loc l₀ → H'.cell? l₀ = some (.live 1 .dyn (resetShell ctor))) ∧
      (∀ k a, k < H.size → φ' k = some a → φ k = some a) ∧
      (∀ k opt, k < H.size → ψ' k = some opt → ψ k = some opt) ∧
      (∀ k rc b, H'.cell? k = some (.live rc .dyn b) → k < H.size → φ' k = φ k ∧ ψ' k = ψ k) ∧
      ReachablePreserved H H' ext ∧
      (∀ k, ReachableFrom H ext (.loc k) → φ' k = φ k) := by
  have hevalEx : ∃ sv H', evalResetMask ρ H x ctor (fieldsMask fields) uniq = .ok (sv, H') := by
    cases v with
    | lit _ | ctor0 _ | erased =>
      obtain ⟨hu, hm⟩ := himm rfl
      exact ⟨.erased, H, by simp [evalResetMask, hfls, hx, hu, hm]⟩
    | loc l =>
      obtain ⟨a, rfl, hφl⟩ := ValRel.loc_iff.mp hv
      have hdynPos : 0 < dynCount H l := by
        have hbl := hb l; simp [refsIn] at hbl; omega
      obtain ⟨rc, b, hc⟩ := hsim.only_live_val l a hφl
      have hrcPos : 0 < rc := by simpa [dynCount, hc] using hdynPos
      cases rc with
      | zero => omega
      | succ rc =>
        cases rc with
        | zero =>
          let mask := fieldsMask fields
          let deadFields := (b.fields.zipIdx).filterMap fun (u, j) =>
            if !Nat.testBit mask j then some u else none
          let liveFields := (b.fields.zipIdx).filterMap fun (u, j) =>
            if Nat.testBit mask j then some u else none
          have hmassEq : ∀ k, refsIn k (b.fields ++ rest) =
              refsIn k ((resetShell ctor).fields ++ (b.fields ++ rest)) := by
            intro k
            rw [refsIn_append, refsIn_append, refsIn_imms k (resetShell_fields_imm ctor),
              Nat.zero_add, refsIn_append]
          obtain ⟨H₁, hreuse, hb₁⟩ := reuseCell_balance hc hb hmassEq
          have hbDead : Balance H₁ (fun k => ext k + refsIn k (.loc H.size :: (liveFields ++ rest)))
              deadFields := by
            intro k
            have h1 := hb₁ k
            have hpart := refsIn_filterMap_zipIdx_partition k (fun j => Nat.testBit mask j) b.fields 0
            simp only [refsIn, refsIn_append] at h1 ⊢
            have hpart' : refsIn k liveFields + refsIn k deadFields = refsIn k b.fields := hpart
            omega
          obtain ⟨H₂, hdrop, _⟩ := dropAll_balance H₁ deadFields hbDead
          refine ⟨.loc H.size, H₂, ?_⟩
          simp only [evalResetMask, hfls, Bool.false_eq_true, ite_false, hx, hc, hreuse]
          change IxCC.Sem.Result.ofOption ((dropAll H₁ deadFields).map (RVal.loc H.size, ·)) = _
          rw [hdrop]; rfl
        | succ rc =>
          have huniqF : uniq = false := by
            cases hu : uniq with
            | false => rfl
            | true => have := huniq hu l (rc + 2) b rfl hc; omega
          let mask := fieldsMask fields
          let liveFields := (b.fields.zipIdx).filterMap fun (u, j) =>
            if Nat.testBit mask j then some u else none
          have hdup : ∀ u ∈ liveFields, CanDup H u := fun u hu =>
            canDup_field hb hc (mem_of_mem_filterMap_zipIdx (xs := b.fields)
              (p := fun j => Nat.testBit mask j) (k := 0) hu)
          obtain ⟨H₁, hincL, _⟩ := incList_balance hb hdup
          obtain ⟨rc₁, hrcLe, hc₁⟩ := (incList_preserves_cell_body hincL).2.1 l (rc + 2) b hc
          obtain ⟨rc₁', hrc₁Eq⟩ : ∃ r, rc₁ = r + 2 := ⟨rc₁ - 2, by omega⟩
          subst hrc₁Eq
          have hdrop : dropAll H₁ [.loc l] = some (setCell H₁ l (.live (rc₁' + 1) .dyn b)) := by
            have hstep : releaseOne H₁ (.loc l) [] =
                some (setCell H₁ l (.live (rc₁' + 1) .dyn b), []) := by
              simp [releaseOne, hc₁]
            rw [dropAll_cons_step hstep, dropAll_nil]
          refine ⟨.erased, setCell H₁ l (.live (rc₁' + 1) .dyn b), ?_⟩
          simp only [evalResetMask, hfls, Bool.false_eq_true, ite_false, hx, hc, huniqF]
          have hliveEq : (b.fields.zipIdx.filterMap fun x =>
              if (fieldsMask fields).testBit x.2 = true then some x.1 else none) = liveFields := rfl
          rw [hliveEq, hincL]; simp [hdrop, IxCC.Sem.Result.ofOption]
  obtain ⟨sv, H', heval⟩ := hevalEx
  have hres := simHeap_reset hsim hx hv hb heval
  rw [hphys] at hres
  obtain ⟨φ', ψ', hsim', hslot', hlen', hshell', hsub', hsubS', hlive', hreach', haddr', _⟩ := hres
  exact ⟨sv, H', φ', ψ', heval, hsim', hslot', hlen', hshell', hsub', hsubS', hlive', hreach', haddr'⟩

/-- Helper: reusing a reset-slot cell `l` (`ψ l = some (some a)`) in place at physical address `a`
with new body `b'` / `pb'`. -/
private theorem simHeap_reuse_slot_inPlace {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)} {ext : Nat → Nat}
    {l a : Nat} {b b' : Body} {pb' : PhysBody} {rest : List RVal}
    (hsim : SimHeap H st φ ψ)
    (hc : H.cell? l = some (.live 1 .dyn b))
    (hb : Balance H ext (.loc l :: rest))
    (hψl : ψ l = some (some a))
    (hbody' : BodyRel φ b' pb') :
    let φ' := Function.update φ H.size (some a)
    let ψ' := Function.update ψ l none
    SimHeap (reusedHeap H l b') (st.reuseInPlace a pb') φ' ψ' := by
  have hl : l < H.size := (Array.getElem?_eq_some_iff.mp hc).1
  obtain ⟨_, _, hedgeL, _, _, hedgeS, _⟩ := reuse_exclusive hc hb
  obtain ⟨_, _, hφl, ha, _⟩ := hsim.slot_at hc hψl
  have hnoS : RVal.loc H.size ∉ b'.fields := hsim.list_avoids_fresh hbody'.2
  have hbodyNew : BodyRel (Function.update φ H.size (some a)) b' pb' :=
    bodyRel_congr_unused hbody' hnoS
  refine
    { live_mapped := by
        intro k rck bk hck
        rw [reusedHeap_cell hl b' k] at hck
        by_cases hks : k = H.size
        · subst hks
          simp only [ite_true, Option.some.injEq, Cell.live.injEq] at hck
          obtain ⟨rfl, _, rfl⟩ := hck
          exact Or.inl ⟨a, false, pb', Function.update_self H.size (some a) φ,
            by rw [Function.update_of_ne (Nat.ne_of_gt hl), hsim.fresh_slot_unmapped],
            by simpa [PhysState.reuseInPlace] using ha,
            by simp [PhysState.reuseInPlace, List.getElem?_set_self ha], hbodyNew, fun _ => rfl⟩
        · rw [ite_eq_right hks] at hck
          by_cases hkl : l = k
          · simp [hkl] at hck
          · rw [ite_eq_right hkl] at hck
            have hkl' : k ≠ l := Ne.symm hkl
            rcases hsim.live_mapped k rck bk hck with
              ⟨ak, shk, pbk, hφk, hψk, hltk, hcellk, hbodyk, huniqk⟩ |
              ⟨hφNone, optk, hψk, hrc1, hoptk⟩
            · have hne : a ≠ ak := fun he => hsim.disjoint k l a (he ▸ hφk) hψl
              have havoidS : RVal.loc H.size ∉ bk.fields := fields_avoid hedgeS hck
              exact Or.inl ⟨ak, shk, pbk,
                by rw [Function.update_of_ne hks, hφk],
                by rw [Function.update_of_ne hkl', hψk],
                by simpa [PhysState.reuseInPlace] using hltk,
                by simp only [PhysState.reuseInPlace]; rw [List.getElem?_set_ne hne]; exact hcellk,
                bodyRel_congr_unused hbodyk havoidS, huniqk⟩
            · refine Or.inr ⟨by rw [Function.update_of_ne hks, hφNone], optk,
                by rw [Function.update_of_ne hkl', hψk], hrc1, ?_⟩
              intro ak hak
              subst hak
              have hne : a ≠ ak := fun he => hkl (hsim.inj_slot l k a hψl (he ▸ hψk))
              obtain ⟨shk, pbk, hltk, hcellk⟩ := hoptk ak rfl
              exact ⟨shk, pbk, by simpa [PhysState.reuseInPlace] using hltk,
                by simp only [PhysState.reuseInPlace]; rw [List.getElem?_set_ne hne]; exact hcellk⟩
      only_live_val := by
        intro k ak hφk
        by_cases hks : k = H.size
        · subst hks; exact ⟨1, b', reusedHeap_new H l b'⟩
        · rw [Function.update_of_ne hks] at hφk
          have hkl : l ≠ k := by intro he; subst he; rw [hφl] at hφk; cases hφk
          obtain ⟨rck, bk, hck⟩ := hsim.only_live_val k ak hφk
          exact ⟨rck, bk, by rw [reusedHeap_cell hl b' k, ite_eq_right hks, ite_eq_right hkl]; exact hck⟩
      only_live_slot := by
        intro k optk hψk
        by_cases hkl : k = l
        · subst hkl; rw [Function.update_self] at hψk; cases hψk
        · rw [Function.update_of_ne hkl] at hψk
          have hlt : k < H.size := hsim.slot_lt_size hψk
          obtain ⟨bk, hck⟩ := hsim.only_live_slot k optk hψk
          exact ⟨bk, by rw [reusedHeap_cell hl b' k, ite_eq_right (Nat.ne_of_lt hlt),
            ite_eq_right (Ne.symm hkl)]; exact hck⟩
      inj_val := by
        intro k₁ k₂ ak h₁ h₂
        by_cases h₁s : k₁ = H.size <;> by_cases h₂s : k₂ = H.size
        · rw [h₁s, h₂s]
        · subst h₁s
          rw [Function.update_self] at h₁
          rw [Function.update_of_ne h₂s] at h₂
          cases h₁; exact False.elim (hsim.disjoint k₂ l a h₂ hψl)
        · subst h₂s
          rw [Function.update_of_ne h₁s] at h₁
          rw [Function.update_self] at h₂
          cases h₂; exact False.elim (hsim.disjoint k₁ l a h₁ hψl)
        · rw [Function.update_of_ne h₁s] at h₁
          rw [Function.update_of_ne h₂s] at h₂
          exact hsim.inj_val k₁ k₂ ak h₁ h₂
      inj_slot := by
        intro k₁ k₂ ak h₁ h₂
        by_cases h₁l : k₁ = l
        · subst h₁l; rw [Function.update_self] at h₁; cases h₁
        · by_cases h₂l : k₂ = l
          · subst h₂l; rw [Function.update_self] at h₂; cases h₂
          · rw [Function.update_of_ne h₁l] at h₁
            rw [Function.update_of_ne h₂l] at h₂
            exact hsim.inj_slot k₁ k₂ ak h₁ h₂
      disjoint := by
        intro k₁ k₂ ak hφ' hψ'
        by_cases h₂l : k₂ = l
        · subst h₂l; rw [Function.update_self] at hψ'; cases hψ'
        · rw [Function.update_of_ne h₂l] at hψ'
          by_cases h₁s : k₁ = H.size
          · subst h₁s
            rw [Function.update_self] at hφ'; cases hφ'
            exact h₂l (hsim.inj_slot k₂ l a hψ' hψl)
          · rw [Function.update_of_ne h₁s] at hφ'
            exact hsim.disjoint k₁ k₂ ak hφ' hψ' }

/-- Helper: reusing a reset-slot cell `l` (`ψ l = some opt`) via fresh `allocCell` (cross-class
or false-shared `opt = none`, leaking the old cell if any). -/
private theorem simHeap_reuse_slot_alloc {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)} {ext : Nat → Nat}
    {l : Nat} {opt : Option Nat} {b b' : Body} {pb' : PhysBody} {rest : List RVal}
    (hsim : SimHeap H st φ ψ)
    (hc : H.cell? l = some (.live 1 .dyn b))
    (hb : Balance H ext (.loc l :: rest))
    (hψl : ψ l = some opt)
    (hbody' : BodyRel φ b' pb') :
    let (aNew, st') := st.allocCell pb'
    let φ' := Function.update φ H.size (some aNew)
    let ψ' := Function.update ψ l none
    SimHeap (reusedHeap H l b') st' φ' ψ' := by
  have hl : l < H.size := (Array.getElem?_eq_some_iff.mp hc).1
  obtain ⟨_, _, _, _, _, hedgeS, _⟩ := reuse_exclusive hc hb
  have hφl : φ l = none := hsim.slot_val_disjoint_dom hψl
  have hnoS : RVal.loc H.size ∉ b'.fields := hsim.list_avoids_fresh hbody'.2
  have hbodyNew : BodyRel (Function.update φ H.size (some st.cells.length)) b' pb' :=
    bodyRel_congr_unused hbody' hnoS
  simp only [PhysState.allocCell]
  refine
    { live_mapped := by
        intro k rck bk hck
        rw [reusedHeap_cell hl b' k] at hck
        by_cases hks : k = H.size
        · subst hks
          simp only [ite_true, Option.some.injEq, Cell.live.injEq] at hck
          obtain ⟨rfl, _, rfl⟩ := hck
          exact Or.inl ⟨st.cells.length, false, pb', Function.update_self H.size _ φ,
            by rw [Function.update_of_ne (Nat.ne_of_gt hl), hsim.fresh_slot_unmapped],
            by simp, by simp, hbodyNew, fun _ => rfl⟩
        · rw [ite_eq_right hks] at hck
          by_cases hkl : l = k
          · simp [hkl] at hck
          · rw [ite_eq_right hkl] at hck
            have hkl' : k ≠ l := Ne.symm hkl
            rcases hsim.live_mapped k rck bk hck with
              ⟨ak, shk, pbk, hφk, hψk, hltk, hcellk, hbodyk, huniqk⟩ |
              ⟨hφNone, optk, hψk, hrc1, hoptk⟩
            · have havoidS : RVal.loc H.size ∉ bk.fields := fields_avoid hedgeS hck
              exact Or.inl ⟨ak, shk, pbk,
                by rw [Function.update_of_ne hks, hφk],
                by rw [Function.update_of_ne hkl', hψk],
                by simp; omega, by rw [List.getElem?_append_left hltk]; exact hcellk,
                bodyRel_congr_unused hbodyk havoidS, huniqk⟩
            · refine Or.inr ⟨by rw [Function.update_of_ne hks, hφNone], optk,
                by rw [Function.update_of_ne hkl', hψk], hrc1, ?_⟩
              intro ak hak
              obtain ⟨shk, pbk, hltk, hcellk⟩ := hoptk ak hak
              exact ⟨shk, pbk, by simp; omega, by rw [List.getElem?_append_left hltk]; exact hcellk⟩
      only_live_val := by
        intro k ak hφk
        by_cases hks : k = H.size
        · subst hks; exact ⟨1, b', reusedHeap_new H l b'⟩
        · rw [Function.update_of_ne hks] at hφk
          have hkl : l ≠ k := by intro he; subst he; rw [hφl] at hφk; cases hφk
          obtain ⟨rck, bk, hck⟩ := hsim.only_live_val k ak hφk
          exact ⟨rck, bk, by rw [reusedHeap_cell hl b' k, ite_eq_right hks, ite_eq_right hkl]; exact hck⟩
      only_live_slot := by
        intro k optk hψk
        by_cases hkl : k = l
        · subst hkl; rw [Function.update_self] at hψk; cases hψk
        · rw [Function.update_of_ne hkl] at hψk
          have hlt : k < H.size := hsim.slot_lt_size hψk
          obtain ⟨bk, hck⟩ := hsim.only_live_slot k optk hψk
          exact ⟨bk, by rw [reusedHeap_cell hl b' k, ite_eq_right (Nat.ne_of_lt hlt),
            ite_eq_right (Ne.symm hkl)]; exact hck⟩
      inj_val := by
        intro k₁ k₂ ak h₁ h₂
        by_cases h₁s : k₁ = H.size <;> by_cases h₂s : k₂ = H.size
        · rw [h₁s, h₂s]
        · subst h₁s
          rw [Function.update_self] at h₁
          rw [Function.update_of_ne h₂s] at h₂
          cases h₁; exact False.elim (Nat.lt_irrefl _ (hsim.addr_lt_length h₂))
        · subst h₂s
          rw [Function.update_of_ne h₁s] at h₁
          rw [Function.update_self] at h₂
          cases h₂; exact False.elim (Nat.lt_irrefl _ (hsim.addr_lt_length h₁))
        · rw [Function.update_of_ne h₁s] at h₁
          rw [Function.update_of_ne h₂s] at h₂
          exact hsim.inj_val k₁ k₂ ak h₁ h₂
      inj_slot := by
        intro k₁ k₂ ak h₁ h₂
        by_cases h₁l : k₁ = l
        · subst h₁l; rw [Function.update_self] at h₁; cases h₁
        · by_cases h₂l : k₂ = l
          · subst h₂l; rw [Function.update_self] at h₂; cases h₂
          · rw [Function.update_of_ne h₁l] at h₁
            rw [Function.update_of_ne h₂l] at h₂
            exact hsim.inj_slot k₁ k₂ ak h₁ h₂
      disjoint := by
        intro k₁ k₂ ak hφ' hψ'
        by_cases h₂l : k₂ = l
        · subst h₂l; rw [Function.update_self] at hψ'; cases hψ'
        · rw [Function.update_of_ne h₂l] at hψ'
          by_cases h₁s : k₁ = H.size
          · subst h₁s
            rw [Function.update_self] at hφ'; cases hφ'
            exact Nat.lt_irrefl _ (hsim.slot_addr_lt_length hψ')
          · rw [Function.update_of_ne h₁s] at hφ'
            exact hsim.disjoint k₁ k₂ ak hφ' hψ' }

/-- **Forward simulation of `Own.Plain.evalReuseVal` by 1-bit `PhysState.reuseSlot`:**
- `slot = some a` of matching size class: FBIP in-place overwrite at `a` (0 allocations);
- cross-class `slot = some a`, false-shared `sv = .loc l` with `slot = none`, or `sv = .erased`
  with `slot = none`: fresh unique `allocCell` (leaking any old cell).
Preserves ALL existing `ValRel φ u pu` witnesses unconditionally (`φ'` only extends `φ` at
`H.size`). -/
theorem simHeap_reuseSlot {ρ : Env} {H H' : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)} {ext : Nat → Nat}
    {sv r : RVal} {slot : Option Nat} {ctor : IxCC.Fir.CtorInfo}
    {args : List IxCC.Fir.Arg} {vs rest : List RVal} {pvs : List PhysVal} {uniq : Bool}
    (hsim : SimHeap H st φ ψ)
    (hslot : SlotRel ψ sv slot)
    (hargs : IxCC.Own.evalArgs ρ args = some vs)
    (hvs : List.Forall₂ (ValRel φ) vs pvs)
    (hb : Balance H ext (sv :: (vs ++ rest)))
    (heval : evalReuseVal ρ H sv ctor args uniq = .ok (r, H')) :
    let (a, st') := st.reuseSlot slot { ctor, fields := pvs }
    ∃ φ' ψ',
      SimHeap H' st' φ' ψ' ∧
      ValRel φ' r (.ptr a) ∧
      (∀ u pu, ValRel φ u pu → ValRel φ' u pu) ∧
      (∀ k, k < H.size → φ' k = φ k) ∧
      (∀ k opt, ψ' k = some opt → ψ k = some opt) ∧
      (∀ k, (∀ l, sv = .loc l → k ≠ l) → ψ' k = ψ k) ∧
      ReachablePreserved H H' ext ∧
      (∀ k, ReachableFrom H ext (.loc k) → φ' k = φ k) ∧
      ((∃ a₀, slot = some a₀ ∧ st.cellSizeClass a₀ = some (sizeClassOfCtor ctor)) →
        st'.cells.length = st.cells.length) ∧
      st.cells.length ≤ st'.cells.length := by
  simp only [evalReuseVal, hargs] at heval
  by_cases hcond : (!ctor.fieldless && decide (vs.length = ctor.arity)) = true
  · simp only [hcond, ite_true] at heval
    let b' : Body := { ctor, fields := vs }
    let pb' : PhysBody := { ctor, fields := pvs }
    have hbody' : BodyRel φ b' pb' := ⟨rfl, hvs⟩
    cases sv with
    | loc l =>
      have hψl : ψ l = some slot := hslot
      obtain ⟨b, hc⟩ := hsim.only_live_slot l slot hψl
      simp only [reuseCell_some hc, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.ok.injEq,
        Prod.mk.injEq] at heval
      obtain ⟨rfl, rfl⟩ := heval
      have hreach : ReachablePreserved H (reusedHeap H l b') ext :=
        ReachablePreserved.reuseCell hc hb (reuseCell_some hc)
      have hvalExt : ∀ (a : Nat) u pu, ValRel φ u pu →
          ValRel (Function.update φ H.size (some a)) u pu := fun a u pu hu =>
        hu.of_agree fun k hk => by
          have hks : k ≠ H.size := fun h => hsim.valRel_ne_fresh hu (by rw [hk, h])
          exact Function.update_of_ne hks (some a) φ
      have hφLt : ∀ (a : Nat) k, k < H.size → Function.update φ H.size (some a) k = φ k :=
        fun a k hlt => Function.update_of_ne (Nat.ne_of_lt hlt) (some a) φ
      have hψSub : ∀ k opt, Function.update ψ l none k = some opt → ψ k = some opt := by
        intro k opt h
        by_cases hkl : k = l
        · subst hkl; rw [Function.update_self] at h; cases h
        · rwa [Function.update_of_ne hkl] at h
      have hψNe : ∀ k, (∀ l₀, RVal.loc l = .loc l₀ → k ≠ l₀) →
          Function.update ψ l none k = ψ k := fun k h =>
        Function.update_of_ne (h l rfl) none ψ
      cases slot with
      | none =>
        have hsim' := simHeap_reuse_slot_alloc hsim hc hb hψl hbody'
        simp only [PhysState.reuseSlot, PhysState.allocCell]
        have haddr := reachable_addr_preserved hsim hsim' hb
          (fun k ak hlt h => by rw [hφLt _ k hlt] at h; exact h)
          (fun k opt _ h => hψSub k opt h) hreach
        refine ⟨Function.update φ H.size (some st.cells.length), Function.update ψ l none,
          hsim', by simp only [ValRel, Function.update_self], hvalExt _, hφLt _, hψSub, hψNe,
          hreach, haddr, (fun ⟨_, h, _⟩ => by cases h), by simp⟩
      | some a₀ =>
        obtain ⟨sh₀, pb₀, _, _, hcell₀⟩ := hsim.slot_at hc hψl
        by_cases hcls : sizeClassOfBody pb₀ = sizeClassOfCtor ctor
        · have hbeq : (sizeClassOfBody pb₀ == sizeClassOfBody { ctor, fields := pvs }) = true :=
            beq_iff_eq.mpr hcls
          have hsim' := simHeap_reuse_slot_inPlace hsim hc hb hψl hbody'
          simp only [PhysState.reuseSlot, hcell₀, hbeq, ite_true]
          have haddr := reachable_addr_preserved hsim hsim' hb
            (fun k ak hlt h => by rw [hφLt _ k hlt] at h; exact h)
            (fun k opt _ h => hψSub k opt h) hreach
          refine ⟨Function.update φ H.size (some a₀), Function.update ψ l none,
            hsim', by simp only [ValRel, Function.update_self], hvalExt _, hφLt _, hψSub, hψNe,
            hreach, haddr, (fun _ => by simp), by simp⟩
        · have hbeq : (sizeClassOfBody pb₀ == sizeClassOfBody { ctor, fields := pvs }) = false :=
            beq_eq_false_iff_ne.mpr hcls
          have hsim' := simHeap_reuse_slot_alloc hsim hc hb hψl hbody'
          simp only [PhysState.reuseSlot, hcell₀, hbeq, Bool.false_eq_true, ite_false,
            PhysState.allocCell]
          have haddr := reachable_addr_preserved hsim hsim' hb
            (fun k ak hlt h => by rw [hφLt _ k hlt] at h; exact h)
            (fun k opt _ h => hψSub k opt h) hreach
          refine ⟨Function.update φ H.size (some st.cells.length), Function.update ψ l none,
            hsim', by simp only [ValRel, Function.update_self], hvalExt _, hφLt _, hψSub, hψNe,
            hreach, haddr, ?_, by simp⟩
          rintro ⟨a₁, ha₁, hsc₁⟩
          cases ha₁
          simp only [PhysState.cellSizeClass, hcell₀, Option.map_some, PhysCell.sizeClass,
            Option.some.injEq] at hsc₁
          exact absurd hsc₁ hcls
    | erased =>
      cases slot with
      | some _ => simp [SlotRel] at hslot
      | none =>
        by_cases huniq : uniq = true
        · simp [huniq] at heval
        · have huniqF : uniq = false := Bool.eq_false_iff.mpr huniq
          simp only [huniqF, Bool.false_eq_true, ite_false, IxCC.Sem.Result.ok.injEq] at heval
          obtain ⟨rfl, rfl⟩ := heval
          obtain ⟨hsim', hval', hvalExt, hlen'⟩ := simHeap_alloc hsim hbody' rfl
          simp only [PhysState.reuseSlot, PhysState.allocCell]
          have hφLt : ∀ k, k < H.size →
              Function.update φ H.size (some st.cells.length) k = φ k :=
            fun k hlt => Function.update_of_ne (Nat.ne_of_lt hlt) _ φ
          have hreach := ReachablePreserved.alloc H ext b'
          have haddr := reachable_addr_preserved hsim hsim' hb
            (fun k ak hlt h => by rw [hφLt k hlt] at h; exact h)
            (fun _ _ _ h => h) hreach
          exact ⟨Function.update φ H.size (some st.cells.length), ψ, hsim', hval', hvalExt,
            hφLt, (fun _ _ h => h), (fun _ _ => rfl), hreach, haddr,
            (fun ⟨_, h, _⟩ => by cases h), by simp⟩
    | lit _ | ctor0 _ => simp at heval
  · simp [hcond] at heval

/-- **Backward simulation of 1-bit `PhysState.reuseSlot` to `Own.Plain.evalReuseVal`:**
covers same-class in-place reuse, cross-class fresh alloc, false-shared `sv = .loc l` with
`slot = none` (even when `uniq = true`!), and `sv = .erased` with `slot = none`. -/
theorem simHeap_reuseSlot_backward {ρ : Env} {H : Heap false} {st st' : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)} {ext : Nat → Nat}
    {sv : RVal} {slot : Option Nat} {ctor : IxCC.Fir.CtorInfo}
    {args : List IxCC.Fir.Arg} {vs rest : List RVal} {pvs : List PhysVal} {uniq : Bool} {a : Nat}
    (hsim : SimHeap H st φ ψ)
    (hslot : SlotRel ψ sv slot)
    (hargs : IxCC.Own.evalArgs ρ args = some vs)
    (hfls : ctor.fieldless = false)
    (hlen : vs.length = ctor.arity)
    (hvs : List.Forall₂ (ValRel φ) vs pvs)
    (hb : Balance H ext (sv :: (vs ++ rest)))
    (huniq : uniq = true → sv ≠ .erased)
    (hphys : st.reuseSlot slot { ctor, fields := pvs } = (a, st')) :
    ∃ r H' φ' ψ',
      evalReuseVal ρ H sv ctor args uniq = .ok (r, H') ∧
      SimHeap H' st' φ' ψ' ∧
      ValRel φ' r (.ptr a) ∧
      (∀ u pu, ValRel φ u pu → ValRel φ' u pu) ∧
      (∀ k, k < H.size → φ' k = φ k) ∧
      (∀ k opt, ψ' k = some opt → ψ k = some opt) ∧
      (∀ k, (∀ l, sv = .loc l → k ≠ l) → ψ' k = ψ k) ∧
      ReachablePreserved H H' ext ∧
      (∀ k, ReachableFrom H ext (.loc k) → φ' k = φ k) ∧
      ((∃ a₀, slot = some a₀ ∧ st.cellSizeClass a₀ = some (sizeClassOfCtor ctor)) →
        st'.cells.length = st.cells.length) ∧
      st.cells.length ≤ st'.cells.length := by
  have hcond : (!ctor.fieldless && decide (vs.length = ctor.arity)) = true := by simp [hfls, hlen]
  have hevalEx : ∃ r H', evalReuseVal ρ H sv ctor args uniq = .ok (r, H') := by
    cases sv with
    | loc l =>
      obtain ⟨b, hc⟩ := hsim.only_live_slot l slot hslot
      exact ⟨.loc H.size, reusedHeap H l { ctor, fields := vs },
        by simp only [evalReuseVal, hargs, hcond, ite_true, reuseCell_some hc,
          IxCC.Sem.Result.ofOption]⟩
    | erased =>
      have huniqF : uniq = false := by
        cases hu : uniq with
        | false => rfl
        | true => exact absurd rfl (huniq hu)
      exact ⟨(H.alloc .rc { ctor, fields := vs }).1, (H.alloc .rc { ctor, fields := vs }).2,
        by simp only [evalReuseVal, hargs, hcond, ite_true, huniqF,
          Bool.false_eq_true, ite_false]⟩
    | lit _ | ctor0 _ => simp [SlotRel] at hslot
  obtain ⟨r, H', heval⟩ := hevalEx
  have hres := simHeap_reuseSlot hsim hslot hargs hvs hb heval
  rw [hphys] at hres
  obtain ⟨φ', ψ', hsim', hval', hvalExt, hφLt, hψSub, hψNe, hreach, haddr, hsame, hle⟩ := hres
  exact ⟨r, H', φ', ψ', heval, hsim', hval', hvalExt, hφLt, hψSub, hψNe, hreach, haddr, hsame, hle⟩

/-- **Leaking `dropSlot` simulation (`st' = st`, `φ' = φ`):**
Dropping an unused reset slot (`sv = .loc l` with all-immediate shell fields, or `.erased`)
preserves `SimHeap` with ZERO physical writes (`st' = st`) and unchanged value map `φ`. -/
theorem simHeap_dropSlot {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)} {ext : Nat → Nat}
    {sv : RVal} {slot : Option Nat} {rest : List RVal}
    (hsim : SimHeap H st φ ψ)
    (hslot : SlotRel ψ sv slot)
    (hb : Balance H ext (sv :: rest))
    (hshell : ∀ l, sv = .loc l →
      ∃ b, H.cell? l = some (.live 1 .dyn b) ∧ ∀ u ∈ b.fields, u.isImm = true) :
    ∃ H' ψ',
      evalDropVal H sv = .ok H' ∧
      SimHeap H' st φ ψ' ∧
      Balance H' ext rest ∧
      (∀ k opt, ψ' k = some opt → ψ k = some opt) ∧
      (∀ k rc b, H'.cell? k = some (.live rc .dyn b) → ψ' k = ψ k) ∧
      ReachablePreserved H H' ext := by
  cases sv with
  | loc l =>
    have hψl : ψ l = some slot := hslot
    have hφl : φ l = none := hsim.slot_val_disjoint_dom hψl
    obtain ⟨b, hc, himms⟩ := hshell l rfl
    have hdrop : dropAll H [.loc l] = some (setCell H l .dead) := by
      rw [dropAll_cons_step (releaseOne_final hc []), List.append_nil]
      exact dropAll_imms (setCell H l .dead) b.fields himms
    have hbFree : Balance (setCell H l .dead) ext (b.fields ++ rest) := balance_free hc hb
    have hb' : Balance (setCell H l .dead) ext rest := by
      intro k
      have h := hbFree k
      rw [refsIn_append, refsIn_imms k himms, Nat.zero_add] at h
      exact h
    have hbSlot : Balance H (fun k => ext k + refsIn k rest) [.loc l] := by
      intro k; have h := hb k; simp only [refsIn] at h ⊢; omega
    obtain ⟨H', φ', ψ', hdrop', hsim', _, hsub, hsubS, hlive, hreach, _⟩ :=
      simHeap_dropAll H [.loc l] hsim hbSlot
    rw [hdrop, Option.some.injEq] at hdrop'; subst hdrop'
    have hφEq : φ' = φ := by
      funext k
      cases hφk : φ k with
      | none =>
        cases hφ'k : φ' k with
        | none => rfl
        | some a' => have := hsub k a' hφ'k; rw [hφk] at this; cases this
      | some ak =>
        have hkl : l ≠ k := by intro he; subst he; rw [hφl] at hφk; cases hφk
        obtain ⟨rck, bk, hck⟩ := hsim.only_live_val k ak hφk
        have hl : l < H.size := (Array.getElem?_eq_some_iff.mp hc).1
        have hck' : (setCell H l .dead).cell? k = some (.live rck .dyn bk) := by
          rw [setCell_cell H l .dead hl k, ite_eq_right hkl]; exact hck
        rw [(hlive k rck bk hck').1, hφk]
    subst hφEq
    exact ⟨setCell H l .dead, ψ', by simp [evalDropVal, hdrop, IxCC.Sem.Result.ofOption],
      hsim', hb', hsubS, fun k rc bk hck => (hlive k rc bk hck).2,
      hreach.mono_ext (fun k => by omega)⟩
  | erased =>
    cases slot with
    | some _ => simp [SlotRel] at hslot
    | none =>
      have hb' : Balance H ext rest := by simpa [Balance, refsIn] using hb
      have hdrop : dropAll H [.erased] = some H := by
        have hstep : releaseOne H .erased [] = some (H, []) := rfl
        rw [dropAll_cons_step hstep, dropAll_nil]
      exact ⟨H, ψ, by simp [evalDropVal, hdrop, IxCC.Sem.Result.ofOption], hsim, hb',
        fun _ _ h => h, fun _ _ _ _ => rfl, ReachablePreserved.refl H ext⟩
  | lit _ | ctor0 _ => simp [SlotRel] at hslot

/-- Commutativity of `setCell` at an existing index `l < H.size` and `Heap.alloc .rc`. -/
theorem setCell_alloc_comm {H : Heap false} {l : Nat} (hl : l < H.size) (c : Cell) (b : Body) :
    setCell (H.alloc .rc b).2 l c = ((setCell H l c).alloc .rc b).2 := by
  have hcells : (H.cells.push (.live 1 .dyn b)).set! l c =
      (H.cells.set! l c).push (.live 1 .dyn b) := by
    apply Array.ext'
    apply List.ext_getElem?
    intro k
    rw [Array.getElem?_toList, Array.getElem?_toList]
    simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, Array.getElem?_push]
    have hl' : l < H.cells.size := hl
    have hsz : (H.cells.setIfInBounds l c).size = H.cells.size := by simp
    rw [hsz]
    by_cases hkl : l = k
    · subst hkl
      have hne : l ≠ H.cells.size := Nat.ne_of_lt hl'
      simp [hl', hne]; omega
    · by_cases hks : k = H.cells.size
      · subst hks; simp [hkl]
      · simp [hkl, hks]
  simp only [setCell, Heap.alloc, AllocPol.mode]
  exact congrArg Heap.mk hcells

/-- **Simulation of `Own.Plain.evalEnsureUnique` by 1-bit `PhysState.ensureUnique`:**
- immediate or `shared = false`: O(1) no-op (`r = v`, `H' = H`, `pv' = pv`, `st' = st`, `φ' = φ`);
- `shared = true` and `rc = 1` (**false sharing**): marks fields shared, clones into a fresh unique
  cell `aNew`, and re-points `φ l := some aNew` (keeping `r = .loc l`, `H' = H`, `ψ' = ψ`);
- `shared = true` and `rc ≥ 2` (true sharing): marks fields shared, clones into a fresh unique
  cell `aNew`, matching logical `evalClone H l b` (`r = .loc H.size`, `φ' H.size := some aNew`,
  `ψ' = ψ`). -/
theorem simHeap_ensureUnique {ρ : Env} {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)} {ext : Nat → Nat}
    {src : IxCC.Fir.Var} {v : RVal} {pv : PhysVal} {rest : List RVal}
    (hsim : SimHeap H st φ ψ)
    (hsrc : ρ.get? src = some v)
    (hv : ValRel φ v pv)
    (hb : Balance H ext (v :: rest)) :
    let (pv', st') := st.ensureUnique pv
    ∃ r H' φ',
      evalEnsureUnique ρ H src = .ok (r, H') ∧
      SimHeap H' st' φ' ψ ∧
      ValRel φ' r pv' ∧
      Balance H' ext (r :: rest) ∧
      (∀ u pu, ValRel φ u pu → (ExternalRoot ext u ∨ u ∈ rest) → ValRel φ' u pu) ∧
      (∀ k, v ≠ .loc k → k < H.size → φ' k = φ k) ∧
      ReachablePreserved H H' ext ∧
      (∀ k, ReachableFrom H ext (.loc k) → φ' k = φ k) ∧
      st.cells.length ≤ st'.cells.length ∧
      ((∀ a pb, pv = .ptr a → st.cells[a]? = some (.live false pb)) →
        r = v ∧ H' = H ∧ pv' = pv ∧ st' = st ∧ φ' = φ) := by
  cases v with
  | lit _ | ctor0 _ | erased =>
    have hpv : pv = .imm _ := hv.imm_eq rfl
    subst hpv
    exact ⟨_, H, φ, by simp [evalEnsureUnique, hsrc], hsim, hv, hb,
      (fun _ _ h _ => h), (fun _ _ _ => rfl), ReachablePreserved.refl H ext,
      (fun _ _ => rfl), Nat.le_refl _, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  | loc l =>
    obtain ⟨a, rfl, hφl⟩ := ValRel.loc_iff.mp hv
    have hdynPos : 0 < dynCount H l := by
      have hbl := hb l; simp [refsIn] at hbl; omega
    obtain ⟨rc, b, hc⟩ := hsim.only_live_val l a hφl
    have hrcPos : 0 < rc := by simpa [dynCount, hc] using hdynPos
    obtain ⟨sh, pb, hψl, ha, hcellA, hbody, huniqSh⟩ := hsim.live_at hc hφl
    cases sh with
    | false =>
      have hrc1 : rc = 1 := huniqSh rfl
      subst hrc1
      simp only [PhysState.ensureUnique, hcellA]
      exact ⟨.loc l, H, φ, by simp [evalEnsureUnique, hsrc, hc], hsim, hv, hb,
        (fun _ _ h _ => h), (fun _ _ _ => rfl), ReachablePreserved.refl H ext,
        (fun _ _ => rfl), Nat.le_refl _, fun _ => ⟨rfl, rfl, trivial, trivial, rfl⟩⟩
    | true =>
      cases rc with
      | zero => omega
      | succ rc =>
        cases rc with
        | zero =>
          -- False sharing (rc = 1, sh = true): physical clones into fresh cell, logical is no-op!
          let st₁ := st.markSharedList pb.fields
          have hsim₁ : SimHeap H st₁ φ ψ := simHeap_markSharedList_mono hsim pb.fields
          obtain ⟨hsim₂, hval₂, hsurv₂, haddr₂, hlen₂⟩ :=
            simHeap_repoint_unique hsim₁ hc hφl hb hbody rfl
          simp only [PhysState.ensureUnique, hcellA, PhysState.allocCell]
          refine ⟨.loc l, H, Function.update φ l (some st₁.cells.length),
            by simp [evalEnsureUnique, hsrc, hc], hsim₂, hval₂, hb, hsurv₂, ?_,
            ReachablePreserved.refl H ext, haddr₂,
            by rw [hlen₂, st.markSharedList_length]; omega, ?_⟩
          · intro k hne _
            have hkl : k ≠ l := fun h => hne (by rw [h])
            exact Function.update_of_ne hkl _ φ
          · intro hfalse
            have h := hfalse a pb rfl
            rw [hcellA] at h; cases h
        | succ rc =>
          -- True sharing (rc + 2, sh = true): logical `evalClone` matches `markSharedList + allocCell`!
          have hdup : ∀ u ∈ b.fields, CanDup H u := fun u hu => canDup_field hb hc hu
          obtain ⟨H₁, hincL, hb₁⟩ := incList_balance hb hdup
          obtain ⟨hsim₁, hlen₁⟩ := simHeap_incList hsim hbody.2 hincL
          obtain ⟨hsize₁, hcb₁, _⟩ := incList_preserves_cell_body hincL
          obtain ⟨rc₁, hrcLe, hc₁⟩ := hcb₁ l (rc + 2) b hc
          obtain ⟨rc₁', hrc₁Eq⟩ : ∃ r, rc₁ = r + 2 := ⟨rc₁ - 2, by omega⟩
          subst hrc₁Eq
          let st₁ := st.markSharedList pb.fields
          rcases hcall : st₁.allocCell pb with ⟨aNew, st₂⟩
          obtain ⟨hsim₂, hvalNew, hvalExt, hlen₂⟩ := simHeap_alloc hsim₁ hbody hcall
          let H₂ := (H₁.alloc .rc b).2
          let H₃ := setCell H₂ l (.live (rc₁' + 1) .dyn b)
          have hl₁ : l < H₁.size := (Array.getElem?_eq_some_iff.mp hc₁).1
          have hcellAllocL : H₂.cell? l = some (.live (rc₁' + 2) .dyn b) := by
            simp only [H₂, Heap.alloc, Heap.cell?, Array.getElem?_push]
            have hne : l ≠ H₁.cells.size := Nat.ne_of_lt hl₁
            rw [ite_eq_right hne]; exact hc₁
          have hdropAlloc : dropAll H₂ [.loc l] = some H₃ := by
            have hstep : releaseOne H₂ (.loc l) [] = some (H₃, []) := by
              simp [releaseOne, hcellAllocL, H₃]
            rw [dropAll_cons_step hstep, dropAll_nil]
          have hbFields : Balance H₁ (fun k => ext k + refsIn k (.loc l :: rest)) b.fields :=
            balance_split_pending hb₁
          have hbAlloc : Balance H₂ (fun k => ext k + refsIn k (.loc l :: rest)) [.loc H₁.size] :=
            balance_alloc hbFields
          have hbDrop : Balance H₂ (fun k => ext k + refsIn k (.loc H₁.size :: rest)) [.loc l] := by
            intro k; have h := hbAlloc k; simp only [refsIn] at h ⊢; omega
          obtain ⟨H₃', φ₃, ψ₃, hdrop₃, hsim₃, hb₃ext, hsub₃, hsubS₃, hlive₃, hreach₃, _⟩ :=
            simHeap_dropAll H₂ [.loc l] hsim₂ hbDrop
          rw [hdropAlloc, Option.some.injEq] at hdrop₃; subst hdrop₃
          -- `l` remains live (`rc₁' + 1`), so NO cells die in `H₃`; thus `φ₃ = φ₂` and `ψ₃ = ψ`!
          have hφ₃Eq : φ₃ = Function.update φ H₁.size (some aNew) := by
            funext k
            cases hφk : Function.update φ H₁.size (some aNew) k with
            | none =>
              cases hφ'k : φ₃ k with
              | none => rfl
              | some a' => have := hsub₃ k a' hφ'k; rw [hφk] at this; cases this
            | some ak =>
              obtain ⟨rck, bk, hck⟩ := hsim₂.only_live_val k ak hφk
              have hl₂ : l < H₂.size := (Array.getElem?_eq_some_iff.mp hcellAllocL).1
              have hck₃ : H₃.cell? k = some (.live (if l = k then rc₁' + 1 else rck) .dyn bk) := by
                simp only [H₃, setCell_cell H₂ l _ hl₂ k]
                by_cases hlk : l = k
                · subst hlk; rw [hcellAllocL] at hck
                  simp only [Option.some.injEq, Cell.live.injEq] at hck
                  obtain ⟨_, _, rfl⟩ := hck; simp
                · rw [ite_eq_right hlk, ite_eq_right hlk]; exact hck
              rw [(hlive₃ k _ bk hck₃).1, hφk]
          have hψ₃Eq : ψ₃ = ψ := by
            funext k
            cases hψk : ψ k with
            | none =>
              cases hψ'k : ψ₃ k with
              | none => rfl
              | some opt' => have := hsubS₃ k opt' hψ'k; rw [hψk] at this; cases this
            | some optk =>
              obtain ⟨bk, hck⟩ := hsim₂.only_live_slot k optk hψk
              have hlk : l ≠ k := by intro he; subst he; rw [hψl] at hψk; cases hψk
              have hl₂ : l < H₂.size := (Array.getElem?_eq_some_iff.mp hcellAllocL).1
              have hck₃ : H₃.cell? k = some (.live 1 .dyn bk) := by
                simp only [H₃, setCell_cell H₂ l _ hl₂ k, ite_eq_right hlk]; exact hck
              rw [(hlive₃ k 1 bk hck₃).2, hψk]
          rw [hφ₃Eq, hψ₃Eq] at hsim₃
          have hbFinal : Balance H₃ ext (.loc H₁.size :: rest) := balance_merge_pending hb₃ext
          have hreach : ReachablePreserved H H₃ ext :=
            (reachablePreserved_incList hincL).trans
              ((ReachablePreserved.alloc H₁ ext b).trans (hreach₃.mono_ext (fun k => by omega)))
          have hφLt : ∀ k, k < H.size →
              Function.update φ H₁.size (some aNew) k = φ k :=
            fun k hlt => Function.update_of_ne (by omega : k ≠ H₁.size) (some aNew) φ
          have haddr := reachable_addr_preserved hsim hsim₃ hb
            (fun k ak hlt h => by rw [hφLt k hlt] at h; exact h)
            (fun _ _ _ h => h) hreach
          have heval : evalEnsureUnique ρ H src = .ok (.loc H₁.size, H₃) := by
            simp only [evalEnsureUnique, hsrc, hc, evalClone, hincL]
            change IxCC.Sem.Result.ofOption ((dropAll H₂ [.loc l]).map (RVal.loc H₁.size, ·)) = _
            rw [hdropAlloc]; rfl
          simp only [PhysState.ensureUnique, hcellA]
          change let (pv', st') := (let (a', st₂) := st₁.allocCell pb; (PhysVal.ptr a', st₂)); _
          rw [hcall]
          refine ⟨.loc H₁.size, H₃, Function.update φ H₁.size (some aNew),
            heval, hsim₃, hvalNew, hbFinal, (fun u pu hu _ => hvalExt u pu hu),
            (fun k _ hlt => hφLt k hlt), hreach, haddr, by dsimp; omega, ?_⟩
          intro hfalse
          have h := hfalse a pb rfl
          rw [hcellA] at h; cases h

/-! ## 9. Readback, Field Projection & Goldilocks 1-Bit Flag -/

/-- Reading a live cell at its mapped physical address returns the exact constructor descriptor
and field count. -/
theorem simHeap_ctor_eq {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)} {l rc a : Nat} {b : Body}
    (hsim : SimHeap H st φ ψ)
    (hc : H.cell? l = some (.live rc .dyn b))
    (hφl : φ l = some a) :
    ∃ sh pb, st.cells[a]? = some (.live sh pb) ∧
      pb.ctor = b.ctor ∧ pb.fields.length = b.fields.length := by
  obtain ⟨sh, pb, _, _, hcell, ⟨hctor, hfields⟩, _⟩ := hsim.live_at hc hφl
  exact ⟨sh, pb, hcell, hctor, hfields.length_eq.symm⟩

/-- Projecting field `i` of a live cell from `st.cells[a]` yields a physical value `pv`
satisfying `ValRel φ v pv`. -/
theorem simHeap_readback_field_eq {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)} {l rc a i : Nat} {b : Body} {v : RVal}
    (hsim : SimHeap H st φ ψ)
    (hc : H.cell? l = some (.live rc .dyn b))
    (hφl : φ l = some a)
    (hi : b.fields[i]? = some v) :
    ∃ sh pb pv, st.cells[a]? = some (.live sh pb) ∧
      pb.ctor = b.ctor ∧ pb.fields[i]? = some pv ∧ ValRel φ v pv := by
  obtain ⟨sh, pb, _, _, hcell, ⟨hctor, hfields⟩, _⟩ := hsim.live_at hc hφl
  have hmem : ∀ {xs : List RVal} {ys : List PhysVal} {idx : Nat} {x : RVal},
      List.Forall₂ (ValRel φ) xs ys → xs[idx]? = some x →
      ∃ y, ys[idx]? = some y ∧ ValRel φ x y := by
    intro xs ys idx x hfor
    induction hfor generalizing idx with
    | nil => intro h; simp at h
    | cons hxy _ ih =>
      intro h
      cases idx with
      | zero => simp at h; subst h; exact ⟨_, rfl, hxy⟩
      | succ idx => simpa using ih h
  obtain ⟨pv, hpv, hrel⟩ := hmem hfields hi
  exact ⟨sh, pb, pv, hcell, hctor, hpv, hrel⟩

/-- The 1-bit `shared` encodings (`0` = Unique, `1` = Shared) are unconditionally distinct in the
Goldilocks prime field (no RC wrap bound required). -/
theorem goldilocks_shared_bit_distinct :
    ((0 : Nat) : Aiur.Library.U32.Goldilocks.F) ≠ (1 : Aiur.Library.U32.Goldilocks.F) := by
  intro h
  have hv := congrArg ZMod.val h
  have h1lt : 1 < Aiur.Library.U32.Goldilocks.modulus := by decide
  have h1val : (1 : Aiur.Library.U32.Goldilocks.F).val = 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt h1lt]
  rw [Nat.cast_zero, ZMod.val_zero, h1val] at hv
  cases hv

/-! ## 10. 1-Bit Dynamic Array Operations, Physical Value Model & Cancellation Laws -/

/-- Physical array cell body for elements `us`: `Fir.arrInfo us.length` with fields `us`. -/
def physArrBody (us : List PhysVal) : PhysBody :=
  { ctor := IxCC.Fir.arrInfo us.length, fields := us }

@[simp] theorem sizeClassOfBody_physArrBody (us : List PhysVal) :
    sizeClassOfBody (physArrBody us) = .small := by
  simp [sizeClassOfBody, sizeClassOfCtor, physArrBody, IxCC.Fir.arrInfo]

theorem bodyRel_arrBody {φ : Nat → Option Nat} {vs : List RVal} {us : List PhysVal}
    (h : List.Forall₂ (ValRel φ) vs us) : BodyRel φ (arrBody vs) (physArrBody us) :=
  ⟨by simp [arrBody, physArrBody, h.length_eq], h⟩

/-- Physical 1-bit in-place array update (O(1) reuse when `shared = false`): overwrites cell `a`
with `.live false (physArrBody xs)` in place (0 allocations, 0 decs). -/
def PhysState.placeInPlace (st : PhysState) (a : Nat) (xs : List PhysVal) : PhysState :=
  st.reuseInPlace a (physArrBody xs)

@[simp] theorem PhysState.placeInPlace_length (st : PhysState) (a : Nat) (xs : List PhysVal) :
    (st.placeInPlace a xs).cells.length = st.cells.length :=
  st.reuseInPlace_length a (physArrBody xs)

/-- Physical 1-bit copy-based array placement: marks every element of `xs` shared and allocates
a fresh unique array cell (0 decs). -/
def PhysState.placeCopy (st : PhysState) (xs : List PhysVal) : Nat × PhysState :=
  (st.markSharedList xs).allocCell (physArrBody xs)

@[simp] theorem PhysState.placeCopy_length (st : PhysState) (xs : List PhysVal) :
    (st.placeCopy xs).2.cells.length = st.cells.length + 1 := by
  simp [PhysState.placeCopy]

/-- Physical 1-bit empty array placement: returns immediate empty array with 0 writes. -/
def PhysState.placeEmpty (st : PhysState) : PhysVal × PhysState :=
  (.imm (.ctor0 (IxCC.Fir.arrInfo 0)), st)

/-- Walk `xs` (passed in reverse by `PhysState.allocList`), marking each element shared and
allocating a fresh unique `consC` cell `[x, acc]`. Total (no `Option`, no `fuel`). -/
def PhysState.allocListStep (consC : IxCC.Fir.CtorInfo) (st : PhysState) (acc : PhysVal) :
    List PhysVal → PhysVal × PhysState
  | [] => (acc, st)
  | x :: xs =>
    let st₁ := st.markShared x
    let (a, st₂) := st₁.allocCell { ctor := consC, fields := [x, acc] }
    st₂.allocListStep consC (.ptr a) xs

theorem PhysState.allocListStep_length (consC : IxCC.Fir.CtorInfo) (st : PhysState)
    (acc : PhysVal) (xs : List PhysVal) :
    (st.allocListStep consC acc xs).2.cells.length = st.cells.length + xs.length := by
  induction xs generalizing st acc with
  | nil => simp [PhysState.allocListStep]
  | cons x xs ih =>
    simp only [PhysState.allocListStep, ih, PhysState.allocCell_length,
      PhysState.markShared_length, List.length_cons]
    omega

/-- Allocate a fresh boxed linked list representing `xs` in `st`, mirroring `Own.Plain.allocList`. -/
def PhysState.allocList (nilC consC : IxCC.Fir.CtorInfo) (st : PhysState)
    (xs : List PhysVal) : PhysVal × PhysState :=
  st.allocListStep consC (.imm (.ctor0 nilC)) xs.reverse

theorem PhysState.allocList_length (nilC consC : IxCC.Fir.CtorInfo) (st : PhysState)
    (xs : List PhysVal) :
    (st.allocList nilC consC xs).2.cells.length = st.cells.length + xs.length := by
  simp [PhysState.allocList, PhysState.allocListStep_length]

/-- Read a physical value as an array's elements: a live cell under `.arr` or the fieldless
empty array `.imm (.ctor0 c)` with `c.key = .arr`. -/
def PhysVal.asArr (st : PhysState) : PhysVal → Option (List PhysVal)
  | .ptr a =>
    match st.cells[a]? with
    | some (.live _ pb) => if pb.ctor.key = .arr then some pb.fields else none
    | none => none
  | .imm (.ctor0 c) => if c.key = .arr then some [] else none
  | _ => none

/-- Read a finite boxed `List` constructor spine in `PhysState` under pinned `nilC`/`consC`
with depth fuel `fuel`, mirroring `Own.RVal.asListAux`. -/
def PhysVal.asListAux (nilC consC : IxCC.Fir.CtorInfo) (st : PhysState) :
    Nat → PhysVal → Option (List PhysVal)
  | _, .imm (.ctor0 c) => if c = nilC then some [] else none
  | fuel + 1, .ptr a =>
    match st.cells[a]? with
    | some (.live _ pb) =>
      if pb.ctor = nilC && pb.fields.isEmpty then some []
      else if pb.ctor = consC then
        match pb.fields with
        | [hd, tl] => (PhysVal.asListAux nilC consC st fuel tl).map (hd :: ·)
        | _ => none
      else none
    | none => none
  | _, _ => none

/-- Read a finite boxed `List` constructor spine in `PhysState` under pinned `nilC`/`consC`. -/
def PhysVal.asList (nilC consC : IxCC.Fir.CtorInfo) (st : PhysState) (v : PhysVal) :
    Option (List PhysVal) :=
  PhysVal.asListAux nilC consC st (st.cells.length + 1) v

/-- Physical pending value for `IxCC.Src.ArrOp.eval`, mirroring `IxCC.Own.PVal`. -/
inductive PhysPVal where
  | val (v : PhysVal)
  | arr (xs : List PhysPVal)
  | list (xs : List PhysPVal)
  deriving Inhabited

def PhysPVal.asNat : PhysPVal → Option Nat
  | .val (.imm (.lit (.nat n))) => some n
  | _ => none

def PhysPVal.asArr (st : PhysState) : PhysPVal → Option (List PhysPVal)
  | .val v => (v.asArr st).map (·.map .val)
  | .arr xs => some xs
  | .list _ => none

def PhysPVal.asList (nilC consC : IxCC.Fir.CtorInfo) (st : PhysState) :
    PhysPVal → Option (List PhysPVal)
  | .val v => (v.asList nilC consC st).map (·.map .val)
  | .list xs => some xs
  | .arr _ => none

/-- Physical value model for `IxCC.Src.ArrOp.eval`, mirroring `IxCC.Own.pmodel (nc := false)`. -/
def physPModel (st : PhysState)
    (lc : Option (IxCC.Fir.CtorInfo × IxCC.Fir.CtorInfo) := none) :
    IxCC.Sem.ValModel PhysPVal where
  nat n := .val (.imm (.lit (.nat n)))
  asNat := PhysPVal.asNat
  arr := .arr
  asArr := PhysPVal.asArr st
  list := match lc with
    | some _ => .list
    | none => fun _ => .val (.imm .erased)
  asList := match lc with
    | some (nilC, consC) => PhysPVal.asList nilC consC st
    | none => fun _ => none

/-- The physical body of a unique (`shared = false`) cell at address `a`. -/
def PhysState.uniqueBody (st : PhysState) (a : Nat) : Option PhysBody :=
  match st.cells[a]? with
  | some (.live false pb) => some pb
  | _ => none

/-- Physical 1-bit in-place eligibility for `set`, `push`, and `pop` on a unique
(`shared = false`) cell. -/
def PhysState.inPlace (st : PhysState) : IxCC.Src.ArrOp → List PhysVal → Option Nat
  | .set, [.ptr a, .imm (.lit (.nat i)), _] =>
    match st.uniqueBody a with
    | some pb => if i < pb.fields.length then some a else none
    | none => none
  | .push, [.ptr a, _] =>
    match st.uniqueBody a with
    | some _ => some a
    | none => none
  | .pop, [.ptr a] =>
    match st.uniqueBody a with
    | some pb => if 0 < pb.fields.length then some a else none
    | none => none
  | _, _ => none

/-- Extract physical values from a list of pending physical values, mirroring `Own.Plain.pvals`. -/
def physPvals : List PhysPVal → Option (List PhysVal)
  | [] => some []
  | .val v :: ps => (physPvals ps).map (v :: ·)
  | .arr _ :: _ => none
  | .list _ :: _ => none

/-- Physical 1-bit array placement mirroring `Own.Plain.placeArr` (total, fuel-free). -/
def PhysState.placeArr (st : PhysState) (op : IxCC.Src.ArrOp)
    (pvs us : List PhysVal) : PhysVal × PhysState :=
  match us with
  | [] => st.placeEmpty
  | _ :: _ =>
    match st.inPlace op pvs with
    | some a => (.ptr a, st.placeInPlace a us)
    | none =>
      let (a, st') := st.placeCopy us
      (.ptr a, st')

theorem PhysState.placeArr_length_le (st : PhysState) (op : IxCC.Src.ArrOp)
    (pvs us : List PhysVal) :
    st.cells.length ≤ (st.placeArr op pvs us).2.cells.length := by
  unfold PhysState.placeArr
  cases us with
  | nil => simp [PhysState.placeEmpty]
  | cons u us' =>
    cases st.inPlace op pvs with
    | some a => simp [PhysState.placeInPlace]
    | none => simp [PhysState.placeCopy]

/-- Full physical 1-bit evaluation of an array primitive, mirroring `Own.Plain.evalArr (nc := false)`
with ZERO fuel and ZERO decrements. -/
def PhysState.evalArr (st : PhysState) (op : IxCC.Src.ArrOp)
    (pvs : List PhysVal)
    (lc : Option (IxCC.Fir.CtorInfo × IxCC.Fir.CtorInfo) := none) :
    Option (PhysVal × PhysState) :=
  match op.eval (physPModel st lc) (pvs.map .val) with
  | .ok (.val u) => some (u, st)
  | .ok (.arr ps) =>
    match physPvals ps with
    | some us => some (st.placeArr op pvs us)
    | none => none
  | .ok (.list ps) =>
    match lc, physPvals ps with
    | some (nilC, consC), some us => some (st.allocList nilC consC us)
    | _, _ => none
  | _ => none

theorem PhysState.evalArr_length_le {st st' : PhysState} {op : IxCC.Src.ArrOp}
    {pvs : List PhysVal} {lc : Option (IxCC.Fir.CtorInfo × IxCC.Fir.CtorInfo)} {prv : PhysVal}
    (h : st.evalArr op pvs lc = some (prv, st')) :
    st.cells.length ≤ st'.cells.length := by
  unfold PhysState.evalArr at h
  cases he : op.eval (physPModel st lc) (pvs.map .val) with
  | timeout | resource _ | trap | stuck => simp [he] at h
  | ok pp =>
    simp only [he] at h
    cases pp with
    | val u =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h; exact Nat.le_refl _
    | arr ps =>
      cases hp : physPvals ps with
      | none => simp [hp] at h
      | some us =>
        simp only [hp, Option.some.injEq] at h
        have hst' : (st.placeArr op pvs us).2 = st' := congrArg Prod.snd h
        rw [← hst']
        exact st.placeArr_length_le op pvs us
    | list ps =>
      cases lc with
      | none => simp at h
      | some nc =>
        cases hp : physPvals ps with
        | none => simp [hp] at h
        | some us =>
          simp only [hp, Option.some.injEq] at h
          have hst' : (st.allocList nc.1 nc.2 us).2 = st' := congrArg Prod.snd h
          rw [← hst', PhysState.allocList_length]
          omega

/-! ### Algebraic & Cancellation Laws on `Own.Heap` for `inc`, `alloc`, `dropAll`, and `placeCopy` -/

theorem setCell_self {H : Heap false} {l : Nat} {c : Cell}
    (hc : H.cell? l = some c) : setCell H l c = H := by
  cases H with
  | mk cells =>
    simp only [setCell]
    congr 1
    apply Array.ext'
    apply List.ext_getElem?
    intro k
    rw [Array.getElem?_toList, Array.getElem?_toList]
    simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    have hl : l < cells.size := (Array.getElem?_eq_some_iff.mp hc).1
    simp only [hl, ite_true]
    by_cases hlk : l = k
    · subst hlk; simpa [Heap.cell?] using hc.symm
    · simp [hlk]

theorem setCell_setCell_same (H : Heap false) (l : Nat) (c₁ c₂ : Cell) :
    setCell (setCell H l c₁) l c₂ = setCell H l c₂ := by
  cases H with
  | mk cells =>
    simp only [setCell]
    congr 1
    apply Array.ext'
    apply List.ext_getElem?
    intro k
    rw [Array.getElem?_toList, Array.getElem?_toList]
    simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, Array.size_setIfInBounds]
    by_cases hlk : l = k <;> simp [hlk]

theorem setCell_setCell_comm (H : Heap false) {l₁ l₂ : Nat} (hne : l₁ ≠ l₂) (c₁ c₂ : Cell) :
    setCell (setCell H l₁ c₁) l₂ c₂ = setCell (setCell H l₂ c₂) l₁ c₁ := by
  cases H with
  | mk cells =>
    simp only [setCell]
    congr 1
    apply Array.ext'
    apply List.ext_getElem?
    intro k
    rw [Array.getElem?_toList, Array.getElem?_toList]
    simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, Array.size_setIfInBounds]
    by_cases hk1 : l₁ = k <;> by_cases hk2 : l₂ = k
    · exact absurd (hk1.trans hk2.symm) hne
    · simp [hk1, hk2]
    · simp [hk1, hk2]
    · simp [hk1, hk2]

theorem inc_zero_of_canDup {H : Heap false} {v : RVal} (hdup : CanDup H v) :
    IxCC.Own.Rc.inc H v 0 = some H := by
  cases v with
  | lit _ | ctor0 _ | erased => rfl
  | loc l =>
    simp only [CanDup] at hdup
    cases hc : H.cell? l with
    | none => simp [dynCount, hc] at hdup
    | some c =>
      cases c with
      | dead => simp [dynCount, hc] at hdup
      | live rc m b =>
        cases m with
        | static => simp [dynCount, hc] at hdup
        | dyn =>
          have hpos : 0 < rc := by simpa [dynCount, hc] using hdup
          rw [inc_dyn hc hpos 0, Nat.add_zero, setCell_self hc]

theorem inc_add (H : Heap false) (v : RVal) (m n : Nat) :
    (IxCC.Own.Rc.inc H v m).bind (fun H₁ => IxCC.Own.Rc.inc H₁ v n) =
      IxCC.Own.Rc.inc H v (m + n) := by
  cases v with
  | lit _ | ctor0 _ | erased => rfl
  | loc l =>
    cases hc : H.cell? l with
    | none => simp [IxCC.Own.Rc.inc, changeCount, hc]
    | some c =>
      cases c with
      | dead => simp [IxCC.Own.Rc.inc, changeCount, hc]
      | live rc m₀ b =>
        cases m₀ with
        | static => simp [IxCC.Own.Rc.inc, changeCount, hc]
        | dyn =>
          by_cases hrc : rc = 0
          · simp [IxCC.Own.Rc.inc, changeCount, hc, hrc]
          · have hpos : 0 < rc := by omega
            have hl : l < H.size := (Array.getElem?_eq_some_iff.mp hc).1
            rw [inc_dyn hc hpos m, inc_dyn hc hpos (m + n)]
            simp only [Option.bind_some]
            have hc₁ : (setCell H l (.live (rc + m) .dyn b)).cell? l =
                some (.live (rc + m) .dyn b) := by
              rw [setCell_cell H l _ hl l]; simp
            rw [inc_dyn hc₁ (by omega) n, setCell_setCell_same, Nat.add_assoc]

theorem inc_cell_ne {H H₁ : Heap false} {l₁ l₂ n : Nat}
    (hne : l₁ ≠ l₂) (hinc : IxCC.Own.Rc.inc H (.loc l₂) n = some H₁) :
    H₁.cell? l₁ = H.cell? l₁ := by
  cases hc₂ : H.cell? l₂ with
  | none => simp [IxCC.Own.Rc.inc, changeCount, hc₂] at hinc
  | some c₂ =>
    cases c₂ with
    | dead => simp [IxCC.Own.Rc.inc, changeCount, hc₂] at hinc
    | live rc₂ m₂ b₂ =>
      cases m₂ with
      | static =>
        simp only [IxCC.Own.Rc.inc, changeCount, hc₂, Option.some.injEq] at hinc
        subst hinc; rfl
      | dyn =>
        by_cases h2 : rc₂ = 0
        · simp [IxCC.Own.Rc.inc, changeCount, hc₂, h2] at hinc
        · have hl₂ : l₂ < H.size := (Array.getElem?_eq_some_iff.mp hc₂).1
          rw [inc_dyn hc₂ (by omega) n, Option.some.injEq] at hinc
          subst hinc
          rw [setCell_cell H l₂ _ hl₂ l₁, ite_eq_right (Ne.symm hne)]

theorem inc_comm (H : Heap false) (u v : RVal) (m n : Nat) :
    (IxCC.Own.Rc.inc H u m).bind (fun H₁ => IxCC.Own.Rc.inc H₁ v n) =
      (IxCC.Own.Rc.inc H v n).bind (fun H₁ => IxCC.Own.Rc.inc H₁ u m) := by
  cases u with
  | lit _ | ctor0 _ | erased => simp [IxCC.Own.Rc.inc, changeCount]
  | loc l₁ =>
    cases v with
    | lit _ | ctor0 _ | erased => simp [IxCC.Own.Rc.inc, changeCount]
    | loc l₂ =>
      by_cases heq : l₁ = l₂
      · subst heq; rw [inc_add, inc_add, Nat.add_comm]
      · cases hc₁ : H.cell? l₁ with
        | none =>
          have hl : IxCC.Own.Rc.inc H (.loc l₁) m = none := by
            simp [IxCC.Own.Rc.inc, changeCount, hc₁]
          rw [hl, Option.bind_none]
          cases h2 : IxCC.Own.Rc.inc H (.loc l₂) n with
          | none => rfl
          | some H₁ =>
            have hc₁' : H₁.cell? l₁ = none := (inc_cell_ne heq h2).trans hc₁
            simp [IxCC.Own.Rc.inc, changeCount, hc₁']
        | some c₁ =>
          cases c₁ with
          | dead =>
            have hl : IxCC.Own.Rc.inc H (.loc l₁) m = none := by
              simp [IxCC.Own.Rc.inc, changeCount, hc₁]
            rw [hl, Option.bind_none]
            cases h2 : IxCC.Own.Rc.inc H (.loc l₂) n with
            | none => rfl
            | some H₁ =>
              have hc₁' : H₁.cell? l₁ = some .dead := (inc_cell_ne heq h2).trans hc₁
              simp [IxCC.Own.Rc.inc, changeCount, hc₁']
          | live rc₁ m₁ b₁ =>
            cases m₁ with
            | static =>
              have hl : IxCC.Own.Rc.inc H (.loc l₁) m = some H := by
                simp [IxCC.Own.Rc.inc, changeCount, hc₁]
              rw [hl, Option.bind_some]
              cases h2 : IxCC.Own.Rc.inc H (.loc l₂) n with
              | none => rfl
              | some H₁ =>
                have hc₁' : H₁.cell? l₁ = some (.live rc₁ .static b₁) :=
                  (inc_cell_ne heq h2).trans hc₁
                simp [IxCC.Own.Rc.inc, changeCount, hc₁']
            | dyn =>
              by_cases h1 : rc₁ = 0
              · have hl : IxCC.Own.Rc.inc H (.loc l₁) m = none := by
                  simp [IxCC.Own.Rc.inc, changeCount, hc₁, h1]
                rw [hl, Option.bind_none]
                cases h2 : IxCC.Own.Rc.inc H (.loc l₂) n with
                | none => rfl
                | some H₁ =>
                  have hc₁' : H₁.cell? l₁ = some (.live 0 .dyn b₁) := by
                    rw [inc_cell_ne heq h2, ← h1]; exact hc₁
                  simp [IxCC.Own.Rc.inc, changeCount, hc₁']
              · have hl₁ : l₁ < H.size := (Array.getElem?_eq_some_iff.mp hc₁).1
                rw [inc_dyn hc₁ (by omega) m, Option.bind_some]
                cases hc₂ : H.cell? l₂ with
                | none =>
                  have hc₂' : (setCell H l₁ (.live (rc₁ + m) .dyn b₁)).cell? l₂ = none := by
                    rw [setCell_cell H l₁ _ hl₁ l₂, ite_eq_right heq]; exact hc₂
                  simp [IxCC.Own.Rc.inc, changeCount, hc₂, hc₂']
                | some c₂ =>
                  cases c₂ with
                  | dead =>
                    have hc₂' : (setCell H l₁ (.live (rc₁ + m) .dyn b₁)).cell? l₂ = some .dead := by
                      rw [setCell_cell H l₁ _ hl₁ l₂, ite_eq_right heq]; exact hc₂
                    simp [IxCC.Own.Rc.inc, changeCount, hc₂, hc₂']
                  | live rc₂ m₂ b₂ =>
                    cases m₂ with
                    | static =>
                      have hc₂' : (setCell H l₁ (.live (rc₁ + m) .dyn b₁)).cell? l₂ =
                          some (.live rc₂ .static b₂) := by
                        rw [setCell_cell H l₁ _ hl₁ l₂, ite_eq_right heq]; exact hc₂
                      have hr₂ : IxCC.Own.Rc.inc H (.loc l₂) n = some H := by
                        simp [IxCC.Own.Rc.inc, changeCount, hc₂]
                      have hl₂ : IxCC.Own.Rc.inc (setCell H l₁ (.live (rc₁ + m) .dyn b₁))
                          (.loc l₂) n = some (setCell H l₁ (.live (rc₁ + m) .dyn b₁)) := by
                        simp [IxCC.Own.Rc.inc, changeCount, hc₂']
                      rw [hr₂, Option.bind_some, hl₂, inc_dyn hc₁ (by omega) m]
                    | dyn =>
                      by_cases h2 : rc₂ = 0
                      · have hc₂' : (setCell H l₁ (.live (rc₁ + m) .dyn b₁)).cell? l₂ =
                            some (.live 0 .dyn b₂) := by
                          rw [setCell_cell H l₁ _ hl₁ l₂, ite_eq_right heq, ← h2]; exact hc₂
                        simp [IxCC.Own.Rc.inc, changeCount, hc₂, hc₂', h2]
                      · have hl₂ : l₂ < H.size := (Array.getElem?_eq_some_iff.mp hc₂).1
                        have hc₂' : (setCell H l₁ (.live (rc₁ + m) .dyn b₁)).cell? l₂ =
                            some (.live rc₂ .dyn b₂) := by
                          rw [setCell_cell H l₁ _ hl₁ l₂, ite_eq_right heq]; exact hc₂
                        have hc₁' : (setCell H l₂ (.live (rc₂ + n) .dyn b₂)).cell? l₁ =
                            some (.live rc₁ .dyn b₁) := by
                          rw [setCell_cell H l₂ _ hl₂ l₁, ite_eq_right (Ne.symm heq)]; exact hc₁
                        rw [inc_dyn hc₂ (by omega) n, inc_dyn hc₂' (by omega) n]
                        simp only [Option.bind_some]
                        rw [inc_dyn hc₁' (by omega) m, setCell_setCell_comm H heq]

theorem inc_alloc_comm {H H₁ : Heap false} {v : RVal} {n : Nat} (b : Body)
    (hinc : IxCC.Own.Rc.inc H v n = some H₁) :
    IxCC.Own.Rc.inc (H.alloc .rc b).2 v n = some (H₁.alloc .rc b).2 ∧
      (H₁.alloc .rc b).1 = (H.alloc .rc b).1 := by
  have hsz : H₁.size = H.size := (inc_preserves_cell_body hinc).1
  have hr : (H₁.alloc .rc b).1 = (H.alloc .rc b).1 := by simp only [Heap.alloc]; congr 1
  refine ⟨?_, hr⟩
  cases v with
  | lit _ | ctor0 _ | erased =>
    simp only [IxCC.Own.Rc.inc, changeCount, Option.some.injEq] at hinc ⊢
    subst hinc; rfl
  | loc l =>
    cases hc : H.cell? l with
    | none => simp [IxCC.Own.Rc.inc, changeCount, hc] at hinc
    | some c =>
      cases c with
      | dead => simp [IxCC.Own.Rc.inc, changeCount, hc] at hinc
      | live rc m b₀ =>
        have hl : l < H.size := (Array.getElem?_eq_some_iff.mp hc).1
        have hca : (H.alloc .rc b).2.cell? l = some (.live rc m b₀) := by
          simp only [Heap.alloc, Heap.cell?, Array.getElem?_push]
          have hne : l ≠ H.cells.size := Nat.ne_of_lt hl
          rw [ite_eq_right hne]; exact hc
        cases m with
        | static =>
          simp only [IxCC.Own.Rc.inc, changeCount, hc, Option.some.injEq] at hinc
          subst hinc; simp [IxCC.Own.Rc.inc, changeCount, hca]
        | dyn =>
          by_cases hrc : rc = 0
          · simp [IxCC.Own.Rc.inc, changeCount, hc, hrc] at hinc
          · rw [inc_dyn hc (by omega) n, Option.some.injEq] at hinc
            subst hinc
            rw [inc_dyn hca (by omega) n, setCell_alloc_comm hl (.live (rc + n) .dyn b₀) b]

theorem incList_singleton (H : Heap false) (v : RVal) :
    incList H [v] = IxCC.Own.Rc.inc H v 1 := by
  simp only [incList, bind, Option.bind]
  cases IxCC.Own.Rc.inc H v 1 <;> rfl

theorem incList_append (H : Heap false) (xs ys : List RVal) :
    incList H (xs ++ ys) = (incList H xs).bind (fun H₁ => incList H₁ ys) := by
  induction xs generalizing H with
  | nil => simp [incList]
  | cons x xs ih =>
    simp only [List.cons_append, incList, bind, Option.bind]
    cases IxCC.Own.Rc.inc H x 1 with
    | none => rfl
    | some H₁ => exact ih H₁

theorem incList_replicate_succ (H : Heap false) (v : RVal) :
    ∀ n : Nat, incList H (List.replicate (n + 1) v) = IxCC.Own.Rc.inc H v (n + 1)
  | 0 => incList_singleton H v
  | n + 1 => by
    simp only [List.replicate_succ, incList, bind, Option.bind]
    have ih := fun H₁ => incList_replicate_succ H₁ v n
    have hbind : (IxCC.Own.Rc.inc H v 1).bind (fun H₁ => incList H₁ (List.replicate (n + 1) v)) =
        (IxCC.Own.Rc.inc H v 1).bind (fun H₁ => IxCC.Own.Rc.inc H₁ v (n + 1)) := by
      cases IxCC.Own.Rc.inc H v 1 with
      | none => rfl
      | some H₁ => exact ih H₁
    change (IxCC.Own.Rc.inc H v 1).bind (fun H₁ => incList H₁ (List.replicate (n + 1) v)) = _
    rw [hbind, inc_add, Nat.add_comm 1 (n + 1)]

theorem incList_cons_comm (H : Heap false) (v : RVal) (xs : List RVal) :
    incList H (v :: xs) = (incList H xs).bind (fun H₁ => IxCC.Own.Rc.inc H₁ v 1) := by
  induction xs generalizing H with
  | nil => exact incList_singleton H v
  | cons x xs ih =>
    change (IxCC.Own.Rc.inc H v 1).bind
        (fun H₁ => (IxCC.Own.Rc.inc H₁ x 1).bind (fun H₂ => incList H₂ xs)) =
      ((IxCC.Own.Rc.inc H x 1).bind (fun H₁ => incList H₁ xs)).bind
        (fun H₂ => IxCC.Own.Rc.inc H₂ v 1)
    rw [← Option.bind_assoc, inc_comm H v x 1 1, Option.bind_assoc, Option.bind_assoc]
    cases IxCC.Own.Rc.inc H x 1 with
    | none => rfl
    | some H₁ => exact ih H₁

theorem incList_insert_comm (H : Heap false) (xs : List RVal) (v : RVal) (ys : List RVal) :
    incList H (xs ++ v :: ys) =
      (incList H (xs ++ ys)).bind (fun H₁ => IxCC.Own.Rc.inc H₁ v 1) := by
  rw [incList_append, incList_append, Option.bind_assoc]
  cases incList H xs with
  | none => rfl
  | some H₁ => exact incList_cons_comm H₁ v ys

private theorem list_set_eq_take_cons_drop {α : Type} :
    ∀ (xs : List α) (i : Nat) (v : α), i < xs.length →
      xs.set i v = xs.take i ++ v :: xs.drop (i + 1)
  | [], _, _, hi => by simp at hi
  | x :: xs, 0, v, _ => rfl
  | x :: xs, i + 1, v, hi => by
    simp only [List.set_cons_succ, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
    rw [list_set_eq_take_cons_drop xs i v (by simpa using hi)]

theorem incList_set_split {xs : List RVal} {i : Nat} (hi : i < xs.length)
    (H : Heap false) (v : RVal) :
    incList H (xs.set i v) =
      (incList H (xs.take i ++ xs.drop (i + 1))).bind (fun H₁ => IxCC.Own.Rc.inc H₁ v 1) := by
  rw [list_set_eq_take_cons_drop xs i v hi, incList_insert_comm]

theorem inc_dropAll_cancel {H H₁ : Heap false} {v : RVal}
    (hinc : IxCC.Own.Rc.inc H v 1 = some H₁) :
    dropAll H₁ [v] = some H := by
  cases v with
  | lit _ | ctor0 _ | erased =>
    simp only [IxCC.Own.Rc.inc, changeCount, Option.some.injEq] at hinc
    subst hinc
    rw [dropAll_cons_step (H₁ := H) (ps₁ := []) rfl, dropAll_nil]
  | loc l =>
    cases hc : H.cell? l with
    | none => simp [IxCC.Own.Rc.inc, changeCount, hc] at hinc
    | some c =>
      cases c with
      | dead => simp [IxCC.Own.Rc.inc, changeCount, hc] at hinc
      | live rc m b =>
        cases m with
        | static =>
          simp only [IxCC.Own.Rc.inc, changeCount, hc, Option.some.injEq] at hinc
          subst hinc
          have hstep : releaseOne H (.loc l) [] = some (H, []) := by simp [releaseOne, hc]
          rw [dropAll_cons_step hstep, dropAll_nil]
        | dyn =>
          cases rc with
          | zero => simp [IxCC.Own.Rc.inc, changeCount, hc] at hinc
          | succ rc =>
            have hl : l < H.size := (Array.getElem?_eq_some_iff.mp hc).1
            rw [inc_dyn hc (by omega) 1, Option.some.injEq] at hinc
            subst hinc
            have hc₁ : (setCell H l (.live (rc + 2) .dyn b)).cell? l =
                some (.live (rc + 2) .dyn b) := by
              rw [setCell_cell H l _ hl l]; simp
            have hstep : releaseOne (setCell H l (.live (rc + 2) .dyn b)) (.loc l) [] =
                some (setCell (setCell H l (.live (rc + 2) .dyn b)) l (.live (rc + 1) .dyn b), []) := by
              simp [releaseOne, hc₁]
            rw [dropAll_cons_step hstep, dropAll_nil, setCell_setCell_same, setCell_self hc]

theorem inc_dropAll_shared_cancel {H H₁ : Heap false} {l rc : Nat} {b : Body} {v : RVal}
    (hc : H.cell? l = some (.live (rc + 2) .dyn b))
    (hinc : IxCC.Own.Rc.inc H v 1 = some H₁) :
    dropAll H₁ [.loc l, v] = some (setCell H l (.live (rc + 1) .dyn b)) ∧
      dropAll H [.loc l] = some (setCell H l (.live (rc + 1) .dyn b)) := by
  have hl : l < H.size := (Array.getElem?_eq_some_iff.mp hc).1
  have hdropH : dropAll H [.loc l] = some (setCell H l (.live (rc + 1) .dyn b)) := by
    have hstep : releaseOne H (.loc l) [] = some (setCell H l (.live (rc + 1) .dyn b), []) := by
      simp [releaseOne, hc]
    rw [dropAll_cons_step hstep, dropAll_nil]
  refine ⟨?_, hdropH⟩
  by_cases hv : v = .loc l
  · subst hv
    rw [inc_dyn hc (by omega) 1, Option.some.injEq] at hinc
    subst hinc
    have hc₁ : (setCell H l (.live (rc + 3) .dyn b)).cell? l = some (.live (rc + 3) .dyn b) := by
      rw [setCell_cell H l _ hl l]; simp
    have hstep₁ : releaseOne (setCell H l (.live (rc + 3) .dyn b)) (.loc l) [.loc l] =
        some (setCell (setCell H l (.live (rc + 3) .dyn b)) l (.live (rc + 2) .dyn b), [.loc l]) := by
      simp [releaseOne, hc₁]
    rw [dropAll_cons_step hstep₁, setCell_setCell_same]
    have hc₂ : (setCell H l (.live (rc + 2) .dyn b)).cell? l = some (.live (rc + 2) .dyn b) := by
      rw [setCell_cell H l _ hl l]; simp
    have hstep₂ : releaseOne (setCell H l (.live (rc + 2) .dyn b)) (.loc l) [] =
        some (setCell (setCell H l (.live (rc + 2) .dyn b)) l (.live (rc + 1) .dyn b), []) := by
      simp [releaseOne, hc₂]
    rw [dropAll_cons_step hstep₂, dropAll_nil, setCell_setCell_same]
  · have hc₁ : H₁.cell? l = some (.live (rc + 2) .dyn b) := by
      cases v with
      | lit _ | ctor0 _ | erased =>
        simp only [IxCC.Own.Rc.inc, changeCount, Option.some.injEq] at hinc
        subst hinc; exact hc
      | loc k =>
        have hkl : l ≠ k := fun h => hv (by rw [h])
        rw [inc_cell_ne hkl hinc]; exact hc
    have hstep₁ : releaseOne H₁ (.loc l) [v] =
        some (setCell H₁ l (.live (rc + 1) .dyn b), [v]) := by
      simp [releaseOne, hc₁]
    rw [dropAll_cons_step hstep₁]
    have hincDec : IxCC.Own.Rc.inc (setCell H l (.live (rc + 1) .dyn b)) v 1 =
        some (setCell H₁ l (.live (rc + 1) .dyn b)) := by
      cases v with
      | lit _ | ctor0 _ | erased =>
        simp only [IxCC.Own.Rc.inc, changeCount, Option.some.injEq] at hinc ⊢
        subst hinc; rfl
      | loc k =>
        have hkl : k ≠ l := fun h => hv (by rw [h])
        cases hck : H.cell? k with
        | none => simp [IxCC.Own.Rc.inc, changeCount, hck] at hinc
        | some ck =>
          cases ck with
          | dead => simp [IxCC.Own.Rc.inc, changeCount, hck] at hinc
          | live rck mk bk =>
            have hck' : (setCell H l (.live (rc + 1) .dyn b)).cell? k =
                some (.live rck mk bk) := by
              rw [setCell_cell H l _ hl k, ite_eq_right (Ne.symm hkl)]; exact hck
            cases mk with
            | static =>
              simp only [IxCC.Own.Rc.inc, changeCount, hck, Option.some.injEq] at hinc
              subst hinc; simp [IxCC.Own.Rc.inc, changeCount, hck']
            | dyn =>
              by_cases hz : rck = 0
              · simp [IxCC.Own.Rc.inc, changeCount, hck, hz] at hinc
              · rw [inc_dyn hck (by omega) 1, Option.some.injEq] at hinc
                subst hinc
                rw [inc_dyn hck' (by omega) 1, setCell_setCell_comm H (Ne.symm hkl)]
    exact inc_dropAll_cancel hincDec

theorem rcInc_replicate_dropAll_equiv {H H₁ : Heap false} {v : RVal} {n : Nat}
    (hn : 1 ≤ n) (hinc : IxCC.Own.Rc.inc H v (n - 1) = some H₁) :
    ∃ H₂, incList H (List.replicate n v) = some H₂ ∧ dropAll H₂ [v] = some H₁ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hinc
  rw [incList_replicate_succ, ← inc_add, hinc, Option.bind_some]
  have hinc1 : ∃ H₂, IxCC.Own.Rc.inc H₁ v 1 = some H₂ := by
    cases v with
    | lit _ | ctor0 _ | erased => exact ⟨H₁, rfl⟩
    | loc l =>
      cases hc : H.cell? l with
      | none => simp [IxCC.Own.Rc.inc, changeCount, hc] at hinc
      | some c =>
        cases c with
        | dead => simp [IxCC.Own.Rc.inc, changeCount, hc] at hinc
        | live rc m b =>
          cases m with
          | static =>
            simp only [IxCC.Own.Rc.inc, changeCount, hc, Option.some.injEq] at hinc
            subst hinc; exact ⟨H, by simp [IxCC.Own.Rc.inc, changeCount, hc]⟩
          | dyn =>
            by_cases hz : rc = 0
            · simp [IxCC.Own.Rc.inc, changeCount, hc, hz] at hinc
            · have hl : l < H.size := (Array.getElem?_eq_some_iff.mp hc).1
              rw [inc_dyn hc (by omega) k, Option.some.injEq] at hinc
              subst hinc
              have hc₁ : (setCell H l (.live (rc + k) .dyn b)).cell? l =
                  some (.live (rc + k) .dyn b) := by
                rw [setCell_cell H l _ hl l]; simp
              exact ⟨_, inc_dyn hc₁ (by omega) 1⟩
  obtain ⟨H₂, hH₂⟩ := hinc1
  exact ⟨H₂, hH₂, inc_dropAll_cancel hH₂⟩

theorem rcInc_replicate_equiv {H H₁ : Heap false} {v : RVal} {n : Nat}
    (hn : 1 ≤ n) (hinc : IxCC.Own.Rc.inc H v (n - 1) = some H₁) :
    placeCopy H .replicate [.lit (.nat n), v] (List.replicate n v) =
      .ok (H₁.alloc .rc (arrBody (List.replicate n v))) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hinc
  obtain ⟨H₂, hincL, _⟩ := rcInc_replicate_dropAll_equiv (n := k + 1) (by omega) hinc
  have hinc1 : IxCC.Own.Rc.inc H₁ v 1 = some H₂ := by
    rw [incList_replicate_succ, ← inc_add, hinc, Option.bind_some] at hincL
    exact hincL
  have ⟨hincAlloc, hrEq⟩ := inc_alloc_comm (arrBody (List.replicate (k + 1) v)) hinc1
  have hdrop := inc_dropAll_cancel hincAlloc
  unfold placeCopy
  rw [hincL]
  change IxCC.Sem.Result.ofOption
      ((dropAll (H₂.alloc .rc (arrBody (List.replicate (k + 1) v))).2 [v]).map
        ((H₂.alloc .rc (arrBody (List.replicate (k + 1) v))).1, ·)) = _
  rw [hdrop, hrEq]
  rfl

theorem rcInc_replicate_one_equiv {H : Heap false} {v : RVal} (hdup : CanDup H v) :
    placeCopy H .replicate [.lit (.nat 1), v] [v] = .ok (H.alloc .rc (arrBody [v])) :=
  rcInc_replicate_equiv (n := 1) (Nat.le_refl 1) (inc_zero_of_canDup hdup)

theorem placeCopy_set_cancel {H H₁' : Heap false} {l rc idx : Nat} {b : Body} {v : RVal}
    (hc : H.cell? l = some (.live (rc + 2) .dyn b))
    (hidx : idx < b.fields.length)
    (hinc : incList H (b.fields.take idx ++ b.fields.drop (idx + 1)) = some H₁')
    (hdup : CanDup H v) :
    ∃ H₃,
      dropAll (H₁'.alloc .rc (arrBody (b.fields.set idx v))).2 [.loc l] = some H₃ ∧
      placeCopy H .set [.loc l, .lit (.nat idx), v] (b.fields.set idx v) =
        .ok ((H₁'.alloc .rc (arrBody (b.fields.set idx v))).1, H₃) := by
  obtain ⟨_, hcb, hdyn⟩ := incList_preserves_cell_body hinc
  obtain ⟨rc₁, hrcLe, hc₁⟩ := hcb l (rc + 2) b hc
  obtain ⟨rc₁', rfl⟩ : ∃ r, rc₁ = r + 2 := ⟨rc₁ - 2, by omega⟩
  have hdup₁ : CanDup H₁' v := by
    cases v with
    | loc k => simp only [CanDup] at hdup ⊢; have := hdyn k; omega
    | lit _ | ctor0 _ | erased => trivial
  have hinc1 : ∃ H₁, IxCC.Own.Rc.inc H₁' v 1 = some H₁ := by
    cases v with
    | lit _ | ctor0 _ | erased => exact ⟨H₁', rfl⟩
    | loc k =>
      simp only [CanDup] at hdup₁
      cases hck : H₁'.cell? k with
      | none => simp [dynCount, hck] at hdup₁
      | some ck =>
        cases ck with
        | dead => simp [dynCount, hck] at hdup₁
        | live rck mk bk =>
          cases mk with
          | static => simp [dynCount, hck] at hdup₁
          | dyn => exact ⟨_, inc_dyn hck (by simpa [dynCount, hck] using hdup₁) 1⟩
  obtain ⟨H₁, hH₁⟩ := hinc1
  have hincFull : incList H (b.fields.set idx v) = some H₁ := by
    rw [incList_set_split hidx H v, hinc, Option.bind_some]; exact hH₁
  have ⟨hincAlloc, hrEq⟩ := inc_alloc_comm (arrBody (b.fields.set idx v)) hH₁
  have hl₁ : l < H₁'.size := (Array.getElem?_eq_some_iff.mp hc₁).1
  have hcAlloc : (H₁'.alloc .rc (arrBody (b.fields.set idx v))).2.cell? l =
      some (.live (rc₁' + 2) .dyn b) := by
    simp only [Heap.alloc, Heap.cell?, Array.getElem?_push]
    have hne : l ≠ H₁'.cells.size := Nat.ne_of_lt hl₁
    rw [ite_eq_right hne]; exact hc₁
  obtain ⟨hdropBoth, hdropOne⟩ := inc_dropAll_shared_cancel hcAlloc hincAlloc
  refine ⟨setCell (H₁'.alloc .rc (arrBody (b.fields.set idx v))).2 l (.live (rc₁' + 1) .dyn b),
    hdropOne, ?_⟩
  unfold placeCopy
  rw [hincFull]
  change IxCC.Sem.Result.ofOption
      ((dropAll (H₁.alloc .rc (arrBody (b.fields.set idx v))).2 [.loc l, v]).map
        ((H₁.alloc .rc (arrBody (b.fields.set idx v))).1, ·)) = _
  rw [hdropBoth, hrEq]
  rfl

theorem placeCopy_push_cancel {H H₁' : Heap false} {l rc : Nat} {b : Body} {v : RVal}
    (hc : H.cell? l = some (.live (rc + 2) .dyn b))
    (hinc : incList H b.fields = some H₁')
    (hdup : CanDup H v) :
    ∃ H₃,
      dropAll (H₁'.alloc .rc (arrBody (b.fields ++ [v]))).2 [.loc l] = some H₃ ∧
      placeCopy H .push [.loc l, v] (b.fields ++ [v]) =
        .ok ((H₁'.alloc .rc (arrBody (b.fields ++ [v]))).1, H₃) := by
  obtain ⟨_, hcb, hdyn⟩ := incList_preserves_cell_body hinc
  obtain ⟨rc₁, hrcLe, hc₁⟩ := hcb l (rc + 2) b hc
  obtain ⟨rc₁', rfl⟩ : ∃ r, rc₁ = r + 2 := ⟨rc₁ - 2, by omega⟩
  have hdup₁ : CanDup H₁' v := by
    cases v with
    | loc k => simp only [CanDup] at hdup ⊢; have := hdyn k; omega
    | lit _ | ctor0 _ | erased => trivial
  have hinc1 : ∃ H₁, IxCC.Own.Rc.inc H₁' v 1 = some H₁ := by
    cases v with
    | lit _ | ctor0 _ | erased => exact ⟨H₁', rfl⟩
    | loc k =>
      simp only [CanDup] at hdup₁
      cases hck : H₁'.cell? k with
      | none => simp [dynCount, hck] at hdup₁
      | some ck =>
        cases ck with
        | dead => simp [dynCount, hck] at hdup₁
        | live rck mk bk =>
          cases mk with
          | static => simp [dynCount, hck] at hdup₁
          | dyn => exact ⟨_, inc_dyn hck (by simpa [dynCount, hck] using hdup₁) 1⟩
  obtain ⟨H₁, hH₁⟩ := hinc1
  have hincFull : incList H (b.fields ++ [v]) = some H₁ := by
    rw [incList_append, hinc, Option.bind_some, incList_singleton]; exact hH₁
  have ⟨hincAlloc, hrEq⟩ := inc_alloc_comm (arrBody (b.fields ++ [v])) hH₁
  have hl₁ : l < H₁'.size := (Array.getElem?_eq_some_iff.mp hc₁).1
  have hcAlloc : (H₁'.alloc .rc (arrBody (b.fields ++ [v]))).2.cell? l =
      some (.live (rc₁' + 2) .dyn b) := by
    simp only [Heap.alloc, Heap.cell?, Array.getElem?_push]
    have hne : l ≠ H₁'.cells.size := Nat.ne_of_lt hl₁
    rw [ite_eq_right hne]; exact hc₁
  obtain ⟨hdropBoth, hdropOne⟩ := inc_dropAll_shared_cancel hcAlloc hincAlloc
  refine ⟨setCell (H₁'.alloc .rc (arrBody (b.fields ++ [v]))).2 l (.live (rc₁' + 1) .dyn b),
    hdropOne, ?_⟩
  unfold placeCopy
  rw [hincFull]
  change IxCC.Sem.Result.ofOption
      ((dropAll (H₁.alloc .rc (arrBody (b.fields ++ [v]))).2 [.loc l, v]).map
        ((H₁.alloc .rc (arrBody (b.fields ++ [v]))).1, ·)) = _
  rw [hdropBoth, hrEq]
  rfl

theorem placeCopy_push_empty_cancel {H : Heap false} {c : IxCC.Fir.CtorInfo} {v : RVal}
    (hdup : CanDup H v) :
    placeCopy H .push [.ctor0 c, v] [v] = .ok (H.alloc .rc (arrBody [v])) := by
  have hinc1 : ∃ H₁, IxCC.Own.Rc.inc H v 1 = some H₁ := by
    cases v with
    | lit _ | ctor0 _ | erased => exact ⟨H, rfl⟩
    | loc k =>
      simp only [CanDup] at hdup
      cases hck : H.cell? k with
      | none => simp [dynCount, hck] at hdup
      | some ck =>
        cases ck with
        | dead => simp [dynCount, hck] at hdup
        | live rck mk bk =>
          cases mk with
          | static => simp [dynCount, hck] at hdup
          | dyn => exact ⟨_, inc_dyn hck (by simpa [dynCount, hck] using hdup) 1⟩
  obtain ⟨H₁, hH₁⟩ := hinc1
  have hincL : incList H [v] = some H₁ := by rw [incList_singleton]; exact hH₁
  have ⟨hincAlloc, hrEq⟩ := inc_alloc_comm (arrBody [v]) hH₁
  have hdropV := inc_dropAll_cancel hincAlloc
  have hdropBoth : dropAll (H₁.alloc .rc (arrBody [v])).2 [.ctor0 c, v] =
      some (H.alloc .rc (arrBody [v])).2 := by
    have hstep : releaseOne (H₁.alloc .rc (arrBody [v])).2 (.ctor0 c) [v] =
        some ((H₁.alloc .rc (arrBody [v])).2, [v]) := rfl
    rw [dropAll_cons_step hstep, hdropV]
  unfold placeCopy
  rw [hincL]
  change IxCC.Sem.Result.ofOption
      ((dropAll (H₁.alloc .rc (arrBody [v])).2 [.ctor0 c, v]).map
        ((H₁.alloc .rc (arrBody [v])).1, ·)) = _
  rw [hdropBoth, hrEq]
  rfl

/-! ## 11. Array Placement, Boxed List Allocation & Optimized CoW Backward Bridges -/

private theorem forall₂_append_list {α β : Type} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h₁ : List.Forall₂ R xs₁ ys₁) (h₂ : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hab _ ih => exact .cons hab ih

private theorem forall₂_reverse {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) : List.Forall₂ R xs.reverse ys.reverse := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih =>
    simp only [List.reverse_cons]
    exact forall₂_append_list ih (.cons hab .nil)

private theorem forall₂_replicate {α β : Type} {R : α → β → Prop} {x : α} {y : β}
    (h : R x y) : ∀ n : Nat, List.Forall₂ R (List.replicate n x) (List.replicate n y)
  | 0 => .nil
  | n + 1 => .cons h (forall₂_replicate h n)

private theorem forall₂_take {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) : ∀ n : Nat, List.Forall₂ R (xs.take n) (ys.take n) := by
  induction h with
  | nil => intro _; simp
  | cons hab _ ih =>
    intro n
    cases n with
    | zero => exact .nil
    | succ n => exact .cons hab (ih n)

private theorem forall₂_drop {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) : ∀ n : Nat, List.Forall₂ R (xs.drop n) (ys.drop n) := by
  induction h with
  | nil => intro _; simp
  | cons hab hrest ih =>
    intro n
    cases n with
    | zero => exact .cons hab hrest
    | succ n => exact ih n

private theorem forall₂_set {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {a : α} {b : β} (hab : R a b) :
    ∀ i : Nat, List.Forall₂ R (xs.set i a) (ys.set i b) := by
  induction h with
  | nil => intro _; exact .nil
  | cons hxy hrest ih =>
    intro i
    cases i with
    | zero => exact .cons hab hrest
    | succ i => exact .cons hxy (ih i)

/-- Simulation of `Own.Plain.placeInPlace` by 1-bit `PhysState.placeInPlace`:
reuses the unique array cell in place at address `a` with ZERO allocations and ZERO decrements. -/
theorem simHeap_placeInPlace {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)} {ext : Nat → Nat}
    {l a : Nat} {b : Body} {others us removed : List RVal} {pus : List PhysVal}
    (hsim : SimHeap H st φ ψ)
    (hc : H.cell? l = some (.live 1 .dyn b))
    (hφl : φ l = some a)
    (hb : Balance H ext (.loc l :: others))
    (hmass : ∀ k, refsIn k (b.fields ++ others) = refsIn k (us ++ removed))
    (hus : List.Forall₂ (ValRel φ) us pus) :
    ∃ H' φ' ψ',
      placeInPlace H us l removed = .ok (.loc H.size, H') ∧
      SimHeap H' (st.placeInPlace a pus) φ' ψ' ∧
      ValRel φ' (.loc H.size) (.ptr a) ∧
      Balance H' ext [.loc H.size] ∧
      (st.placeInPlace a pus).cells.length = st.cells.length ∧
      H'.cell? H.size = some (.live 1 .dyn (arrBody us)) ∧
      (∀ k x, k < H.size → φ' k = some x → φ k = some x) ∧
      (∀ k opt, ψ' k = some opt → ψ k = some opt) ∧
      ReachablePreserved H H' ext ∧
      (∀ k, ReachableFrom H ext (.loc k) → φ' k = φ k) := by
  have hmassB : ∀ k, refsIn k (b.fields ++ others) = refsIn k ((arrBody us).fields ++ removed) :=
    hmass
  obtain ⟨hnoL_us, _, _, _⟩ := reuse_mass_avoid hc hb hmassB
  let φ₁ := Function.update (Function.update φ l none) H.size (some a)
  obtain ⟨H₁, hreuse, hsim₁, hlen₁⟩ :=
    simHeap_reuseInPlace_of_old hsim hc hb hφl (bodyRel_arrBody hus) (refsIn_eq_zero hnoL_us)
  have hH₁Eq : H₁ = reusedHeap H l (arrBody us) := (reuseCell_of_some hc hreuse).2
  obtain ⟨H₁', hreuse', hb₁⟩ := reuseCell_balance hc hb hmassB
  rw [hreuse] at hreuse'
  simp only [Option.some.injEq, Prod.mk.injEq] at hreuse'
  obtain ⟨_, rfl⟩ := hreuse'
  have hbRem : Balance H₁ (fun k => ext k + refsIn k [.loc H.size]) removed := by
    intro k; have h1 := hb₁ k; simp only [refsIn] at h1 ⊢; omega
  obtain ⟨H₂, φ₂, ψ₂, hdrop, hsim₂, hb₂ext, hsub₂, hsubS₂, hlive₂, hreach₂, _⟩ :=
    simHeap_dropAll H₁ removed hsim₁ hbRem
  have hcellH₁ : H₁.cell? H.size = some (.live 1 .dyn (arrBody us)) := by
    rw [hH₁Eq]; exact reusedHeap_new H l (arrBody us)
  have hcellH₂ : H₂.cell? H.size = some (.live 1 .dyn (arrBody us)) :=
    dropAll_preserves_unique_external H₁ removed hbRem hcellH₁ (by simp [refsIn]) hdrop
  have hvalRes : ValRel φ₂ (.loc H.size) (.ptr a) := by
    have hEq := (hlive₂ H.size 1 (arrBody us) hcellH₂).1
    simpa [ValRel, φ₁, Function.update_self] using hEq
  have hb₂ : Balance H₂ ext [.loc H.size] := balance_merge_pending hb₂ext
  have hsubLt : ∀ k x, k < H.size → φ₂ k = some x → φ k = some x := by
    intro k x hlt hkx
    have h1 := hsub₂ k x hkx
    rw [Function.update_of_ne (Nat.ne_of_lt hlt)] at h1
    by_cases hkl : k = l
    · subst hkl; rw [Function.update_self] at h1; cases h1
    · rwa [Function.update_of_ne hkl] at h1
  have hreach : ReachablePreserved H H₂ ext :=
    (ReachablePreserved.reuseCell hc hb hreuse).trans (hreach₂.mono_ext (fun k => by omega))
  have haddr := reachable_addr_preserved hsim hsim₂ hb hsubLt (fun k opt _ h => hsubS₂ k opt h) hreach
  exact ⟨H₂, φ₂, ψ₂, by simp [placeInPlace, hreuse, hdrop, IxCC.Sem.Result.ofOption],
    hsim₂, hvalRes, hb₂, hlen₁, hcellH₂, hsubLt, hsubS₂, hreach, haddr⟩

/-- Backward wrapper for `simHeap_placeInPlace`. -/
theorem simHeap_placeInPlace_backward {H : Heap false} {st st' : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)} {ext : Nat → Nat}
    {l a : Nat} {b : Body} {others us removed : List RVal} {pus : List PhysVal}
    (hsim : SimHeap H st φ ψ)
    (hc : H.cell? l = some (.live 1 .dyn b))
    (hφl : φ l = some a)
    (hb : Balance H ext (.loc l :: others))
    (hmass : ∀ k, refsIn k (b.fields ++ others) = refsIn k (us ++ removed))
    (hus : List.Forall₂ (ValRel φ) us pus)
    (hphys : st.placeInPlace a pus = st') :
    ∃ H' φ' ψ',
      placeInPlace H us l removed = .ok (.loc H.size, H') ∧
      SimHeap H' st' φ' ψ' ∧
      ValRel φ' (.loc H.size) (.ptr a) ∧
      Balance H' ext [.loc H.size] ∧
      st'.cells.length = st.cells.length ∧
      H'.cell? H.size = some (.live 1 .dyn (arrBody us)) ∧
      (∀ k x, k < H.size → φ' k = some x → φ k = some x) ∧
      (∀ k opt, ψ' k = some opt → ψ k = some opt) ∧
      ReachablePreserved H H' ext ∧
      (∀ k, ReachableFrom H ext (.loc k) → φ' k = φ k) := by
  subst hphys
  exact simHeap_placeInPlace hsim hc hφl hb hmass hus

/-- False-sharing bridge: logical `placeInPlace H us l removed` (when `rc = 1`) simulated by
physical copy allocation `(st.markSharedList pmark).allocCell (physArrBody pus)` (e.g., when
`sh = true` triggers CoW instead of in-place update). -/
theorem simHeap_placeInPlace_via_alloc {H : Heap false} {st st₂ : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)} {ext : Nat → Nat}
    {l a aNew : Nat} {b : Body} {others us removed : List RVal} {pmark pus : List PhysVal}
    (hsim : SimHeap H st φ ψ)
    (hc : H.cell? l = some (.live 1 .dyn b))
    (hφl : φ l = some a)
    (hb : Balance H ext (.loc l :: others))
    (hmass : ∀ k, refsIn k (b.fields ++ others) = refsIn k (us ++ removed))
    (hus : List.Forall₂ (ValRel φ) us pus)
    (halloc : (st.markSharedList pmark).allocCell (physArrBody pus) = (aNew, st₂)) :
    ∃ H' φ' ψ',
      placeInPlace H us l removed = .ok (.loc H.size, H') ∧
      SimHeap H' st₂ φ' ψ' ∧
      ValRel φ' (.loc H.size) (.ptr aNew) ∧
      Balance H' ext [.loc H.size] ∧
      st₂.cells.length = st.cells.length + 1 ∧
      H'.cell? H.size = some (.live 1 .dyn (arrBody us)) ∧
      (∀ k x, k < H.size → φ' k = some x → φ k = some x) ∧
      (∀ k opt, ψ' k = some opt → ψ k = some opt) ∧
      ReachablePreserved H H' ext ∧
      (∀ k, ReachableFrom H ext (.loc k) → φ' k = φ k) := by
  have hmassB : ∀ k, refsIn k (b.fields ++ others) = refsIn k ((arrBody us).fields ++ removed) :=
    hmass
  obtain ⟨hnoL_us, _, _, _⟩ := reuse_mass_avoid hc hb hmassB
  let st₁ := st.markSharedList pmark
  have hsim₀ : SimHeap H st₁ φ ψ := simHeap_markSharedList_mono hsim pmark
  obtain ⟨H₁, hreuse, hsim₁, hlen₁⟩ :=
    simHeap_reuseAlloc_of_old hsim₀ hc hb hφl (bodyRel_arrBody hus) (refsIn_eq_zero hnoL_us) halloc
  have hH₁Eq : H₁ = reusedHeap H l (arrBody us) := (reuseCell_of_some hc hreuse).2
  obtain ⟨H₁', hreuse', hb₁⟩ := reuseCell_balance hc hb hmassB
  rw [hreuse] at hreuse'
  simp only [Option.some.injEq, Prod.mk.injEq] at hreuse'
  obtain ⟨_, rfl⟩ := hreuse'
  have hbRem : Balance H₁ (fun k => ext k + refsIn k [.loc H.size]) removed := by
    intro k; have h1 := hb₁ k; simp only [refsIn] at h1 ⊢; omega
  obtain ⟨H₂, φ₂, ψ₂, hdrop, hsim₂, hb₂ext, hsub₂, hsubS₂, hlive₂, hreach₂, _⟩ :=
    simHeap_dropAll H₁ removed hsim₁ hbRem
  have hcellH₁ : H₁.cell? H.size = some (.live 1 .dyn (arrBody us)) := by
    rw [hH₁Eq]; exact reusedHeap_new H l (arrBody us)
  have hcellH₂ : H₂.cell? H.size = some (.live 1 .dyn (arrBody us)) :=
    dropAll_preserves_unique_external H₁ removed hbRem hcellH₁ (by simp [refsIn]) hdrop
  have hvalRes : ValRel φ₂ (.loc H.size) (.ptr aNew) := by
    have hEq := (hlive₂ H.size 1 (arrBody us) hcellH₂).1
    simpa [ValRel, Function.update_self] using hEq
  have hb₂ : Balance H₂ ext [.loc H.size] := balance_merge_pending hb₂ext
  have hsubLt : ∀ k x, k < H.size → φ₂ k = some x → φ k = some x := by
    intro k x hlt hkx
    have h1 := hsub₂ k x hkx
    rw [Function.update_of_ne (Nat.ne_of_lt hlt)] at h1
    by_cases hkl : k = l
    · subst hkl; rw [Function.update_self] at h1; cases h1
    · rwa [Function.update_of_ne hkl] at h1
  have hreach : ReachablePreserved H H₂ ext :=
    (ReachablePreserved.reuseCell hc hb hreuse).trans (hreach₂.mono_ext (fun k => by omega))
  have haddr := reachable_addr_preserved hsim hsim₂ hb hsubLt (fun k opt _ h => hsubS₂ k opt h) hreach
  exact ⟨H₂, φ₂, ψ₂, by simp [placeInPlace, hreuse, hdrop, IxCC.Sem.Result.ofOption],
    hsim₂, hvalRes, hb₂, by rw [hlen₁, st.markSharedList_length], hcellH₂,
    hsubLt, hsubS₂, hreach, haddr⟩

/-- Simulation of `Own.Plain.placeCopy` by 1-bit `PhysState.placeCopy`:
marks elements shared, allocates a fresh unique array cell, and drops consumed arguments logically
with zero physical decrements. -/
theorem simHeap_placeCopy {H : Heap false} {st st' : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)} {ext : Nat → Nat}
    {op : IxCC.Src.ArrOp} {vs us : List RVal} {pus : List PhysVal} {a : Nat}
    (hsim : SimHeap H st φ ψ)
    (hb : Balance H ext (consumedVals (arrSig op).args vs))
    (hdup : ∀ u ∈ us, CanDup H u)
    (hus : List.Forall₂ (ValRel φ) us pus)
    (hphys : st.placeCopy pus = (a, st')) :
    ∃ H' φ' ψ',
      placeCopy H op vs us = .ok (.loc H.size, H') ∧
      SimHeap H' st' φ' ψ' ∧
      ValRel φ' (.loc H.size) (.ptr a) ∧
      Balance H' ext [.loc H.size] ∧
      st'.cells.length = st.cells.length + 1 ∧
      H'.cell? H.size = some (.live 1 .dyn (arrBody us)) ∧
      (∀ k x, k < H.size → φ' k = some x → φ k = some x) ∧
      (∀ k opt, ψ' k = some opt → ψ k = some opt) ∧
      ReachablePreserved H H' ext ∧
      (∀ k, ReachableFrom H ext (.loc k) → φ' k = φ k) := by
  let consumed := consumedVals (arrSig op).args vs
  obtain ⟨H₁, hincL, hb₁⟩ := incList_balance hb hdup
  obtain ⟨hsim₁, hlen₁⟩ := simHeap_incList hsim hus hincL
  have hsz₁ : H₁.size = H.size := (incList_preserves_cell_body hincL).1
  obtain ⟨hsim₂, hvalAlloc, _, hlen₂⟩ := simHeap_alloc hsim₁ (bodyRel_arrBody hus) hphys
  let H₂ := (H₁.alloc .rc (arrBody us)).2
  let φ₂ := Function.update φ H₁.size (some a)
  have hbUs : Balance H₁ (fun k => ext k + refsIn k consumed) us := balance_split_pending hb₁
  have hbAlloc : Balance H₂ (fun k => ext k + refsIn k consumed) [.loc H₁.size] :=
    balance_alloc hbUs
  have hbCons : Balance H₂ (fun k => ext k + refsIn k [.loc H₁.size]) consumed := by
    intro k; have h := hbAlloc k; simp only [refsIn] at h ⊢; omega
  obtain ⟨H₃, φ₃, ψ₃, hdrop, hsim₃, hb₃ext, hsub₃, hsubS₃, hlive₃, hreach₃, _⟩ :=
    simHeap_dropAll H₂ consumed hsim₂ hbCons
  have hcellH₂ : H₂.cell? H₁.size = some (.live 1 .dyn (arrBody us)) := by
    simp [H₂, Heap.alloc, Heap.cell?, Heap.size, AllocPol.mode]
  have hcellH₃ : H₃.cell? H₁.size = some (.live 1 .dyn (arrBody us)) :=
    dropAll_preserves_unique_external H₂ consumed hbCons hcellH₂ (by simp [refsIn]) hdrop
  have hvalRes : ValRel φ₃ (.loc H₁.size) (.ptr a) := by
    have hEq := (hlive₃ H₁.size 1 (arrBody us) hcellH₃).1
    simpa [ValRel, φ₂, Function.update_self] using hEq
  have hb₃ : Balance H₃ ext [.loc H₁.size] := balance_merge_pending hb₃ext
  have hsubLt : ∀ k x, k < H.size → φ₃ k = some x → φ k = some x := by
    intro k x hlt hkx
    have h1 := hsub₃ k x hkx
    rwa [Function.update_of_ne (by omega : k ≠ H₁.size)] at h1
  have hreach : ReachablePreserved H H₃ ext :=
    (reachablePreserved_incList hincL).trans
      ((ReachablePreserved.alloc H₁ ext (arrBody us)).trans
        (hreach₃.mono_ext (fun k => by omega)))
  have haddr := reachable_addr_preserved hsim hsim₃ hb hsubLt (fun k opt _ h => hsubS₃ k opt h) hreach
  have hplace : placeCopy H op vs us = .ok (.loc H.size, H₃) := by
    unfold placeCopy
    simp only [hincL]
    change IxCC.Sem.Result.ofOption ((dropAll H₂ consumed).map (RVal.loc H₁.size, ·)) = _
    rw [hdrop, hsz₁]; rfl
  exact ⟨H₃, φ₃, ψ₃, hplace, hsim₃, hsz₁ ▸ hvalRes, hsz₁ ▸ hb₃, by rw [hlen₂, hlen₁],
    hsz₁ ▸ hcellH₃, hsubLt, hsubS₃, hreach, haddr⟩

/-- Backward wrapper for `simHeap_placeCopy`. -/
theorem simHeap_placeCopy_backward {H : Heap false} {st st' : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)} {ext : Nat → Nat}
    {op : IxCC.Src.ArrOp} {vs us : List RVal} {pus : List PhysVal} {a : Nat}
    (hsim : SimHeap H st φ ψ)
    (hb : Balance H ext (consumedVals (arrSig op).args vs))
    (hdup : ∀ u ∈ us, CanDup H u)
    (hus : List.Forall₂ (ValRel φ) us pus)
    (hphys : st.placeCopy pus = (a, st')) :
    ∃ H' φ' ψ',
      placeCopy H op vs us = .ok (.loc H.size, H') ∧
      SimHeap H' st' φ' ψ' ∧
      ValRel φ' (.loc H.size) (.ptr a) ∧
      Balance H' ext [.loc H.size] ∧
      st'.cells.length = st.cells.length + 1 ∧
      H'.cell? H.size = some (.live 1 .dyn (arrBody us)) ∧
      (∀ k x, k < H.size → φ' k = some x → φ k = some x) ∧
      (∀ k opt, ψ' k = some opt → ψ k = some opt) ∧
      ReachablePreserved H H' ext ∧
      (∀ k, ReachableFrom H ext (.loc k) → φ' k = φ k) :=
  simHeap_placeCopy hsim hb hdup hus hphys

/-- Simulation of `Own.Plain.placeArr H op vs []` by 1-bit `PhysState.placeEmpty` (`st' = st`). -/
theorem simHeap_placeEmpty {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)} {ext : Nat → Nat}
    {op : IxCC.Src.ArrOp} {vs : List RVal}
    (hsim : SimHeap H st φ ψ)
    (hb : Balance H ext (consumedVals (arrSig op).args vs)) :
    ∃ H' φ' ψ',
      placeArr H op vs [] = .ok (.ctor0 (IxCC.Fir.arrInfo 0), H') ∧
      SimHeap H' st φ' ψ' ∧
      ValRel φ' (.ctor0 (IxCC.Fir.arrInfo 0)) (.imm (.ctor0 (IxCC.Fir.arrInfo 0))) ∧
      Balance H' ext [.ctor0 (IxCC.Fir.arrInfo 0)] ∧
      (∀ k x, φ' k = some x → φ k = some x) ∧
      (∀ k opt, ψ' k = some opt → ψ k = some opt) ∧
      ReachablePreserved H H' ext ∧
      (∀ k, ReachableFrom H ext (.loc k) → φ' k = φ k) := by
  obtain ⟨H', φ', ψ', hdrop, hsim', hb', hsub, hsubS, _, hreach, haddr⟩ :=
    simHeap_dropAll H (consumedVals (arrSig op).args vs) hsim hb
  exact ⟨H', φ', ψ', by simp [placeArr, hdrop, IxCC.Sem.Result.ofOption],
    hsim', rfl, by simpa [Balance, refsIn] using hb', hsub, hsubS, hreach, haddr⟩

/-- Backward wrapper for `simHeap_placeEmpty`. -/
theorem simHeap_placeEmpty_backward {H : Heap false} {st st' : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)} {ext : Nat → Nat}
    {op : IxCC.Src.ArrOp} {vs : List RVal} {prv : PhysVal}
    (hsim : SimHeap H st φ ψ)
    (hb : Balance H ext (consumedVals (arrSig op).args vs))
    (hphys : st.placeEmpty = (prv, st')) :
    ∃ H' φ' ψ',
      prv = .imm (.ctor0 (IxCC.Fir.arrInfo 0)) ∧
      st' = st ∧
      placeArr H op vs [] = .ok (.ctor0 (IxCC.Fir.arrInfo 0), H') ∧
      SimHeap H' st' φ' ψ' ∧
      ValRel φ' (.ctor0 (IxCC.Fir.arrInfo 0)) (.imm (.ctor0 (IxCC.Fir.arrInfo 0))) ∧
      Balance H' ext [.ctor0 (IxCC.Fir.arrInfo 0)] ∧
      (∀ k x, φ' k = some x → φ k = some x) ∧
      (∀ k opt, ψ' k = some opt → ψ k = some opt) ∧
      ReachablePreserved H H' ext ∧
      (∀ k, ReachableFrom H ext (.loc k) → φ' k = φ k) := by
  simp only [PhysState.placeEmpty, Prod.mk.injEq] at hphys
  obtain ⟨rfl, rfl⟩ := hphys
  obtain ⟨H', φ', ψ', hplace, hsim', hval', hb', hsub, hsubS, hreach, haddr⟩ :=
    simHeap_placeEmpty hsim hb
  exact ⟨H', φ', ψ', rfl, rfl, hplace, hsim', hval', hb', hsub, hsubS, hreach, haddr⟩

theorem allocListStep_balance (consC : IxCC.Fir.CtorInfo) {H : Heap false}
    {ext : Nat → Nat} {acc : RVal} {xs : List RVal}
    (hb : Balance H ext [acc]) (hdup : ∀ x ∈ xs, CanDup H x) :
    ∃ r H', allocListStep consC H acc xs = some (r, H') ∧ Balance H' ext [r] := by
  induction xs generalizing H acc with
  | nil => exact ⟨acc, H, rfl, hb⟩
  | cons x xs ih =>
    have hx : CanDup H x := hdup x List.mem_cons_self
    obtain ⟨H₁, hi, hb₁, _⟩ := inc_root hb hx
    have hdyn₁ := (inc_preserves_cell_body hi).2.2
    let b : Body := { ctor := consC, fields := [x, acc] }
    have hb₂ : Balance (H₁.alloc .rc b).2 ext [(H₁.alloc .rc b).1] := balance_alloc hb₁
    have hdup₂ : ∀ y ∈ xs, CanDup (H₁.alloc .rc b).2 y := by
      intro y hy
      have hdy := hdup y (List.mem_cons_of_mem _ hy)
      cases y with
      | lit _ | ctor0 _ | erased => trivial
      | loc k =>
        simp only [CanDup] at hdy ⊢
        rw [dynCount_alloc H₁ b k]
        have := hdyn₁ k
        by_cases hks : k = H₁.size
        · simp [hks]
        · simp [hks]; omega
    obtain ⟨r, H', hstep, hb'⟩ := ih hb₂ hdup₂
    exact ⟨r, H', by simp only [allocListStep, bind, Option.bind, hi]; exact hstep, hb'⟩

/-- Forward simulation of `Own.Plain.allocListStep` by 1-bit `PhysState.allocListStep`. -/
theorem simHeap_allocListStep {consC : IxCC.Fir.CtorInfo} {H H' : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)} {acc r : RVal} {pacc : PhysVal}
    {xs : List RVal} {pxs : List PhysVal}
    (hsim : SimHeap H st φ ψ)
    (hacc : ValRel φ acc pacc)
    (hxs : List.Forall₂ (ValRel φ) xs pxs)
    (halloc : allocListStep consC H acc xs = some (r, H')) :
    let (pr, st') := st.allocListStep consC pacc pxs
    ∃ φ',
      SimHeap H' st' φ' ψ ∧
      ValRel φ' r pr ∧
      (∀ v pv, ValRel φ v pv → ValRel φ' v pv) ∧
      (∀ k, k < H.size → φ' k = φ k) ∧
      (∀ ext, ReachablePreserved H H' ext) ∧
      (∀ ext, Balance H ext [acc] → Balance H' ext [r]) ∧
      st'.cells.length = st.cells.length + xs.length := by
  induction xs generalizing pxs H st φ acc pacc with
  | nil =>
    cases hxs
    simp only [allocListStep, Option.some.injEq, Prod.mk.injEq] at halloc
    obtain ⟨rfl, rfl⟩ := halloc
    exact ⟨φ, hsim, hacc, fun _ _ h => h, fun _ _ => rfl,
      fun ext => ReachablePreserved.refl H ext, fun _ hb => hb, by simp⟩
  | cons x xs ih =>
    cases hxs with
    | cons hx hrest =>
      rename_i px pxs'
      simp only [allocListStep, bind, Option.bind] at halloc
      cases hi : IxCC.Own.Rc.inc H x 1 with
      | none => simp [hi] at halloc
      | some H₁ =>
        rw [hi] at halloc
        obtain ⟨hsim₁, hlen₁⟩ := simHeap_inc hsim hx hi
        have hsz₁ : H₁.size = H.size := (inc_preserves_cell_body hi).1
        let b : Body := { ctor := consC, fields := [x, acc] }
        let pb : PhysBody := { ctor := consC, fields := [px, pacc] }
        have hbody : BodyRel φ b pb := ⟨rfl, .cons hx (.cons hacc .nil)⟩
        let st₁ := st.markShared px
        rcases hcall : st₁.allocCell pb with ⟨a, st₂⟩
        obtain ⟨hsim₂, hvalA, hvalExt₂, hlen₂⟩ := simHeap_alloc hsim₁ hbody hcall
        let φ₂ := Function.update φ H₁.size (some a)
        have hrest₂ : List.Forall₂ (ValRel φ₂) xs pxs' := by
          have hmono : ∀ {as : List RVal} {bs : List PhysVal},
              List.Forall₂ (ValRel φ) as bs → List.Forall₂ (ValRel φ₂) as bs := by
            intro as bs h
            induction h with
            | nil => exact .nil
            | cons hxy _ ih' => exact .cons (hvalExt₂ _ _ hxy) ih'
          exact hmono hrest
        have ihRes := ih hsim₂ hvalA hrest₂ halloc
        rcases hrestCall : st₂.allocListStep consC (.ptr a) pxs' with ⟨pr, st'⟩
        simp only [hrestCall] at ihRes
        obtain ⟨φ', hsim', hvalR, hvalExt', hlt', hreach', hbal', hlen'⟩ := ihRes
        have hcanDupX : CanDup H x := by
          cases x with
          | lit _ | ctor0 _ | erased => trivial
          | loc l =>
            obtain ⟨ax, _, hφx⟩ := ValRel.loc_iff.mp hx
            obtain ⟨rc, bx, hcx⟩ := hsim.only_live_val l ax hφx
            have hrcPos : 0 < rc := by
              by_contra hz
              have h0 : rc = 0 := by omega
              simp [IxCC.Own.Rc.inc, changeCount, hcx, h0] at hi
            simpa [CanDup, dynCount, hcx] using hrcPos
        simp only [PhysState.allocListStep]
        change let (pr, st') := (let (a, st₂) := st₁.allocCell pb; st₂.allocListStep consC (.ptr a) pxs'); _
        rw [hcall, hrestCall]
        refine ⟨φ', hsim', hvalR, fun v pv hv => hvalExt' v pv (hvalExt₂ v pv hv), ?_, ?_, ?_, ?_⟩
        · intro k hk
          have hk₂ : k < (H₁.alloc .rc b).2.size := by rw [IxCC.Own.Proof.alloc_size, hsz₁]; omega
          rw [hlt' k hk₂]
          exact Function.update_of_ne (by omega : k ≠ H₁.size) (some a) φ
        · intro ext
          exact (ReachablePreserved.inc hi).trans
            ((ReachablePreserved.alloc H₁ ext b).trans (hreach' ext))
        · intro ext hb
          obtain ⟨H₁', hi', hb₁, _⟩ := inc_root hb hcanDupX
          rw [hi] at hi'; cases hi'
          exact hbal' ext (balance_alloc hb₁)
        · simp only [List.length_cons]; omega

/-- Backward simulation of 1-bit `PhysState.allocListStep` to `Own.Plain.allocListStep`. -/
theorem simHeap_allocListStep_backward {consC : IxCC.Fir.CtorInfo} {H : Heap false}
    {st st' : PhysState} {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)}
    {acc : RVal} {pacc pr : PhysVal} {xs : List RVal} {pxs : List PhysVal}
    (hsim : SimHeap H st φ ψ)
    (hacc : ValRel φ acc pacc)
    (hxs : List.Forall₂ (ValRel φ) xs pxs)
    (hdup : ∀ x ∈ xs, CanDup H x)
    (hphys : st.allocListStep consC pacc pxs = (pr, st')) :
    ∃ r H' φ',
      allocListStep consC H acc xs = some (r, H') ∧
      SimHeap H' st' φ' ψ ∧
      ValRel φ' r pr ∧
      (∀ v pv, ValRel φ v pv → ValRel φ' v pv) ∧
      (∀ k, k < H.size → φ' k = φ k) ∧
      (∀ ext, ReachablePreserved H H' ext) ∧
      (∀ ext, Balance H ext [acc] → Balance H' ext [r]) ∧
      st'.cells.length = st.cells.length + xs.length := by
  have halEx : ∀ (xs : List RVal) (H : Heap false) (acc : RVal),
      (∀ x ∈ xs, CanDup H x) → ∃ r H', allocListStep consC H acc xs = some (r, H') := by
    intro xs₀
    induction xs₀ with
    | nil => intro H₀ acc₀ _; exact ⟨acc₀, H₀, rfl⟩
    | cons x xs ih =>
      intro H₀ acc₀ hdup₀
      have hx : CanDup H₀ x := hdup₀ x List.mem_cons_self
      have hiEx : ∃ H₁, IxCC.Own.Rc.inc H₀ x 1 = some H₁ := by
        cases x with
        | lit _ | ctor0 _ | erased => exact ⟨H₀, rfl⟩
        | loc l =>
          simp only [CanDup] at hx
          cases hc : H₀.cell? l with
          | none => simp [dynCount, hc] at hx
          | some c =>
            cases c with
            | dead => simp [dynCount, hc] at hx
            | live rc m b =>
              cases m with
              | static => simp [dynCount, hc] at hx
              | dyn => exact ⟨_, inc_dyn hc (by simpa [dynCount, hc] using hx) 1⟩
      obtain ⟨H₁, hi⟩ := hiEx
      have hdyn₁ := (inc_preserves_cell_body hi).2.2
      let b : Body := { ctor := consC, fields := [x, acc₀] }
      have hdup₂ : ∀ y ∈ xs, CanDup (H₁.alloc .rc b).2 y := by
        intro y hy
        have hdy := hdup₀ y (List.mem_cons_of_mem _ hy)
        cases y with
        | lit _ | ctor0 _ | erased => trivial
        | loc k =>
          simp only [CanDup] at hdy ⊢
          rw [dynCount_alloc H₁ b k]
          have := hdyn₁ k
          by_cases hks : k = H₁.size
          · simp [hks]
          · simp [hks]; omega
      obtain ⟨r, H', hstep⟩ := ih (H₁.alloc .rc b).2 (H₁.alloc .rc b).1 hdup₂
      exact ⟨r, H', by simp only [allocListStep, bind, Option.bind, hi]; exact hstep⟩
  obtain ⟨r, H', halloc⟩ := halEx xs H acc hdup
  have hres := simHeap_allocListStep hsim hacc hxs halloc
  rw [hphys] at hres
  obtain ⟨φ', hsim', hval', hvalExt, hlt, hreach, hbal, hlen⟩ := hres
  exact ⟨r, H', φ', halloc, hsim', hval', hvalExt, hlt, hreach, hbal, hlen⟩

/-- Forward simulation of `Own.Plain.allocList` by 1-bit `PhysState.allocList`. -/
theorem simHeap_allocList {nilC consC : IxCC.Fir.CtorInfo} {H H' : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)} {r : RVal}
    {xs : List RVal} {pxs : List PhysVal}
    (hsim : SimHeap H st φ ψ)
    (hxs : List.Forall₂ (ValRel φ) xs pxs)
    (halloc : allocList nilC consC H xs = some (r, H')) :
    let (pr, st') := st.allocList nilC consC pxs
    ∃ φ',
      SimHeap H' st' φ' ψ ∧
      ValRel φ' r pr ∧
      (∀ v pv, ValRel φ v pv → ValRel φ' v pv) ∧
      (∀ k, k < H.size → φ' k = φ k) ∧
      (∀ ext, ReachablePreserved H H' ext) ∧
      (∀ ext, Balance H ext [] → Balance H' ext [r]) ∧
      st'.cells.length = st.cells.length + xs.length := by
  have h := simHeap_allocListStep hsim (acc := .ctor0 nilC) (pacc := .imm (.ctor0 nilC)) rfl
    (forall₂_reverse hxs) halloc
  rcases hcall : st.allocList nilC consC pxs with ⟨pr, st'⟩
  have hcall' : st.allocListStep consC (.imm (.ctor0 nilC)) pxs.reverse = (pr, st') := hcall
  simp only [hcall'] at h
  obtain ⟨φ', hsim', hval', hvalExt, hlt, hreach, hbal, hlen⟩ := h
  change let (pr, st') := st.allocList nilC consC pxs; _
  rw [hcall]
  exact ⟨φ', hsim', hval', hvalExt, hlt, hreach,
    (fun ext hb => hbal ext (by simpa [Balance, refsIn] using hb)), by simpa using hlen⟩

/-- Backward simulation of 1-bit `PhysState.allocList` to `Own.Plain.allocList`. -/
theorem simHeap_allocList_backward {nilC consC : IxCC.Fir.CtorInfo} {H : Heap false}
    {st st' : PhysState} {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)}
    {pr : PhysVal} {xs : List RVal} {pxs : List PhysVal}
    (hsim : SimHeap H st φ ψ)
    (hxs : List.Forall₂ (ValRel φ) xs pxs)
    (hdup : ∀ x ∈ xs, CanDup H x)
    (hphys : st.allocList nilC consC pxs = (pr, st')) :
    ∃ r H' φ',
      allocList nilC consC H xs = some (r, H') ∧
      SimHeap H' st' φ' ψ ∧
      ValRel φ' r pr ∧
      (∀ v pv, ValRel φ v pv → ValRel φ' v pv) ∧
      (∀ k, k < H.size → φ' k = φ k) ∧
      (∀ ext, ReachablePreserved H H' ext) ∧
      (∀ ext, Balance H ext [] → Balance H' ext [r]) ∧
      st'.cells.length = st.cells.length + xs.length := by
  obtain ⟨r, H', φ', halloc, hsim', hval', hvalExt, hlt, hreach, hbal, hlen⟩ :=
    simHeap_allocListStep_backward hsim (acc := .ctor0 nilC) (pacc := .imm (.ctor0 nilC)) rfl
      (forall₂_reverse hxs) (fun x hx => hdup x (List.mem_reverse.mp hx)) hphys
  exact ⟨r, H', φ', halloc, hsim', hval', hvalExt, hlt, hreach,
    (fun ext hb => hbal ext (by simpa [Balance, refsIn] using hb)), by simpa using hlen⟩

/-! ### Optimized Runtime Placement Backward Bridges (`replicate`, empty `push`, CoW `set`/`push`/`pop`) -/

/-- Optimized `rt_arr_replicate` backward simulation (`n ≥ 1`):
a single `st₁ = st.markShared pv` followed by `st₁.allocCell (physArrBody (List.replicate n pv))`
produces the exact `Own.Plain.placeCopy` result and heap. -/
theorem simHeap_replicate_opt_backward {H : Heap false} {st st₁ st₂ : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)} {ext : Nat → Nat}
    {v : RVal} {pv : PhysVal} {n a : Nat}
    (hsim : SimHeap H st φ ψ)
    (hb : Balance H ext [v])
    (hv : ValRel φ v pv)
    (hn : 1 ≤ n)
    (hmark : st.markShared pv = st₁)
    (hallocPhys : st₁.allocCell (physArrBody (List.replicate n pv)) = (a, st₂)) :
    ∃ H' φ',
      placeCopy H .replicate [.lit (.nat n), v] (List.replicate n v) = .ok (.loc H.size, H') ∧
      SimHeap H' st₂ φ' ψ ∧
      ValRel φ' (.loc H.size) (.ptr a) ∧
      Balance H' ext [.loc H.size] ∧
      st₂.cells.length = st.cells.length + 1 ∧
      (∀ k x, k < H.size → φ' k = some x → φ k = some x) ∧
      ReachablePreserved H H' ext ∧
      (∀ l, ReachableFrom H ext (.loc l) → φ' l = φ l) := by
  subst hmark
  have hcanDup : CanDup H v := by
    cases v with
    | lit _ | ctor0 _ | erased => trivial
    | loc l =>
      have hbl := hb l; simp only [refsIn, ite_true] at hbl
      change 0 < dynCount H l; omega
  obtain ⟨H₁, hinc, hsim₁, hlen₁⟩ := simHeap_inc_backward (n := n - 1) hsim hv hcanDup
  have hsz₁ : H₁.size = H.size := (inc_preserves_cell_body hinc).1
  have hplace := rcInc_replicate_equiv hn hinc
  obtain ⟨hsim₂, hvalA, _, hlen₂⟩ :=
    simHeap_alloc hsim₁ (bodyRel_arrBody (forall₂_replicate hv n)) hallocPhys
  let H₂ := (H₁.alloc .rc (arrBody (List.replicate n v))).2
  let φ' := Function.update φ H₁.size (some a)
  have hb₁ : Balance H₁ ext (List.replicate n v) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hinc
    have hbRep : ∀ m : Nat, ∃ Hm, IxCC.Own.Rc.inc H v m = some Hm ∧
        Balance Hm ext (List.replicate (m + 1) v) := by
      intro m
      induction m with
      | zero => exact ⟨H, inc_zero_of_canDup hcanDup, by simpa using hb⟩
      | succ m ih =>
        obtain ⟨Hm, him, hbm⟩ := ih
        have hcanM : CanDup Hm v := by
          cases v with
          | lit _ | ctor0 _ | erased => trivial
          | loc l =>
            have := (inc_preserves_cell_body him).2.2 l
            simp only [CanDup] at hcanDup ⊢; omega
        obtain ⟨Hm', him', hbm', _⟩ := inc_root hbm hcanM
        have hcomb : IxCC.Own.Rc.inc H v (m + 1) = some Hm' := by
          rw [← inc_add, him, Option.bind_some]; exact him'
        exact ⟨Hm', hcomb, by simpa [List.replicate_succ] using hbm'⟩
    obtain ⟨Hm, him, hbm⟩ := hbRep k
    rw [hinc] at him; cases him; exact hbm
  have hb₂ : Balance H₂ ext [.loc H₁.size] := balance_alloc hb₁
  have hsubLt : ∀ k x, k < H.size → φ' k = some x → φ k = some x := by
    intro k x hlt hkx
    dsimp only [φ'] at hkx
    rwa [Function.update_of_ne (by omega : k ≠ H₁.size)] at hkx
  have hreach : ReachablePreserved H H₂ ext :=
    (reachablePreserved_incN hinc).trans (ReachablePreserved.alloc H₁ ext _)
  have haddr := reachable_addr_preserved hsim hsim₂ hb hsubLt (fun _ _ _ h => h) hreach
  have hrEq : (H₁.alloc .rc (arrBody (List.replicate n v))).1 = .loc H.size :=
    congrArg RVal.loc hsz₁
  exact ⟨H₂, φ', by rw [hplace, ← hrEq], hsim₂, hsz₁ ▸ hvalA, hsz₁ ▸ hb₂,
    by rw [hlen₂, hlen₁], hsubLt, hreach, haddr⟩

/-- Optimized `rt_arr_replicate` for `n = 1` skipping `markShared`: directly allocates `[pv]`. -/
theorem simHeap_replicate_one_opt_backward {H : Heap false} {st st' : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)} {ext : Nat → Nat}
    {v : RVal} {pv : PhysVal} {a : Nat}
    (hsim : SimHeap H st φ ψ)
    (hb : Balance H ext [v])
    (hv : ValRel φ v pv)
    (hallocPhys : st.allocCell (physArrBody [pv]) = (a, st')) :
    ∃ H' φ',
      placeCopy H .replicate [.lit (.nat 1), v] [v] = .ok (.loc H.size, H') ∧
      SimHeap H' st' φ' ψ ∧
      ValRel φ' (.loc H.size) (.ptr a) ∧
      Balance H' ext [.loc H.size] ∧
      st'.cells.length = st.cells.length + 1 ∧
      (∀ k x, k < H.size → φ' k = some x → φ k = some x) ∧
      ReachablePreserved H H' ext ∧
      (∀ k, ReachableFrom H ext (.loc k) → φ' k = φ k) := by
  have hdupV : CanDup H v := by
    cases v with
    | lit _ | ctor0 _ | erased => trivial
    | loc k =>
      have hbk := hb k; simp only [refsIn, ite_true] at hbk
      change 0 < dynCount H k; omega
  have hplace := rcInc_replicate_one_equiv hdupV
  obtain ⟨hsim', hvalA, _, hlen'⟩ :=
    simHeap_alloc hsim (bodyRel_arrBody (.cons hv .nil)) hallocPhys
  have hb' : Balance (H.alloc .rc (arrBody [v])).2 ext [.loc H.size] := balance_alloc hb
  have hsubLt : ∀ k x, k < H.size → Function.update φ H.size (some a) k = some x → φ k = some x :=
    fun k x hlt hkx => by rwa [Function.update_of_ne (Nat.ne_of_lt hlt)] at hkx
  have hreach := ReachablePreserved.alloc H ext (arrBody [v])
  have haddr := reachable_addr_preserved hsim hsim' hb hsubLt (fun _ _ _ h => h) hreach
  exact ⟨(H.alloc .rc (arrBody [v])).2, Function.update φ H.size (some a),
    hplace, hsim', hvalA, hb', hlen', hsubLt, hreach, haddr⟩

/-- Optimized `rt_arr_push` on an empty array: directly allocates `[pv]` with zero marks/decs. -/
theorem simHeap_push_empty_opt_backward {H : Heap false} {st st' : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)} {ext : Nat → Nat}
    {c : IxCC.Fir.CtorInfo} {v : RVal} {pv : PhysVal} {a : Nat}
    (hsim : SimHeap H st φ ψ)
    (hb : Balance H ext [.ctor0 c, v])
    (hv : ValRel φ v pv)
    (hallocPhys : st.allocCell (physArrBody [pv]) = (a, st')) :
    ∃ H' φ',
      placeCopy H .push [.ctor0 c, v] [v] = .ok (.loc H.size, H') ∧
      SimHeap H' st' φ' ψ ∧
      ValRel φ' (.loc H.size) (.ptr a) ∧
      Balance H' ext [.loc H.size] ∧
      st'.cells.length = st.cells.length + 1 ∧
      (∀ k x, k < H.size → φ' k = some x → φ k = some x) ∧
      ReachablePreserved H H' ext ∧
      (∀ k, ReachableFrom H ext (.loc k) → φ' k = φ k) := by
  have hdupV : CanDup H v := by
    cases v with
    | lit _ | ctor0 _ | erased => trivial
    | loc k =>
      have hbk := hb k; simp only [refsIn, ite_true] at hbk
      change 0 < dynCount H k; omega
  have hplace := placeCopy_push_empty_cancel (c := c) hdupV
  obtain ⟨hsim', hvalA, _, hlen'⟩ :=
    simHeap_alloc hsim (bodyRel_arrBody (.cons hv .nil)) hallocPhys
  have hbV : Balance H ext [v] := by simpa [Balance, refsIn] using hb
  have hb' : Balance (H.alloc .rc (arrBody [v])).2 ext [.loc H.size] := balance_alloc hbV
  have hsubLt : ∀ k x, k < H.size → Function.update φ H.size (some a) k = some x → φ k = some x :=
    fun k x hlt hkx => by rwa [Function.update_of_ne (Nat.ne_of_lt hlt)] at hkx
  have hreach := ReachablePreserved.alloc H ext (arrBody [v])
  have haddr := reachable_addr_preserved hsim hsim' hb hsubLt (fun _ _ _ h => h) hreach
  exact ⟨(H.alloc .rc (arrBody [v])).2, Function.update φ H.size (some a),
    hplace, hsim', hvalA, hb', hlen', hsubLt, hreach, haddr⟩

/-- **Unified 1-bit CoW `set` placement backward simulation (`sh = true`, ANY `rc ≥ 1`):**
marks ONLY the copied elements `j ≠ idx` shared and allocates `pb.fields.set idx pv` (0 decs),
matching `Own.Plain.placeArr H .set [.loc l, .lit (.nat idx), v] (b.fields.set idx v)` for BOTH
false-sharing (`rc = 1`, where logical `placeArr` takes `placeInPlace`) and true-sharing
(`rc ≥ 2`, where logical `placeArr` takes `placeCopy`)! -/
theorem simHeap_set_cow_placeArr_backward {H : Heap false} {st st₁ st₂ : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)} {ext : Nat → Nat}
    {l rc a aNew idx : Nat} {b : Body} {pb : PhysBody} {v : RVal} {pv : PhysVal}
    (hsim : SimHeap H st φ ψ)
    (hc : H.cell? l = some (.live rc .dyn b))
    (hφl : φ l = some a)
    (hcellA : st.cells[a]? = some (.live true pb))
    (hidx : idx < b.fields.length)
    (hb : Balance H ext [.loc l, v])
    (hv : ValRel φ v pv)
    (hmark : st.markSharedList (pb.fields.take idx ++ pb.fields.drop (idx + 1)) = st₁)
    (hallocPhys : st₁.allocCell (physArrBody (pb.fields.set idx pv)) = (aNew, st₂)) :
    ∃ H' φ' ψ',
      placeArr H .set [.loc l, .lit (.nat idx), v] (b.fields.set idx v) = .ok (.loc H.size, H') ∧
      SimHeap H' st₂ φ' ψ' ∧
      ValRel φ' (.loc H.size) (.ptr aNew) ∧
      Balance H' ext [.loc H.size] ∧
      st₂.cells.length = st.cells.length + 1 ∧
      (∀ k x, k < H.size → φ' k = some x → φ k = some x) ∧
      (∀ k opt, ψ' k = some opt → ψ k = some opt) ∧
      ReachablePreserved H H' ext ∧
      (∀ k, ReachableFrom H ext (.loc k) → φ' k = φ k) := by
  subst hmark
  obtain ⟨_, pb', _, _, hcellA', hbody, _⟩ := hsim.live_at hc hφl
  rw [hcellA] at hcellA'
  simp only [Option.some.injEq, PhysCell.live.injEq] at hcellA'
  obtain ⟨_, rfl⟩ := hcellA'
  have hrcPos : 0 < rc := by
    have hbl := hb l; simp only [dynCount, hc, refsIn, ite_true] at hbl; omega
  have hsetCons : ∃ u us', b.fields.set idx v = u :: us' := by
    cases hbf : b.fields.set idx v with
    | nil =>
      have hlen0 := congrArg List.length hbf
      simp only [List.length_set, List.length_nil] at hlen0; omega
    | cons u us' => exact ⟨u, us', rfl⟩
  obtain ⟨u0, us0, hcons⟩ := hsetCons
  have hforSet : List.Forall₂ (ValRel φ) (b.fields.set idx v) (pb.fields.set idx pv) :=
    forall₂_set hbody.2 hv idx
  cases rc with
  | zero => omega
  | succ rc =>
    cases rc with
    | zero =>
      -- False sharing (rc = 1, sh = true): logical `placeArr` runs `placeInPlace`!
      have hold : ∃ old, b.fields[idx]? = some old := ⟨b.fields[idx]'hidx, List.getElem?_eq_getElem hidx⟩
      obtain ⟨old, hgetOld⟩ := hold
      have hin : inPlace H .set [.loc l, .lit (.nat idx), v] = some (l, [old]) := by
        simp [inPlace, uniqueBody, hc, hgetOld]
      have hmass : ∀ k, refsIn k (b.fields ++ [v]) = refsIn k (b.fields.set idx v ++ [old]) := by
        intro k
        have hsplit : b.fields = b.fields.take idx ++ old :: b.fields.drop (idx + 1) := by
          have h1 := List.take_append_drop idx b.fields
          have h2 : b.fields.drop idx = old :: b.fields.drop (idx + 1) := by
            rw [List.drop_eq_getElem_cons hidx]
            congr 1
            have := Option.some.inj (hgetOld.symm.trans (List.getElem?_eq_getElem hidx))
            exact this.symm
          rw [← h2]; exact h1.symm
        rw [list_set_eq_take_cons_drop b.fields idx v hidx]
        conv_lhs => rw [hsplit]
        simp only [refsIn_append, refsIn]; omega
      obtain ⟨H', φ', ψ', hpl, hsim', hval', hb', hlen', _, hsub, hsubS, hreach, haddr⟩ :=
        simHeap_placeInPlace_via_alloc (pmark := pb.fields.take idx ++ pb.fields.drop (idx + 1))
          hsim hc hφl hb hmass hforSet hallocPhys
      refine ⟨H', φ', ψ', ?_, hsim', hval', hb', hlen', hsub, hsubS, hreach, haddr⟩
      rw [hcons]; simp only [placeArr, hin]; rw [← hcons]; exact hpl
    | succ rc =>
      -- True sharing (rc + 2, sh = true): logical `placeArr` runs `placeCopy`!
      let other := b.fields.take idx ++ b.fields.drop (idx + 1)
      let pother := pb.fields.take idx ++ pb.fields.drop (idx + 1)
      have hforOther : List.Forall₂ (ValRel φ) other pother :=
        forall₂_append_list (forall₂_take hbody.2 idx) (forall₂_drop hbody.2 (idx + 1))
      have hdupV : CanDup H v := by
        cases v with
        | lit _ | ctor0 _ | erased => trivial
        | loc k =>
          have hbk := hb k; simp only [refsIn, ite_true] at hbk
          change 0 < dynCount H k; omega
      have hdupOther : ∀ u ∈ other, CanDup H u := by
        intro u hu
        rcases List.mem_append.mp hu with hu | hu
        · exact canDup_field hb hc (List.mem_of_mem_take hu)
        · exact canDup_field hb hc (List.mem_of_mem_drop hu)
      obtain ⟨H₁', hincL, hb₁'⟩ := incList_balance hb hdupOther
      obtain ⟨hsim₁, hlen₁⟩ := simHeap_incList hsim hforOther hincL
      have hsz₁ : H₁'.size = H.size := (incList_preserves_cell_body hincL).1
      obtain ⟨hsim₂, hvalNew, _, hlen₂⟩ :=
        simHeap_alloc hsim₁ (bodyRel_arrBody hforSet) hallocPhys
      let H₂ := (H₁'.alloc .rc (arrBody (b.fields.set idx v))).2
      let φ₂ := Function.update φ H₁'.size (some aNew)
      have hbSet : Balance H₁' (fun k => ext k + refsIn k [.loc l]) (b.fields.set idx v) := by
        intro k
        have h1 := hb₁' k
        dsimp only [other] at h1
        rw [list_set_eq_take_cons_drop b.fields idx v hidx]
        simp only [refsIn_append, refsIn] at h1 ⊢
        omega
      have hbAlloc : Balance H₂ (fun k => ext k + refsIn k [.loc l]) [.loc H₁'.size] :=
        balance_alloc hbSet
      have hbDrop : Balance H₂ (fun k => ext k + refsIn k [.loc H₁'.size]) [.loc l] := by
        intro k; have h := hbAlloc k; simp only [refsIn] at h ⊢; omega
      obtain ⟨H₃, φ₃, ψ₃, hdrop, hsim₃, hb₃ext, hsub₃, hsubS₃, hlive₃, hreach₃, _⟩ :=
        simHeap_dropAll H₂ [.loc l] hsim₂ hbDrop
      obtain ⟨H₃', hdrop', hplace⟩ := placeCopy_set_cancel hc hidx hincL hdupV
      rw [hdrop] at hdrop'; cases hdrop'
      have hcellH₂ : H₂.cell? H₁'.size = some (.live 1 .dyn (arrBody (b.fields.set idx v))) := by
        simp [H₂, Heap.alloc, Heap.cell?, Heap.size, AllocPol.mode]
      have hcellH₃ : H₃.cell? H₁'.size = some (.live 1 .dyn (arrBody (b.fields.set idx v))) :=
        dropAll_preserves_unique_external H₂ [.loc l] hbDrop hcellH₂ (by simp [refsIn]) hdrop
      have hvalRes : ValRel φ₃ (.loc H₁'.size) (.ptr aNew) := by
        have hEq := (hlive₃ H₁'.size 1 (arrBody (b.fields.set idx v)) hcellH₃).1
        simpa [ValRel, φ₂, Function.update_self] using hEq
      have hb₃ : Balance H₃ ext [.loc H₁'.size] := balance_merge_pending hb₃ext
      have hsubLt : ∀ k x, k < H.size → φ₃ k = some x → φ k = some x := by
        intro k x hlt hkx
        have h1 := hsub₃ k x hkx
        rwa [Function.update_of_ne (by omega : k ≠ H₁'.size)] at h1
      have hreach : ReachablePreserved H H₃ ext :=
        (reachablePreserved_incList hincL).trans
          ((ReachablePreserved.alloc H₁' ext _).trans (hreach₃.mono_ext (fun k => by omega)))
      have haddr := reachable_addr_preserved hsim hsim₃ hb hsubLt (fun k opt _ h => hsubS₃ k opt h) hreach
      have hrEq : (H₁'.alloc .rc (arrBody (b.fields.set idx v))).1 = .loc H.size :=
        congrArg RVal.loc hsz₁
      refine ⟨H₃, φ₃, ψ₃, ?_, hsim₃, hsz₁ ▸ hvalRes, hsz₁ ▸ hb₃, by rw [hlen₂, hlen₁],
        hsubLt, hsubS₃, hreach, haddr⟩
      rw [hcons]
      simp only [placeArr, inPlace, uniqueBody, hc]
      rw [← hcons, ← hrEq]
      exact hplace

/-- **Unified 1-bit CoW `set` `evalArr` backward simulation (`sh = true`, ANY `rc ≥ 1`).** -/
theorem simHeap_set_cow_backward {H : Heap false} {st st₁ st₂ : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)} {ext : Nat → Nat}
    {l rc a aNew idx : Nat} {b : Body} {pb : PhysBody} {v : RVal} {pv : PhysVal}
    {lc : Option (IxCC.Fir.CtorInfo × IxCC.Fir.CtorInfo)}
    (hsim : SimHeap H st φ ψ)
    (hc : H.cell? l = some (.live rc .dyn b))
    (hφl : φ l = some a)
    (hcellA : st.cells[a]? = some (.live true pb))
    (hbKey : b.ctor.key = .arr)
    (hidx : idx < b.fields.length)
    (hb : Balance H ext [.loc l, v])
    (hv : ValRel φ v pv)
    (hmark : st.markSharedList (pb.fields.take idx ++ pb.fields.drop (idx + 1)) = st₁)
    (hallocPhys : st₁.allocCell (physArrBody (pb.fields.set idx pv)) = (aNew, st₂)) :
    ∃ H' φ' ψ',
      evalArr H .set [.loc l, .lit (.nat idx), v] lc = .ok (.loc H.size, H') ∧
      SimHeap H' st₂ φ' ψ' ∧
      ValRel φ' (.loc H.size) (.ptr aNew) ∧
      Balance H' ext [.loc H.size] ∧
      st₂.cells.length = st.cells.length + 1 ∧
      (∀ k x, k < H.size → φ' k = some x → φ k = some x) ∧
      (∀ k opt, ψ' k = some opt → ψ k = some opt) ∧
      ReachablePreserved H H' ext ∧
      (∀ k, ReachableFrom H ext (.loc k) → φ' k = φ k) := by
  obtain ⟨H', φ', ψ', hpl, hsim', hval', hb', hlen', hsub, hsubS, hreach, haddr⟩ :=
    simHeap_set_cow_placeArr_backward hsim hc hφl hcellA hidx hb hv hmark hallocPhys
  have hev : evalArr H .set [.loc l, .lit (.nat idx), v] lc = .ok (.loc H.size, H') := by
    have hmapSet : (b.fields.map PVal.val).set idx (.val v) = (b.fields.set idx v).map .val :=
      (List.map_set ..).symm
    have hidxMap : idx < (b.fields.map PVal.val).length := by simp [hidx]
    have hpm : ∀ xs : List RVal, pvals (xs.map .val) = some xs := by
      intro xs; induction xs with | nil => rfl | cons x xs ih => simp [pvals, ih]
    simp only [evalArr, List.map, IxCC.Src.ArrOp.eval, pmodel, PVal.asArr, RVal.asArr_loc,
      hc, hbKey, natCellAt, and_self, ↓reduceIte, Option.map_some, PVal.asNat, hidxMap,
      hmapSet, hpm]
    exact hpl
  exact ⟨H', φ', ψ', hev, hsim', hval', hb', hlen', hsub, hsubS, hreach, haddr⟩

/-- **Unified 1-bit CoW `push` placement backward simulation (`sh = true`, ANY `rc ≥ 1`).** -/
theorem simHeap_push_cow_placeArr_backward {H : Heap false} {st st₁ st₂ : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)} {ext : Nat → Nat}
    {l rc a aNew : Nat} {b : Body} {pb : PhysBody} {v : RVal} {pv : PhysVal}
    (hsim : SimHeap H st φ ψ)
    (hc : H.cell? l = some (.live rc .dyn b))
    (hφl : φ l = some a)
    (hcellA : st.cells[a]? = some (.live true pb))
    (hb : Balance H ext [.loc l, v])
    (hv : ValRel φ v pv)
    (hmark : st.markSharedList pb.fields = st₁)
    (hallocPhys : st₁.allocCell (physArrBody (pb.fields ++ [pv])) = (aNew, st₂)) :
    ∃ H' φ' ψ',
      placeArr H .push [.loc l, v] (b.fields ++ [v]) = .ok (.loc H.size, H') ∧
      SimHeap H' st₂ φ' ψ' ∧
      ValRel φ' (.loc H.size) (.ptr aNew) ∧
      Balance H' ext [.loc H.size] ∧
      st₂.cells.length = st.cells.length + 1 ∧
      (∀ k x, k < H.size → φ' k = some x → φ k = some x) ∧
      (∀ k opt, ψ' k = some opt → ψ k = some opt) ∧
      ReachablePreserved H H' ext ∧
      (∀ k, ReachableFrom H ext (.loc k) → φ' k = φ k) := by
  subst hmark
  obtain ⟨_, pb', _, _, hcellA', hbody, _⟩ := hsim.live_at hc hφl
  rw [hcellA] at hcellA'
  simp only [Option.some.injEq, PhysCell.live.injEq] at hcellA'
  obtain ⟨_, rfl⟩ := hcellA'
  have hrcPos : 0 < rc := by
    have hbl := hb l; simp only [dynCount, hc, refsIn, ite_true] at hbl; omega
  have hpushCons : ∃ u us', b.fields ++ [v] = u :: us' := by
    cases hbf : b.fields ++ [v] with
    | nil => simp at hbf
    | cons u us' => exact ⟨u, us', rfl⟩
  obtain ⟨u0, us0, hcons⟩ := hpushCons
  have hforPush : List.Forall₂ (ValRel φ) (b.fields ++ [v]) (pb.fields ++ [pv]) :=
    forall₂_append_list hbody.2 (.cons hv .nil)
  cases rc with
  | zero => omega
  | succ rc =>
    cases rc with
    | zero =>
      -- False sharing (rc = 1, sh = true): logical `placeArr` runs `placeInPlace`!
      have hin : inPlace H .push [.loc l, v] = some (l, []) := by
        simp [inPlace, uniqueBody, hc]
      have hmass : ∀ k, refsIn k (b.fields ++ [v]) = refsIn k ((b.fields ++ [v]) ++ []) := by
        intro k; simp
      obtain ⟨H', φ', ψ', hpl, hsim', hval', hb', hlen', _, hsub, hsubS, hreach, haddr⟩ :=
        simHeap_placeInPlace_via_alloc (pmark := pb.fields) hsim hc hφl hb hmass hforPush hallocPhys
      refine ⟨H', φ', ψ', ?_, hsim', hval', hb', hlen', hsub, hsubS, hreach, haddr⟩
      rw [hcons]; simp only [placeArr, hin]; rw [← hcons]; exact hpl
    | succ rc =>
      -- True sharing (rc + 2, sh = true): logical `placeArr` runs `placeCopy`!
      have hdupV : CanDup H v := by
        cases v with
        | lit _ | ctor0 _ | erased => trivial
        | loc k =>
          have hbk := hb k; simp only [refsIn, ite_true] at hbk
          change 0 < dynCount H k; omega
      have hdupFields : ∀ u ∈ b.fields, CanDup H u := fun u hu => canDup_field hb hc hu
      obtain ⟨H₁', hincL, hb₁'⟩ := incList_balance hb hdupFields
      obtain ⟨hsim₁, hlen₁⟩ := simHeap_incList hsim hbody.2 hincL
      have hsz₁ : H₁'.size = H.size := (incList_preserves_cell_body hincL).1
      obtain ⟨hsim₂, hvalNew, _, hlen₂⟩ :=
        simHeap_alloc hsim₁ (bodyRel_arrBody hforPush) hallocPhys
      let H₂ := (H₁'.alloc .rc (arrBody (b.fields ++ [v]))).2
      let φ₂ := Function.update φ H₁'.size (some aNew)
      have hbPush : Balance H₁' (fun k => ext k + refsIn k [.loc l]) (b.fields ++ [v]) := by
        intro k; have h1 := hb₁' k; simp only [refsIn_append, refsIn] at h1 ⊢; omega
      have hbAlloc : Balance H₂ (fun k => ext k + refsIn k [.loc l]) [.loc H₁'.size] :=
        balance_alloc hbPush
      have hbDrop : Balance H₂ (fun k => ext k + refsIn k [.loc H₁'.size]) [.loc l] := by
        intro k; have h := hbAlloc k; simp only [refsIn] at h ⊢; omega
      obtain ⟨H₃, φ₃, ψ₃, hdrop, hsim₃, hb₃ext, hsub₃, hsubS₃, hlive₃, hreach₃, _⟩ :=
        simHeap_dropAll H₂ [.loc l] hsim₂ hbDrop
      obtain ⟨H₃', hdrop', hplace⟩ := placeCopy_push_cancel hc hincL hdupV
      rw [hdrop] at hdrop'; cases hdrop'
      have hcellH₂ : H₂.cell? H₁'.size = some (.live 1 .dyn (arrBody (b.fields ++ [v]))) := by
        simp [H₂, Heap.alloc, Heap.cell?, Heap.size, AllocPol.mode]
      have hcellH₃ : H₃.cell? H₁'.size = some (.live 1 .dyn (arrBody (b.fields ++ [v]))) :=
        dropAll_preserves_unique_external H₂ [.loc l] hbDrop hcellH₂ (by simp [refsIn]) hdrop
      have hvalRes : ValRel φ₃ (.loc H₁'.size) (.ptr aNew) := by
        have hEq := (hlive₃ H₁'.size 1 (arrBody (b.fields ++ [v])) hcellH₃).1
        simpa [ValRel, φ₂, Function.update_self] using hEq
      have hb₃ : Balance H₃ ext [.loc H₁'.size] := balance_merge_pending hb₃ext
      have hsubLt : ∀ k x, k < H.size → φ₃ k = some x → φ k = some x := by
        intro k x hlt hkx
        have h1 := hsub₃ k x hkx
        rwa [Function.update_of_ne (by omega : k ≠ H₁'.size)] at h1
      have hreach : ReachablePreserved H H₃ ext :=
        (reachablePreserved_incList hincL).trans
          ((ReachablePreserved.alloc H₁' ext _).trans (hreach₃.mono_ext (fun k => by omega)))
      have haddr := reachable_addr_preserved hsim hsim₃ hb hsubLt (fun k opt _ h => hsubS₃ k opt h) hreach
      have hrEq : (H₁'.alloc .rc (arrBody (b.fields ++ [v]))).1 = .loc H.size :=
        congrArg RVal.loc hsz₁
      refine ⟨H₃, φ₃, ψ₃, ?_, hsim₃, hsz₁ ▸ hvalRes, hsz₁ ▸ hb₃, by rw [hlen₂, hlen₁],
        hsubLt, hsubS₃, hreach, haddr⟩
      rw [hcons]
      simp only [placeArr, inPlace, uniqueBody, hc]
      rw [← hcons, ← hrEq]
      exact hplace

/-- **Unified 1-bit CoW `push` `evalArr` backward simulation (`sh = true`, ANY `rc ≥ 1`).** -/
theorem simHeap_push_cow_backward {H : Heap false} {st st₁ st₂ : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)} {ext : Nat → Nat}
    {l rc a aNew : Nat} {b : Body} {pb : PhysBody} {v : RVal} {pv : PhysVal}
    {lc : Option (IxCC.Fir.CtorInfo × IxCC.Fir.CtorInfo)}
    (hsim : SimHeap H st φ ψ)
    (hc : H.cell? l = some (.live rc .dyn b))
    (hφl : φ l = some a)
    (hcellA : st.cells[a]? = some (.live true pb))
    (hbKey : b.ctor.key = .arr)
    (hb : Balance H ext [.loc l, v])
    (hv : ValRel φ v pv)
    (hmark : st.markSharedList pb.fields = st₁)
    (hallocPhys : st₁.allocCell (physArrBody (pb.fields ++ [pv])) = (aNew, st₂)) :
    ∃ H' φ' ψ',
      evalArr H .push [.loc l, v] lc = .ok (.loc H.size, H') ∧
      SimHeap H' st₂ φ' ψ' ∧
      ValRel φ' (.loc H.size) (.ptr aNew) ∧
      Balance H' ext [.loc H.size] ∧
      st₂.cells.length = st.cells.length + 1 ∧
      (∀ k x, k < H.size → φ' k = some x → φ k = some x) ∧
      (∀ k opt, ψ' k = some opt → ψ k = some opt) ∧
      ReachablePreserved H H' ext ∧
      (∀ k, ReachableFrom H ext (.loc k) → φ' k = φ k) := by
  obtain ⟨H', φ', ψ', hpl, hsim', hval', hb', hlen', hsub, hsubS, hreach, haddr⟩ :=
    simHeap_push_cow_placeArr_backward hsim hc hφl hcellA hb hv hmark hallocPhys
  have hev : evalArr H .push [.loc l, v] lc = .ok (.loc H.size, H') := by
    have hmapApp : b.fields.map PVal.val ++ [.val v] = (b.fields ++ [v]).map .val := by simp
    have hpm : ∀ xs : List RVal, pvals (xs.map .val) = some xs := by
      intro xs; induction xs with | nil => rfl | cons x xs ih => simp [pvals, ih]
    simp only [evalArr, List.map, IxCC.Src.ArrOp.eval, pmodel, PVal.asArr, RVal.asArr_loc,
      hc, hbKey, natCellAt, and_self, ↓reduceIte, Option.map_some, hmapApp, hpm]
    exact hpl
  exact ⟨H', φ', ψ', hev, hsim', hval', hb', hlen', hsub, hsubS, hreach, haddr⟩

/-- **Unified 1-bit CoW `pop` placement backward simulation (`sh = true`, `len ≥ 2`, ANY `rc ≥ 1`).** -/
theorem simHeap_pop_cow_placeArr_backward {H : Heap false} {st st₁ st₂ : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)} {ext : Nat → Nat}
    {l rc a aNew : Nat} {b : Body} {pb : PhysBody}
    (hsim : SimHeap H st φ ψ)
    (hc : H.cell? l = some (.live rc .dyn b))
    (hφl : φ l = some a)
    (hcellA : st.cells[a]? = some (.live true pb))
    (hlen2 : 2 ≤ b.fields.length)
    (hb : Balance H ext [.loc l])
    (hmark : st.markSharedList pb.fields.dropLast = st₁)
    (hallocPhys : st₁.allocCell (physArrBody pb.fields.dropLast) = (aNew, st₂)) :
    ∃ H' φ' ψ',
      placeArr H .pop [.loc l] b.fields.dropLast = .ok (.loc H.size, H') ∧
      SimHeap H' st₂ φ' ψ' ∧
      ValRel φ' (.loc H.size) (.ptr aNew) ∧
      Balance H' ext [.loc H.size] ∧
      st₂.cells.length = st.cells.length + 1 ∧
      (∀ k x, k < H.size → φ' k = some x → φ k = some x) ∧
      (∀ k opt, ψ' k = some opt → ψ k = some opt) ∧
      ReachablePreserved H H' ext ∧
      (∀ k, ReachableFrom H ext (.loc k) → φ' k = φ k) := by
  subst hmark
  obtain ⟨_, pb', _, _, hcellA', hbody, _⟩ := hsim.live_at hc hφl
  rw [hcellA] at hcellA'
  simp only [Option.some.injEq, PhysCell.live.injEq] at hcellA'
  obtain ⟨_, rfl⟩ := hcellA'
  have hrcPos : 0 < rc := by
    have hbl := hb l; simp only [dynCount, hc, refsIn, ite_true] at hbl; omega
  have hdlCons : ∃ u us', b.fields.dropLast = u :: us' := by
    cases hdl : b.fields.dropLast with
    | nil =>
      have hlen0 := congrArg List.length hdl
      simp only [List.length_dropLast, List.length_nil] at hlen0; omega
    | cons u us' => exact ⟨u, us', rfl⟩
  obtain ⟨u0, us0, hcons⟩ := hdlCons
  have hforDrop : List.Forall₂ (ValRel φ) b.fields.dropLast pb.fields.dropLast := by
    rw [List.dropLast_eq_take, List.dropLast_eq_take, hbody.2.length_eq]
    exact forall₂_take hbody.2 _
  cases rc with
  | zero => omega
  | succ rc =>
    cases rc with
    | zero =>
      -- False sharing (rc = 1, sh = true): logical `placeArr` runs `placeInPlace`!
      have hne : b.fields ≠ [] := by intro h; simp [h] at hlen2
      have hlast : ∃ last, b.fields.getLast? = some last ∧ b.fields = b.fields.dropLast ++ [last] :=
        ⟨b.fields.getLast hne, List.getLast?_eq_some_getLast hne,
          (List.dropLast_append_getLast hne).symm⟩
      obtain ⟨last, hgetLast, hsplit⟩ := hlast
      have hin : inPlace H .pop [.loc l] = some (l, [last]) := by
        simp [inPlace, uniqueBody, hc, hgetLast]
      have hmass : ∀ k, refsIn k (b.fields ++ []) = refsIn k (b.fields.dropLast ++ [last]) := by
        intro k; rw [List.append_nil, ← hsplit]
      obtain ⟨H', φ', ψ', hpl, hsim', hval', hb', hlen', _, hsub, hsubS, hreach, haddr⟩ :=
        simHeap_placeInPlace_via_alloc (pmark := pb.fields.dropLast)
          hsim hc hφl hb hmass hforDrop hallocPhys
      refine ⟨H', φ', ψ', ?_, hsim', hval', hb', hlen', hsub, hsubS, hreach, haddr⟩
      rw [hcons]; simp only [placeArr, hin]; rw [← hcons]; exact hpl
    | succ rc =>
      -- True sharing (rc + 2, sh = true): logical `placeArr` runs `placeCopy`!
      have hdupDrop : ∀ u ∈ b.fields.dropLast, CanDup H u :=
        fun u hu => canDup_field hb hc (List.dropLast_subset _ hu)
      have hplaceCopy := simHeap_placeCopy_backward (op := .pop) (vs := [.loc l]) hsim
        (by simpa [consumedVals, arrSig] using hb) hdupDrop hforDrop hallocPhys
      obtain ⟨H', φ', ψ', hpl, hsim', hval', hb', hlen', _, hsub, hsubS, hreach, haddr⟩ := hplaceCopy
      refine ⟨H', φ', ψ', ?_, hsim', hval', hb', hlen', hsub, hsubS, hreach, haddr⟩
      rw [hcons]; simp only [placeArr, inPlace, uniqueBody, hc]; rw [← hcons]; exact hpl

/-- **Unified 1-bit CoW `pop` `evalArr` backward simulation (`sh = true`, `len ≥ 2`, ANY `rc ≥ 1`).** -/
theorem simHeap_pop_cow_backward {H : Heap false} {st st₁ st₂ : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)} {ext : Nat → Nat}
    {l rc a aNew : Nat} {b : Body} {pb : PhysBody}
    {lc : Option (IxCC.Fir.CtorInfo × IxCC.Fir.CtorInfo)}
    (hsim : SimHeap H st φ ψ)
    (hc : H.cell? l = some (.live rc .dyn b))
    (hφl : φ l = some a)
    (hcellA : st.cells[a]? = some (.live true pb))
    (hbKey : b.ctor.key = .arr)
    (hlen2 : 2 ≤ b.fields.length)
    (hb : Balance H ext [.loc l])
    (hmark : st.markSharedList pb.fields.dropLast = st₁)
    (hallocPhys : st₁.allocCell (physArrBody pb.fields.dropLast) = (aNew, st₂)) :
    ∃ H' φ' ψ',
      evalArr H .pop [.loc l] lc = .ok (.loc H.size, H') ∧
      SimHeap H' st₂ φ' ψ' ∧
      ValRel φ' (.loc H.size) (.ptr aNew) ∧
      Balance H' ext [.loc H.size] ∧
      st₂.cells.length = st.cells.length + 1 ∧
      (∀ k x, k < H.size → φ' k = some x → φ k = some x) ∧
      (∀ k opt, ψ' k = some opt → ψ k = some opt) ∧
      ReachablePreserved H H' ext ∧
      (∀ k, ReachableFrom H ext (.loc k) → φ' k = φ k) := by
  obtain ⟨H', φ', ψ', hpl, hsim', hval', hb', hlen', hsub, hsubS, hreach, haddr⟩ :=
    simHeap_pop_cow_placeArr_backward hsim hc hφl hcellA hlen2 hb hmark hallocPhys
  have hev : evalArr H .pop [.loc l] lc = .ok (.loc H.size, H') := by
    have hmapDL : (b.fields.map PVal.val).dropLast = b.fields.dropLast.map .val :=
      (List.map_dropLast ..).symm
    have hpm : ∀ xs : List RVal, pvals (xs.map .val) = some xs := by
      intro xs; induction xs with | nil => rfl | cons x xs ih => simp [pvals, ih]
    simp only [evalArr, List.map, IxCC.Src.ArrOp.eval, pmodel, PVal.asArr, RVal.asArr_loc,
      hc, hbKey, natCellAt, and_self, ↓reduceIte, Option.map_some, hmapDL, hpm]
    exact hpl
  exact ⟨H', φ', ψ', hev, hsim', hval', hb', hlen', hsub, hsubS, hreach, haddr⟩

/-! ## 12. Physical Value Model Correspondence (`simHeap_arr_asArr`, `simHeap_arr_asList`) -/

/-- Value relation between pending `Own.PVal` and physical `PhysPVal`. -/
inductive PValRel (φ : Nat → Option Nat) : PVal → PhysPVal → Prop where
  | val {v : RVal} {pv : PhysVal} (h : ValRel φ v pv) : PValRel φ (.val v) (.val pv)
  | arr {xs : List PVal} {ys : List PhysPVal}
      (h : IxCC.Sem.Forall2 (PValRel φ) xs ys) : PValRel φ (.arr xs) (.arr ys)
  | list {xs : List PVal} {ys : List PhysPVal}
      (h : IxCC.Sem.Forall2 (PValRel φ) xs ys) : PValRel φ (.list xs) (.list ys)

theorem forall2_iff_listForall₂ {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} :
    IxCC.Sem.Forall2 R xs ys ↔ List.Forall₂ R xs ys := by
  constructor
  · intro h; induction h with | nil => exact .nil | cons hab _ ih => exact .cons hab ih
  · intro h; induction h with | nil => exact .nil | cons hab _ ih => exact .cons hab ih

/-- Exact bidirectional correspondence between reading an array from `Own.Heap false`
(`RVal.asArr`) and from `PhysState` (`PhysVal.asArr`) under `SimHeap` and `ValRel`. -/
theorem simHeap_arr_asArr {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)} {v : RVal} {pv : PhysVal}
    (hsim : SimHeap H st φ ψ) (hv : ValRel φ v pv) :
    (∀ fs, v.asArr H = some fs →
      ∃ pfs, pv.asArr st = some pfs ∧ List.Forall₂ (ValRel φ) fs pfs) ∧
    (∀ pfs, pv.asArr st = some pfs →
      ∃ fs, v.asArr H = some fs ∧ List.Forall₂ (ValRel φ) fs pfs) := by
  constructor
  · intro fs h
    cases v with
    | lit _ | erased => simp [RVal.asArr] at h
    | ctor0 c =>
      have hpv : pv = .imm (.ctor0 c) := hv.imm_eq rfl; subst hpv
      simp only [RVal.asArr] at h
      split at h
      · next hc => cases h; exact ⟨[], by simp [PhysVal.asArr, hc], .nil⟩
      · cases h
    | loc l =>
      obtain ⟨a, rfl, hφl⟩ := ValRel.loc_iff.mp hv
      obtain ⟨rc, b, hc⟩ := hsim.only_live_val l a hφl
      obtain ⟨_, pb, _, _, hcell, ⟨hctor, hfields⟩, _⟩ := hsim.live_at hc hφl
      simp only [RVal.asArr, hc] at h
      split at h
      · next hkey => cases h; exact ⟨pb.fields, by simp [PhysVal.asArr, hcell, hctor, hkey], hfields⟩
      · cases h
  · intro pfs h
    cases pv with
    | imm w =>
      cases w with
      | lit _ | erased | loc _ => simp [PhysVal.asArr] at h
      | ctor0 c =>
        have hvEq : v = .ctor0 c := by
          cases v <;> simp [ValRel] at hv; exact congrArg RVal.ctor0 hv.symm
        subst hvEq
        simp only [PhysVal.asArr] at h
        split at h
        · next hc => cases h; exact ⟨[], by simp [RVal.asArr, hc], .nil⟩
        · cases h
    | ptr a =>
      have hvLoc : ∃ l, v = .loc l ∧ φ l = some a := by
        cases v <;> simp [ValRel] at hv; exact ⟨_, rfl, hv⟩
      obtain ⟨l, rfl, hφl⟩ := hvLoc
      obtain ⟨rc, b, hc⟩ := hsim.only_live_val l a hφl
      obtain ⟨_, pb, _, _, hcell, ⟨hctor, hfields⟩, _⟩ := hsim.live_at hc hφl
      simp only [PhysVal.asArr, hcell] at h
      split at h
      · next hkey => cases h; exact ⟨b.fields, by simp [RVal.asArr, hc, ← hctor, hkey], hfields⟩
      · cases h

private theorem forall₂_pair_left {α β : Type} {R : α → β → Prop} {a₁ a₂ : α} {ys : List β}
    (h : List.Forall₂ R [a₁, a₂] ys) : ∃ b₁ b₂, ys = [b₁, b₂] ∧ R a₁ b₁ ∧ R a₂ b₂ := by
  cases h with
  | cons h1 hrest => cases hrest with | cons h2 hnil => cases hnil with | nil => exact ⟨_, _, rfl, h1, h2⟩

private theorem forall₂_pair_right {α β : Type} {R : α → β → Prop} {xs : List α} {b₁ b₂ : β}
    (h : List.Forall₂ R xs [b₁, b₂]) : ∃ a₁ a₂, xs = [a₁, a₂] ∧ R a₁ b₁ ∧ R a₂ b₂ := by
  cases h with
  | cons h1 hrest => cases hrest with | cons h2 hnil => cases hnil with | nil => exact ⟨_, _, rfl, h1, h2⟩

/-- Fuel-indexed bidirectional correspondence between `RVal.asListAux` and `PhysVal.asListAux`. -/
theorem simHeap_arr_asListAux {nilC consC : IxCC.Fir.CtorInfo}
    {H : Heap false} {st : PhysState} {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)}
    (hsim : SimHeap H st φ ψ) :
    ∀ (k : Nat) {v : RVal} {pv : PhysVal}, ValRel φ v pv →
      (∀ fs, RVal.asListAux nilC consC H k v = some fs →
        ∃ pfs, PhysVal.asListAux nilC consC st k pv = some pfs ∧ List.Forall₂ (ValRel φ) fs pfs) ∧
      (∀ pfs, PhysVal.asListAux nilC consC st k pv = some pfs →
        ∃ fs, RVal.asListAux nilC consC H k v = some fs ∧ List.Forall₂ (ValRel φ) fs pfs)
  | 0, v, pv, hv => by
    constructor
    · intro fs h
      cases v with
      | lit _ | erased | loc _ => simp [RVal.asListAux] at h
      | ctor0 c =>
        have hpv : pv = .imm (.ctor0 c) := hv.imm_eq rfl; subst hpv
        simp only [RVal.asListAux] at h
        split at h
        · next heq => cases h; exact ⟨[], by simp [PhysVal.asListAux, heq], .nil⟩
        · cases h
    · intro pfs h
      cases pv with
      | ptr _ => simp [PhysVal.asListAux] at h
      | imm w =>
        cases w with
        | lit _ | erased | loc _ => simp [PhysVal.asListAux] at h
        | ctor0 c =>
          have hvEq : v = .ctor0 c := by cases v <;> simp [ValRel] at hv; exact congrArg RVal.ctor0 hv.symm
          subst hvEq
          simp only [PhysVal.asListAux] at h
          split at h
          · next heq => cases h; exact ⟨[], by simp [RVal.asListAux, heq], .nil⟩
          · cases h
  | k + 1, v, pv, hv => by
    constructor
    · intro fs h
      cases v with
      | lit _ | erased => simp [RVal.asListAux] at h
      | ctor0 c =>
        have hpv : pv = .imm (.ctor0 c) := hv.imm_eq rfl; subst hpv
        simp only [RVal.asListAux] at h
        split at h
        · next heq => cases h; exact ⟨[], by simp [PhysVal.asListAux, heq], .nil⟩
        · cases h
      | loc l =>
        obtain ⟨a, rfl, hφl⟩ := ValRel.loc_iff.mp hv
        obtain ⟨rc, b, hc⟩ := hsim.only_live_val l a hφl
        obtain ⟨_, pb, _, _, hcell, ⟨hctor, hfields⟩, _⟩ := hsim.live_at hc hφl
        simp only [RVal.asListAux, hc] at h
        have hlenEq : b.fields.length = pb.fields.length := hfields.length_eq
        have hemptyIff : b.fields.isEmpty = pb.fields.isEmpty := by
          cases hb0 : b.fields <;> cases hpb0 : pb.fields <;> simp_all
        split at h
        · next hnil =>
          cases h; exact ⟨[], by simp [PhysVal.asListAux, hcell, hctor, ← hemptyIff, hnil], .nil⟩
        · next hnil =>
          split at h
          · next hcons =>
            cases hbf : b.fields with
            | nil => simp [hbf] at h
            | cons hd tl0 =>
              cases tl0 with
              | nil => simp [hbf] at h
              | cons tl rest =>
                cases rest with
                | cons _ _ => simp [hbf] at h
                | nil =>
                  simp only [hbf] at h
                  cases hfs' : RVal.asListAux nilC consC H k tl with
                  | none => simp [hfs'] at h
                  | some fs' =>
                    simp only [hfs', Option.map_some, Option.some.injEq] at h
                    subst h
                    rw [hbf] at hfields
                    obtain ⟨phd, ptl, hpbf, hhd, htl⟩ := forall₂_pair_left hfields
                    obtain ⟨pfs', hpfs', hfor'⟩ := (simHeap_arr_asListAux hsim k htl).1 fs' hfs'
                    exact ⟨phd :: pfs', by simp [PhysVal.asListAux, hcell, hctor, hcons, hpbf, hpfs'],
                      .cons hhd hfor'⟩
          · cases h
    · intro pfs h
      cases pv with
      | imm w =>
        cases w with
        | lit _ | erased | loc _ => simp [PhysVal.asListAux] at h
        | ctor0 c =>
          have hvEq : v = .ctor0 c := by cases v <;> simp [ValRel] at hv; exact congrArg RVal.ctor0 hv.symm
          subst hvEq
          simp only [PhysVal.asListAux] at h
          split at h
          · next heq => cases h; exact ⟨[], by simp [RVal.asListAux, heq], .nil⟩
          · cases h
      | ptr a =>
        have hvLoc : ∃ l, v = .loc l ∧ φ l = some a := by
          cases v <;> simp [ValRel] at hv; exact ⟨_, rfl, hv⟩
        obtain ⟨l, rfl, hφl⟩ := hvLoc
        obtain ⟨rc, b, hc⟩ := hsim.only_live_val l a hφl
        obtain ⟨_, pb, _, _, hcell, ⟨hctor, hfields⟩, _⟩ := hsim.live_at hc hφl
        simp only [PhysVal.asListAux, hcell] at h
        have hlenEq : b.fields.length = pb.fields.length := hfields.length_eq
        have hemptyIff : b.fields.isEmpty = pb.fields.isEmpty := by
          cases hb0 : b.fields <;> cases hpb0 : pb.fields <;> simp_all
        split at h
        · next hnil =>
          cases h; exact ⟨[], by simp [RVal.asListAux, hc, ← hctor, hemptyIff, hnil], .nil⟩
        · next hnil =>
          split at h
          · next hcons =>
            cases hpbf : pb.fields with
            | nil => simp [hpbf] at h
            | cons phd ptl0 =>
              cases ptl0 with
              | nil => simp [hpbf] at h
              | cons ptl prest =>
                cases prest with
                | cons _ _ => simp [hpbf] at h
                | nil =>
                  simp only [hpbf] at h
                  cases hpfs' : PhysVal.asListAux nilC consC st k ptl with
                  | none => simp [hpfs'] at h
                  | some pfs' =>
                    simp only [hpfs', Option.map_some, Option.some.injEq] at h
                    subst h
                    rw [hpbf] at hfields
                    obtain ⟨hd, tl, hbf, hhd, htl⟩ := forall₂_pair_right hfields
                    obtain ⟨fs', hfs', hfor'⟩ := (simHeap_arr_asListAux hsim k htl).2 pfs' hpfs'
                    exact ⟨hd :: fs', by simp [RVal.asListAux, hc, ← hctor, hcons, hbf, hfs'],
                      .cons hhd hfor'⟩
          · cases h

theorem rval_asListAux_fuel_mono {nilC consC : IxCC.Fir.CtorInfo} {H : Heap false} :
    ∀ {k₁ k₂ : Nat} {v : RVal} {fs : List RVal},
      RVal.asListAux nilC consC H k₁ v = some fs → k₁ ≤ k₂ →
      RVal.asListAux nilC consC H k₂ v = some fs
  | _, _, .ctor0 _, _, h, _ => by simpa [RVal.asListAux] using h
  | _, _, .lit _, _, h, _ => by simp [RVal.asListAux] at h
  | _, _, .erased, _, h, _ => by simp [RVal.asListAux] at h
  | 0, _, .loc _, _, h, _ => by simp [RVal.asListAux] at h
  | k₁ + 1, k₂, .loc l, fs, h, hle => by
    obtain ⟨k₂', rfl⟩ : ∃ k, k₂ = k + 1 := ⟨k₂ - 1, by omega⟩
    simp only [RVal.asListAux] at h ⊢
    cases hc : H.cell? l with
    | none => simp [hc] at h
    | some c =>
      simp only [hc] at h ⊢
      cases c with
      | dead => simp at h
      | live rc m b =>
        simp only [] at h ⊢
        split at h
        · simp [*] at h ⊢
        · split at h
          · cases hbf : b.fields with
            | nil => simp [hbf] at h
            | cons hd tl0 =>
              cases tl0 with
              | nil => simp [hbf] at h
              | cons tl rest =>
                cases rest with
                | cons _ _ => simp [hbf] at h
                | nil =>
                  simp only [hbf, Option.map_eq_some_iff] at h
                  obtain ⟨fs', hfs', rfl⟩ := h
                  have hmono := rval_asListAux_fuel_mono hfs' (by omega : k₁ ≤ k₂')
                  simp [*]
          · simp [*] at h

private theorem nodup_length_le_of_lt :
    ∀ {n : Nat} {xs : List Nat}, xs.Nodup → (∀ x ∈ xs, x < n) → xs.length ≤ n
  | 0, xs, _, hlt => by
    cases xs with
    | nil => exact Nat.le_refl 0
    | cons x _ => exact absurd (hlt x List.mem_cons_self) (Nat.not_lt_zero x)
  | n + 1, xs, hnd, hlt => by
    by_cases hmem : n ∈ xs
    · have hnd' : (xs.erase n).Nodup := hnd.erase n
      have hnotMem : n ∉ xs.erase n := List.Nodup.not_mem_erase hnd
      have hlt' : ∀ x ∈ xs.erase n, x < n := by
        intro x hx
        have hlt1 := hlt x (List.mem_of_mem_erase hx)
        have hne : x ≠ n := fun he => hnotMem (he ▸ hx)
        omega
      have ih := nodup_length_le_of_lt hnd' hlt'
      have hlen := List.length_erase_of_mem hmem
      omega
    · have hlt' : ∀ x ∈ xs, x < n := by
        intro x hx
        have hlt1 := hlt x hx
        have hne : x ≠ n := fun he => hmem (he ▸ hx)
        omega
      exact Nat.le_trans (nodup_length_le_of_lt hnd hlt') (Nat.le_succ n)

private theorem asListAux_visited_of_heapOk {nilC consC : IxCC.Fir.CtorInfo}
    {H : Heap false} {st : PhysState} {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)}
    (hsim : SimHeap H st φ ψ) (hok : HeapOk H) :
    ∀ (k : Nat) {v : RVal} {pv : PhysVal} {fs : List RVal},
      ValRel φ v pv → RVal.asListAux nilC consC H k v = some fs →
      ∃ visited : List Nat,
        visited.Nodup ∧
        (∀ x ∈ visited, ∃ ax, φ x = some ax) ∧
        (∀ l, v = .loc l → ∀ x ∈ visited, x ≤ l) ∧
        (v.isImm = true → visited = []) ∧
        RVal.asListAux nilC consC H visited.length v = some fs
  | 0, v, _, fs, _, h => by
    cases v with
    | lit _ | erased | loc _ => simp [RVal.asListAux] at h
    | ctor0 c => exact ⟨[], List.nodup_nil, (fun _ hx => by cases hx),
        (fun _ hl => by cases hl), (fun _ => rfl), h⟩
  | k + 1, v, pv, fs, hv, h => by
    cases v with
    | lit _ | erased => simp [RVal.asListAux] at h
    | ctor0 c =>
      exact ⟨[], List.nodup_nil, (fun _ hx => by cases hx),
        (fun _ hl => by cases hl), (fun _ => rfl), by simpa [RVal.asListAux] using h⟩
    | loc l =>
      obtain ⟨a, rfl, hφl⟩ := ValRel.loc_iff.mp hv
      obtain ⟨rc, b, hc⟩ := hsim.only_live_val l a hφl
      obtain ⟨_, pb, _, _, _, ⟨_, hfields⟩, _⟩ := hsim.live_at hc hφl
      simp only [RVal.asListAux, hc] at h
      split at h
      · next hnil =>
        cases h
        refine ⟨[l], List.nodup_singleton l, ?_, ?_, fun hi => by simp [RVal.isImm] at hi, ?_⟩
        · intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact ⟨a, hφl⟩
        · intro l₀ hl₀ x hx; cases hl₀; simp only [List.mem_singleton] at hx; subst hx; exact Nat.le_refl _
        · simp [RVal.asListAux, hc, hnil]
      · next hnil =>
        split at h
        · next hcons =>
          cases hbf : b.fields with
          | nil => simp [hbf] at h
          | cons hd tl0 =>
            cases tl0 with
            | nil => simp [hbf] at h
            | cons tl rest =>
              cases rest with
              | cons _ _ => simp [hbf] at h
              | nil =>
                simp only [hbf] at h
                cases hfs' : RVal.asListAux nilC consC H k tl with
                | none => simp [hfs'] at h
                | some fs' =>
                  simp only [hfs', Option.map_some, Option.some.injEq] at h
                  subst h
                  rw [hbf] at hfields
                  obtain ⟨_, _, _, _, htl⟩ := forall₂_pair_left hfields
                  obtain ⟨vis', hnd', hmap', hle', himm', hrun'⟩ :=
                    asListAux_visited_of_heapOk hsim hok k htl hfs'
                  have hltL : ∀ x ∈ vis', x < l := by
                    intro x hx
                    cases tl with
                    | loc l' =>
                      have hl'lt : l' < l := (hok l rc .dyn b hc).2.2.2.2 l' (by simp [hbf])
                      have hxle : x ≤ l' := hle' l' rfl x hx
                      omega
                    | lit _ | ctor0 _ | erased =>
                      rw [himm' rfl] at hx; cases hx
                  have hnotMem : l ∉ vis' := fun hm => Nat.lt_irrefl l (hltL l hm)
                  refine ⟨l :: vis', List.nodup_cons.mpr ⟨hnotMem, hnd'⟩, ?_, ?_,
                    fun hi => by simp [RVal.isImm] at hi, ?_⟩
                  · intro x hx
                    rcases List.mem_cons.mp hx with rfl | hx
                    · exact ⟨a, hφl⟩
                    · exact hmap' x hx
                  · intro l₀ hl₀ x hx
                    cases hl₀
                    rcases List.mem_cons.mp hx with rfl | hx
                    · exact Nat.le_refl _
                    · exact Nat.le_of_lt (hltL x hx)
                  · simp [List.length_cons, RVal.asListAux, hc, hcons, hbf, hrun']
        · cases h

private theorem filterMap_length_eq {α β : Type} (f : α → Option β) :
    ∀ {xs : List α}, (∀ x ∈ xs, ∃ y, f x = some y) → (xs.filterMap f).length = xs.length
  | [], _ => rfl
  | x :: xs, h => by
    obtain ⟨y, hy⟩ := h x List.mem_cons_self
    simp only [List.filterMap_cons, hy, List.length_cons]
    exact congrArg Nat.succ (filterMap_length_eq f fun z hz => h z (List.mem_cons_of_mem _ hz))

private theorem filterMap_nodup_of_inj {α β : Type} (f : α → Option β)
    (hinj : ∀ x₁ x₂ y, f x₁ = some y → f x₂ = some y → x₁ = x₂) :
    ∀ {xs : List α}, xs.Nodup → (xs.filterMap f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    obtain ⟨hnotX, hndXs⟩ := List.nodup_cons.mp hnd
    simp only [List.filterMap_cons]
    cases hx : f x with
    | none => exact filterMap_nodup_of_inj f hinj hndXs
    | some y =>
      refine List.nodup_cons.mpr ⟨?_, filterMap_nodup_of_inj f hinj hndXs⟩
      intro hmem
      obtain ⟨z, hzMem, hzEq⟩ := List.mem_filterMap.mp hmem
      exact hnotX ((hinj x z y hx hzEq) ▸ hzMem)

theorem simHeap_arr_asList_of_aux {nilC consC : IxCC.Fir.CtorInfo}
    {H : Heap false} {st : PhysState} {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)}
    {k : Nat} {v : RVal} {pv : PhysVal} {fs : List RVal}
    (hsim : SimHeap H st φ ψ) (hok : HeapOk H) (hv : ValRel φ v pv)
    (haux : RVal.asListAux nilC consC H k v = some fs) :
    v.asList nilC consC H = some fs ∧
    ∃ pfs, pv.asList nilC consC st = some pfs ∧ List.Forall₂ (ValRel φ) fs pfs := by
  obtain ⟨vis, hnd, hmap, _, _, hrun⟩ := asListAux_visited_of_heapOk hsim hok k hv haux
  have hltH : ∀ x ∈ vis, x < H.size := by
    intro x hx; obtain ⟨ax, hφx⟩ := hmap x hx; exact hsim.lt_size hφx
  have hlenH : vis.length ≤ H.size := nodup_length_le_of_lt hnd hltH
  have hlenAddrs : (vis.filterMap φ).length = vis.length := filterMap_length_eq φ hmap
  have hndAddrs : (vis.filterMap φ).Nodup := filterMap_nodup_of_inj φ hsim.inj_val hnd
  have hltAddrs : ∀ a ∈ vis.filterMap φ, a < st.cells.length := by
    intro a ha; obtain ⟨x, _, hφx⟩ := List.mem_filterMap.mp ha; exact hsim.addr_lt_length hφx
  have hlenSt : vis.length ≤ st.cells.length := by
    rw [← hlenAddrs]; exact nodup_length_le_of_lt hndAddrs hltAddrs
  have hRval : v.asList nilC consC H = some fs :=
    rval_asListAux_fuel_mono hrun (by omega : vis.length ≤ H.size + 1)
  have hRvalSt : RVal.asListAux nilC consC H (st.cells.length + 1) v = some fs :=
    rval_asListAux_fuel_mono hrun (by omega : vis.length ≤ st.cells.length + 1)
  exact ⟨hRval, (simHeap_arr_asListAux hsim (st.cells.length + 1) hv).1 fs hRvalSt⟩

/-- Exact bidirectional correspondence between reading a boxed `List` from `Own.Heap false`
(`RVal.asList`) and from `PhysState` (`PhysVal.asList`) under `SimHeap`, `HeapOk`, and `ValRel`. -/
theorem simHeap_arr_asList {nilC consC : IxCC.Fir.CtorInfo}
    {H : Heap false} {st : PhysState} {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)}
    {v : RVal} {pv : PhysVal}
    (hsim : SimHeap H st φ ψ) (hok : HeapOk H) (hv : ValRel φ v pv) :
    (∀ fs, v.asList nilC consC H = some fs →
      ∃ pfs, pv.asList nilC consC st = some pfs ∧ List.Forall₂ (ValRel φ) fs pfs) ∧
    (∀ pfs, pv.asList nilC consC st = some pfs →
      ∃ fs, v.asList nilC consC H = some fs ∧ List.Forall₂ (ValRel φ) fs pfs) := by
  constructor
  · intro fs h; exact (simHeap_arr_asList_of_aux hsim hok hv h).2
  · intro pfs h
    obtain ⟨fs, hfsAux, hfor⟩ := (simHeap_arr_asListAux hsim (st.cells.length + 1) hv).2 pfs h
    exact ⟨fs, (simHeap_arr_asList_of_aux hsim hok hv hfsAux).1, hfor⟩

/-- Forward `ModelRel` between `pmodel H lc` and `physPModel st lc` under `PValRel φ`. -/
theorem simHeap_pmodel_rel_forward {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)}
    (hsim : SimHeap H st φ ψ) (hok : HeapOk H)
    (lc : Option (IxCC.Fir.CtorInfo × IxCC.Fir.CtorInfo)) :
    IxCC.Sem.ModelRel (pmodel H lc) (physPModel st lc) (PValRel φ) where
  nat n := .val rfl
  asNat := by
    intro v w n hrel hnat
    cases hrel with
    | val hv =>
      rename_i rv pv
      cases rv with
      | lit l =>
        cases l with
        | nat m =>
          simp only [pmodel, PVal.asNat, Option.some.injEq] at hnat
          subst hnat
          have hpv : _ = PhysVal.imm (.lit (.nat m)) := hv.imm_eq rfl
          subst hpv; rfl
        | str _ => simp [pmodel, PVal.asNat] at hnat
      | loc _ | ctor0 _ | erased => simp [pmodel, PVal.asNat] at hnat
    | arr _ | list _ => simp [pmodel, PVal.asNat] at hnat
  arr h := .arr h
  asArr := by
    intro v w xs hrel harr
    cases hrel with
    | arr h =>
      simp only [pmodel, PVal.asArr, Option.some.injEq] at harr
      subst harr; exact ⟨_, rfl, h⟩
    | list _ => simp [pmodel, PVal.asArr] at harr
    | val hv =>
      simp only [pmodel, PVal.asArr, Option.map_eq_some_iff] at harr
      obtain ⟨fs, hfs, rfl⟩ := harr
      obtain ⟨pfs, hpfs, hfor⟩ := (simHeap_arr_asArr hsim hv).1 fs hfs
      refine ⟨pfs.map .val, by simp [physPModel, PhysPVal.asArr, hpfs], ?_⟩
      clear hpfs hfs hv
      induction hfor with
      | nil => exact .nil
      | cons hab _ ih => exact .cons (.val hab) ih
  list h := by cases lc with | none => exact .val rfl | some _ => exact .list h
  asList := by
    intro v w xs hrel hlist
    cases lc with
    | none => simp [pmodel] at hlist
    | some nc =>
      obtain ⟨nilC, consC⟩ := nc
      cases hrel with
      | list h =>
        simp only [pmodel, PVal.asList, Option.some.injEq] at hlist
        subst hlist; exact ⟨_, rfl, h⟩
      | arr _ => simp [pmodel, PVal.asList] at hlist
      | val hv =>
        simp only [pmodel, PVal.asList, Option.map_eq_some_iff] at hlist
        obtain ⟨fs, hfs, rfl⟩ := hlist
        obtain ⟨pfs, hpfs, hfor⟩ := (simHeap_arr_asList hsim hok hv).1 fs hfs
        refine ⟨pfs.map .val, by simp [physPModel, PhysPVal.asList, hpfs], ?_⟩
        clear hpfs hfs hv
        induction hfor with
        | nil => exact .nil
        | cons hab _ ih => exact .cons (.val hab) ih

/-- Backward `ModelRel` between `physPModel st lc` and `pmodel H lc` under swapped `PValRel φ`. -/
theorem simHeap_pmodel_rel_backward {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)}
    (hsim : SimHeap H st φ ψ) (hok : HeapOk H)
    (lc : Option (IxCC.Fir.CtorInfo × IxCC.Fir.CtorInfo)) :
    IxCC.Sem.ModelRel (physPModel st lc) (pmodel H lc) (fun pw w => PValRel φ w pw) where
  nat n := .val rfl
  asNat := by
    intro pw w n hrel hnat
    cases hrel with
    | val hv =>
      rename_i rv pv
      cases pv with
      | ptr _ => simp [physPModel, PhysPVal.asNat] at hnat
      | imm u =>
        cases u with
        | lit l =>
          cases l with
          | nat m =>
            simp only [physPModel, PhysPVal.asNat, Option.some.injEq] at hnat
            subst hnat
            have hrv : rv = .lit (.nat m) := by
              cases rv <;> simp [ValRel] at hv; exact congrArg RVal.lit hv.symm
            subst hrv; rfl
          | str _ => simp [physPModel, PhysPVal.asNat] at hnat
        | loc _ | ctor0 _ | erased => simp [physPModel, PhysPVal.asNat] at hnat
    | arr _ | list _ => simp [physPModel, PhysPVal.asNat] at hnat
  arr h := by
    refine .arr ?_; induction h with | nil => exact .nil | cons hab _ ih => exact .cons hab ih
  asArr := by
    intro pw w pxs hrel harr
    cases hrel with
    | arr h =>
      simp only [physPModel, PhysPVal.asArr, Option.some.injEq] at harr
      subst harr
      refine ⟨_, rfl, ?_⟩
      induction h with | nil => exact .nil | cons hab _ ih => exact .cons hab ih
    | list _ => simp [physPModel, PhysPVal.asArr] at harr
    | val hv =>
      simp only [physPModel, PhysPVal.asArr, Option.map_eq_some_iff] at harr
      obtain ⟨pfs, hpfs, rfl⟩ := harr
      obtain ⟨fs, hfs, hfor⟩ := (simHeap_arr_asArr hsim hv).2 pfs hpfs
      refine ⟨fs.map .val, by simp [pmodel, PVal.asArr, hfs], ?_⟩
      clear hpfs hfs hv
      induction hfor with
      | nil => exact .nil
      | cons hab _ ih => exact .cons (.val hab) ih
  list h := by
    cases lc with
    | none => exact .val rfl
    | some _ =>
      refine .list ?_; induction h with | nil => exact .nil | cons hab _ ih => exact .cons hab ih
  asList := by
    intro pw w pxs hrel hlist
    cases lc with
    | none => simp [physPModel] at hlist
    | some nc =>
      obtain ⟨nilC, consC⟩ := nc
      cases hrel with
      | list h =>
        simp only [physPModel, PhysPVal.asList, Option.some.injEq] at hlist
        subst hlist
        refine ⟨_, rfl, ?_⟩
        induction h with | nil => exact .nil | cons hab _ ih => exact .cons hab ih
      | arr _ => simp [physPModel, PhysPVal.asList] at hlist
      | val hv =>
        simp only [physPModel, PhysPVal.asList, Option.map_eq_some_iff] at hlist
        obtain ⟨pfs, hpfs, rfl⟩ := hlist
        obtain ⟨fs, hfs, hfor⟩ := (simHeap_arr_asList hsim hok hv).2 pfs hpfs
        refine ⟨fs.map .val, by simp [pmodel, PVal.asList, hfs], ?_⟩
        clear hpfs hfs hv
        induction hfor with
        | nil => exact .nil
        | cons hab _ ih => exact .cons (.val hab) ih

/-! ## 13. End-to-End 1-Bit `evalArr` Simulation (`simHeap_evalArr`, `simHeap_evalArr_backward`) -/

private theorem physPvals_map (pus : List PhysVal) : physPvals (pus.map .val) = some pus := by
  induction pus with
  | nil => rfl
  | cons u us ih => simp [physPvals, ih]

private theorem forall2_pvalRel_val_left {φ : Nat → Option Nat} :
    ∀ {us : List RVal} {pps : List PhysPVal},
      IxCC.Sem.Forall2 (PValRel φ) (us.map .val) pps →
      ∃ pus, pps = pus.map .val ∧ List.Forall₂ (ValRel φ) us pus
  | [], [], .nil => ⟨[], rfl, .nil⟩
  | _ :: _, _ :: _, .cons hxy hrest => by
    cases hxy with
    | val hv =>
      obtain ⟨pus, rfl, hfor⟩ := forall2_pvalRel_val_left hrest
      exact ⟨_ :: pus, rfl, .cons hv hfor⟩

private theorem uniqueBody_backward {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)} {l a : Nat} {pb : PhysBody}
    (hsim : SimHeap H st φ ψ) (hφl : φ l = some a)
    (hpu : st.uniqueBody a = some pb) :
    ∃ b, uniqueBody H l = some b ∧ BodyRel φ b pb := by
  obtain ⟨rc, b₀, hc⟩ := hsim.only_live_val l a hφl
  obtain ⟨sh, pb₀, _, _, hcell, hbody, huniq⟩ := hsim.live_at hc hφl
  simp only [PhysState.uniqueBody, hcell] at hpu
  cases sh with
  | true => simp at hpu
  | false =>
    simp only [Option.some.injEq] at hpu
    subst hpu
    have hrc1 : rc = 1 := huniq rfl
    subst hrc1
    exact ⟨b₀, by simp [uniqueBody, hc], hbody⟩

/-- Backward soundness of 1-bit `PhysState.inPlace`: whenever physical `inPlace` returns `some a`
(meaning `shared = false`), logical `Own.Plain.inPlace` MUST also return `some (l, removed)`
with `φ l = some a`! (The converse need not hold under false sharing, where physical safely falls
back to `placeCopy`.) -/
theorem simHeap_inPlace_backward {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)} {op : IxCC.Src.ArrOp}
    {vs : List RVal} {pvs : List PhysVal} {a : Nat}
    (hsim : SimHeap H st φ ψ) (hvs : List.Forall₂ (ValRel φ) vs pvs)
    (hpin : st.inPlace op pvs = some a) :
    ∃ l removed, φ l = some a ∧ inPlace H op vs = some (l, removed) := by
  cases op with
  | set =>
    cases hvs with
    | nil => simp [PhysState.inPlace] at hpin
    | cons h0 hrest1 =>
      cases hrest1 with
      | nil => simp [PhysState.inPlace] at hpin
      | cons h1 hrest2 =>
        cases hrest2 with
        | nil => simp [PhysState.inPlace] at hpin
        | cons h2 hrest3 =>
          cases hrest3 with
          | cons _ _ => simp [PhysState.inPlace] at hpin
          | nil =>
            rename_i v0 pv0 v1 pv1 v2 pv2
            cases pv0 with
            | imm _ => simp [PhysState.inPlace] at hpin
            | ptr a' =>
              cases pv1 with
              | ptr _ => simp [PhysState.inPlace] at hpin
              | imm w1 =>
                cases w1 with
                | loc _ | ctor0 _ | erased => simp [PhysState.inPlace] at hpin
                | lit lit1 =>
                  cases lit1 with
                  | str _ => simp [PhysState.inPlace] at hpin
                  | nat i =>
                    have hv0 : ∃ l, v0 = .loc l ∧ φ l = some a' := by
                      cases v0 <;> simp [ValRel] at h0; exact ⟨_, rfl, h0⟩
                    obtain ⟨l, rfl, hφl⟩ := hv0
                    have hv1 : v1 = .lit (.nat i) := by
                      cases v1 <;> simp [ValRel] at h1; exact congrArg RVal.lit h1.symm
                    subst hv1
                    simp only [PhysState.inPlace] at hpin
                    cases hpu : st.uniqueBody a' with
                    | none => simp [hpu] at hpin
                    | some pb =>
                      simp only [hpu] at hpin
                      split at hpin
                      · next hilt =>
                        simp only [Option.some.injEq] at hpin; subst hpin
                        obtain ⟨b, hu, hbody⟩ := uniqueBody_backward hsim hφl hpu
                        have hiltB : i < b.fields.length := by rw [hbody.2.length_eq]; exact hilt
                        exact ⟨l, [b.fields[i]'hiltB], hφl,
                          by simp [inPlace, hu, List.getElem?_eq_getElem hiltB]⟩
                      · cases hpin
  | push =>
    cases hvs with
    | nil => simp [PhysState.inPlace] at hpin
    | cons h0 hrest1 =>
      cases hrest1 with
      | nil => simp [PhysState.inPlace] at hpin
      | cons h1 hrest2 =>
        cases hrest2 with
        | cons _ _ => simp [PhysState.inPlace] at hpin
        | nil =>
          rename_i v0 pv0 v1 pv1
          cases pv0 with
          | imm _ => simp [PhysState.inPlace] at hpin
          | ptr a' =>
            have hv0 : ∃ l, v0 = .loc l ∧ φ l = some a' := by
              cases v0 <;> simp [ValRel] at h0; exact ⟨_, rfl, h0⟩
            obtain ⟨l, rfl, hφl⟩ := hv0
            simp only [PhysState.inPlace] at hpin
            cases hpu : st.uniqueBody a' with
            | none => simp [hpu] at hpin
            | some pb =>
              simp only [hpu, Option.some.injEq] at hpin; subst hpin
              obtain ⟨b, hu, _⟩ := uniqueBody_backward hsim hφl hpu
              exact ⟨l, [], hφl, by simp [inPlace, hu]⟩
  | pop =>
    cases hvs with
    | nil => simp [PhysState.inPlace] at hpin
    | cons h0 hrest1 =>
      cases hrest1 with
      | cons _ _ => simp [PhysState.inPlace] at hpin
      | nil =>
        rename_i v0 pv0
        cases pv0 with
        | imm _ => simp [PhysState.inPlace] at hpin
        | ptr a' =>
          have hv0 : ∃ l, v0 = .loc l ∧ φ l = some a' := by
            cases v0 <;> simp [ValRel] at h0; exact ⟨_, rfl, h0⟩
          obtain ⟨l, rfl, hφl⟩ := hv0
          simp only [PhysState.inPlace] at hpin
          cases hpu : st.uniqueBody a' with
          | none => simp [hpu] at hpin
          | some pb =>
            simp only [hpu] at hpin
            split at hpin
            · next hpos =>
              simp only [Option.some.injEq] at hpin; subst hpin
              obtain ⟨b, hu, hbody⟩ := uniqueBody_backward hsim hφl hpu
              have hne : b.fields ≠ [] := by
                intro h; have hlen := hbody.2.length_eq; rw [h] at hlen; simp at hlen; omega
              exact ⟨l, [b.fields.getLast hne], hφl,
                by simp [inPlace, hu, List.getLast?_eq_some_getLast hne]⟩
            · cases hpin
  | get | size | empty | replicate | append | extract | copySlice | toList | ofList
  | toLimbs | ofLimbs =>
    simp [PhysState.inPlace] at hpin

private theorem inPlace_mapped {H : Heap false} {φ : Nat → Option Nat}
    {op : IxCC.Src.ArrOp} {vs : List RVal} {pvs : List PhysVal} {l : Nat} {removed : List RVal}
    (hvs : List.Forall₂ (ValRel φ) vs pvs) (hin : inPlace H op vs = some (l, removed)) :
    ∃ a, φ l = some a := by
  cases op with
  | set =>
    match vs, pvs, hvs, hin with
    | [.loc l', .lit (.nat i), _], [_, _, _], .cons h0 _, hin =>
      simp only [inPlace] at hin
      cases hu : uniqueBody H l' with
      | none => simp [hu] at hin
      | some b =>
        cases hf : b.fields[i]? with
        | none => simp [hu, hf] at hin
        | some old =>
          simp only [hu, hf, Option.some.injEq, Prod.mk.injEq] at hin
          obtain ⟨rfl, _⟩ := hin
          exact ⟨_, (ValRel.loc_iff.mp h0).choose_spec.2⟩
    | [], _, _, hin | [_], _, _, hin | [_, _], _, _, hin | _ :: _ :: _ :: _ :: _, _, _, hin =>
      simp [inPlace] at hin
    | [.lit _, _, _], _, _, hin | [.ctor0 _, _, _], _, _, hin | [.erased, _, _], _, _, hin =>
      simp [inPlace] at hin
    | [.loc _, .loc _, _], _, _, hin | [.loc _, .ctor0 _, _], _, _, hin
    | [.loc _, .erased, _], _, _, hin | [.loc _, .lit (.str _), _], _, _, hin =>
      simp [inPlace] at hin
  | push =>
    match vs, pvs, hvs, hin with
    | [.loc l', _], [_, _], .cons h0 _, hin =>
      simp only [inPlace] at hin
      cases hu : uniqueBody H l' with
      | none => simp [hu] at hin
      | some _ =>
        simp only [hu, Option.some.injEq, Prod.mk.injEq] at hin
        obtain ⟨rfl, _⟩ := hin
        exact ⟨_, (ValRel.loc_iff.mp h0).choose_spec.2⟩
    | [], _, _, hin | [_], _, _, hin | _ :: _ :: _ :: _, _, _, hin => simp [inPlace] at hin
    | [.lit _, _], _, _, hin | [.ctor0 _, _], _, _, hin | [.erased, _], _, _, hin =>
      simp [inPlace] at hin
  | pop =>
    match vs, pvs, hvs, hin with
    | [.loc l'], [_], .cons h0 _, hin =>
      simp only [inPlace] at hin
      cases hu : uniqueBody H l' with
      | none => simp [hu] at hin
      | some b =>
        cases hf : b.fields.getLast? with
        | none => simp [hu, hf] at hin
        | some _ =>
          simp only [hu, hf, Option.some.injEq, Prod.mk.injEq] at hin
          obtain ⟨rfl, _⟩ := hin
          exact ⟨_, (ValRel.loc_iff.mp h0).choose_spec.2⟩
    | [], _, _, hin | _ :: _ :: _, _, _, hin => simp [inPlace] at hin
    | [.lit _], _, _, hin | [.ctor0 _], _, _, hin | [.erased], _, _, hin =>
      simp [inPlace] at hin
  | get | size | empty | replicate | append | extract | copySlice | toList | ofList
  | toLimbs | ofLimbs =>
    simp [inPlace] at hin

private theorem asListAux_edgeCount_pos {nilC consC : IxCC.Fir.CtorInfo} {H : Heap false} :
    ∀ (fuel : Nat) {v : RVal} {fs : List RVal} {k : Nat},
      RVal.asListAux nilC consC H fuel v = some fs → RVal.loc k ∈ fs → 0 < edgeCount H k
  | _, .ctor0 _, _, _, h, hmem => by
    simp only [RVal.asListAux] at h
    split at h
    · cases h; cases hmem
    · cases h
  | _, .lit _, _, _, h, _ => by simp [RVal.asListAux] at h
  | _, .erased, _, _, h, _ => by simp [RVal.asListAux] at h
  | 0, .loc _, _, _, h, _ => by simp [RVal.asListAux] at h
  | fuel + 1, .loc l, fs, k, h, hmem => by
    simp only [RVal.asListAux] at h
    cases hc : H.cell? l with
    | none => simp [hc] at h
    | some c =>
      cases c with
      | dead => simp [hc] at h
      | live rc m b =>
        simp only [hc] at h
        split at h
        · cases h; cases hmem
        · split at h
          · cases hbf : b.fields with
            | nil => simp [hbf] at h
            | cons hd tl0 =>
              cases tl0 with
              | nil => simp [hbf] at h
              | cons tl rest =>
                cases rest with
                | cons _ _ => simp [hbf] at h
                | nil =>
                  simp only [hbf] at h
                  cases hfs' : RVal.asListAux nilC consC H fuel tl with
                  | none => simp [hfs'] at h
                  | some fs' =>
                    simp only [hfs', Option.map_some, Option.some.injEq] at h
                    subst h
                    rcases List.mem_cons.mp hmem with rfl | hmem'
                    · have hle := refsIn_fields_le hc k
                      have hpos : 0 < refsIn k b.fields := by
                        rw [hbf]; simp [refsIn]
                      omega
                    · exact asListAux_edgeCount_pos fuel hfs' hmem'
          · cases h

private theorem elemOrigin_canDup {H : Heap false} {ext : Nat → Nat}
    {lc : Option (IxCC.Fir.CtorInfo × IxCC.Fir.CtorInfo)} {op : IxCC.Src.ArrOp}
    {vs : List RVal} {u : RVal}
    (hb : Balance H ext (consumedVals (arrSig op).args vs))
    (hor : ElemOrigin H lc op vs u) : CanDup H u := by
  cases u with
  | lit _ | ctor0 _ | erased => trivial
  | loc k =>
    change 0 < dynCount H k
    have hbk := hb k
    rcases hor with hcm | ⟨a, _, _, fs, hfs, hmem⟩ | ⟨nilC, consC, _, l, _, _, fs, hfs, hmem⟩ | ⟨_, h⟩
    · have := refsIn_pos hcm; omega
    · cases a with
      | lit _ | erased => simp [RVal.asArr] at hfs
      | ctor0 c =>
        simp only [RVal.asArr] at hfs
        split at hfs
        · cases hfs; cases hmem
        · cases hfs
      | loc l =>
        simp only [RVal.asArr] at hfs
        cases hc : H.cell? l with
        | none => simp [hc] at hfs
        | some c =>
          cases c with
          | dead => simp [hc] at hfs
          | live rc m b =>
            simp only [hc] at hfs
            split at hfs
            · cases hfs
              have hle := refsIn_fields_le hc k
              have hp := refsIn_pos hmem
              omega
            · cases hfs
    · have hedge := asListAux_edgeCount_pos (H.size + 1) hfs hmem
      omega
    · cases h

private theorem map_pval_inj : ∀ {xs ys : List RVal}, xs.map PVal.val = ys.map PVal.val → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: _, _ :: _, h => by
    simp only [List.map_cons, List.cons.injEq, PVal.val.injEq] at h
    rw [h.1, map_pval_inj h.2]

private theorem dropLast_append_getLast : ∀ {xs : List RVal} {x : RVal},
    xs.getLast? = some x → xs.dropLast ++ [x] = xs
  | [], _, h => by cases h
  | [a], x, h => by simp only [List.getLast?_singleton, Option.some.injEq] at h; subst h; rfl
  | a :: b :: xs, x, h => by
    have h' : (b :: xs).getLast? = some x := h
    show a :: ((b :: xs).dropLast ++ [x]) = a :: b :: xs
    rw [dropLast_append_getLast h']

private theorem refsIn_set_eq (k : Nat) : ∀ {fs : List RVal} {i : Nat} {old : RVal} (v : RVal),
    fs[i]? = some old → refsIn k (fs.set i v) + refsIn k [old] = refsIn k fs + refsIn k [v]
  | [], _, _, _, h => by simp at h
  | _ :: _, 0, _, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    simp only [List.set_cons_zero, refsIn]; omega
  | _ :: fs, i + 1, _, v, h => by
    have ih := refsIn_set_eq k (fs := fs) (i := i) v (by simpa using h)
    simp only [List.set_cons_succ, refsIn] at ih ⊢; omega

private theorem inPlace_arr_spec {H : Heap false}
    {lc : Option (IxCC.Fir.CtorInfo × IxCC.Fir.CtorInfo)} {op : IxCC.Src.ArrOp}
    {vs us removed : List RVal} {l : Nat}
    (hin : inPlace H op vs = some (l, removed))
    (he : op.eval (pmodel H lc) (vs.map .val) = .ok (.arr (us.map .val))) :
    ∃ b others, H.cell? l = some (.live 1 .dyn b) ∧
      consumedVals (arrSig op).args vs = .loc l :: others ∧
      (∀ k, refsIn k (b.fields ++ others) = refsIn k (us ++ removed)) := by
  have hunique : ∀ {l₀ b₀}, uniqueBody H l₀ = some b₀ → H.cell? l₀ = some (.live 1 .dyn b₀) := by
    intro l₀ b₀ h; unfold uniqueBody at h; split at h
    · cases h; assumption
    · cases h
  have hasArr : ∀ {l₀ b₀ fs}, H.cell? l₀ = some (.live 1 .dyn b₀) →
      (RVal.loc l₀).asArr H = some fs → fs = b₀.fields := by
    intro l₀ b₀ fs hc ha; simp only [RVal.asArr, hc] at ha
    split at ha
    · exact (Option.some.inj ha).symm
    · cases ha
  cases op with
  | set =>
    match vs, hin, he with
    | [.loc l', .lit (.nat i), v], hin, he =>
      simp only [inPlace] at hin
      cases hu : uniqueBody H l' with
      | none => simp [hu] at hin
      | some b =>
        cases hf : b.fields[i]? with
        | none => simp [hu, hf] at hin
        | some old =>
          simp only [hu, hf, Option.some.injEq, Prod.mk.injEq] at hin
          obtain ⟨rfl, rfl⟩ := hin
          have hc := hunique hu
          simp only [List.map, IxCC.Src.ArrOp.eval] at he
          split at he
          · next xs n hxs hn =>
            obtain ⟨fs, hfs, rfl⟩ := pmodel_asArr_val hxs
            have hfb := hasArr hc hfs; subst hfb
            have hni : n = i := by
              simp only [pmodel, PVal.asNat, Option.some.injEq] at hn; exact hn.symm
            subst hni
            split at he
            · simp only [IxCC.Sem.Result.ok.injEq, pmodel, PVal.arr.injEq] at he
              have hus : us = b.fields.set n v := map_pval_inj (by rw [List.map_set]; exact he.symm)
              subst hus
              refine ⟨b, [v], hc, rfl, fun k => ?_⟩
              have hEq := refsIn_set_eq k v hf
              simp only [refsIn_append] at *; omega
            · cases he
          · cases he
    | [], hin, _ | [_], hin, _ | [_, _], hin, _ | _ :: _ :: _ :: _ :: _, hin, _ =>
      simp [inPlace] at hin
    | [.lit _, _, _], hin, _ | [.ctor0 _, _, _], hin, _ | [.erased, _, _], hin, _ =>
      simp [inPlace] at hin
    | [.loc _, .loc _, _], hin, _ | [.loc _, .ctor0 _, _], hin, _ | [.loc _, .erased, _], hin, _
    | [.loc _, .lit (.str _), _], hin, _ =>
      simp [inPlace] at hin
  | push =>
    match vs, hin, he with
    | [.loc l', v], hin, he =>
      simp only [inPlace] at hin
      cases hu : uniqueBody H l' with
      | none => simp [hu] at hin
      | some b =>
        simp only [hu, Option.some.injEq, Prod.mk.injEq] at hin
        obtain ⟨rfl, rfl⟩ := hin
        have hc := hunique hu
        simp only [List.map, IxCC.Src.ArrOp.eval] at he
        split at he
        · next xs hxs =>
          obtain ⟨fs, hfs, rfl⟩ := pmodel_asArr_val hxs
          have hfb := hasArr hc hfs; subst hfb
          simp only [IxCC.Sem.Result.ok.injEq, pmodel, PVal.arr.injEq] at he
          have hus : us = b.fields ++ [v] := map_pval_inj (by simp [he])
          subst hus
          exact ⟨b, [v], hc, rfl, fun k => by simp only [refsIn_append, refsIn]; omega⟩
        · cases he
    | [], hin, _ | [_], hin, _ | _ :: _ :: _ :: _, hin, _ => simp [inPlace] at hin
    | [.lit _, _], hin, _ | [.ctor0 _, _], hin, _ | [.erased, _], hin, _ => simp [inPlace] at hin
  | pop =>
    match vs, hin, he with
    | [.loc l'], hin, he =>
      simp only [inPlace] at hin
      cases hu : uniqueBody H l' with
      | none => simp [hu] at hin
      | some b =>
        cases hf : b.fields.getLast? with
        | none => simp [hu, hf] at hin
        | some last =>
          simp only [hu, hf, Option.some.injEq, Prod.mk.injEq] at hin
          obtain ⟨rfl, rfl⟩ := hin
          have hc := hunique hu
          simp only [List.map, IxCC.Src.ArrOp.eval] at he
          split at he
          · next xs hxs =>
            obtain ⟨fs, hfs, rfl⟩ := pmodel_asArr_val hxs
            have hfb := hasArr hc hfs; subst hfb
            simp only [IxCC.Sem.Result.ok.injEq, pmodel, PVal.arr.injEq] at he
            have hus : us = b.fields.dropLast :=
              map_pval_inj (by rw [List.map_dropLast]; exact he.symm)
            subst hus
            have hsplit := dropLast_append_getLast hf
            refine ⟨b, [], hc, rfl, fun k => ?_⟩
            have hEq := congrArg (refsIn k) hsplit
            simp only [refsIn_append, refsIn] at hEq ⊢; omega
          · cases he
    | [], hin, _ | _ :: _ :: _, hin, _ => simp [inPlace] at hin
    | [.lit _], hin, _ | [.ctor0 _], hin, _ | [.erased], hin, _ => simp [inPlace] at hin
  | empty | replicate | size | get | append | extract | copySlice | ofList | toList
  | toLimbs | ofLimbs => simp [inPlace] at hin

/-- **End-to-End Forward Simulation of `Own.Plain.evalArr` by 1-bit `PhysState.evalArr`:**
fuel-free, handles true uniqueness, false sharing (`rc = 1 ∧ sh = true`), true sharing, empty
arrays, boxed `toList`, and scalar results. -/
theorem simHeap_evalArr {H H' : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)} {ext : Nat → Nat}
    {op : IxCC.Src.ArrOp} {vs : List RVal} {pvs : List PhysVal}
    {lc : Option (IxCC.Fir.CtorInfo × IxCC.Fir.CtorInfo)} {rv : RVal}
    (hsim : SimHeap H st φ ψ)
    (hok : HeapOk H)
    (hvs : List.Forall₂ (ValRel φ) vs pvs)
    (hb : Balance H ext (consumedVals (arrSig op).args vs))
    (heval : evalArr H op vs lc = .ok (rv, H')) :
    ∃ prv st' φ' ψ',
      st.evalArr op pvs lc = some (prv, st') ∧
      SimHeap H' st' φ' ψ' ∧
      ValRel φ' rv prv ∧
      (op = .get → Balance H' ext []) ∧
      (op ≠ .get → Balance H' ext [rv]) ∧
      st.cells.length ≤ st'.cells.length ∧
      (∀ k a, k < H.size → φ' k = some a → φ k = some a) ∧
      (∀ k opt, ψ' k = some opt → ψ k = some opt) ∧
      ReachablePreserved H H' ext ∧
      (∀ l, ReachableFrom H ext (.loc l) → φ' l = φ l) := by
  have hforArgs : IxCC.Sem.Forall2 (PValRel φ) (vs.map .val) (pvs.map .val) := by
    clear hb heval hsim hok
    induction hvs with | nil => exact .nil | cons hv _ ih => exact .cons (.val hv) ih
  have href := IxCC.Src.ArrOp.eval_refines (simHeap_pmodel_rel_forward hsim hok lc) op hforArgs
  cases he : op.eval (pmodel H lc) (vs.map .val) with
  | timeout | resource _ | trap | stuck => simp [evalArr, he] at heval
  | ok p =>
    rw [he] at href
    generalize hpe : op.eval (physPModel st lc) (pvs.map .val) = pres at href
    cases href with
    | resource f => exact absurd hpe (IxCC.Src.ArrOp.eval_ne_resource _ _ _ f)
    | @ok _ pp hrel =>
      cases hrel with
      | @val u pu hvu =>
        obtain ⟨hconsNil, hor⟩ : ResultOrigin H lc op vs (.val u) := eval_origin he
        rw [evalArr_val_base (Or.inl rfl) he, hconsNil, dropAll_nil] at heval
        simp only [Option.map_some, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.ok.injEq,
          Prod.mk.injEq] at heval
        obtain ⟨rfl, rfl⟩ := heval
        have hbNil : Balance H ext [] := hconsNil ▸ hb
        have hbalNe : op ≠ .get → Balance H ext [u] := by
          intro hne
          rcases hor with ⟨_, n, rfl⟩ | ⟨_, _, rfl⟩ | ⟨rfl, _⟩ | ⟨_, n, rfl⟩
          · simpa [Balance, refsIn] using hbNil
          · simpa [Balance, refsIn] using hbNil
          · exact absurd rfl hne
          · simpa [Balance, refsIn] using hbNil
        exact ⟨pu, st, φ, ψ, by simp [PhysState.evalArr, hpe], hsim, hvu,
          fun _ => hbNil, hbalNe, Nat.le_refl _, fun _ _ _ h => h, fun _ _ h => h,
          ReachablePreserved.refl H ext, fun _ _ => rfl⟩
      | @arr ps pps hps =>
        obtain ⟨us, rfl, hor⟩ := eval_arr_vals he
        obtain ⟨pus, rfl, hus⟩ := forall2_pvalRel_val_left hps
        have hdup : ∀ u ∈ us, CanDup H u := fun u hu => elemOrigin_canDup hb (hor u hu)
        have hopNeGet : op ≠ .get := by
          intro hEq; subst hEq
          have hro : ResultOrigin H lc .get vs (.arr (us.map .val)) := eval_origin he
          simp [ResultOrigin, arrSig] at hro
        rw [evalArr_arr he] at heval
        cases us with
        | nil =>
          cases hus
          obtain ⟨H₁, φ', ψ', hplace, hsim', hval', hb', hsub', hsubS', hreach', haddr'⟩ :=
            simHeap_placeEmpty hsim hb
          rw [hplace, IxCC.Sem.Result.ok.injEq, Prod.mk.injEq] at heval
          obtain ⟨rfl, rfl⟩ := heval
          exact ⟨.imm (.ctor0 (IxCC.Fir.arrInfo 0)), st, φ', ψ',
            by simp only [PhysState.evalArr, hpe, physPvals_map, PhysState.placeArr, PhysState.placeEmpty],
            hsim', hval', fun h => absurd h hopNeGet, fun _ => hb', Nat.le_refl _,
            fun k a _ h => hsub' k a h, hsubS', hreach', haddr'⟩
        | cons u us' =>
          cases hus with
          | cons hu hus' =>
            rename_i pu pus'
            have husAll : List.Forall₂ (ValRel φ) (u :: us') (pu :: pus') := .cons hu hus'
            cases hpin : st.inPlace op pvs with
            | some a =>
              obtain ⟨l, removed, hφl, hin⟩ := simHeap_inPlace_backward hsim hvs hpin
              obtain ⟨b, others, hc, hconsEq, hmass⟩ := inPlace_arr_spec hin he
              have hbIn : Balance H ext (.loc l :: others) := hconsEq ▸ hb
              obtain ⟨H₁, φ', ψ', hplace, hsim', hval', hb', hlen', _, hsub', hsubS',
                  hreach', haddr'⟩ :=
                simHeap_placeInPlace hsim hc hφl hbIn hmass husAll
              rw [placeArr_inPlace hin, hplace, IxCC.Sem.Result.ok.injEq, Prod.mk.injEq] at heval
              obtain ⟨rfl, rfl⟩ := heval
              exact ⟨.ptr a, st.placeInPlace a (pu :: pus'), φ', ψ',
                by simp only [PhysState.evalArr, hpe, physPvals_map, PhysState.placeArr, hpin],
                hsim', hval', fun h => absurd h hopNeGet, fun _ => hb', by omega,
                hsub', hsubS', hreach', haddr'⟩
            | none =>
              rcases hcopy : st.placeCopy (pu :: pus') with ⟨aNew, st'⟩
              have hpm : physPvals ((pu :: pus').map .val) = some (pu :: pus') := physPvals_map _
              cases hin : inPlace H op vs with
              | some pr =>
                -- False sharing: logical `inPlace`, physical `placeCopy`!
                obtain ⟨l, removed⟩ := pr
                obtain ⟨b, others, hc, hconsEq, hmass⟩ := inPlace_arr_spec hin he
                have hbIn : Balance H ext (.loc l :: others) := hconsEq ▸ hb
                obtain ⟨a, hφl⟩ := inPlace_mapped hvs hin
                obtain ⟨H₁, φ', ψ', hplace, hsim', hval', hb', hlen', _, hsub', hsubS',
                    hreach', haddr'⟩ :=
                  simHeap_placeInPlace_via_alloc (pmark := pu :: pus')
                    hsim hc hφl hbIn hmass husAll hcopy
                rw [placeArr_inPlace hin, hplace, IxCC.Sem.Result.ok.injEq, Prod.mk.injEq] at heval
                obtain ⟨rfl, rfl⟩ := heval
                exact ⟨.ptr aNew, st', φ', ψ',
                  by simp only [PhysState.evalArr, hpe, hpm, PhysState.placeArr, hpin, hcopy],
                  hsim', hval', fun h => absurd h hopNeGet, fun _ => hb', by omega,
                  hsub', hsubS', hreach', haddr'⟩
              | none =>
                obtain ⟨H₁, φ', ψ', hplace, hsim', hval', hb', hlen', _, hsub', hsubS',
                    hreach', haddr'⟩ :=
                  simHeap_placeCopy_backward hsim hb hdup husAll hcopy
                rw [placeArr_copy hin, hplace, IxCC.Sem.Result.ok.injEq, Prod.mk.injEq] at heval
                obtain ⟨rfl, rfl⟩ := heval
                exact ⟨.ptr aNew, st', φ', ψ',
                  by simp only [PhysState.evalArr, hpe, hpm, PhysState.placeArr, hpin, hcopy],
                  hsim', hval', fun h => absurd h hopNeGet, fun _ => hb', by omega,
                  hsub', hsubS', hreach', haddr'⟩
      | @list ps pps hps =>
        obtain ⟨rfl, hlcSome, us, rfl, hor⟩ := eval_list_vals he
        cases hlcEq : lc with
        | none => simp [hlcEq] at hlcSome
        | some nc =>
          obtain ⟨nilC, consC⟩ := nc
          subst hlcEq
          obtain ⟨pus, rfl, hus⟩ := forall2_pvalRel_val_left hps
          have hconsNil : consumedVals (arrSig .toList).args vs = [] := (eval_origin he).2.2.1
          rw [evalArr_list he, hconsNil] at heval
          cases hal : allocList nilC consC H us with
          | none => simp [hal] at heval
          | some pr =>
            obtain ⟨r, H₁⟩ := pr
            simp only [hal, dropAll_nil, Option.map_some, IxCC.Sem.Result.ofOption,
              IxCC.Sem.Result.ok.injEq, Prod.mk.injEq] at heval
            obtain ⟨rfl, rfl⟩ := heval
            have hres := simHeap_allocList hsim hus hal
            rcases hphysAl : st.allocList nilC consC pus with ⟨pr', st'⟩
            simp only [hphysAl] at hres
            obtain ⟨φ', hsim', hval', _, hlt', hreach', hbal', hlen'⟩ := hres
            have hbNil : Balance H ext [] := hconsNil ▸ hb
            have hsubLt : ∀ k a, k < H.size → φ' k = some a → φ k = some a := by
              intro k a hlt hkx; rw [hlt' k hlt] at hkx; exact hkx
            have haddr' := reachable_addr_preserved hsim hsim' hb hsubLt
              (fun _ _ _ h => h) (hreach' ext)
            exact ⟨pr', st', φ', ψ,
              by simp [PhysState.evalArr, hpe, physPvals_map, hphysAl],
              hsim', hval', (fun h => by cases h), fun _ => hbal' ext hbNil, by omega,
              hsubLt, (fun _ _ h => h), hreach' ext, haddr'⟩

/-- **End-to-End Backward Simulation of 1-bit `PhysState.evalArr` to `Own.Plain.evalArr`:**
for every `IxCC.Src.ArrOp`, whenever physical evaluation `st.evalArr op pvs lc = some (prv, st')`
succeeds (ZERO fuel!), `Own.Plain.evalArr H op vs lc = .ok (rv, H')` also succeeds with related
result `ValRel φ' rv prv`, preserved `SimHeap`, `Balance`, `st.cells.length ≤ st'.cells.length`,
`ReachablePreserved`, submap stability below `H.size`, and reachable address preservation —
covering both unique in-place updates and false-shared CoW clones seamlessly. -/
theorem simHeap_evalArr_backward {H : Heap false} {st st' : PhysState}
    {φ : Nat → Option Nat} {ψ : Nat → Option (Option Nat)} {ext : Nat → Nat}
    {op : IxCC.Src.ArrOp} {vs : List RVal} {pvs : List PhysVal}
    {lc : Option (IxCC.Fir.CtorInfo × IxCC.Fir.CtorInfo)} {prv : PhysVal}
    (hsim : SimHeap H st φ ψ)
    (hok : HeapOk H)
    (hvs : List.Forall₂ (ValRel φ) vs pvs)
    (hb : Balance H ext (consumedVals (arrSig op).args vs))
    (hphys : st.evalArr op pvs lc = some (prv, st')) :
    ∃ rv H' φ' ψ',
      evalArr H op vs lc = .ok (rv, H') ∧
      SimHeap H' st' φ' ψ' ∧
      ValRel φ' rv prv ∧
      (op = .get → Balance H' ext []) ∧
      (op ≠ .get → Balance H' ext [rv]) ∧
      st.cells.length ≤ st'.cells.length ∧
      (∀ k a, k < H.size → φ' k = some a → φ k = some a) ∧
      (∀ k opt, ψ' k = some opt → ψ k = some opt) ∧
      ReachablePreserved H H' ext ∧
      (∀ l, ReachableFrom H ext (.loc l) → φ' l = φ l) := by
  have hforArgs : IxCC.Sem.Forall2 (fun pw w => PValRel φ w pw) (pvs.map .val) (vs.map .val) := by
    clear hb hphys hsim hok
    induction hvs with | nil => exact .nil | cons hv _ ih => exact .cons (.val hv) ih
  have href := IxCC.Src.ArrOp.eval_refines (simHeap_pmodel_rel_backward hsim hok lc) op hforArgs
  unfold PhysState.evalArr at hphys
  cases hpe : op.eval (physPModel st lc) (pvs.map .val) with
  | timeout | resource _ | trap | stuck => simp [hpe] at hphys
  | ok pp =>
    rw [hpe] at href
    simp only [hpe] at hphys
    generalize he : op.eval (pmodel H lc) (vs.map .val) = sres at href
    cases href with
    | resource f => exact absurd he (IxCC.Src.ArrOp.eval_ne_resource _ _ _ f)
    | @ok _ p hrel =>
      cases hrel with
      | @val u pu hvu =>
        obtain ⟨hconsNil, hor⟩ : ResultOrigin H lc op vs (.val u) := eval_origin he
        simp only [Option.some.injEq, Prod.mk.injEq] at hphys
        obtain ⟨rfl, rfl⟩ := hphys
        have hbNil : Balance H ext [] := hconsNil ▸ hb
        have hbalNe : op ≠ .get → Balance H ext [u] := by
          intro hne
          rcases hor with ⟨_, n, rfl⟩ | ⟨_, _, rfl⟩ | ⟨rfl, _⟩ | ⟨_, n, rfl⟩
          · simpa [Balance, refsIn] using hbNil
          · simpa [Balance, refsIn] using hbNil
          · exact absurd rfl hne
          · simpa [Balance, refsIn] using hbNil
        have heval : evalArr H op vs lc = .ok (u, H) := by
          rw [evalArr_val_base (Or.inl rfl) he, hconsNil, dropAll_nil]; rfl
        exact ⟨u, H, φ, ψ, heval, hsim, hvu, fun _ => hbNil, hbalNe, Nat.le_refl _,
          fun _ _ _ h => h, fun _ _ h => h, ReachablePreserved.refl H ext, fun _ _ => rfl⟩
      | @arr ps pps hps =>
        obtain ⟨us, rfl, hor⟩ := eval_arr_vals he
        obtain ⟨pus, rfl, hus⟩ := forall2_pvalRel_val_left hps
        have hdup : ∀ u ∈ us, CanDup H u := fun u hu => elemOrigin_canDup hb (hor u hu)
        have hopNeGet : op ≠ .get := by
          intro hEq; subst hEq
          have hro : ResultOrigin H lc .get vs (.arr (us.map .val)) := eval_origin he
          simp [ResultOrigin, arrSig] at hro
        simp only [physPvals_map] at hphys
        cases us with
        | nil =>
          cases hus
          simp only [PhysState.placeArr, Option.some.injEq] at hphys
          obtain ⟨H', φ', ψ', rfl, rfl, hplace, hsim', hval', hb', hsub', hsubS',
              hreach', haddr'⟩ :=
            simHeap_placeEmpty_backward hsim hb hphys
          exact ⟨.ctor0 (IxCC.Fir.arrInfo 0), H', φ', ψ',
            by rw [evalArr_arr he]; exact hplace,
            hsim', hval', fun h => absurd h hopNeGet, fun _ => hb', Nat.le_refl _,
            fun k a _ h => hsub' k a h, hsubS', hreach', haddr'⟩
        | cons u us' =>
          cases hus with
          | cons hu hus' =>
            rename_i pu pus'
            have husAll : List.Forall₂ (ValRel φ) (u :: us') (pu :: pus') := .cons hu hus'
            simp only [PhysState.placeArr] at hphys
            cases hpin : st.inPlace op pvs with
            | some a =>
              simp only [hpin, Option.some.injEq, Prod.mk.injEq] at hphys
              obtain ⟨rfl, rfl⟩ := hphys
              obtain ⟨l, removed, hφl, hin⟩ := simHeap_inPlace_backward hsim hvs hpin
              obtain ⟨b, others, hc, hconsEq, hmass⟩ := inPlace_arr_spec hin he
              have hbIn : Balance H ext (.loc l :: others) := hconsEq ▸ hb
              obtain ⟨H', φ', ψ', hplace, hsim', hval', hb', hlen', _, hsub', hsubS',
                  hreach', haddr'⟩ :=
                simHeap_placeInPlace hsim hc hφl hbIn hmass husAll
              exact ⟨.loc H.size, H', φ', ψ',
                by rw [evalArr_arr he, placeArr_inPlace hin]; exact hplace,
                hsim', hval', fun h => absurd h hopNeGet, fun _ => hb', by omega,
                hsub', hsubS', hreach', haddr'⟩
            | none =>
              simp only [hpin] at hphys
              rcases hcopy : st.placeCopy (pu :: pus') with ⟨aNew, st₂⟩
              rw [hcopy] at hphys
              simp only [Option.some.injEq, Prod.mk.injEq] at hphys
              obtain ⟨rfl, rfl⟩ := hphys
              cases hin : inPlace H op vs with
              | some pr =>
                -- False sharing: logical `inPlace`, physical `placeCopy`!
                obtain ⟨l, removed⟩ := pr
                obtain ⟨b, others, hc, hconsEq, hmass⟩ := inPlace_arr_spec hin he
                have hbIn : Balance H ext (.loc l :: others) := hconsEq ▸ hb
                obtain ⟨a, hφl⟩ := inPlace_mapped hvs hin
                obtain ⟨H', φ', ψ', hplace, hsim', hval', hb', hlen', _, hsub', hsubS',
                    hreach', haddr'⟩ :=
                  simHeap_placeInPlace_via_alloc (pmark := pu :: pus')
                    hsim hc hφl hbIn hmass husAll hcopy
                exact ⟨.loc H.size, H', φ', ψ',
                  by rw [evalArr_arr he, placeArr_inPlace hin]; exact hplace,
                  hsim', hval', fun h => absurd h hopNeGet, fun _ => hb', by omega,
                  hsub', hsubS', hreach', haddr'⟩
              | none =>
                obtain ⟨H', φ', ψ', hplace, hsim', hval', hb', hlen', _, hsub', hsubS',
                    hreach', haddr'⟩ :=
                  simHeap_placeCopy_backward hsim hb hdup husAll hcopy
                exact ⟨.loc H.size, H', φ', ψ',
                  by rw [evalArr_arr he, placeArr_copy hin]; exact hplace,
                  hsim', hval', fun h => absurd h hopNeGet, fun _ => hb', by omega,
                  hsub', hsubS', hreach', haddr'⟩
      | @list ps pps hps =>
        obtain ⟨rfl, hlcSome, us, rfl, hor⟩ := eval_list_vals he
        cases hlcEq : lc with
        | none => simp [hlcEq] at hlcSome
        | some nc =>
          obtain ⟨nilC, consC⟩ := nc
          subst hlcEq
          obtain ⟨pus, rfl, hus⟩ := forall2_pvalRel_val_left hps
          have hconsNil : consumedVals (arrSig .toList).args vs = [] := (eval_origin he).2.2.1
          have hdup : ∀ u ∈ us, CanDup H u := fun u hu => elemOrigin_canDup hb (hor u hu)
          simp only [physPvals_map, Option.some.injEq] at hphys
          obtain ⟨r, H', φ', hal, hsim', hval', _, hlt', hreach', hbal', hlen'⟩ :=
            simHeap_allocList_backward hsim hus hdup hphys
          have hbNil : Balance H ext [] := hconsNil ▸ hb
          have hsubLt : ∀ k a, k < H.size → φ' k = some a → φ k = some a := by
            intro k a hlt hkx; rw [hlt' k hlt] at hkx; exact hkx
          have haddr' := reachable_addr_preserved hsim hsim' hb hsubLt
            (fun _ _ _ h => h) (hreach' ext)
          have heval : evalArr H .toList vs (some (nilC, consC)) = .ok (r, H') := by
            rw [evalArr_list he, hal, hconsNil]; simp [dropAll_nil, IxCC.Sem.Result.ofOption]
          exact ⟨r, H', φ', ψ, heval, hsim', hval',
            (fun h => by cases h), fun _ => hbal' ext hbNil, by omega,
            hsubLt, (fun _ _ h => h), hreach' ext, haddr'⟩

end IxCCAiur.Mutable.HeapModel
