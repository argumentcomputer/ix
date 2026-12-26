import IxCC.Own.Plain.Semantics
import Aiur.Library.U32.Goldilocks

/-! # Intrusive Free-List + Perceus RC/FBIP Physical Heap Simulation Model

This module formalizes the abstract physical RAM model (`PhysState`) with an intrusive
singly-linked free list (`PhysCell.live` / `PhysCell.free`) and proves exact forward and
backward simulation against the certified Perceus RC and FBIP abstract heap semantics in
`IxCC.Own.Heap`, `IxCC.Own.Rc`, and `IxCC.Own.Plain.Semantics`.

Key components:
1. **Physical Intrusive Free-List RAM (`PhysVal`, `PhysBody`, `PhysCell`, `PhysState`):**
   Executable, total, pure operations mirroring the Mutable-Aiur RC/FBIP runtime 1-for-1:
   `freePush`, `allocCell`, `rcInc`, `rcIncList`, `rcDecList`, `reuseInPlace`,
   `resetCell`, `reuseSlot`, `dropSlot`, and `ensureUnique`.
2. **Simulation Invariant (`SimHeap`):**
   Maps every live dynamic logical cell `l` in `IxCC.Own.Heap false` injectively via
   `φ : Nat → Option Nat` to an in-bounds physical address `a < st.cells.length` holding
   `.live rc pb`, while maintaining a finite, in-bounds, acyclic intrusive free list
   `FreeListValid st.cells st.flHead freeNodes` strictly disjoint from all live addresses.
3. **Soundness & Allocation-Efficiency Theorems:**
   - `simHeap_alloc`: free-list pop reuses existing cells with ZERO RAM growth
     (`st.flHead.isSome → st'.cells.length = st.cells.length`).
   - `simHeap_inc`, `simHeap_incList`: count updates preserve `SimHeap`, `cells.length`, and `flHead`.
   - `simHeap_reuseInPlace`: FBIP in-place cell reuse rewrites the unique physical cell at the
     EXACT same address `a` with ZERO allocations and ZERO free-list mutation.
   - `simHeap_freePush_dead`, `simHeap_dec_step`, `simHeap_dropAll`: recursive Perceus release
     never grows RAM and pushes every logically freed cell onto the intrusive free list.
   - `simHeap_reset`, `simHeap_reset_backward`, `simHeap_reuseSlot`, `simHeap_reuseSlot_backward`,
     `simHeap_dropSlot`, `simHeap_ensureUnique`: exact correspondence with
     `Own.Plain.evalResetMask`, `evalReuseVal`, `evalDropVal`, and `evalEnsureUnique`.
   - `simHeap_ctor_eq`, `simHeap_readback_field_eq`: live cell projection preserves `ValRel`.
   - `simHeap_goldilocks_rc_no_wrap`: bounded reference counts never wrap modulo
     `Aiur.Library.U32.Goldilocks.modulus`.
-/

set_option autoImplicit false

namespace IxCCAiur.Mutable.HeapModel

open IxCC.Own
open IxCC.Own.Rc
open IxCC.Own.Plain

/-! ## 1. Physical Intrusive Free-List RAM -/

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

/-- Physical intrusive RAM cell: either a live reference-counted constructor object or a
free-list node storing the optional pointer to the next free cell. -/
inductive PhysCell where
  | live (rc : Nat) (body : PhysBody)
  | free (next : Option Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Physical mutable RAM state: flat cell array paired with the intrusive free-list head. -/
structure PhysState where
  cells : List PhysCell
  flHead : Option Nat
  deriving DecidableEq, Repr, Inhabited

/-- Empty physical RAM state. -/
def PhysState.empty : PhysState := ⟨[], none⟩

/-- Physical placeholder body written into a reset cell (all fields `.imm .erased`). -/
def physResetShell (ctor : IxCC.Fir.CtorInfo) : PhysBody :=
  { ctor, fields := List.replicate ctor.arity (.imm .erased) }

/-- Push cell address `a` onto the head of the intrusive free list. -/
def PhysState.freePush (st : PhysState) (a : Nat) : PhysState :=
  { cells := st.cells.set a (.free st.flHead), flHead := some a }

/-- Allocate a live cell with reference count 1 and body `b`.
When `st.flHead = some a` points to a `.free next` cell, pops and reuses `a` in place
with zero array growth; otherwise appends a new cell at `st.cells.length`. -/
def PhysState.allocCell (st : PhysState) (b : PhysBody) : Nat × PhysState :=
  match st.flHead with
  | some a =>
    match st.cells[a]? with
    | some (.free next) =>
      (a, { cells := st.cells.set a (.live 1 b), flHead := next })
    | _ =>
      (st.cells.length, { cells := st.cells ++ [.live 1 b], flHead := st.flHead })
  | none =>
    (st.cells.length, { cells := st.cells ++ [.live 1 b], flHead := none })

/-- Increment the reference count of a physical value by `n` (no-op on immediates). -/
def PhysState.rcInc (st : PhysState) (v : PhysVal) (n : Nat) : Option PhysState :=
  match v with
  | .imm _ => some st
  | .ptr a =>
    match st.cells[a]? with
    | some (.live rc b) =>
      if rc == 0 then none
      else some { st with cells := st.cells.set a (.live (rc + n) b) }
    | _ => none

/-- Increment the reference count of every value in `vs` by 1, left to right. -/
def PhysState.rcIncList (st : PhysState) : List PhysVal → Option PhysState
  | [] => some st
  | v :: vs => do
    let st₁ ← st.rcInc v 1
    st₁.rcIncList vs

/-- Fuel-bounded recursive Perceus decrement mirroring `rt_rc_dec`:
if a live cell has `rc == 1`, recursively decrements all of its fields and then pushes `a`
onto the intrusive free list; if `rc > 1`, decrements `rc` in place. -/
def PhysState.rcDecList : Nat → PhysState → List PhysVal → Option PhysState
  | _, st, [] => some st
  | 0, _, _ :: _ => none
  | fuel + 1, st, v :: vs =>
    match v with
    | .imm _ => st.rcDecList fuel vs
    | .ptr a =>
      match st.cells[a]? with
      | some (.live rc b) =>
        if rc == 0 then none
        else if rc == 1 then do
          let st₁ ← st.rcDecList fuel b.fields
          let st₂ := st₁.freePush a
          st₂.rcDecList fuel vs
        else
          let st₁ := { st with cells := st.cells.set a (.live (rc - 1) b) }
          st₁.rcDecList fuel vs
      | _ => none

/-- FBIP in-place reuse: overwrite cell `a` directly with `.live 1 b`
(0 allocations, 0 free-list mutations). -/
def PhysState.reuseInPlace (st : PhysState) (a : Nat) (b : PhysBody) : PhysState :=
  { st with cells := st.cells.set a (.live 1 b) }

/-- Physical `reset` on cell address `a` with constructor `ctor`, live-field bitmask `mask`,
and static uniqueness flag `uniq`:
- unique (`rc == 1`): writes `physResetShell ctor` in place, drops dead fields, returns `some a`;
- shared (`rc > 1`) with `!uniq`: increments live fields, decrements `rc`, returns `none`. -/
def PhysState.resetCell (fuel : Nat) (st : PhysState) (a : Nat)
    (ctor : IxCC.Fir.CtorInfo) (mask : Nat) (uniq : Bool) :
    Option (Option Nat × PhysState) :=
  match st.cells[a]? with
  | some (.live rc pb) =>
    if rc == 0 then none
    else if rc == 1 then do
      let deadFields := (pb.fields.zipIdx).filterMap fun (u, j) =>
        if !Nat.testBit mask j then some u else none
      let st₁ := st.reuseInPlace a (physResetShell ctor)
      let st₂ ← st₁.rcDecList fuel deadFields
      some (some a, st₂)
    else
      if uniq then none
      else do
        let liveFields := (pb.fields.zipIdx).filterMap fun (u, j) =>
          if Nat.testBit mask j then some u else none
        let st₁ ← st.rcIncList liveFields
        match st₁.cells[a]? with
        | some (.live rc₁ pb₁) =>
          if rc₁ > 1 then
            some (none, { st₁ with cells := st₁.cells.set a (.live (rc₁ - 1) pb₁) })
          else none
        | _ => none
  | _ => none

/-- Physical `reuse` of an optional reset slot:
`some a` reuses `a` in place; `none` (when `!uniq`) allocates via `allocCell`. -/
def PhysState.reuseSlot (st : PhysState) (slot : Option Nat) (b : PhysBody) (uniq : Bool) :
    Option (Nat × PhysState) :=
  match slot with
  | some a => some (a, st.reuseInPlace a b)
  | none => if uniq then none else some (st.allocCell b)

/-- Physical drop of an unused reset slot (`some a` pushes `a` onto the free list; `none` is no-op). -/
def PhysState.dropSlot (st : PhysState) (slot : Option Nat) : PhysState :=
  match slot with
  | some a => st.freePush a
  | none => st

/-- Physical `ensureUnique`:
immediates and already-unique cells (`rc == 1`) are no-ops; shared cells (`rc > 1`) increment
all fields, decrement the original cell's `rc`, and allocate a fresh unique copy via `allocCell`. -/
def PhysState.ensureUnique (st : PhysState) (v : PhysVal) : Option (PhysVal × PhysState) :=
  match v with
  | .imm w => some (.imm w, st)
  | .ptr a =>
    match st.cells[a]? with
    | some (.live rc pb) =>
      if rc == 0 then none
      else if rc == 1 then some (.ptr a, st)
      else do
        let st₁ ← st.rcIncList pb.fields
        match st₁.cells[a]? with
        | some (.live rc₁ pb₁) =>
          if rc₁ > 1 then
            let st₂ := { st₁ with cells := st₁.cells.set a (.live (rc₁ - 1) pb₁) }
            let (aNew, st₃) := st₂.allocCell pb₁
            some (.ptr aNew, st₃)
          else none
        | _ => none
    | _ => none

/-! ## 2. Simulation Relation & Intrusive Free-List Invariant -/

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

/-- Reset-slot correspondence: a live logical slot `.loc l` matches `some a` with `φ l = some a`,
and `.erased` matches `none`. -/
def SlotRel (φ : Nat → Option Nat) : RVal → Option Nat → Prop
  | .loc l, some a => φ l = some a
  | .erased, none => True
  | _, _ => False

/-- Well-formedness of the intrusive free list in `cells` starting at `head` with node sequence `fl`:
every node is in-bounds, holds `.free next`, and no node repeats (`Nodup` / acyclic). -/
inductive FreeListValid (cells : List PhysCell) : Option Nat → List Nat → Prop where
  | nil : FreeListValid cells none []
  | cons {a : Nat} {next : Option Nat} {rest : List Nat} :
      a < cells.length →
      cells[a]? = some (.free next) →
      a ∉ rest →
      FreeListValid cells next rest →
      FreeListValid cells (some a) (a :: rest)

/-- Core heap simulation invariant linking the abstract Perceus heap `H : Own.Heap false`
to a physical intrusive free-list RAM state `st : PhysState` via partial address map `φ`
and explicit free-list node list `freeNodes`. -/
structure SimHeap (H : Heap false) (st : PhysState)
    (φ : Nat → Option Nat) (freeNodes : List Nat) : Prop where
  live_mapped : ∀ l rc b, H.cell? l = some (.live rc .dyn b) →
    ∃ a pb, φ l = some a ∧ a < st.cells.length ∧
      st.cells[a]? = some (.live rc pb) ∧ BodyRel φ b pb
  only_live_mapped : ∀ l a, φ l = some a →
    ∃ rc b, H.cell? l = some (.live rc .dyn b)
  inj : ∀ l₁ l₂ a, φ l₁ = some a → φ l₂ = some a → l₁ = l₂
  freeList : FreeListValid st.cells st.flHead freeNodes
  disjoint : ∀ l a, φ l = some a → a ∉ freeNodes

/-! ## 3. Basic Structural Lemmas -/

theorem SimHeap.empty : SimHeap ({} : Heap false) ⟨[], none⟩ (fun _ => none) [] where
  live_mapped := by intro l rc b h; simp [Heap.cell?] at h
  only_live_mapped := by intro l a h; cases h
  inj := by intro l₁ l₂ a h; cases h
  freeList := .nil
  disjoint := by intro l a h; cases h

theorem FreeListValid.nodup {cells : List PhysCell} {head : Option Nat} {fl : List Nat}
    (h : FreeListValid cells head fl) : fl.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | cons _ _ hnot _ ih => exact List.nodup_cons.mpr ⟨hnot, ih⟩

theorem FreeListValid.lt_length {cells : List PhysCell} {head : Option Nat} {fl : List Nat}
    (h : FreeListValid cells head fl) : ∀ a ∈ fl, a < cells.length := by
  induction h with
  | nil => intro a ha; cases ha
  | cons hlt _ _ _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hlt
    · exact ih x hx

theorem FreeListValid.getElem?_free {cells : List PhysCell} {head : Option Nat} {fl : List Nat}
    (h : FreeListValid cells head fl) : ∀ a ∈ fl, ∃ next, cells[a]? = some (.free next) := by
  induction h with
  | nil => intro a ha; cases ha
  | cons _ hcell _ _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, hcell⟩
    · exact ih x hx

theorem FreeListValid.head_none {cells : List PhysCell} {fl : List Nat}
    (h : FreeListValid cells none fl) : fl = [] := by
  cases h; rfl

theorem FreeListValid.head_some {cells : List PhysCell} {a : Nat} {fl : List Nat}
    (h : FreeListValid cells (some a) fl) :
    ∃ next rest, fl = a :: rest ∧ a < cells.length ∧
      cells[a]? = some (.free next) ∧ a ∉ rest ∧ FreeListValid cells next rest := by
  cases h with
  | cons hlt hcell hnot hrest => exact ⟨_, _, rfl, hlt, hcell, hnot, hrest⟩

theorem FreeListValid.set_of_not_mem {cells : List PhysCell} {head : Option Nat} {fl : List Nat}
    (h : FreeListValid cells head fl) {addr : Nat} (hnot : addr ∉ fl) (c : PhysCell) :
    FreeListValid (cells.set addr c) head fl := by
  induction h with
  | nil => exact .nil
  | @cons a₀ _ _ hlt hcell hnotRest _ ih =>
    have hne : addr ≠ a₀ := fun he => hnot (by simp [he])
    have hnot' : addr ∉ _ := fun hm => hnot (List.mem_cons_of_mem _ hm)
    exact .cons (by simpa using hlt)
      (by rw [List.getElem?_set_ne hne]; exact hcell)
      hnotRest (ih hnot')

theorem FreeListValid.append {cells : List PhysCell} {head : Option Nat} {fl : List Nat}
    (h : FreeListValid cells head fl) (extra : List PhysCell) :
    FreeListValid (cells ++ extra) head fl := by
  induction h with
  | nil => exact .nil
  | cons hlt hcell hnotRest _ ih =>
    exact .cons (by simp; omega) (by rw [List.getElem?_append_left hlt]; exact hcell) hnotRest ih

theorem FreeListValid.push {cells : List PhysCell} {head : Option Nat} {fl : List Nat}
    (h : FreeListValid cells head fl) {a : Nat} (hlt : a < cells.length) (hnot : a ∉ fl) :
    FreeListValid (cells.set a (.free head)) (some a) (a :: fl) :=
  .cons (by simpa using hlt) (by rw [List.getElem?_set_self hlt]) hnot
    (h.set_of_not_mem hnot (.free head))

/-! ### Value and Body Relation Helpers -/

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

theorem bodyRel_resetShell (φ : Nat → Option Nat) (ctor : IxCC.Fir.CtorInfo) :
    BodyRel φ (resetShell ctor) (physResetShell ctor) := by
  refine ⟨rfl, ?_⟩
  simp only [resetShell, physResetShell]
  induction ctor.arity with
  | zero => exact .nil
  | succ n ih => exact .cons rfl ih

theorem SimHeap.live_at {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {fl : List Nat}
    (hsim : SimHeap H st φ fl) {l rc a : Nat} {b : Body}
    (hc : H.cell? l = some (.live rc .dyn b)) (hφ : φ l = some a) :
    ∃ pb, a < st.cells.length ∧ st.cells[a]? = some (.live rc pb) ∧ BodyRel φ b pb := by
  obtain ⟨a', pb, hφ', hlt, hcell, hbody⟩ := hsim.live_mapped l rc b hc
  rw [hφ] at hφ'
  cases hφ'
  exact ⟨pb, hlt, hcell, hbody⟩

theorem SimHeap.lt_size {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {fl : List Nat}
    (hsim : SimHeap H st φ fl) {l a : Nat} (hφ : φ l = some a) : l < H.size := by
  obtain ⟨rc, b, hc⟩ := hsim.only_live_mapped l a hφ
  exact (Array.getElem?_eq_some_iff.mp hc).1

theorem SimHeap.fresh_unmapped {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {fl : List Nat}
    (hsim : SimHeap H st φ fl) : φ H.size = none := by
  cases hφ : φ H.size with
  | none => rfl
  | some a =>
    have hlt := hsim.lt_size hφ
    omega

theorem SimHeap.addr_lt_length {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {fl : List Nat}
    (hsim : SimHeap H st φ fl) {l a : Nat} (hφ : φ l = some a) : a < st.cells.length := by
  obtain ⟨rc, b, hc⟩ := hsim.only_live_mapped l a hφ
  obtain ⟨_, hlt, _, _⟩ := hsim.live_at hc hφ
  exact hlt

theorem SimHeap.valRel_ne_fresh {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {fl : List Nat}
    (hsim : SimHeap H st φ fl) {v : RVal} {pv : PhysVal}
    (hv : ValRel φ v pv) : v ≠ .loc H.size := by
  intro he
  subst he
  obtain ⟨a, _, hφ⟩ := ValRel.loc_iff.mp hv
  rw [hsim.fresh_unmapped] at hφ
  cases hφ

theorem SimHeap.list_avoids_fresh {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {fl : List Nat}
    (hsim : SimHeap H st φ fl) {vs : List RVal} {pvs : List PhysVal}
    (h : List.Forall₂ (ValRel φ) vs pvs) : RVal.loc H.size ∉ vs := by
  induction h with
  | nil => simp
  | cons hv _ ih =>
    intro hm
    rcases List.mem_cons.mp hm with he | hm
    · exact hsim.valRel_ne_fresh hv he.symm
    · exact ih hm

theorem SimHeap.valRel_of_submap {H' : Heap false} {st' : PhysState}
    {φ φ' : Nat → Option Nat} {fl' : List Nat}
    (hsim' : SimHeap H' st' φ' fl')
    (hsub : ∀ k a, φ' k = some a → φ k = some a)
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
          obtain ⟨a', _, hφ'l, _, _, _⟩ := hsim'.live_mapped l rc b hc
          have heq := hsub l a' hφ'l
          rw [hφl] at heq
          cases heq
          exact hφ'l
  | lit _ | ctor0 _ | erased =>
    exact hv.of_agree (fun _ h => by cases h)

theorem SimHeap.list_valRel_of_submap {H' : Heap false} {st' : PhysState}
    {φ φ' : Nat → Option Nat} {fl' : List Nat}
    (hsim' : SimHeap H' st' φ' fl')
    (hsub : ∀ k a, φ' k = some a → φ k = some a)
    {vs : List RVal} {pvs : List PhysVal}
    (hfor : List.Forall₂ (ValRel φ) vs pvs)
    (hlive : ∀ l, RVal.loc l ∈ vs → 0 < dynCount H' l) :
    List.Forall₂ (ValRel φ') vs pvs := by
  induction hfor with
  | nil => exact .nil
  | cons hv _ ih =>
    refine .cons (hsim'.valRel_of_submap hsub hv fun l he => hlive l (by simp [he])) ?_
    exact ih fun l hm => hlive l (List.mem_cons_of_mem _ hm)

/-! ## 4. Allocation (`simHeap_alloc`) -/

/-- Physical `allocCell` refines `Own.Heap.alloc .rc`, preserving `SimHeap` and all existing
`ValRel` witnesses. When the intrusive free list is non-empty, `allocCell` pops a free cell
in place with ZERO growth in `cells.length`. -/
theorem simHeap_alloc {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {fl : List Nat} {b : Body} {pb : PhysBody}
    (hsim : SimHeap H st φ fl) (hb : BodyRel φ b pb) :
    let (a, st') := st.allocCell pb
    let φ' := Function.update φ H.size (some a)
    ∃ fl',
      SimHeap (H.alloc .rc b).2 st' φ' fl' ∧
      ValRel φ' (H.alloc .rc b).1 (.ptr a) ∧
      (∀ v pv, ValRel φ v pv → ValRel φ' v pv) ∧
      (st.flHead.isSome → st'.cells.length = st.cells.length) ∧
      (st.flHead = none → st'.cells.length = st.cells.length + 1) := by
  have hval_ext : ∀ (a : Nat) (v : RVal) (pv : PhysVal),
      ValRel φ v pv → ValRel (Function.update φ H.size (some a)) v pv := by
    intro a v pv hv
    refine hv.of_agree fun l he => ?_
    have hne : l ≠ H.size := fun h => hsim.valRel_ne_fresh hv (by rw [he, h])
    exact Function.update_of_ne hne (some a) φ
  have hbody_ext : ∀ (a : Nat) (b₀ : Body) (pb₀ : PhysBody),
      BodyRel φ b₀ pb₀ → BodyRel (Function.update φ H.size (some a)) b₀ pb₀ := by
    intro a b₀ pb₀ hbr
    refine hbr.of_agree fun l hm => ?_
    have hne : l ≠ H.size := fun h => hsim.list_avoids_fresh hbr.2 (h ▸ hm)
    exact Function.update_of_ne hne (some a) φ
  have hcell_alloc : ∀ k, (H.alloc .rc b).2.cell? k =
      if k = H.size then some (.live 1 .dyn b) else H.cell? k := by
    intro k
    simp only [Heap.alloc, Heap.cell?, Array.getElem?_push, Heap.size, AllocPol.mode]
    by_cases hk : k = H.cells.size <;> simp [hk]
  cases hfl : st.flHead with
  | some a =>
    have hfv : FreeListValid st.cells (some a) fl := hfl ▸ hsim.freeList
    obtain ⟨next, rest, rfl, hlt, hfree, hnotRest, hrest⟩ := hfv.head_some
    have halloc : st.allocCell pb = (a, { cells := st.cells.set a (.live 1 pb), flHead := next }) := by
      simp [PhysState.allocCell, hfl, hfree]
    simp only [halloc]
    refine ⟨rest, ?_, ?_, hval_ext a, fun _ => by simp, fun h => by simp at h⟩
    · refine
      { live_mapped := by
          intro l rc bl hc
          rw [hcell_alloc] at hc
          by_cases hl : l = H.size
          · subst hl
            simp only [ite_true, Option.some.injEq, Cell.live.injEq] at hc
            obtain ⟨rfl, _, rfl⟩ := hc
            refine ⟨a, pb, Function.update_self H.size (some a) φ, by simpa using hlt,
              by simp [List.getElem?_set_self hlt], hbody_ext a b pb hb⟩
          · rw [ite_eq_right hl] at hc
            obtain ⟨al, pbl, hφl, hltl, hcelll, hbodyl⟩ := hsim.live_mapped l rc bl hc
            have hne : a ≠ al := fun he => hsim.disjoint l al hφl (by simp [he])
            refine ⟨al, pbl, by rw [Function.update_of_ne hl, hφl], by simpa using hltl,
              by rw [List.getElem?_set_ne hne]; exact hcelll, hbody_ext a bl pbl hbodyl⟩
        only_live_mapped := by
          intro l al hφ'
          by_cases hl : l = H.size
          · subst hl
            exact ⟨1, b, by rw [hcell_alloc]; simp⟩
          · rw [Function.update_of_ne hl] at hφ'
            obtain ⟨rc, bl, hc⟩ := hsim.only_live_mapped l al hφ'
            exact ⟨rc, bl, by rw [hcell_alloc, ite_eq_right hl]; exact hc⟩
        inj := by
          intro l₁ l₂ al h₁ h₂
          by_cases hl₁ : l₁ = H.size <;> by_cases hl₂ : l₂ = H.size
          · rw [hl₁, hl₂]
          · subst hl₁
            rw [Function.update_self] at h₁
            rw [Function.update_of_ne hl₂] at h₂
            cases h₁
            exact False.elim (hsim.disjoint l₂ a h₂ (by simp))
          · subst hl₂
            rw [Function.update_of_ne hl₁] at h₁
            rw [Function.update_self] at h₂
            cases h₂
            exact False.elim (hsim.disjoint l₁ a h₁ (by simp))
          · rw [Function.update_of_ne hl₁] at h₁
            rw [Function.update_of_ne hl₂] at h₂
            exact hsim.inj l₁ l₂ al h₁ h₂
        freeList := hrest.set_of_not_mem hnotRest (.live 1 pb)
        disjoint := by
          intro l al hφ'
          by_cases hl : l = H.size
          · subst hl
            rw [Function.update_self] at hφ'
            cases hφ'
            exact hnotRest
          · rw [Function.update_of_ne hl] at hφ'
            intro hm
            exact hsim.disjoint l al hφ' (List.mem_cons_of_mem _ hm) }
    · simp only [Heap.alloc, Heap.size, ValRel, Function.update_self]
  | none =>
    have hflNil : fl = [] := (hfl ▸ hsim.freeList).head_none
    have halloc : st.allocCell pb =
        (st.cells.length, { cells := st.cells ++ [.live 1 pb], flHead := none }) := by
      simp [PhysState.allocCell, hfl]
    simp only [halloc]
    refine ⟨[], ?_, ?_, hval_ext st.cells.length, fun h => by simp at h, fun _ => by simp⟩
    · refine
      { live_mapped := by
          intro l rc bl hc
          rw [hcell_alloc] at hc
          by_cases hl : l = H.size
          · subst hl
            simp only [ite_true, Option.some.injEq, Cell.live.injEq] at hc
            obtain ⟨rfl, _, rfl⟩ := hc
            refine ⟨st.cells.length, pb, Function.update_self H.size _ φ, by simp,
              by simp, hbody_ext st.cells.length b pb hb⟩
          · rw [ite_eq_right hl] at hc
            obtain ⟨al, pbl, hφl, hltl, hcelll, hbodyl⟩ := hsim.live_mapped l rc bl hc
            refine ⟨al, pbl, by rw [Function.update_of_ne hl, hφl], by simp; omega,
              by rw [List.getElem?_append_left hltl]; exact hcelll,
              hbody_ext st.cells.length bl pbl hbodyl⟩
        only_live_mapped := by
          intro l al hφ'
          by_cases hl : l = H.size
          · subst hl
            exact ⟨1, b, by rw [hcell_alloc]; simp⟩
          · rw [Function.update_of_ne hl] at hφ'
            obtain ⟨rc, bl, hc⟩ := hsim.only_live_mapped l al hφ'
            exact ⟨rc, bl, by rw [hcell_alloc, ite_eq_right hl]; exact hc⟩
        inj := by
          intro l₁ l₂ al h₁ h₂
          by_cases hl₁ : l₁ = H.size <;> by_cases hl₂ : l₂ = H.size
          · rw [hl₁, hl₂]
          · subst hl₁
            rw [Function.update_self] at h₁
            rw [Function.update_of_ne hl₂] at h₂
            cases h₁
            have hlt := hsim.addr_lt_length h₂
            omega
          · subst hl₂
            rw [Function.update_of_ne hl₁] at h₁
            rw [Function.update_self] at h₂
            cases h₂
            have hlt := hsim.addr_lt_length h₁
            omega
          · rw [Function.update_of_ne hl₁] at h₁
            rw [Function.update_of_ne hl₂] at h₂
            exact hsim.inj l₁ l₂ al h₁ h₂
        freeList := .nil
        disjoint := by intro _ _ _ h; cases h }
    · simp only [Heap.alloc, Heap.size, ValRel, Function.update_self]

/-! ## 5. Count Updates (`simHeap_inc`, `simHeap_incList`) -/

/-- Updating the reference count of a live dynamic cell in place preserves `SimHeap`,
`φ`, `fl`, `cells.length`, and `flHead`. -/
theorem simHeap_set_rc {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {fl : List Nat}
    {l rc rc' a : Nat} {b : Body} {pb : PhysBody}
    (hsim : SimHeap H st φ fl)
    (hc : H.cell? l = some (.live rc .dyn b))
    (hφl : φ l = some a)
    (hcell : st.cells[a]? = some (.live rc pb))
    (hbody : BodyRel φ b pb) :
    SimHeap (setCell H l (.live rc' .dyn b))
      { st with cells := st.cells.set a (.live rc' pb) } φ fl := by
  have hl : l < H.size := (Array.getElem?_eq_some_iff.mp hc).1
  have ha : a < st.cells.length := (List.getElem?_eq_some_iff.mp hcell).1
  refine
    { live_mapped := by
        intro k rck bk hck
        rw [setCell_cell H l _ hl k] at hck
        by_cases hk : l = k
        · subst hk
          simp only [ite_true, Option.some.injEq, Cell.live.injEq] at hck
          obtain ⟨rfl, _, rfl⟩ := hck
          exact ⟨a, pb, hφl, by simpa using ha, by simp [List.getElem?_set_self ha], hbody⟩
        · rw [ite_eq_right hk] at hck
          obtain ⟨ak, pbk, hφk, hltk, hcellk, hbodyk⟩ := hsim.live_mapped k rck bk hck
          have hne : a ≠ ak := fun he => hk (hsim.inj l k a hφl (he ▸ hφk))
          exact ⟨ak, pbk, hφk, by simpa using hltk,
            by rw [List.getElem?_set_ne hne]; exact hcellk, hbodyk⟩
      only_live_mapped := by
        intro k ak hφk
        by_cases hk : l = k
        · subst hk
          exact ⟨rc', b, by rw [setCell_cell H l _ hl l]; simp⟩
        · obtain ⟨rck, bk, hck⟩ := hsim.only_live_mapped k ak hφk
          exact ⟨rck, bk, by rw [setCell_cell H l _ hl k, ite_eq_right hk]; exact hck⟩
      inj := hsim.inj
      freeList := hsim.freeList.set_of_not_mem (hsim.disjoint l a hφl) (.live rc' pb)
      disjoint := hsim.disjoint }

/-- Physical `rcInc` refines `Own.Rc.inc` with identical address map and free list. -/
theorem simHeap_inc {H H' : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {fl : List Nat} {v : RVal} {pv : PhysVal} {n : Nat}
    (hsim : SimHeap H st φ fl) (hv : ValRel φ v pv)
    (hinc : IxCC.Own.Rc.inc H v n = some H') :
    ∃ st', st.rcInc pv n = some st' ∧
      SimHeap H' st' φ fl ∧
      st'.cells.length = st.cells.length ∧
      st'.flHead = st.flHead := by
  cases v with
  | loc l =>
    obtain ⟨a, rfl, hφl⟩ := ValRel.loc_iff.mp hv
    obtain ⟨rc, b, hc⟩ := hsim.only_live_mapped l a hφl
    obtain ⟨pb, _, hcell, hbody⟩ := hsim.live_at hc hφl
    simp only [IxCC.Own.Rc.inc, IxCC.Own.Rc.changeCount, hc] at hinc
    by_cases hrc : rc = 0
    · simp [hrc] at hinc
    · have hrcn : rc + n ≠ 0 := by omega
      simp only [beq_iff_eq, hrc, hrcn, ite_false, bind, Option.bind, Option.some.injEq] at hinc
      subst hinc
      refine ⟨{ st with cells := st.cells.set a (.live (rc + n) pb) }, ?_, ?_, by simp, rfl⟩
      · simp [PhysState.rcInc, hcell, hrc]
      · exact simHeap_set_rc hsim hc hφl hcell hbody
  | lit _ | ctor0 _ | erased =>
    have hpv : pv = .imm _ := hv.imm_eq rfl
    subst hpv
    simp only [IxCC.Own.Rc.inc, IxCC.Own.Rc.changeCount, Option.some.injEq] at hinc
    subst hinc
    exact ⟨st, rfl, hsim, rfl, rfl⟩

/-- Physical `rcIncList` refines `Own.Plain.incList` with identical address map and free list. -/
theorem simHeap_incList {H H' : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {fl : List Nat}
    {vs : List RVal} {pvs : List PhysVal}
    (hsim : SimHeap H st φ fl) (hvs : List.Forall₂ (ValRel φ) vs pvs)
    (hinc : incList H vs = some H') :
    ∃ st', st.rcIncList pvs = some st' ∧
      SimHeap H' st' φ fl ∧
      st'.cells.length = st.cells.length ∧
      st'.flHead = st.flHead := by
  induction hvs generalizing H st with
  | nil =>
    simp only [incList, Option.some.injEq] at hinc
    subst hinc
    exact ⟨st, rfl, hsim, rfl, rfl⟩
  | @cons x _ _ _ hv hrest ih =>
    simp only [incList, bind, Option.bind] at hinc
    cases hi : IxCC.Own.Rc.inc H x 1 with
    | none => simp [hi] at hinc
    | some H₁ =>
      rw [hi] at hinc
      obtain ⟨st₁, hpi, hsim₁, hlen₁, hfl₁⟩ := simHeap_inc hsim hv hi
      obtain ⟨st₂, hpi₂, hsim₂, hlen₂, hfl₂⟩ := ih hsim₁ hinc
      refine ⟨st₂, ?_, hsim₂, hlen₂.trans hlen₁, hfl₂.trans hfl₁⟩
      simp only [PhysState.rcIncList, bind, Option.bind, hpi, hpi₂]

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

/-! ## 6. FBIP In-Place Reuse (`simHeap_reuseInPlace`) -/

/-- **The FBIP In-Place Reuse Theorem:**
Reusing a unique dynamic cell `l` (`rc = 1`, mapped at `φ l = some a`) for a new body `b'`
in `Own.Rc.reuseCell` is refined by `st.reuseInPlace a pb'` at the EXACT same physical address `a`,
with ZERO allocations (`st'.cells.length = st.cells.length`) and ZERO free-list mutation. -/
theorem simHeap_reuseInPlace {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {fl : List Nat} {ext : Nat → Nat}
    {l a : Nat} {b b' : Body} {pb' : PhysBody} {rest : List RVal}
    (hsim : SimHeap H st φ fl)
    (hc : H.cell? l = some (.live 1 .dyn b))
    (hb : Balance H ext (.loc l :: rest))
    (hφl : φ l = some a)
    (hbody' : BodyRel (Function.update (Function.update φ l none) H.size (some a)) b' pb') :
    let φ' := Function.update (Function.update φ l none) H.size (some a)
    let st' := st.reuseInPlace a pb'
    ∃ H', reuseCell H l b' = some (.loc H.size, H') ∧
      SimHeap H' st' φ' fl ∧
      st'.cells.length = st.cells.length ∧
      st'.flHead = st.flHead := by
  have hl : l < H.size := (Array.getElem?_eq_some_iff.mp hc).1
  obtain ⟨_, _, hedgeL, _, _, hedgeS, _⟩ := reuse_exclusive hc hb
  have ha : a < st.cells.length := hsim.addr_lt_length hφl
  refine ⟨reusedHeap H l b', reuseCell_some hc, ?_, by simp [PhysState.reuseInPlace], rfl⟩
  refine
    { live_mapped := by
        intro k rck bk hck
        rw [reusedHeap_cell hl b' k] at hck
        by_cases hks : k = H.size
        · subst hks
          simp only [ite_true, Option.some.injEq, Cell.live.injEq] at hck
          obtain ⟨rfl, _, rfl⟩ := hck
          refine ⟨a, pb', Function.update_self H.size (some a) (Function.update φ l none),
            by simpa [PhysState.reuseInPlace] using ha,
            by simp [PhysState.reuseInPlace, List.getElem?_set_self ha], hbody'⟩
        · rw [ite_eq_right hks] at hck
          by_cases hkl : l = k
          · simp [hkl] at hck
          · rw [ite_eq_right hkl] at hck
            obtain ⟨ak, pbk, hφk, hltk, hcellk, hbodyk⟩ := hsim.live_mapped k rck bk hck
            have hne : a ≠ ak := fun he => hkl (hsim.inj l k a hφl (he ▸ hφk))
            have hkl' : k ≠ l := Ne.symm hkl
            have havoidL : RVal.loc l ∉ bk.fields := fields_avoid hedgeL hck
            have havoidS : RVal.loc H.size ∉ bk.fields := fields_avoid hedgeS hck
            refine ⟨ak, pbk,
              by rw [Function.update_of_ne hks, Function.update_of_ne hkl', hφk],
              by simpa [PhysState.reuseInPlace] using hltk,
              by simp only [PhysState.reuseInPlace]; rw [List.getElem?_set_ne hne]; exact hcellk,
              hbodyk.of_agree fun j hj => ?_⟩
            have hjs : j ≠ H.size := fun h => havoidS (h ▸ hj)
            have hjl : j ≠ l := fun h => havoidL (h ▸ hj)
            rw [Function.update_of_ne hjs, Function.update_of_ne hjl]
      only_live_mapped := by
        intro k ak hφ'
        by_cases hks : k = H.size
        · subst hks
          exact ⟨1, b', reusedHeap_new H l b'⟩
        · rw [Function.update_of_ne hks] at hφ'
          by_cases hkl : k = l
          · subst hkl; rw [Function.update_self] at hφ'; cases hφ'
          · rw [Function.update_of_ne hkl] at hφ'
            obtain ⟨rck, bk, hck⟩ := hsim.only_live_mapped k ak hφ'
            refine ⟨rck, bk, ?_⟩
            rw [reusedHeap_cell hl b' k, ite_eq_right hks, ite_eq_right (Ne.symm hkl)]
            exact hck
      inj := by
        intro k₁ k₂ ak h₁ h₂
        by_cases h₁s : k₁ = H.size <;> by_cases h₂s : k₂ = H.size
        · rw [h₁s, h₂s]
        · subst h₁s
          rw [Function.update_self] at h₁
          rw [Function.update_of_ne h₂s] at h₂
          by_cases h₂l : k₂ = l
          · subst h₂l; rw [Function.update_self] at h₂; cases h₂
          · rw [Function.update_of_ne h₂l] at h₂
            cases h₁
            exact False.elim (h₂l (hsim.inj k₂ l a h₂ hφl))
        · subst h₂s
          rw [Function.update_of_ne h₁s] at h₁
          rw [Function.update_self] at h₂
          by_cases h₁l : k₁ = l
          · subst h₁l; rw [Function.update_self] at h₁; cases h₁
          · rw [Function.update_of_ne h₁l] at h₁
            cases h₂
            exact False.elim (h₁l (hsim.inj k₁ l a h₁ hφl))
        · rw [Function.update_of_ne h₁s] at h₁
          rw [Function.update_of_ne h₂s] at h₂
          by_cases h₁l : k₁ = l
          · subst h₁l; rw [Function.update_self] at h₁; cases h₁
          · by_cases h₂l : k₂ = l
            · subst h₂l; rw [Function.update_self] at h₂; cases h₂
            · rw [Function.update_of_ne h₁l] at h₁
              rw [Function.update_of_ne h₂l] at h₂
              exact hsim.inj k₁ k₂ ak h₁ h₂
      freeList := hsim.freeList.set_of_not_mem (hsim.disjoint l a hφl) (.live 1 pb')
      disjoint := by
        intro k ak hφ'
        by_cases hks : k = H.size
        · subst hks
          rw [Function.update_self] at hφ'
          cases hφ'
          exact hsim.disjoint l a hφl
        · rw [Function.update_of_ne hks] at hφ'
          by_cases hkl : k = l
          · subst hkl; rw [Function.update_self] at hφ'; cases hφ'
          · rw [Function.update_of_ne hkl] at hφ'
            exact hsim.disjoint k ak hφ' }

/-- Convenience corollary of `simHeap_reuseInPlace` when the new body `b'` is related under the
pre-reuse map `φ` and avoids `.loc l`. -/
theorem simHeap_reuseInPlace_of_old {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {fl : List Nat} {ext : Nat → Nat}
    {l a : Nat} {b b' : Body} {pb' : PhysBody} {rest : List RVal}
    (hsim : SimHeap H st φ fl)
    (hc : H.cell? l = some (.live 1 .dyn b))
    (hb : Balance H ext (.loc l :: rest))
    (hφl : φ l = some a)
    (hbody' : BodyRel φ b' pb')
    (hnoL : RVal.loc l ∉ b'.fields) :
    let φ' := Function.update (Function.update φ l none) H.size (some a)
    let st' := st.reuseInPlace a pb'
    ∃ H', reuseCell H l b' = some (.loc H.size, H') ∧
      SimHeap H' st' φ' fl ∧
      st'.cells.length = st.cells.length ∧
      st'.flHead = st.flHead := by
  have hnoS : RVal.loc H.size ∉ b'.fields := hsim.list_avoids_fresh hbody'.2
  have hbodyNew : BodyRel (Function.update (Function.update φ l none) H.size (some a)) b' pb' :=
    hbody'.of_agree fun j hj => by
      have hjs : j ≠ H.size := fun h => hnoS (h ▸ hj)
      have hjl : j ≠ l := fun h => hnoL (h ▸ hj)
      rw [Function.update_of_ne hjs, Function.update_of_ne hjl]
  exact simHeap_reuseInPlace hsim hc hb hφl hbodyNew

/-! ## 7. Free-List Reclamation & Recursive Release (`simHeap_freePush_dead`, `simHeap_dropAll`) -/

/-- Parking step: marking an unreferenced live cell `l` dead in `H` and removing `l` from `φ`
preserves `SimHeap` even before physically pushing `a` onto the free list (used internally when
`rcDecList` drops child fields before calling `freePush a`). -/
theorem simHeap_unmap_dead {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {fl : List Nat} {l : Nat} {rc : Nat} {b : Body}
    (hsim : SimHeap H st φ fl)
    (hc : H.cell? l = some (.live rc .dyn b))
    (hedge : edgeCount H l = 0) :
    SimHeap (setCell H l .dead) st (Function.update φ l none) fl := by
  have hl : l < H.size := (Array.getElem?_eq_some_iff.mp hc).1
  refine
    { live_mapped := by
        intro k rck bk hck
        rw [setCell_cell H l .dead hl k] at hck
        by_cases hkl : l = k
        · simp [hkl] at hck
        · rw [ite_eq_right hkl] at hck
          obtain ⟨ak, pbk, hφk, hltk, hcellk, hbodyk⟩ := hsim.live_mapped k rck bk hck
          have havoid : RVal.loc l ∉ bk.fields := fields_avoid hedge hck
          refine ⟨ak, pbk, by rw [Function.update_of_ne (Ne.symm hkl), hφk], hltk, hcellk,
            hbodyk.of_agree fun j hj => ?_⟩
          have hjl : j ≠ l := fun h => havoid (h ▸ hj)
          exact Function.update_of_ne hjl none φ
      only_live_mapped := by
        intro k ak hφ'
        by_cases hkl : k = l
        · subst hkl; rw [Function.update_self] at hφ'; cases hφ'
        · rw [Function.update_of_ne hkl] at hφ'
          obtain ⟨rck, bk, hck⟩ := hsim.only_live_mapped k ak hφ'
          exact ⟨rck, bk, by rw [setCell_cell H l .dead hl k, ite_eq_right (Ne.symm hkl)]; exact hck⟩
      inj := by
        intro k₁ k₂ ak h₁ h₂
        by_cases h₁l : k₁ = l
        · subst h₁l; rw [Function.update_self] at h₁; cases h₁
        · by_cases h₂l : k₂ = l
          · subst h₂l; rw [Function.update_self] at h₂; cases h₂
          · rw [Function.update_of_ne h₁l] at h₁
            rw [Function.update_of_ne h₂l] at h₂
            exact hsim.inj k₁ k₂ ak h₁ h₂
      freeList := hsim.freeList
      disjoint := by
        intro k ak hφ'
        by_cases hkl : k = l
        · subst hkl; rw [Function.update_self] at hφ'; cases hφ'
        · rw [Function.update_of_ne hkl] at hφ'
          exact hsim.disjoint k ak hφ' }

/-- Pushing an unmapped, non-free, in-bounds address `a` onto the intrusive free list preserves
`SimHeap` and leaves `cells.length` unchanged. -/
theorem simHeap_freePush_parked {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {fl : List Nat} {a : Nat}
    (hsim : SimHeap H st φ fl)
    (hlt : a < st.cells.length)
    (hunmapped : ∀ k, φ k ≠ some a)
    (hnotFree : a ∉ fl) :
    SimHeap H (st.freePush a) φ (a :: fl) ∧
      (st.freePush a).cells.length = st.cells.length := by
  refine ⟨?_, by simp [PhysState.freePush]⟩
  refine
    { live_mapped := by
        intro k rck bk hck
        obtain ⟨ak, pbk, hφk, hltk, hcellk, hbodyk⟩ := hsim.live_mapped k rck bk hck
        have hne : a ≠ ak := fun he => hunmapped k (he ▸ hφk)
        exact ⟨ak, pbk, hφk, by simpa [PhysState.freePush] using hltk,
          by simp only [PhysState.freePush]; rw [List.getElem?_set_ne hne]; exact hcellk, hbodyk⟩
      only_live_mapped := hsim.only_live_mapped
      inj := hsim.inj
      freeList := hsim.freeList.push hlt hnotFree
      disjoint := by
        intro k ak hφk hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hunmapped k hφk
        · exact hsim.disjoint k ak hφk hm }

/-- Marking a unique unreferenced cell `l` dead and pushing its address `a` onto the intrusive
free list preserves `SimHeap` with zero RAM growth. -/
theorem simHeap_freePush_dead {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {fl : List Nat} {l a : Nat} {b : Body}
    (hsim : SimHeap H st φ fl)
    (hc : H.cell? l = some (.live 1 .dyn b))
    (hφl : φ l = some a)
    (hedge : edgeCount H l = 0) :
    SimHeap (setCell H l .dead) (st.freePush a) (Function.update φ l none) (a :: fl) ∧
      (st.freePush a).cells.length = st.cells.length := by
  have hpark := simHeap_unmap_dead hsim hc hedge
  have hlt := hsim.addr_lt_length hφl
  have hunmapped : ∀ k, Function.update φ l none k ≠ some a := by
    intro k hk
    by_cases hkl : k = l
    · subst hkl; rw [Function.update_self] at hk; cases hk
    · rw [Function.update_of_ne hkl] at hk
      exact hkl (hsim.inj k l a hk hφl)
  exact simHeap_freePush_parked hpark hlt hunmapped (hsim.disjoint l a hφl)

/-- `simHeap_freePush_dead` directly from `Balance`. -/
theorem simHeap_freePush_dead_of_balance {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {fl : List Nat} {ext : Nat → Nat}
    {l a : Nat} {b : Body} {rest : List RVal}
    (hsim : SimHeap H st φ fl)
    (hc : H.cell? l = some (.live 1 .dyn b))
    (hφl : φ l = some a)
    (hb : Balance H ext (.loc l :: rest)) :
    SimHeap (setCell H l .dead) (st.freePush a) (Function.update φ l none) (a :: fl) ∧
      (st.freePush a).cells.length = st.cells.length := by
  obtain ⟨_, _, hedge⟩ := uniqueOf_exclusive hb (uniqueOf_loc.mpr ⟨b, hc⟩)
  exact simHeap_freePush_dead hsim hc hφl hedge

/-! ### Explicit Fuel Bound & Sequential Composition for `dropAll` / `rcDecList` -/

/-- Number of fields stored in a live dynamic cell (0 for dead/static cells). -/
def cellFields : Cell → Nat
  | .live _ .dyn b => b.fields.length
  | _ => 0

/-- Total number of fields across all live dynamic cells of `H`. -/
def totalFields (H : Heap false) : Nat := total cellFields H.cells.toList

/-- Explicit fuel sufficient for `PhysState.rcDecList` to simulate `Own.Rc.dropAll H vs`. -/
def decFuel (H : Heap false) (vs : List RVal) : Nat :=
  mass H + totalFields H + vs.length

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

theorem totalFields_set {H : Heap false} {l : Nat} {old : Cell}
    (hc : H.cell? l = some old) (c : Cell) :
    totalFields (setCell H l c) + cellFields old = totalFields H + cellFields c := by
  have he := total_set cellFields (xs := H.cells.toList) (i := l) (old := old)
    (by simpa [Heap.cell?] using hc) c
  simpa [totalFields, setCell, Array.set!_eq_setIfInBounds,
    Array.toList_setIfInBounds] using he

theorem mass_alloc (H : Heap false) (b : Body) :
    mass (H.alloc .rc b).2 = mass H + 1 := by
  simp [mass, Heap.alloc, total_append, total, cellMass, AllocPol.mode]

theorem totalFields_alloc (H : Heap false) (b : Body) :
    totalFields (H.alloc .rc b).2 = totalFields H + b.fields.length := by
  simp [totalFields, Heap.alloc, total_append, total, cellFields, AllocPol.mode]

theorem releaseOne_append {H H' : Heap false} {v : RVal} {xs ys ps' : List RVal}
    (h : releaseOne H v xs = some (H', ps')) :
    releaseOne H v (xs ++ ys) = some (H', ps' ++ ys) := by
  cases v with
  | loc l =>
    cases hc : H.cell? l with
    | none => simp [releaseOne, hc] at h
    | some c =>
      cases c with
      | dead => simp [releaseOne, hc] at h
      | live rc m b =>
        cases m with
        | static =>
          simp only [releaseOne, hc, Option.some.injEq, Prod.mk.injEq] at h ⊢
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨rfl, rfl⟩
        | dyn =>
          cases rc with
          | zero => simp [releaseOne, hc] at h
          | succ rc =>
            cases rc with
            | zero =>
              simp only [releaseOne, hc, Option.some.injEq, Prod.mk.injEq] at h ⊢
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨rfl, by simp [List.append_assoc]⟩
            | succ rc =>
              simp only [releaseOne, hc, Option.some.injEq, Prod.mk.injEq] at h ⊢
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨rfl, rfl⟩
  | lit _ | ctor0 _ | erased =>
    simp only [releaseOne, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩

theorem releaseOne_append_none {H : Heap false} {v : RVal} {xs ys : List RVal}
    (h : releaseOne H v xs = none) :
    releaseOne H v (xs ++ ys) = none := by
  cases v with
  | loc l =>
    cases hc : H.cell? l with
    | none => simp [releaseOne, hc]
    | some c =>
      cases c with
      | dead => simp [releaseOne, hc]
      | live rc m b =>
        cases m with
        | static => simp [releaseOne, hc] at h
        | dyn =>
          cases rc with
          | zero => simp [releaseOne, hc]
          | succ rc =>
            cases rc <;> simp [releaseOne, hc] at h
  | lit _ | ctor0 _ | erased => simp [releaseOne] at h

/-- `Own.Rc.dropAll` processes appended worklists sequentially left-to-right. -/
theorem dropAll_append (H : Heap false) (xs ys : List RVal) :
    dropAll H (xs ++ ys) = (dropAll H xs).bind (fun H' => dropAll H' ys) := by
  match hxs : xs with
  | [] => simp [dropAll_nil]
  | v :: rest =>
    rw [List.cons_append]
    cases hstep : releaseOne H v rest with
    | none =>
      have hstep' := releaseOne_append_none (ys := ys) hstep
      rw [dropAll_cons_none hstep', dropAll_cons_none hstep]
      rfl
    | some p =>
      rcases p with ⟨H', ps'⟩
      have hstep' := releaseOne_append (ys := ys) hstep
      rw [dropAll_cons_step hstep', dropAll_cons_step hstep]
      exact dropAll_append H' ps' ys
termination_by (mass H, xs.length)
decreasing_by
  have hd := Prod.lex_def.mp (releaseOne_decreases hstep)
  apply Prod.lex_def.mpr
  rcases hd with hd | ⟨he, hd⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨he, by omega⟩

theorem releaseOne_mass_totalFields_le {H H' : Heap false} {v : RVal} {ps ps' : List RVal}
    (h : releaseOne H v ps = some (H', ps')) :
    mass H' ≤ mass H ∧ totalFields H' ≤ totalFields H := by
  cases v with
  | loc l =>
    cases hc : H.cell? l with
    | none => simp [releaseOne, hc] at h
    | some c =>
      cases c with
      | dead => simp [releaseOne, hc] at h
      | live rc m b =>
        cases m with
        | static =>
          simp only [releaseOne, hc, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨Nat.le_refl _, Nat.le_refl _⟩
        | dyn =>
          cases rc with
          | zero => simp [releaseOne, hc] at h
          | succ rc =>
            cases rc with
            | zero =>
              simp only [releaseOne, hc, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have hm := mass_set hc .dead
              have hf := totalFields_set hc .dead
              simp only [cellMass, cellFields] at hm hf
              exact ⟨by omega, by omega⟩
            | succ rc =>
              simp only [releaseOne, hc, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have hm := mass_set hc (.live (rc + 1) .dyn b)
              have hf := totalFields_set hc (.live (rc + 1) .dyn b)
              simp only [cellMass, cellFields] at hm hf
              exact ⟨by omega, by omega⟩
  | lit _ | ctor0 _ | erased =>
    simp only [releaseOne, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem dropAll_mass_totalFields_le (H : Heap false) (vs : List RVal) {H' : Heap false}
    (h : dropAll H vs = some H') :
    mass H' ≤ mass H ∧ totalFields H' ≤ totalFields H := by
  match hvs : vs with
  | [] =>
    rw [dropAll_nil] at h
    cases h
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | v :: ps =>
    cases hstep : releaseOne H v ps with
    | none => rw [dropAll_cons_none hstep] at h; cases h
    | some p =>
      rcases p with ⟨H₁, ps₁⟩
      rw [dropAll_cons_step hstep] at h
      have hle₁ := releaseOne_mass_totalFields_le hstep
      have hle₂ := dropAll_mass_totalFields_le H₁ ps₁ h
      exact ⟨Nat.le_trans hle₂.1 hle₁.1, Nat.le_trans hle₂.2 hle₁.2⟩
termination_by (mass H, vs.length)
decreasing_by
  have hd := Prod.lex_def.mp (releaseOne_decreases hstep)
  apply Prod.lex_def.mpr
  rcases hd with hd | ⟨he, hd⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨he, by omega⟩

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
    rw [dropAll_nil] at hdrop
    cases hdrop
    exact hc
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
      have hvne : v ≠ .loc l := by
        intro he; subst he; simp [refsIn] at href0
      have hb₁ : Balance H₁ ext ps₁ := by
        obtain ⟨H₁', ps₁', hstep', hb₁'⟩ := releaseOne_balance hb
        rw [hstep] at hstep'
        cases hstep'
        exact hb₁'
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

/-- `PhysState.rcDecList` is monotone in its fuel parameter. -/
theorem rcDecList_fuel_mono :
    ∀ {fuel₁ fuel₂ : Nat} {st st' : PhysState} {vs : List PhysVal},
      st.rcDecList fuel₁ vs = some st' → fuel₁ ≤ fuel₂ → st.rcDecList fuel₂ vs = some st'
  | _, _, _, _, [], h, _ => by simpa [PhysState.rcDecList] using h
  | 0, _, _, _, _ :: _, h, _ => by simp [PhysState.rcDecList] at h
  | fuel₁ + 1, fuel₂, st, st', v :: vs, h, hle => by
    obtain ⟨fuel₂', rfl⟩ : ∃ f, fuel₂ = f + 1 := ⟨fuel₂ - 1, by omega⟩
    have hle' : fuel₁ ≤ fuel₂' := by omega
    cases v with
    | imm w =>
      simp only [PhysState.rcDecList] at h ⊢
      exact rcDecList_fuel_mono h hle'
    | ptr a =>
      simp only [PhysState.rcDecList] at h ⊢
      cases hcell : st.cells[a]? with
      | none => simp [hcell] at h
      | some c =>
        simp only [hcell] at h ⊢
        cases c with
        | free _ => simp at h
        | live rc b =>
          by_cases h0 : rc = 0
          · simp [h0] at h
          · by_cases h1 : rc = 1
            · subst h1
              simp only [beq_iff_eq, ite_true, bind, Option.bind] at h ⊢
              cases hsub : st.rcDecList fuel₁ b.fields with
              | none => simp [hsub] at h
              | some st₁ =>
                rw [hsub] at h
                rw [rcDecList_fuel_mono hsub hle']
                exact rcDecList_fuel_mono h hle'
            · simp only [beq_iff_eq, h0, h1, ite_false] at h ⊢
              exact rcDecList_fuel_mono h hle'

/-- Balance re-partitioning helper: move a suffix of pending references into `external`. -/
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

/-- **Complete Recursive Release Simulation (`simHeap_dropAll`):**
Under `Balance H ext vs` and `SimHeap H st φ fl`, for any `fuel ≥ decFuel H vs`,
`Own.Rc.dropAll H vs` and `PhysState.rcDecList fuel pvs` both succeed, preserving `SimHeap`
and `Balance`, with ZERO RAM growth (`st'.cells.length = st.cells.length`), zero free-list
leakage (every logically freed cell is pushed onto `fl'`), address stability for surviving
cells, and non-interference on unmapped non-free slots. -/
theorem simHeap_dropAll (H : Heap false) (vs : List RVal)
    {st : PhysState} {φ : Nat → Option Nat} {fl : List Nat}
    {ext : Nat → Nat} {pvs : List PhysVal} {fuel : Nat}
    (hsim : SimHeap H st φ fl)
    (hb : Balance H ext vs)
    (hvs : List.Forall₂ (ValRel φ) vs pvs)
    (hfuel : decFuel H vs ≤ fuel) :
    ∃ H' st' φ' fl',
      dropAll H vs = some H' ∧
      st.rcDecList fuel pvs = some st' ∧
      SimHeap H' st' φ' fl' ∧
      Balance H' ext [] ∧
      st'.cells.length = st.cells.length ∧
      (∀ k a, φ' k = some a → φ k = some a) ∧
      (∃ pushed, fl' = pushed ++ fl ∧ ∀ a ∈ pushed, ∃ k, φ k = some a) ∧
      (∀ k a, φ k = some a → φ' k = none → a ∈ fl') ∧
      (∀ a, a < st.cells.length → (∀ k, φ k ≠ some a) → a ∉ fl →
        st'.cells[a]? = st.cells[a]?) := by
  match hvsEq : vs, hvs with
  | [], .nil =>
    refine ⟨H, st, φ, fl, dropAll_nil H, by simp [PhysState.rcDecList], hsim, hb, rfl,
      fun _ _ h => h, ⟨[], rfl, fun _ h => by cases h⟩,
      (fun k a h₁ h₂ => by rw [h₁] at h₂; cases h₂), (fun _ _ _ _ => rfl)⟩
  | v :: rest, .cons hv hrest =>
    have hfuelPos : 1 ≤ fuel := by
      unfold decFuel at hfuel
      simp only [List.length_cons] at hfuel
      omega
    obtain ⟨fuel', rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    by_cases himm : v.isImm = true
    · have hpv : _ = PhysVal.imm v := hv.imm_eq himm
      subst hpv
      have hstep : releaseOne H v rest = some (H, rest) := by
        cases v <;> simp [RVal.isImm, releaseOne] at himm ⊢
      have hbRest : Balance H ext rest := by
        cases v <;> simp [RVal.isImm] at himm
        · simpa [Balance, refsIn] using hb
        · simpa [Balance, refsIn] using hb
        · simpa [Balance, refsIn] using hb
      have hfuelRest : decFuel H rest ≤ fuel' := by
        simp only [decFuel, List.length_cons] at hfuel ⊢; omega
      obtain ⟨H', st', φ', fl', hdrop, hdec, hsim', hb', hlen, hsub, hfl, hleak, huntouch⟩ :=
        simHeap_dropAll H rest hsim hbRest hrest hfuelRest
      refine ⟨H', st', φ', fl', ?_, ?_, hsim', hb', hlen, hsub, hfl, hleak, huntouch⟩
      · rw [dropAll_cons_step hstep]; exact hdrop
      · simpa [PhysState.rcDecList] using hdec
    · cases v with
      | lit _ | ctor0 _ | erased => simp [RVal.isImm] at himm
      | loc l =>
        obtain ⟨a, rfl, hφl⟩ := ValRel.loc_iff.mp hv
        have hdynPos : 0 < dynCount H l := by
          have hbl := hb l; simp [refsIn] at hbl; omega
        cases hc : H.cell? l with
        | none => simp [dynCount, hc] at hdynPos
        | some c =>
          cases c with
          | dead => simp [dynCount, hc] at hdynPos
          | live rc m b =>
            cases m with
            | static => simp [dynCount, hc] at hdynPos
            | dyn =>
              cases rc with
              | zero => simp [dynCount, hc] at hdynPos
              | succ rc =>
                cases rc with
                | zero =>
                  -- Final release: rc == 1
                  obtain ⟨pb, hal, hcellA, hbody⟩ := hsim.live_at hc hφl
                  obtain ⟨_, _, hedgeL, hrefsFields, _, _, _⟩ := reuse_exclusive hc hb
                  let H₁ := setCell H l .dead
                  let φ₁ := Function.update φ l none
                  have hsim₁ : SimHeap H₁ st φ₁ fl := simHeap_unmap_dead hsim hc hedgeL
                  have hbFree : Balance H₁ ext (b.fields ++ rest) := balance_free hc hb
                  have hbFields : Balance H₁ (fun k => ext k + refsIn k rest) b.fields :=
                    balance_split_pending hbFree
                  have hnoLFields : RVal.loc l ∉ b.fields := refsIn_eq_zero hrefsFields
                  have hforFields : List.Forall₂ (ValRel φ₁) b.fields pb.fields :=
                    ValRel.list_of_agree hbody.2 fun k hk => by
                      have hne : k ≠ l := fun h => hnoLFields (h ▸ hk)
                      exact Function.update_of_ne hne none φ
                  have hmass₁ : mass H₁ + 1 = mass H := by
                    have hm := mass_set hc .dead; simp only [cellMass] at hm; exact hm
                  have hfields₁ : totalFields H₁ + b.fields.length = totalFields H := by
                    have hf := totalFields_set hc .dead; simp only [cellFields] at hf; exact hf
                  have hfuelFields : decFuel H₁ b.fields ≤ fuel' := by
                    simp only [decFuel, List.length_cons] at hfuel ⊢; omega
                  obtain ⟨H₂, st₁, φ₂, fl₂, hdrop₁, hdec₁, hsim₂, hb₂ext, hlen₁, hsub₁,
                      ⟨pushed₁, hfl₂Eq, hpushed₁⟩, hleak₁, huntouch₁⟩ :=
                    simHeap_dropAll H₁ b.fields hsim₁ hbFields hforFields hfuelFields
                  have hb₂ : Balance H₂ ext rest := balance_merge_pending hb₂ext
                  have hφ₁NeA : ∀ k, φ₁ k ≠ some a := by
                    intro k hk
                    dsimp only [φ₁] at hk
                    by_cases hkl : k = l
                    · subst hkl; rw [Function.update_self] at hk; cases hk
                    · rw [Function.update_of_ne hkl] at hk
                      exact hkl (hsim.inj k l a hk hφl)
                  have hφ₂NeA : ∀ k, φ₂ k ≠ some a := fun k hk => hφ₁NeA k (hsub₁ k a hk)
                  have haNotFl₂ : a ∉ fl₂ := by
                    rw [hfl₂Eq]
                    intro hm
                    rcases List.mem_append.mp hm with hm | hm
                    · obtain ⟨k, hk⟩ := hpushed₁ a hm
                      exact hφ₁NeA k hk
                    · exact hsim.disjoint l a hφl hm
                  let st₂ := st₁.freePush a
                  have ⟨hsim₂', hlen₂⟩ :=
                    simHeap_freePush_parked hsim₂ (by omega) hφ₂NeA haNotFl₂
                  have hsub₁₀ : ∀ k x, φ₂ k = some x → φ k = some x := by
                    intro k x hkx
                    have h1 := hsub₁ k x hkx
                    dsimp only [φ₁] at h1
                    by_cases hkl : k = l
                    · subst hkl; rw [Function.update_self] at h1; cases h1
                    · rwa [Function.update_of_ne hkl] at h1
                  have hforRest₂ : List.Forall₂ (ValRel φ₂) rest _ :=
                    hsim₂.list_valRel_of_submap hsub₁₀ hrest fun k hk => by
                      have hp := refsIn_pos hk
                      have hbk := hb₂ k
                      omega
                  have hle₂ := dropAll_mass_totalFields_le H₁ b.fields hdrop₁
                  have hfuelRest : decFuel H₂ rest ≤ fuel' := by
                    simp only [decFuel, List.length_cons] at hfuel ⊢; omega
                  obtain ⟨H₃, st₃, φ₃, fl₃, hdrop₂, hdec₂, hsim₃, hb₃, hlen₃, hsub₂,
                      ⟨pushed₂, hfl₃Eq, hpushed₂⟩, hleak₂, huntouch₂⟩ :=
                    simHeap_dropAll H₂ rest hsim₂' hb₂ hforRest₂ hfuelRest
                  refine ⟨H₃, st₃, φ₃, fl₃, ?_, ?_, hsim₃, hb₃,
                    by omega,
                    (fun k x hkx => hsub₁₀ k x (hsub₂ k x hkx)),
                    ⟨pushed₂ ++ a :: pushed₁, ?_, ?_⟩,
                    ?_, ?_⟩
                  · rw [dropAll_cons_step (releaseOne_final hc rest), dropAll_append, hdrop₁]
                    exact hdrop₂
                  · simp only [PhysState.rcDecList, hcellA, beq_iff_eq, ite_true, bind, Option.bind,
                      hdec₁]
                    exact hdec₂
                  · rw [hfl₃Eq, hfl₂Eq]; simp [List.append_assoc]
                  · intro x hx
                    rcases List.mem_append.mp hx with hx | hx
                    · obtain ⟨k, hk⟩ := hpushed₂ x hx
                      exact ⟨k, hsub₁₀ k x hk⟩
                    · rcases List.mem_cons.mp hx with rfl | hx
                      · exact ⟨l, hφl⟩
                      · obtain ⟨k, hk⟩ := hpushed₁ x hx
                        dsimp only [φ₁] at hk
                        by_cases hkl : k = l
                        · subst hkl; rw [Function.update_self] at hk; cases hk
                        · rw [Function.update_of_ne hkl] at hk
                          exact ⟨k, hk⟩
                  · intro k x hφk hφ₃k
                    by_cases hkl : k = l
                    · subst hkl
                      rw [hφl] at hφk; cases hφk
                      rw [hfl₃Eq]; simp
                    · have hφ₁k : φ₁ k = some x := by
                        dsimp only [φ₁]; rw [Function.update_of_ne hkl]; exact hφk
                      cases hφ₂k : φ₂ k with
                      | none =>
                        have hmem := hleak₁ k x hφ₁k hφ₂k
                        rw [hfl₃Eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hmem)
                      | some x₂ =>
                        have heq := hsub₁ k x₂ hφ₂k
                        rw [hφ₁k] at heq; cases heq
                        exact hleak₂ k x hφ₂k hφ₃k
                  · intro a₀ ha₀ hne₀ hnotfl₀
                    have ha₀NeA : a₀ ≠ a := fun he => hne₀ l (he ▸ hφl)
                    have hne₁ : ∀ k, φ₁ k ≠ some a₀ := by
                      intro k hk
                      dsimp only [φ₁] at hk
                      by_cases hkl : k = l
                      · subst hkl; rw [Function.update_self] at hk; cases hk
                      · rw [Function.update_of_ne hkl] at hk
                        exact hne₀ k hk
                    have hne₂ : ∀ k, φ₂ k ≠ some a₀ := fun k hk => hne₁ k (hsub₁ k a₀ hk)
                    have hnotfl₂ : a₀ ∉ a :: fl₂ := by
                      intro hm
                      rcases List.mem_cons.mp hm with rfl | hm
                      · exact ha₀NeA rfl
                      · rw [hfl₂Eq] at hm
                        rcases List.mem_append.mp hm with hm | hm
                        · obtain ⟨k, hk⟩ := hpushed₁ a₀ hm
                          exact hne₁ k hk
                        · exact hnotfl₀ hm
                    have hu₃ := huntouch₂ a₀ (by omega) hne₂ hnotfl₂
                    have hu₂ : st₂.cells[a₀]? = st₁.cells[a₀]? := by
                      simp only [st₂, PhysState.freePush]
                      exact List.getElem?_set_ne (Ne.symm ha₀NeA)
                    have hu₁ := huntouch₁ a₀ ha₀ hne₁ hnotfl₀
                    rw [hu₃, hu₂, hu₁]
                | succ rc =>
                  -- Shared decrement: rc + 2 → rc + 1
                  obtain ⟨pb, _, hcellA, hbody⟩ := hsim.live_at hc hφl
                  let H₁ := setCell H l (.live (rc + 1) .dyn b)
                  let st₁ : PhysState := { st with cells := st.cells.set a (.live (rc + 1) pb) }
                  have hsim₁ : SimHeap H₁ st₁ φ fl := simHeap_set_rc hsim hc hφl hcellA hbody
                  have hb₁ : Balance H₁ ext rest := balance_shared hc hb
                  have hmass₁ : mass H₁ < mass H := mass_dec_lt hc
                  have hfields₁ : totalFields H₁ = totalFields H := by
                    have hf := totalFields_set hc (.live (rc + 1) .dyn b)
                    dsimp only [H₁]
                    simp only [cellFields] at hf; omega
                  have hfuelRest : decFuel H₁ rest ≤ fuel' := by
                    simp only [decFuel, List.length_cons] at hfuel ⊢; omega
                  obtain ⟨H', st', φ', fl', hdrop, hdec, hsim', hb', hlen, hsub, hfl, hleak, huntouch⟩ :=
                    simHeap_dropAll H₁ rest hsim₁ hb₁ hrest hfuelRest
                  have hstep : releaseOne H (.loc l) rest = some (H₁, rest) := by
                    simp [releaseOne, hc, H₁]
                  refine ⟨H', st', φ', fl', ?_, ?_, hsim', hb', by simpa [st₁] using hlen,
                    hsub, hfl, hleak, ?_⟩
                  · rw [dropAll_cons_step hstep]; exact hdrop
                  · have hne0 : rc + 2 ≠ 0 := by omega
                    have hne1 : rc + 2 ≠ 1 := by omega
                    simp only [PhysState.rcDecList, hcellA, beq_iff_eq, hne0, hne1, ite_false]
                    simpa [st₁] using hdec
                  · intro a₀ ha₀ hne₀ hnotfl₀
                    have ha₀NeA : a₀ ≠ a := fun he => hne₀ l (he ▸ hφl)
                    have hu := huntouch a₀ (by simpa [st₁] using ha₀) hne₀ hnotfl₀
                    rw [hu]
                    simp only [st₁]
                    exact List.getElem?_set_ne (Ne.symm ha₀NeA)
termination_by (mass H, vs.length)
decreasing_by
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · exact Prod.Lex.left _ _ (mass_free_lt hc)
  · exact Prod.Lex.left _ _ (Nat.lt_of_le_of_lt hle₂.1 (mass_free_lt hc))
  · exact Prod.Lex.left _ _ (mass_dec_lt hc)

/-- Single-value release step (`simHeap_dec_step`): specializes `simHeap_dropAll` to dropping a
single value `v` while retaining all `rest` and `external` roots with unchanged physical addresses. -/
theorem simHeap_dec_step {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {fl : List Nat} {ext : Nat → Nat}
    {v : RVal} {pv : PhysVal} {rest : List RVal} {fuel : Nat}
    (hsim : SimHeap H st φ fl)
    (hb : Balance H ext (v :: rest))
    (hv : ValRel φ v pv)
    (hfuel : decFuel H [v] ≤ fuel) :
    ∃ H' st' φ' fl',
      dropAll H [v] = some H' ∧
      st.rcDecList fuel [pv] = some st' ∧
      SimHeap H' st' φ' fl' ∧
      Balance H' ext rest ∧
      st'.cells.length = st.cells.length ∧
      (∀ k a, φ' k = some a → φ k = some a) ∧
      (∀ k a, φ k = some a → φ' k = none → a ∈ fl') ∧
      (∀ u pu, ValRel φ u pu → (ExternalRoot ext u ∨ u ∈ rest) → ValRel φ' u pu) := by
  have hbSingle : Balance H (fun k => ext k + refsIn k rest) [v] :=
    balance_split_pending (xs := [v]) (ys := rest) hb
  obtain ⟨H', st', φ', fl', hdrop, hdec, hsim', hb'ext, hlen, hsub, _, hleak, _⟩ :=
    simHeap_dropAll H [v] hsim hbSingle (.cons hv .nil) hfuel
  have hb' : Balance H' ext rest := balance_merge_pending hb'ext
  refine ⟨H', st', φ', fl', hdrop, hdec, hsim', hb', hlen, hsub, hleak, ?_⟩
  intro u pu hu hsurv
  refine hsim'.valRel_of_submap hsub hu fun l he => ?_
  subst he
  have hbl := hb' l
  rcases hsurv with hext | hmem
  · simp only [ExternalRoot] at hext; omega
  · have hp := refsIn_pos hmem; omega

/-- `simHeap_dropAll` additionally preserving `Own.Rc.HeapOk`. -/
theorem simHeap_dropAll_heapOk {H : Heap false} {vs : List RVal}
    {st : PhysState} {φ : Nat → Option Nat} {fl : List Nat}
    {ext : Nat → Nat} {pvs : List PhysVal} {fuel : Nat}
    (hsim : SimHeap H st φ fl)
    (hok : HeapOk H)
    (hb : Balance H ext vs)
    (hvs : List.Forall₂ (ValRel φ) vs pvs)
    (hfuel : decFuel H vs ≤ fuel) :
    ∃ H' st' φ' fl',
      dropAll H vs = some H' ∧
      st.rcDecList fuel pvs = some st' ∧
      SimHeap H' st' φ' fl' ∧
      Balance H' ext [] ∧
      HeapOk H' ∧
      st'.cells.length = st.cells.length := by
  obtain ⟨H', st', φ', fl', hdrop, hdec, hsim', hb', hlen, _, _, _, _⟩ :=
    simHeap_dropAll H vs hsim hb hvs hfuel
  obtain ⟨H'', hdrop'', _, hok'⟩ := dropAll_heapOk H vs hb hok
  rw [hdrop] at hdrop''
  cases hdrop''
  exact ⟨H', st', φ', fl', hdrop, hdec, hsim', hb', hok', hlen⟩

/-! ## 8. Plain-RC Operations (`simHeap_reset`, `simHeap_reuseSlot`, `simHeap_dropSlot`, `simHeap_ensureUnique`) -/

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

theorem length_filterMap_zipIdx_le {α : Type} (xs : List α) (p : Nat → Bool) (k : Nat) :
    ((xs.zipIdx k).filterMap fun (x, j) => if p j then some x else none).length ≤ xs.length :=
  Nat.le_trans (List.length_filterMap_le _ _) (by simp)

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

/-- Exact simulation of `Own.Plain.evalResetMask` by `PhysState.resetCell`:
- on unique cells (`rc = 1`): overwrites cell `a` in place with `physResetShell ctor`, drops
  dead fields via `rcDecList`, and returns `some a` matching `.loc H.size` (`SlotRel`);
- on shared cells (`rc > 1`, `uniq = false`): increments live fields, decrements `rc`, and
  returns `none` matching `.erased` (`SlotRel`).
In both cases `st'.cells.length = st.cells.length` (ZERO allocations!). -/
theorem simHeap_reset {ρ : Env} {H H' : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {fl : List Nat} {ext : Nat → Nat}
    {x : IxCC.Fir.Var} {l a mask fuel : Nat} {ctor : IxCC.Fir.CtorInfo} {uniq : Bool}
    {sv : RVal} {rest : List RVal}
    (hsim : SimHeap H st φ fl)
    (hx : ρ.get? x = some (.loc l))
    (hφl : φ l = some a)
    (hb : Balance H ext (.loc l :: rest))
    (hfuel : mass H + totalFields H + ctor.arity ≤ fuel)
    (heval : evalResetMask ρ H x ctor mask uniq = .ok (sv, H')) :
    ∃ slot st' φ' fl',
      st.resetCell fuel a ctor mask uniq = some (slot, st') ∧
      SimHeap H' st' φ' fl' ∧
      SlotRel φ' sv slot ∧
      st'.cells.length = st.cells.length ∧
      (∀ l₀, sv = .loc l₀ → H'.cell? l₀ = some (.live 1 .dyn (resetShell ctor))) ∧
      (∀ rc b, H.cell? l = some (.live rc .dyn b) →
        let liveFields := (b.fields.zipIdx).filterMap fun (u, j) =>
          if Nat.testBit mask j then some u else none
        Balance H' ext (sv :: (liveFields ++ rest)) ∧
        ∀ u pu, ValRel φ u pu → (ExternalRoot ext u ∨ u ∈ liveFields ∨ u ∈ rest) →
          ValRel φ' u pu) := by
  have hdynPos : 0 < dynCount H l := by
    have hbl := hb l; simp [refsIn] at hbl; omega
  obtain ⟨rc, b, hc⟩ := hsim.only_live_mapped l a hφl
  have hrcPos : 0 < rc := by simpa [dynCount, hc] using hdynPos
  obtain ⟨pb, _, hcellA, hbody⟩ := hsim.live_at hc hφl
  simp only [evalResetMask, hx, hc] at heval
  by_cases hfls : ctor.fieldless = true
  · simp [hfls] at heval
  · simp only [hfls] at heval
    cases rc with
    | zero => omega
    | succ rc =>
      cases rc with
      | zero =>
        -- Unique path: rc == 1
        let deadFields := (b.fields.zipIdx).filterMap fun (u, j) =>
          if !Nat.testBit mask j then some u else none
        let liveFields := (b.fields.zipIdx).filterMap fun (u, j) =>
          if Nat.testBit mask j then some u else none
        let pDeadFields := (pb.fields.zipIdx).filterMap fun (u, j) =>
          if !Nat.testBit mask j then some u else none
        let φ₁ := Function.update (Function.update φ l none) H.size (some a)
        let st₁ := st.reuseInPlace a (physResetShell ctor)
        obtain ⟨H₁, hreuse, hsim₁, hlen₁, _⟩ :=
          simHeap_reuseInPlace hsim hc hb hφl (bodyRel_resetShell φ₁ ctor)
        have hH₁Eq : H₁ = reusedHeap H l (resetShell ctor) :=
          (reuseCell_of_some hc hreuse).2
        simp only [hreuse] at heval
        have hmassEq : ∀ k, refsIn k (b.fields ++ rest) =
            refsIn k ((resetShell ctor).fields ++ (b.fields ++ rest)) := by
          intro k
          rw [refsIn_append, refsIn_append, refsIn_imms k (resetShell_fields_imm ctor),
            Nat.zero_add, refsIn_append]
        obtain ⟨H₁', hreuse', hb₁⟩ := reuseCell_balance hc hb hmassEq
        rw [hreuse] at hreuse'
        simp only [Option.some.injEq, Prod.mk.injEq] at hreuse'
        obtain ⟨_, rfl⟩ := hreuse'
        have hbDead : Balance H₁ (fun k => ext k + refsIn k (.loc H.size :: (liveFields ++ rest)))
            deadFields := by
          intro k
          have h1 := hb₁ k
          have hpart := refsIn_filterMap_zipIdx_partition k (fun j => Nat.testBit mask j) b.fields 0
          simp only [refsIn, refsIn_append] at h1 ⊢
          have hpart' : refsIn k liveFields + refsIn k deadFields = refsIn k b.fields := hpart
          omega
        obtain ⟨_, _, _, hrefsFields, _, _, hrefsFresh⟩ := reuse_exclusive hc hb
        have hnoL : RVal.loc l ∉ b.fields := refsIn_eq_zero hrefsFields
        have hnoS : RVal.loc H.size ∉ b.fields := refsIn_eq_zero hrefsFresh
        have hforDead₀ : List.Forall₂ (ValRel φ) deadFields pDeadFields :=
          forall₂_filterMap_zipIdx hbody.2 (fun j => !Nat.testBit mask j) 0
        have hforDead : List.Forall₂ (ValRel φ₁) deadFields pDeadFields :=
          ValRel.list_of_agree hforDead₀ fun k hk => by
            have hm := mem_of_mem_filterMap_zipIdx (xs := b.fields)
              (p := fun j => !Nat.testBit mask j) (k := 0) hk
            have hks : k ≠ H.size := fun h => hnoS (h ▸ hm)
            have hkl : k ≠ l := fun h => hnoL (h ▸ hm)
            dsimp only [φ₁]
            rw [Function.update_of_ne hks, Function.update_of_ne hkl]
        have hmassH₁ : mass H₁ = mass H := by
          rw [hH₁Eq, reusedHeap, mass_alloc]
          have hm := mass_set hc .dead; simp only [cellMass] at hm; omega
        have hfieldsH₁ : totalFields H₁ + b.fields.length = totalFields H + ctor.arity := by
          rw [hH₁Eq, reusedHeap, totalFields_alloc]
          have hf := totalFields_set hc .dead
          simp only [cellFields, resetShell, List.length_replicate] at hf ⊢
          omega
        have hdeadLen : deadFields.length ≤ b.fields.length :=
          length_filterMap_zipIdx_le b.fields (fun j => !Nat.testBit mask j) 0
        have hfuelDead : decFuel H₁ deadFields ≤ fuel := by
          unfold decFuel; omega
        obtain ⟨H₂, st₂, φ₂, fl₂, hdrop, hdec, hsim₂, hb₂ext, hlen₂, hsub₂, _, _, _⟩ :=
          simHeap_dropAll H₁ deadFields hsim₁ hbDead hforDead hfuelDead
        have hH₂Eq : sv = .loc H.size ∧ H₂ = H' := by
          change IxCC.Sem.Result.ofOption ((dropAll H₁ deadFields).map (RVal.loc H.size, ·)) =
            IxCC.Sem.Result.ok (sv, H') at heval
          rw [hdrop] at heval
          simp only [Option.map_some, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.ok.injEq,
            Prod.mk.injEq] at heval
          exact ⟨heval.1.symm, heval.2⟩
        obtain ⟨rfl, rfl⟩ := hH₂Eq
        have hslotLive : 0 < dynCount H₂ H.size := by
          have h2 := hb₂ext H.size
          simp only [refsIn, ite_true] at h2
          omega
        have hvalSlot : ValRel φ₂ (.loc H.size) (.ptr a) :=
          hsim₂.valRel_of_submap hsub₂ (by simp only [ValRel, Function.update_self])
            (fun _ he => by cases he; exact hslotLive)
        have hcellH₁ : H₁.cell? H.size = some (.live 1 .dyn (resetShell ctor)) := by
          rw [hH₁Eq]; exact reusedHeap_new H l (resetShell ctor)
        have hcellH₂ : H₂.cell? H.size = some (.live 1 .dyn (resetShell ctor)) :=
          dropAll_preserves_unique_external H₁ deadFields hbDead hcellH₁
            (by simp [refsIn]) hdrop
        have hb₂ : Balance H₂ ext (.loc H.size :: (liveFields ++ rest)) :=
          balance_merge_pending hb₂ext
        obtain ⟨hextL, hrefsRestL, _, _, _, _, _⟩ := reuse_exclusive hc hb
        have hsurv₂ : ∀ u pu, ValRel φ u pu →
            (ExternalRoot ext u ∨ u ∈ liveFields ∨ u ∈ rest) → ValRel φ₂ u pu := by
          intro u pu hu hsurv
          have huNeL : u ≠ .loc l := by
            intro he; subst he
            rcases hsurv with hext | hmem | hmem
            · simp [ExternalRoot, hextL] at hext
            · exact hnoL (mem_of_mem_filterMap_zipIdx (xs := b.fields)
                (p := fun j => Nat.testBit mask j) (k := 0) hmem)
            · exact refsIn_eq_zero hrefsRestL hmem
          have huNeS : u ≠ .loc H.size := hsim.valRel_ne_fresh hu
          have hu₁ : ValRel φ₁ u pu := hu.of_agree fun k hk => by
            have hks : k ≠ H.size := fun h => huNeS (by rw [hk, h])
            have hkl : k ≠ l := fun h => huNeL (by rw [hk, h])
            dsimp only [φ₁]
            rw [Function.update_of_ne hks, Function.update_of_ne hkl]
          refine hsim₂.valRel_of_submap hsub₂ hu₁ fun k hk => ?_
          subst hk
          have h2 := hb₂ k
          rcases hsurv with hext | hmem | hmem
          · simp only [ExternalRoot] at hext; omega
          · have hp := refsIn_pos hmem
            simp only [refsIn, refsIn_append] at h2; omega
          · have hp := refsIn_pos hmem
            simp only [refsIn, refsIn_append] at h2; omega
        refine ⟨some a, st₂, φ₂, fl₂, ?_, hsim₂, hvalSlot, hlen₂.trans hlen₁, ?_, ?_⟩
        · simp only [PhysState.resetCell, hcellA, beq_iff_eq, ite_true, bind, Option.bind]
          change (st₁.rcDecList fuel pDeadFields).bind (fun st₂ => some (some a, st₂)) =
            some (some a, st₂)
          rw [hdec]; rfl
        · intro l₀ hl₀; cases hl₀; exact hcellH₂
        · intro rc₀ b₀ hc₀
          rw [hc] at hc₀
          simp only [Option.some.injEq, Cell.live.injEq] at hc₀
          obtain ⟨_, _, rfl⟩ := hc₀
          exact ⟨hb₂, hsurv₂⟩
      | succ rc =>
        -- Shared path: rc + 2
        by_cases huniq : uniq = true
        · simp [huniq] at heval
        · have huniqF : uniq = false := Bool.eq_false_iff.mpr huniq
          simp only [huniqF, Bool.false_eq_true, ite_false] at heval
          let liveFields := (b.fields.zipIdx).filterMap fun (u, j) =>
            if Nat.testBit mask j then some u else none
          let pLiveFields := (pb.fields.zipIdx).filterMap fun (u, j) =>
            if Nat.testBit mask j then some u else none
          have hdup : ∀ u ∈ liveFields, CanDup H u := fun u hu =>
            canDup_field hb hc (mem_of_mem_filterMap_zipIdx (xs := b.fields)
              (p := fun j => Nat.testBit mask j) (k := 0) hu)
          obtain ⟨H₁, hincL, hb₁⟩ := incList_balance hb hdup
          have hforLive : List.Forall₂ (ValRel φ) liveFields pLiveFields :=
            forall₂_filterMap_zipIdx hbody.2 (fun j => Nat.testBit mask j) 0
          obtain ⟨st₁, hpinc, hsim₁, hlen₁, _⟩ := simHeap_incList hsim hforLive hincL
          obtain ⟨rc₁, hrcLe, hc₁⟩ := (incList_preserves_cell_body hincL).2.1 l (rc + 2) b hc
          obtain ⟨pb₁, _, hcellA₁, hbody₁⟩ := hsim₁.live_at hc₁ hφl
          obtain ⟨rc₁', hrc₁Eq⟩ : ∃ r, rc₁ = r + 2 := ⟨rc₁ - 2, by omega⟩
          subst hrc₁Eq
          have hdrop : dropAll H₁ [.loc l] = some (setCell H₁ l (.live (rc₁' + 1) .dyn b)) := by
            have hstep : releaseOne H₁ (.loc l) [] =
                some (setCell H₁ l (.live (rc₁' + 1) .dyn b), []) := by
              simp [releaseOne, hc₁]
            rw [dropAll_cons_step hstep, dropAll_nil]
          have hliveEq : (b.fields.zipIdx.filterMap fun x =>
              if mask.testBit x.2 = true then some x.1 else none) = liveFields := rfl
          rw [hliveEq, hincL] at heval
          simp only [hdrop, Option.map_some, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.ok.injEq,
            Prod.mk.injEq] at heval
          obtain ⟨rfl, rfl⟩ := heval
          let st₂ : PhysState := { st₁ with cells := st₁.cells.set a (.live (rc₁' + 1) pb₁) }
          have hsim₂ : SimHeap (setCell H₁ l (.live (rc₁' + 1) .dyn b)) st₂ φ fl :=
            simHeap_set_rc hsim₁ hc₁ hφl hcellA₁ hbody₁
          have hb₁' : Balance H₁ (fun k => ext k + refsIn k (liveFields ++ rest)) [.loc l] := by
            intro k
            have h1 := hb₁ k
            rw [refsIn_append] at h1
            simp only [refsIn, refsIn_append] at h1 ⊢
            omega
          have hb₂ : Balance (setCell H₁ l (.live (rc₁' + 1) .dyn b)) ext
              (.erased :: (liveFields ++ rest)) := by
            have h2 := balance_merge_pending (balance_shared hc₁ hb₁')
            simpa [Balance, refsIn] using h2
          have hne0 : rc + 2 ≠ 0 := by omega
          have hne1 : rc + 2 ≠ 1 := by omega
          have hgt1 : rc₁' + 2 > 1 := by omega
          refine ⟨none, st₂, φ, fl, ?_, hsim₂, trivial, by simpa [st₂] using hlen₁,
            (fun _ h => by cases h), ?_⟩
          · simp only [PhysState.resetCell, hcellA, beq_iff_eq, hne0, hne1, huniq, ite_false,
              bind, Option.bind]
            change (st.rcIncList pLiveFields).bind _ = some (none, st₂)
            rw [hpinc]
            simp [hcellA₁, hgt1, st₂]
          · intro rc₀ b₀ hc₀
            rw [hc] at hc₀
            simp only [Option.some.injEq, Cell.live.injEq] at hc₀
            obtain ⟨_, _, rfl⟩ := hc₀
            exact ⟨hb₂, fun _ _ hu _ => hu⟩

/-- Backward counterpart of `simHeap_reset`: whenever `PhysState.resetCell` succeeds on a valid
mapped cell `a` (for a non-fieldless constructor), `Own.Plain.evalResetMask` also succeeds and
the resulting heaps satisfy `SimHeap`, `SlotRel`, and zero RAM growth. -/
theorem simHeap_reset_backward {ρ : Env} {H : Heap false} {st st' : PhysState}
    {φ : Nat → Option Nat} {fl : List Nat} {ext : Nat → Nat}
    {x : IxCC.Fir.Var} {l a mask fuel : Nat} {ctor : IxCC.Fir.CtorInfo} {uniq : Bool}
    {slot : Option Nat} {rest : List RVal}
    (hsim : SimHeap H st φ fl)
    (hx : ρ.get? x = some (.loc l))
    (hφl : φ l = some a)
    (hfls : ctor.fieldless = false)
    (hb : Balance H ext (.loc l :: rest))
    (hfuel : mass H + totalFields H + ctor.arity ≤ fuel)
    (hphys : st.resetCell fuel a ctor mask uniq = some (slot, st')) :
    ∃ sv H' φ' fl',
      evalResetMask ρ H x ctor mask uniq = .ok (sv, H') ∧
      SimHeap H' st' φ' fl' ∧
      SlotRel φ' sv slot ∧
      st'.cells.length = st.cells.length := by
  have hdynPos : 0 < dynCount H l := by
    have hbl := hb l; simp [refsIn] at hbl; omega
  obtain ⟨rc, b, hc⟩ := hsim.only_live_mapped l a hφl
  have hrcPos : 0 < rc := by simpa [dynCount, hc] using hdynPos
  obtain ⟨pb, _, hcellA, _⟩ := hsim.live_at hc hφl
  cases rc with
  | zero => omega
  | succ rc =>
    cases rc with
    | zero =>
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
      have heval : evalResetMask ρ H x ctor mask uniq = .ok (.loc H.size, H₂) := by
        simp only [evalResetMask, hfls, Bool.false_eq_true, ite_false, hx, hc, hreuse]
        change IxCC.Sem.Result.ofOption ((dropAll H₁ deadFields).map (RVal.loc H.size, ·)) = _
        rw [hdrop]; rfl
      obtain ⟨slot', st'', φ', fl', hphys', hsim', hslot', hlen', _, _⟩ :=
        simHeap_reset hsim hx hφl hb hfuel heval
      rw [hphys] at hphys'
      simp only [Option.some.injEq, Prod.mk.injEq] at hphys'
      obtain ⟨rfl, rfl⟩ := hphys'
      exact ⟨.loc H.size, H₂, φ', fl', heval, hsim', hslot', hlen'⟩
    | succ rc =>
      by_cases huniq : uniq = true
      · simp [PhysState.resetCell, hcellA, huniq] at hphys
      · have huniqF : uniq = false := Bool.eq_false_iff.mpr huniq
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
        have heval : evalResetMask ρ H x ctor mask uniq =
            .ok (.erased, setCell H₁ l (.live (rc₁' + 1) .dyn b)) := by
          simp only [evalResetMask, hfls, Bool.false_eq_true, ite_false, hx, hc, huniqF]
          have hliveEq : (b.fields.zipIdx.filterMap fun x =>
              if mask.testBit x.2 = true then some x.1 else none) = liveFields := rfl
          rw [hliveEq, hincL]; simp [hdrop, IxCC.Sem.Result.ofOption]
        obtain ⟨slot', st'', φ', fl', hphys', hsim', hslot', hlen', _, _⟩ :=
          simHeap_reset hsim hx hφl hb hfuel heval
        rw [hphys] at hphys'
        simp only [Option.some.injEq, Prod.mk.injEq] at hphys'
        obtain ⟨rfl, rfl⟩ := hphys'
        exact ⟨.erased, setCell H₁ l (.live (rc₁' + 1) .dyn b), φ', fl', heval, hsim', hslot', hlen'⟩

/-- Exact simulation of `Own.Plain.evalReuseVal` by `PhysState.reuseSlot`:
reuses in place (`slot = some a`) or allocates via `allocCell` (`slot = none, !uniq`),
guaranteeing ZERO RAM growth whenever EITHER the reset slot is present OR the free list
is non-empty (`slot.isSome ∨ st.flHead.isSome → st'.cells.length = st.cells.length`). -/
theorem simHeap_reuseSlot {ρ : Env} {H H' : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {fl : List Nat} {ext : Nat → Nat}
    {sv r : RVal} {slot : Option Nat} {ctor : IxCC.Fir.CtorInfo}
    {args : List IxCC.Fir.Arg} {vs rest : List RVal} {pvs : List PhysVal} {uniq : Bool}
    (hsim : SimHeap H st φ fl)
    (hslot : SlotRel φ sv slot)
    (hargs : IxCC.Own.evalArgs ρ args = some vs)
    (hvs : List.Forall₂ (ValRel φ) vs pvs)
    (hb : Balance H ext (sv :: (vs ++ rest)))
    (huniqSlot : ∀ l, sv = .loc l → ∃ b, H.cell? l = some (.live 1 .dyn b))
    (heval : evalReuseVal ρ H sv ctor args uniq = .ok (r, H')) :
    ∃ a st' φ' fl',
      st.reuseSlot slot { ctor, fields := pvs } uniq = some (a, st') ∧
      SimHeap H' st' φ' fl' ∧
      ValRel φ' r (.ptr a) ∧
      (∀ u pu, ValRel φ u pu → (∀ l, sv = .loc l → u ≠ .loc l) → ValRel φ' u pu) ∧
      (slot.isSome ∨ st.flHead.isSome → st'.cells.length = st.cells.length) := by
  simp only [evalReuseVal, hargs] at heval
  by_cases hcond : (!ctor.fieldless && decide (vs.length = ctor.arity)) = true
  · simp only [hcond, ite_true] at heval
    cases sv with
    | loc l =>
      cases slot with
      | none => simp [SlotRel] at hslot
      | some a =>
        have hφl : φ l = some a := hslot
        obtain ⟨b, hc⟩ := huniqSlot l rfl
        obtain ⟨_, hrefsRest, _, _, _, _, _⟩ := reuse_exclusive hc hb
        have hnoL : RVal.loc l ∉ vs := by
          rw [refsIn_append] at hrefsRest
          exact refsIn_eq_zero (by omega)
        obtain ⟨H₁, hreuse, hsim₁, hlen₁, _⟩ :=
          simHeap_reuseInPlace_of_old hsim hc hb hφl
            (b' := { ctor, fields := vs }) (pb' := { ctor, fields := pvs }) ⟨rfl, hvs⟩ hnoL
        simp only [hreuse, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.ok.injEq,
          Prod.mk.injEq] at heval
        obtain ⟨rfl, rfl⟩ := heval
        refine ⟨a, st.reuseInPlace a { ctor, fields := pvs },
          Function.update (Function.update φ l none) H.size (some a), fl,
          rfl, hsim₁, by simp only [ValRel, Function.update_self], ?_, fun _ => hlen₁⟩
        intro u pu hu hne
        have huNeL : u ≠ .loc l := hne l rfl
        have huNeS : u ≠ .loc H.size := hsim.valRel_ne_fresh hu
        refine hu.of_agree fun k hk => ?_
        have hks : k ≠ H.size := fun h => huNeS (by rw [hk, h])
        have hkl : k ≠ l := fun h => huNeL (by rw [hk, h])
        rw [Function.update_of_ne hks, Function.update_of_ne hkl]
    | erased =>
      cases slot with
      | some _ => simp [SlotRel] at hslot
      | none =>
        by_cases huniq : uniq = true
        · simp [huniq] at heval
        · have huniqF : uniq = false := Bool.eq_false_iff.mpr huniq
          simp only [huniqF, Bool.false_eq_true, ite_false, IxCC.Sem.Result.ok.injEq] at heval
          obtain ⟨rfl, rfl⟩ := heval
          have halloc := simHeap_alloc hsim (b := { ctor, fields := vs })
            (pb := { ctor, fields := pvs }) ⟨rfl, hvs⟩
          rcases hcall : st.allocCell { ctor, fields := pvs } with ⟨a, st'⟩
          simp only [hcall] at halloc
          obtain ⟨fl', hsim', hval', hvalExt, hlenFree, _⟩ := halloc
          refine ⟨a, st', Function.update φ H.size (some a), fl',
            by simp [PhysState.reuseSlot, huniq, hcall], hsim', hval',
            (fun u pu hu _ => hvalExt u pu hu), ?_⟩
          intro h
          rcases h with h | h
          · simp at h
          · exact hlenFree h
    | lit _ | ctor0 _ => simp at heval
  · simp [hcond] at heval

/-- Backward counterpart of `simHeap_reuseSlot`. -/
theorem simHeap_reuseSlot_backward {ρ : Env} {H : Heap false} {st st' : PhysState}
    {φ : Nat → Option Nat} {fl : List Nat} {ext : Nat → Nat}
    {sv : RVal} {slot : Option Nat} {ctor : IxCC.Fir.CtorInfo}
    {args : List IxCC.Fir.Arg} {vs rest : List RVal} {pvs : List PhysVal} {uniq : Bool} {a : Nat}
    (hsim : SimHeap H st φ fl)
    (hslot : SlotRel φ sv slot)
    (hargs : IxCC.Own.evalArgs ρ args = some vs)
    (hfls : ctor.fieldless = false)
    (hlen : vs.length = ctor.arity)
    (hvs : List.Forall₂ (ValRel φ) vs pvs)
    (hb : Balance H ext (sv :: (vs ++ rest)))
    (huniqSlot : ∀ l, sv = .loc l → ∃ b, H.cell? l = some (.live 1 .dyn b))
    (hphys : st.reuseSlot slot { ctor, fields := pvs } uniq = some (a, st')) :
    ∃ r H' φ' fl',
      evalReuseVal ρ H sv ctor args uniq = .ok (r, H') ∧
      SimHeap H' st' φ' fl' ∧
      ValRel φ' r (.ptr a) ∧
      (∀ u pu, ValRel φ u pu → (∀ l, sv = .loc l → u ≠ .loc l) → ValRel φ' u pu) ∧
      (slot.isSome ∨ st.flHead.isSome → st'.cells.length = st.cells.length) := by
  have hcond : (!ctor.fieldless && decide (vs.length = ctor.arity)) = true := by simp [hfls, hlen]
  cases sv with
  | loc l =>
    cases slot with
    | none => simp [SlotRel] at hslot
    | some a₀ =>
      obtain ⟨b, hc⟩ := huniqSlot l rfl
      have heval : evalReuseVal ρ H (.loc l) ctor args uniq =
          .ok (.loc H.size, reusedHeap H l { ctor, fields := vs }) := by
        simp only [evalReuseVal, hargs, hcond, ite_true, reuseCell_some hc,
          IxCC.Sem.Result.ofOption]
      obtain ⟨a', st'', φ', fl', hphys', hsim', hval', hsurv', hlen'⟩ :=
        simHeap_reuseSlot hsim hslot hargs hvs hb huniqSlot heval
      rw [hphys] at hphys'
      simp only [Option.some.injEq, Prod.mk.injEq] at hphys'
      obtain ⟨rfl, rfl⟩ := hphys'
      exact ⟨.loc H.size, reusedHeap H l { ctor, fields := vs }, φ', fl',
        heval, hsim', hval', hsurv', hlen'⟩
  | erased =>
    cases slot with
    | some _ => simp [SlotRel] at hslot
    | none =>
      by_cases huniq : uniq = true
      · simp [PhysState.reuseSlot, huniq] at hphys
      · have huniqF : uniq = false := Bool.eq_false_iff.mpr huniq
        have heval : evalReuseVal ρ H .erased ctor args uniq =
            .ok (H.alloc .rc { ctor, fields := vs }) := by
          simp only [evalReuseVal, hargs, hcond, ite_true, huniqF, Bool.false_eq_true, ite_false]
        obtain ⟨a', st'', φ', fl', hphys', hsim', hval', hsurv', hlen'⟩ :=
          simHeap_reuseSlot hsim hslot hargs hvs hb huniqSlot heval
        rw [hphys] at hphys'
        simp only [Option.some.injEq, Prod.mk.injEq] at hphys'
        obtain ⟨rfl, rfl⟩ := hphys'
        exact ⟨_, _, φ', fl', heval, hsim', hval', hsurv', hlen'⟩
  | lit _ | ctor0 _ => cases slot <;> simp [SlotRel] at hslot

/-- Exact simulation of `Own.Plain.evalDropVal` by `PhysState.dropSlot` on a reset slot
(either `.erased` ↔ `none`, or a unique shell cell `.loc l` ↔ `some a` whose fields are all
immediates, pushed directly onto the intrusive free list with ZERO RAM growth). -/
theorem simHeap_dropSlot {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {fl : List Nat} {ext : Nat → Nat}
    {sv : RVal} {slot : Option Nat} {rest : List RVal}
    (hsim : SimHeap H st φ fl)
    (hslot : SlotRel φ sv slot)
    (hb : Balance H ext (sv :: rest))
    (hshell : ∀ l, sv = .loc l →
      ∃ b, H.cell? l = some (.live 1 .dyn b) ∧ ∀ u ∈ b.fields, u.isImm = true) :
    ∃ H' φ' fl',
      evalDropVal H sv = .ok H' ∧
      SimHeap H' (st.dropSlot slot) φ' fl' ∧
      Balance H' ext rest ∧
      (st.dropSlot slot).cells.length = st.cells.length ∧
      (∀ k a, φ' k = some a → φ k = some a) := by
  cases sv with
  | loc l =>
    cases slot with
    | none => simp [SlotRel] at hslot
    | some a =>
      have hφl : φ l = some a := hslot
      obtain ⟨b, hc, himms⟩ := hshell l rfl
      have hdrop : dropAll H [.loc l] = some (setCell H l .dead) := by
        rw [dropAll_cons_step (releaseOne_final hc []), List.append_nil]
        exact dropAll_imms (setCell H l .dead) b.fields himms
      have ⟨hsim', hlen'⟩ := simHeap_freePush_dead_of_balance hsim hc hφl hb
      have hbFree : Balance (setCell H l .dead) ext (b.fields ++ rest) := balance_free hc hb
      have hb' : Balance (setCell H l .dead) ext rest := by
        intro k
        have h := hbFree k
        rw [refsIn_append, refsIn_imms k himms, Nat.zero_add] at h
        exact h
      refine ⟨setCell H l .dead, Function.update φ l none, a :: fl,
        by simp [evalDropVal, hdrop, IxCC.Sem.Result.ofOption],
        hsim', hb', hlen', ?_⟩
      intro k x hkx
      by_cases hkl : k = l
      · subst hkl; rw [Function.update_self] at hkx; cases hkx
      · rwa [Function.update_of_ne hkl] at hkx
  | erased =>
    cases slot with
    | some _ => simp [SlotRel] at hslot
    | none =>
      have hb' : Balance H ext rest := by simpa [Balance, refsIn] using hb
      have hdrop : dropAll H [.erased] = some H := by
        have hstep : releaseOne H .erased [] = some (H, []) := rfl
        rw [dropAll_cons_step hstep, dropAll_nil]
      refine ⟨H, φ, fl, by simp [evalDropVal, hdrop, IxCC.Sem.Result.ofOption],
        hsim, hb', rfl, fun _ _ h => h⟩
  | lit _ | ctor0 _ => cases slot <;> simp [SlotRel] at hslot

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
    have hl'' : l < (H.cells.push (.live 1 .dyn b)).size := by simp; omega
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

/-- Exact simulation of `Own.Plain.evalEnsureUnique` by `PhysState.ensureUnique`:
- on immediates and already-unique cells (`rc = 1`): pure no-op;
- on shared cells (`rc > 1`): increments fields, decrements the original cell's `rc`, and
  allocates a fresh unique copy via `allocCell` (reusing the free list with ZERO RAM growth
  whenever `st.flHead.isSome`). -/
theorem simHeap_ensureUnique {ρ : Env} {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {fl : List Nat} {ext : Nat → Nat}
    {src : IxCC.Fir.Var} {v : RVal} {pv : PhysVal} {rest : List RVal}
    (hsim : SimHeap H st φ fl)
    (hsrc : ρ.get? src = some v)
    (hv : ValRel φ v pv)
    (hb : Balance H ext (v :: rest)) :
    ∃ r H' pv' st' φ' fl',
      evalEnsureUnique ρ H src = .ok (r, H') ∧
      st.ensureUnique pv = some (pv', st') ∧
      SimHeap H' st' φ' fl' ∧
      ValRel φ' r pv' ∧
      Balance H' ext (r :: rest) ∧
      (∀ u pu, ValRel φ u pu → ValRel φ' u pu) ∧
      (st.flHead.isSome → st'.cells.length = st.cells.length) ∧
      ((∀ l rc b, v = .loc l → H.cell? l = some (.live rc .dyn b) → rc = 1) →
        r = v ∧ H' = H ∧ pv' = pv ∧ st' = st ∧ φ' = φ ∧ fl' = fl) := by
  cases v with
  | lit _ | ctor0 _ | erased =>
    have hpv : pv = .imm _ := hv.imm_eq rfl
    subst hpv
    refine ⟨_, H, .imm _, st, φ, fl, by simp [evalEnsureUnique, hsrc], rfl,
      hsim, hv, hb, fun _ _ h => h, fun _ => rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | loc l =>
    obtain ⟨a, rfl, hφl⟩ := ValRel.loc_iff.mp hv
    have hdynPos : 0 < dynCount H l := by
      have hbl := hb l; simp [refsIn] at hbl; omega
    obtain ⟨rc, b, hc⟩ := hsim.only_live_mapped l a hφl
    have hrcPos : 0 < rc := by simpa [dynCount, hc] using hdynPos
    obtain ⟨pb, _, hcellA, hbody⟩ := hsim.live_at hc hφl
    cases rc with
    | zero => omega
    | succ rc =>
      cases rc with
      | zero =>
        -- Already unique: pure no-op!
        refine ⟨.loc l, H, .ptr a, st, φ, fl,
          by simp [evalEnsureUnique, hsrc, hc],
          by simp [PhysState.ensureUnique, hcellA],
          hsim, hv, hb, fun _ _ h => h, fun _ => rfl,
          fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      | succ rc =>
        -- Shared (rc + 2): clone via incList + dec + allocCell
        have hdup : ∀ u ∈ b.fields, CanDup H u := fun u hu => canDup_field hb hc hu
        obtain ⟨H₁, hincL, hb₁⟩ := incList_balance hb hdup
        obtain ⟨st₁, hpinc, hsim₁, hlen₁, hfl₁⟩ := simHeap_incList hsim hbody.2 hincL
        obtain ⟨hsize₁, hcb₁, _⟩ := incList_preserves_cell_body hincL
        obtain ⟨rc₁, hrcLe, hc₁⟩ := hcb₁ l (rc + 2) b hc
        obtain ⟨pb₁, _, hcellA₁, hbody₁⟩ := hsim₁.live_at hc₁ hφl
        obtain ⟨rc₁', hrc₁Eq⟩ : ∃ r, rc₁ = r + 2 := ⟨rc₁ - 2, by omega⟩
        subst hrc₁Eq
        -- Step 2: decrement cell `l` / `a`
        let H₁' := setCell H₁ l (.live (rc₁' + 1) .dyn b)
        let st₂ : PhysState := { st₁ with cells := st₁.cells.set a (.live (rc₁' + 1) pb₁) }
        have hsim₂ : SimHeap H₁' st₂ φ fl := simHeap_set_rc hsim₁ hc₁ hφl hcellA₁ hbody₁
        -- Step 3: allocate fresh unique copy
        have halloc := simHeap_alloc hsim₂ hbody₁
        rcases hcall : st₂.allocCell pb₁ with ⟨aNew, st₃⟩
        simp only [hcall] at halloc
        obtain ⟨fl', hsim₃, hvalNew, hvalExt, hlenFree, _⟩ := halloc
        -- Relate H₃ = (H₁'.alloc .rc b).2 to evalClone H l b
        have hl₁ : l < H₁.size := (Array.getElem?_eq_some_iff.mp hc₁).1
        have hH₃Eq : setCell (H₁.alloc .rc b).2 l (.live (rc₁' + 1) .dyn b) =
            (H₁'.alloc .rc b).2 := setCell_alloc_comm hl₁ (.live (rc₁' + 1) .dyn b) b
        have hcellAllocL : (H₁.alloc .rc b).2.cell? l = some (.live (rc₁' + 2) .dyn b) := by
          simp only [Heap.alloc, Heap.cell?, Array.getElem?_push]
          have hne : l ≠ H₁.cells.size := Nat.ne_of_lt hl₁
          rw [ite_eq_right hne]; exact hc₁
        have hdropAlloc : dropAll (H₁.alloc .rc b).2 [.loc l] = some (H₁'.alloc .rc b).2 := by
          have hstep : releaseOne (H₁.alloc .rc b).2 (.loc l) [] =
              some (setCell (H₁.alloc .rc b).2 l (.live (rc₁' + 1) .dyn b), []) := by
            simp [releaseOne, hcellAllocL]
          rw [dropAll_cons_step hstep, dropAll_nil, hH₃Eq]
        have hrEq : (H₁'.alloc .rc b).1 = (H₁.alloc .rc b).1 := by
          simp [Heap.alloc, H₁', setCell, Array.set!_eq_setIfInBounds]
        -- Balance for (H₁'.alloc .rc b).2
        have hbFields : Balance H₁ (fun k => ext k + refsIn k (.loc l :: rest)) b.fields :=
          balance_split_pending hb₁
        have hbAlloc : Balance (H₁.alloc .rc b).2 (fun k => ext k + refsIn k (.loc l :: rest))
            [(H₁.alloc .rc b).1] := balance_alloc hbFields
        have hbAlloc' : Balance (H₁.alloc .rc b).2
            (fun k => ext k + refsIn k ((H₁.alloc .rc b).1 :: rest)) [.loc l] := by
          intro k
          have h := hbAlloc k
          simp only [refsIn] at h ⊢
          omega
        have hbFinalExt : Balance (setCell (H₁.alloc .rc b).2 l (.live (rc₁' + 1) .dyn b))
            (fun k => ext k + refsIn k ((H₁.alloc .rc b).1 :: rest)) [] :=
          balance_shared hcellAllocL hbAlloc'
        have hbFinal : Balance (H₁'.alloc .rc b).2 ext ((H₁.alloc .rc b).1 :: rest) := by
          rw [← hH₃Eq]
          exact balance_merge_pending hbFinalExt
        have hne0 : rc + 2 ≠ 0 := by omega
        have hne1 : rc + 2 ≠ 1 := by omega
        have hgt1 : rc₁' + 2 > 1 := by omega
        have heval : evalEnsureUnique ρ H src = .ok ((H₁.alloc .rc b).1, (H₁'.alloc .rc b).2) := by
          simp [evalEnsureUnique, hsrc, hc, evalClone, hincL, hdropAlloc,
            IxCC.Sem.Result.ofOption]
        have hphys : st.ensureUnique (.ptr a) = some (.ptr aNew, st₃) := by
          simp only [PhysState.ensureUnique, hcellA, beq_iff_eq, hne0, hne1, ite_false,
            bind, Option.bind, hpinc, hcellA₁, hgt1, ite_true]
          change (let (aNew, st₃) := st₂.allocCell pb₁; some (PhysVal.ptr aNew, st₃)) =
            some (PhysVal.ptr aNew, st₃)
          rw [hcall]
        refine ⟨(H₁.alloc .rc b).1, (H₁'.alloc .rc b).2, .ptr aNew, st₃,
          Function.update φ H₁'.size (some aNew), fl',
          heval, hphys, hsim₃, hrEq ▸ hvalNew, hbFinal, hvalExt, ?_, ?_⟩
        · intro hflSome
          have hst₂Fl : st₂.flHead.isSome := by simpa [st₂, hfl₁] using hflSome
          have hlen₃ := hlenFree hst₂Fl
          simpa [st₂, hlen₁] using hlen₃
        · intro huniq
          have := huniq l (rc + 2) b rfl hc
          omega

/-! ## 9. Readback & Field Projection (`simHeap_ctor_eq`, `simHeap_readback_field_eq`) -/

/-- Reading a live cell at its mapped physical address returns the exact constructor descriptor
and field count. -/
theorem simHeap_ctor_eq {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {fl : List Nat} {l rc a : Nat} {b : Body}
    (hsim : SimHeap H st φ fl)
    (hc : H.cell? l = some (.live rc .dyn b))
    (hφl : φ l = some a) :
    ∃ pb, st.cells[a]? = some (.live rc pb) ∧
      pb.ctor = b.ctor ∧ pb.fields.length = b.fields.length := by
  obtain ⟨pb, _, hcell, hctor, hfields⟩ := hsim.live_at hc hφl
  exact ⟨pb, hcell, hctor, hfields.length_eq.symm⟩

/-- Projecting field `i` of a live cell from `st.cells[a]` yields a physical value `pv`
satisfying `ValRel φ v pv`. -/
theorem simHeap_readback_field_eq {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {fl : List Nat} {l rc a i : Nat} {b : Body} {v : RVal}
    (hsim : SimHeap H st φ fl)
    (hc : H.cell? l = some (.live rc .dyn b))
    (hφl : φ l = some a)
    (hi : b.fields[i]? = some v) :
    ∃ pb pv, st.cells[a]? = some (.live rc pb) ∧
      pb.ctor = b.ctor ∧ pb.fields[i]? = some pv ∧ ValRel φ v pv := by
  obtain ⟨pb, _, hcell, hctor, hfields⟩ := hsim.live_at hc hφl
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
  exact ⟨pb, pv, hcell, hctor, hpv, hrel⟩

/-! ## 10. Goldilocks Field RC Non-Wrapping (`simHeap_goldilocks_rc_no_wrap`) -/

/-- When all live reference counts in `H` are bounded below `Aiur.Library.U32.Goldilocks.modulus`,
field equality `(rc : Goldilocks.F) = 1` is exact (`↔ rc = 1`), zero tests are exact, canonical
values match `rc`, and RC addition/subtraction match `Goldilocks.F` arithmetic without wrap. -/
theorem simHeap_goldilocks_rc_no_wrap {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {fl : List Nat} {bound l rc : Nat} {b : Body}
    (hsim : SimHeap H st φ fl)
    (hbound : ∀ l₀ rc₀ b₀, H.cell? l₀ = some (.live rc₀ .dyn b₀) → rc₀ < bound)
    (hmod : bound < Aiur.Library.U32.Goldilocks.modulus)
    (hc : H.cell? l = some (.live rc .dyn b)) :
    (∃ a pb, φ l = some a ∧ st.cells[a]? = some (.live rc pb)) ∧
    (((rc : Nat) : Aiur.Library.U32.Goldilocks.F) = 1 ↔ rc = 1) ∧
    (((rc : Nat) : Aiur.Library.U32.Goldilocks.F) = 0 ↔ rc = 0) ∧
    ((rc : Nat) : Aiur.Library.U32.Goldilocks.F).val = rc ∧
    (∀ n : Nat,
      ((rc + n : Nat) : Aiur.Library.U32.Goldilocks.F) =
        (rc : Aiur.Library.U32.Goldilocks.F) + (n : Aiur.Library.U32.Goldilocks.F)) ∧
    (∀ n : Nat, rc + n < Aiur.Library.U32.Goldilocks.modulus →
      ((rc + n : Nat) : Aiur.Library.U32.Goldilocks.F).val = rc + n) ∧
    (1 ≤ rc →
      ((rc - 1 : Nat) : Aiur.Library.U32.Goldilocks.F) =
        (rc : Aiur.Library.U32.Goldilocks.F) - 1) := by
  obtain ⟨a, pb, hφl, _, hcell, _⟩ := hsim.live_mapped l rc b hc
  have hlt : rc < Aiur.Library.U32.Goldilocks.modulus := Nat.lt_trans (hbound l rc b hc) hmod
  have hval : ((rc : Nat) : Aiur.Library.U32.Goldilocks.F).val = rc := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have h1lt : 1 < Aiur.Library.U32.Goldilocks.modulus := by decide
  have h1val : (1 : Aiur.Library.U32.Goldilocks.F).val = 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt h1lt]
  have hEq1 : ((rc : Nat) : Aiur.Library.U32.Goldilocks.F) = 1 ↔ rc = 1 := by
    constructor
    · intro h
      have hv := congrArg ZMod.val h
      rw [hval, h1val] at hv
      exact hv
    · intro h; subst h; simp
  have hEq0 : ((rc : Nat) : Aiur.Library.U32.Goldilocks.F) = 0 ↔ rc = 0 := by
    constructor
    · intro h
      have hv := congrArg ZMod.val h
      rw [hval, ZMod.val_zero] at hv
      exact hv
    · intro h; subst h; simp
  have hAdd : ∀ n : Nat,
      ((rc + n : Nat) : Aiur.Library.U32.Goldilocks.F) =
        (rc : Aiur.Library.U32.Goldilocks.F) + (n : Aiur.Library.U32.Goldilocks.F) :=
    fun n => Nat.cast_add rc n
  have hAddVal : ∀ n : Nat, rc + n < Aiur.Library.U32.Goldilocks.modulus →
      ((rc + n : Nat) : Aiur.Library.U32.Goldilocks.F).val = rc + n := by
    intro n hn
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn]
  have hSub : 1 ≤ rc →
      ((rc - 1 : Nat) : Aiur.Library.U32.Goldilocks.F) =
        (rc : Aiur.Library.U32.Goldilocks.F) - 1 := by
    intro hle
    simpa using Nat.cast_sub (R := Aiur.Library.U32.Goldilocks.F) hle
  exact ⟨⟨a, pb, hφl, hcell⟩, hEq1, hEq0, hval, hAdd, hAddVal, hSub⟩

end IxCCAiur.Mutable.HeapModel
