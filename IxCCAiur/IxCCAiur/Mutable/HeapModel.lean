import IxCC.Own.Plain.Semantics
import IxCC.Own.Plain.Proof.Arrays
import IxCC.Own.Plain.Proof.Owned.Reach
import Aiur.Library.U32.Goldilocks

/-! # 4-Class (`CellS`/`CellM`/`CellL` + Dedicated `ArrCell`) Full-RC + Leaking Perceus/FBIP Physical Heap Simulation Model

This module formalizes the abstract physical RAM model (`PhysState`) for the Full-RC + Leaking
Mutable-Aiur runtime (exact reference counts `rc ≥ 1`, append-only fresh allocation,
in-place FBIP `reuseInPlace` for same-class unique cells, dedicated `ArrCell` class `.arr`
disjoint from constructor classes `.small`/`.medium`/`.large`, and leaking
`rcDecList`/`dropSlot`/cross-class `reuseSlot`) and proves exact forward and backward simulation
against the certified Perceus RC and FBIP abstract heap semantics in `IxCC.Own.Heap`,
`IxCC.Own.Rc`, and `IxCC.Own.Plain.Semantics`.

Key components:
1. **4-Class Full-RC + Leaking Physical RAM (`SizeClass`, `PhysVal`, `PhysBody`, `PhysCell`, `PhysState`):**
   Executable, total, pure operations mirroring the Mutable-Aiur 3-constructor-bucket + dedicated
   `ArrCell` Full-RC + Leaking runtime 1-for-1: `allocCell`, `rcInc`, `rcIncList`, `rcDecList`,
   `reuseInPlace`, `resetCell`, `reuseSlot` (same-class in-place reuse + cross-class leaking
   fresh-alloc fallback, never mixing `ArrCell` and constructor cells), `dropSlot`, and
   `ensureUnique`, together with `cells.length` equality/monotonicity lemmas.
2. **Simulation Invariant (`SimHeap`):**
   Maps every live dynamic logical cell `l` in `IxCC.Own.Heap false` injectively via
   `φ : Nat → Option Nat` to an in-bounds physical address `a < st.cells.length` holding
   `.live rc pb` with `BodyRel φ b pb`. Logically freed/leaked cells remain untouched in `st.cells`
   at addresses outside the image of `φ`.
3. **Soundness & Allocation-Efficiency Theorems:**
   - `simHeap_alloc`: fresh append allocation refines `Own.Heap.alloc .rc`, growing `cells.length`
     by 1 and preserving all existing `ValRel` witnesses.
   - `simHeap_inc`, `simHeap_inc_imm`, `simHeap_inc_zero`, `simHeap_inc_backward`,
     `simHeap_incList`, `simHeap_incList_backward`: exact count updates and scalar/zero-count
     elision preserve `SimHeap` and `cells.length`.
   - `simHeap_reuseInPlace`, `simHeap_reuseInPlace_of_old`, `simHeap_reuseAlloc_of_old`: FBIP
     in-place cell reuse rewrites the unique physical cell at the EXACT same address `a` with ZERO
     allocations, while cross-class reuse leaks `a` and allocates fresh.
   - `simHeap_unmap_dead`, `simHeap_dec_step`, `simHeap_dropAll`, `simHeap_dropAll_heapOk`,
     `simHeap_dropAll_imm`, `simHeap_dropAll_backward`: recursive Perceus release and scalar
     dec elision never grow RAM and leak dead cells cleanly outside `φ`.
   - `simHeap_reset`, `simHeap_reset_backward`, `simHeap_reuseSlot`, `simHeap_reuseSlot_backward`,
     `simHeap_dropSlot`, `simHeap_ensureUnique`, `simHeap_ensureUnique_imm`: exact correspondence
     with `Own.Plain.evalResetMask`, `evalReuseVal`, `evalDropVal`, and `evalEnsureUnique`.
   - `simHeap_ctor_eq`, `simHeap_readback_field_eq`: live cell projection preserves `ValRel`.
   - `simHeap_goldilocks_rc_no_wrap`: bounded reference counts never wrap modulo
     `Aiur.Library.U32.Goldilocks.modulus`.
4. **Dynamic Array Primitives & Perceus O(1) In-Place Reuse:**
   - Physical bodies, placement, list allocation, and value model (`physArrBody`,
     `PhysState.placeInPlace`, `PhysState.placeCopy`, `PhysState.placeEmpty`,
     `PhysState.allocListStep`, `PhysState.allocList`, `PhysVal.asArr`, `PhysVal.asList`,
     `physPModel`, `PhysState.inPlace`, `PhysState.evalArr`).
   - Exact algebraic cancellation laws (`inc_dropAll_cancel`, `inc_dropAll_shared_cancel`,
     `rcInc_replicate_dropAll_equiv`, `rcInc_replicate_equiv`, `rcInc_replicate_one_equiv`,
     `placeCopy_set_cancel`, `placeCopy_set_cancel_decFirst`, `placeCopy_push_cancel`,
     `placeCopy_push_cancel_decFirst`, `placeCopy_push_empty_cancel`, `placeCopy_pop_decFirst`)
     and their `SimHeap` backward bridges (`simHeap_replicate_opt_backward`,
     `simHeap_replicate_one_opt_backward`, `simHeap_set_cow_opt_backward`,
     `simHeap_set_cow_decFirst_backward`, `simHeap_push_cow_opt_backward`,
     `simHeap_push_cow_decFirst_backward`, `simHeap_push_empty_opt_backward`,
     `simHeap_pop_cow_decFirst_backward`).
   - Forward and backward simulation theorems (`simHeap_placeInPlace`,
     `simHeap_placeInPlace_backward`, `simHeap_placeCopy`, `simHeap_placeCopy_backward`,
     `simHeap_placeEmpty`, `simHeap_placeEmpty_backward`, `simHeap_allocListStep`,
     `simHeap_allocListStep_backward`, `simHeap_allocList`, `simHeap_allocList_backward`,
     `simHeap_arr_asArr`, `simHeap_arr_asList`, `simHeap_evalArr`, `simHeap_evalArr_backward`)
     preserving `SimHeap`, `Balance`, `ReachablePreserved`, and reachable addresses.
-/

set_option autoImplicit false

namespace IxCCAiur.Mutable.HeapModel

open IxCC.Own
open IxCC.Own.Rc
open IxCC.Own.Plain

/-! ## 1. Physical Full-RC + Leaking RAM -/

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

/-- Physical cell class bucket (1-to-1 with concrete Mutable Aiur cell types):
- `small`: non-array constructors with arity `1..2` (`CellS`, width 9);
- `medium`: non-array constructors with arity `3..5` (`CellM`, width 18);
- `large`: non-array constructors with arity `≥ 6` (`CellL`);
- `arr`: non-empty dynamic arrays (`CtorKey.arr`, dedicated `ArrCell`, width 4). -/
inductive SizeClass where
  | small
  | medium
  | large
  | arr
  deriving DecidableEq, Repr, Inhabited

/-- Cell class of a constructor descriptor (`CtorKey.arr` maps to dedicated `.arr`,
disjoint from non-array constructor buckets `.small`/`.medium`/`.large`). -/
def sizeClassOfCtor (ctor : IxCC.Fir.CtorInfo) : SizeClass :=
  if ctor.key == .arr then .arr
  else if ctor.arity ≤ 2 then .small
  else if ctor.arity ≤ 5 then .medium
  else .large

/-- Cell class of a physical cell payload. -/
def sizeClassOfBody (pb : PhysBody) : SizeClass :=
  sizeClassOfCtor pb.ctor

/-- Physical RAM cell: a reference-counted constructor or array object.
When a cell's logical reference count reaches 0, the cell is leaked in place in RAM
and removed from the live simulation map `φ`. -/
inductive PhysCell where
  | live (rc : Nat) (body : PhysBody)
  deriving DecidableEq, Repr, Inhabited

/-- Cell class of a physical cell. -/
def PhysCell.sizeClass : PhysCell → SizeClass
  | .live _ pb => sizeClassOfBody pb

@[simp] theorem sizeClassOfCtor_arrInfo (n : Nat) :
    sizeClassOfCtor (IxCC.Fir.arrInfo n) = .arr := by
  simp [sizeClassOfCtor, IxCC.Fir.arrInfo]

theorem sizeClassOfCtor_eq_arr_iff (ctor : IxCC.Fir.CtorInfo) :
    sizeClassOfCtor ctor = .arr ↔ ctor.key = .arr := by
  unfold sizeClassOfCtor
  by_cases hk : ctor.key = .arr
  · simp [hk]
  · simp only [beq_iff_eq, hk, ↓reduceIte]
    split
    · simp
    · split <;> simp

theorem sizeClassOfCtor_ne_arr {ctor : IxCC.Fir.CtorInfo} (h : ctor.key ≠ .arr) :
    sizeClassOfCtor ctor ≠ .arr :=
  fun heq => h ((sizeClassOfCtor_eq_arr_iff ctor).mp heq)

theorem sizeClassOfBody_eq_arr_iff (pb : PhysBody) :
    sizeClassOfBody pb = .arr ↔ pb.ctor.key = .arr :=
  sizeClassOfCtor_eq_arr_iff pb.ctor

theorem sizeClassOfBody_ne_arr {pb : PhysBody} (h : pb.ctor.key ≠ .arr) :
    sizeClassOfBody pb ≠ .arr :=
  sizeClassOfCtor_ne_arr h

@[simp] theorem PhysCell.sizeClass_live (rc : Nat) (pb : PhysBody) :
    (PhysCell.live rc pb).sizeClass = sizeClassOfBody pb := rfl

theorem PhysCell.sizeClass_eq_arr_iff {rc : Nat} {pb : PhysBody} :
    (PhysCell.live rc pb).sizeClass = .arr ↔ pb.ctor.key = .arr :=
  sizeClassOfBody_eq_arr_iff pb

/-- Physical mutable RAM state: flat append-only cell array. -/
structure PhysState where
  cells : List PhysCell
  deriving DecidableEq, Repr, Inhabited

/-- Empty physical RAM state (no cells). -/
def PhysState.empty : PhysState := ⟨[]⟩

/-- Size class of the cell at address `a`, if in bounds. -/
def PhysState.cellSizeClass (st : PhysState) (a : Nat) : Option SizeClass :=
  (st.cells[a]?).map PhysCell.sizeClass

/-- Physical placeholder body written into a reset cell (all fields `.imm .erased`). -/
def physResetShell (ctor : IxCC.Fir.CtorInfo) : PhysBody :=
  { ctor, fields := List.replicate ctor.arity (.imm .erased) }

/-- Allocate a fresh live cell with reference count 1 and body `b` by appending to `st.cells`. -/
def PhysState.allocCell (st : PhysState) (b : PhysBody) : Nat × PhysState :=
  (st.cells.length, ⟨st.cells ++ [.live 1 b]⟩)

/-- Increment the reference count of a physical value by `n` (no-op on immediates). -/
def PhysState.rcInc (st : PhysState) (v : PhysVal) (n : Nat) : Option PhysState :=
  match v with
  | .imm _ => some st
  | .ptr a =>
    match st.cells[a]? with
    | some (.live rc b) =>
      if rc == 0 then none
      else some ⟨st.cells.set a (.live (rc + n) b)⟩
    | none => none

/-- Increment the reference count of every value in `vs` by 1, left to right. -/
def PhysState.rcIncList (st : PhysState) : List PhysVal → Option PhysState
  | [] => some st
  | v :: vs => do
    let st₁ ← st.rcInc v 1
    st₁.rcIncList vs

/-- Fuel-bounded recursive Perceus decrement mirroring `rt_rc_dec` (exact RC + leaking):
- if a live cell has `rc == 1`, leaves cell `a` untouched in RAM (leaked) and recursively
  decrements `b.fields` before continuing on `vs`;
- if `rc > 1`, decrements `rc` in place and continues on `vs`;
- if `rc == 0` or `a` is out of bounds, returns `none`. -/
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
          st₁.rcDecList fuel vs
        else
          let st₁ : PhysState := ⟨st.cells.set a (.live (rc - 1) b)⟩
          st₁.rcDecList fuel vs
      | none => none

/-- FBIP in-place reuse: overwrite cell `a` directly with `.live 1 b` (0 allocations). -/
def PhysState.reuseInPlace (st : PhysState) (a : Nat) (b : PhysBody) : PhysState :=
  ⟨st.cells.set a (.live 1 b)⟩

/-- Physical `reset` on cell address `a` with constructor `ctor`, live-field bitmask `mask`,
and static uniqueness flag `uniq`:
- unique (`rc == 1`): writes `physResetShell ctor` in place, drops dead fields, returns `some a`;
- shared (`rc > 1`) with `!uniq`: writes `rc - 1` at `a` in place, increments live fields, and
  returns `none` (matching `Lower.lean`'s `resetE` 1-for-1). -/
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
        let st₁ : PhysState := ⟨st.cells.set a (.live (rc - 1) pb)⟩
        let st₂ ← st₁.rcIncList liveFields
        some (none, st₂)
  | none => none

/-- Physical `reuse` of an optional reset slot:
- `some a`: if the cell at `a` has the same size class as `b`, reuses `a` in place (0 allocs);
  if `a` has a different size class, leaks `a` in RAM and allocates `b` fresh via `allocCell b`
  (matching `evalReuseVal` unconditionally for both `uniq = true` and `uniq = false`);
- `none`: allocates fresh via `allocCell b` when `!uniq` (fails if `uniq = true`). -/
def PhysState.reuseSlot (st : PhysState) (slot : Option Nat) (b : PhysBody) (uniq : Bool) :
    Option (Nat × PhysState) :=
  match slot with
  | some a =>
    match st.cells[a]? with
    | some c =>
      if c.sizeClass == sizeClassOfBody b then
        some (a, st.reuseInPlace a b)
      else
        some (st.allocCell b)
    | none => none
  | none => if uniq then none else some (st.allocCell b)

/-- Physical drop of an unused reset slot: total no-op (leaks any held slot in RAM). -/
def PhysState.dropSlot (st : PhysState) (_slot : Option Nat) : PhysState := st

/-- Physical `ensureUnique`:
immediates and already-unique cells (`rc == 1`) are no-ops; shared cells (`rc > 1`) decrement
the original cell's `rc` in place, increment `pb.fields`, and allocate a fresh unique copy via
`allocCell` (matching `Runtime.lean`'s `fn_ensure_unique_*` 1-for-1). -/
def PhysState.ensureUnique (st : PhysState) (v : PhysVal) : Option (PhysVal × PhysState) :=
  match v with
  | .imm w => some (.imm w, st)
  | .ptr a =>
    match st.cells[a]? with
    | some (.live rc pb) =>
      if rc == 0 then none
      else if rc == 1 then some (.ptr a, st)
      else do
        let st₁ : PhysState := ⟨st.cells.set a (.live (rc - 1) pb)⟩
        let st₂ ← st₁.rcIncList pb.fields
        let (aNew, st₃) := st₂.allocCell pb
        some (.ptr aNew, st₃)
    | none => none

/-! ### Length & Monotonicity Lemmas for Physical Operations -/

@[simp] theorem PhysState.allocCell_fst (st : PhysState) (b : PhysBody) :
    (st.allocCell b).1 = st.cells.length := rfl

@[simp] theorem PhysState.allocCell_snd_cells (st : PhysState) (b : PhysBody) :
    (st.allocCell b).2.cells = st.cells ++ [.live 1 b] := rfl

@[simp] theorem PhysState.allocCell_length (st : PhysState) (b : PhysBody) :
    (st.allocCell b).2.cells.length = st.cells.length + 1 := by
  simp [PhysState.allocCell]

@[simp] theorem PhysState.reuseInPlace_length (st : PhysState) (a : Nat) (b : PhysBody) :
    (st.reuseInPlace a b).cells.length = st.cells.length := by
  simp [PhysState.reuseInPlace]

@[simp] theorem PhysState.dropSlot_eq (st : PhysState) (slot : Option Nat) :
    st.dropSlot slot = st := rfl

theorem PhysState.rcInc_length {st st' : PhysState} {v : PhysVal} {n : Nat}
    (h : st.rcInc v n = some st') : st'.cells.length = st.cells.length := by
  cases v with
  | imm _ => simp only [PhysState.rcInc, Option.some.injEq] at h; subst h; rfl
  | ptr a =>
    simp only [PhysState.rcInc] at h
    cases hc : st.cells[a]? with
    | none => simp [hc] at h
    | some c =>
      cases c with
      | live rc b =>
        simp only [hc] at h
        split at h
        · cases h
        · simp only [Option.some.injEq] at h; subst h; simp

theorem PhysState.rcIncList_length {st st' : PhysState} {vs : List PhysVal}
    (h : st.rcIncList vs = some st') : st'.cells.length = st.cells.length := by
  induction vs generalizing st with
  | nil => simp only [PhysState.rcIncList, Option.some.injEq] at h; subst h; rfl
  | cons v vs ih =>
    simp only [PhysState.rcIncList, bind, Option.bind] at h
    cases hi : st.rcInc v 1 with
    | none => simp [hi] at h
    | some st₁ =>
      rw [hi] at h
      exact (ih h).trans (PhysState.rcInc_length hi)

theorem PhysState.rcDecList_length :
    ∀ {fuel : Nat} {st st' : PhysState} {vs : List PhysVal},
      st.rcDecList fuel vs = some st' → st'.cells.length = st.cells.length
  | _, _, _, [], h => by simp only [PhysState.rcDecList, Option.some.injEq] at h; subst h; rfl
  | 0, _, _, _ :: _, h => by simp [PhysState.rcDecList] at h
  | fuel + 1, st, st', v :: vs, h => by
    cases v with
    | imm _ =>
      simp only [PhysState.rcDecList] at h
      exact PhysState.rcDecList_length h
    | ptr a =>
      simp only [PhysState.rcDecList] at h
      cases hc : st.cells[a]? with
      | none => simp [hc] at h
      | some c =>
        cases c with
        | live rc b =>
          simp only [hc] at h
          by_cases h0 : rc = 0
          · simp [h0] at h
          · by_cases h1 : rc = 1
            · subst h1
              simp only [beq_iff_eq, ite_true, bind, Option.bind] at h
              cases hsub : st.rcDecList fuel b.fields with
              | none => simp [hsub] at h
              | some st₁ =>
                rw [hsub] at h
                exact (PhysState.rcDecList_length h).trans (PhysState.rcDecList_length hsub)
            · simp only [beq_iff_eq, h0, h1, ite_false] at h
              simpa using PhysState.rcDecList_length h

theorem PhysState.resetCell_length {fuel : Nat} {st st' : PhysState} {a : Nat}
    {ctor : IxCC.Fir.CtorInfo} {mask : Nat} {uniq : Bool} {slot : Option Nat}
    (h : st.resetCell fuel a ctor mask uniq = some (slot, st')) :
    st'.cells.length = st.cells.length := by
  unfold PhysState.resetCell at h
  cases hc : st.cells[a]? with
  | none => simp [hc] at h
  | some c =>
    cases c with
    | live rc pb =>
      rw [hc] at h
      dsimp only at h
      by_cases h0 : rc = 0
      · simp [h0] at h
      · by_cases h1 : rc = 1
        · subst h1
          simp only [beq_iff_eq, h0, ↓reduceIte, bind, Option.bind] at h
          split at h
          · cases h
          · next st₂ hd =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, rfl⟩ := h
            simpa using PhysState.rcDecList_length hd
        · simp only [beq_iff_eq, h0, h1, ↓reduceIte] at h
          by_cases hu : uniq = true
          · simp [hu] at h
          · have huf : uniq = false := Bool.eq_false_iff.mpr hu
            simp only [huf, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at h
            split at h
            · cases h
            · next st₂ hi =>
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨_, rfl⟩ := h
              simpa using PhysState.rcIncList_length hi

theorem PhysState.reuseSlot_length_le {st st' : PhysState} {slot : Option Nat}
    {b : PhysBody} {uniq : Bool} {a : Nat}
    (h : st.reuseSlot slot b uniq = some (a, st')) :
    st.cells.length ≤ st'.cells.length ∧ st'.cells.length ≤ st.cells.length + 1 := by
  cases slot with
  | none =>
    simp only [PhysState.reuseSlot] at h
    split at h
    · cases h
    · simp only [PhysState.allocCell, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      simp
  | some a₀ =>
    simp only [PhysState.reuseSlot] at h
    cases hc : st.cells[a₀]? with
    | none => simp [hc] at h
    | some c =>
      simp only [hc] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        simp
      · simp only [PhysState.allocCell, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        simp

/-- `reuseSlot` never overwrites an array cell (`ArrCell`, class `.arr`) with a non-array
constructor cell (or vice versa), because `sizeClassOfBody` separates `.arr` from
`.small`/`.medium`/`.large`. -/
theorem PhysState.reuseSlot_no_arr_ctor_mix {st : PhysState} {a rc : Nat}
    {pbOld b : PhysBody} {uniq : Bool}
    (hcell : st.cells[a]? = some (.live rc pbOld))
    (hmix : (pbOld.ctor.key = .arr ∧ b.ctor.key ≠ .arr) ∨
            (pbOld.ctor.key ≠ .arr ∧ b.ctor.key = .arr)) :
    st.reuseSlot (some a) b uniq = some (st.allocCell b) := by
  have hne : sizeClassOfBody pbOld ≠ sizeClassOfBody b := by
    intro heq
    rcases hmix with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ha : sizeClassOfBody pbOld = .arr := (sizeClassOfBody_eq_arr_iff pbOld).mpr h1
      exact sizeClassOfBody_ne_arr h2 (heq.symm.trans ha)
    · have hb : sizeClassOfBody b = .arr := (sizeClassOfBody_eq_arr_iff b).mpr h2
      exact sizeClassOfBody_ne_arr h1 (heq.trans hb)
  simp [PhysState.reuseSlot, hcell, PhysCell.sizeClass, beq_eq_false_iff_ne.mpr hne]

theorem PhysState.ensureUnique_length_le {st st' : PhysState} {v v' : PhysVal}
    (h : st.ensureUnique v = some (v', st')) :
    st.cells.length ≤ st'.cells.length ∧ st'.cells.length ≤ st.cells.length + 1 := by
  cases v with
  | imm _ =>
    simp only [PhysState.ensureUnique, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact ⟨Nat.le_refl _, Nat.le_succ _⟩
  | ptr a =>
    unfold PhysState.ensureUnique at h
    dsimp only at h
    cases hc : st.cells[a]? with
    | none => simp [hc] at h
    | some c =>
      cases c with
      | live rc pb =>
        rw [hc] at h
        dsimp only at h
        by_cases h0 : rc = 0
        · simp [h0] at h
        · by_cases h1 : rc = 1
          · subst h1
            simp only [beq_iff_eq, h0, ↓reduceIte,
              Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, rfl⟩ := h
            exact ⟨Nat.le_refl _, Nat.le_succ _⟩
          · simp only [beq_iff_eq, h0, h1, ↓reduceIte, bind, Option.bind] at h
            cases hi : (PhysState.mk (st.cells.set a (.live (rc - 1) pb))).rcIncList pb.fields with
            | none => simp [hi] at h
            | some st₂ =>
              rw [hi] at h
              simp only [PhysState.allocCell, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨_, rfl⟩ := h
              have hlen₂ := PhysState.rcIncList_length hi
              simp only [List.length_append, List.length_singleton, hlen₂, List.length_set]
              omega

/-! ## 2. Simulation Relation (`SimHeap`) -/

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

/-- Core heap simulation invariant linking the abstract Perceus heap `H : Own.Heap false`
to a physical Full-RC + leaking RAM state `st : PhysState` via address map `φ`.
Logically dead/leaked cells remain in `st.cells` at addresses outside the image of `φ`. -/
structure SimHeap (H : Heap false) (st : PhysState) (φ : Nat → Option Nat) : Prop where
  live_mapped : ∀ l rc b, H.cell? l = some (.live rc .dyn b) →
    ∃ a pb, φ l = some a ∧ a < st.cells.length ∧
      st.cells[a]? = some (.live rc pb) ∧ BodyRel φ b pb
  only_live_mapped : ∀ l a, φ l = some a →
    ∃ rc b, H.cell? l = some (.live rc .dyn b)
  inj : ∀ l₁ l₂ a, φ l₁ = some a → φ l₂ = some a → l₁ = l₂

/-! ## 3. Basic Structural Lemmas -/

theorem SimHeap.empty :
    SimHeap ({} : Heap false) PhysState.empty (fun _ => none) where
  live_mapped := by intro l rc b h; simp [Heap.cell?] at h
  only_live_mapped := by intro l a h; cases h
  inj := by intro l₁ l₂ a h; cases h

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

theorem ValRel.isImm_of_imm {φ : Nat → Option Nat} {v w : RVal}
    (h : ValRel φ v (.imm w)) : v.isImm = true := by
  cases v <;> simp [RVal.isImm, ValRel] at h ⊢

theorem ValRel.eq_of_imm {φ : Nat → Option Nat} {v w : RVal}
    (h : ValRel φ v (.imm w)) : v = w := by
  cases v <;> simp [ValRel] at h <;> exact h.symm

theorem ValRel.imm_iff {φ : Nat → Option Nat} {v w : RVal} :
    ValRel φ v (.imm w) ↔ v.isImm = true ∧ v = w := by
  cases v <;> simp [RVal.isImm, ValRel, eq_comm]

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

theorem SimHeap.live_at {H : Heap false} {st : PhysState} {φ : Nat → Option Nat}
    (hsim : SimHeap H st φ) {l rc a : Nat} {b : Body}
    (hc : H.cell? l = some (.live rc .dyn b)) (hφ : φ l = some a) :
    ∃ pb, a < st.cells.length ∧ st.cells[a]? = some (.live rc pb) ∧ BodyRel φ b pb := by
  obtain ⟨a', pb, hφ', hlt, hcell, hbody⟩ := hsim.live_mapped l rc b hc
  rw [hφ] at hφ'
  cases hφ'
  exact ⟨pb, hlt, hcell, hbody⟩

theorem SimHeap.lt_size {H : Heap false} {st : PhysState} {φ : Nat → Option Nat}
    (hsim : SimHeap H st φ) {l a : Nat} (hφ : φ l = some a) : l < H.size := by
  obtain ⟨rc, b, hc⟩ := hsim.only_live_mapped l a hφ
  exact (Array.getElem?_eq_some_iff.mp hc).1

theorem SimHeap.fresh_unmapped {H : Heap false} {st : PhysState} {φ : Nat → Option Nat}
    (hsim : SimHeap H st φ) : φ H.size = none := by
  cases hφ : φ H.size with
  | none => rfl
  | some a =>
    have hlt := hsim.lt_size hφ
    omega

theorem SimHeap.addr_lt_length {H : Heap false} {st : PhysState} {φ : Nat → Option Nat}
    (hsim : SimHeap H st φ) {l a : Nat} (hφ : φ l = some a) : a < st.cells.length := by
  obtain ⟨rc, b, hc⟩ := hsim.only_live_mapped l a hφ
  obtain ⟨_, hlt, _, _⟩ := hsim.live_at hc hφ
  exact hlt

theorem SimHeap.valRel_ne_fresh {H : Heap false} {st : PhysState} {φ : Nat → Option Nat}
    (hsim : SimHeap H st φ) {v : RVal} {pv : PhysVal}
    (hv : ValRel φ v pv) : v ≠ .loc H.size := by
  intro he
  subst he
  obtain ⟨a, _, hφ⟩ := ValRel.loc_iff.mp hv
  rw [hsim.fresh_unmapped] at hφ
  cases hφ

theorem SimHeap.list_avoids_fresh {H : Heap false} {st : PhysState} {φ : Nat → Option Nat}
    (hsim : SimHeap H st φ) {vs : List RVal} {pvs : List PhysVal}
    (h : List.Forall₂ (ValRel φ) vs pvs) : RVal.loc H.size ∉ vs := by
  induction h with
  | nil => simp
  | cons hv _ ih =>
    intro hm
    rcases List.mem_cons.mp hm with he | hm
    · exact hsim.valRel_ne_fresh hv he.symm
    · exact ih hm

theorem SimHeap.valRel_of_submap {H' : Heap false} {st' : PhysState}
    {φ φ' : Nat → Option Nat}
    (hsim' : SimHeap H' st' φ')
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
    {φ φ' : Nat → Option Nat}
    (hsim' : SimHeap H' st' φ')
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

/-- Physical `allocCell` refines `Own.Heap.alloc .rc`, appending a fresh cell at
`st.cells.length` and preserving `SimHeap` and all existing `ValRel` witnesses. -/
theorem simHeap_alloc {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {b : Body} {pb : PhysBody}
    (hsim : SimHeap H st φ) (hb : BodyRel φ b pb) :
    let (a, st') := st.allocCell pb
    let φ' := Function.update φ H.size (some a)
    SimHeap (H.alloc .rc b).2 st' φ' ∧
    ValRel φ' (H.alloc .rc b).1 (.ptr a) ∧
    (∀ v pv, ValRel φ v pv → ValRel φ' v pv) ∧
    st'.cells.length = st.cells.length + 1 := by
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
  simp only [PhysState.allocCell]
  refine ⟨?_, ?_, hval_ext st.cells.length, by simp⟩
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
          exact hsim.inj l₁ l₂ al h₁ h₂ }
  · simp only [Heap.alloc, Heap.size, ValRel, Function.update_self]

/-! ## 5. Count Updates (`simHeap_inc`, `simHeap_incList`) -/

/-- Updating the reference count of a live dynamic cell in place preserves `SimHeap`,
`φ`, and `cells.length`. -/
theorem simHeap_set_rc {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat}
    {l rc rc' a : Nat} {b : Body} {pb : PhysBody}
    (hsim : SimHeap H st φ)
    (hc : H.cell? l = some (.live rc .dyn b))
    (hφl : φ l = some a)
    (hcell : st.cells[a]? = some (.live rc pb))
    (hbody : BodyRel φ b pb) :
    SimHeap (setCell H l (.live rc' .dyn b))
      ⟨st.cells.set a (.live rc' pb)⟩ φ := by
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
      inj := hsim.inj }

/-- Physical `rcInc` refines `Own.Rc.inc` with identical address map `φ`. -/
theorem simHeap_inc {H H' : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {v : RVal} {pv : PhysVal} {n : Nat}
    (hsim : SimHeap H st φ) (hv : ValRel φ v pv)
    (hinc : IxCC.Own.Rc.inc H v n = some H') :
    ∃ st', st.rcInc pv n = some st' ∧
      SimHeap H' st' φ ∧
      st'.cells.length = st.cells.length := by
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
      refine ⟨⟨st.cells.set a (.live (rc + n) pb)⟩, ?_, ?_, by simp⟩
      · simp [PhysState.rcInc, hcell, hrc]
      · exact simHeap_set_rc hsim hc hφl hcell hbody
  | lit _ | ctor0 _ | erased =>
    have hpv : pv = .imm _ := hv.imm_eq rfl
    subst hpv
    simp only [IxCC.Own.Rc.inc, IxCC.Own.Rc.changeCount, Option.some.injEq] at hinc
    subst hinc
    exact ⟨st, rfl, hsim, rfl⟩

/-- Scalar RC-inc elision: on any immediate physical value `.imm w` (`.erased`, `.lit _`,
`.ctor0 _`), both logical `Rc.inc` and physical `rcInc` are exact no-ops for every `n`,
leaving `H`, `st`, and `φ` unchanged. -/
theorem simHeap_inc_imm {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {v w : RVal} (n : Nat)
    (hsim : SimHeap H st φ) (hv : ValRel φ v (.imm w)) :
    IxCC.Own.Rc.inc H v n = some H ∧
    st.rcInc (.imm w) n = some st ∧
    SimHeap H st φ := by
  cases v with
  | loc l => simp [ValRel] at hv
  | lit _ | ctor0 _ | erased =>
    exact ⟨rfl, rfl, hsim⟩

/-- Physical `rcIncList` refines `Own.Plain.incList` with identical address map `φ`. -/
theorem simHeap_incList {H H' : Heap false} {st : PhysState}
    {φ : Nat → Option Nat}
    {vs : List RVal} {pvs : List PhysVal}
    (hsim : SimHeap H st φ) (hvs : List.Forall₂ (ValRel φ) vs pvs)
    (hinc : incList H vs = some H') :
    ∃ st', st.rcIncList pvs = some st' ∧
      SimHeap H' st' φ ∧
      st'.cells.length = st.cells.length := by
  induction hvs generalizing H st with
  | nil =>
    simp only [incList, Option.some.injEq] at hinc
    subst hinc
    exact ⟨st, rfl, hsim, rfl⟩
  | @cons x _ _ _ hv hrest ih =>
    simp only [incList, bind, Option.bind] at hinc
    cases hi : IxCC.Own.Rc.inc H x 1 with
    | none => simp [hi] at hinc
    | some H₁ =>
      rw [hi] at hinc
      obtain ⟨st₁, hpi, hsim₁, hlen₁⟩ := simHeap_inc hsim hv hi
      obtain ⟨st₂, hpi₂, hsim₂, hlen₂⟩ := ih hsim₁ hinc
      refine ⟨st₂, ?_, hsim₂, hlen₂.trans hlen₁⟩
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

/-- Zero-count RC-inc elision: if `Rc.inc H v 0 = some H'`, then `H' = H` and both physical
`st` and `φ` are unchanged (even when `v` is a heap location). -/
theorem simHeap_inc_zero {H H' : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {v : RVal} {pv : PhysVal}
    (hsim : SimHeap H st φ) (hv : ValRel φ v pv)
    (hinc : IxCC.Own.Rc.inc H v 0 = some H') :
    H' = H ∧ st.rcInc pv 0 = some st ∧ SimHeap H' st φ := by
  cases v with
  | loc l =>
    obtain ⟨a, rfl, hφl⟩ := ValRel.loc_iff.mp hv
    obtain ⟨rc, b, hc⟩ := hsim.only_live_mapped l a hφl
    obtain ⟨pb, ha, hcell, _⟩ := hsim.live_at hc hφl
    simp only [IxCC.Own.Rc.inc, IxCC.Own.Rc.changeCount, hc, Nat.add_zero] at hinc
    by_cases hrc : rc = 0
    · simp [hrc] at hinc
    · simp only [beq_iff_eq, hrc, ite_false, bind, Option.bind, Option.some.injEq] at hinc
      have hH : H' = H := by rw [← hinc]; exact setCell_self hc
      have hset : st.cells.set a (.live rc pb) = st.cells := by
        apply List.ext_getElem?
        intro k
        by_cases hak : a = k
        · subst hak; rw [List.getElem?_set_self ha, hcell]
        · rw [List.getElem?_set_ne hak]
      refine ⟨hH, ?_, hH ▸ hsim⟩
      simp [PhysState.rcInc, hcell, hrc, hset]
  | lit _ | ctor0 _ | erased =>
    have hpv : pv = .imm _ := hv.imm_eq rfl
    subst hpv
    simp only [IxCC.Own.Rc.inc, IxCC.Own.Rc.changeCount, Option.some.injEq] at hinc
    subst hinc
    exact ⟨rfl, rfl, hsim⟩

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

/-- Commutation of pre-decrementing a shared cell `l` (`rc + 2 → rc + 1`) with `Rc.inc` (forward). -/
theorem inc_setCell_dec_comm_fwd {H H₁ : Heap false} {l rc : Nat} {b : Body} {v : RVal} {n : Nat}
    (hc : H.cell? l = some (.live (rc + 2) .dyn b))
    (hinc : IxCC.Own.Rc.inc H v n = some H₁) :
    ∃ rc₁, H₁.cell? l = some (.live (rc₁ + 2) .dyn b) ∧
      IxCC.Own.Rc.inc (setCell H l (.live (rc + 1) .dyn b)) v n =
        some (setCell H₁ l (.live (rc₁ + 1) .dyn b)) := by
  have hl : l < H.size := (Array.getElem?_eq_some_iff.mp hc).1
  have hcDec : (setCell H l (.live (rc + 1) .dyn b)).cell? l = some (.live (rc + 1) .dyn b) := by
    rw [setCell_cell H l _ hl l]; simp
  cases v with
  | lit _ | ctor0 _ | erased =>
    simp only [IxCC.Own.Rc.inc, changeCount, Option.some.injEq] at hinc
    subst hinc
    exact ⟨rc, hc, rfl⟩
  | loc k =>
    by_cases hkl : k = l
    · subst hkl
      rw [inc_dyn hc (by omega) n, Option.some.injEq] at hinc
      subst hinc
      refine ⟨rc + n, ?_, ?_⟩
      · rw [setCell_cell H k _ hl k]
        simp; omega
      · rw [inc_dyn hcDec (by omega) n, setCell_setCell_same, setCell_setCell_same]
        congr 3; omega
    · cases hck : H.cell? k with
      | none => simp [IxCC.Own.Rc.inc, changeCount, hck] at hinc
      | some ck =>
        have hckDec : (setCell H l (.live (rc + 1) .dyn b)).cell? k = some ck := by
          rw [setCell_cell H l _ hl k, ite_eq_right (Ne.symm hkl)]; exact hck
        cases ck with
        | dead => simp [IxCC.Own.Rc.inc, changeCount, hck] at hinc
        | live rck mk bk =>
          cases mk with
          | static =>
            simp only [IxCC.Own.Rc.inc, changeCount, hck, Option.some.injEq] at hinc
            subst hinc
            exact ⟨rc, hc, by simp [IxCC.Own.Rc.inc, changeCount, hckDec]⟩
          | dyn =>
            by_cases hz : rck = 0
            · simp [IxCC.Own.Rc.inc, changeCount, hck, hz] at hinc
            · have hk : k < H.size := (Array.getElem?_eq_some_iff.mp hck).1
              rw [inc_dyn hck (by omega) n, Option.some.injEq] at hinc
              subst hinc
              refine ⟨rc, ?_, ?_⟩
              · rw [setCell_cell H k _ hk l, ite_eq_right hkl]; exact hc
              · rw [inc_dyn hckDec (by omega) n, setCell_setCell_comm H (Ne.symm hkl)]

/-- Commutation of pre-decrementing a shared cell `l` (`rc + 2 → rc + 1`) with `incList` (forward). -/
theorem incList_setCell_dec_comm_fwd {H H₁ : Heap false} {l rc : Nat} {b : Body} {xs : List RVal}
    (hc : H.cell? l = some (.live (rc + 2) .dyn b))
    (hinc : incList H xs = some H₁) :
    ∃ rc₁, H₁.cell? l = some (.live (rc₁ + 2) .dyn b) ∧
      incList (setCell H l (.live (rc + 1) .dyn b)) xs =
        some (setCell H₁ l (.live (rc₁ + 1) .dyn b)) := by
  induction xs generalizing H rc with
  | nil =>
    simp only [incList, Option.some.injEq] at hinc
    subst hinc
    exact ⟨rc, hc, rfl⟩
  | cons x xs ih =>
    simp only [incList, bind, Option.bind] at hinc
    cases hi : IxCC.Own.Rc.inc H x 1 with
    | none => simp [hi] at hinc
    | some H' =>
      rw [hi] at hinc
      obtain ⟨rc', hc', hiDec⟩ := inc_setCell_dec_comm_fwd hc hi
      obtain ⟨rc₁, hc₁, hrest⟩ := ih hc' hinc
      exact ⟨rc₁, hc₁, by simp only [incList, bind, Option.bind, hiDec]; exact hrest⟩

/-- Commutation of pre-decrementing a shared cell `l` (`rc + 2 → rc + 1`) with `Rc.inc` (backward). -/
theorem inc_setCell_dec_comm_bwd {H H₁' : Heap false} {l rc : Nat} {b : Body} {v : RVal} {n : Nat}
    (hc : H.cell? l = some (.live (rc + 2) .dyn b))
    (hinc : IxCC.Own.Rc.inc (setCell H l (.live (rc + 1) .dyn b)) v n = some H₁') :
    ∃ H₁ rc₁, IxCC.Own.Rc.inc H v n = some H₁ ∧
      H₁.cell? l = some (.live (rc₁ + 2) .dyn b) ∧
      H₁' = setCell H₁ l (.live (rc₁ + 1) .dyn b) := by
  have hl : l < H.size := (Array.getElem?_eq_some_iff.mp hc).1
  have hH₁ : ∃ H₁, IxCC.Own.Rc.inc H v n = some H₁ := by
    cases v with
    | lit _ | ctor0 _ | erased => exact ⟨H, rfl⟩
    | loc k =>
      by_cases hkl : k = l
      · subst hkl; exact ⟨_, inc_dyn hc (by omega) n⟩
      · have hckEq : (setCell H l (.live (rc + 1) .dyn b)).cell? k = H.cell? k := by
          rw [setCell_cell H l _ hl k, ite_eq_right (Ne.symm hkl)]
        cases hck : H.cell? k with
        | none => simp [IxCC.Own.Rc.inc, changeCount, hckEq, hck] at hinc
        | some ck =>
          cases ck with
          | dead => simp [IxCC.Own.Rc.inc, changeCount, hckEq, hck] at hinc
          | live rck mk bk =>
            cases mk with
            | static => exact ⟨H, by simp [IxCC.Own.Rc.inc, changeCount, hck]⟩
            | dyn =>
              by_cases hz : rck = 0
              · simp [IxCC.Own.Rc.inc, changeCount, hckEq, hck, hz] at hinc
              · exact ⟨_, inc_dyn hck (by omega) n⟩
  obtain ⟨H₁, hi⟩ := hH₁
  obtain ⟨rc₁, hc₁, hiDec⟩ := inc_setCell_dec_comm_fwd hc hi
  rw [hinc, Option.some.injEq] at hiDec
  exact ⟨H₁, rc₁, hi, hc₁, hiDec⟩

/-- Commutation of pre-decrementing a shared cell `l` (`rc + 2 → rc + 1`) with `incList` (backward). -/
theorem incList_setCell_dec_comm_bwd {H H₁' : Heap false} {l rc : Nat} {b : Body} {xs : List RVal}
    (hc : H.cell? l = some (.live (rc + 2) .dyn b))
    (hinc : incList (setCell H l (.live (rc + 1) .dyn b)) xs = some H₁') :
    ∃ H₁ rc₁, incList H xs = some H₁ ∧
      H₁.cell? l = some (.live (rc₁ + 2) .dyn b) ∧
      H₁' = setCell H₁ l (.live (rc₁ + 1) .dyn b) := by
  induction xs generalizing H rc with
  | nil =>
    simp only [incList, Option.some.injEq] at hinc
    subst hinc
    exact ⟨H, rc, rfl, hc, rfl⟩
  | cons x xs ih =>
    simp only [incList, bind, Option.bind] at hinc
    cases hi : IxCC.Own.Rc.inc (setCell H l (.live (rc + 1) .dyn b)) x 1 with
    | none => simp [hi] at hinc
    | some H' =>
      rw [hi] at hinc
      obtain ⟨H₀, rc₀, hi₀, hc₀, rfl⟩ := inc_setCell_dec_comm_bwd hc hi
      obtain ⟨H₁, rc₁, hrest, hc₁, rfl⟩ := ih hc₀ hinc
      exact ⟨H₁, rc₁, by simp only [incList, bind, Option.bind, hi₀]; exact hrest, hc₁, rfl⟩

/-! ## 6. FBIP In-Place Reuse (`simHeap_reuseInPlace`) -/

/-- **The FBIP In-Place Reuse Theorem:**
Reusing a unique dynamic cell `l` (`rc = 1`, mapped at `φ l = some a`) for a new body `b'`
in `Own.Rc.reuseCell` is refined by `st.reuseInPlace a pb'` at the EXACT same physical address `a`,
with ZERO allocations (`st'.cells.length = st.cells.length`). -/
theorem simHeap_reuseInPlace {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ext : Nat → Nat}
    {l a : Nat} {b b' : Body} {pb' : PhysBody} {rest : List RVal}
    (hsim : SimHeap H st φ)
    (hc : H.cell? l = some (.live 1 .dyn b))
    (hb : Balance H ext (.loc l :: rest))
    (hφl : φ l = some a)
    (hbody' : BodyRel (Function.update (Function.update φ l none) H.size (some a)) b' pb') :
    let φ' := Function.update (Function.update φ l none) H.size (some a)
    let st' := st.reuseInPlace a pb'
    ∃ H', reuseCell H l b' = some (.loc H.size, H') ∧
      SimHeap H' st' φ' ∧
      st'.cells.length = st.cells.length := by
  have hl : l < H.size := (Array.getElem?_eq_some_iff.mp hc).1
  obtain ⟨_, _, hedgeL, _, _, hedgeS, _⟩ := reuse_exclusive hc hb
  have ha : a < st.cells.length := hsim.addr_lt_length hφl
  refine ⟨reusedHeap H l b', reuseCell_some hc, ?_, by simp [PhysState.reuseInPlace]⟩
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
              exact hsim.inj k₁ k₂ ak h₁ h₂ }

/-- Convenience corollary of `simHeap_reuseInPlace` when the new body `b'` is related under the
pre-reuse map `φ` and avoids `.loc l`. -/
theorem simHeap_reuseInPlace_of_old {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ext : Nat → Nat}
    {l a : Nat} {b b' : Body} {pb' : PhysBody} {rest : List RVal}
    (hsim : SimHeap H st φ)
    (hc : H.cell? l = some (.live 1 .dyn b))
    (hb : Balance H ext (.loc l :: rest))
    (hφl : φ l = some a)
    (hbody' : BodyRel φ b' pb')
    (hnoL : RVal.loc l ∉ b'.fields) :
    let φ' := Function.update (Function.update φ l none) H.size (some a)
    let st' := st.reuseInPlace a pb'
    ∃ H', reuseCell H l b' = some (.loc H.size, H') ∧
      SimHeap H' st' φ' ∧
      st'.cells.length = st.cells.length := by
  have hnoS : RVal.loc H.size ∉ b'.fields := hsim.list_avoids_fresh hbody'.2
  have hbodyNew : BodyRel (Function.update (Function.update φ l none) H.size (some a)) b' pb' :=
    hbody'.of_agree fun j hj => by
      have hjs : j ≠ H.size := fun h => hnoS (h ▸ hj)
      have hjl : j ≠ l := fun h => hnoL (h ▸ hj)
      rw [Function.update_of_ne hjs, Function.update_of_ne hjl]
  exact simHeap_reuseInPlace hsim hc hb hφl hbodyNew

/-! ## 7. Leaking Reclamation & Recursive Release (`simHeap_unmap_dead`, `simHeap_dropAll`) -/

/-- Leaking unmap step: marking an unreferenced live cell `l` dead in `H` and removing `l` from
`φ` preserves `SimHeap` without mutating physical RAM `st` (the physical cell is simply leaked
at an address outside the image of `φ`). -/
theorem simHeap_unmap_dead {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {l : Nat} {rc : Nat} {b : Body}
    (hsim : SimHeap H st φ)
    (hc : H.cell? l = some (.live rc .dyn b))
    (hedge : edgeCount H l = 0) :
    SimHeap (setCell H l .dead) st (Function.update φ l none) := by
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
            exact hsim.inj k₁ k₂ ak h₁ h₂ }

/-- Cross-class fallback reuse corollary: when a unique dynamic cell `l` (`rc = 1`) is replaced
by a new body `b'` whose fields are related under `φ` and avoid `.loc l`, leaking `l`'s old
physical address and allocating `pb'` fresh via `st.allocCell pb'` refines `Own.Rc.reuseCell`. -/
theorem simHeap_reuseAlloc_of_old {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ext : Nat → Nat}
    {l : Nat} {b b' : Body} {pb' : PhysBody} {rest : List RVal}
    (hsim : SimHeap H st φ)
    (hc : H.cell? l = some (.live 1 .dyn b))
    (hb : Balance H ext (.loc l :: rest))
    (hbody' : BodyRel φ b' pb')
    (hnoL : RVal.loc l ∉ b'.fields) :
    let (aNew, st') := st.allocCell pb'
    let φ' := Function.update (Function.update φ l none) H.size (some aNew)
    ∃ H', reuseCell H l b' = some (.loc H.size, H') ∧
      SimHeap H' st' φ' ∧
      ValRel φ' (.loc H.size) (.ptr aNew) ∧
      (∀ u pu, ValRel φ u pu → u ≠ .loc l → ValRel φ' u pu) ∧
      st'.cells.length = st.cells.length + 1 := by
  obtain ⟨_, _, hedgeL, _, _, _, _⟩ := reuse_exclusive hc hb
  let H₁ := setCell H l .dead
  let φ₁ := Function.update φ l none
  have hsim₁ : SimHeap H₁ st φ₁ := simHeap_unmap_dead hsim hc hedgeL
  have hbody₁ : BodyRel φ₁ b' pb' :=
    hbody'.of_agree fun k hk => by
      have hkl : k ≠ l := fun h => hnoL (h ▸ hk)
      exact Function.update_of_ne hkl none φ
  have hsz₁ : H₁.size = H.size := setCell_size H l .dead
  obtain ⟨hsim₂, hvalNew, hvalExt, hlen₂⟩ := simHeap_alloc hsim₁ hbody₁
  refine ⟨reusedHeap H l b', reuseCell_some hc, hsz₁ ▸ hsim₂, ?_, ?_, hlen₂⟩
  · have h : ValRel (Function.update φ₁ H₁.size (some (st.allocCell pb').1))
        (.loc H₁.size) (.ptr (st.allocCell pb').1) := hvalNew
    rwa [hsz₁] at h
  · intro u pu hu huNeL
    have hu₁ : ValRel φ₁ u pu := hu.of_agree fun k hk => by
      have hkl : k ≠ l := fun h => huNeL (by rw [hk, h])
      exact Function.update_of_ne hkl none φ
    have h := hvalExt u pu hu₁
    rwa [hsz₁] at h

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
Under `Balance H ext vs` and `SimHeap H st φ`, for any `fuel ≥ decFuel H vs`,
`Own.Rc.dropAll H vs` and `PhysState.rcDecList fuel pvs` both succeed, preserving `SimHeap`
and `Balance`, with ZERO RAM growth (`st'.cells.length = st.cells.length`), address stability
for surviving cells, and non-interference on all unmapped addresses (leaked cells are never
overwritten). -/
theorem simHeap_dropAll (H : Heap false) (vs : List RVal)
    {st : PhysState} {φ : Nat → Option Nat}
    {ext : Nat → Nat} {pvs : List PhysVal} {fuel : Nat}
    (hsim : SimHeap H st φ)
    (hb : Balance H ext vs)
    (hvs : List.Forall₂ (ValRel φ) vs pvs)
    (hfuel : decFuel H vs ≤ fuel) :
    ∃ H' st' φ',
      dropAll H vs = some H' ∧
      st.rcDecList fuel pvs = some st' ∧
      SimHeap H' st' φ' ∧
      Balance H' ext [] ∧
      st'.cells.length = st.cells.length ∧
      (∀ k a, φ' k = some a → φ k = some a) ∧
      (∀ a, a < st.cells.length → (∀ k, φ k ≠ some a) → st'.cells[a]? = st.cells[a]?) := by
  match hvsEq : vs, hvs with
  | [], .nil =>
    refine ⟨H, st, φ, dropAll_nil H, by simp [PhysState.rcDecList], hsim, hb, rfl,
      fun _ _ h => h, fun _ _ _ => rfl⟩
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
      obtain ⟨H', st', φ', hdrop, hdec, hsim', hb', hlen, hsub, huntouch⟩ :=
        simHeap_dropAll H rest hsim hbRest hrest hfuelRest
      refine ⟨H', st', φ', ?_, ?_, hsim', hb', hlen, hsub, huntouch⟩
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
                  -- Final release (leaking): rc == 1; leave cell `a` untouched and drop fields
                  obtain ⟨pb, _, hcellA, hbody⟩ := hsim.live_at hc hφl
                  obtain ⟨_, _, hedgeL, hrefsFields, _, _, _⟩ := reuse_exclusive hc hb
                  let H₁ := setCell H l .dead
                  let φ₁ := Function.update φ l none
                  have hsim₁ : SimHeap H₁ st φ₁ := simHeap_unmap_dead hsim hc hedgeL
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
                  obtain ⟨H₂, st₁, φ₂, hdrop₁, hdec₁, hsim₂, hb₂ext, hlen₁, hsub₁, huntouch₁⟩ :=
                    simHeap_dropAll H₁ b.fields hsim₁ hbFields hforFields hfuelFields
                  have hb₂ : Balance H₂ ext rest := balance_merge_pending hb₂ext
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
                  obtain ⟨H₃, st₃, φ₃, hdrop₂, hdec₂, hsim₃, hb₃, hlen₃, hsub₂, huntouch₂⟩ :=
                    simHeap_dropAll H₂ rest hsim₂ hb₂ hforRest₂ hfuelRest
                  refine ⟨H₃, st₃, φ₃, ?_, ?_, hsim₃, hb₃,
                    by omega,
                    (fun k x hkx => hsub₁₀ k x (hsub₂ k x hkx)),
                    ?_⟩
                  · rw [dropAll_cons_step (releaseOne_final hc rest), dropAll_append, hdrop₁]
                    exact hdrop₂
                  · simp only [PhysState.rcDecList, hcellA, beq_iff_eq, ite_true, bind, Option.bind,
                      hdec₁]
                    exact hdec₂
                  · intro a₀ ha₀ hne₀
                    have hne₁ : ∀ k, φ₁ k ≠ some a₀ := by
                      intro k hk
                      dsimp only [φ₁] at hk
                      by_cases hkl : k = l
                      · subst hkl; rw [Function.update_self] at hk; cases hk
                      · rw [Function.update_of_ne hkl] at hk
                        exact hne₀ k hk
                    have hne₂ : ∀ k, φ₂ k ≠ some a₀ := fun k hk => hne₁ k (hsub₁ k a₀ hk)
                    have hu₂ := huntouch₂ a₀ (by omega) hne₂
                    have hu₁ := huntouch₁ a₀ ha₀ hne₁
                    rw [hu₂, hu₁]
                | succ rc =>
                  -- Shared decrement: rc + 2 → rc + 1
                  obtain ⟨pb, _, hcellA, hbody⟩ := hsim.live_at hc hφl
                  let H₁ := setCell H l (.live (rc + 1) .dyn b)
                  let st₁ : PhysState := ⟨st.cells.set a (.live (rc + 1) pb)⟩
                  have hsim₁ : SimHeap H₁ st₁ φ := simHeap_set_rc hsim hc hφl hcellA hbody
                  have hb₁ : Balance H₁ ext rest := balance_shared hc hb
                  have hmass₁ : mass H₁ < mass H := mass_dec_lt hc
                  have hfields₁ : totalFields H₁ = totalFields H := by
                    have hf := totalFields_set hc (.live (rc + 1) .dyn b)
                    dsimp only [H₁]
                    simp only [cellFields] at hf; omega
                  have hfuelRest : decFuel H₁ rest ≤ fuel' := by
                    simp only [decFuel, List.length_cons] at hfuel ⊢; omega
                  obtain ⟨H', st', φ', hdrop, hdec, hsim', hb', hlen, hsub, huntouch⟩ :=
                    simHeap_dropAll H₁ rest hsim₁ hb₁ hrest hfuelRest
                  have hstep : releaseOne H (.loc l) rest = some (H₁, rest) := by
                    simp [releaseOne, hc, H₁]
                  refine ⟨H', st', φ', ?_, ?_, hsim', hb', by simpa [st₁] using hlen,
                    hsub, ?_⟩
                  · rw [dropAll_cons_step hstep]; exact hdrop
                  · have hne0 : rc + 2 ≠ 0 := by omega
                    have hne1 : rc + 2 ≠ 1 := by omega
                    simp only [PhysState.rcDecList, hcellA, beq_iff_eq, hne0, hne1, ite_false]
                    simpa [st₁] using hdec
                  · intro a₀ ha₀ hne₀
                    have ha₀NeA : a₀ ≠ a := fun he => hne₀ l (he ▸ hφl)
                    have hu := huntouch a₀ (by simpa [st₁] using ha₀) hne₀
                    rw [hu]
                    simp only [st₁]
                    exact List.getElem?_set_ne (Ne.symm ha₀NeA)
termination_by (mass H, vs.length)
decreasing_by
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · exact Prod.Lex.left _ _ (mass_free_lt hc)
  · exact Prod.Lex.left _ _ (Nat.lt_of_le_of_lt hle₂.1 (mass_free_lt hc))
  · exact Prod.Lex.left _ _ (mass_dec_lt hc)

/-- Alias of `simHeap_dropAll` for recursive `rcDecList` simulation. -/
theorem simHeap_decList (H : Heap false) (vs : List RVal)
    {st : PhysState} {φ : Nat → Option Nat}
    {ext : Nat → Nat} {pvs : List PhysVal} {fuel : Nat}
    (hsim : SimHeap H st φ)
    (hb : Balance H ext vs)
    (hvs : List.Forall₂ (ValRel φ) vs pvs)
    (hfuel : decFuel H vs ≤ fuel) :
    ∃ H' st' φ',
      dropAll H vs = some H' ∧
      st.rcDecList fuel pvs = some st' ∧
      SimHeap H' st' φ' ∧
      Balance H' ext [] ∧
      st'.cells.length = st.cells.length ∧
      (∀ k a, φ' k = some a → φ k = some a) ∧
      (∀ a, a < st.cells.length → (∀ k, φ k ≠ some a) → st'.cells[a]? = st.cells[a]?) :=
  simHeap_dropAll H vs hsim hb hvs hfuel

/-- Single-value release step (`simHeap_dec_step`): specializes `simHeap_dropAll` to dropping a
single value `v` while retaining all `rest` and `external` roots with unchanged physical addresses. -/
theorem simHeap_dec_step {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ext : Nat → Nat}
    {v : RVal} {pv : PhysVal} {rest : List RVal} {fuel : Nat}
    (hsim : SimHeap H st φ)
    (hb : Balance H ext (v :: rest))
    (hv : ValRel φ v pv)
    (hfuel : decFuel H [v] ≤ fuel) :
    ∃ H' st' φ',
      dropAll H [v] = some H' ∧
      st.rcDecList fuel [pv] = some st' ∧
      SimHeap H' st' φ' ∧
      Balance H' ext rest ∧
      st'.cells.length = st.cells.length ∧
      (∀ k a, φ' k = some a → φ k = some a) ∧
      (∀ u pu, ValRel φ u pu → (ExternalRoot ext u ∨ u ∈ rest) → ValRel φ' u pu) := by
  have hbSingle : Balance H (fun k => ext k + refsIn k rest) [v] :=
    balance_split_pending (xs := [v]) (ys := rest) hb
  obtain ⟨H', st', φ', hdrop, hdec, hsim', hb'ext, hlen, hsub, _⟩ :=
    simHeap_dropAll H [v] hsim hbSingle (.cons hv .nil) hfuel
  have hb' : Balance H' ext rest := balance_merge_pending hb'ext
  refine ⟨H', st', φ', hdrop, hdec, hsim', hb', hlen, hsub, ?_⟩
  intro u pu hu hsurv
  refine hsim'.valRel_of_submap hsub hu fun l he => ?_
  subst he
  have hbl := hb' l
  rcases hsurv with hext | hmem
  · simp only [ExternalRoot] at hext; omega
  · have hp := refsIn_pos hmem; omega

/-- `simHeap_dropAll` additionally preserving `Own.Rc.HeapOk`. -/
theorem simHeap_dropAll_heapOk {H : Heap false} {vs : List RVal}
    {st : PhysState} {φ : Nat → Option Nat}
    {ext : Nat → Nat} {pvs : List PhysVal} {fuel : Nat}
    (hsim : SimHeap H st φ)
    (hok : HeapOk H)
    (hb : Balance H ext vs)
    (hvs : List.Forall₂ (ValRel φ) vs pvs)
    (hfuel : decFuel H vs ≤ fuel) :
    ∃ H' st' φ',
      dropAll H vs = some H' ∧
      st.rcDecList fuel pvs = some st' ∧
      SimHeap H' st' φ' ∧
      Balance H' ext [] ∧
      HeapOk H' ∧
      st'.cells.length = st.cells.length := by
  obtain ⟨H', st', φ', hdrop, hdec, hsim', hb', hlen, _, _⟩ :=
    simHeap_dropAll H vs hsim hb hvs hfuel
  obtain ⟨H'', hdrop'', _, hok'⟩ := dropAll_heapOk H vs hb hok
  rw [hdrop] at hdrop''
  cases hdrop''
  exact ⟨H', st', φ', hdrop, hdec, hsim', hb', hok', hlen⟩

/-- Scalar RC-dec elision: dropping an immediate physical value `.imm w` (`.erased`, `.lit _`,
`.ctor0 _`) is an exact no-op for both logical `dropAll` and physical `rcDecList`, leaving `H`,
`st`, `φ`, and `Balance` unchanged. -/
theorem simHeap_dropAll_imm {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {v w : RVal}
    (hsim : SimHeap H st φ) (hv : ValRel φ v (.imm w)) :
    dropAll H [v] = some H ∧
    (∀ fuel, st.rcDecList (fuel + 1) [.imm w] = some st) ∧
    SimHeap H st φ ∧
    (∀ ext rest, Balance H ext (v :: rest) → Balance H ext rest) := by
  have himm : v.isImm = true := hv.isImm_of_imm
  refine ⟨dropAll_imms H [v] (by simp [himm]), fun _ => by simp [PhysState.rcDecList],
    hsim, fun ext rest hb k => ?_⟩
  have hk := hb k
  cases v <;> simp [RVal.isImm] at himm <;> simpa [refsIn] using hk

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
    {φ : Nat → Option Nat} {ext : Nat → Nat}
    {x : IxCC.Fir.Var} {l a mask fuel : Nat} {ctor : IxCC.Fir.CtorInfo} {uniq : Bool}
    {sv : RVal} {rest : List RVal}
    (hsim : SimHeap H st φ)
    (hx : ρ.get? x = some (.loc l))
    (hφl : φ l = some a)
    (hb : Balance H ext (.loc l :: rest))
    (hfuel : mass H + totalFields H + ctor.arity ≤ fuel)
    (heval : evalResetMask ρ H x ctor mask uniq = .ok (sv, H')) :
    ∃ slot st' φ',
      st.resetCell fuel a ctor mask uniq = some (slot, st') ∧
      SimHeap H' st' φ' ∧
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
        obtain ⟨H₁, hreuse, hsim₁, hlen₁⟩ :=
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
        obtain ⟨H₂, st₂, φ₂, hdrop, hdec, hsim₂, hb₂ext, hlen₂, hsub₂, _⟩ :=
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
        refine ⟨some a, st₂, φ₂, ?_, hsim₂, hvalSlot, hlen₂.trans hlen₁, ?_, ?_⟩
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
          obtain ⟨rc₁', hc₁, hincDec⟩ := incList_setCell_dec_comm_fwd hc hincL
          let st₁ : PhysState := ⟨st.cells.set a (.live (rc + 1) pb)⟩
          have hsim₁ : SimHeap (setCell H l (.live (rc + 1) .dyn b)) st₁ φ :=
            simHeap_set_rc hsim hc hφl hcellA hbody
          obtain ⟨st₂, hpinc, hsim₂, hlen₂⟩ := simHeap_incList hsim₁ hforLive hincDec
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
          refine ⟨none, st₂, φ, ?_, hsim₂, trivial, by simpa [st₁] using hlen₂,
            (fun _ h => by cases h), ?_⟩
          · simp only [PhysState.resetCell, hcellA, beq_iff_eq, hne0, hne1, huniq, ite_false,
              bind, Option.bind]
            change (st₁.rcIncList pLiveFields).bind (fun st₂ => some (none, st₂)) = some (none, st₂)
            rw [hpinc]; rfl
          · intro rc₀ b₀ hc₀
            rw [hc] at hc₀
            simp only [Option.some.injEq, Cell.live.injEq] at hc₀
            obtain ⟨_, _, rfl⟩ := hc₀
            exact ⟨hb₂, fun _ _ hu _ => hu⟩

/-- Backward counterpart of `simHeap_reset`: whenever `PhysState.resetCell` succeeds on a valid
mapped cell `a` (for a non-fieldless constructor), `Own.Plain.evalResetMask` also succeeds and
the resulting heaps satisfy `SimHeap`, `SlotRel`, and zero RAM growth. -/
theorem simHeap_reset_backward {ρ : Env} {H : Heap false} {st st' : PhysState}
    {φ : Nat → Option Nat} {ext : Nat → Nat}
    {x : IxCC.Fir.Var} {l a mask fuel : Nat} {ctor : IxCC.Fir.CtorInfo} {uniq : Bool}
    {slot : Option Nat} {rest : List RVal}
    (hsim : SimHeap H st φ)
    (hx : ρ.get? x = some (.loc l))
    (hφl : φ l = some a)
    (hfls : ctor.fieldless = false)
    (hb : Balance H ext (.loc l :: rest))
    (hfuel : mass H + totalFields H + ctor.arity ≤ fuel)
    (hphys : st.resetCell fuel a ctor mask uniq = some (slot, st')) :
    ∃ sv H' φ',
      evalResetMask ρ H x ctor mask uniq = .ok (sv, H') ∧
      SimHeap H' st' φ' ∧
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
      obtain ⟨slot', st'', φ', hphys', hsim', hslot', hlen', _, _⟩ :=
        simHeap_reset hsim hx hφl hb hfuel heval
      rw [hphys] at hphys'
      simp only [Option.some.injEq, Prod.mk.injEq] at hphys'
      obtain ⟨rfl, rfl⟩ := hphys'
      exact ⟨.loc H.size, H₂, φ', heval, hsim', hslot', hlen'⟩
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
        obtain ⟨slot', st'', φ', hphys', hsim', hslot', hlen', _, _⟩ :=
          simHeap_reset hsim hx hφl hb hfuel heval
        rw [hphys] at hphys'
        simp only [Option.some.injEq, Prod.mk.injEq] at hphys'
        obtain ⟨rfl, rfl⟩ := hphys'
        exact ⟨.erased, setCell H₁ l (.live (rc₁' + 1) .dyn b), φ', heval, hsim', hslot', hlen'⟩

/-- Exact simulation of `Own.Plain.evalReuseVal` by `PhysState.reuseSlot`:
- `slot = some a`: reuses `a` in place when `a` is in the same size class as `ctor` (ZERO RAM
  growth), or leaks `a` and allocates `ctor` fresh via `allocCell` when size classes differ
  (unconditionally for both `uniq = true` and `uniq = false`);
- `slot = none` (`!uniq`): allocates fresh via `allocCell`. -/
theorem simHeap_reuseSlot {ρ : Env} {H H' : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ext : Nat → Nat}
    {sv r : RVal} {slot : Option Nat} {ctor : IxCC.Fir.CtorInfo}
    {args : List IxCC.Fir.Arg} {vs rest : List RVal} {pvs : List PhysVal} {uniq : Bool}
    (hsim : SimHeap H st φ)
    (hslot : SlotRel φ sv slot)
    (hargs : IxCC.Own.evalArgs ρ args = some vs)
    (hvs : List.Forall₂ (ValRel φ) vs pvs)
    (hb : Balance H ext (sv :: (vs ++ rest)))
    (huniqSlot : ∀ l, sv = .loc l → ∃ b, H.cell? l = some (.live 1 .dyn b))
    (heval : evalReuseVal ρ H sv ctor args uniq = .ok (r, H')) :
    ∃ a st' φ',
      st.reuseSlot slot { ctor, fields := pvs } uniq = some (a, st') ∧
      SimHeap H' st' φ' ∧
      ValRel φ' r (.ptr a) ∧
      (∀ u pu, ValRel φ u pu → (∀ l, sv = .loc l → u ≠ .loc l) → ValRel φ' u pu) ∧
      ((∃ a₀, slot = some a₀ ∧ st.cellSizeClass a₀ = some (sizeClassOfCtor ctor)) →
        st'.cells.length = st.cells.length) := by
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
        obtain ⟨pbOld, _, hcellOld, _⟩ := hsim.live_at hc hφl
        obtain ⟨_, hrefsRest, _, _, _, _, _⟩ := reuse_exclusive hc hb
        have hnoL : RVal.loc l ∉ vs := by
          rw [refsIn_append] at hrefsRest
          exact refsIn_eq_zero (by omega)
        by_cases hcls : sizeClassOfBody pbOld = sizeClassOfCtor ctor
        · -- Same size class: FBIP in-place reuse at `a`!
          obtain ⟨H₁, hreuse, hsim₁, hlen₁⟩ :=
            simHeap_reuseInPlace_of_old hsim hc hb hφl
              (b' := { ctor, fields := vs }) (pb' := { ctor, fields := pvs }) ⟨rfl, hvs⟩ hnoL
          simp only [hreuse, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.ok.injEq,
            Prod.mk.injEq] at heval
          obtain ⟨rfl, rfl⟩ := heval
          have hbeq : (sizeClassOfBody pbOld == sizeClassOfBody { ctor, fields := pvs }) = true :=
            beq_iff_eq.mpr hcls
          refine ⟨a, st.reuseInPlace a { ctor, fields := pvs },
            Function.update (Function.update φ l none) H.size (some a),
            ?_, hsim₁, by simp only [ValRel, Function.update_self], ?_, fun _ => hlen₁⟩
          · simp [PhysState.reuseSlot, hcellOld, PhysCell.sizeClass, hbeq]
          · intro u pu hu hne
            have huNeL : u ≠ .loc l := hne l rfl
            have huNeS : u ≠ .loc H.size := hsim.valRel_ne_fresh hu
            refine hu.of_agree fun k hk => ?_
            have hks : k ≠ H.size := fun h => huNeS (by rw [hk, h])
            have hkl : k ≠ l := fun h => huNeL (by rw [hk, h])
            rw [Function.update_of_ne hks, Function.update_of_ne hkl]
        · -- Cross-class fallback: leak `a` and allocate `ctor` fresh!
          have halloc := simHeap_reuseAlloc_of_old hsim hc hb
            (b' := { ctor, fields := vs }) (pb' := { ctor, fields := pvs }) ⟨rfl, hvs⟩ hnoL
          rcases hcall : st.allocCell { ctor, fields := pvs } with ⟨aNew, st₂⟩
          simp only [hcall] at halloc
          obtain ⟨H₁, hreuse, hsim₂, hvalLoc, hvalExt, _⟩ := halloc
          simp only [hreuse, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.ok.injEq,
            Prod.mk.injEq] at heval
          obtain ⟨rfl, rfl⟩ := heval
          have hbeqF : (sizeClassOfBody pbOld == sizeClassOfBody { ctor, fields := pvs }) = false :=
            beq_eq_false_iff_ne.mpr hcls
          refine ⟨aNew, st₂, Function.update (Function.update φ l none) H.size (some aNew),
            ?_, hsim₂, hvalLoc, fun u pu hu hne => hvalExt u pu hu (hne l rfl), ?_⟩
          · simp only [PhysState.reuseSlot, hcellOld, PhysCell.sizeClass, hbeqF,
              Bool.false_eq_true, ite_false]
            exact congrArg some hcall
          · rintro ⟨a₀, ha₀, hsc₀⟩
            cases ha₀
            simp only [PhysState.cellSizeClass, hcellOld, Option.map_some, PhysCell.sizeClass,
              Option.some.injEq] at hsc₀
            exact absurd hsc₀ hcls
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
          obtain ⟨hsim', hval', hvalExt, _⟩ := halloc
          refine ⟨a, st', Function.update φ H.size (some a),
            by simp [PhysState.reuseSlot, huniq, hcall], hsim', hval',
            (fun u pu hu _ => hvalExt u pu hu), ?_⟩
          rintro ⟨_, hnone, _⟩; cases hnone
    | lit _ | ctor0 _ => simp at heval
  · simp [hcond] at heval

/-- Backward counterpart of `simHeap_reuseSlot`. -/
theorem simHeap_reuseSlot_backward {ρ : Env} {H : Heap false} {st st' : PhysState}
    {φ : Nat → Option Nat} {ext : Nat → Nat}
    {sv : RVal} {slot : Option Nat} {ctor : IxCC.Fir.CtorInfo}
    {args : List IxCC.Fir.Arg} {vs rest : List RVal} {pvs : List PhysVal} {uniq : Bool} {a : Nat}
    (hsim : SimHeap H st φ)
    (hslot : SlotRel φ sv slot)
    (hargs : IxCC.Own.evalArgs ρ args = some vs)
    (hfls : ctor.fieldless = false)
    (hlen : vs.length = ctor.arity)
    (hvs : List.Forall₂ (ValRel φ) vs pvs)
    (hb : Balance H ext (sv :: (vs ++ rest)))
    (huniqSlot : ∀ l, sv = .loc l → ∃ b, H.cell? l = some (.live 1 .dyn b))
    (hphys : st.reuseSlot slot { ctor, fields := pvs } uniq = some (a, st')) :
    ∃ r H' φ',
      evalReuseVal ρ H sv ctor args uniq = .ok (r, H') ∧
      SimHeap H' st' φ' ∧
      ValRel φ' r (.ptr a) ∧
      (∀ u pu, ValRel φ u pu → (∀ l, sv = .loc l → u ≠ .loc l) → ValRel φ' u pu) ∧
      ((∃ a₀, slot = some a₀ ∧ st.cellSizeClass a₀ = some (sizeClassOfCtor ctor)) →
        st'.cells.length = st.cells.length) := by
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
      obtain ⟨a', st'', φ', hphys', hsim', hval', hsurv', hlen'⟩ :=
        simHeap_reuseSlot hsim hslot hargs hvs hb huniqSlot heval
      rw [hphys] at hphys'
      simp only [Option.some.injEq, Prod.mk.injEq] at hphys'
      obtain ⟨rfl, rfl⟩ := hphys'
      exact ⟨.loc H.size, reusedHeap H l { ctor, fields := vs }, φ',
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
        obtain ⟨a', st'', φ', hphys', hsim', hval', hsurv', hlen'⟩ :=
          simHeap_reuseSlot hsim hslot hargs hvs hb huniqSlot heval
        rw [hphys] at hphys'
        simp only [Option.some.injEq, Prod.mk.injEq] at hphys'
        obtain ⟨rfl, rfl⟩ := hphys'
        exact ⟨_, _, φ', heval, hsim', hval', hsurv', hlen'⟩
  | lit _ | ctor0 _ => cases slot <;> simp [SlotRel] at hslot

/-- Exact simulation of `Own.Plain.evalDropVal` by `PhysState.dropSlot` on a reset slot
(either `.erased` ↔ `none`, or a unique shell cell `.loc l` ↔ `some a` whose fields are all
immediates; `dropSlot` is a total no-op that leaks the unused slot cleanly outside `φ`). -/
theorem simHeap_dropSlot {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ext : Nat → Nat}
    {sv : RVal} {slot : Option Nat} {rest : List RVal}
    (hsim : SimHeap H st φ)
    (hslot : SlotRel φ sv slot)
    (hb : Balance H ext (sv :: rest))
    (hshell : ∀ l, sv = .loc l →
      ∃ b, H.cell? l = some (.live 1 .dyn b) ∧ ∀ u ∈ b.fields, u.isImm = true) :
    ∃ H' φ',
      evalDropVal H sv = .ok H' ∧
      SimHeap H' (st.dropSlot slot) φ' ∧
      Balance H' ext rest ∧
      (st.dropSlot slot).cells.length = st.cells.length ∧
      (∀ k a, φ' k = some a → φ k = some a) := by
  cases sv with
  | loc l =>
    cases slot with
    | none => simp [SlotRel] at hslot
    | some a =>
      obtain ⟨b, hc, himms⟩ := hshell l rfl
      have hdrop : dropAll H [.loc l] = some (setCell H l .dead) := by
        rw [dropAll_cons_step (releaseOne_final hc []), List.append_nil]
        exact dropAll_imms (setCell H l .dead) b.fields himms
      obtain ⟨_, _, hedge⟩ := uniqueOf_exclusive hb (uniqueOf_loc.mpr ⟨b, hc⟩)
      have hsim' : SimHeap (setCell H l .dead) st (Function.update φ l none) :=
        simHeap_unmap_dead hsim hc hedge
      have hbFree : Balance (setCell H l .dead) ext (b.fields ++ rest) := balance_free hc hb
      have hb' : Balance (setCell H l .dead) ext rest := by
        intro k
        have h := hbFree k
        rw [refsIn_append, refsIn_imms k himms, Nat.zero_add] at h
        exact h
      refine ⟨setCell H l .dead, Function.update φ l none,
        by simp [evalDropVal, hdrop, IxCC.Sem.Result.ofOption],
        hsim', hb', rfl, ?_⟩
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
      refine ⟨H, φ, by simp [evalDropVal, hdrop, IxCC.Sem.Result.ofOption],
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
  allocates a fresh unique copy via `allocCell`. -/
theorem simHeap_ensureUnique {ρ : Env} {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ext : Nat → Nat}
    {src : IxCC.Fir.Var} {v : RVal} {pv : PhysVal} {rest : List RVal}
    (hsim : SimHeap H st φ)
    (hsrc : ρ.get? src = some v)
    (hv : ValRel φ v pv)
    (hb : Balance H ext (v :: rest)) :
    ∃ r H' pv' st' φ',
      evalEnsureUnique ρ H src = .ok (r, H') ∧
      st.ensureUnique pv = some (pv', st') ∧
      SimHeap H' st' φ' ∧
      ValRel φ' r pv' ∧
      Balance H' ext (r :: rest) ∧
      (∀ u pu, ValRel φ u pu → ValRel φ' u pu) ∧
      st'.cells.length ≤ st.cells.length + 1 ∧
      ((∀ l rc b, v = .loc l → H.cell? l = some (.live rc .dyn b) → rc = 1) →
        r = v ∧ H' = H ∧ pv' = pv ∧ st' = st ∧ φ' = φ) := by
  cases v with
  | lit _ | ctor0 _ | erased =>
    have hpv : pv = .imm _ := hv.imm_eq rfl
    subst hpv
    refine ⟨_, H, .imm _, st, φ, by simp [evalEnsureUnique, hsrc], rfl,
      hsim, hv, hb, fun _ _ h => h, Nat.le_succ _,
      fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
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
        refine ⟨.loc l, H, .ptr a, st, φ,
          by simp [evalEnsureUnique, hsrc, hc],
          by simp [PhysState.ensureUnique, hcellA],
          hsim, hv, hb, fun _ _ h => h, Nat.le_succ _,
          fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
      | succ rc =>
        -- Shared (rc + 2): write `rc + 1` in place, incList fields, then allocate fresh unique copy
        have hdup : ∀ u ∈ b.fields, CanDup H u := fun u hu => canDup_field hb hc hu
        obtain ⟨H₁, hincL, hb₁⟩ := incList_balance hb hdup
        obtain ⟨rc₁', hc₁, hincDec⟩ := incList_setCell_dec_comm_fwd hc hincL
        let st₁ : PhysState := ⟨st.cells.set a (.live (rc + 1) pb)⟩
        have hsim₁ : SimHeap (setCell H l (.live (rc + 1) .dyn b)) st₁ φ :=
          simHeap_set_rc hsim hc hφl hcellA hbody
        obtain ⟨st₂, hpinc, hsim₂, hlen₂⟩ := simHeap_incList hsim₁ hbody.2 hincDec
        let H₁' := setCell H₁ l (.live (rc₁' + 1) .dyn b)
        -- Step 3: allocate fresh unique copy
        have halloc := simHeap_alloc hsim₂ hbody
        rcases hcall : st₂.allocCell pb with ⟨aNew, st₃⟩
        simp only [hcall] at halloc
        obtain ⟨hsim₃, hvalNew, hvalExt, hlen₃⟩ := halloc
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
        have heval : evalEnsureUnique ρ H src = .ok ((H₁.alloc .rc b).1, (H₁'.alloc .rc b).2) := by
          simp [evalEnsureUnique, hsrc, hc, evalClone, hincL, hdropAlloc,
            IxCC.Sem.Result.ofOption]
        have hphys : st.ensureUnique (.ptr a) = some (.ptr aNew, st₃) := by
          simp only [PhysState.ensureUnique, hcellA, beq_iff_eq, hne0, hne1, ite_false,
            bind, Option.bind]
          change (st₁.rcIncList pb.fields).bind
            (fun st₂ => let (aNew, st₃) := st₂.allocCell pb; some (PhysVal.ptr aNew, st₃)) =
            some (PhysVal.ptr aNew, st₃)
          rw [hpinc]
          simp only [Option.bind_some, hcall]
        refine ⟨(H₁.alloc .rc b).1, (H₁'.alloc .rc b).2, .ptr aNew, st₃,
          Function.update φ H₁'.size (some aNew),
          heval, hphys, hsim₃, hrEq ▸ hvalNew, hbFinal, hvalExt, ?_, ?_⟩
        · simp only [hlen₃, hlen₂, st₁, List.length_set]; exact Nat.le_refl _
        · intro huniq
          have := huniq l (rc + 2) b rfl hc
          omega

/-- Scalar `ensureUnique` elision: on any immediate physical value `.imm w` (`.erased`, `.lit _`,
`.ctor0 _`), both logical `evalEnsureUnique` and physical `ensureUnique` are exact no-ops
returning `(v, H)` and `(.imm w, st)` with identical `φ` (no `Balance` premise needed). -/
theorem simHeap_ensureUnique_imm {ρ : Env} {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {src : IxCC.Fir.Var} {v w : RVal}
    (hsim : SimHeap H st φ)
    (hsrc : ρ.get? src = some v)
    (hv : ValRel φ v (.imm w)) :
    evalEnsureUnique ρ H src = .ok (v, H) ∧
    st.ensureUnique (.imm w) = some (.imm w, st) ∧
    SimHeap H st φ ∧
    ValRel φ v (.imm w) := by
  cases v with
  | loc l => simp [ValRel] at hv
  | lit _ | ctor0 _ | erased =>
    exact ⟨by simp [evalEnsureUnique, hsrc], rfl, hsim, hv⟩

/-! ## 9. Readback & Field Projection (`simHeap_ctor_eq`, `simHeap_readback_field_eq`) -/

/-- Reading a live cell at its mapped physical address returns the exact constructor descriptor
and field count. -/
theorem simHeap_ctor_eq {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {l rc a : Nat} {b : Body}
    (hsim : SimHeap H st φ)
    (hc : H.cell? l = some (.live rc .dyn b))
    (hφl : φ l = some a) :
    ∃ pb, st.cells[a]? = some (.live rc pb) ∧
      pb.ctor = b.ctor ∧ pb.fields.length = b.fields.length := by
  obtain ⟨pb, _, hcell, hctor, hfields⟩ := hsim.live_at hc hφl
  exact ⟨pb, hcell, hctor, hfields.length_eq.symm⟩

/-- Projecting field `i` of a live cell from `st.cells[a]` yields a physical value `pv`
satisfying `ValRel φ v pv`. -/
theorem simHeap_readback_field_eq {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {l rc a i : Nat} {b : Body} {v : RVal}
    (hsim : SimHeap H st φ)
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
    {φ : Nat → Option Nat} {bound l rc : Nat} {b : Body}
    (hsim : SimHeap H st φ)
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

/-! ## 11. Dynamic Array Operations, Physical Value Model & Cancellation Laws -/

/-- Physical array cell body for elements `us`: `Fir.arrInfo us.length` with fields `us`. -/
def physArrBody (us : List PhysVal) : PhysBody :=
  { ctor := IxCC.Fir.arrInfo us.length, fields := us }

@[simp] theorem sizeClassOfBody_physArrBody (us : List PhysVal) :
    sizeClassOfBody (physArrBody us) = .arr := by
  simp [sizeClassOfBody, sizeClassOfCtor, physArrBody, IxCC.Fir.arrInfo]

theorem bodyRel_arrBody {φ : Nat → Option Nat} {vs : List RVal} {us : List PhysVal}
    (h : List.Forall₂ (ValRel φ) vs us) : BodyRel φ (arrBody vs) (physArrBody us) :=
  ⟨by simp [arrBody, physArrBody, h.length_eq], h⟩

/-- Physical in-place array update (Perceus O(1) reuse when `rc == 1`): overwrites cell `a`
with `physArrBody us` in place (zero allocations) and recursively decrements `removed`. -/
def PhysState.placeInPlace (fuel : Nat) (st : PhysState) (us : List PhysVal) (a : Nat)
    (removed : List PhysVal) : Option (PhysVal × PhysState) := do
  let st₁ := st.reuseInPlace a (physArrBody us)
  let st₂ ← st₁.rcDecList fuel removed
  some (.ptr a, st₂)

/-- Physical copy-based array placement: retains every element of `us`, allocates a fresh cell
via `allocCell`, and releases `consumed`. -/
def PhysState.placeCopy (fuel : Nat) (st : PhysState) (us : List PhysVal)
    (consumed : List PhysVal) : Option (PhysVal × PhysState) := do
  let st₁ ← st.rcIncList us
  let (a, st₂) := st₁.allocCell (physArrBody us)
  let st₃ ← st₂.rcDecList fuel consumed
  some (.ptr a, st₃)

/-- Physical empty array placement: releases `consumed` and returns the immediate empty array
`.imm (.ctor0 (IxCC.Fir.arrInfo 0))`. -/
def PhysState.placeEmpty (fuel : Nat) (st : PhysState) (consumed : List PhysVal) :
    Option (PhysVal × PhysState) := do
  let st₁ ← st.rcDecList fuel consumed
  some (.imm (.ctor0 (IxCC.Fir.arrInfo 0)), st₁)

/-- Walk `xs` (passed in reverse by `PhysState.allocList`), incrementing each element by 1 and
allocating a fresh `consC` cell `[x, acc]`. Mirrors `Own.Plain.allocListStep` 1-for-1. -/
def PhysState.allocListStep (consC : IxCC.Fir.CtorInfo) (st : PhysState) (acc : PhysVal) :
    List PhysVal → Option (PhysVal × PhysState)
  | [] => some (acc, st)
  | x :: xs => do
    let st₁ ← st.rcInc x 1
    let (a, st₂) := st₁.allocCell { ctor := consC, fields := [x, acc] }
    st₂.allocListStep consC (.ptr a) xs

/-- Allocate a fresh boxed linked list representing `xs` in `st`, mirroring `Own.Plain.allocList`. -/
def PhysState.allocList (nilC consC : IxCC.Fir.CtorInfo) (st : PhysState)
    (xs : List PhysVal) : Option (PhysVal × PhysState) :=
  st.allocListStep consC (.imm (.ctor0 nilC)) xs.reverse

/-- Read a physical value as an array's elements: a live cell under `.arr` or the fieldless
empty array `.imm (.ctor0 c)` with `c.key = .arr`. -/
def PhysVal.asArr (st : PhysState) : PhysVal → Option (List PhysVal)
  | .ptr a =>
    match st.cells[a]? with
    | some (.live _ pb) => if pb.ctor.key = .arr then some pb.fields else none
    | _ => none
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
    | _ => none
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

/-- The physical body of a unique (`rc = 1`) live cell at address `a`. -/
def PhysState.uniqueBody (st : PhysState) (a : Nat) : Option PhysBody :=
  match st.cells[a]? with
  | some (.live 1 pb) => some pb
  | _ => none

/-- Physical in-place eligibility for `set`, `push`, and `pop` on a unique (`rc = 1`) cell,
mirroring `Own.Plain.inPlace`. -/
def PhysState.inPlace (st : PhysState) :
    IxCC.Src.ArrOp → List PhysVal → Option (Nat × List PhysVal)
  | .set, [.ptr a, .imm (.lit (.nat i)), _] =>
    match st.uniqueBody a with
    | some pb =>
      match pb.fields[i]? with
      | some old => some (a, [old])
      | none => none
    | none => none
  | .push, [.ptr a, _] =>
    match st.uniqueBody a with
    | some _ => some (a, [])
    | none => none
  | .pop, [.ptr a] =>
    match st.uniqueBody a with
    | some pb =>
      match pb.fields.getLast? with
      | some last => some (a, [last])
      | none => none
    | none => none
  | _, _ => none

/-- Physical consumed argument values left-to-right, mirroring `Own.Plain.consumedVals`. -/
def physConsumedVals : List ArgUse → List PhysVal → List PhysVal
  | .consume :: us, v :: vs => v :: physConsumedVals us vs
  | _ :: us, _ :: vs => physConsumedVals us vs
  | _, _ => []

/-- Extract physical values from a list of pending physical values, mirroring `Own.Plain.pvals`. -/
def physPvals : List PhysPVal → Option (List PhysVal)
  | [] => some []
  | .val v :: ps => (physPvals ps).map (v :: ·)
  | .arr _ :: _ => none
  | .list _ :: _ => none

/-- Physical array placement mirroring `Own.Plain.placeArr`. -/
def PhysState.placeArr (fuel : Nat) (st : PhysState) (op : IxCC.Src.ArrOp)
    (pvs us : List PhysVal) : Option (PhysVal × PhysState) :=
  match us with
  | [] => st.placeEmpty fuel (physConsumedVals (arrSig op).args pvs)
  | _ :: _ =>
    match st.inPlace op pvs with
    | some (a, removed) => st.placeInPlace fuel us a removed
    | none => st.placeCopy fuel us (physConsumedVals (arrSig op).args pvs)

/-- Full physical evaluation of an array primitive, mirroring `Own.Plain.evalArr (nc := false)`. -/
def PhysState.evalArr (fuel : Nat) (st : PhysState) (op : IxCC.Src.ArrOp)
    (pvs : List PhysVal)
    (lc : Option (IxCC.Fir.CtorInfo × IxCC.Fir.CtorInfo) := none) :
    Option (PhysVal × PhysState) :=
  match op.eval (physPModel st lc) (pvs.map .val) with
  | .ok (.val u) => do
    let st₁ ← st.rcDecList fuel (physConsumedVals (arrSig op).args pvs)
    some (u, st₁)
  | .ok (.arr ps) =>
    match physPvals ps with
    | some us => st.placeArr fuel op pvs us
    | none => none
  | .ok (.list ps) =>
    match lc, physPvals ps with
    | some (nilC, consC), some us => do
      let (r, st₁) ← st.allocList nilC consC us
      let st₂ ← st₁.rcDecList fuel (physConsumedVals (arrSig op).args pvs)
      some (r, st₂)
    | _, _ => none
  | _ => none

/-! ### Length & Monotonicity Lemmas for Array Operations -/

theorem PhysState.placeInPlace_length {fuel : Nat} {st st' : PhysState}
    {us : List PhysVal} {a : Nat} {removed : List PhysVal} {v : PhysVal}
    (h : st.placeInPlace fuel us a removed = some (v, st')) :
    st'.cells.length = st.cells.length := by
  simp only [PhysState.placeInPlace, bind, Option.bind] at h
  cases hd : (st.reuseInPlace a (physArrBody us)).rcDecList fuel removed with
  | none => simp [hd] at h
  | some st₂ =>
    rw [hd] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    simpa using PhysState.rcDecList_length hd

theorem PhysState.placeCopy_length {fuel : Nat} {st st' : PhysState}
    {us consumed : List PhysVal} {v : PhysVal}
    (h : st.placeCopy fuel us consumed = some (v, st')) :
    st'.cells.length = st.cells.length + 1 := by
  simp only [PhysState.placeCopy, bind, Option.bind] at h
  cases hi : st.rcIncList us with
  | none => simp [hi] at h
  | some st₁ =>
    rw [hi] at h
    simp only [PhysState.allocCell] at h
    cases hd : (PhysState.mk (st₁.cells ++ [.live 1 (physArrBody us)])).rcDecList fuel consumed with
    | none => simp [hd] at h
    | some st₃ =>
      rw [hd] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      have hlen₃ := PhysState.rcDecList_length hd
      have hlen₁ := PhysState.rcIncList_length hi
      simp only [List.length_append, List.length_singleton, hlen₁] at hlen₃
      exact hlen₃

theorem PhysState.placeEmpty_length {fuel : Nat} {st st' : PhysState}
    {consumed : List PhysVal} {v : PhysVal}
    (h : st.placeEmpty fuel consumed = some (v, st')) :
    st'.cells.length = st.cells.length := by
  simp only [PhysState.placeEmpty, bind, Option.bind] at h
  cases hd : st.rcDecList fuel consumed with
  | none => simp [hd] at h
  | some st₁ =>
    rw [hd] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact PhysState.rcDecList_length hd

theorem PhysState.allocListStep_length {consC : IxCC.Fir.CtorInfo} :
    ∀ {st st' : PhysState} {acc r : PhysVal} {xs : List PhysVal},
      st.allocListStep consC acc xs = some (r, st') →
      st'.cells.length = st.cells.length + xs.length
  | _, _, _, _, [], h => by
    simp only [PhysState.allocListStep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h; simp
  | st, st', acc, r, x :: xs, h => by
    simp only [PhysState.allocListStep, bind, Option.bind] at h
    cases hi : st.rcInc x 1 with
    | none => simp [hi] at h
    | some st₁ =>
      rw [hi] at h
      simp only [PhysState.allocCell] at h
      have hlenRest := PhysState.allocListStep_length h
      have hlen₁ := PhysState.rcInc_length hi
      simp only [List.length_append, List.length_cons, List.length_nil, hlen₁] at hlenRest ⊢
      omega

theorem PhysState.allocList_length {nilC consC : IxCC.Fir.CtorInfo}
    {st st' : PhysState} {r : PhysVal} {xs : List PhysVal}
    (h : st.allocList nilC consC xs = some (r, st')) :
    st'.cells.length = st.cells.length + xs.length := by
  simpa using PhysState.allocListStep_length h

theorem PhysState.evalArr_length_le {fuel : Nat} {st st' : PhysState}
    {op : IxCC.Src.ArrOp} {pvs : List PhysVal}
    {lc : Option (IxCC.Fir.CtorInfo × IxCC.Fir.CtorInfo)} {prv : PhysVal}
    (h : st.evalArr fuel op pvs lc = some (prv, st')) :
    st.cells.length ≤ st'.cells.length := by
  unfold PhysState.evalArr at h
  cases he : op.eval (physPModel st lc) (pvs.map .val) with
  | timeout | resource _ | trap | stuck => simp [he] at h
  | ok pp =>
    simp only [he] at h
    cases pp with
    | val u =>
      simp only [bind, Option.bind] at h
      cases hd : st.rcDecList fuel (physConsumedVals (arrSig op).args pvs) with
      | none => simp [hd] at h
      | some st₁ =>
        rw [hd] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        rw [PhysState.rcDecList_length hd]
    | arr ps =>
      cases hp : physPvals ps with
      | none => simp [hp] at h
      | some us =>
        simp only [hp] at h
        cases us with
        | nil =>
          simp only [PhysState.placeArr] at h
          rw [PhysState.placeEmpty_length h]
        | cons u us' =>
          simp only [PhysState.placeArr] at h
          cases hin : st.inPlace op pvs with
          | some pr =>
            simp only [hin] at h
            rw [PhysState.placeInPlace_length h]
          | none =>
            simp only [hin] at h
            rw [PhysState.placeCopy_length h]
            exact Nat.le_succ _
    | list ps =>
      cases lc with
      | none => simp at h
      | some nc =>
        obtain ⟨nilC, consC⟩ := nc
        cases hp : physPvals ps with
        | none => simp [hp] at h
        | some us =>
          simp only [hp, bind, Option.bind] at h
          cases ha : st.allocList nilC consC us with
          | none => simp [ha] at h
          | some pr =>
            rw [ha] at h
            dsimp only at h
            cases hd : pr.2.rcDecList fuel (physConsumedVals (arrSig op).args pvs) with
            | none => simp [hd] at h
            | some st₂ =>
              rw [hd] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨_, rfl⟩ := h
              rw [PhysState.rcDecList_length hd, PhysState.allocList_length ha]
              exact Nat.le_add_right _ _

/-! ### Algebraic & Cancellation Laws for `inc`, `alloc`, `dropAll`, and `placeCopy` -/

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
  have hr : (H₁.alloc .rc b).1 = (H.alloc .rc b).1 := by
    simp only [Heap.alloc]; congr 1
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
          subst hinc
          simp [IxCC.Own.Rc.inc, changeCount, hca]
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

/-- **Exact `inc` / `dropAll` cancellation on `Own.Heap`**:
incrementing `v` by 1 and immediately releasing `[v]` restores the exact original heap `H`. -/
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

/-- **Copy-on-write shared-cell cancellation**:
when cell `l` is shared (`rc ≥ 2`), incrementing `v` by 1 and then dropping `[.loc l, v]`
produces the exact same heap as dropping `[.loc l]` directly (even if `v = .loc l`!). -/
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
              subst hinc
              simp [IxCC.Own.Rc.inc, changeCount, hck']
            | dyn =>
              by_cases hz : rck = 0
              · simp [IxCC.Own.Rc.inc, changeCount, hck, hz] at hinc
              · rw [inc_dyn hck (by omega) 1, Option.some.injEq] at hinc
                subst hinc
                rw [inc_dyn hck' (by omega) 1, setCell_setCell_comm H (Ne.symm hkl)]
    exact inc_dropAll_cancel hincDec

/-- **Replicate raw cancellation**: for `n ≥ 1`, incrementing `v` by `n - 1` produces the exact
same heap as `incList H (List.replicate n v)` followed by `dropAll [v]`. -/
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

/-- **Replicate placement optimization (`rcInc_replicate_equiv`)**:
for `n ≥ 1` with `v` consumed, a single `Rc.inc H v (n - 1)` followed by `alloc` produces the
EXACT same result and heap as `Own.Plain.placeCopy H .replicate [.lit (.nat n), v] (List.replicate n v)`. -/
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

/-- `replicate 1 v` optimization: zero increments and zero decrements, just allocate `[v]`. -/
theorem rcInc_replicate_one_equiv {H : Heap false} {v : RVal} (hdup : CanDup H v) :
    placeCopy H .replicate [.lit (.nat 1), v] [v] = .ok (H.alloc .rc (arrBody [v])) :=
  rcInc_replicate_equiv (n := 1) (Nat.le_refl 1) (inc_zero_of_canDup hdup)

/-- **Copy-on-write `set` cancellation (`rc > 1`)**:
incrementing only the other elements (`j ≠ idx`), allocating the new array, and dropping `[.loc l]`
produces the exact same result and heap as `Own.Plain.placeCopy H .set [.loc l, .lit (.nat idx), v]`. -/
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

/-- Pre-alloc decrement variant of `placeCopy_set_cancel` (when `rc > 1` decrements `l` before
allocating the new array cell). -/
theorem placeCopy_set_cancel_decFirst {H H₁' : Heap false} {l rc idx : Nat} {b : Body} {v : RVal}
    (hc : H.cell? l = some (.live (rc + 2) .dyn b))
    (hidx : idx < b.fields.length)
    (hinc : incList H (b.fields.take idx ++ b.fields.drop (idx + 1)) = some H₁')
    (hdup : CanDup H v) :
    ∃ H₁'',
      dropAll H₁' [.loc l] = some H₁'' ∧
      placeCopy H .set [.loc l, .lit (.nat idx), v] (b.fields.set idx v) =
        .ok (H₁''.alloc .rc (arrBody (b.fields.set idx v))) := by
  obtain ⟨_, hcb, _⟩ := incList_preserves_cell_body hinc
  obtain ⟨rc₁, hrcLe, hc₁⟩ := hcb l (rc + 2) b hc
  obtain ⟨rc₁', rfl⟩ : ∃ r, rc₁ = r + 2 := ⟨rc₁ - 2, by omega⟩
  have hl₁ : l < H₁'.size := (Array.getElem?_eq_some_iff.mp hc₁).1
  obtain ⟨H₃, hdropAlloc, hplace⟩ := placeCopy_set_cancel hc hidx hinc hdup
  have hdrop₁ : dropAll H₁' [.loc l] = some (setCell H₁' l (.live (rc₁' + 1) .dyn b)) := by
    have hstep : releaseOne H₁' (.loc l) [] = some (setCell H₁' l (.live (rc₁' + 1) .dyn b), []) := by
      simp [releaseOne, hc₁]
    rw [dropAll_cons_step hstep, dropAll_nil]
  have hcAlloc : (H₁'.alloc .rc (arrBody (b.fields.set idx v))).2.cell? l =
      some (.live (rc₁' + 2) .dyn b) := by
    simp only [Heap.alloc, Heap.cell?, Array.getElem?_push]
    have hne : l ≠ H₁'.cells.size := Nat.ne_of_lt hl₁
    rw [ite_eq_right hne]; exact hc₁
  have hH₃Eq : H₃ = ((setCell H₁' l (.live (rc₁' + 1) .dyn b)).alloc .rc
      (arrBody (b.fields.set idx v))).2 := by
    have hstep : releaseOne (H₁'.alloc .rc (arrBody (b.fields.set idx v))).2 (.loc l) [] =
        some (setCell (H₁'.alloc .rc (arrBody (b.fields.set idx v))).2 l
          (.live (rc₁' + 1) .dyn b), []) := by
      simp [releaseOne, hcAlloc]
    rw [dropAll_cons_step hstep, dropAll_nil, Option.some.injEq] at hdropAlloc
    rw [← hdropAlloc, setCell_alloc_comm hl₁]
  have hrEq : (H₁'.alloc .rc (arrBody (b.fields.set idx v))).1 =
      ((setCell H₁' l (.live (rc₁' + 1) .dyn b)).alloc .rc (arrBody (b.fields.set idx v))).1 := by
    simp [Heap.alloc, setCell, Array.set!_eq_setIfInBounds]
  refine ⟨setCell H₁' l (.live (rc₁' + 1) .dyn b), hdrop₁, ?_⟩
  rw [hplace, hH₃Eq, hrEq]

/-- **Copy-on-write `push` cancellation (`rc > 1`)**:
incrementing only `b.fields`, allocating `b.fields ++ [v]`, and dropping `[.loc l]` produces the
exact same result and heap as `Own.Plain.placeCopy H .push [.loc l, v] (b.fields ++ [v])`. -/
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
    rw [incList_append, hinc, Option.bind_some, incList_singleton]
    exact hH₁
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

/-- Pre-alloc decrement variant of `placeCopy_push_cancel`. -/
theorem placeCopy_push_cancel_decFirst {H H₁' : Heap false} {l rc : Nat} {b : Body} {v : RVal}
    (hc : H.cell? l = some (.live (rc + 2) .dyn b))
    (hinc : incList H b.fields = some H₁')
    (hdup : CanDup H v) :
    ∃ H₁'',
      dropAll H₁' [.loc l] = some H₁'' ∧
      placeCopy H .push [.loc l, v] (b.fields ++ [v]) =
        .ok (H₁''.alloc .rc (arrBody (b.fields ++ [v]))) := by
  obtain ⟨_, hcb, _⟩ := incList_preserves_cell_body hinc
  obtain ⟨rc₁, hrcLe, hc₁⟩ := hcb l (rc + 2) b hc
  obtain ⟨rc₁', rfl⟩ : ∃ r, rc₁ = r + 2 := ⟨rc₁ - 2, by omega⟩
  have hl₁ : l < H₁'.size := (Array.getElem?_eq_some_iff.mp hc₁).1
  obtain ⟨H₃, hdropAlloc, hplace⟩ := placeCopy_push_cancel hc hinc hdup
  have hdrop₁ : dropAll H₁' [.loc l] = some (setCell H₁' l (.live (rc₁' + 1) .dyn b)) := by
    have hstep : releaseOne H₁' (.loc l) [] = some (setCell H₁' l (.live (rc₁' + 1) .dyn b), []) := by
      simp [releaseOne, hc₁]
    rw [dropAll_cons_step hstep, dropAll_nil]
  have hcAlloc : (H₁'.alloc .rc (arrBody (b.fields ++ [v]))).2.cell? l =
      some (.live (rc₁' + 2) .dyn b) := by
    simp only [Heap.alloc, Heap.cell?, Array.getElem?_push]
    have hne : l ≠ H₁'.cells.size := Nat.ne_of_lt hl₁
    rw [ite_eq_right hne]; exact hc₁
  have hH₃Eq : H₃ = ((setCell H₁' l (.live (rc₁' + 1) .dyn b)).alloc .rc
      (arrBody (b.fields ++ [v]))).2 := by
    have hstep : releaseOne (H₁'.alloc .rc (arrBody (b.fields ++ [v]))).2 (.loc l) [] =
        some (setCell (H₁'.alloc .rc (arrBody (b.fields ++ [v]))).2 l
          (.live (rc₁' + 1) .dyn b), []) := by
      simp [releaseOne, hcAlloc]
    rw [dropAll_cons_step hstep, dropAll_nil, Option.some.injEq] at hdropAlloc
    rw [← hdropAlloc, setCell_alloc_comm hl₁]
  have hrEq : (H₁'.alloc .rc (arrBody (b.fields ++ [v]))).1 =
      ((setCell H₁' l (.live (rc₁' + 1) .dyn b)).alloc .rc (arrBody (b.fields ++ [v]))).1 := by
    simp [Heap.alloc, setCell, Array.set!_eq_setIfInBounds]
  refine ⟨setCell H₁' l (.live (rc₁' + 1) .dyn b), hdrop₁, ?_⟩
  rw [hplace, hH₃Eq, hrEq]

/-- **`push` on an empty array cancellation**: zero increments and zero decrements, just allocate
the 1-element array `[v]`. -/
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

/-- Pre-alloc decrement variant of `placeCopy` for shared `pop` (`rc > 1`). -/
theorem placeCopy_pop_decFirst {H H₁ : Heap false} {l rc : Nat} {b : Body}
    (hc : H.cell? l = some (.live (rc + 2) .dyn b))
    (hinc : incList H b.fields.dropLast = some H₁) :
    ∃ H₁',
      dropAll H₁ [.loc l] = some H₁' ∧
      placeCopy H .pop [.loc l] b.fields.dropLast =
        .ok (H₁'.alloc .rc (arrBody b.fields.dropLast)) := by
  obtain ⟨_, hcb, _⟩ := incList_preserves_cell_body hinc
  obtain ⟨rc₁, hrcLe, hc₁⟩ := hcb l (rc + 2) b hc
  obtain ⟨rc₁', rfl⟩ : ∃ r, rc₁ = r + 2 := ⟨rc₁ - 2, by omega⟩
  have hl₁ : l < H₁.size := (Array.getElem?_eq_some_iff.mp hc₁).1
  have hdrop₁ : dropAll H₁ [.loc l] = some (setCell H₁ l (.live (rc₁' + 1) .dyn b)) := by
    have hstep : releaseOne H₁ (.loc l) [] = some (setCell H₁ l (.live (rc₁' + 1) .dyn b), []) := by
      simp [releaseOne, hc₁]
    rw [dropAll_cons_step hstep, dropAll_nil]
  have hcAlloc : (H₁.alloc .rc (arrBody b.fields.dropLast)).2.cell? l =
      some (.live (rc₁' + 2) .dyn b) := by
    simp only [Heap.alloc, Heap.cell?, Array.getElem?_push]
    have hne : l ≠ H₁.cells.size := Nat.ne_of_lt hl₁
    rw [ite_eq_right hne]; exact hc₁
  have hdropAlloc : dropAll (H₁.alloc .rc (arrBody b.fields.dropLast)).2 [.loc l] =
      some ((setCell H₁ l (.live (rc₁' + 1) .dyn b)).alloc .rc (arrBody b.fields.dropLast)).2 := by
    have hstep : releaseOne (H₁.alloc .rc (arrBody b.fields.dropLast)).2 (.loc l) [] =
        some (setCell (H₁.alloc .rc (arrBody b.fields.dropLast)).2 l
          (.live (rc₁' + 1) .dyn b), []) := by
      simp [releaseOne, hcAlloc]
    rw [dropAll_cons_step hstep, dropAll_nil, setCell_alloc_comm hl₁]
  have hrEq : (H₁.alloc .rc (arrBody b.fields.dropLast)).1 =
      ((setCell H₁ l (.live (rc₁' + 1) .dyn b)).alloc .rc (arrBody b.fields.dropLast)).1 := by
    simp [Heap.alloc, setCell, Array.set!_eq_setIfInBounds]
  refine ⟨setCell H₁ l (.live (rc₁' + 1) .dyn b), hdrop₁, ?_⟩
  unfold placeCopy
  rw [hinc]
  change IxCC.Sem.Result.ofOption
      ((dropAll (H₁.alloc .rc (arrBody b.fields.dropLast)).2 [.loc l]).map
        ((H₁.alloc .rc (arrBody b.fields.dropLast)).1, ·)) = _
  rw [hdropAlloc, hrEq]
  rfl

theorem inc_mass_totalFields {H H' : Heap false} {v : RVal} {n : Nat}
    (hinc : IxCC.Own.Rc.inc H v n = some H') :
    mass H' ≤ mass H + n ∧ totalFields H' = totalFields H := by
  cases v with
  | lit _ | ctor0 _ | erased =>
    simp only [IxCC.Own.Rc.inc, changeCount, Option.some.injEq] at hinc
    subst hinc; exact ⟨by omega, rfl⟩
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
          subst hinc; exact ⟨by omega, rfl⟩
        | dyn =>
          by_cases hz : rc = 0
          · simp [IxCC.Own.Rc.inc, changeCount, hc, hz] at hinc
          · rw [inc_dyn hc (by omega) n, Option.some.injEq] at hinc
            subst hinc
            have hm := mass_set hc (.live (rc + n) .dyn b)
            have hf := totalFields_set hc (.live (rc + n) .dyn b)
            simp only [cellMass, cellFields] at hm hf
            exact ⟨by omega, by omega⟩

theorem incList_mass_totalFields {H H' : Heap false} {xs : List RVal}
    (hinc : incList H xs = some H') :
    mass H' ≤ mass H + xs.length ∧ totalFields H' = totalFields H := by
  induction xs generalizing H with
  | nil =>
    simp only [incList, Option.some.injEq] at hinc; subst hinc
    exact ⟨by simp, rfl⟩
  | cons x xs ih =>
    simp only [incList, bind, Option.bind] at hinc
    cases hi : IxCC.Own.Rc.inc H x 1 with
    | none => simp [hi] at hinc
    | some H₁ =>
      rw [hi] at hinc
      obtain ⟨hm₁, hf₁⟩ := inc_mass_totalFields hi
      obtain ⟨hm₂, hf₂⟩ := ih hinc
      exact ⟨by simp only [List.length_cons]; omega, hf₂.trans hf₁⟩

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

/-! ## 12. Core Backward Helpers & Reachable Address Preservation -/

/-- Any step that preserves `SimHeap`, `ReachablePreserved H H' ext`, and submap stability below
`H.size` preserves the physical addresses of all locations reachable from `ext` in `H`
(directly matching `Backward.AddrPreserved`). -/
theorem reachable_addr_preserved {H H' : Heap false} {st st' : PhysState}
    {φ φ' : Nat → Option Nat} {ext : Nat → Nat} {roots : List RVal}
    (hsim : SimHeap H st φ)
    (hsim' : SimHeap H' st' φ')
    (hbal : Balance H ext roots)
    (hsub : ∀ k a, k < H.size → φ' k = some a → φ k = some a)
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
        obtain ⟨a, _, hφl, _, _, _⟩ := hsim.live_mapped l rc b hcl
        have hlt : l < H.size := hsim.lt_size hφl
        obtain ⟨rc', hcl'⟩ := hreach.2 l rc .dyn b hr hcl
        obtain ⟨a', _, hφ'l, _, _, _⟩ := hsim'.live_mapped l rc' b hcl'
        have heq := hsub l a' hlt hφ'l
        rw [hφl] at heq
        cases heq
        rw [hφl, hφ'l]

/-- Backward counterpart of `simHeap_inc`: physical `rcInc` succeeding implies logical `Rc.inc`
succeeds with identical `φ`. -/
theorem simHeap_inc_backward {H : Heap false} {st st' : PhysState}
    {φ : Nat → Option Nat} {v : RVal} {pv : PhysVal} {n : Nat}
    (hsim : SimHeap H st φ) (hv : ValRel φ v pv)
    (hphys : st.rcInc pv n = some st') :
    ∃ H', IxCC.Own.Rc.inc H v n = some H' ∧
      SimHeap H' st' φ ∧
      st'.cells.length = st.cells.length := by
  cases v with
  | lit _ | ctor0 _ | erased =>
    have hpv : pv = .imm _ := hv.imm_eq rfl
    subst hpv
    simp only [PhysState.rcInc, Option.some.injEq] at hphys
    subst hphys
    exact ⟨H, rfl, hsim, rfl⟩
  | loc l =>
    obtain ⟨a, rfl, hφl⟩ := ValRel.loc_iff.mp hv
    obtain ⟨rc, b, hc⟩ := hsim.only_live_mapped l a hφl
    obtain ⟨pb, _, hcell, hbody⟩ := hsim.live_at hc hφl
    simp only [PhysState.rcInc, hcell] at hphys
    by_cases hrc : rc = 0
    · simp [hrc] at hphys
    · simp only [beq_iff_eq, hrc, ite_false, Option.some.injEq] at hphys
      subst hphys
      refine ⟨setCell H l (.live (rc + n) .dyn b), inc_dyn hc (by omega) n,
        simHeap_set_rc hsim hc hφl hcell hbody, by simp⟩

/-- Backward counterpart of `simHeap_incList`. -/
theorem simHeap_incList_backward {H : Heap false} {st st' : PhysState}
    {φ : Nat → Option Nat} {vs : List RVal} {pvs : List PhysVal}
    (hsim : SimHeap H st φ) (hvs : List.Forall₂ (ValRel φ) vs pvs)
    (hphys : st.rcIncList pvs = some st') :
    ∃ H', incList H vs = some H' ∧
      SimHeap H' st' φ ∧
      st'.cells.length = st.cells.length := by
  induction hvs generalizing H st with
  | nil =>
    simp only [PhysState.rcIncList, Option.some.injEq] at hphys
    subst hphys
    exact ⟨H, rfl, hsim, rfl⟩
  | @cons x px xs pxs hv hrest ih =>
    simp only [PhysState.rcIncList, bind, Option.bind] at hphys
    cases hp : st.rcInc px 1 with
    | none => simp [hp] at hphys
    | some st₁ =>
      rw [hp] at hphys
      obtain ⟨H₁, hinc₁, hsim₁, hlen₁⟩ := simHeap_inc_backward hsim hv hp
      obtain ⟨H₂, hinc₂, hsim₂, hlen₂⟩ := ih hsim₁ hphys
      exact ⟨H₂, by simp [incList, hinc₁, hinc₂], hsim₂, hlen₂.trans hlen₁⟩

/-- Backward counterpart of `simHeap_dropAll` (requires NO fuel lower bound thanks to
`rcDecList_fuel_mono`). -/
theorem simHeap_dropAll_backward {H : Heap false} {vs : List RVal}
    {st st' : PhysState} {φ : Nat → Option Nat}
    {ext : Nat → Nat} {pvs : List PhysVal} {fuel : Nat}
    (hsim : SimHeap H st φ)
    (hb : Balance H ext vs)
    (hvs : List.Forall₂ (ValRel φ) vs pvs)
    (hphys : st.rcDecList fuel pvs = some st') :
    ∃ H' φ',
      dropAll H vs = some H' ∧
      SimHeap H' st' φ' ∧
      Balance H' ext [] ∧
      st'.cells.length = st.cells.length ∧
      (∀ k a, φ' k = some a → φ k = some a) ∧
      ReachablePreserved H H' ext ∧
      (∀ l, ReachableFrom H ext (.loc l) → φ' l = φ l) := by
  let F := max fuel (decFuel H vs)
  have hphysF : st.rcDecList F pvs = some st' :=
    rcDecList_fuel_mono hphys (Nat.le_max_left _ _)
  obtain ⟨H', st'', φ', hdrop, hdec, hsim', hb', hlen, hsub, _⟩ :=
    simHeap_dropAll H vs hsim hb hvs (Nat.le_max_right fuel (decFuel H vs))
  rw [hphysF] at hdec
  cases hdec
  have hreach : ReachablePreserved H H' ext := ReachablePreserved.dropAll H vs hb hdrop
  have haddr := reachable_addr_preserved hsim hsim' hb (fun k a _ h => hsub k a h) hreach
  exact ⟨H', φ', hdrop, hsim', hb', hlen, hsub, hreach, haddr⟩

/-! ## 13. Array Placement & Boxed List Allocation Simulation -/

/-- Forward simulation of `Own.Plain.placeInPlace` by `PhysState.placeInPlace`:
reuses the unique array cell in place at the EXACT same physical address `a` with ZERO new cell
allocations (`st'.cells.length = st.cells.length`), drops `removed`, and preserves `SimHeap`,
`Balance`, `ReachablePreserved`, and reachable addresses. -/
theorem simHeap_placeInPlace {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ext : Nat → Nat}
    {l a fuel : Nat} {b : Body} {others us removed : List RVal}
    {pus premoved : List PhysVal}
    (hsim : SimHeap H st φ)
    (hc : H.cell? l = some (.live 1 .dyn b))
    (hφl : φ l = some a)
    (hb : Balance H ext (.loc l :: others))
    (hmass : ∀ k, refsIn k (b.fields ++ others) = refsIn k (us ++ removed))
    (hus : List.Forall₂ (ValRel φ) us pus)
    (hrem : List.Forall₂ (ValRel φ) removed premoved)
    (hfuel : mass H + totalFields H + us.length + removed.length ≤ fuel) :
    ∃ H' st' φ',
      placeInPlace H us l removed = .ok (.loc H.size, H') ∧
      st.placeInPlace fuel pus a premoved = some (.ptr a, st') ∧
      SimHeap H' st' φ' ∧
      ValRel φ' (.loc H.size) (.ptr a) ∧
      Balance H' ext [.loc H.size] ∧
      st'.cells.length = st.cells.length ∧
      H'.cell? H.size = some (.live 1 .dyn (arrBody us)) ∧
      (∀ k x, k < H.size → φ' k = some x → φ k = some x) ∧
      ReachablePreserved H H' ext ∧
      (∀ k, ReachableFrom H ext (.loc k) → φ' k = φ k) := by
  have hmassB : ∀ k, refsIn k (b.fields ++ others) = refsIn k ((arrBody us).fields ++ removed) :=
    hmass
  obtain ⟨hnoL_us, hnoL_rem, _, hnoS_rem⟩ := reuse_mass_avoid hc hb hmassB
  let φ₁ := Function.update (Function.update φ l none) H.size (some a)
  obtain ⟨H₁, hreuse, hsim₁, hlen₁⟩ :=
    simHeap_reuseInPlace_of_old hsim hc hb hφl (bodyRel_arrBody hus) (refsIn_eq_zero hnoL_us)
  have hH₁Eq : H₁ = reusedHeap H l (arrBody us) := (reuseCell_of_some hc hreuse).2
  obtain ⟨H₁', hreuse', hb₁⟩ := reuseCell_balance hc hb hmassB
  rw [hreuse] at hreuse'
  simp only [Option.some.injEq, Prod.mk.injEq] at hreuse'
  obtain ⟨_, rfl⟩ := hreuse'
  have hbRem : Balance H₁ (fun k => ext k + refsIn k [.loc H.size]) removed := by
    intro k
    have h1 := hb₁ k
    simp only [refsIn] at h1 ⊢
    omega
  have hforRem : List.Forall₂ (ValRel φ₁) removed premoved :=
    ValRel.list_of_agree hrem fun k hk => by
      have hks : k ≠ H.size := fun h => refsIn_eq_zero hnoS_rem (h ▸ hk)
      have hkl : k ≠ l := fun h => refsIn_eq_zero hnoL_rem (h ▸ hk)
      dsimp only [φ₁]
      rw [Function.update_of_ne hks, Function.update_of_ne hkl]
  have hmassH₁ : mass H₁ = mass H := by
    rw [hH₁Eq, reusedHeap, mass_alloc]
    have hm := mass_set hc .dead; simp only [cellMass] at hm; omega
  have hfieldsH₁ : totalFields H₁ + b.fields.length = totalFields H + us.length := by
    rw [hH₁Eq, reusedHeap, totalFields_alloc]
    have hf := totalFields_set hc .dead
    simp only [cellFields, arrBody] at hf ⊢; omega
  have hfuelRem : decFuel H₁ removed ≤ fuel := by unfold decFuel; omega
  obtain ⟨H₂, st₂, φ₂, hdrop, hdec, hsim₂, hb₂ext, hlen₂, hsub₂, _⟩ :=
    simHeap_dropAll H₁ removed hsim₁ hbRem hforRem hfuelRem
  have hcellH₁ : H₁.cell? H.size = some (.live 1 .dyn (arrBody us)) := by
    rw [hH₁Eq]; exact reusedHeap_new H l (arrBody us)
  have hcellH₂ : H₂.cell? H.size = some (.live 1 .dyn (arrBody us)) :=
    dropAll_preserves_unique_external H₁ removed hbRem hcellH₁ (by simp [refsIn]) hdrop
  have hnewLive : 0 < dynCount H₂ H.size := by simp [dynCount, hcellH₂]
  have hvalRes : ValRel φ₂ (.loc H.size) (.ptr a) :=
    hsim₂.valRel_of_submap hsub₂ (by simp only [ValRel, Function.update_self])
      (fun _ he => by cases he; exact hnewLive)
  have hb₂ : Balance H₂ ext [.loc H.size] := balance_merge_pending hb₂ext
  have hsubLt : ∀ k x, k < H.size → φ₂ k = some x → φ k = some x := by
    intro k x hlt hkx
    have h1 := hsub₂ k x hkx
    have hks : k ≠ H.size := Nat.ne_of_lt hlt
    rw [Function.update_of_ne hks] at h1
    by_cases hkl : k = l
    · subst hkl; rw [Function.update_self] at h1; cases h1
    · rwa [Function.update_of_ne hkl] at h1
  have hreach : ReachablePreserved H H₂ ext :=
    (ReachablePreserved.reuseCell hc hb hreuse).trans
      ((ReachablePreserved.dropAll H₁ removed hbRem hdrop).mono_ext (fun k => by omega))
  have haddr := reachable_addr_preserved hsim hsim₂ hb hsubLt hreach
  refine ⟨H₂, st₂, φ₂, ?_, ?_, hsim₂, hvalRes, hb₂, hlen₂.trans hlen₁, hcellH₂,
    hsubLt, hreach, haddr⟩
  · simp [placeInPlace, hreuse, hdrop, IxCC.Sem.Result.ofOption]
  · simp [PhysState.placeInPlace, bind, Option.bind, hdec]

/-- Backward counterpart of `simHeap_placeInPlace` (no fuel lower bound required). -/
theorem simHeap_placeInPlace_backward {H : Heap false} {st st' : PhysState}
    {φ : Nat → Option Nat} {ext : Nat → Nat}
    {l a fuel : Nat} {b : Body} {others us removed : List RVal}
    {pus premoved : List PhysVal} {prv : PhysVal}
    (hsim : SimHeap H st φ)
    (hc : H.cell? l = some (.live 1 .dyn b))
    (hφl : φ l = some a)
    (hb : Balance H ext (.loc l :: others))
    (hmass : ∀ k, refsIn k (b.fields ++ others) = refsIn k (us ++ removed))
    (hus : List.Forall₂ (ValRel φ) us pus)
    (hrem : List.Forall₂ (ValRel φ) removed premoved)
    (hphys : st.placeInPlace fuel pus a premoved = some (prv, st')) :
    ∃ H' φ',
      prv = .ptr a ∧
      placeInPlace H us l removed = .ok (.loc H.size, H') ∧
      SimHeap H' st' φ' ∧
      ValRel φ' (.loc H.size) (.ptr a) ∧
      Balance H' ext [.loc H.size] ∧
      st'.cells.length = st.cells.length ∧
      H'.cell? H.size = some (.live 1 .dyn (arrBody us)) ∧
      (∀ k x, k < H.size → φ' k = some x → φ k = some x) ∧
      ReachablePreserved H H' ext ∧
      (∀ k, ReachableFrom H ext (.loc k) → φ' k = φ k) := by
  simp only [PhysState.placeInPlace, bind, Option.bind] at hphys
  cases hdec : (st.reuseInPlace a (physArrBody pus)).rcDecList fuel premoved with
  | none => simp [hdec] at hphys
  | some st₂ =>
    rw [hdec] at hphys
    simp only [Option.some.injEq, Prod.mk.injEq] at hphys
    obtain ⟨rfl, rfl⟩ := hphys
    have hdecF : (st.reuseInPlace a (physArrBody pus)).rcDecList
        (max fuel (mass H + totalFields H + us.length + removed.length)) premoved = some st₂ :=
      rcDecList_fuel_mono hdec (Nat.le_max_left _ _)
    obtain ⟨H', st'', φ', hplace, hphysF, hsim', hval', hb', hlen', hcell',
        hsub', hreach', haddr'⟩ :=
      simHeap_placeInPlace hsim hc hφl hb hmass hus hrem (Nat.le_max_right fuel _)
    simp only [PhysState.placeInPlace, bind, Option.bind, hdecF,
      Option.some.injEq, Prod.mk.injEq] at hphysF
    obtain ⟨_, rfl⟩ := hphysF
    exact ⟨H', φ', rfl, hplace, hsim', hval', hb', hlen', hcell', hsub', hreach', haddr'⟩

/-- Forward simulation of `Own.Plain.placeCopy` by `PhysState.placeCopy`:
retains all elements `us`, allocates a fresh cell via `allocCell`, and releases `consumed`. -/
theorem simHeap_placeCopy {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ext : Nat → Nat}
    {op : IxCC.Src.ArrOp} {vs us : List RVal} {pus pcons : List PhysVal} {fuel : Nat}
    (hsim : SimHeap H st φ)
    (hb : Balance H ext (consumedVals (arrSig op).args vs))
    (hdup : ∀ u ∈ us, CanDup H u)
    (hus : List.Forall₂ (ValRel φ) us pus)
    (hcons : List.Forall₂ (ValRel φ) (consumedVals (arrSig op).args vs) pcons)
    (hfuel : mass H + totalFields H + 2 * us.length +
      (consumedVals (arrSig op).args vs).length + 1 ≤ fuel) :
    ∃ a H' st' φ',
      placeCopy H op vs us = .ok (.loc H.size, H') ∧
      st.placeCopy fuel pus pcons = some (.ptr a, st') ∧
      SimHeap H' st' φ' ∧
      ValRel φ' (.loc H.size) (.ptr a) ∧
      Balance H' ext [.loc H.size] ∧
      st'.cells.length = st.cells.length + 1 ∧
      H'.cell? H.size = some (.live 1 .dyn (arrBody us)) ∧
      (∀ k x, k < H.size → φ' k = some x → φ k = some x) ∧
      ReachablePreserved H H' ext ∧
      (∀ k, ReachableFrom H ext (.loc k) → φ' k = φ k) := by
  let consumed := consumedVals (arrSig op).args vs
  obtain ⟨H₁, hincL, hb₁⟩ := incList_balance hb hdup
  obtain ⟨st₁, hpinc, hsim₁, hlen₁⟩ := simHeap_incList hsim hus hincL
  have hsz₁ : H₁.size = H.size := (incList_preserves_cell_body hincL).1
  have halloc := simHeap_alloc hsim₁ (bodyRel_arrBody hus)
  rcases hcall : st₁.allocCell (physArrBody pus) with ⟨a, st₂⟩
  simp only [hcall] at halloc
  obtain ⟨hsim₂, hvalAlloc, hvalExt, hlen₂⟩ := halloc
  let H₂ := (H₁.alloc .rc (arrBody us)).2
  let φ₂ := Function.update φ H₁.size (some a)
  have hbUs : Balance H₁ (fun k => ext k + refsIn k consumed) us :=
    balance_split_pending hb₁
  have hbAlloc : Balance H₂ (fun k => ext k + refsIn k consumed) [.loc H₁.size] :=
    balance_alloc hbUs
  have hbCons : Balance H₂ (fun k => ext k + refsIn k [.loc H₁.size]) consumed := by
    intro k
    have h := hbAlloc k
    simp only [refsIn] at h ⊢
    omega
  have hforCons : List.Forall₂ (ValRel φ₂) consumed pcons := by
    have hmono : ∀ {xs : List RVal} {ys : List PhysVal},
        List.Forall₂ (ValRel φ) xs ys → List.Forall₂ (ValRel φ₂) xs ys := by
      intro xs ys h
      induction h with
      | nil => exact .nil
      | cons hxy _ ih => exact .cons (hvalExt _ _ hxy) ih
    exact hmono hcons
  obtain ⟨hm₁, hf₁⟩ := incList_mass_totalFields hincL
  have hm₂ : mass H₂ = mass H₁ + 1 := mass_alloc H₁ (arrBody us)
  have hf₂ : totalFields H₂ = totalFields H₁ + us.length := totalFields_alloc H₁ (arrBody us)
  have hfuelCons : decFuel H₂ consumed ≤ fuel := by
    unfold decFuel; dsimp only [consumed]; omega
  obtain ⟨H₃, st₃, φ₃, hdrop, hdec, hsim₃, hb₃ext, hlen₃, hsub₃, _⟩ :=
    simHeap_dropAll H₂ consumed hsim₂ hbCons hforCons hfuelCons
  have hcellH₂ : H₂.cell? H₁.size = some (.live 1 .dyn (arrBody us)) := by
    simp [H₂, Heap.alloc, Heap.cell?, Heap.size, AllocPol.mode]
  have hcellH₃ : H₃.cell? H₁.size = some (.live 1 .dyn (arrBody us)) :=
    dropAll_preserves_unique_external H₂ consumed hbCons hcellH₂ (by simp [refsIn]) hdrop
  have hnewLive : 0 < dynCount H₃ H₁.size := by simp [dynCount, hcellH₃]
  have hvalRes : ValRel φ₃ (.loc H₁.size) (.ptr a) :=
    hsim₃.valRel_of_submap hsub₃ hvalAlloc (fun _ he => by cases he; exact hnewLive)
  have hb₃ : Balance H₃ ext [.loc H₁.size] := balance_merge_pending hb₃ext
  have hsubLt : ∀ k x, k < H.size → φ₃ k = some x → φ k = some x := by
    intro k x hlt hkx
    have h1 := hsub₃ k x hkx
    have hne : k ≠ H₁.size := by omega
    rwa [Function.update_of_ne hne] at h1
  have hreach : ReachablePreserved H H₃ ext :=
    (reachablePreserved_incList hincL).trans
      ((ReachablePreserved.alloc H₁ ext (arrBody us)).trans
        ((ReachablePreserved.dropAll H₂ consumed hbCons hdrop).mono_ext (fun k => by omega)))
  have haddr := reachable_addr_preserved hsim hsim₃ hb hsubLt hreach
  have hplace : placeCopy H op vs us = .ok (.loc H.size, H₃) := by
    unfold placeCopy
    simp only [hincL]
    change IxCC.Sem.Result.ofOption ((dropAll H₂ consumed).map (RVal.loc H₁.size, ·)) = _
    rw [hdrop, hsz₁]; rfl
  have hphys : st.placeCopy fuel pus pcons = some (.ptr a, st₃) := by
    simp only [PhysState.placeCopy, bind, Option.bind, hpinc]
    change (let (a, st₂) := st₁.allocCell (physArrBody pus);
      (st₂.rcDecList fuel pcons).bind (fun st₃ => some (PhysVal.ptr a, st₃))) = _
    rw [hcall]; simp [hdec]
  refine ⟨a, H₃, st₃, φ₃, hplace, hphys, hsim₃, hsz₁ ▸ hvalRes, hsz₁ ▸ hb₃,
    by rw [hlen₃, hlen₂, hlen₁], hsz₁ ▸ hcellH₃, hsubLt, hreach, haddr⟩

/-- Backward counterpart of `simHeap_placeCopy` (no fuel lower bound required). -/
theorem simHeap_placeCopy_backward {H : Heap false} {st st' : PhysState}
    {φ : Nat → Option Nat} {ext : Nat → Nat}
    {op : IxCC.Src.ArrOp} {vs us : List RVal} {pus pcons : List PhysVal}
    {fuel : Nat} {prv : PhysVal}
    (hsim : SimHeap H st φ)
    (hb : Balance H ext (consumedVals (arrSig op).args vs))
    (hdup : ∀ u ∈ us, CanDup H u)
    (hus : List.Forall₂ (ValRel φ) us pus)
    (hcons : List.Forall₂ (ValRel φ) (consumedVals (arrSig op).args vs) pcons)
    (hphys : st.placeCopy fuel pus pcons = some (prv, st')) :
    ∃ a H' φ',
      prv = .ptr a ∧
      placeCopy H op vs us = .ok (.loc H.size, H') ∧
      SimHeap H' st' φ' ∧
      ValRel φ' (.loc H.size) (.ptr a) ∧
      Balance H' ext [.loc H.size] ∧
      st'.cells.length = st.cells.length + 1 ∧
      H'.cell? H.size = some (.live 1 .dyn (arrBody us)) ∧
      (∀ k x, k < H.size → φ' k = some x → φ k = some x) ∧
      ReachablePreserved H H' ext ∧
      (∀ k, ReachableFrom H ext (.loc k) → φ' k = φ k) := by
  simp only [PhysState.placeCopy, bind, Option.bind] at hphys
  cases hpinc : st.rcIncList pus with
  | none => simp [hpinc] at hphys
  | some st₁ =>
    rw [hpinc] at hphys
    rcases hcall : st₁.allocCell (physArrBody pus) with ⟨a₀, st₂⟩
    simp only [hcall] at hphys
    cases hdec : st₂.rcDecList fuel pcons with
    | none => simp [hdec] at hphys
    | some st₃ =>
      rw [hdec] at hphys
      simp only [Option.some.injEq, Prod.mk.injEq] at hphys
      obtain ⟨rfl, rfl⟩ := hphys
      have hdecF : st₂.rcDecList
          (max fuel (mass H + totalFields H + 2 * us.length +
            (consumedVals (arrSig op).args vs).length + 1)) pcons = some st₃ :=
        rcDecList_fuel_mono hdec (Nat.le_max_left _ _)
      obtain ⟨a, H', st'', φ', hplace, hphysF, hsim', hval', hb', hlen',
          hcell', hsub', hreach', haddr'⟩ :=
        simHeap_placeCopy hsim hb hdup hus hcons (Nat.le_max_right fuel _)
      simp only [PhysState.placeCopy, bind, Option.bind, hpinc, hcall, hdecF,
        Option.some.injEq, Prod.mk.injEq] at hphysF
      obtain ⟨hptr, rfl⟩ := hphysF
      simp only [PhysVal.ptr.injEq] at hptr
      subst hptr
      exact ⟨a₀, H', φ', rfl, hplace, hsim', hval', hb', hlen', hcell',
        hsub', hreach', haddr'⟩

/-- Forward simulation of `Own.Plain.placeArr H op vs []` by `PhysState.placeEmpty`. -/
theorem simHeap_placeEmpty {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ext : Nat → Nat}
    {op : IxCC.Src.ArrOp} {vs : List RVal} {pcons : List PhysVal} {fuel : Nat}
    (hsim : SimHeap H st φ)
    (hb : Balance H ext (consumedVals (arrSig op).args vs))
    (hcons : List.Forall₂ (ValRel φ) (consumedVals (arrSig op).args vs) pcons)
    (hfuel : decFuel H (consumedVals (arrSig op).args vs) ≤ fuel) :
    ∃ H' st' φ',
      placeArr H op vs [] = .ok (.ctor0 (IxCC.Fir.arrInfo 0), H') ∧
      st.placeEmpty fuel pcons = some (.imm (.ctor0 (IxCC.Fir.arrInfo 0)), st') ∧
      SimHeap H' st' φ' ∧
      ValRel φ' (.ctor0 (IxCC.Fir.arrInfo 0)) (.imm (.ctor0 (IxCC.Fir.arrInfo 0))) ∧
      Balance H' ext [.ctor0 (IxCC.Fir.arrInfo 0)] ∧
      st'.cells.length = st.cells.length ∧
      (∀ k x, φ' k = some x → φ k = some x) ∧
      ReachablePreserved H H' ext ∧
      (∀ k, ReachableFrom H ext (.loc k) → φ' k = φ k) := by
  obtain ⟨H', st', φ', hdrop, hdec, hsim', hb', hlen, hsub, _⟩ :=
    simHeap_dropAll H (consumedVals (arrSig op).args vs) hsim hb hcons hfuel
  have hreach := ReachablePreserved.dropAll H (consumedVals (arrSig op).args vs) hb hdrop
  have haddr := reachable_addr_preserved hsim hsim' hb (fun k a _ h => hsub k a h) hreach
  refine ⟨H', st', φ', ?_, ?_, hsim', rfl, by simpa [Balance, refsIn] using hb',
    hlen, hsub, hreach, haddr⟩
  · simp [placeArr, hdrop, IxCC.Sem.Result.ofOption]
  · simp [PhysState.placeEmpty, bind, Option.bind, hdec]

/-- Backward counterpart of `simHeap_placeEmpty` (no fuel lower bound required). -/
theorem simHeap_placeEmpty_backward {H : Heap false} {st st' : PhysState}
    {φ : Nat → Option Nat} {ext : Nat → Nat}
    {op : IxCC.Src.ArrOp} {vs : List RVal} {pcons : List PhysVal}
    {fuel : Nat} {prv : PhysVal}
    (hsim : SimHeap H st φ)
    (hb : Balance H ext (consumedVals (arrSig op).args vs))
    (hcons : List.Forall₂ (ValRel φ) (consumedVals (arrSig op).args vs) pcons)
    (hphys : st.placeEmpty fuel pcons = some (prv, st')) :
    ∃ H' φ',
      prv = .imm (.ctor0 (IxCC.Fir.arrInfo 0)) ∧
      placeArr H op vs [] = .ok (.ctor0 (IxCC.Fir.arrInfo 0), H') ∧
      SimHeap H' st' φ' ∧
      ValRel φ' (.ctor0 (IxCC.Fir.arrInfo 0)) (.imm (.ctor0 (IxCC.Fir.arrInfo 0))) ∧
      Balance H' ext [.ctor0 (IxCC.Fir.arrInfo 0)] ∧
      st'.cells.length = st.cells.length ∧
      (∀ k x, φ' k = some x → φ k = some x) ∧
      ReachablePreserved H H' ext ∧
      (∀ k, ReachableFrom H ext (.loc k) → φ' k = φ k) := by
  simp only [PhysState.placeEmpty, bind, Option.bind] at hphys
  cases hdec : st.rcDecList fuel pcons with
  | none => simp [hdec] at hphys
  | some st₁ =>
    rw [hdec] at hphys
    simp only [Option.some.injEq, Prod.mk.injEq] at hphys
    obtain ⟨rfl, rfl⟩ := hphys
    obtain ⟨H', φ', hdrop, hsim', hb', hlen, hsub, hreach, haddr⟩ :=
      simHeap_dropAll_backward hsim hb hcons hdec
    exact ⟨H', φ', rfl, by simp [placeArr, hdrop, IxCC.Sem.Result.ofOption],
      hsim', rfl, by simpa [Balance, refsIn] using hb', hlen, hsub, hreach, haddr⟩

/-- `allocListStep` succeeds and preserves `Balance` when `acc` is balanced and every element is
duplicable (`CanDup`). -/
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
    refine ⟨r, H', ?_, hb'⟩
    simp only [allocListStep, bind, Option.bind, hi]
    exact hstep

/-- Forward simulation of `Own.Plain.allocListStep` by `PhysState.allocListStep`. -/
theorem simHeap_allocListStep {consC : IxCC.Fir.CtorInfo} {H H' : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {acc r : RVal} {pacc : PhysVal}
    {xs : List RVal} {pxs : List PhysVal}
    (hsim : SimHeap H st φ)
    (hacc : ValRel φ acc pacc)
    (hxs : List.Forall₂ (ValRel φ) xs pxs)
    (halloc : allocListStep consC H acc xs = some (r, H')) :
    ∃ pr st' φ',
      st.allocListStep consC pacc pxs = some (pr, st') ∧
      SimHeap H' st' φ' ∧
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
    exact ⟨pacc, st, φ, rfl, hsim, hacc, fun _ _ h => h, fun _ _ => rfl,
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
        obtain ⟨st₁, hpinc, hsim₁, hlen₁⟩ := simHeap_inc hsim hx hi
        have hsz₁ : H₁.size = H.size := (inc_preserves_cell_body hi).1
        let b : Body := { ctor := consC, fields := [x, acc] }
        let pb : PhysBody := { ctor := consC, fields := [px, pacc] }
        have hbody : BodyRel φ b pb := ⟨rfl, .cons hx (.cons hacc .nil)⟩
        have haStep := simHeap_alloc hsim₁ hbody
        rcases hcall : st₁.allocCell pb with ⟨a, st₂⟩
        simp only [hcall] at haStep
        obtain ⟨hsim₂, hvalA, hvalExt₂, hlen₂⟩ := haStep
        let φ₂ := Function.update φ H₁.size (some a)
        have hrest₂ : List.Forall₂ (ValRel φ₂) xs pxs' := by
          have hmono : ∀ {as : List RVal} {bs : List PhysVal},
              List.Forall₂ (ValRel φ) as bs → List.Forall₂ (ValRel φ₂) as bs := by
            intro as bs h
            induction h with
            | nil => exact .nil
            | cons hxy _ ih' => exact .cons (hvalExt₂ _ _ hxy) ih'
          exact hmono hrest
        obtain ⟨pr, st', φ', hphysRest, hsim', hvalR, hvalExt', hlt', hreach', hbal', hlen'⟩ :=
          ih hsim₂ hvalA hrest₂ halloc
        have hcanDupX : CanDup H x := by
          cases x with
          | lit _ | ctor0 _ | erased => trivial
          | loc l =>
            obtain ⟨ax, _, hφx⟩ := ValRel.loc_iff.mp hx
            obtain ⟨rc, bx, hcx⟩ := hsim.only_live_mapped l ax hφx
            have hrcPos : 0 < rc := by
              by_contra hz
              have h0 : rc = 0 := by omega
              simp [IxCC.Own.Rc.inc, changeCount, hcx, h0] at hi
            simpa [CanDup, dynCount, hcx] using hrcPos
        refine ⟨pr, st', φ', ?_, hsim', hvalR,
          fun v pv hv => hvalExt' v pv (hvalExt₂ v pv hv), ?_, ?_, ?_, ?_⟩
        · simp only [PhysState.allocListStep, bind, Option.bind, hpinc]
          change (let (a, st₂) := st₁.allocCell pb; st₂.allocListStep consC (.ptr a) pxs') = _
          rw [hcall]; exact hphysRest
        · intro k hk
          have hk₂ : k < (H₁.alloc .rc b).2.size := by
            rw [IxCC.Own.Proof.alloc_size, hsz₁]; omega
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

/-- Backward simulation of `PhysState.allocListStep` to `Own.Plain.allocListStep`. -/
theorem simHeap_allocListStep_backward {consC : IxCC.Fir.CtorInfo} {H : Heap false}
    {st st' : PhysState} {φ : Nat → Option Nat}
    {acc : RVal} {pacc pr : PhysVal} {xs : List RVal} {pxs : List PhysVal}
    (hsim : SimHeap H st φ)
    (hacc : ValRel φ acc pacc)
    (hxs : List.Forall₂ (ValRel φ) xs pxs)
    (hphys : st.allocListStep consC pacc pxs = some (pr, st')) :
    ∃ r H' φ',
      allocListStep consC H acc xs = some (r, H') ∧
      SimHeap H' st' φ' ∧
      ValRel φ' r pr ∧
      (∀ v pv, ValRel φ v pv → ValRel φ' v pv) ∧
      (∀ k, k < H.size → φ' k = φ k) ∧
      (∀ ext, ReachablePreserved H H' ext) ∧
      (∀ ext, Balance H ext [acc] → Balance H' ext [r]) ∧
      st'.cells.length = st.cells.length + xs.length := by
  induction xs generalizing pxs H st φ acc pacc with
  | nil =>
    cases hxs
    simp only [PhysState.allocListStep, Option.some.injEq, Prod.mk.injEq] at hphys
    obtain ⟨rfl, rfl⟩ := hphys
    exact ⟨acc, H, φ, rfl, hsim, hacc, fun _ _ h => h, fun _ _ => rfl,
      fun ext => ReachablePreserved.refl H ext, fun _ hb => hb, by simp⟩
  | cons x xs ih =>
    cases hxs with
    | cons hx hrest =>
      rename_i px pxs'
      simp only [PhysState.allocListStep, bind, Option.bind] at hphys
      cases hpinc : st.rcInc px 1 with
      | none => simp [hpinc] at hphys
      | some st₁ =>
        rw [hpinc] at hphys
        obtain ⟨H₁, hi, hsim₁, hlen₁⟩ := simHeap_inc_backward hsim hx hpinc
        have hsz₁ : H₁.size = H.size := (inc_preserves_cell_body hi).1
        let b : Body := { ctor := consC, fields := [x, acc] }
        let pb : PhysBody := { ctor := consC, fields := [px, pacc] }
        have hbody : BodyRel φ b pb := ⟨rfl, .cons hx (.cons hacc .nil)⟩
        have haStep := simHeap_alloc hsim₁ hbody
        rcases hcall : st₁.allocCell pb with ⟨a, st₂⟩
        simp only [hcall] at haStep hphys
        obtain ⟨hsim₂, hvalA, hvalExt₂, hlen₂⟩ := haStep
        let φ₂ := Function.update φ H₁.size (some a)
        have hrest₂ : List.Forall₂ (ValRel φ₂) xs pxs' := by
          have hmono : ∀ {as : List RVal} {bs : List PhysVal},
              List.Forall₂ (ValRel φ) as bs → List.Forall₂ (ValRel φ₂) as bs := by
            intro as bs h
            induction h with
            | nil => exact .nil
            | cons hxy _ ih' => exact .cons (hvalExt₂ _ _ hxy) ih'
          exact hmono hrest
        have hphys₂ : st₂.allocListStep consC (.ptr a) pxs' = some (pr, st') := by
          simpa [pb, hcall] using hphys
        obtain ⟨r, H', φ', hallocRest, hsim', hvalR, hvalExt', hlt', hreach', hbal', hlen'⟩ :=
          ih hsim₂ hvalA hrest₂ hphys₂
        have hcanDupX : CanDup H x := by
          cases x with
          | lit _ | ctor0 _ | erased => trivial
          | loc l =>
            obtain ⟨ax, _, hφx⟩ := ValRel.loc_iff.mp hx
            obtain ⟨rc, bx, hcx⟩ := hsim.only_live_mapped l ax hφx
            have hrcPos : 0 < rc := by
              by_contra hz
              have h0 : rc = 0 := by omega
              simp [IxCC.Own.Rc.inc, changeCount, hcx, h0] at hi
            simpa [CanDup, dynCount, hcx] using hrcPos
        refine ⟨r, H', φ', by simp only [allocListStep, bind, Option.bind, hi]; exact hallocRest,
          hsim', hvalR, fun v pv hv => hvalExt' v pv (hvalExt₂ v pv hv), ?_, ?_, ?_, ?_⟩
        · intro k hk
          have hk₂ : k < (H₁.alloc .rc b).2.size := by
            rw [IxCC.Own.Proof.alloc_size, hsz₁]; omega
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

/-- Forward simulation of `Own.Plain.allocList` by `PhysState.allocList`. -/
theorem simHeap_allocList {nilC consC : IxCC.Fir.CtorInfo} {H H' : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {r : RVal}
    {xs : List RVal} {pxs : List PhysVal}
    (hsim : SimHeap H st φ)
    (hxs : List.Forall₂ (ValRel φ) xs pxs)
    (halloc : allocList nilC consC H xs = some (r, H')) :
    ∃ pr st' φ',
      st.allocList nilC consC pxs = some (pr, st') ∧
      SimHeap H' st' φ' ∧
      ValRel φ' r pr ∧
      (∀ v pv, ValRel φ v pv → ValRel φ' v pv) ∧
      (∀ k, k < H.size → φ' k = φ k) ∧
      (∀ ext, ReachablePreserved H H' ext) ∧
      (∀ ext, Balance H ext [] → Balance H' ext [r]) ∧
      st'.cells.length = st.cells.length + xs.length := by
  obtain ⟨pr, st', φ', hphys, hsim', hvalR, hvalExt, hlt, hreach, hbal, hlen⟩ :=
    simHeap_allocListStep hsim (acc := .ctor0 nilC) (pacc := .imm (.ctor0 nilC)) rfl
      (forall₂_reverse hxs) halloc
  refine ⟨pr, st', φ', hphys, hsim', hvalR, hvalExt, hlt, hreach, ?_, by simpa using hlen⟩
  intro ext hb
  exact hbal ext (by simpa [Balance, refsIn] using hb)

/-- Backward simulation of `PhysState.allocList` to `Own.Plain.allocList`. -/
theorem simHeap_allocList_backward {nilC consC : IxCC.Fir.CtorInfo} {H : Heap false}
    {st st' : PhysState} {φ : Nat → Option Nat}
    {pr : PhysVal} {xs : List RVal} {pxs : List PhysVal}
    (hsim : SimHeap H st φ)
    (hxs : List.Forall₂ (ValRel φ) xs pxs)
    (hphys : st.allocList nilC consC pxs = some (pr, st')) :
    ∃ r H' φ',
      allocList nilC consC H xs = some (r, H') ∧
      SimHeap H' st' φ' ∧
      ValRel φ' r pr ∧
      (∀ v pv, ValRel φ v pv → ValRel φ' v pv) ∧
      (∀ k, k < H.size → φ' k = φ k) ∧
      (∀ ext, ReachablePreserved H H' ext) ∧
      (∀ ext, Balance H ext [] → Balance H' ext [r]) ∧
      st'.cells.length = st.cells.length + xs.length := by
  obtain ⟨r, H', φ', halloc, hsim', hvalR, hvalExt, hlt, hreach, hbal, hlen⟩ :=
    simHeap_allocListStep_backward hsim (acc := .ctor0 nilC) (pacc := .imm (.ctor0 nilC)) rfl
      (forall₂_reverse hxs) hphys
  refine ⟨r, H', φ', halloc, hsim', hvalR, hvalExt, hlt, hreach, ?_, by simpa using hlen⟩
  intro ext hb
  exact hbal ext (by simpa [Balance, refsIn] using hb)

/-! ### Optimized Runtime Placement Simulation (`replicate`, CoW `set`, CoW `push`, empty `push`) -/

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

/-- Optimized `rt_arr_replicate` backward simulation (`n ≥ 1`):
a single `st.rcInc pv (n - 1)` followed by `st₁.allocCell (physArrBody (List.replicate n pv))`
produces the exact `Own.Plain.placeCopy` result and heap with preserved `SimHeap`, `Balance`,
`ReachablePreserved`, and reachable addresses. -/
theorem simHeap_replicate_opt_backward {H : Heap false} {st st₁ st₂ : PhysState}
    {φ : Nat → Option Nat} {ext : Nat → Nat}
    {v : RVal} {pv : PhysVal} {n a : Nat}
    (hsim : SimHeap H st φ)
    (hb : Balance H ext [v])
    (hv : ValRel φ v pv)
    (hn : 1 ≤ n)
    (hincPhys : st.rcInc pv (n - 1) = some st₁)
    (hallocPhys : st₁.allocCell (physArrBody (List.replicate n pv)) = (a, st₂)) :
    ∃ H' φ',
      placeCopy H .replicate [.lit (.nat n), v] (List.replicate n v) = .ok (.loc H.size, H') ∧
      SimHeap H' st₂ φ' ∧
      ValRel φ' (.loc H.size) (.ptr a) ∧
      Balance H' ext [.loc H.size] ∧
      st₂.cells.length = st.cells.length + 1 ∧
      (∀ k x, k < H.size → φ' k = some x → φ k = some x) ∧
      ReachablePreserved H H' ext ∧
      (∀ l, ReachableFrom H ext (.loc l) → φ' l = φ l) := by
  obtain ⟨H₁, hinc, hsim₁, hlen₁⟩ := simHeap_inc_backward hsim hv hincPhys
  have hsz₁ : H₁.size = H.size := (inc_preserves_cell_body hinc).1
  have hplace := rcInc_replicate_equiv hn hinc
  have halloc := simHeap_alloc hsim₁ (bodyRel_arrBody (forall₂_replicate hv n))
  simp only [hallocPhys] at halloc
  obtain ⟨hsim₂, hvalA, _, hlen₂⟩ := halloc
  let H₂ := (H₁.alloc .rc (arrBody (List.replicate n v))).2
  let φ' := Function.update φ H₁.size (some a)
  have hcanDup : CanDup H v := by
    cases v with
    | lit _ | ctor0 _ | erased => trivial
    | loc l =>
      have hbl := hb l; simp only [refsIn, ite_true] at hbl
      change 0 < dynCount H l; omega
  have hb₁ : Balance H₁ ext (List.replicate n v) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hinc
    have hbRep : ∀ m : Nat, ∃ Hm, IxCC.Own.Rc.inc H v m = some Hm ∧
        Balance Hm ext (List.replicate (m + 1) v) := by
      intro m
      induction m with
      | zero =>
        exact ⟨H, inc_zero_of_canDup hcanDup, by simpa using hb⟩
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
  have haddr := reachable_addr_preserved hsim hsim₂ hb hsubLt hreach
  have hrEq : (H₁.alloc .rc (arrBody (List.replicate n v))).1 = .loc H.size :=
    congrArg RVal.loc hsz₁
  refine ⟨H₂, φ', ?_, hsim₂, hsz₁ ▸ hvalA, hsz₁ ▸ hb₂, by rw [hlen₂, hlen₁],
    hsubLt, hreach, haddr⟩
  rw [hplace, ← hrEq]

/-- Optimized copy-on-write `rt_arr_set` (`rc > 1`) backward simulation (decrement after alloc):
increments only `j ≠ idx`, allocates `set idx pv`, and drops `[.ptr a]`, matching
`Own.Plain.placeCopy H .set [.loc l, .lit (.nat idx), v] (b.fields.set idx v)` exactly. -/
theorem simHeap_set_cow_opt_backward {H : Heap false} {st st₁ st₂ st₃ : PhysState}
    {φ : Nat → Option Nat} {ext : Nat → Nat}
    {l rc a aNew idx fuel : Nat} {b : Body} {pb : PhysBody} {v : RVal} {pv : PhysVal}
    (hsim : SimHeap H st φ)
    (hc : H.cell? l = some (.live (rc + 2) .dyn b))
    (hφl : φ l = some a)
    (hcellA : st.cells[a]? = some (.live (rc + 2) pb))
    (hidx : idx < b.fields.length)
    (hb : Balance H ext [.loc l, v])
    (hv : ValRel φ v pv)
    (hincPhys : st.rcIncList (pb.fields.take idx ++ pb.fields.drop (idx + 1)) = some st₁)
    (hallocPhys : st₁.allocCell (physArrBody (pb.fields.set idx pv)) = (aNew, st₂))
    (hdecPhys : st₂.rcDecList fuel [.ptr a] = some st₃) :
    ∃ H' φ',
      placeCopy H .set [.loc l, .lit (.nat idx), v] (b.fields.set idx v) =
        .ok (.loc H.size, H') ∧
      SimHeap H' st₃ φ' ∧
      ValRel φ' (.loc H.size) (.ptr aNew) ∧
      Balance H' ext [.loc H.size] ∧
      st₃.cells.length = st.cells.length + 1 ∧
      (∀ k x, k < H.size → φ' k = some x → φ k = some x) ∧
      ReachablePreserved H H' ext ∧
      (∀ k, ReachableFrom H ext (.loc k) → φ' k = φ k) := by
  obtain ⟨pb', _, hcellA', hbody⟩ := hsim.live_at hc hφl
  rw [hcellA] at hcellA'
  simp only [Option.some.injEq, PhysCell.live.injEq] at hcellA'
  obtain ⟨_, rfl⟩ := hcellA'
  let other := b.fields.take idx ++ b.fields.drop (idx + 1)
  let pother := pb.fields.take idx ++ pb.fields.drop (idx + 1)
  have hforOther : List.Forall₂ (ValRel φ) other pother :=
    forall₂_append_list (forall₂_take hbody.2 idx) (forall₂_drop hbody.2 (idx + 1))
  have hforSet : List.Forall₂ (ValRel φ) (b.fields.set idx v) (pb.fields.set idx pv) :=
    forall₂_set hbody.2 hv idx
  obtain ⟨H₁', hincL, hsim₁, hlen₁⟩ := simHeap_incList_backward hsim hforOther hincPhys
  have hsz₁ : H₁'.size = H.size := (incList_preserves_cell_body hincL).1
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
  obtain ⟨H₁'', hincL', hb₁'⟩ := incList_balance hb hdupOther
  rw [hincL] at hincL'; cases hincL'
  have halloc := simHeap_alloc hsim₁ (bodyRel_arrBody hforSet)
  simp only [hallocPhys] at halloc
  obtain ⟨hsim₂, hvalNew, hvalExt, hlen₂⟩ := halloc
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
    intro k
    have h := hbAlloc k
    simp only [refsIn] at h ⊢
    omega
  have hvalA₂ : ValRel φ₂ (.loc l) (.ptr a) := hvalExt (.loc l) (.ptr a) hφl
  obtain ⟨H₃, φ₃, hdrop, hsim₃, hb₃ext, hlen₃, hsub₃, hreach₃, _⟩ :=
    simHeap_dropAll_backward hsim₂ hbDrop (.cons hvalA₂ .nil) hdecPhys
  obtain ⟨H₃', hdrop', hplace⟩ := placeCopy_set_cancel hc hidx hincL hdupV
  rw [hdrop] at hdrop'; cases hdrop'
  have hcellH₂ : H₂.cell? H₁'.size = some (.live 1 .dyn (arrBody (b.fields.set idx v))) := by
    simp [H₂, Heap.alloc, Heap.cell?, Heap.size, AllocPol.mode]
  have hcellH₃ : H₃.cell? H₁'.size = some (.live 1 .dyn (arrBody (b.fields.set idx v))) :=
    dropAll_preserves_unique_external H₂ [.loc l] hbDrop hcellH₂ (by simp [refsIn]) hdrop
  have hvalRes : ValRel φ₃ (.loc H₁'.size) (.ptr aNew) :=
    hsim₃.valRel_of_submap hsub₃ hvalNew (fun _ he => by cases he; simp [dynCount, hcellH₃])
  have hb₃ : Balance H₃ ext [.loc H₁'.size] := balance_merge_pending hb₃ext
  have hsubLt : ∀ k x, k < H.size → φ₃ k = some x → φ k = some x := by
    intro k x hlt hkx
    have h1 := hsub₃ k x hkx
    rwa [Function.update_of_ne (by omega : k ≠ H₁'.size)] at h1
  have hreach : ReachablePreserved H H₃ ext :=
    (reachablePreserved_incList hincL).trans
      ((ReachablePreserved.alloc H₁' ext _).trans
        (hreach₃.mono_ext (fun k => by omega)))
  have haddr := reachable_addr_preserved hsim hsim₃ hb hsubLt hreach
  have hrEq : (H₁'.alloc .rc (arrBody (b.fields.set idx v))).1 = .loc H.size :=
    congrArg RVal.loc hsz₁
  exact ⟨H₃, φ₃, hrEq ▸ hplace, hsim₃, hsz₁ ▸ hvalRes, hsz₁ ▸ hb₃,
    by rw [hlen₃, hlen₂, hlen₁], hsubLt, hreach, haddr⟩

/-- Optimized copy-on-write `rt_arr_push` (`rc > 1`) backward simulation (decrement after alloc):
increments only `pb.fields`, allocates `pb.fields ++ [pv]`, and drops `[.ptr a]`, matching
`Own.Plain.placeCopy H .push [.loc l, v] (b.fields ++ [v])` exactly. -/
theorem simHeap_push_cow_opt_backward {H : Heap false} {st st₁ st₂ st₃ : PhysState}
    {φ : Nat → Option Nat} {ext : Nat → Nat}
    {l rc a aNew fuel : Nat} {b : Body} {pb : PhysBody} {v : RVal} {pv : PhysVal}
    (hsim : SimHeap H st φ)
    (hc : H.cell? l = some (.live (rc + 2) .dyn b))
    (hφl : φ l = some a)
    (hcellA : st.cells[a]? = some (.live (rc + 2) pb))
    (hb : Balance H ext [.loc l, v])
    (hv : ValRel φ v pv)
    (hincPhys : st.rcIncList pb.fields = some st₁)
    (hallocPhys : st₁.allocCell (physArrBody (pb.fields ++ [pv])) = (aNew, st₂))
    (hdecPhys : st₂.rcDecList fuel [.ptr a] = some st₃) :
    ∃ H' φ',
      placeCopy H .push [.loc l, v] (b.fields ++ [v]) = .ok (.loc H.size, H') ∧
      SimHeap H' st₃ φ' ∧
      ValRel φ' (.loc H.size) (.ptr aNew) ∧
      Balance H' ext [.loc H.size] ∧
      st₃.cells.length = st.cells.length + 1 ∧
      (∀ k x, k < H.size → φ' k = some x → φ k = some x) ∧
      ReachablePreserved H H' ext ∧
      (∀ k, ReachableFrom H ext (.loc k) → φ' k = φ k) := by
  obtain ⟨pb', _, hcellA', hbody⟩ := hsim.live_at hc hφl
  rw [hcellA] at hcellA'
  simp only [Option.some.injEq, PhysCell.live.injEq] at hcellA'
  obtain ⟨_, rfl⟩ := hcellA'
  have hforPush : List.Forall₂ (ValRel φ) (b.fields ++ [v]) (pb.fields ++ [pv]) :=
    forall₂_append_list hbody.2 (.cons hv .nil)
  obtain ⟨H₁', hincL, hsim₁, hlen₁⟩ := simHeap_incList_backward hsim hbody.2 hincPhys
  have hsz₁ : H₁'.size = H.size := (incList_preserves_cell_body hincL).1
  have hdupV : CanDup H v := by
    cases v with
    | lit _ | ctor0 _ | erased => trivial
    | loc k =>
      have hbk := hb k; simp only [refsIn, ite_true] at hbk
      change 0 < dynCount H k; omega
  have hdupFields : ∀ u ∈ b.fields, CanDup H u := fun u hu => canDup_field hb hc hu
  obtain ⟨H₁'', hincL', hb₁'⟩ := incList_balance hb hdupFields
  rw [hincL] at hincL'; cases hincL'
  have halloc := simHeap_alloc hsim₁ (bodyRel_arrBody hforPush)
  simp only [hallocPhys] at halloc
  obtain ⟨hsim₂, hvalNew, hvalExt, hlen₂⟩ := halloc
  let H₂ := (H₁'.alloc .rc (arrBody (b.fields ++ [v]))).2
  let φ₂ := Function.update φ H₁'.size (some aNew)
  have hbPush : Balance H₁' (fun k => ext k + refsIn k [.loc l]) (b.fields ++ [v]) := by
    intro k
    have h1 := hb₁' k
    simp only [refsIn_append, refsIn] at h1 ⊢
    omega
  have hbAlloc : Balance H₂ (fun k => ext k + refsIn k [.loc l]) [.loc H₁'.size] :=
    balance_alloc hbPush
  have hbDrop : Balance H₂ (fun k => ext k + refsIn k [.loc H₁'.size]) [.loc l] := by
    intro k
    have h := hbAlloc k
    simp only [refsIn] at h ⊢
    omega
  have hvalA₂ : ValRel φ₂ (.loc l) (.ptr a) := hvalExt (.loc l) (.ptr a) hφl
  obtain ⟨H₃, φ₃, hdrop, hsim₃, hb₃ext, hlen₃, hsub₃, hreach₃, _⟩ :=
    simHeap_dropAll_backward hsim₂ hbDrop (.cons hvalA₂ .nil) hdecPhys
  obtain ⟨H₃', hdrop', hplace⟩ := placeCopy_push_cancel hc hincL hdupV
  rw [hdrop] at hdrop'; cases hdrop'
  have hcellH₂ : H₂.cell? H₁'.size = some (.live 1 .dyn (arrBody (b.fields ++ [v]))) := by
    simp [H₂, Heap.alloc, Heap.cell?, Heap.size, AllocPol.mode]
  have hcellH₃ : H₃.cell? H₁'.size = some (.live 1 .dyn (arrBody (b.fields ++ [v]))) :=
    dropAll_preserves_unique_external H₂ [.loc l] hbDrop hcellH₂ (by simp [refsIn]) hdrop
  have hvalRes : ValRel φ₃ (.loc H₁'.size) (.ptr aNew) :=
    hsim₃.valRel_of_submap hsub₃ hvalNew (fun _ he => by cases he; simp [dynCount, hcellH₃])
  have hb₃ : Balance H₃ ext [.loc H₁'.size] := balance_merge_pending hb₃ext
  have hsubLt : ∀ k x, k < H.size → φ₃ k = some x → φ k = some x := by
    intro k x hlt hkx
    have h1 := hsub₃ k x hkx
    rwa [Function.update_of_ne (by omega : k ≠ H₁'.size)] at h1
  have hreach : ReachablePreserved H H₃ ext :=
    (reachablePreserved_incList hincL).trans
      ((ReachablePreserved.alloc H₁' ext _).trans
        (hreach₃.mono_ext (fun k => by omega)))
  have haddr := reachable_addr_preserved hsim hsim₃ hb hsubLt hreach
  have hrEq : (H₁'.alloc .rc (arrBody (b.fields ++ [v]))).1 = .loc H.size :=
    congrArg RVal.loc hsz₁
  exact ⟨H₃, φ₃, hrEq ▸ hplace, hsim₃, hsz₁ ▸ hvalRes, hsz₁ ▸ hb₃,
    by rw [hlen₃, hlen₂, hlen₁], hsubLt, hreach, haddr⟩

/-- Optimized `rt_arr_push` on an empty array: directly allocates `[pv]` with zero increments
and zero decrements. -/
theorem simHeap_push_empty_opt_backward {H : Heap false} {st st' : PhysState}
    {φ : Nat → Option Nat} {ext : Nat → Nat}
    {c : IxCC.Fir.CtorInfo} {v : RVal} {pv : PhysVal} {a : Nat}
    (hsim : SimHeap H st φ)
    (hb : Balance H ext [.ctor0 c, v])
    (hv : ValRel φ v pv)
    (hallocPhys : st.allocCell (physArrBody [pv]) = (a, st')) :
    ∃ H' φ',
      placeCopy H .push [.ctor0 c, v] [v] = .ok (.loc H.size, H') ∧
      SimHeap H' st' φ' ∧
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
  have halloc := simHeap_alloc hsim (bodyRel_arrBody (.cons hv .nil))
  simp only [hallocPhys] at halloc
  obtain ⟨hsim', hvalA, _, hlen'⟩ := halloc
  have hbV : Balance H ext [v] := by simpa [Balance, refsIn] using hb
  have hb' : Balance (H.alloc .rc (arrBody [v])).2 ext [.loc H.size] := balance_alloc hbV
  have hsubLt : ∀ k x, k < H.size → Function.update φ H.size (some a) k = some x → φ k = some x := by
    intro k x hlt hkx
    rwa [Function.update_of_ne (Nat.ne_of_lt hlt)] at hkx
  have hreach := ReachablePreserved.alloc H ext (arrBody [v])
  have haddr := reachable_addr_preserved hsim hsim' hb hsubLt hreach
  exact ⟨(H.alloc .rc (arrBody [v])).2, Function.update φ H.size (some a),
    hplace, hsim', hvalA, hb', hlen', hsubLt, hreach, haddr⟩

/-- Optimized `rt_arr_replicate` for `n = 1` skipping `rcInc`: directly allocates `[pv]`. -/
theorem simHeap_replicate_one_opt_backward {H : Heap false} {st st' : PhysState}
    {φ : Nat → Option Nat} {ext : Nat → Nat}
    {v : RVal} {pv : PhysVal} {a : Nat}
    (hsim : SimHeap H st φ)
    (hb : Balance H ext [v])
    (hv : ValRel φ v pv)
    (hallocPhys : st.allocCell (physArrBody [pv]) = (a, st')) :
    ∃ H' φ',
      placeCopy H .replicate [.lit (.nat 1), v] [v] = .ok (.loc H.size, H') ∧
      SimHeap H' st' φ' ∧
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
  have halloc := simHeap_alloc hsim (bodyRel_arrBody (.cons hv .nil))
  simp only [hallocPhys] at halloc
  obtain ⟨hsim', hvalA, _, hlen'⟩ := halloc
  have hb' : Balance (H.alloc .rc (arrBody [v])).2 ext [.loc H.size] := balance_alloc hb
  have hsubLt : ∀ k x, k < H.size → Function.update φ H.size (some a) k = some x → φ k = some x := by
    intro k x hlt hkx
    rwa [Function.update_of_ne (Nat.ne_of_lt hlt)] at hkx
  have hreach := ReachablePreserved.alloc H ext (arrBody [v])
  have haddr := reachable_addr_preserved hsim hsim' hb hsubLt hreach
  exact ⟨(H.alloc .rc (arrBody [v])).2, Function.update φ H.size (some a),
    hplace, hsim', hvalA, hb', hlen', hsubLt, hreach, haddr⟩

/-- Pre-alloc decrement variant of `simHeap_set_cow_opt_backward` (when `rc > 1` decrements `a`
before allocating the new copy cell). -/
theorem simHeap_set_cow_decFirst_backward {H : Heap false} {st st₁ st₂ st₃ : PhysState}
    {φ : Nat → Option Nat} {ext : Nat → Nat}
    {l rc a aNew idx fuel : Nat} {b : Body} {pb : PhysBody} {v : RVal} {pv : PhysVal}
    (hsim : SimHeap H st φ)
    (hc : H.cell? l = some (.live (rc + 2) .dyn b))
    (hφl : φ l = some a)
    (hcellA : st.cells[a]? = some (.live (rc + 2) pb))
    (hidx : idx < b.fields.length)
    (hb : Balance H ext [.loc l, v])
    (hv : ValRel φ v pv)
    (hincPhys : st.rcIncList (pb.fields.take idx ++ pb.fields.drop (idx + 1)) = some st₁)
    (hdecPhys : st₁.rcDecList fuel [.ptr a] = some st₂)
    (hallocPhys : st₂.allocCell (physArrBody (pb.fields.set idx pv)) = (aNew, st₃)) :
    ∃ H' φ',
      placeCopy H .set [.loc l, .lit (.nat idx), v] (b.fields.set idx v) =
        .ok (.loc H.size, H') ∧
      SimHeap H' st₃ φ' ∧
      ValRel φ' (.loc H.size) (.ptr aNew) ∧
      Balance H' ext [.loc H.size] ∧
      st₃.cells.length = st.cells.length + 1 ∧
      (∀ k x, k < H.size → φ' k = some x → φ k = some x) ∧
      ReachablePreserved H H' ext ∧
      (∀ k, ReachableFrom H ext (.loc k) → φ' k = φ k) := by
  obtain ⟨pb', _, hcellA', hbody⟩ := hsim.live_at hc hφl
  rw [hcellA] at hcellA'
  simp only [Option.some.injEq, PhysCell.live.injEq] at hcellA'
  obtain ⟨_, rfl⟩ := hcellA'
  let other := b.fields.take idx ++ b.fields.drop (idx + 1)
  let pother := pb.fields.take idx ++ pb.fields.drop (idx + 1)
  have hforOther : List.Forall₂ (ValRel φ) other pother :=
    forall₂_append_list (forall₂_take hbody.2 idx) (forall₂_drop hbody.2 (idx + 1))
  have hforSet : List.Forall₂ (ValRel φ) (b.fields.set idx v) (pb.fields.set idx pv) :=
    forall₂_set hbody.2 hv idx
  obtain ⟨H₁', hincL, hsim₁, hlen₁⟩ := simHeap_incList_backward hsim hforOther hincPhys
  obtain ⟨hsz₁, hcb₁, _⟩ := incList_preserves_cell_body hincL
  obtain ⟨rc₁, hrcLe, hc₁⟩ := hcb₁ l (rc + 2) b hc
  obtain ⟨rc₁', rfl⟩ : ∃ r, rc₁ = r + 2 := ⟨rc₁ - 2, by omega⟩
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
  obtain ⟨H₁'', hincL', hb₁'⟩ := incList_balance hb hdupOther
  rw [hincL] at hincL'; cases hincL'
  -- Step 2: decrement shared cell `l` / `a` in place (rc₁' + 2 → rc₁' + 1, so φ stays identical!)
  obtain ⟨pb₁, _, hcellA₁, hbody₁⟩ := hsim₁.live_at hc₁ hφl
  have hst₂Eq : st₂ = ⟨st₁.cells.set a (.live (rc₁' + 1) pb₁)⟩ := by
    cases fuel with
    | zero => simp [PhysState.rcDecList] at hdecPhys
    | succ fuel' =>
      have hne0 : rc₁' + 2 ≠ 0 := by omega
      have hne1 : rc₁' + 2 ≠ 1 := by omega
      simp only [PhysState.rcDecList, hcellA₁, beq_iff_eq, hne0, hne1, ite_false,
        Option.some.injEq] at hdecPhys
      simpa using hdecPhys.symm
  let H₂ := setCell H₁' l (.live (rc₁' + 1) .dyn b)
  have hsim₂ : SimHeap H₂ st₂ φ := hst₂Eq ▸ simHeap_set_rc hsim₁ hc₁ hφl hcellA₁ hbody₁
  have hsz₂ : H₂.size = H.size := (setCell_size H₁' l _).trans hsz₁
  have hlen₂ : st₂.cells.length = st.cells.length := by rw [hst₂Eq]; simpa using hlen₁
  have hbDecPre : Balance H₁' (fun k => ext k + refsIn k (b.fields.set idx v)) [.loc l] := by
    intro k
    have h1 := hb₁' k
    dsimp only [other] at h1
    rw [list_set_eq_take_cons_drop b.fields idx v hidx]
    simp only [refsIn_append, refsIn] at h1 ⊢
    omega
  have hb₂Set : Balance H₂ ext (b.fields.set idx v) :=
    balance_merge_pending (balance_shared hc₁ hbDecPre)
  -- Step 3: allocate new array
  have halloc := simHeap_alloc hsim₂ (bodyRel_arrBody hforSet)
  simp only [hallocPhys] at halloc
  obtain ⟨hsim₃, hvalNew, _, hlen₃⟩ := halloc
  obtain ⟨H₂', hdrop₁, hplace⟩ := placeCopy_set_cancel_decFirst hc hidx hincL hdupV
  have hdropH₁ : dropAll H₁' [.loc l] = some H₂ := by
    have hstep : releaseOne H₁' (.loc l) [] = some (H₂, []) := by simp [releaseOne, hc₁, H₂]
    rw [dropAll_cons_step hstep, dropAll_nil]
  rw [hdropH₁] at hdrop₁; cases hdrop₁
  have hb₃ : Balance (H₂.alloc .rc (arrBody (b.fields.set idx v))).2 ext [.loc H₂.size] :=
    balance_alloc hb₂Set
  have hsubLt : ∀ k x, k < H.size → Function.update φ H₂.size (some aNew) k = some x → φ k = some x := by
    intro k x hlt hkx
    rwa [Function.update_of_ne (by omega : k ≠ H₂.size)] at hkx
  have hreach : ReachablePreserved H (H₂.alloc .rc (arrBody (b.fields.set idx v))).2 ext :=
    (reachablePreserved_incList hincL).trans
      (((ReachablePreserved.dropAll H₁' [.loc l] hbDecPre hdropH₁).mono_ext (fun k => by omega)).trans
        (ReachablePreserved.alloc H₂ ext _))
  have haddr := reachable_addr_preserved hsim hsim₃ hb hsubLt hreach
  have hrEq : (H₂.alloc .rc (arrBody (b.fields.set idx v))).1 = .loc H.size :=
    congrArg RVal.loc hsz₂
  refine ⟨(H₂.alloc .rc (arrBody (b.fields.set idx v))).2, Function.update φ H₂.size (some aNew),
    ?_, hsim₃, hsz₂ ▸ hvalNew, hsz₂ ▸ hb₃, by rw [hlen₃, hlen₂], hsubLt, hreach, haddr⟩
  rw [hplace, ← hrEq]

/-- Pre-alloc decrement variant of `simHeap_push_cow_opt_backward` (when `rc > 1` decrements `a`
before allocating the new copy cell). -/
theorem simHeap_push_cow_decFirst_backward {H : Heap false} {st st₁ st₂ st₃ : PhysState}
    {φ : Nat → Option Nat} {ext : Nat → Nat}
    {l rc a aNew fuel : Nat} {b : Body} {pb : PhysBody} {v : RVal} {pv : PhysVal}
    (hsim : SimHeap H st φ)
    (hc : H.cell? l = some (.live (rc + 2) .dyn b))
    (hφl : φ l = some a)
    (hcellA : st.cells[a]? = some (.live (rc + 2) pb))
    (hb : Balance H ext [.loc l, v])
    (hv : ValRel φ v pv)
    (hincPhys : st.rcIncList pb.fields = some st₁)
    (hdecPhys : st₁.rcDecList fuel [.ptr a] = some st₂)
    (hallocPhys : st₂.allocCell (physArrBody (pb.fields ++ [pv])) = (aNew, st₃)) :
    ∃ H' φ',
      placeCopy H .push [.loc l, v] (b.fields ++ [v]) = .ok (.loc H.size, H') ∧
      SimHeap H' st₃ φ' ∧
      ValRel φ' (.loc H.size) (.ptr aNew) ∧
      Balance H' ext [.loc H.size] ∧
      st₃.cells.length = st.cells.length + 1 ∧
      (∀ k x, k < H.size → φ' k = some x → φ k = some x) ∧
      ReachablePreserved H H' ext ∧
      (∀ k, ReachableFrom H ext (.loc k) → φ' k = φ k) := by
  obtain ⟨pb', _, hcellA', hbody⟩ := hsim.live_at hc hφl
  rw [hcellA] at hcellA'
  simp only [Option.some.injEq, PhysCell.live.injEq] at hcellA'
  obtain ⟨_, rfl⟩ := hcellA'
  have hforPush : List.Forall₂ (ValRel φ) (b.fields ++ [v]) (pb.fields ++ [pv]) :=
    forall₂_append_list hbody.2 (.cons hv .nil)
  obtain ⟨H₁', hincL, hsim₁, hlen₁⟩ := simHeap_incList_backward hsim hbody.2 hincPhys
  obtain ⟨hsz₁, hcb₁, _⟩ := incList_preserves_cell_body hincL
  obtain ⟨rc₁, hrcLe, hc₁⟩ := hcb₁ l (rc + 2) b hc
  obtain ⟨rc₁', rfl⟩ : ∃ r, rc₁ = r + 2 := ⟨rc₁ - 2, by omega⟩
  have hdupV : CanDup H v := by
    cases v with
    | lit _ | ctor0 _ | erased => trivial
    | loc k =>
      have hbk := hb k; simp only [refsIn, ite_true] at hbk
      change 0 < dynCount H k; omega
  have hdupFields : ∀ u ∈ b.fields, CanDup H u := fun u hu => canDup_field hb hc hu
  obtain ⟨H₁'', hincL', hb₁'⟩ := incList_balance hb hdupFields
  rw [hincL] at hincL'; cases hincL'
  obtain ⟨pb₁, _, hcellA₁, hbody₁⟩ := hsim₁.live_at hc₁ hφl
  have hst₂Eq : st₂ = ⟨st₁.cells.set a (.live (rc₁' + 1) pb₁)⟩ := by
    cases fuel with
    | zero => simp [PhysState.rcDecList] at hdecPhys
    | succ fuel' =>
      have hne0 : rc₁' + 2 ≠ 0 := by omega
      have hne1 : rc₁' + 2 ≠ 1 := by omega
      simp only [PhysState.rcDecList, hcellA₁, beq_iff_eq, hne0, hne1, ite_false,
        Option.some.injEq] at hdecPhys
      simpa using hdecPhys.symm
  let H₂ := setCell H₁' l (.live (rc₁' + 1) .dyn b)
  have hsim₂ : SimHeap H₂ st₂ φ := hst₂Eq ▸ simHeap_set_rc hsim₁ hc₁ hφl hcellA₁ hbody₁
  have hsz₂ : H₂.size = H.size := (setCell_size H₁' l _).trans hsz₁
  have hlen₂ : st₂.cells.length = st.cells.length := by rw [hst₂Eq]; simpa using hlen₁
  have hbDecPre : Balance H₁' (fun k => ext k + refsIn k (b.fields ++ [v])) [.loc l] := by
    intro k
    have h1 := hb₁' k
    simp only [refsIn_append, refsIn] at h1 ⊢
    omega
  have hb₂Push : Balance H₂ ext (b.fields ++ [v]) :=
    balance_merge_pending (balance_shared hc₁ hbDecPre)
  have halloc := simHeap_alloc hsim₂ (bodyRel_arrBody hforPush)
  simp only [hallocPhys] at halloc
  obtain ⟨hsim₃, hvalNew, _, hlen₃⟩ := halloc
  obtain ⟨H₂', hdrop₁, hplace⟩ := placeCopy_push_cancel_decFirst hc hincL hdupV
  have hdropH₁ : dropAll H₁' [.loc l] = some H₂ := by
    have hstep : releaseOne H₁' (.loc l) [] = some (H₂, []) := by simp [releaseOne, hc₁, H₂]
    rw [dropAll_cons_step hstep, dropAll_nil]
  rw [hdropH₁] at hdrop₁; cases hdrop₁
  have hb₃ : Balance (H₂.alloc .rc (arrBody (b.fields ++ [v]))).2 ext [.loc H₂.size] :=
    balance_alloc hb₂Push
  have hsubLt : ∀ k x, k < H.size → Function.update φ H₂.size (some aNew) k = some x → φ k = some x := by
    intro k x hlt hkx
    rwa [Function.update_of_ne (by omega : k ≠ H₂.size)] at hkx
  have hreach : ReachablePreserved H (H₂.alloc .rc (arrBody (b.fields ++ [v]))).2 ext :=
    (reachablePreserved_incList hincL).trans
      (((ReachablePreserved.dropAll H₁' [.loc l] hbDecPre hdropH₁).mono_ext (fun k => by omega)).trans
        (ReachablePreserved.alloc H₂ ext _))
  have haddr := reachable_addr_preserved hsim hsim₃ hb hsubLt hreach
  have hrEq : (H₂.alloc .rc (arrBody (b.fields ++ [v]))).1 = .loc H.size :=
    congrArg RVal.loc hsz₂
  refine ⟨(H₂.alloc .rc (arrBody (b.fields ++ [v]))).2, Function.update φ H₂.size (some aNew),
    ?_, hsim₃, hsz₂ ▸ hvalNew, hsz₂ ▸ hb₃, by rw [hlen₃, hlen₂], hsubLt, hreach, haddr⟩
  rw [hplace, ← hrEq]

/-- Pre-alloc decrement variant for copy-on-write `rt_arr_pop` (`rc > 1`). -/
theorem simHeap_pop_cow_decFirst_backward {H : Heap false} {st st₁ st₂ st₃ : PhysState}
    {φ : Nat → Option Nat} {ext : Nat → Nat}
    {l rc a aNew fuel : Nat} {b : Body} {pb : PhysBody}
    (hsim : SimHeap H st φ)
    (hc : H.cell? l = some (.live (rc + 2) .dyn b))
    (hφl : φ l = some a)
    (hcellA : st.cells[a]? = some (.live (rc + 2) pb))
    (hb : Balance H ext [.loc l])
    (hincPhys : st.rcIncList pb.fields.dropLast = some st₁)
    (hdecPhys : st₁.rcDecList fuel [.ptr a] = some st₂)
    (hallocPhys : st₂.allocCell (physArrBody pb.fields.dropLast) = (aNew, st₃)) :
    ∃ H' φ',
      placeCopy H .pop [.loc l] b.fields.dropLast = .ok (.loc H.size, H') ∧
      SimHeap H' st₃ φ' ∧
      ValRel φ' (.loc H.size) (.ptr aNew) ∧
      Balance H' ext [.loc H.size] ∧
      st₃.cells.length = st.cells.length + 1 ∧
      (∀ k x, k < H.size → φ' k = some x → φ k = some x) ∧
      ReachablePreserved H H' ext ∧
      (∀ k, ReachableFrom H ext (.loc k) → φ' k = φ k) := by
  obtain ⟨pb', _, hcellA', hbody⟩ := hsim.live_at hc hφl
  rw [hcellA] at hcellA'
  simp only [Option.some.injEq, PhysCell.live.injEq] at hcellA'
  obtain ⟨_, rfl⟩ := hcellA'
  have hforDrop : List.Forall₂ (ValRel φ) b.fields.dropLast pb.fields.dropLast := by
    rw [List.dropLast_eq_take, List.dropLast_eq_take, hbody.2.length_eq]
    exact forall₂_take hbody.2 _
  obtain ⟨H₁', hincL, hsim₁, hlen₁⟩ := simHeap_incList_backward hsim hforDrop hincPhys
  obtain ⟨hsz₁, hcb₁, _⟩ := incList_preserves_cell_body hincL
  obtain ⟨rc₁, hrcLe, hc₁⟩ := hcb₁ l (rc + 2) b hc
  obtain ⟨rc₁', rfl⟩ : ∃ r, rc₁ = r + 2 := ⟨rc₁ - 2, by omega⟩
  have hdupDrop : ∀ u ∈ b.fields.dropLast, CanDup H u :=
    fun u hu => canDup_field hb hc (List.dropLast_subset _ hu)
  obtain ⟨H₁'', hincL', hb₁'⟩ := incList_balance hb hdupDrop
  rw [hincL] at hincL'; cases hincL'
  obtain ⟨pb₁, _, hcellA₁, hbody₁⟩ := hsim₁.live_at hc₁ hφl
  have hst₂Eq : st₂ = ⟨st₁.cells.set a (.live (rc₁' + 1) pb₁)⟩ := by
    cases fuel with
    | zero => simp [PhysState.rcDecList] at hdecPhys
    | succ fuel' =>
      have hne0 : rc₁' + 2 ≠ 0 := by omega
      have hne1 : rc₁' + 2 ≠ 1 := by omega
      simp only [PhysState.rcDecList, hcellA₁, beq_iff_eq, hne0, hne1, ite_false,
        Option.some.injEq] at hdecPhys
      simpa using hdecPhys.symm
  let H₂ := setCell H₁' l (.live (rc₁' + 1) .dyn b)
  have hsim₂ : SimHeap H₂ st₂ φ := hst₂Eq ▸ simHeap_set_rc hsim₁ hc₁ hφl hcellA₁ hbody₁
  have hsz₂ : H₂.size = H.size := (setCell_size H₁' l _).trans hsz₁
  have hlen₂ : st₂.cells.length = st.cells.length := by rw [hst₂Eq]; simpa using hlen₁
  have hbDecPre : Balance H₁' (fun k => ext k + refsIn k b.fields.dropLast) [.loc l] := by
    intro k
    have h1 := hb₁' k
    simp only [refsIn_append, refsIn] at h1 ⊢
    omega
  have hb₂Drop : Balance H₂ ext b.fields.dropLast :=
    balance_merge_pending (balance_shared hc₁ hbDecPre)
  have halloc := simHeap_alloc hsim₂ (bodyRel_arrBody hforDrop)
  simp only [hallocPhys] at halloc
  obtain ⟨hsim₃, hvalNew, _, hlen₃⟩ := halloc
  obtain ⟨H₂', hdrop₁, hplace⟩ := placeCopy_pop_decFirst hc hincL
  have hdropH₁ : dropAll H₁' [.loc l] = some H₂ := by
    have hstep : releaseOne H₁' (.loc l) [] = some (H₂, []) := by simp [releaseOne, hc₁, H₂]
    rw [dropAll_cons_step hstep, dropAll_nil]
  rw [hdropH₁] at hdrop₁; cases hdrop₁
  have hb₃ : Balance (H₂.alloc .rc (arrBody b.fields.dropLast)).2 ext [.loc H₂.size] :=
    balance_alloc hb₂Drop
  have hsubLt : ∀ k x, k < H.size → Function.update φ H₂.size (some aNew) k = some x → φ k = some x := by
    intro k x hlt hkx
    rwa [Function.update_of_ne (by omega : k ≠ H₂.size)] at hkx
  have hreach : ReachablePreserved H (H₂.alloc .rc (arrBody b.fields.dropLast)).2 ext :=
    (reachablePreserved_incList hincL).trans
      (((ReachablePreserved.dropAll H₁' [.loc l] hbDecPre hdropH₁).mono_ext (fun k => by omega)).trans
        (ReachablePreserved.alloc H₂ ext _))
  have haddr := reachable_addr_preserved hsim hsim₃ hb hsubLt hreach
  have hrEq : (H₂.alloc .rc (arrBody b.fields.dropLast)).1 = .loc H.size :=
    congrArg RVal.loc hsz₂
  refine ⟨(H₂.alloc .rc (arrBody b.fields.dropLast)).2, Function.update φ H₂.size (some aNew),
    ?_, hsim₃, hsz₂ ▸ hvalNew, hsz₂ ▸ hb₃, by rw [hlen₃, hlen₂], hsubLt, hreach, haddr⟩
  rw [hplace, ← hrEq]

/-- Write-first variant of copy-on-write `rt_arr_set` (`rc > 1`):
writes `Live(rc + 1, pb)` at `a` first, then increments `pb.fields.take idx ++ pb.fields.drop (idx + 1)`,
then allocates `physArrBody (pb.fields.set idx pv)` — matching `Runtime.lean`'s `fn_arr_set` 1-for-1. -/
theorem simHeap_set_cow_writeFirst_backward {H : Heap false} {st st₂ st₃ : PhysState}
    {φ : Nat → Option Nat} {ext : Nat → Nat}
    {l rc a aNew idx : Nat} {b : Body} {pb : PhysBody} {v : RVal} {pv : PhysVal}
    (hsim : SimHeap H st φ)
    (hc : H.cell? l = some (.live (rc + 2) .dyn b))
    (hφl : φ l = some a)
    (hcellA : st.cells[a]? = some (.live (rc + 2) pb))
    (hidx : idx < b.fields.length)
    (hb : Balance H ext [.loc l, v])
    (hv : ValRel φ v pv)
    (hincPhys : (PhysState.mk (st.cells.set a (.live (rc + 1) pb))).rcIncList
      (pb.fields.take idx ++ pb.fields.drop (idx + 1)) = some st₂)
    (hallocPhys : st₂.allocCell (physArrBody (pb.fields.set idx pv)) = (aNew, st₃)) :
    ∃ H' φ',
      placeCopy H .set [.loc l, .lit (.nat idx), v] (b.fields.set idx v) =
        .ok (.loc H.size, H') ∧
      SimHeap H' st₃ φ' ∧
      ValRel φ' (.loc H.size) (.ptr aNew) ∧
      Balance H' ext [.loc H.size] ∧
      st₃.cells.length = st.cells.length + 1 ∧
      (∀ k x, k < H.size → φ' k = some x → φ k = some x) ∧
      ReachablePreserved H H' ext ∧
      (∀ k, ReachableFrom H ext (.loc k) → φ' k = φ k) := by
  obtain ⟨pb', _, hcellA', hbody⟩ := hsim.live_at hc hφl
  rw [hcellA] at hcellA'
  simp only [Option.some.injEq, PhysCell.live.injEq] at hcellA'
  obtain ⟨_, rfl⟩ := hcellA'
  let other := b.fields.take idx ++ b.fields.drop (idx + 1)
  let pother := pb.fields.take idx ++ pb.fields.drop (idx + 1)
  have hforOther : List.Forall₂ (ValRel φ) other pother :=
    forall₂_append_list (forall₂_take hbody.2 idx) (forall₂_drop hbody.2 (idx + 1))
  have hforSet : List.Forall₂ (ValRel φ) (b.fields.set idx v) (pb.fields.set idx pv) :=
    forall₂_set hbody.2 hv idx
  let st₁ : PhysState := ⟨st.cells.set a (.live (rc + 1) pb)⟩
  have hsim₁ : SimHeap (setCell H l (.live (rc + 1) .dyn b)) st₁ φ :=
    simHeap_set_rc hsim hc hφl hcellA hbody
  obtain ⟨H₂, hincDec, hsim₂, hlen₂⟩ := simHeap_incList_backward hsim₁ hforOther hincPhys
  obtain ⟨H₁', rc₁', hincL, hc₁, rfl⟩ := incList_setCell_dec_comm_bwd hc hincDec
  let H₂ := setCell H₁' l (.live (rc₁' + 1) .dyn b)
  have hsz₁ : H₁'.size = H.size := (incList_preserves_cell_body hincL).1
  have hsz₂ : H₂.size = H.size := (setCell_size H₁' l _).trans hsz₁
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
  obtain ⟨H₁'', hincL', hb₁'⟩ := incList_balance hb hdupOther
  rw [hincL] at hincL'; cases hincL'
  have hbDecPre : Balance H₁' (fun k => ext k + refsIn k (b.fields.set idx v)) [.loc l] := by
    intro k
    have h1 := hb₁' k
    dsimp only [other] at h1
    rw [list_set_eq_take_cons_drop b.fields idx v hidx]
    simp only [refsIn_append, refsIn] at h1 ⊢
    omega
  have hb₂Set : Balance H₂ ext (b.fields.set idx v) :=
    balance_merge_pending (balance_shared hc₁ hbDecPre)
  have halloc := simHeap_alloc hsim₂ (bodyRel_arrBody hforSet)
  simp only [hallocPhys] at halloc
  obtain ⟨hsim₃, hvalNew, _, hlen₃⟩ := halloc
  obtain ⟨H₂', hdrop₁, hplace⟩ := placeCopy_set_cancel_decFirst hc hidx hincL hdupV
  have hdropH₁ : dropAll H₁' [.loc l] = some H₂ := by
    have hstep : releaseOne H₁' (.loc l) [] = some (H₂, []) := by simp [releaseOne, hc₁, H₂]
    rw [dropAll_cons_step hstep, dropAll_nil]
  rw [hdropH₁] at hdrop₁; cases hdrop₁
  have hb₃ : Balance (H₂.alloc .rc (arrBody (b.fields.set idx v))).2 ext [.loc H₂.size] :=
    balance_alloc hb₂Set
  have hsubLt : ∀ k x, k < H.size → Function.update φ H₂.size (some aNew) k = some x → φ k = some x := by
    intro k x hlt hkx
    rwa [Function.update_of_ne (by omega : k ≠ H₂.size)] at hkx
  have hreach : ReachablePreserved H (H₂.alloc .rc (arrBody (b.fields.set idx v))).2 ext :=
    (reachablePreserved_incList hincL).trans
      (((ReachablePreserved.dropAll H₁' [.loc l] hbDecPre hdropH₁).mono_ext (fun k => by omega)).trans
        (ReachablePreserved.alloc H₂ ext _))
  have haddr := reachable_addr_preserved hsim hsim₃ hb hsubLt hreach
  have hrEq : (H₂.alloc .rc (arrBody (b.fields.set idx v))).1 = .loc H.size :=
    congrArg RVal.loc hsz₂
  refine ⟨(H₂.alloc .rc (arrBody (b.fields.set idx v))).2, Function.update φ H₂.size (some aNew),
    ?_, hsim₃, hsz₂ ▸ hvalNew, hsz₂ ▸ hb₃, by rw [hlen₃, hlen₂]; simp [st₁],
    hsubLt, hreach, haddr⟩
  rw [hplace, ← hrEq]

/-- Write-first variant of copy-on-write `rt_arr_push` (`rc > 1`):
writes `Live(rc + 1, pb)` at `a` first, then increments `pb.fields`, then allocates
`physArrBody (pb.fields ++ [pv])` — matching `Runtime.lean`'s `fn_arr_push` 1-for-1. -/
theorem simHeap_push_cow_writeFirst_backward {H : Heap false} {st st₂ st₃ : PhysState}
    {φ : Nat → Option Nat} {ext : Nat → Nat}
    {l rc a aNew : Nat} {b : Body} {pb : PhysBody} {v : RVal} {pv : PhysVal}
    (hsim : SimHeap H st φ)
    (hc : H.cell? l = some (.live (rc + 2) .dyn b))
    (hφl : φ l = some a)
    (hcellA : st.cells[a]? = some (.live (rc + 2) pb))
    (hb : Balance H ext [.loc l, v])
    (hv : ValRel φ v pv)
    (hincPhys : (PhysState.mk (st.cells.set a (.live (rc + 1) pb))).rcIncList pb.fields = some st₂)
    (hallocPhys : st₂.allocCell (physArrBody (pb.fields ++ [pv])) = (aNew, st₃)) :
    ∃ H' φ',
      placeCopy H .push [.loc l, v] (b.fields ++ [v]) = .ok (.loc H.size, H') ∧
      SimHeap H' st₃ φ' ∧
      ValRel φ' (.loc H.size) (.ptr aNew) ∧
      Balance H' ext [.loc H.size] ∧
      st₃.cells.length = st.cells.length + 1 ∧
      (∀ k x, k < H.size → φ' k = some x → φ k = some x) ∧
      ReachablePreserved H H' ext ∧
      (∀ k, ReachableFrom H ext (.loc k) → φ' k = φ k) := by
  obtain ⟨pb', _, hcellA', hbody⟩ := hsim.live_at hc hφl
  rw [hcellA] at hcellA'
  simp only [Option.some.injEq, PhysCell.live.injEq] at hcellA'
  obtain ⟨_, rfl⟩ := hcellA'
  have hforPush : List.Forall₂ (ValRel φ) (b.fields ++ [v]) (pb.fields ++ [pv]) :=
    forall₂_append_list hbody.2 (.cons hv .nil)
  let st₁ : PhysState := ⟨st.cells.set a (.live (rc + 1) pb)⟩
  have hsim₁ : SimHeap (setCell H l (.live (rc + 1) .dyn b)) st₁ φ :=
    simHeap_set_rc hsim hc hφl hcellA hbody
  obtain ⟨H₂, hincDec, hsim₂, hlen₂⟩ := simHeap_incList_backward hsim₁ hbody.2 hincPhys
  obtain ⟨H₁', rc₁', hincL, hc₁, rfl⟩ := incList_setCell_dec_comm_bwd hc hincDec
  let H₂ := setCell H₁' l (.live (rc₁' + 1) .dyn b)
  have hsz₁ : H₁'.size = H.size := (incList_preserves_cell_body hincL).1
  have hsz₂ : H₂.size = H.size := (setCell_size H₁' l _).trans hsz₁
  have hdupV : CanDup H v := by
    cases v with
    | lit _ | ctor0 _ | erased => trivial
    | loc k =>
      have hbk := hb k; simp only [refsIn, ite_true] at hbk
      change 0 < dynCount H k; omega
  have hdupFields : ∀ u ∈ b.fields, CanDup H u := fun u hu => canDup_field hb hc hu
  obtain ⟨H₁'', hincL', hb₁'⟩ := incList_balance hb hdupFields
  rw [hincL] at hincL'; cases hincL'
  have hbDecPre : Balance H₁' (fun k => ext k + refsIn k (b.fields ++ [v])) [.loc l] := by
    intro k
    have h1 := hb₁' k
    simp only [refsIn_append, refsIn] at h1 ⊢
    omega
  have hb₂Push : Balance H₂ ext (b.fields ++ [v]) :=
    balance_merge_pending (balance_shared hc₁ hbDecPre)
  have halloc := simHeap_alloc hsim₂ (bodyRel_arrBody hforPush)
  simp only [hallocPhys] at halloc
  obtain ⟨hsim₃, hvalNew, _, hlen₃⟩ := halloc
  obtain ⟨H₂', hdrop₁, hplace⟩ := placeCopy_push_cancel_decFirst hc hincL hdupV
  have hdropH₁ : dropAll H₁' [.loc l] = some H₂ := by
    have hstep : releaseOne H₁' (.loc l) [] = some (H₂, []) := by simp [releaseOne, hc₁, H₂]
    rw [dropAll_cons_step hstep, dropAll_nil]
  rw [hdropH₁] at hdrop₁; cases hdrop₁
  have hb₃ : Balance (H₂.alloc .rc (arrBody (b.fields ++ [v]))).2 ext [.loc H₂.size] :=
    balance_alloc hb₂Push
  have hsubLt : ∀ k x, k < H.size → Function.update φ H₂.size (some aNew) k = some x → φ k = some x := by
    intro k x hlt hkx
    rwa [Function.update_of_ne (by omega : k ≠ H₂.size)] at hkx
  have hreach : ReachablePreserved H (H₂.alloc .rc (arrBody (b.fields ++ [v]))).2 ext :=
    (reachablePreserved_incList hincL).trans
      (((ReachablePreserved.dropAll H₁' [.loc l] hbDecPre hdropH₁).mono_ext (fun k => by omega)).trans
        (ReachablePreserved.alloc H₂ ext _))
  have haddr := reachable_addr_preserved hsim hsim₃ hb hsubLt hreach
  have hrEq : (H₂.alloc .rc (arrBody (b.fields ++ [v]))).1 = .loc H.size :=
    congrArg RVal.loc hsz₂
  refine ⟨(H₂.alloc .rc (arrBody (b.fields ++ [v]))).2, Function.update φ H₂.size (some aNew),
    ?_, hsim₃, hsz₂ ▸ hvalNew, hsz₂ ▸ hb₃, by rw [hlen₃, hlen₂]; simp [st₁],
    hsubLt, hreach, haddr⟩
  rw [hplace, ← hrEq]

/-- Write-first variant of copy-on-write `rt_arr_pop` (`rc > 1`):
writes `Live(rc + 1, pb)` at `a` first, then increments `pb.fields.dropLast`, then allocates
`physArrBody pb.fields.dropLast` — matching `Runtime.lean`'s `fn_arr_pop` 1-for-1. -/
theorem simHeap_pop_cow_writeFirst_backward {H : Heap false} {st st₂ st₃ : PhysState}
    {φ : Nat → Option Nat} {ext : Nat → Nat}
    {l rc a aNew : Nat} {b : Body} {pb : PhysBody}
    (hsim : SimHeap H st φ)
    (hc : H.cell? l = some (.live (rc + 2) .dyn b))
    (hφl : φ l = some a)
    (hcellA : st.cells[a]? = some (.live (rc + 2) pb))
    (hb : Balance H ext [.loc l])
    (hincPhys : (PhysState.mk (st.cells.set a (.live (rc + 1) pb))).rcIncList
      pb.fields.dropLast = some st₂)
    (hallocPhys : st₂.allocCell (physArrBody pb.fields.dropLast) = (aNew, st₃)) :
    ∃ H' φ',
      placeCopy H .pop [.loc l] b.fields.dropLast = .ok (.loc H.size, H') ∧
      SimHeap H' st₃ φ' ∧
      ValRel φ' (.loc H.size) (.ptr aNew) ∧
      Balance H' ext [.loc H.size] ∧
      st₃.cells.length = st.cells.length + 1 ∧
      (∀ k x, k < H.size → φ' k = some x → φ k = some x) ∧
      ReachablePreserved H H' ext ∧
      (∀ k, ReachableFrom H ext (.loc k) → φ' k = φ k) := by
  obtain ⟨pb', _, hcellA', hbody⟩ := hsim.live_at hc hφl
  rw [hcellA] at hcellA'
  simp only [Option.some.injEq, PhysCell.live.injEq] at hcellA'
  obtain ⟨_, rfl⟩ := hcellA'
  have hforDrop : List.Forall₂ (ValRel φ) b.fields.dropLast pb.fields.dropLast := by
    rw [List.dropLast_eq_take, List.dropLast_eq_take, hbody.2.length_eq]
    exact forall₂_take hbody.2 _
  let st₁ : PhysState := ⟨st.cells.set a (.live (rc + 1) pb)⟩
  have hsim₁ : SimHeap (setCell H l (.live (rc + 1) .dyn b)) st₁ φ :=
    simHeap_set_rc hsim hc hφl hcellA hbody
  obtain ⟨H₂, hincDec, hsim₂, hlen₂⟩ := simHeap_incList_backward hsim₁ hforDrop hincPhys
  obtain ⟨H₁', rc₁', hincL, hc₁, rfl⟩ := incList_setCell_dec_comm_bwd hc hincDec
  let H₂ := setCell H₁' l (.live (rc₁' + 1) .dyn b)
  have hsz₁ : H₁'.size = H.size := (incList_preserves_cell_body hincL).1
  have hsz₂ : H₂.size = H.size := (setCell_size H₁' l _).trans hsz₁
  have hdupDrop : ∀ u ∈ b.fields.dropLast, CanDup H u :=
    fun u hu => canDup_field hb hc (List.dropLast_subset _ hu)
  obtain ⟨H₁'', hincL', hb₁'⟩ := incList_balance hb hdupDrop
  rw [hincL] at hincL'; cases hincL'
  have hbDecPre : Balance H₁' (fun k => ext k + refsIn k b.fields.dropLast) [.loc l] := by
    intro k
    have h1 := hb₁' k
    simp only [refsIn_append, refsIn] at h1 ⊢
    omega
  have hb₂Drop : Balance H₂ ext b.fields.dropLast :=
    balance_merge_pending (balance_shared hc₁ hbDecPre)
  have halloc := simHeap_alloc hsim₂ (bodyRel_arrBody hforDrop)
  simp only [hallocPhys] at halloc
  obtain ⟨hsim₃, hvalNew, _, hlen₃⟩ := halloc
  obtain ⟨H₂', hdrop₁, hplace⟩ := placeCopy_pop_decFirst hc hincL
  have hdropH₁ : dropAll H₁' [.loc l] = some H₂ := by
    have hstep : releaseOne H₁' (.loc l) [] = some (H₂, []) := by simp [releaseOne, hc₁, H₂]
    rw [dropAll_cons_step hstep, dropAll_nil]
  rw [hdropH₁] at hdrop₁; cases hdrop₁
  have hb₃ : Balance (H₂.alloc .rc (arrBody b.fields.dropLast)).2 ext [.loc H₂.size] :=
    balance_alloc hb₂Drop
  have hsubLt : ∀ k x, k < H.size → Function.update φ H₂.size (some aNew) k = some x → φ k = some x := by
    intro k x hlt hkx
    rwa [Function.update_of_ne (by omega : k ≠ H₂.size)] at hkx
  have hreach : ReachablePreserved H (H₂.alloc .rc (arrBody b.fields.dropLast)).2 ext :=
    (reachablePreserved_incList hincL).trans
      (((ReachablePreserved.dropAll H₁' [.loc l] hbDecPre hdropH₁).mono_ext (fun k => by omega)).trans
        (ReachablePreserved.alloc H₂ ext _))
  have haddr := reachable_addr_preserved hsim hsim₃ hb hsubLt hreach
  have hrEq : (H₂.alloc .rc (arrBody b.fields.dropLast)).1 = .loc H.size :=
    congrArg RVal.loc hsz₂
  refine ⟨(H₂.alloc .rc (arrBody b.fields.dropLast)).2, Function.update φ H₂.size (some aNew),
    ?_, hsim₃, hsz₂ ▸ hvalNew, hsz₂ ▸ hb₃, by rw [hlen₃, hlen₂]; simp [st₁],
    hsubLt, hreach, haddr⟩
  rw [hplace, ← hrEq]

/-! ## 14. Physical Value Model Correspondence (`simHeap_arr_asArr`, `simHeap_arr_asList`) -/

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
  · intro h; induction h with
    | nil => exact .nil
    | cons hab _ ih => exact .cons hab ih
  · intro h; induction h with
    | nil => exact .nil
    | cons hab _ ih => exact .cons hab ih

/-- Exact bidirectional correspondence between reading an array from `Own.Heap false`
(`RVal.asArr`) and from `PhysState` (`PhysVal.asArr`) under `SimHeap` and `ValRel`. -/
theorem simHeap_arr_asArr {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {v : RVal} {pv : PhysVal}
    (hsim : SimHeap H st φ) (hv : ValRel φ v pv) :
    (∀ fs, v.asArr H = some fs →
      ∃ pfs, pv.asArr st = some pfs ∧ List.Forall₂ (ValRel φ) fs pfs) ∧
    (∀ pfs, pv.asArr st = some pfs →
      ∃ fs, v.asArr H = some fs ∧ List.Forall₂ (ValRel φ) fs pfs) := by
  constructor
  · intro fs h
    cases v with
    | lit _ | erased => simp [RVal.asArr] at h
    | ctor0 c =>
      have hpv : pv = .imm (.ctor0 c) := hv.imm_eq rfl
      subst hpv
      simp only [RVal.asArr] at h
      split at h
      · next hc =>
        simp only [Option.some.injEq] at h; subst h
        exact ⟨[], by simp [PhysVal.asArr, hc], .nil⟩
      · cases h
    | loc l =>
      obtain ⟨a, rfl, hφl⟩ := ValRel.loc_iff.mp hv
      obtain ⟨rc, b, hc⟩ := hsim.only_live_mapped l a hφl
      obtain ⟨pb, _, hcell, hctor, hfields⟩ := hsim.live_at hc hφl
      simp only [RVal.asArr, hc] at h
      split at h
      · next hkey =>
        simp only [Option.some.injEq] at h; subst h
        exact ⟨pb.fields, by simp [PhysVal.asArr, hcell, hctor, hkey], hfields⟩
      · cases h
  · intro pfs h
    cases pv with
    | imm w =>
      cases w with
      | lit _ | erased | loc _ => simp [PhysVal.asArr] at h
      | ctor0 c =>
        have hvEq : v = .ctor0 c := by
          cases v <;> simp [ValRel] at hv
          exact congrArg RVal.ctor0 hv.symm
        subst hvEq
        simp only [PhysVal.asArr] at h
        split at h
        · next hc =>
          simp only [Option.some.injEq] at h; subst h
          exact ⟨[], by simp [RVal.asArr, hc], .nil⟩
        · cases h
    | ptr a =>
      have hvLoc : ∃ l, v = .loc l ∧ φ l = some a := by
        cases v <;> simp [ValRel] at hv
        exact ⟨_, rfl, hv⟩
      obtain ⟨l, rfl, hφl⟩ := hvLoc
      obtain ⟨rc, b, hc⟩ := hsim.only_live_mapped l a hφl
      obtain ⟨pb, _, hcell, hctor, hfields⟩ := hsim.live_at hc hφl
      simp only [PhysVal.asArr, hcell] at h
      split at h
      · next hkey =>
        simp only [Option.some.injEq] at h; subst h
        exact ⟨b.fields, by simp [RVal.asArr, hc, ← hctor, hkey], hfields⟩
      · cases h

private theorem forall₂_pair_left {α β : Type} {R : α → β → Prop} {a₁ a₂ : α} {ys : List β}
    (h : List.Forall₂ R [a₁, a₂] ys) : ∃ b₁ b₂, ys = [b₁, b₂] ∧ R a₁ b₁ ∧ R a₂ b₂ := by
  cases h with
  | cons h1 hrest =>
    cases hrest with
    | cons h2 hnil =>
      cases hnil with
      | nil => exact ⟨_, _, rfl, h1, h2⟩

private theorem forall₂_pair_right {α β : Type} {R : α → β → Prop} {xs : List α} {b₁ b₂ : β}
    (h : List.Forall₂ R xs [b₁, b₂]) : ∃ a₁ a₂, xs = [a₁, a₂] ∧ R a₁ b₁ ∧ R a₂ b₂ := by
  cases h with
  | cons h1 hrest =>
    cases hrest with
    | cons h2 hnil =>
      cases hnil with
      | nil => exact ⟨_, _, rfl, h1, h2⟩

/-- Fuel-indexed bidirectional correspondence between `RVal.asListAux` and `PhysVal.asListAux`
(requires NO `HeapOk`). -/
theorem simHeap_arr_asListAux {nilC consC : IxCC.Fir.CtorInfo}
    {H : Heap false} {st : PhysState} {φ : Nat → Option Nat}
    (hsim : SimHeap H st φ) :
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
        obtain ⟨rc, b, hc⟩ := hsim.only_live_mapped l a hφl
        obtain ⟨pb, _, hcell, hctor, hfields⟩ := hsim.live_at hc hφl
        simp only [RVal.asListAux, hc] at h
        have hlenEq : b.fields.length = pb.fields.length := hfields.length_eq
        have hemptyIff : b.fields.isEmpty = pb.fields.isEmpty := by
          cases hb0 : b.fields <;> cases hpb0 : pb.fields <;> simp_all
        split at h
        · next hnil =>
          cases h
          exact ⟨[], by simp [PhysVal.asListAux, hcell, hctor, ← hemptyIff, hnil], .nil⟩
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
                    obtain ⟨pfs', hpfs', hfor'⟩ :=
                      (simHeap_arr_asListAux hsim k htl).1 fs' hfs'
                    refine ⟨phd :: pfs', ?_, .cons hhd hfor'⟩
                    simp [PhysVal.asListAux, hcell, hctor, hcons, hpbf, hpfs']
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
          cases v <;> simp [ValRel] at hv
          exact ⟨_, rfl, hv⟩
        obtain ⟨l, rfl, hφl⟩ := hvLoc
        obtain ⟨rc, b, hc⟩ := hsim.only_live_mapped l a hφl
        obtain ⟨pb, _, hcell, hctor, hfields⟩ := hsim.live_at hc hφl
        simp only [PhysVal.asListAux, hcell] at h
        have hlenEq : b.fields.length = pb.fields.length := hfields.length_eq
        have hemptyIff : b.fields.isEmpty = pb.fields.isEmpty := by
          cases hb0 : b.fields <;> cases hpb0 : pb.fields <;> simp_all
        split at h
        · next hnil =>
          cases h
          exact ⟨[], by simp [RVal.asListAux, hc, ← hctor, hemptyIff, hnil], .nil⟩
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
                    obtain ⟨fs', hfs', hfor'⟩ :=
                      (simHeap_arr_asListAux hsim k htl).2 pfs' hpfs'
                    refine ⟨hd :: fs', ?_, .cons hhd hfor'⟩
                    simp [RVal.asListAux, hc, ← hctor, hcons, hbf, hfs']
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

/-- Every finite boxed list spine starting at a `ValRel`-mapped root in a `HeapOk` heap visits
a strictly decreasing (`Nodup`) sequence of mapped dynamic cells, so its length is bounded by
both `H.size` and `st.cells.length`. -/
private theorem asListAux_visited_of_heapOk {nilC consC : IxCC.Fir.CtorInfo}
    {H : Heap false} {st : PhysState} {φ : Nat → Option Nat}
    (hsim : SimHeap H st φ) (hok : HeapOk H) :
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
      obtain ⟨rc, b, hc⟩ := hsim.only_live_mapped l a hφl
      obtain ⟨pb, _, _, _, hfields⟩ := hsim.live_at hc hφl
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

/-- Any `asListAux` derivation at arbitrary fuel `k` on a `ValRel`-mapped root in a `HeapOk` heap
implies `RVal.asList` (at fuel `H.size + 1`) AND `PhysVal.asList` (at fuel `st.cells.length + 1`). -/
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

/-- Any `asListAux` derivation at arbitrary fuel `k` on a `ValRel`-mapped root in a `HeapOk` heap
implies `RVal.asList` (at fuel `H.size + 1`) AND `PhysVal.asList` (at fuel `st.cells.length + 1`). -/
theorem simHeap_arr_asList_of_aux {nilC consC : IxCC.Fir.CtorInfo}
    {H : Heap false} {st : PhysState} {φ : Nat → Option Nat}
    {k : Nat} {v : RVal} {pv : PhysVal} {fs : List RVal}
    (hsim : SimHeap H st φ) (hok : HeapOk H) (hv : ValRel φ v pv)
    (haux : RVal.asListAux nilC consC H k v = some fs) :
    v.asList nilC consC H = some fs ∧
    ∃ pfs, pv.asList nilC consC st = some pfs ∧ List.Forall₂ (ValRel φ) fs pfs := by
  obtain ⟨vis, hnd, hmap, _, _, hrun⟩ := asListAux_visited_of_heapOk hsim hok k hv haux
  have hltH : ∀ x ∈ vis, x < H.size := by
    intro x hx
    obtain ⟨ax, hφx⟩ := hmap x hx
    exact hsim.lt_size hφx
  have hlenH : vis.length ≤ H.size := nodup_length_le_of_lt hnd hltH
  have hlenAddrs : (vis.filterMap φ).length = vis.length := filterMap_length_eq φ hmap
  have hndAddrs : (vis.filterMap φ).Nodup := filterMap_nodup_of_inj φ hsim.inj hnd
  have hltAddrs : ∀ a ∈ vis.filterMap φ, a < st.cells.length := by
    intro a ha
    obtain ⟨x, _, hφx⟩ := List.mem_filterMap.mp ha
    exact hsim.addr_lt_length hφx
  have hlenSt : vis.length ≤ st.cells.length := by
    rw [← hlenAddrs]
    exact nodup_length_le_of_lt hndAddrs hltAddrs
  have hRval : v.asList nilC consC H = some fs :=
    rval_asListAux_fuel_mono hrun (by omega : vis.length ≤ H.size + 1)
  have hRvalSt : RVal.asListAux nilC consC H (st.cells.length + 1) v = some fs :=
    rval_asListAux_fuel_mono hrun (by omega : vis.length ≤ st.cells.length + 1)
  exact ⟨hRval, (simHeap_arr_asListAux hsim (st.cells.length + 1) hv).1 fs hRvalSt⟩

/-- Exact bidirectional correspondence between reading a boxed `List` from `Own.Heap false`
(`RVal.asList`) and from `PhysState` (`PhysVal.asList`) under `SimHeap`, `HeapOk`, and `ValRel`. -/
theorem simHeap_arr_asList {nilC consC : IxCC.Fir.CtorInfo}
    {H : Heap false} {st : PhysState} {φ : Nat → Option Nat}
    {v : RVal} {pv : PhysVal}
    (hsim : SimHeap H st φ) (hok : HeapOk H) (hv : ValRel φ v pv) :
    (∀ fs, v.asList nilC consC H = some fs →
      ∃ pfs, pv.asList nilC consC st = some pfs ∧ List.Forall₂ (ValRel φ) fs pfs) ∧
    (∀ pfs, pv.asList nilC consC st = some pfs →
      ∃ fs, v.asList nilC consC H = some fs ∧ List.Forall₂ (ValRel φ) fs pfs) := by
  constructor
  · intro fs h
    exact (simHeap_arr_asList_of_aux hsim hok hv h).2
  · intro pfs h
    obtain ⟨fs, hfsAux, hfor⟩ :=
      (simHeap_arr_asListAux hsim (st.cells.length + 1) hv).2 pfs h
    exact ⟨fs, (simHeap_arr_asList_of_aux hsim hok hv hfsAux).1, hfor⟩

/-- Forward `ModelRel` between `pmodel H lc` and `physPModel st lc` under `PValRel φ`. -/
theorem simHeap_pmodel_rel_forward {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat}
    (hsim : SimHeap H st φ) (hok : HeapOk H)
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
  list h := by
    cases lc with
    | none => exact .val rfl
    | some _ => exact .list h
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
    {φ : Nat → Option Nat}
    (hsim : SimHeap H st φ) (hok : HeapOk H)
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
              cases rv <;> simp [ValRel] at hv
              exact congrArg RVal.lit hv.symm
            subst hrv; rfl
          | str _ => simp [physPModel, PhysPVal.asNat] at hnat
        | loc _ | ctor0 _ | erased => simp [physPModel, PhysPVal.asNat] at hnat
    | arr _ | list _ => simp [physPModel, PhysPVal.asNat] at hnat
  arr h := by
    refine .arr ?_
    induction h with
    | nil => exact .nil
    | cons hab _ ih => exact .cons hab ih
  asArr := by
    intro pw w pxs hrel harr
    cases hrel with
    | arr h =>
      simp only [physPModel, PhysPVal.asArr, Option.some.injEq] at harr
      subst harr
      refine ⟨_, rfl, ?_⟩
      induction h with
      | nil => exact .nil
      | cons hab _ ih => exact .cons hab ih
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
      refine .list ?_
      induction h with
      | nil => exact .nil
      | cons hab _ ih => exact .cons hab ih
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
        induction h with
        | nil => exact .nil
        | cons hab _ ih => exact .cons hab ih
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

/-! ## 15. End-to-End `evalArr` Simulation (`simHeap_evalArr`, `simHeap_evalArr_backward`) -/

private theorem physConsumedVals_rel {φ : Nat → Option Nat} :
    ∀ (uses : List ArgUse) {vs : List RVal} {pvs : List PhysVal},
      List.Forall₂ (ValRel φ) vs pvs →
      List.Forall₂ (ValRel φ) (consumedVals uses vs) (physConsumedVals uses pvs)
  | [], _, _, _ => .nil
  | u :: _, [], [], .nil => by cases u <;> exact .nil
  | .consume :: us, _ :: _, _ :: _, .cons hv hrest => .cons hv (physConsumedVals_rel us hrest)
  | .read :: us, _ :: _, _ :: _, .cons _ hrest => physConsumedVals_rel us hrest
  | .imm :: us, _ :: _, _ :: _, .cons _ hrest => physConsumedVals_rel us hrest

private theorem consumedVals_length_le :
    ∀ (uses : List ArgUse) (vs : List RVal), (consumedVals uses vs).length ≤ vs.length
  | [], _ => Nat.zero_le _
  | u :: _, [] => by cases u <;> exact Nat.le_refl 0
  | .consume :: us, _ :: vs => Nat.succ_le_succ (consumedVals_length_le us vs)
  | .read :: us, _ :: vs => Nat.le_trans (consumedVals_length_le us vs) (Nat.le_succ _)
  | .imm :: us, _ :: vs => Nat.le_trans (consumedVals_length_le us vs) (Nat.le_succ _)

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

private theorem forall₂_getElem?_left {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β} {i : Nat} {x : α},
      List.Forall₂ R xs ys → xs[i]? = some x → ∃ y, ys[i]? = some y ∧ R x y
  | [], _, _, _, .nil, h => by simp at h
  | _ :: _, _ :: _, 0, _, .cons hxy _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact ⟨_, rfl, hxy⟩
  | _ :: _, _ :: _, i + 1, _, .cons _ hrest, h => by
    obtain ⟨y, hy, hr⟩ := forall₂_getElem?_left hrest (by simpa using h)
    exact ⟨y, by simpa using hy, hr⟩

private theorem forall₂_getElem?_right {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β} {i : Nat} {y : β},
      List.Forall₂ R xs ys → ys[i]? = some y → ∃ x, xs[i]? = some x ∧ R x y
  | [], _, _, _, .nil, h => by simp at h
  | _ :: _, _ :: _, 0, _, .cons hxy _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact ⟨_, rfl, hxy⟩
  | _ :: _, _ :: _, i + 1, _, .cons _ hrest, h => by
    obtain ⟨x, hx, hr⟩ := forall₂_getElem?_right hrest (by simpa using h)
    exact ⟨x, by simpa using hx, hr⟩

private theorem forall₂_getLast?_left {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β} {x : α},
      List.Forall₂ R xs ys → xs.getLast? = some x → ∃ y, ys.getLast? = some y ∧ R x y
  | [], [], _, .nil, h => by simp at h
  | [_], [_], _, .cons hxy .nil, h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h; subst h; exact ⟨_, rfl, hxy⟩
  | _ :: _ :: _, _ :: _ :: _, _, .cons _ hrest, h => by
    obtain ⟨y, hy, hr⟩ := forall₂_getLast?_left hrest (by simpa [List.getLast?_cons_cons] using h)
    exact ⟨y, by simpa [List.getLast?_cons_cons] using hy, hr⟩

private theorem forall₂_getLast?_right {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β} {y : β},
      List.Forall₂ R xs ys → ys.getLast? = some y → ∃ x, xs.getLast? = some x ∧ R x y
  | [], [], _, .nil, h => by simp at h
  | [_], [_], _, .cons hxy .nil, h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h; subst h; exact ⟨_, rfl, hxy⟩
  | _ :: _ :: _, _ :: _ :: _, _, .cons _ hrest, h => by
    obtain ⟨x, hx, hr⟩ := forall₂_getLast?_right hrest (by simpa [List.getLast?_cons_cons] using h)
    exact ⟨x, by simpa [List.getLast?_cons_cons] using hx, hr⟩

private theorem uniqueBody_corresp {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {l a : Nat}
    (hsim : SimHeap H st φ) (hφl : φ l = some a) :
    (∀ b, uniqueBody H l = some b → ∃ pb, st.uniqueBody a = some pb ∧ BodyRel φ b pb) ∧
    (∀ pb, st.uniqueBody a = some pb → ∃ b, uniqueBody H l = some b ∧ BodyRel φ b pb) := by
  obtain ⟨rc, b₀, hc⟩ := hsim.only_live_mapped l a hφl
  obtain ⟨pb₀, _, hcell, hbody⟩ := hsim.live_at hc hφl
  constructor
  · intro b hu
    simp only [uniqueBody, hc] at hu
    cases rc with
    | zero => simp at hu
    | succ rc =>
      cases rc with
      | zero =>
        simp only [Option.some.injEq] at hu; subst hu
        exact ⟨pb₀, by simp [PhysState.uniqueBody, hcell], hbody⟩
      | succ _ => simp at hu
  · intro pb hu
    simp only [PhysState.uniqueBody, hcell] at hu
    cases rc with
    | zero => simp at hu
    | succ rc =>
      cases rc with
      | zero =>
        simp only [Option.some.injEq] at hu; subst hu
        exact ⟨b₀, by simp [uniqueBody, hc], hbody⟩
      | succ _ => simp at hu

/-- Exact bidirectional correspondence between `Own.Plain.inPlace` and `PhysState.inPlace`. -/
theorem simHeap_inPlace_corresp {H : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {op : IxCC.Src.ArrOp}
    {vs : List RVal} {pvs : List PhysVal}
    (hsim : SimHeap H st φ) (hvs : List.Forall₂ (ValRel φ) vs pvs) :
    (∀ l removed, inPlace H op vs = some (l, removed) →
      ∃ a premoved, φ l = some a ∧ st.inPlace op pvs = some (a, premoved) ∧
        List.Forall₂ (ValRel φ) removed premoved) ∧
    (∀ a premoved, st.inPlace op pvs = some (a, premoved) →
      ∃ l removed, φ l = some a ∧ inPlace H op vs = some (l, removed) ∧
        List.Forall₂ (ValRel φ) removed premoved) := by
  constructor
  · intro l removed hin
    cases op with
    | set =>
      cases hvs with
      | nil => simp [inPlace] at hin
      | cons h0 hrest1 =>
        cases hrest1 with
        | nil => simp [inPlace] at hin
        | cons h1 hrest2 =>
          cases hrest2 with
          | nil => simp [inPlace] at hin
          | cons h2 hrest3 =>
            cases hrest3 with
            | cons _ _ => simp [inPlace] at hin
            | nil =>
              rename_i v0 pv0 v1 pv1 v2 pv2
              cases v0 with
              | lit _ | ctor0 _ | erased => simp [inPlace] at hin
              | loc l' =>
                cases v1 with
                | loc _ | ctor0 _ | erased => simp [inPlace] at hin
                | lit lit1 =>
                  cases lit1 with
                  | str _ => simp [inPlace] at hin
                  | nat i =>
                    obtain ⟨a, rfl, hφl⟩ := ValRel.loc_iff.mp h0
                    have hpv1 : pv1 = .imm (.lit (.nat i)) := h1.imm_eq rfl; subst hpv1
                    simp only [inPlace] at hin
                    cases hu : uniqueBody H l' with
                    | none => simp [hu] at hin
                    | some b =>
                      rw [hu] at hin
                      cases hf : b.fields[i]? with
                      | none => simp [hf] at hin
                      | some old =>
                        simp only [hf, Option.some.injEq, Prod.mk.injEq] at hin
                        obtain ⟨rfl, rfl⟩ := hin
                        obtain ⟨pb, hpu, hbody⟩ := (uniqueBody_corresp hsim hφl).1 b hu
                        obtain ⟨pold, hpold, hrelOld⟩ := forall₂_getElem?_left hbody.2 hf
                        exact ⟨a, [pold], hφl, by simp [PhysState.inPlace, hpu, hpold], .cons hrelOld .nil⟩
    | push =>
      cases hvs with
      | nil => simp [inPlace] at hin
      | cons h0 hrest1 =>
        cases hrest1 with
        | nil => simp [inPlace] at hin
        | cons h1 hrest2 =>
          cases hrest2 with
          | cons _ _ => simp [inPlace] at hin
          | nil =>
            rename_i v0 pv0 v1 pv1
            cases v0 with
            | lit _ | ctor0 _ | erased => simp [inPlace] at hin
            | loc l' =>
              obtain ⟨a, rfl, hφl⟩ := ValRel.loc_iff.mp h0
              simp only [inPlace] at hin
              cases hu : uniqueBody H l' with
              | none => simp [hu] at hin
              | some b =>
                simp only [hu, Option.some.injEq, Prod.mk.injEq] at hin
                obtain ⟨rfl, rfl⟩ := hin
                obtain ⟨pb, hpu, _⟩ := (uniqueBody_corresp hsim hφl).1 b hu
                exact ⟨a, [], hφl, by simp [PhysState.inPlace, hpu], .nil⟩
    | pop =>
      cases hvs with
      | nil => simp [inPlace] at hin
      | cons h0 hrest1 =>
        cases hrest1 with
        | cons _ _ => simp [inPlace] at hin
        | nil =>
          rename_i v0 pv0
          cases v0 with
          | lit _ | ctor0 _ | erased => simp [inPlace] at hin
          | loc l' =>
            obtain ⟨a, rfl, hφl⟩ := ValRel.loc_iff.mp h0
            simp only [inPlace] at hin
            cases hu : uniqueBody H l' with
            | none => simp [hu] at hin
            | some b =>
              rw [hu] at hin
              cases hf : b.fields.getLast? with
              | none => simp [hf] at hin
              | some last =>
                simp only [hf, Option.some.injEq, Prod.mk.injEq] at hin
                obtain ⟨rfl, rfl⟩ := hin
                obtain ⟨pb, hpu, hbody⟩ := (uniqueBody_corresp hsim hφl).1 b hu
                obtain ⟨plast, hplast, hrelLast⟩ := forall₂_getLast?_left hbody.2 hf
                exact ⟨a, [plast], hφl, by simp [PhysState.inPlace, hpu, hplast], .cons hrelLast .nil⟩
    | empty | replicate | size | get | append | extract | copySlice | ofList | toList
    | toLimbs | ofLimbs => simp [inPlace] at hin
  · intro a premoved hin
    cases op with
    | set =>
      cases hvs with
      | nil => simp [PhysState.inPlace] at hin
      | cons h0 hrest1 =>
        cases hrest1 with
        | nil => simp [PhysState.inPlace] at hin
        | cons h1 hrest2 =>
          cases hrest2 with
          | nil => simp [PhysState.inPlace] at hin
          | cons h2 hrest3 =>
            cases hrest3 with
            | cons _ _ => simp [PhysState.inPlace] at hin
            | nil =>
              rename_i v0 pv0 v1 pv1 v2 pv2
              cases pv0 with
              | imm _ => simp [PhysState.inPlace] at hin
              | ptr a' =>
                cases pv1 with
                | ptr _ => simp [PhysState.inPlace] at hin
                | imm w1 =>
                  cases w1 with
                  | loc _ | ctor0 _ | erased => simp [PhysState.inPlace] at hin
                  | lit lit1 =>
                    cases lit1 with
                    | str _ => simp [PhysState.inPlace] at hin
                    | nat i =>
                      have hv0 : ∃ l, v0 = .loc l ∧ φ l = some a' := by
                        cases v0 <;> simp [ValRel] at h0; exact ⟨_, rfl, h0⟩
                      obtain ⟨l, rfl, hφl⟩ := hv0
                      have hv1 : v1 = .lit (.nat i) := by
                        cases v1 <;> simp [ValRel] at h1; exact congrArg RVal.lit h1.symm
                      subst hv1
                      simp only [PhysState.inPlace] at hin
                      cases hpu : st.uniqueBody a' with
                      | none => simp [hpu] at hin
                      | some pb =>
                        rw [hpu] at hin
                        cases hf : pb.fields[i]? with
                        | none => simp [hf] at hin
                        | some pold =>
                          simp only [hf, Option.some.injEq, Prod.mk.injEq] at hin
                          obtain ⟨rfl, rfl⟩ := hin
                          obtain ⟨b, hu, hbody⟩ := (uniqueBody_corresp hsim hφl).2 pb hpu
                          obtain ⟨old, hold, hrelOld⟩ := forall₂_getElem?_right hbody.2 hf
                          exact ⟨l, [old], hφl, by simp [inPlace, hu, hold], .cons hrelOld .nil⟩
    | push =>
      cases hvs with
      | nil => simp [PhysState.inPlace] at hin
      | cons h0 hrest1 =>
        cases hrest1 with
        | nil => simp [PhysState.inPlace] at hin
        | cons h1 hrest2 =>
          cases hrest2 with
          | cons _ _ => simp [PhysState.inPlace] at hin
          | nil =>
            rename_i v0 pv0 v1 pv1
            cases pv0 with
            | imm _ => simp [PhysState.inPlace] at hin
            | ptr a' =>
              have hv0 : ∃ l, v0 = .loc l ∧ φ l = some a' := by
                cases v0 <;> simp [ValRel] at h0; exact ⟨_, rfl, h0⟩
              obtain ⟨l, rfl, hφl⟩ := hv0
              simp only [PhysState.inPlace] at hin
              cases hpu : st.uniqueBody a' with
              | none => simp [hpu] at hin
              | some pb =>
                simp only [hpu, Option.some.injEq, Prod.mk.injEq] at hin
                obtain ⟨rfl, rfl⟩ := hin
                obtain ⟨b, hu, _⟩ := (uniqueBody_corresp hsim hφl).2 pb hpu
                exact ⟨l, [], hφl, by simp [inPlace, hu], .nil⟩
    | pop =>
      cases hvs with
      | nil => simp [PhysState.inPlace] at hin
      | cons h0 hrest1 =>
        cases hrest1 with
        | cons _ _ => simp [PhysState.inPlace] at hin
        | nil =>
          rename_i v0 pv0
          cases pv0 with
          | imm _ => simp [PhysState.inPlace] at hin
          | ptr a' =>
            have hv0 : ∃ l, v0 = .loc l ∧ φ l = some a' := by
              cases v0 <;> simp [ValRel] at h0; exact ⟨_, rfl, h0⟩
            obtain ⟨l, rfl, hφl⟩ := hv0
            simp only [PhysState.inPlace] at hin
            cases hpu : st.uniqueBody a' with
            | none => simp [hpu] at hin
            | some pb =>
              rw [hpu] at hin
              cases hf : pb.fields.getLast? with
              | none => simp [hf] at hin
              | some plast =>
                simp only [hf, Option.some.injEq, Prod.mk.injEq] at hin
                obtain ⟨rfl, rfl⟩ := hin
                obtain ⟨b, hu, hbody⟩ := (uniqueBody_corresp hsim hφl).2 pb hpu
                obtain ⟨last, hlast, hrelLast⟩ := forall₂_getLast?_right hbody.2 hf
                exact ⟨l, [last], hφl, by simp [inPlace, hu, hlast], .cons hrelLast .nil⟩
    | empty | replicate | size | get | append | extract | copySlice | ofList | toList
    | toLimbs | ofLimbs => simp [PhysState.inPlace] at hin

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

/-- Length of the array computed by `op.eval` (0 if scalar, list, trap, or stuck). -/
def arrResLen (H : Heap false) (op : IxCC.Src.ArrOp) (vs : List RVal)
    (lc : Option (IxCC.Fir.CtorInfo × IxCC.Fir.CtorInfo) := none) : Nat :=
  match op.eval (pmodel H lc) (vs.map .val) with
  | .ok (.arr ps) => ps.length
  | _ => 0

/-- Explicit sufficient fuel for `PhysState.evalArr` to simulate `Own.Plain.evalArr`. -/
def evalArrFuel (H : Heap false) (op : IxCC.Src.ArrOp) (vs : List RVal)
    (lc : Option (IxCC.Fir.CtorInfo × IxCC.Fir.CtorInfo) := none) : Nat :=
  mass H + totalFields H + 2 * arrResLen H op vs lc + vs.length + 1

/-- `PhysState.evalArr` is monotone in its fuel parameter. -/
theorem PhysState.evalArr_fuel_mono {fuel₁ fuel₂ : Nat} {st st' : PhysState}
    {op : IxCC.Src.ArrOp} {pvs : List PhysVal}
    {lc : Option (IxCC.Fir.CtorInfo × IxCC.Fir.CtorInfo)} {prv : PhysVal}
    (h : st.evalArr fuel₁ op pvs lc = some (prv, st')) (hle : fuel₁ ≤ fuel₂) :
    st.evalArr fuel₂ op pvs lc = some (prv, st') := by
  unfold PhysState.evalArr at h ⊢
  cases he : op.eval (physPModel st lc) (pvs.map .val) with
  | timeout | resource _ | trap | stuck => simp [he] at h
  | ok pp =>
    simp only [he] at h ⊢
    cases pp with
    | val u =>
      simp only [bind, Option.bind] at h ⊢
      cases hd : st.rcDecList fuel₁ (physConsumedVals (arrSig op).args pvs) with
      | none => simp [hd] at h
      | some st₁ =>
        rw [hd] at h; rw [rcDecList_fuel_mono hd hle]; exact h
    | arr ps =>
      cases hp : physPvals ps with
      | none => simp [hp] at h
      | some us =>
        simp only [hp] at h ⊢
        cases us with
        | nil =>
          simp only [PhysState.placeArr, PhysState.placeEmpty, bind, Option.bind] at h ⊢
          cases hd : st.rcDecList fuel₁ (physConsumedVals (arrSig op).args pvs) with
          | none => simp [hd] at h
          | some st₁ =>
            rw [hd] at h; rw [rcDecList_fuel_mono hd hle]; exact h
        | cons u us' =>
          simp only [PhysState.placeArr] at h ⊢
          cases hin : st.inPlace op pvs with
          | some pr =>
            simp only [hin, PhysState.placeInPlace, bind, Option.bind] at h ⊢
            cases hd : (st.reuseInPlace pr.1 (physArrBody (u :: us'))).rcDecList fuel₁ pr.2 with
            | none => simp [hd] at h
            | some st₂ =>
              rw [hd] at h; rw [rcDecList_fuel_mono hd hle]; exact h
          | none =>
            simp only [hin, PhysState.placeCopy, bind, Option.bind] at h ⊢
            cases hi : st.rcIncList (u :: us') with
            | none => simp [hi] at h
            | some st₁ =>
              rw [hi] at h
              dsimp only at h ⊢
              rcases hcall : st₁.allocCell (physArrBody (u :: us')) with ⟨a, st₂⟩
              rw [hcall] at h
              dsimp only at h ⊢
              cases hd : st₂.rcDecList fuel₁ (physConsumedVals (arrSig op).args pvs) with
              | none => simp [hd] at h
              | some st₃ =>
                rw [hd] at h
                rw [rcDecList_fuel_mono hd hle]
                exact h
    | list ps =>
      cases lc with
      | none => simp at h
      | some nc =>
        obtain ⟨nilC, consC⟩ := nc
        cases hp : physPvals ps with
        | none => simp [hp] at h
        | some us =>
          simp only [hp, bind, Option.bind] at h ⊢
          cases ha : st.allocList nilC consC us with
          | none => simp [ha] at h
          | some pr =>
            rw [ha] at h
            dsimp only at h ⊢
            cases hd : pr.2.rcDecList fuel₁ (physConsumedVals (arrSig op).args pvs) with
            | none => simp [hd] at h
            | some st₂ =>
              rw [hd] at h
              rw [rcDecList_fuel_mono hd hle]
              exact h

/-- **End-to-End Forward Simulation of `Own.Plain.evalArr`**:
for every `IxCC.Src.ArrOp`, whenever `Own.Plain.evalArr H op vs lc = .ok (rv, H')`, physical
evaluation `st.evalArr fuel op pvs lc` (for `fuel ≥ evalArrFuel H op vs lc`) succeeds with
related result `ValRel φ' rv prv`, preserved `SimHeap`, `Balance`, `ReachablePreserved`,
submap stability below `H.size`, and reachable address preservation (`AddrPreserved`). -/
theorem simHeap_evalArr {H H' : Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {ext : Nat → Nat}
    {op : IxCC.Src.ArrOp} {vs : List RVal} {pvs : List PhysVal}
    {lc : Option (IxCC.Fir.CtorInfo × IxCC.Fir.CtorInfo)} {rv : RVal} {fuel : Nat}
    (hsim : SimHeap H st φ)
    (hok : HeapOk H)
    (hvs : List.Forall₂ (ValRel φ) vs pvs)
    (hb : Balance H ext (consumedVals (arrSig op).args vs))
    (hfuel : evalArrFuel H op vs lc ≤ fuel)
    (heval : evalArr H op vs lc = .ok (rv, H')) :
    ∃ prv st' φ',
      st.evalArr fuel op pvs lc = some (prv, st') ∧
      SimHeap H' st' φ' ∧
      ValRel φ' rv prv ∧
      (op = .get → Balance H' ext []) ∧
      (op ≠ .get → Balance H' ext [rv]) ∧
      (∀ k a, k < H.size → φ' k = some a → φ k = some a) ∧
      ReachablePreserved H H' ext ∧
      (∀ l, ReachableFrom H ext (.loc l) → φ' l = φ l) := by
  have hforArgs : IxCC.Sem.Forall2 (PValRel φ) (vs.map .val) (pvs.map .val) := by
    clear hb hfuel heval hsim hok
    induction hvs with
    | nil => exact .nil
    | cons hv _ ih => exact .cons (.val hv) ih
  have href := IxCC.Src.ArrOp.eval_refines (simHeap_pmodel_rel_forward hsim hok lc) op hforArgs
  cases he : op.eval (pmodel H lc) (vs.map .val) with
  | timeout | resource _ | trap | stuck => simp [evalArr, he] at heval
  | ok p =>
    rw [he] at href
    generalize hpe : op.eval (physPModel st lc) (pvs.map .val) = pres at href
    cases href with
    | resource f => exact absurd hpe (IxCC.Src.ArrOp.eval_ne_resource _ _ _ f)
    | @ok _ pp hrel =>
      have hconsRel : List.Forall₂ (ValRel φ) (consumedVals (arrSig op).args vs)
          (physConsumedVals (arrSig op).args pvs) :=
        physConsumedVals_rel (arrSig op).args hvs
      cases hrel with
      | @val u pu hvu =>
        obtain ⟨hconsNil, hor⟩ : ResultOrigin H lc op vs (.val u) := eval_origin he
        have hpconsNil : physConsumedVals (arrSig op).args pvs = [] := by
          rw [hconsNil] at hconsRel
          exact List.eq_nil_of_length_eq_zero hconsRel.length_eq.symm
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
        refine ⟨pu, st, φ, ?_, hsim, hvu, fun _ => hbNil, hbalNe, fun _ _ _ h => h,
          ReachablePreserved.refl H ext, fun _ _ => rfl⟩
        simp [PhysState.evalArr, hpe, hpconsNil, PhysState.rcDecList]
      | @arr ps pps hps =>
        obtain ⟨us, rfl, hor⟩ := eval_arr_vals he
        obtain ⟨pus, rfl, hus⟩ := forall2_pvalRel_val_left hps
        have hdup : ∀ u ∈ us, CanDup H u := fun u hu => elemOrigin_canDup hb (hor u hu)
        have hresLen : arrResLen H op vs lc = us.length := by simp [arrResLen, he]
        have hconsLe : (consumedVals (arrSig op).args vs).length ≤ vs.length :=
          consumedVals_length_le _ _
        have hopNeGet : op ≠ .get := by
          intro hEq; subst hEq
          have hro : ResultOrigin H lc .get vs (.arr (us.map .val)) := eval_origin he
          simp [ResultOrigin, arrSig] at hro
        rw [evalArr_arr he] at heval
        cases us with
        | nil =>
          cases hus
          have hfuelE : decFuel H (consumedVals (arrSig op).args vs) ≤ fuel := by
            unfold decFuel; unfold evalArrFuel at hfuel; omega
          obtain ⟨H₁, st', φ', hplace, hphysE, hsim', hval', hb', _, hsub', hreach', haddr'⟩ :=
            simHeap_placeEmpty hsim hb hconsRel hfuelE
          rw [hplace, IxCC.Sem.Result.ok.injEq, Prod.mk.injEq] at heval
          obtain ⟨rfl, rfl⟩ := heval
          refine ⟨.imm (.ctor0 (IxCC.Fir.arrInfo 0)), st', φ', ?_, hsim', hval',
            fun h => absurd h hopNeGet, fun _ => hb', fun k a _ h => hsub' k a h, hreach', haddr'⟩
          simp only [PhysState.evalArr, hpe, physPvals_map, PhysState.placeArr]; exact hphysE
        | cons u us' =>
          cases hin : inPlace H op vs with
          | some pr =>
            obtain ⟨l, removed⟩ := pr
            obtain ⟨a, premoved, hφl, hpin, hremRel⟩ :=
              (simHeap_inPlace_corresp hsim hvs).1 l removed hin
            obtain ⟨b, others, hc, hconsEq, hmass⟩ := inPlace_arr_spec hin he
            have hbIn : Balance H ext (.loc l :: others) := hconsEq ▸ hb
            have hremLen : removed.length ≤ 1 := by
              cases op <;> simp [inPlace] at hin
              all_goals
                repeat' split at hin
                all_goals try cases hin
                all_goals simp
            have hfuelIn : mass H + totalFields H + (u :: us').length + removed.length ≤ fuel := by
              unfold evalArrFuel at hfuel; rw [hresLen] at hfuel; omega
            obtain ⟨H₁, st', φ', hplace, hphysIn, hsim', hval', hb', _, _,
                hsub', hreach', haddr'⟩ :=
              simHeap_placeInPlace hsim hc hφl hbIn hmass hus hremRel hfuelIn
            rw [placeArr_inPlace hin, hplace, IxCC.Sem.Result.ok.injEq, Prod.mk.injEq] at heval
            obtain ⟨rfl, rfl⟩ := heval
            refine ⟨.ptr a, st', φ', ?_, hsim', hval',
              fun h => absurd h hopNeGet, fun _ => hb', hsub', hreach', haddr'⟩
            cases hus with
            | cons _ _ =>
              simp only [PhysState.evalArr, hpe, physPvals_map, PhysState.placeArr, hpin]; exact hphysIn
          | none =>
            have hpinNone : st.inPlace op pvs = none := by
              cases hpin : st.inPlace op pvs with
              | none => rfl
              | some pr =>
                obtain ⟨l, removed, _, hinSome, _⟩ :=
                  (simHeap_inPlace_corresp hsim hvs).2 pr.1 pr.2 hpin
                rw [hin] at hinSome; cases hinSome
            have hfuelC : mass H + totalFields H + 2 * (u :: us').length +
                (consumedVals (arrSig op).args vs).length + 1 ≤ fuel := by
              unfold evalArrFuel at hfuel; rw [hresLen] at hfuel; omega
            obtain ⟨a, H₁, st', φ', hplace, hphysC, hsim', hval', hb', _, _,
                hsub', hreach', haddr'⟩ :=
              simHeap_placeCopy hsim hb hdup hus hconsRel hfuelC
            rw [placeArr_copy hin, hplace, IxCC.Sem.Result.ok.injEq, Prod.mk.injEq] at heval
            obtain ⟨rfl, rfl⟩ := heval
            refine ⟨.ptr a, st', φ', ?_, hsim', hval',
              fun h => absurd h hopNeGet, fun _ => hb', hsub', hreach', haddr'⟩
            cases hus with
            | cons _ _ =>
              simp only [PhysState.evalArr, hpe, physPvals_map, PhysState.placeArr, hpinNone]; exact hphysC
      | @list ps pps hps =>
        obtain ⟨rfl, hlcSome, us, rfl, hor⟩ := eval_list_vals he
        cases hlcEq : lc with
        | none => simp [hlcEq] at hlcSome
        | some nc =>
          obtain ⟨nilC, consC⟩ := nc
          subst hlcEq
          obtain ⟨pus, rfl, hus⟩ := forall2_pvalRel_val_left hps
          have hconsNil : consumedVals (arrSig .toList).args vs = [] :=
            (eval_origin he).2.2.1
          have hpconsNil : physConsumedVals (arrSig .toList).args pvs = [] := by
            rw [hconsNil] at hconsRel
            exact List.eq_nil_of_length_eq_zero hconsRel.length_eq.symm
          rw [evalArr_list he, hconsNil] at heval
          cases hal : allocList nilC consC H us with
          | none => simp [hal] at heval
          | some pr =>
            obtain ⟨r, H₁⟩ := pr
            simp only [hal, dropAll_nil, Option.map_some, IxCC.Sem.Result.ofOption,
              IxCC.Sem.Result.ok.injEq, Prod.mk.injEq] at heval
            obtain ⟨rfl, rfl⟩ := heval
            obtain ⟨pr', st', φ', hphysAl, hsim', hval', _, hlt', hreach', hbal', _⟩ :=
              simHeap_allocList hsim hus hal
            have hbNil : Balance H ext [] := hconsNil ▸ hb
            have hsubLt : ∀ k a, k < H.size → φ' k = some a → φ k = some a := by
              intro k a hlt hkx; rw [hlt' k hlt] at hkx; exact hkx
            have haddr' := reachable_addr_preserved hsim hsim' hb hsubLt (hreach' ext)
            refine ⟨pr', st', φ', ?_, hsim', hval',
              (fun h => by cases h), fun _ => hbal' ext hbNil, hsubLt, hreach' ext, haddr'⟩
            simp only [PhysState.evalArr, hpe, physPvals_map, bind, Option.bind, hphysAl, hpconsNil, PhysState.rcDecList]

/-- **End-to-End Backward Simulation of `PhysState.evalArr` to `Own.Plain.evalArr`**:
for every `IxCC.Src.ArrOp`, whenever physical evaluation `st.evalArr fuel op pvs lc = some (prv, st')`
succeeds (for ANY `fuel`, with NO fuel lower bound!), `Own.Plain.evalArr H op vs lc = .ok (rv, H')`
also succeeds with related result `ValRel φ' rv prv`, preserved `SimHeap`, `Balance`,
`ReachablePreserved`, submap stability below `H.size`, and reachable address preservation
(`AddrPreserved`). -/
theorem simHeap_evalArr_backward {H : Heap false} {st st' : PhysState}
    {φ : Nat → Option Nat} {ext : Nat → Nat}
    {op : IxCC.Src.ArrOp} {vs : List RVal} {pvs : List PhysVal}
    {lc : Option (IxCC.Fir.CtorInfo × IxCC.Fir.CtorInfo)} {prv : PhysVal} {fuel : Nat}
    (hsim : SimHeap H st φ)
    (hok : HeapOk H)
    (hvs : List.Forall₂ (ValRel φ) vs pvs)
    (hb : Balance H ext (consumedVals (arrSig op).args vs))
    (hphys : st.evalArr fuel op pvs lc = some (prv, st')) :
    ∃ rv H' φ',
      evalArr H op vs lc = .ok (rv, H') ∧
      SimHeap H' st' φ' ∧
      ValRel φ' rv prv ∧
      (op = .get → Balance H' ext []) ∧
      (op ≠ .get → Balance H' ext [rv]) ∧
      (∀ k a, k < H.size → φ' k = some a → φ k = some a) ∧
      ReachablePreserved H H' ext ∧
      (∀ l, ReachableFrom H ext (.loc l) → φ' l = φ l) := by
  have hforArgs : IxCC.Sem.Forall2 (fun pw w => PValRel φ w pw) (pvs.map .val) (vs.map .val) := by
    clear hb hphys hsim hok
    induction hvs with
    | nil => exact .nil
    | cons hv _ ih => exact .cons (.val hv) ih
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
      have hconsRel : List.Forall₂ (ValRel φ) (consumedVals (arrSig op).args vs)
          (physConsumedVals (arrSig op).args pvs) :=
        physConsumedVals_rel (arrSig op).args hvs
      cases hrel with
      | @val u pu hvu =>
        obtain ⟨hconsNil, hor⟩ : ResultOrigin H lc op vs (.val u) := eval_origin he
        have hpconsNil : physConsumedVals (arrSig op).args pvs = [] := by
          rw [hconsNil] at hconsRel
          exact List.eq_nil_of_length_eq_zero hconsRel.length_eq.symm
        simp only [hpconsNil, PhysState.rcDecList, bind, Option.bind,
          Option.some.injEq, Prod.mk.injEq] at hphys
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
        exact ⟨u, H, φ, heval, hsim, hvu, fun _ => hbNil, hbalNe, fun _ _ _ h => h,
          ReachablePreserved.refl H ext, fun _ _ => rfl⟩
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
          simp only [PhysState.placeArr] at hphys
          obtain ⟨H', φ', rfl, hplace, hsim', hval', hb', _, hsub', hreach', haddr'⟩ :=
            simHeap_placeEmpty_backward hsim hb hconsRel hphys
          exact ⟨.ctor0 (IxCC.Fir.arrInfo 0), H', φ', by rw [evalArr_arr he]; exact hplace,
            hsim', hval', fun h => absurd h hopNeGet, fun _ => hb',
            fun k a _ h => hsub' k a h, hreach', haddr'⟩
        | cons u us' =>
          cases hus with
          | cons hu hus' =>
            rename_i pu pus'
            have husAll : List.Forall₂ (ValRel φ) (u :: us') (pu :: pus') := .cons hu hus'
            simp only [PhysState.placeArr] at hphys
            cases hpin : st.inPlace op pvs with
            | some pr =>
              obtain ⟨a, premoved⟩ := pr
              simp only [hpin] at hphys
              obtain ⟨l, removed, hφl, hin, hremRel⟩ :=
                (simHeap_inPlace_corresp hsim hvs).2 a premoved hpin
              obtain ⟨b, others, hc, hconsEq, hmass⟩ := inPlace_arr_spec hin he
              have hbIn : Balance H ext (.loc l :: others) := hconsEq ▸ hb
              obtain ⟨H', φ', rfl, hplace, hsim', hval', hb', _, _, hsub', hreach', haddr'⟩ :=
                simHeap_placeInPlace_backward hsim hc hφl hbIn hmass husAll hremRel hphys
              exact ⟨.loc H.size, H', φ',
                by rw [evalArr_arr he, placeArr_inPlace hin]; exact hplace,
                hsim', hval', fun h => absurd h hopNeGet, fun _ => hb', hsub', hreach', haddr'⟩
            | none =>
              simp only [hpin] at hphys
              have hinNone : inPlace H op vs = none := by
                cases hin : inPlace H op vs with
                | none => rfl
                | some pr =>
                  obtain ⟨a, premoved, _, hpinSome, _⟩ :=
                    (simHeap_inPlace_corresp hsim hvs).1 pr.1 pr.2 hin
                  rw [hpin] at hpinSome; cases hpinSome
              obtain ⟨a, H', φ', rfl, hplace, hsim', hval', hb', _, _,
                  hsub', hreach', haddr'⟩ :=
                simHeap_placeCopy_backward hsim hb hdup husAll hconsRel hphys
              exact ⟨.loc H.size, H', φ',
                by rw [evalArr_arr he, placeArr_copy hinNone]; exact hplace,
                hsim', hval', fun h => absurd h hopNeGet, fun _ => hb', hsub', hreach', haddr'⟩
      | @list ps pps hps =>
        obtain ⟨rfl, hlcSome, us, rfl, hor⟩ := eval_list_vals he
        cases hlcEq : lc with
        | none => simp [hlcEq] at hlcSome
        | some nc =>
          obtain ⟨nilC, consC⟩ := nc
          subst hlcEq
          obtain ⟨pus, rfl, hus⟩ := forall2_pvalRel_val_left hps
          have hconsNil : consumedVals (arrSig .toList).args vs = [] :=
            (eval_origin he).2.2.1
          have hpconsNil : physConsumedVals (arrSig .toList).args pvs = [] := by
            rw [hconsNil] at hconsRel
            exact List.eq_nil_of_length_eq_zero hconsRel.length_eq.symm
          simp only [physPvals_map, hpconsNil, bind, Option.bind] at hphys
          cases hphysAl : st.allocList nilC consC pus with
          | none => simp [hphysAl] at hphys
          | some pr =>
            obtain ⟨pr', st₁⟩ := pr
            simp only [hphysAl, PhysState.rcDecList, Option.some.injEq, Prod.mk.injEq] at hphys
            obtain ⟨rfl, rfl⟩ := hphys
            obtain ⟨r, H', φ', hal, hsim', hval', _, hlt', hreach', hbal', _⟩ :=
              simHeap_allocList_backward hsim hus hphysAl
            have hbNil : Balance H ext [] := hconsNil ▸ hb
            have hsubLt : ∀ k a, k < H.size → φ' k = some a → φ k = some a := by
              intro k a hlt hkx; rw [hlt' k hlt] at hkx; exact hkx
            have haddr' := reachable_addr_preserved hsim hsim' hb hsubLt (hreach' ext)
            have heval : evalArr H .toList vs (some (nilC, consC)) = .ok (r, H') := by
              rw [evalArr_list he, hal, hconsNil]
              simp [dropAll_nil, IxCC.Sem.Result.ofOption]
            exact ⟨r, H', φ', heval, hsim', hval',
              (fun h => by cases h), fun _ => hbal' ext hbNil, hsubLt, hreach' ext, haddr'⟩

end IxCCAiur.Mutable.HeapModel
