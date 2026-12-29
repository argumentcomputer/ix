import Aiur.Library.U32.Goldilocks
import Aiur.Mutable.Circuit.OfflineRam
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option backward.do.legacy false

/-!
# Soundness of Safe Width-Bucketed Mutable Array Slices (`MutSlice<T>`)

Core mathematical soundness theorems for mutable array slices in Aiur:

1. **48-bit `<RANGE16>` bounds checking (`boundsCheck_nat_lt`,
   `boundsCheck_zero_len_impossible`, `subSliceBounds_nat_le`):**
   - Two-sided 3×16-bit limb range checks on `idxF` and `len - 1 - idxF` enforce
     exact natural-number bounds `idx < len` under `SmallCast F (2^49)` and
     make dereferencing a zero-length slice unconditionally impossible.
   - Three-sided 3×16-bit limb range checks on `startF`, `newLenF`, and
     `len - startF - newLenF` enforce `start + newLen ≤ len` under
     `SmallCast F (2^50)`.
   - Concrete Goldilocks specializations (`goldilocks_boundsCheck_nat_lt`,
     `goldilocks_boundsCheck_zero_len_impossible`,
     `goldilocks_subSliceBounds_nat_le`) discharge `SmallCast` automatically.
2. **`<SLICE_INIT:w>` table semantics & exact segment soundness
   (`sliceInit_segments_sound`):**
   - Any trace satisfying the 7 algebraic AIR constraints of `<SLICE_INIT:w>`
     under `SmallCast F (rows.length + 2)` partitions all active rows (with
     zero orphan active rows) into exact contiguous segments
     `(len, base, tStart, init)` with `1 ≤ len ≤ rows.length`, `(len : F) ≠ 0`,
     and `init.length = w`, matching `sliceInitCalls`, `sliceInitAllocs`, and
     `sliceInitRamEvents` 1-for-1.
3. **Pairwise slice disjointness & disjointness from single-cell allocations
   (`sliceInit_disjoint_from_allocs`):**
   - Composing `sliceInit_segments_sound` with `OfflineRam.alloc_unique_per_addr`
     proves that all allocated slice intervals `[base_i, base_i + len_i)` are
     pairwise disjoint and disjoint from every single-cell `MutPtr` allocation
     in the same width bucket `w`.
4. **Non-vacuity witness (`sliceInit_sound_goldilocks_nonvacuity`):**
   - Concrete 2-segment Goldilocks `<SLICE_INIT:1>` trace (lengths `3` and `2`
     plus an inactive padding row and a single-cell allocation at address `5`)
     instantiating `ValidSliceInitTable`, `sliceInit_segments_sound`,
     `sliceInit_disjoint_from_allocs`, `goldilocks_boundsCheck_nat_lt`, and
     `goldilocks_subSliceBounds_nat_le`.
-/

namespace Aiur.Mutable.Circuit.Slice

/-! ## 1. Exact 2-Sided and 3-Sided 48-bit `<RANGE16>` Bounds Checking -/

/-- A field element witnessable as three unsigned 16-bit `<RANGE16>` limbs
(representing an integer in `[0, 2^48)`). -/
def InRange48 (F : Type) [Field F] (x : F) : Prop :=
  ∃ l0 l1 l2 : Nat,
    l0 < 65536 ∧ l1 < 65536 ∧ l2 < 65536 ∧
    x = ((l0 + 65536 * l1 + 4294967296 * l2 : Nat) : F)

theorem inRange48_exists_nat {F : Type} [Field F] {x : F}
    (hx : InRange48 F x) : ∃ n : Nat, n < 2 ^ 48 ∧ x = (n : F) := by
  rcases hx with ⟨l0, l1, l2, h0, h1, h2, rfl⟩
  exact ⟨l0 + 65536 * l1 + 4294967296 * l2, by omega, rfl⟩

theorem inRange48_of_nat_lt {F : Type} [Field F] {n : Nat} (hn : n < 2 ^ 48) :
    InRange48 F (n : F) := by
  refine ⟨n % 65536, (n / 65536) % 65536, n / 4294967296, by omega, by omega, by omega, ?_⟩
  congr 1
  omega

/-- Two-sided 48-bit bounds check: under `SmallCast F (2^49)`, checking
`InRange48 F idxF` and `InRange48 F ((len : F) - 1 - idxF)` for `len < 2^48`
forces `idxF = (idx : F)` with `idx < len`. -/
theorem boundsCheck_nat_lt {F : Type} [Field F]
    (hSmall : OfflineRam.SmallCast F (2 ^ 49))
    {len : Nat} (hlen : len < 2 ^ 48) {idxF : F}
    (hIdx : InRange48 F idxF)
    (hRem : InRange48 F ((len : F) - 1 - idxF)) :
    ∃ idx : Nat, idx < len ∧ idxF = (idx : F) := by
  rcases inRange48_exists_nat hIdx with ⟨idx, hIdxLt, rfl⟩
  rcases inRange48_exists_nat hRem with ⟨rem, hRemLt, hRemEq⟩
  have hEqF : (len : F) = ((idx + rem + 1 : Nat) : F) := by
    push_cast
    linear_combination hRemEq
  have hNat : len = idx + rem + 1 :=
    OfflineRam.smallCast_inj hSmall (by omega) (by omega) hEqF
  exact ⟨idx, by omega, rfl⟩

/-- Dereferencing an empty slice (`len = 0`) is unconditionally impossible
under `SmallCast F (2^49)`. -/
theorem boundsCheck_zero_len_impossible {F : Type} [Field F]
    (hSmall : OfflineRam.SmallCast F (2 ^ 49)) {idxF : F}
    (hIdx : InRange48 F idxF)
    (hRem : InRange48 F ((0 : F) - 1 - idxF)) :
    False := by
  have hRem' : InRange48 F (((0 : Nat) : F) - 1 - idxF) := by simpa using hRem
  rcases boundsCheck_nat_lt hSmall (len := 0) (by norm_num) hIdx hRem' with ⟨idx, hlt, _⟩
  omega

/-- Three-sided 48-bit sub-slice bounds check: under `SmallCast F (2^50)`,
checking `InRange48` on `startF`, `newLenF`, and `(len : F) - startF - newLenF`
for `len < 2^48` forces natural `start + newLen ≤ len`. -/
theorem subSliceBounds_nat_le {F : Type} [Field F]
    (hSmall : OfflineRam.SmallCast F (2 ^ 50))
    {len : Nat} (hlen : len < 2 ^ 48) {startF newLenF : F}
    (hStart : InRange48 F startF)
    (hNewLen : InRange48 F newLenF)
    (hRem : InRange48 F ((len : F) - startF - newLenF)) :
    ∃ start newLen : Nat,
      start + newLen ≤ len ∧ startF = (start : F) ∧ newLenF = (newLen : F) := by
  rcases inRange48_exists_nat hStart with ⟨start, hStartLt, rfl⟩
  rcases inRange48_exists_nat hNewLen with ⟨newLen, hNewLenLt, rfl⟩
  rcases inRange48_exists_nat hRem with ⟨rem, hRemLt, hRemEq⟩
  have hEqF : (len : F) = ((start + newLen + rem : Nat) : F) := by
    push_cast
    linear_combination hRemEq
  have hNat : len = start + newLen + rem :=
    OfflineRam.smallCast_inj hSmall (by omega) (by omega) hEqF
  exact ⟨start, newLen, by omega, rfl, rfl⟩

/-- Goldilocks satisfies `SmallCast` up to `2^49`. -/
theorem goldilocks_smallCast_pow49 :
    OfflineRam.SmallCast Aiur.Library.U32.Goldilocks.F (2 ^ 49) :=
  OfflineRam.smallCast_zmod Aiur.Library.U32.Goldilocks.modulus (by
    norm_num [Aiur.Library.U32.Goldilocks.modulus])

/-- Goldilocks satisfies `SmallCast` up to `2^50`. -/
theorem goldilocks_smallCast_pow50 :
    OfflineRam.SmallCast Aiur.Library.U32.Goldilocks.F (2 ^ 50) :=
  OfflineRam.smallCast_zmod Aiur.Library.U32.Goldilocks.modulus (by
    norm_num [Aiur.Library.U32.Goldilocks.modulus])

/-- Concrete Goldilocks 2-sided 48-bit bounds check (no `SmallCast` hypothesis). -/
theorem goldilocks_boundsCheck_nat_lt
    {len : Nat} (hlen : len < 2 ^ 48) {idxF : Aiur.Library.U32.Goldilocks.F}
    (hIdx : InRange48 Aiur.Library.U32.Goldilocks.F idxF)
    (hRem : InRange48 Aiur.Library.U32.Goldilocks.F ((len : Aiur.Library.U32.Goldilocks.F) - 1 - idxF)) :
    ∃ idx : Nat, idx < len ∧ idxF = (idx : Aiur.Library.U32.Goldilocks.F) :=
  boundsCheck_nat_lt goldilocks_smallCast_pow49 hlen hIdx hRem

/-- Concrete Goldilocks zero-length dereference impossibility. -/
theorem goldilocks_boundsCheck_zero_len_impossible
    {idxF : Aiur.Library.U32.Goldilocks.F}
    (hIdx : InRange48 Aiur.Library.U32.Goldilocks.F idxF)
    (hRem : InRange48 Aiur.Library.U32.Goldilocks.F ((0 : Aiur.Library.U32.Goldilocks.F) - 1 - idxF)) :
    False :=
  boundsCheck_zero_len_impossible goldilocks_smallCast_pow49 hIdx hRem

/-- Concrete Goldilocks 3-sided 48-bit sub-slice bounds check. -/
theorem goldilocks_subSliceBounds_nat_le
    {len : Nat} (hlen : len < 2 ^ 48)
    {startF newLenF : Aiur.Library.U32.Goldilocks.F}
    (hStart : InRange48 Aiur.Library.U32.Goldilocks.F startF)
    (hNewLen : InRange48 Aiur.Library.U32.Goldilocks.F newLenF)
    (hRem : InRange48 Aiur.Library.U32.Goldilocks.F
      ((len : Aiur.Library.U32.Goldilocks.F) - startF - newLenF)) :
    ∃ start newLen : Nat,
      start + newLen ≤ len ∧
      startF = (start : Aiur.Library.U32.Goldilocks.F) ∧
      newLenF = (newLen : Aiur.Library.U32.Goldilocks.F) :=
  subSliceBounds_nat_le goldilocks_smallCast_pow50 hlen hStart hNewLen hRem

/-! ## 2. `<SLICE_INIT:w>` Table Semantics and Exact Segment Soundness -/

/-- A `<SLICE_INIT:w>` bus call allocating `len` contiguous cells starting at
`base` with initial word vector `init` across timestamps `[tStart, tOut)`. -/
structure SliceInitCall (F : Type) where
  width : Nat
  tStart : F
  len : F
  init : List F
  base : F
  tOut : F
  deriving Repr, BEq, DecidableEq

/-- A single trace row of the `<SLICE_INIT:w>` chip. -/
structure SliceInitRow (F : Type) where
  active : F
  isStart : F
  isEnd : F
  curAddr : F
  rem : F
  curTs : F
  invRemM1 : F
  init : List F
  deriving Repr, BEq, DecidableEq

/-- Algebraic validity of a `<SLICE_INIT:w>` table capturing all 7 AIR
constraints:
1. Per-row width, booleanity (`active, isStart, isEnd ∈ {0, 1}`), and inactive
   gating (`(1 - active) * isStart = 0`, `(1 - active) * isEnd = 0`).
2. Segment termination (`isEnd * (rem - 1) = 0`) and non-termination witness
   (`(active - isEnd) * (1 - (rem - 1) * invRemM1) = 0`).
3. First-row boundary (`active * (1 - isStart) = 0`).
4. Last-row boundary (`active * (1 - isEnd) = 0`).
5. Continuation handoff (`r'.active * (1 - r'.isStart) = cont`).
6. Address, timestamp, and remaining-length step transitions under `cont`.
7. Constant `init` payload across continuation steps. -/
structure ValidSliceInitTable {F : Type} [Field F] (w : Nat)
    (rows : List (SliceInitRow F)) : Prop where
  row_init_len : ∀ r ∈ rows, r.init.length = w
  row_active_bool : ∀ r ∈ rows, r.active * (1 - r.active) = 0
  row_isStart_bool : ∀ r ∈ rows, r.isStart * (1 - r.isStart) = 0
  row_isEnd_bool : ∀ r ∈ rows, r.isEnd * (1 - r.isEnd) = 0
  row_inactive_start : ∀ r ∈ rows, (1 - r.active) * r.isStart = 0
  row_inactive_end : ∀ r ∈ rows, (1 - r.active) * r.isEnd = 0
  row_end_rem : ∀ r ∈ rows, r.isEnd * (r.rem - 1) = 0
  row_cont_rem_ne_one : ∀ r ∈ rows, (r.active - r.isEnd) * (1 - (r.rem - 1) * r.invRemM1) = 0
  first_row : ∀ (h : 0 < rows.length), rows[0].active * (1 - rows[0].isStart) = 0
  last_row : ∀ (h : 0 < rows.length),
    rows[rows.length - 1].active * (1 - rows[rows.length - 1].isEnd) = 0
  adj_cont_start : ∀ i (hi : i + 1 < rows.length),
    rows[i + 1].active * (1 - rows[i + 1].isStart) = rows[i].active * (1 - rows[i].isEnd)
  adj_curAddr : ∀ i (hi : i + 1 < rows.length),
    (rows[i].active * (1 - rows[i].isEnd)) * (rows[i + 1].curAddr - rows[i].curAddr - 1) = 0
  adj_curTs : ∀ i (hi : i + 1 < rows.length),
    (rows[i].active * (1 - rows[i].isEnd)) * (rows[i + 1].curTs - rows[i].curTs - 1) = 0
  adj_rem : ∀ i (hi : i + 1 < rows.length),
    (rows[i].active * (1 - rows[i].isEnd)) * (rows[i + 1].rem - rows[i].rem + 1) = 0
  adj_init : ∀ i (hi : i + 1 < rows.length),
    ∀ j < w,
      (rows[i].active * (1 - rows[i].isEnd)) *
        (rows[i + 1].init.getD j 0 - rows[i].init.getD j 0) = 0

private theorem eq_zero_or_one_of_bool {F : Type} [Field F] {x : F}
    (h : x * (1 - x) = 0) : x = 0 ∨ x = 1 := by
  rcases mul_eq_zero.mp h with hx | hx
  · exact Or.inl hx
  · exact Or.inr (sub_eq_zero.mp hx).symm

/-- On any active row of a valid `<SLICE_INIT:w>` table, `isEnd = 1` holds if
and only if `rem = 1`. -/
theorem ValidSliceInitTable.isEnd_iff_rem_eq_one {F : Type} [Field F]
    {w : Nat} {rows : List (SliceInitRow F)} (hTable : ValidSliceInitTable w rows)
    {r : SliceInitRow F} (hr : r ∈ rows) (hAct : r.active = 1) :
    r.isEnd = 1 ↔ r.rem = 1 := by
  constructor
  · intro hEnd
    have h := hTable.row_end_rem r hr
    rw [hEnd, one_mul] at h
    exact sub_eq_zero.mp h
  · intro hRem
    rcases eq_zero_or_one_of_bool (hTable.row_isEnd_bool r hr) with h0 | h1
    · exfalso
      have h := hTable.row_cont_rem_ne_one r hr
      rw [hAct, h0, hRem] at h
      simp at h
    · exact h1

/-- `SLICE_INIT` bus calls emitted by `isStart = 1` rows of `<SLICE_INIT:w>`. -/
def sliceInitCalls {F : Type} [Field F] [DecidableEq F]
    (w : Nat) (rows : List (SliceInitRow F)) : List (SliceInitCall F) :=
  rows.filterMap fun r =>
    if r.isStart = 1 then
      some { width := w
             tStart := r.curTs
             len := r.rem
             init := r.init
             base := r.curAddr
             tOut := r.curTs + r.rem }
    else
      none

/-- `ALLOC` bus entries emitted by `active = 1` rows of `<SLICE_INIT:w>`. -/
def sliceInitAllocs {F : Type} [Field F] [DecidableEq F]
    (w : Nat) (rows : List (SliceInitRow F)) : List (OfflineRam.AllocEntry F) :=
  rows.filterMap fun r =>
    if r.active = 1 then
      some { width := w, addr := r.curAddr }
    else
      none

/-- `RAM` bus push tuples `(w, addr, curTs, init)` emitted by `active = 1` rows
of `<SLICE_INIT:w>` (corresponding to `.alloc` pushes on `OfflineRam.RamTuple F`). -/
def sliceInitRamEvents {F : Type} [Field F] [DecidableEq F]
    (w : Nat) (rows : List (SliceInitRow F)) : List (OfflineRam.RamTuple F) :=
  rows.filterMap fun r =>
    if r.active = 1 then
      some (w, r.curAddr, r.curTs, r.init)
    else
      none

/-- Convert `<SLICE_INIT:w>` allocation entries into `.alloc` `OfflineRam.RamEvent`s
for direct composition with `OfflineRam.allocBalance` and `OfflineRam.alloc_unique_per_addr`. -/
def sliceInitAllocEvents {F : Type} [Field F] [DecidableEq F]
    (w : Nat) (rows : List (SliceInitRow F)) : List (OfflineRam.RamEvent F) :=
  (sliceInitAllocs w rows).map fun a =>
    { width := a.width
      addr := a.addr
      kind := .alloc
      prevTs := 0
      curTs := 0
      oldVal := []
      newVal := [] }

/-- Construct chronological `.alloc` `OfflineRam.RamEvent`s for a concrete
slice segment starting at natural timestamp `tStartNat`. -/
def segmentToOfflineRamEvents {F : Type} [NatCast F] [Add F] [Zero F]
    (w len : Nat) (base : F) (tStartNat : Nat) (init : List F) :
    List (OfflineRam.RamEvent F) :=
  (List.range len).map fun (k : Nat) =>
    { width := w
      addr := base + (k : F)
      kind := .alloc
      prevTs := 0
      curTs := tStartNat + k
      oldVal := []
      newVal := init }

theorem segmentToOfflineRamEvents_pairwise_curTs {F : Type} [NatCast F] [Add F] [Zero F]
    (w len : Nat) (base : F) (tStartNat : Nat) (init : List F) :
    (segmentToOfflineRamEvents w len base tStartNat init).Pairwise
      (fun a b => a.curTs < b.curTs) := by
  unfold segmentToOfflineRamEvents
  rw [List.pairwise_map]
  exact List.pairwise_lt_range.imp fun h => Nat.add_lt_add_left h tStartNat

theorem segmentToOfflineRamEvents_ramTuples {F : Type} [Field F]
    (w len : Nat) (base : F) (tStartNat : Nat) (init : List F) :
    (segmentToOfflineRamEvents w len base tStartNat init).map
        (fun e => (e.width, e.addr, (e.curTs : F), e.newVal)) =
      (List.range len).map fun (k : Nat) => (w, base + (k : F), (tStartNat : F) + (k : F), init) := by
  simp [segmentToOfflineRamEvents, List.map_map, Function.comp_def, Nat.cast_add]

private theorem list_eq_of_getD_eq {α : Type} (d : α) {l₁ l₂ : List α}
    (hlen : l₁.length = l₂.length)
    (hget : ∀ j < l₁.length, l₁.getD j d = l₂.getD j d) :
    l₁ = l₂ := by
  apply List.ext_getElem hlen
  intro j hj₁ hj₂
  have h := hget j hj₁
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj₁,
    List.getElem?_eq_getElem hj₂] using h

/-- Suffix validity without `first_row`: used internally when stepping through
a single contiguous active segment. -/
private structure ValidSliceInitSuffix {F : Type} [Field F] (w : Nat)
    (rows : List (SliceInitRow F)) : Prop where
  row_init_len : ∀ r ∈ rows, r.init.length = w
  row_active_bool : ∀ r ∈ rows, r.active * (1 - r.active) = 0
  row_isStart_bool : ∀ r ∈ rows, r.isStart * (1 - r.isStart) = 0
  row_isEnd_bool : ∀ r ∈ rows, r.isEnd * (1 - r.isEnd) = 0
  row_inactive_start : ∀ r ∈ rows, (1 - r.active) * r.isStart = 0
  row_inactive_end : ∀ r ∈ rows, (1 - r.active) * r.isEnd = 0
  row_end_rem : ∀ r ∈ rows, r.isEnd * (r.rem - 1) = 0
  row_cont_rem_ne_one : ∀ r ∈ rows, (r.active - r.isEnd) * (1 - (r.rem - 1) * r.invRemM1) = 0
  last_row : ∀ (h : 0 < rows.length),
    rows[rows.length - 1].active * (1 - rows[rows.length - 1].isEnd) = 0
  adj_cont_start : ∀ i (hi : i + 1 < rows.length),
    rows[i + 1].active * (1 - rows[i + 1].isStart) = rows[i].active * (1 - rows[i].isEnd)
  adj_curAddr : ∀ i (hi : i + 1 < rows.length),
    (rows[i].active * (1 - rows[i].isEnd)) * (rows[i + 1].curAddr - rows[i].curAddr - 1) = 0
  adj_curTs : ∀ i (hi : i + 1 < rows.length),
    (rows[i].active * (1 - rows[i].isEnd)) * (rows[i + 1].curTs - rows[i].curTs - 1) = 0
  adj_rem : ∀ i (hi : i + 1 < rows.length),
    (rows[i].active * (1 - rows[i].isEnd)) * (rows[i + 1].rem - rows[i].rem + 1) = 0
  adj_init : ∀ i (hi : i + 1 < rows.length),
    ∀ j < w,
      (rows[i].active * (1 - rows[i].isEnd)) *
        (rows[i + 1].init.getD j 0 - rows[i].init.getD j 0) = 0

private theorem ValidSliceInitTable.toSuffix {F : Type} [Field F] {w : Nat}
    {rows : List (SliceInitRow F)} (h : ValidSliceInitTable w rows) :
    ValidSliceInitSuffix w rows :=
  { row_init_len := h.row_init_len
    row_active_bool := h.row_active_bool
    row_isStart_bool := h.row_isStart_bool
    row_isEnd_bool := h.row_isEnd_bool
    row_inactive_start := h.row_inactive_start
    row_inactive_end := h.row_inactive_end
    row_end_rem := h.row_end_rem
    row_cont_rem_ne_one := h.row_cont_rem_ne_one
    last_row := h.last_row
    adj_cont_start := h.adj_cont_start
    adj_curAddr := h.adj_curAddr
    adj_curTs := h.adj_curTs
    adj_rem := h.adj_rem
    adj_init := h.adj_init }

private theorem ValidSliceInitSuffix.tail {F : Type} [Field F] {w : Nat}
    {r : SliceInitRow F} {rest : List (SliceInitRow F)}
    (h : ValidSliceInitSuffix w (r :: rest)) :
    ValidSliceInitSuffix w rest :=
  { row_init_len := fun x hx => h.row_init_len x (List.mem_cons_of_mem _ hx)
    row_active_bool := fun x hx => h.row_active_bool x (List.mem_cons_of_mem _ hx)
    row_isStart_bool := fun x hx => h.row_isStart_bool x (List.mem_cons_of_mem _ hx)
    row_isEnd_bool := fun x hx => h.row_isEnd_bool x (List.mem_cons_of_mem _ hx)
    row_inactive_start := fun x hx => h.row_inactive_start x (List.mem_cons_of_mem _ hx)
    row_inactive_end := fun x hx => h.row_inactive_end x (List.mem_cons_of_mem _ hx)
    row_end_rem := fun x hx => h.row_end_rem x (List.mem_cons_of_mem _ hx)
    row_cont_rem_ne_one := fun x hx => h.row_cont_rem_ne_one x (List.mem_cons_of_mem _ hx)
    last_row := fun hpos => by
      have hlast := h.last_row (by simp)
      have hidx : (r :: rest)[(r :: rest).length - 1]'(by simp) =
          rest[rest.length - 1]'(by omega) := by
        cases rest with
        | nil => simp at hpos
        | cons x xs => simp
      rw [← hidx]
      exact hlast
    adj_cont_start := fun i hi => h.adj_cont_start (i + 1) (by simp; omega)
    adj_curAddr := fun i hi => h.adj_curAddr (i + 1) (by simp; omega)
    adj_curTs := fun i hi => h.adj_curTs (i + 1) (by simp; omega)
    adj_rem := fun i hi => h.adj_rem (i + 1) (by simp; omega)
    adj_init := fun i hi j hj => h.adj_init (i + 1) (by simp; omega) j hj }

private theorem ValidSliceInitSuffix.tail_valid_of_cont_zero {F : Type} [Field F] {w : Nat}
    {r : SliceInitRow F} {rest : List (SliceInitRow F)}
    (h : ValidSliceInitSuffix w (r :: rest))
    (hCont : r.active * (1 - r.isEnd) = 0) :
    ValidSliceInitTable w rest :=
  let hs := h.tail
  { row_init_len := hs.row_init_len
    row_active_bool := hs.row_active_bool
    row_isStart_bool := hs.row_isStart_bool
    row_isEnd_bool := hs.row_isEnd_bool
    row_inactive_start := hs.row_inactive_start
    row_inactive_end := hs.row_inactive_end
    row_end_rem := hs.row_end_rem
    row_cont_rem_ne_one := hs.row_cont_rem_ne_one
    first_row := fun hpos => by
      have hadj := h.adj_cont_start 0 (by simp; omega)
      simpa [hCont] using hadj
    last_row := hs.last_row
    adj_cont_start := hs.adj_cont_start
    adj_curAddr := hs.adj_curAddr
    adj_curTs := hs.adj_curTs
    adj_rem := hs.adj_rem
    adj_init := hs.adj_init }

/-- Peel a single contiguous active segment beginning at `r` (`r.active = 1`). -/
private theorem peel_segment {F : Type} [Field F] [DecidableEq F] {w : Nat} :
    ∀ (rest : List (SliceInitRow F)) (r : SliceInitRow F),
      ValidSliceInitSuffix w (r :: rest) →
      r.active = 1 →
      ∃ (len : Nat) (segTail tail : List (SliceInitRow F)),
        1 ≤ len ∧
        rest = segTail ++ tail ∧
        (r :: segTail).length = len ∧
        r.rem = (len : F) ∧
        (∀ x ∈ segTail, x.isStart = 0) ∧
        sliceInitAllocs w (r :: segTail) =
          (List.range len).map (fun (k : Nat) => ({ width := w, addr := r.curAddr + (k : F) } :
            OfflineRam.AllocEntry F)) ∧
        sliceInitRamEvents w (r :: segTail) =
          (List.range len).map (fun (k : Nat) => (w, r.curAddr + (k : F), r.curTs + (k : F), r.init)) ∧
        ValidSliceInitTable w tail := by
  intro rest
  induction rest with
  | nil =>
    intro r hSuf hAct
    have hLast := hSuf.last_row (by simp)
    simp only [List.length_singleton, Nat.sub_self, List.getElem_cons_zero, hAct, one_mul] at hLast
    have hEnd : r.isEnd = 1 := (sub_eq_zero.mp hLast).symm
    have hRemEq := hSuf.row_end_rem r List.mem_cons_self
    rw [hEnd, one_mul] at hRemEq
    have hRem : r.rem = 1 := sub_eq_zero.mp hRemEq
    refine ⟨1, [], [], le_refl 1, rfl, rfl, by simpa using hRem,
      by simp, ?_, ?_, ?_⟩
    · simp [sliceInitAllocs, hAct]
    · simp [sliceInitRamEvents, hAct]
    · exact hSuf.tail_valid_of_cont_zero (by rw [hAct, hEnd]; ring)
  | cons r' rest' ih =>
    intro r hSuf hAct
    rcases eq_zero_or_one_of_bool (hSuf.row_isEnd_bool r List.mem_cons_self) with hEnd0 | hEnd1
    · have hCont : r.active * (1 - r.isEnd) = 1 := by rw [hAct, hEnd0]; ring
      have hAdjCS := hSuf.adj_cont_start 0 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, hCont] at hAdjCS
      have hAct' : r'.active = 1 := by
        rcases eq_zero_or_one_of_bool
          (hSuf.row_active_bool r' (List.mem_cons_of_mem _ List.mem_cons_self)) with h0 | h1
        · rw [h0, zero_mul] at hAdjCS
          exact absurd hAdjCS zero_ne_one
        · exact h1
      have hStart' : r'.isStart = 0 := by
        rw [hAct', one_mul] at hAdjCS
        linear_combination -hAdjCS
      have hAddr' : r'.curAddr = r.curAddr + 1 := by
        have h := hSuf.adj_curAddr 0 (by simp)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, hCont, one_mul] at h
        linear_combination h
      have hTs' : r'.curTs = r.curTs + 1 := by
        have h := hSuf.adj_curTs 0 (by simp)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, hCont, one_mul] at h
        linear_combination h
      have hRem' : r.rem = r'.rem + 1 := by
        have h := hSuf.adj_rem 0 (by simp)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, hCont, one_mul] at h
        linear_combination -h
      have hInit' : r'.init = r.init := by
        have hLen1 := hSuf.row_init_len r List.mem_cons_self
        have hLen2 := hSuf.row_init_len r' (List.mem_cons_of_mem _ List.mem_cons_self)
        apply list_eq_of_getD_eq (0 : F) (by omega)
        intro j hj
        have h := hSuf.adj_init 0 (by simp) j (by omega)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, hCont, one_mul] at h
        exact sub_eq_zero.mp h
      obtain ⟨len', segTail', tail, hLenPos', hRestEq', hSegLen', hRemEq',
        hNoStart', hAllocs', hRam', hTailValid⟩ := ih r' hSuf.tail hAct'
      refine ⟨len' + 1, r' :: segTail', tail, by omega,
        by simp [hRestEq'], by simp [hSegLen'], ?_, ?_, ?_, ?_, hTailValid⟩
      · rw [hRem', hRemEq']
        push_cast
        ring
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact hStart'
        · exact hNoStart' x hx'
      · have hRange : List.range (len' + 1) = 0 :: (List.range len').map (· + 1) :=
          List.range_succ_eq_map (n := len')
        rw [hRange, List.map_cons, List.map_map]
        simp only [sliceInitAllocs, List.filterMap_cons, hAct, ↓reduceIte, Nat.cast_zero, add_zero]
        congr 1
        change sliceInitAllocs w (r' :: segTail') = _
        rw [hAllocs']
        refine List.map_congr_left fun k _ => ?_
        simp only [Function.comp_def, hAddr', Nat.cast_add, Nat.cast_one]
        congr 1
        ring
      · have hRange : List.range (len' + 1) = 0 :: (List.range len').map (· + 1) :=
          List.range_succ_eq_map (n := len')
        rw [hRange, List.map_cons, List.map_map]
        simp only [sliceInitRamEvents, List.filterMap_cons, hAct, ↓reduceIte, Nat.cast_zero, add_zero]
        congr 1
        change sliceInitRamEvents w (r' :: segTail') = _
        rw [hRam']
        refine List.map_congr_left fun k _ => ?_
        simp only [Function.comp_def, hAddr', hTs', hInit', Nat.cast_add, Nat.cast_one]
        refine Prod.ext rfl (Prod.ext (by ring) (Prod.ext (by ring) rfl))
    · have hRemEq := hSuf.row_end_rem r List.mem_cons_self
      rw [hEnd1, one_mul] at hRemEq
      have hRem : r.rem = 1 := sub_eq_zero.mp hRemEq
      refine ⟨1, [], r' :: rest', le_refl 1, rfl, rfl, by simpa using hRem,
        by simp, ?_, ?_, ?_⟩
      · simp [sliceInitAllocs, hAct]
      · simp [sliceInitRamEvents, hAct]
      · exact hSuf.tail_valid_of_cont_zero (by rw [hAct, hEnd1]; ring)

private theorem sliceInitCalls_eq_nil_of_zero {F : Type} [Field F] [DecidableEq F]
    {w : Nat} {xs : List (SliceInitRow F)} (h : ∀ x ∈ xs, x.isStart = 0) :
    sliceInitCalls w xs = [] := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hx : x.isStart = 0 := h x List.mem_cons_self
    have hne : x.isStart ≠ 1 := by rw [hx]; exact zero_ne_one
    simp only [sliceInitCalls, List.filterMap_cons, hne, ↓reduceIte]
    exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

private theorem sliceInit_segments_core {F : Type} [Field F] [DecidableEq F]
    {w : Nat} (rows : List (SliceInitRow F)) (hTable : ValidSliceInitTable w rows) :
    ∃ segs : List (Nat × F × F × List F),
      (∀ s ∈ segs, 1 ≤ s.1 ∧ s.1 ≤ rows.length ∧ s.2.2.2.length = w) ∧
      (segs.map (·.1)).sum ≤ rows.length ∧
      sliceInitCalls w rows =
        segs.map (fun s =>
          { width := w
            tStart := s.2.2.1
            len := (s.1 : F)
            init := s.2.2.2
            base := s.2.1
            tOut := s.2.2.1 + (s.1 : F) }) ∧
      sliceInitAllocs w rows =
        segs.flatMap (fun s =>
          (List.range s.1).map fun (k : Nat) =>
            { width := w, addr := s.2.1 + (k : F) }) ∧
      sliceInitRamEvents w rows =
        segs.flatMap (fun s =>
          (List.range s.1).map fun (k : Nat) =>
            (w, s.2.1 + (k : F), s.2.2.1 + (k : F), s.2.2.2)) := by
  suffices h : ∀ n : Nat, ∀ rows : List (SliceInitRow F), rows.length = n →
      ValidSliceInitTable w rows →
      ∃ segs : List (Nat × F × F × List F),
        (∀ s ∈ segs, 1 ≤ s.1 ∧ s.1 ≤ rows.length ∧ s.2.2.2.length = w) ∧
        (segs.map (·.1)).sum ≤ rows.length ∧
        sliceInitCalls w rows =
          segs.map (fun s =>
            { width := w
              tStart := s.2.2.1
              len := (s.1 : F)
              init := s.2.2.2
              base := s.2.1
              tOut := s.2.2.1 + (s.1 : F) }) ∧
        sliceInitAllocs w rows =
          segs.flatMap (fun s =>
            (List.range s.1).map fun (k : Nat) =>
              { width := w, addr := s.2.1 + (k : F) }) ∧
        sliceInitRamEvents w rows =
          segs.flatMap (fun s =>
            (List.range s.1).map fun (k : Nat) =>
              (w, s.2.1 + (k : F), s.2.2.1 + (k : F), s.2.2.2)) from
    h rows.length rows rfl hTable
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro rows hlen hTab
    cases rows with
    | nil =>
      exact ⟨[], by simp, by simp, rfl, rfl, rfl⟩
    | cons r rest =>
      rcases eq_zero_or_one_of_bool (hTab.row_active_bool r List.mem_cons_self) with hAct0 | hAct1
      · have hStart0 : r.isStart = 0 := by
          have h := hTab.row_inactive_start r List.mem_cons_self
          rw [hAct0] at h
          simpa using h
        have hEnd0 : r.isEnd = 0 := by
          have h := hTab.row_inactive_end r List.mem_cons_self
          rw [hAct0] at h
          simpa using h
        have hRestTab : ValidSliceInitTable w rest :=
          hTab.toSuffix.tail_valid_of_cont_zero (by rw [hAct0, hEnd0]; ring)
        obtain ⟨segs, hSegs, hSum, hCalls, hAllocs, hRam⟩ :=
          ih rest.length (by rw [← hlen]; simp) rest rfl hRestTab
        have hActNe : r.active ≠ 1 := by rw [hAct0]; exact zero_ne_one
        have hStartNe : r.isStart ≠ 1 := by rw [hStart0]; exact zero_ne_one
        refine ⟨segs, fun s hs => ?_, ?_, ?_, ?_, ?_⟩
        · rcases hSegs s hs with ⟨h1, h2, h3⟩
          exact ⟨h1, by simp; omega, h3⟩
        · simp; omega
        · simpa [sliceInitCalls, List.filterMap_cons, hStartNe] using hCalls
        · simpa [sliceInitAllocs, List.filterMap_cons, hActNe] using hAllocs
        · simpa [sliceInitRamEvents, List.filterMap_cons, hActNe] using hRam
      · have hFirst := hTab.first_row (by simp)
        simp only [List.getElem_cons_zero, hAct1, one_mul] at hFirst
        have hStart1 : r.isStart = 1 := by linear_combination -hFirst
        obtain ⟨len, segTail, tail, hLenPos, hRestEq, hSegLen, hRemEq,
          hNoStart, hSegAllocs, hSegRam, hTailTab⟩ :=
          peel_segment rest r hTab.toSuffix hAct1
        have hRowsSplit : r :: rest = (r :: segTail) ++ tail := by
          simp [hRestEq]
        have hTailLt : tail.length < n := by
          rw [← hlen, hRowsSplit, List.length_append, hSegLen]
          omega
        obtain ⟨segsTail, hSegsTail, hSumTail, hCallsTail, hAllocsTail, hRamTail⟩ :=
          ih tail.length hTailLt tail rfl hTailTab
        have hLenLe : len ≤ (r :: rest).length := by
          rw [hRowsSplit, List.length_append, hSegLen]
          omega
        have hTailLenLe : tail.length ≤ (r :: rest).length := by
          rw [hRowsSplit, List.length_append]
          omega
        refine ⟨(len, r.curAddr, r.curTs, r.init) :: segsTail, ?_, ?_, ?_, ?_, ?_⟩
        · intro s hs
          simp only [List.mem_cons] at hs
          rcases hs with rfl | hs'
          · exact ⟨hLenPos, hLenLe, hTab.row_init_len r List.mem_cons_self⟩
          · rcases hSegsTail s hs' with ⟨h1, h2, h3⟩
            exact ⟨h1, le_trans h2 hTailLenLe, h3⟩
        · simp only [List.map_cons, List.sum_cons]
          rw [hRowsSplit, List.length_append, hSegLen]
          omega
        · rw [hRowsSplit]
          simp only [sliceInitCalls, List.filterMap_append, List.filterMap_cons,
            hStart1, ↓reduceIte, hRemEq, List.map_cons]
          change SliceInitCall.mk w r.curTs (len : F) r.init r.curAddr (r.curTs + (len : F)) ::
              (sliceInitCalls w segTail ++ sliceInitCalls w tail) = _
          rw [sliceInitCalls_eq_nil_of_zero hNoStart, List.nil_append, hCallsTail]
        · rw [hRowsSplit]
          simp only [sliceInitAllocs, List.filterMap_append, List.flatMap_cons]
          change sliceInitAllocs w (r :: segTail) ++ sliceInitAllocs w tail = _
          rw [hSegAllocs, hAllocsTail]
        · rw [hRowsSplit]
          simp only [sliceInitRamEvents, List.filterMap_append, List.flatMap_cons]
          change sliceInitRamEvents w (r :: segTail) ++ sliceInitRamEvents w tail = _
          rw [hSegRam, hRamTail]

/-- **`<SLICE_INIT:w>` Exact Segment Soundness.**

Any trace satisfying `ValidSliceInitTable w rows` under
`OfflineRam.SmallCast F (rows.length + 2)` partitions every active row (zero
orphan active rows) into concrete contiguous segments `(len, base, tStart, init)`
with `1 ≤ len ≤ rows.length`, `(len : F) ≠ 0`, and `init.length = w`, matching
`sliceInitCalls`, `sliceInitAllocs`, and `sliceInitRamEvents` 1-for-1. -/
theorem sliceInit_segments_sound {F : Type} [Field F] [DecidableEq F]
    {w : Nat} {rows : List (SliceInitRow F)}
    (hTable : ValidSliceInitTable w rows)
    (hSmall : OfflineRam.SmallCast F (rows.length + 2)) :
    ∃ segs : List (Nat × F × F × List F),
      (∀ s ∈ segs, 1 ≤ s.1 ∧ s.1 ≤ rows.length ∧ (s.1 : F) ≠ 0 ∧ s.2.2.2.length = w) ∧
      (segs.map (·.1)).sum ≤ rows.length ∧
      sliceInitCalls w rows =
        segs.map (fun s =>
          { width := w
            tStart := s.2.2.1
            len := (s.1 : F)
            init := s.2.2.2
            base := s.2.1
            tOut := s.2.2.1 + (s.1 : F) }) ∧
      sliceInitAllocs w rows =
        segs.flatMap (fun s =>
          (List.range s.1).map fun (k : Nat) =>
            { width := w, addr := s.2.1 + (k : F) }) ∧
      sliceInitRamEvents w rows =
        segs.flatMap (fun s =>
          (List.range s.1).map fun (k : Nat) =>
            (w, s.2.1 + (k : F), s.2.2.1 + (k : F), s.2.2.2)) := by
  obtain ⟨segs, hSegs, hSum, hCalls, hAllocs, hRam⟩ := sliceInit_segments_core rows hTable
  refine ⟨segs, fun s hs => ?_, hSum, hCalls, hAllocs, hRam⟩
  rcases hSegs s hs with ⟨h1, h2, h3⟩
  have hNeZero : (s.1 : F) ≠ 0 := fun h0 => by
    have hs0 := hSmall s.1 (by omega) h0
    omega
  exact ⟨h1, h2, hNeZero, h3⟩

/-- Concrete Goldilocks specialization of `sliceInit_segments_sound` for
`rows.length ≤ 2^39`. -/
theorem goldilocks_sliceInit_segments_sound
    {w : Nat} {rows : List (SliceInitRow Aiur.Library.U32.Goldilocks.F)}
    (hTable : ValidSliceInitTable w rows)
    (hRows : rows.length ≤ 2 ^ 39) :
    ∃ segs : List (Nat × Aiur.Library.U32.Goldilocks.F × Aiur.Library.U32.Goldilocks.F ×
        List Aiur.Library.U32.Goldilocks.F),
      (∀ s ∈ segs, 1 ≤ s.1 ∧ s.1 ≤ rows.length ∧
        (s.1 : Aiur.Library.U32.Goldilocks.F) ≠ 0 ∧ s.2.2.2.length = w) ∧
      (segs.map (·.1)).sum ≤ rows.length ∧
      sliceInitCalls w rows =
        segs.map (fun s =>
          { width := w
            tStart := s.2.2.1
            len := (s.1 : Aiur.Library.U32.Goldilocks.F)
            init := s.2.2.2
            base := s.2.1
            tOut := s.2.2.1 + (s.1 : Aiur.Library.U32.Goldilocks.F) }) ∧
      sliceInitAllocs w rows =
        segs.flatMap (fun s =>
          (List.range s.1).map fun (k : Nat) =>
            { width := w, addr := s.2.1 + (k : Aiur.Library.U32.Goldilocks.F) }) ∧
      sliceInitRamEvents w rows =
        segs.flatMap (fun s =>
          (List.range s.1).map fun (k : Nat) =>
            (w, s.2.1 + (k : Aiur.Library.U32.Goldilocks.F),
              s.2.2.1 + (k : Aiur.Library.U32.Goldilocks.F), s.2.2.2)) :=
  sliceInit_segments_sound hTable
    (OfflineRam.smallCast_zmod Aiur.Library.U32.Goldilocks.modulus (by
      have hMod : 2 ^ 39 + 2 ≤ Aiur.Library.U32.Goldilocks.modulus := by
        norm_num [Aiur.Library.U32.Goldilocks.modulus]
      omega))

/-! ## 3. Pairwise Slice Disjointness and Disjointness from `MutPtr` Allocations -/

private theorem allocPullLedger_append {F : Type}
    (e₁ e₂ : List (OfflineRam.RamEvent F)) :
    OfflineRam.allocPullLedger (e₁ ++ e₂) =
      OfflineRam.allocPullLedger e₁ + OfflineRam.allocPullLedger e₂ := by
  simp [OfflineRam.allocPullLedger, List.map_append, List.sum_append]

private theorem allocPullLedger_of_all_alloc {F : Type}
    {events : List (OfflineRam.RamEvent F)} (hKind : ∀ e ∈ events, e.kind = .alloc) :
    OfflineRam.allocPullLedger events =
      OfflineRam.allocPushLedger (events.map fun e => ⟨e.width, e.addr⟩) := by
  induction events with
  | nil => simp [OfflineRam.allocPullLedger, OfflineRam.allocPushLedger]
  | cons e rest ih =>
    have he : e.kind = .alloc := hKind e List.mem_cons_self
    have hrest := ih fun x hx => hKind x (List.mem_cons_of_mem _ hx)
    simp only [OfflineRam.allocPullLedger, OfflineRam.allocPushLedger,
      List.map_cons, List.sum_cons, he, ↓reduceIte] at hrest ⊢
    rw [hrest]

/-- Any `.alloc`-only `sliceEvents` whose `(width, addr)` projection equals
`sliceInitAllocs w rows` has the same `OfflineRam.allocBalance` as
`sliceInitAllocEvents w rows` (independent of `curTs` or `newVal`). -/
theorem allocBalance_sliceEvents_iff {F : Type} [Field F] [DecidableEq F]
    {w : Nat} {rows : List (SliceInitRow F)}
    {sliceEvents otherEvents : List (OfflineRam.RamEvent F)}
    {allocs : List (OfflineRam.AllocEntry F)}
    (hKind : ∀ e ∈ sliceEvents, e.kind = .alloc)
    (hProj : sliceEvents.map (fun e => (⟨e.width, e.addr⟩ : OfflineRam.AllocEntry F)) =
      sliceInitAllocs w rows) :
    OfflineRam.allocBalance (sliceEvents ++ otherEvents) allocs ↔
      OfflineRam.allocBalance (sliceInitAllocEvents w rows ++ otherEvents) allocs := by
  have hKindInit : ∀ e ∈ sliceInitAllocEvents w rows, e.kind = .alloc := by
    intro e he
    rcases List.mem_map.mp he with ⟨a, _, rfl⟩
    rfl
  have hProjInit : (sliceInitAllocEvents w rows).map
      (fun e => (⟨e.width, e.addr⟩ : OfflineRam.AllocEntry F)) = sliceInitAllocs w rows := by
    simp [sliceInitAllocEvents, List.map_map, Function.comp_def]
  have hPull : OfflineRam.allocPullLedger sliceEvents =
      OfflineRam.allocPullLedger (sliceInitAllocEvents w rows) := by
    rw [allocPullLedger_of_all_alloc hKind, allocPullLedger_of_all_alloc hKindInit,
      hProj, hProjInit]
  simp [OfflineRam.allocBalance, OfflineRam.allocLedger, allocPullLedger_append, hPull]

private theorem flatMap_getElem_at {α β : Type} (xs : List α) (f : α → List β)
    {i k : Nat} (hi : i < xs.length) (hk : k < (f xs[i]).length) :
    ∃ (hpos : ((xs.take i).map fun x => (f x).length).sum + k < (xs.flatMap f).length),
      (xs.flatMap f)[((xs.take i).map fun x => (f x).length).sum + k]'hpos = (f xs[i])[k] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero =>
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add,
        List.getElem_cons_zero, List.flatMap_cons] at hk ⊢
      refine ⟨by rw [List.length_append]; omega, ?_⟩
      rw [List.getElem_append_left hk]
    | succ i' =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      simp only [List.getElem_cons_succ] at hk
      obtain ⟨hpos', hget'⟩ := ih hi hk
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatMap_cons,
        List.getElem_cons_succ]
      have hpos : (f x).length + ((rest.take i').map fun y => (f y).length).sum + k <
          (f x ++ rest.flatMap f).length := by
        rw [List.length_append]
        omega
      refine ⟨hpos, ?_⟩
      have hge : (f x).length ≤ (f x).length +
          ((rest.take i').map fun y => (f y).length).sum + k := by omega
      rw [List.getElem_append_right hge]
      have hidxEq : (rest.flatMap f)[(f x).length + ((rest.take i').map fun y => (f y).length).sum + k -
          (f x).length]'(by omega) =
          (rest.flatMap f)[((rest.take i').map fun y => (f y).length).sum + k]'hpos' := by
        congr 1
        omega
      exact hidxEq.trans hget'

private theorem take_sum_lt_of_lt {α : Type} (xs : List α) (g : α → Nat)
    {i j k : Nat} (hi : i < xs.length) (hj : j < xs.length)
    (hij : i < j) (hk : k < g xs[i]) :
    ((xs.take i).map g).sum + k < ((xs.take j).map g).sum := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons x rest ih =>
    cases j with
    | zero => omega
    | succ j' =>
      cases i with
      | zero =>
        simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add,
          List.take_succ_cons, List.map_cons, List.sum_cons]
        simp only [List.getElem_cons_zero] at hk
        omega
      | succ i' =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi hj
        simp only [List.getElem_cons_succ] at hk
        have hsub := ih hi hj (by omega) hk
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
        omega

/-- **Pairwise Slice Disjointness and Disjointness from Single-Cell Allocations.**

Combining `sliceInit_segments_sound` with `OfflineRam.alloc_unique_per_addr`,
under any valid (`Nodup`) allocation table balancing all `<SLICE_INIT:w>`
allocations together with `otherEvents`:
1. All allocated slice intervals `[base_i, base_i + len_i)` are pairwise
   disjoint (and internally duplicate-free):
   `base_i + k₁ = base_j + k₂ → i = j ∧ k₁ = k₂`.
2. Every cell of every allocated slice interval is disjoint from every `.alloc`
   event in `otherEvents` of width `w`. -/
theorem sliceInit_disjoint_from_allocs {F : Type} [Field F] [DecidableEq F]
    {w : Nat} {rows : List (SliceInitRow F)}
    {otherEvents : List (OfflineRam.RamEvent F)}
    {allocs : List (OfflineRam.AllocEntry F)}
    (hTable : ValidSliceInitTable w rows)
    (hSmall : OfflineRam.SmallCast F (rows.length + 2))
    (hValid : OfflineRam.AllocTableValid allocs)
    (hBal : OfflineRam.allocBalance (sliceInitAllocEvents w rows ++ otherEvents) allocs) :
    ∃ segs : List (Nat × F × F × List F),
      (∀ s ∈ segs, 1 ≤ s.1 ∧ s.1 ≤ rows.length ∧ (s.1 : F) ≠ 0 ∧ s.2.2.2.length = w) ∧
      (segs.map (·.1)).sum ≤ rows.length ∧
      sliceInitCalls w rows =
        segs.map (fun s =>
          { width := w
            tStart := s.2.2.1
            len := (s.1 : F)
            init := s.2.2.2
            base := s.2.1
            tOut := s.2.2.1 + (s.1 : F) }) ∧
      sliceInitAllocs w rows =
        segs.flatMap (fun s =>
          (List.range s.1).map fun (k : Nat) =>
            { width := w, addr := s.2.1 + (k : F) }) ∧
      sliceInitRamEvents w rows =
        segs.flatMap (fun s =>
          (List.range s.1).map fun (k : Nat) =>
            (w, s.2.1 + (k : F), s.2.2.1 + (k : F), s.2.2.2)) ∧
      (∀ (i j : Nat) (hi : i < segs.length) (hj : j < segs.length)
         (k₁ k₂ : Nat), k₁ < segs[i].1 → k₂ < segs[j].1 →
         segs[i].2.1 + (k₁ : F) = segs[j].2.1 + (k₂ : F) → i = j ∧ k₁ = k₂) ∧
      (∀ (i : Nat) (hi : i < segs.length) (k : Nat), k < segs[i].1 →
         ∀ e ∈ otherEvents, e.kind = .alloc → e.width = w →
           segs[i].2.1 + (k : F) ≠ e.addr) := by
  obtain ⟨segs, hSegs, hSum, hCalls, hAllocs, hRam⟩ :=
    sliceInit_segments_sound hTable hSmall
  let f : (Nat × F × F × List F) → List (OfflineRam.AllocEntry F) :=
    fun s => (List.range s.1).map fun (k : Nat) => { width := w, addr := s.2.1 + (k : F) }
  let events := sliceInitAllocEvents w rows ++ otherEvents
  have hLenEv : (sliceInitAllocEvents w rows).length = (sliceInitAllocs w rows).length :=
    List.length_map _
  have hEvLeft : ∀ p (hp : p < (sliceInitAllocs w rows).length),
      events[p]'(by simp [events, hLenEv]; omega) =
        { width := (sliceInitAllocs w rows)[p].width
          addr := (sliceInitAllocs w rows)[p].addr
          kind := .alloc
          prevTs := 0
          curTs := 0
          oldVal := []
          newVal := [] } := by
    intro p hp
    have hp' : p < (sliceInitAllocEvents w rows).length := by omega
    rw [show events[p]'(by simp [events, hLenEv]; omega) =
      (sliceInitAllocEvents w rows)[p]'hp' from List.getElem_append_left hp']
    simp [sliceInitAllocEvents]
  have hNodupAllocs : (sliceInitAllocs w rows).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro p q hpq
    have hpLt : p.val < events.length := by simp [events, hLenEv]; omega
    have hqLt : q.val < events.length := by simp [events, hLenEv]; omega
    have hep := hEvLeft p.val p.isLt
    have heq := hEvLeft q.val q.isLt
    have hEqIdx : p.val = q.val :=
      OfflineRam.alloc_unique_per_addr hValid hBal hpLt hqLt
        (by rw [hep]) (by rw [heq])
        (by rw [hep, heq]; exact congrArg OfflineRam.AllocEntry.width hpq)
        (by rw [hep, heq]; exact congrArg OfflineRam.AllocEntry.addr hpq)
    exact Fin.ext hEqIdx
  refine ⟨segs, hSegs, hSum, hCalls, hAllocs, hRam, ?_, ?_⟩
  · intro i j hi hj k₁ k₂ hk₁ hk₂ hAddrEq
    have hk₁' : k₁ < (f segs[i]).length := by simp [f, hk₁]
    have hk₂' : k₂ < (f segs[j]).length := by simp [f, hk₂]
    obtain ⟨hpos₁, hget₁⟩ := flatMap_getElem_at segs f hi hk₁'
    obtain ⟨hpos₂, hget₂⟩ := flatMap_getElem_at segs f hj hk₂'
    have hEntryEq : (segs.flatMap f)[((segs.take i).map fun x => (f x).length).sum + k₁]'hpos₁ =
        (segs.flatMap f)[((segs.take j).map fun x => (f x).length).sum + k₂]'hpos₂ := by
      rw [hget₁, hget₂]
      simp [f, hAddrEq]
    have hNodupFlat : (segs.flatMap f).Nodup := hAllocs ▸ hNodupAllocs
    have hPosEq : ((segs.take i).map fun x => (f x).length).sum + k₁ =
        ((segs.take j).map fun x => (f x).length).sum + k₂ := by
      have hinj := List.nodup_iff_injective_getElem.mp hNodupFlat
      exact congrArg Fin.val (hinj (a₁ := ⟨_, hpos₁⟩) (a₂ := ⟨_, hpos₂⟩) hEntryEq)
    rcases Nat.lt_trichotomy i j with hlt | heq | hgt
    · exfalso
      have hStrict := take_sum_lt_of_lt segs (fun x => (f x).length) hi hj hlt hk₁'
      omega
    · subst heq
      exact ⟨rfl, by omega⟩
    · exfalso
      have hStrict := take_sum_lt_of_lt segs (fun x => (f x).length) hj hi hgt hk₂'
      omega
  · intro i hi k hk e heMem heKind heWidth hAddrEq
    have hk' : k < (f segs[i]).length := by simp [f, hk]
    obtain ⟨hpos, hget⟩ := flatMap_getElem_at segs f hi hk'
    let p := ((segs.take i).map fun x => (f x).length).sum + k
    have hpAllocs : p < (sliceInitAllocs w rows).length := by rw [hAllocs]; exact hpos
    have hpEntry : (sliceInitAllocs w rows)[p]'hpAllocs =
        { width := w, addr := segs[i].2.1 + (k : F) } := by
      have h1 : (sliceInitAllocs w rows)[p]'hpAllocs = (segs.flatMap f)[p]'hpos := by
        simp only [hAllocs, f]
      rw [h1, hget]
      simp [f]
    obtain ⟨q', hq'Lt, hq'Eq⟩ := List.getElem_of_mem heMem
    let q := (sliceInitAllocEvents w rows).length + q'
    have hpEv : p < events.length := by simp [events, hLenEv]; omega
    have hqEv : q < events.length := by simp [events, q]; omega
    have hep := hEvLeft p hpAllocs
    have heq : events[q]'hqEv = e := by
      have hge : (sliceInitAllocEvents w rows).length ≤ q := by omega
      rw [show events[q]'hqEv = otherEvents[q - (sliceInitAllocEvents w rows).length]'(by omega)
        from List.getElem_append_right hge]
      simpa [q] using hq'Eq
    have hEqIdx : p = q :=
      OfflineRam.alloc_unique_per_addr hValid hBal hpEv hqEv
        (by rw [hep]) (by rw [heq]; exact heKind)
        (by rw [hep, hpEntry, heq, heWidth])
        (by rw [hep, hpEntry, heq, hAddrEq])
    omega

/-! ## 4. Non-Vacuity Witness (2-Segment Goldilocks `<SLICE_INIT:1>`) -/

/-- Non-vacuity witness: a concrete 2-segment Goldilocks `<SLICE_INIT:1>` trace
(slice 1: `len = 3, base = 0, tStart = 1, init = [42]`; slice 2:
`len = 2, base = 3, tStart = 10, init = [99]`; plus 1 trailing inactive padding
row, and a single-cell `MutPtr` allocation at `addr = 5`), instantiating
`ValidSliceInitTable`, `sliceInit_segments_sound`,
`sliceInit_disjoint_from_allocs`, `goldilocks_boundsCheck_nat_lt`, and
`goldilocks_subSliceBounds_nat_le`. -/
theorem sliceInit_sound_goldilocks_nonvacuity :
    ∃ (rows : List (SliceInitRow Aiur.Library.U32.Goldilocks.F))
      (otherEvents : List (OfflineRam.RamEvent Aiur.Library.U32.Goldilocks.F))
      (allocs : List (OfflineRam.AllocEntry Aiur.Library.U32.Goldilocks.F))
      (segs : List (Nat × Aiur.Library.U32.Goldilocks.F × Aiur.Library.U32.Goldilocks.F ×
        List Aiur.Library.U32.Goldilocks.F)),
      ValidSliceInitTable 1 rows ∧
      OfflineRam.AllocTableValid allocs ∧
      OfflineRam.allocBalance (sliceInitAllocEvents 1 rows ++ otherEvents) allocs ∧
      sliceInitCalls 1 rows =
        [{ width := 1, tStart := 1, len := 3, init := [42], base := 0, tOut := 4 },
         { width := 1, tStart := 10, len := 2, init := [99], base := 3, tOut := 12 }] ∧
      sliceInitAllocs 1 rows =
        segs.flatMap (fun s =>
          (List.range s.1).map fun (k : Nat) =>
            { width := 1, addr := s.2.1 + (k : Aiur.Library.U32.Goldilocks.F) }) ∧
      sliceInitRamEvents 1 rows =
        segs.flatMap (fun s =>
          (List.range s.1).map fun (k : Nat) =>
            (1, s.2.1 + (k : Aiur.Library.U32.Goldilocks.F),
              s.2.2.1 + (k : Aiur.Library.U32.Goldilocks.F), s.2.2.2)) ∧
      (∀ (i j : Nat) (hi : i < segs.length) (hj : j < segs.length)
         (k₁ k₂ : Nat), k₁ < segs[i].1 → k₂ < segs[j].1 →
         segs[i].2.1 + (k₁ : Aiur.Library.U32.Goldilocks.F) =
           segs[j].2.1 + (k₂ : Aiur.Library.U32.Goldilocks.F) → i = j ∧ k₁ = k₂) ∧
      (∀ (i : Nat) (hi : i < segs.length) (k : Nat), k < segs[i].1 →
         ∀ e ∈ otherEvents, e.kind = .alloc → e.width = 1 →
           segs[i].2.1 + (k : Aiur.Library.U32.Goldilocks.F) ≠ e.addr) ∧
      (∃ idx : Nat, idx < 3 ∧ (2 : Aiur.Library.U32.Goldilocks.F) = (idx : Aiur.Library.U32.Goldilocks.F)) ∧
      (∃ start newLen : Nat, start + newLen ≤ 3 ∧
        (1 : Aiur.Library.U32.Goldilocks.F) = (start : Aiur.Library.U32.Goldilocks.F) ∧
        (2 : Aiur.Library.U32.Goldilocks.F) = (newLen : Aiur.Library.U32.Goldilocks.F)) := by
  let GF := Aiur.Library.U32.Goldilocks.F
  let r0 : SliceInitRow GF :=
    { active := 1, isStart := 1, isEnd := 0, curAddr := 0, rem := 3, curTs := 1,
      invRemM1 := (2 : GF)⁻¹, init := [42] }
  let r1 : SliceInitRow GF :=
    { active := 1, isStart := 0, isEnd := 0, curAddr := 1, rem := 2, curTs := 2,
      invRemM1 := 1, init := [42] }
  let r2 : SliceInitRow GF :=
    { active := 1, isStart := 0, isEnd := 1, curAddr := 2, rem := 1, curTs := 3,
      invRemM1 := 0, init := [42] }
  let r3 : SliceInitRow GF :=
    { active := 1, isStart := 1, isEnd := 0, curAddr := 3, rem := 2, curTs := 10,
      invRemM1 := 1, init := [99] }
  let r4 : SliceInitRow GF :=
    { active := 1, isStart := 0, isEnd := 1, curAddr := 4, rem := 1, curTs := 11,
      invRemM1 := 0, init := [99] }
  let r5 : SliceInitRow GF :=
    { active := 0, isStart := 0, isEnd := 0, curAddr := 0, rem := 0, curTs := 0,
      invRemM1 := 0, init := [0] }
  let rows : List (SliceInitRow GF) := [r0, r1, r2, r3, r4, r5]
  have h2ne : (2 : GF) ≠ 0 := by
    have hSmall := goldilocks_smallCast_pow49
    intro h0
    have h2 : (2 : Nat) = 0 := hSmall 2 (by norm_num) (by simpa using h0)
    omega
  have hTable : ValidSliceInitTable 1 rows :=
    { row_init_len := by
        intro r hr
        simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      row_active_bool := by
        intro r hr
        simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [r0, r1, r2, r3, r4, r5]
      row_isStart_bool := by
        intro r hr
        simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [r0, r1, r2, r3, r4, r5]
      row_isEnd_bool := by
        intro r hr
        simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [r0, r1, r2, r3, r4, r5]
      row_inactive_start := by
        intro r hr
        simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [r0, r1, r2, r3, r4, r5]
      row_inactive_end := by
        intro r hr
        simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [r0, r1, r2, r3, r4, r5]
      row_end_rem := by
        intro r hr
        simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [r0, r1, r2, r3, r4, r5]
      row_cont_rem_ne_one := by
        intro r hr
        simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        · change (1 - 0 : GF) * (1 - (3 - 1) * (2 : GF)⁻¹) = 0
          have h3 : (3 : GF) - 1 = 2 := by ring
          rw [h3, mul_inv_cancel₀ h2ne]
          ring
        · change (1 - 0 : GF) * (1 - (2 - 1) * 1) = 0; ring
        · change (1 - 1 : GF) * (1 - (1 - 1) * 0) = 0; ring
        · change (1 - 0 : GF) * (1 - (2 - 1) * 1) = 0; ring
        · change (1 - 1 : GF) * (1 - (1 - 1) * 0) = 0; ring
        · change (0 - 0 : GF) * (1 - (0 - 1) * 0) = 0; ring
      first_row := by intro _; simp [rows, r0]
      last_row := by intro _; simp [rows, r5]
      adj_cont_start := by
        intro i hi
        simp only [rows, List.length_cons, List.length_nil] at hi
        match i with
        | 0 => simp [rows, r0, r1]
        | 1 => simp [rows, r1, r2]
        | 2 => simp [rows, r2, r3]
        | 3 => simp [rows, r3, r4]
        | 4 => simp [rows, r4, r5]
        | n + 5 => omega
      adj_curAddr := by
        intro i hi
        simp only [rows, List.length_cons, List.length_nil] at hi
        match i with
        | 0 => change (1 * (1 - 0) : GF) * (1 - 0 - 1) = 0; ring
        | 1 => change (1 * (1 - 0) : GF) * (2 - 1 - 1) = 0; ring
        | 2 => change (1 * (1 - 1) : GF) * (3 - 2 - 1) = 0; ring
        | 3 => change (1 * (1 - 0) : GF) * (4 - 3 - 1) = 0; ring
        | 4 => change (1 * (1 - 1) : GF) * (0 - 4 - 1) = 0; ring
        | n + 5 => omega
      adj_curTs := by
        intro i hi
        simp only [rows, List.length_cons, List.length_nil] at hi
        match i with
        | 0 => change (1 * (1 - 0) : GF) * (2 - 1 - 1) = 0; ring
        | 1 => change (1 * (1 - 0) : GF) * (3 - 2 - 1) = 0; ring
        | 2 => change (1 * (1 - 1) : GF) * (10 - 3 - 1) = 0; ring
        | 3 => change (1 * (1 - 0) : GF) * (11 - 10 - 1) = 0; ring
        | 4 => change (1 * (1 - 1) : GF) * (0 - 11 - 1) = 0; ring
        | n + 5 => omega
      adj_rem := by
        intro i hi
        simp only [rows, List.length_cons, List.length_nil] at hi
        match i with
        | 0 => change (1 * (1 - 0) : GF) * (2 - 3 + 1) = 0; ring
        | 1 => change (1 * (1 - 0) : GF) * (1 - 2 + 1) = 0; ring
        | 2 => change (1 * (1 - 1) : GF) * (2 - 1 + 1) = 0; ring
        | 3 => change (1 * (1 - 0) : GF) * (1 - 2 + 1) = 0; ring
        | 4 => change (1 * (1 - 1) : GF) * (0 - 1 + 1) = 0; ring
        | n + 5 => omega
      adj_init := by
        intro i hi j hj
        have hj0 : j = 0 := by omega
        subst hj0
        simp only [rows, List.length_cons, List.length_nil] at hi
        match i with
        | 0 => change (1 * (1 - 0) : GF) * (42 - 42) = 0; ring
        | 1 => change (1 * (1 - 0) : GF) * (42 - 42) = 0; ring
        | 2 => change (1 * (1 - 1) : GF) * (99 - 42) = 0; ring
        | 3 => change (1 * (1 - 0) : GF) * (99 - 99) = 0; ring
        | 4 => change (1 * (1 - 1) : GF) * (0 - 99) = 0; ring
        | n + 5 => omega }
  let otherEvents : List (OfflineRam.RamEvent GF) :=
    [{ width := 1, addr := 5, kind := .alloc, prevTs := 0, curTs := 20, oldVal := [], newVal := [7] }]
  let allocs : List (OfflineRam.AllocEntry GF) :=
    OfflineRam.consecutiveAllocsForWidth (F := GF) 1 6
  have hAllocValid : OfflineRam.AllocTableValid allocs :=
    OfflineRam.allocTableValid_consecutiveForWidth goldilocks_smallCast_pow49 (by norm_num)
  have hAllocBal : OfflineRam.allocBalance (sliceInitAllocEvents 1 rows ++ otherEvents) allocs := by
    have h0ne1 : (0 : GF) ≠ 1 := zero_ne_one
    have hEqAllocs : (sliceInitAllocEvents 1 rows ++ otherEvents).map
        (fun e => (⟨e.width, e.addr⟩ : OfflineRam.AllocEntry GF)) = allocs := by
      simp [sliceInitAllocEvents, sliceInitAllocs, otherEvents, allocs,
        OfflineRam.consecutiveAllocsForWidth, rows, r0, r1, r2, r3, r4, r5, h0ne1,
        List.range_succ]
    have hAllAlloc : ∀ e ∈ sliceInitAllocEvents 1 rows ++ otherEvents, e.kind = .alloc := by
      intro e he
      rcases List.mem_append.mp he with he₁ | he₂
      · rcases List.mem_map.mp he₁ with ⟨a, _, rfl⟩
        rfl
      · simp only [otherEvents, List.mem_singleton] at he₂
        subst he₂
        rfl
    rw [OfflineRam.allocBalance, OfflineRam.allocLedger,
      allocPullLedger_of_all_alloc hAllAlloc, hEqAllocs, sub_self]
  have hSmallRows : OfflineRam.SmallCast GF (rows.length + 2) :=
    OfflineRam.smallCast_mono goldilocks_smallCast_pow49 (by simp [rows])
  obtain ⟨segs, _, _, _, hAllocsSeg, hRamSeg, hDisjSegs, hDisjOther⟩ :=
    sliceInit_disjoint_from_allocs hTable hSmallRows hAllocValid hAllocBal
  have hCalls : sliceInitCalls 1 rows =
      [{ width := 1, tStart := 1, len := 3, init := [42], base := 0, tOut := 4 },
       { width := 1, tStart := 10, len := 2, init := [99], base := 3, tOut := 12 }] := by
    have h0ne1 : (0 : GF) ≠ 1 := zero_ne_one
    simp only [sliceInitCalls, rows, r0, r1, r2, r3, r4, r5, List.filterMap_cons,
      List.filterMap_nil, ↓reduceIte, h0ne1]
    have h4 : (1 : GF) + 3 = 4 := by ring
    have h12 : (10 : GF) + 2 = 12 := by ring
    simp [h4, h12]
  have hBnd := goldilocks_boundsCheck_nat_lt (len := 3) (by norm_num) (idxF := (2 : GF))
    (inRange48_of_nat_lt (n := 2) (by norm_num))
    (by
      have h0 : ((3 : Nat) : GF) - 1 - (2 : GF) = ((0 : Nat) : GF) := by push_cast; ring
      rw [h0]
      exact inRange48_of_nat_lt (n := 0) (by norm_num))
  have hSub := goldilocks_subSliceBounds_nat_le (len := 3) (by norm_num)
    (startF := (1 : GF)) (newLenF := (2 : GF))
    (inRange48_of_nat_lt (n := 1) (by norm_num))
    (inRange48_of_nat_lt (n := 2) (by norm_num))
    (by
      have h0 : ((3 : Nat) : GF) - (1 : GF) - (2 : GF) = ((0 : Nat) : GF) := by push_cast; ring
      rw [h0]
      exact inRange48_of_nat_lt (n := 0) (by norm_num))
  exact ⟨rows, otherEvents, allocs, segs, hTable, hAllocValid, hAllocBal, hCalls,
    hAllocsSeg, hRamSeg, hDisjSegs, hDisjOther, hBnd, hSub⟩

end Aiur.Mutable.Circuit.Slice
