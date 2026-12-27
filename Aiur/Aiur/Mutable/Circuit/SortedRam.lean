import Aiur.Library.U32.Goldilocks
import Aiur.Mutable.Circuit.OfflineRam
import Aiur.Mutable.Circuit.Slice
import Aiur.Mutable.Circuit.Soundness
import Aiur.Mutable.MultiStark
import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option backward.do.legacy false

/-!
# Offloaded Sorted Memory Checking (`<MEM_TRACE:w>`) Soundness, Completeness & Multi-STARK Bridge

Formal soundness, completeness, Multi-STARK AIR lowering, and end-to-end Goldilocks
certification for the offloaded sorted `<MEM_TRACE:w>` architecture that replaces
inline Spice RAM (`2 RAM + 3 RANGE16` lookups per access, `<ALLOC:w>`, `<RAM_FINAL:w>`)
with:
- **1-lookup function chip RAM pushes:** every executed `Alloc`, `Read`, `Write`,
  `SliceRead`, `SliceWrite` (and every active row of `<SLICE_INIT:w>`) pushes one tuple
  `[ramTag, w, addr, ts, op, val_0, ..., val_{w-1}]` (`op ∈ {0, 1, 2}` for
  `Alloc`, `Read`, `Write`) with zero `t_prev`, zero `old_val`, zero `ALLOC` lookups,
  and zero timestamp `RANGE16` lookups inside function chips;
- **One sorted `<MEM_TRACE:w>` chip per width `w`** (`mainWidth = w + 7`, all 10 AIR
  constraints strictly degree ≤ 3, 3 lookups: 1 `RAM` pull + 2 `RANGE16` pushes on
  16-bit timestamp-difference limbs `d0, d1`).

## Contents

1. **Abstract Sorted Memory Protocol (`SortedRamEvent`, `SortedMemRow`,
   `ValidSortedMemTable`, `sortedRamLedger`):**
   - Structural AIR invariants (`sortedMemTable_onehot`, `sortedMemTable_active_prefix`,
     `sortedMemTable_addr_eq_allocCount`, `sortedMemTable_addr_strict_blocks`,
     `sortedMemTable_unique_alloc`, `sortedMemTable_ts_strict_mono`,
     `sortedMemTable_read_continuity`).
   - Slice interval disjointness without `<ALLOC:w>` (`sorted_alloc_unique_per_addr`,
     `sorted_sliceInit_disjoint`).
   - Parametric soundness and Spice witness synthesis (`sorted_ram_replay_sound`),
     concrete Goldilocks specialization (`goldilocks_sorted_ram_replay_sound`), and
     constructive completeness (`sorted_ram_replay_complete`).
2. **Exact Multi-STARK Lowering & End-to-End Goldilocks Bridge:**
   - `lowerSortedMemChip`, `lowerSortedMemChip_degree_le_three`, `lowerSortedMemChip_sound`.
   - `lowerSortedSliceInitChip` (2 lookups, zero `ALLOC` pull), `lowerSortedSliceInitChip_sound`.
   - `SortedMutChip`, `lowerSortedMutChip`, `lowerSortedMutSystem`,
     `lowerSortedMutSystem_goldilocks_bridge`, and `sorted_mutable_circuit_sound_goldilocks`.
3. **Concrete Goldilocks Non-Vacuity Witness:**
   - `sorted_mutable_circuit_sound_goldilocks_nonvacuity` exercising 2-cell `Alloc`,
     interleaved out-of-order `Write`/`Read`, and `AllocSlice` + `SliceWrite` + `SliceRead`.

Zero `sorry`, zero `native_decide`, zero `bv_decide`, zero `partial`/`unsafe`, standard
axioms `[propext, Classical.choice, Quot.sound]` only.
-/

namespace Aiur.Mutable.Circuit.SortedRam

open Aiur.MultiStarkSpec (AirExpr AirLookup CircuitInput callTag romTag lowerPoly
  eval_lowerPoly FixedMapMeta lowerFixedTables lowerRomCircuits lowerScalarRomCircuit
  CompiledCircuit goldilocksExtDegree)
open Aiur.MultiStarkBridge (CircuitTrace CircuitAirSatisfied CircuitRowSatisfied
  airLookupLedger circuitRowLedger circuitLedger compileRetune evalExpr_lowerPoly)
open Aiur.Mutable
open Aiur.Mutable.Circuit
open Aiur.Mutable.MultiStark (ramTag allocTag range16Tag sliceInitTag range16Height
  Range16PrepValid lowerRange16Chip lowerRange16Chip_sound lowerRange16Chip_ledger_tag
  intCastAddHom encodeRange16Tuple encodeSliceInitCall encodeMutCallClaim
  encodeMutBusClaim MutBusMsg eraseMutCallPayload eraseMutCallPayload_of_ne_sliceInit
  eraseMutCallPayload_mk_of_ne_sliceInit eraseMutCallPayload_sliceInitOp
  mapClaimMsg mapRowMsg mapRowMsg_validTiming mapRowMsg_mutCalls mapRowMsg_ramTicks
  mapRowMsg_ownTicks
  restrictBus restrictBus_apply restrictBus_zero restrictBus_add restrictBus_list_sum
  restrictBus_eq_self_of_support restrictBus_eq_zero_of_disjoint
  InputRowSatisfied InputAirSatisfied inputRowLedger inputLedger
  compileRetune_airSatisfied_iff compileRetune_ledger_eq
  toSliceInitRow extractSliceInitRows sliceSegmentToActiveRow
  sliceSegmentToActiveRow_validTiming sliceSegmentToActiveRow_mutCalls
  sliceSegmentToActiveRow_ownTicks extractSliceSegmentsGF extractSystemSliceSegmentsGF
  lowerMutSend lowerMutRomAccess lowerRangeCheck lowerSliceInitOp mutChipReceiveArgs
  sliceInitOpEvalToCall lowerFixedTables_ledger_support lowerScalarRom_ledger_support
  callTag_ne_romTag callTag_ne_ramTag callTag_ne_range16Tag callTag_ne_sliceInitTag
  romTag_ne_ramTag romTag_ne_range16Tag romTag_ne_sliceInitTag
  ramTag_ne_range16Tag ramTag_ne_sliceInitTag range16Tag_ne_sliceInitTag
  smallCast_goldilocks_seven mapDomain_list_sum mapRange_list_sum
  mapDomain_eq_zero_of_injOn encodeSliceInitCall_injOn encodeMutCallClaim_injOn
  PayloadHasShape)
open Aiur.Tiling (Ledger)

private theorem ramOpKind_beq_iff (a b : OfflineRam.RamOpKind) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

local instance : LawfulBEq OfflineRam.RamOpKind where
  eq_of_beq h := (ramOpKind_beq_iff _ _).mp h
  rfl := (ramOpKind_beq_iff _ _).mpr rfl

/-! ## 1. Abstract Sorted Memory Protocol (`<MEM_TRACE:w>`) -/

section AbstractSortedRam

/-- Numeric operation tag on the 1-lookup sorted `RAM` bus:
`0 = Alloc`, `1 = Read`, `2 = Write`. -/
def opCode : OfflineRam.RamOpKind → Nat
  | .alloc => 0
  | .read  => 1
  | .write => 2

theorem opCode_lt_three (k : OfflineRam.RamOpKind) : opCode k < 3 := by
  cases k <;> decide

theorem opCode_inj {k₁ k₂ : OfflineRam.RamOpKind} (h : opCode k₁ = opCode k₂) : k₁ = k₂ := by
  cases k₁ <;> cases k₂ <;> simp [opCode] at h ⊢

theorem opCode_cast_inj {F : Type} [Field F] {k₁ k₂ : OfflineRam.RamOpKind}
    (hSmall : OfflineRam.SmallCast F 3) (h : (opCode k₁ : F) = (opCode k₂ : F)) :
    k₁ = k₂ :=
  opCode_inj (OfflineRam.smallCast_inj hSmall (opCode_lt_three k₁) (opCode_lt_three k₂) h)

/-- A single chronological 1-lookup RAM event emitted by a function chip or `<SLICE_INIT:w>`.
Carries NO `prevTs` and NO `oldVal`. -/
structure SortedRamEvent (F : Type) where
  width : Nat
  addr : F
  curTs : Nat
  kind : OfflineRam.RamOpKind
  val : List F
  deriving Repr, DecidableEq

/-- Abstract sorted RAM bus tuple `(width, addr, ts, kind, val)`. -/
abbrev SortedRamTuple (F : Type) := Nat × F × F × OfflineRam.RamOpKind × List F

/-- Project a chronological `SortedRamEvent F` to its `SortedRamTuple F`. -/
def SortedRamEvent.toTuple {F : Type} [NatCast F] (e : SortedRamEvent F) : SortedRamTuple F :=
  (e.width, e.addr, (e.curTs : F), e.kind, e.val)

/-- A single trace row of the sorted `<MEM_TRACE:w>` chip (`mainWidth = w + 7` for `K = 32`). -/
structure SortedMemRow (F : Type) where
  active : F
  addr : F
  ts : F
  isRead : F
  isWrite : F
  d0 : F
  d1 : F
  val : List F
  deriving Repr, DecidableEq

/-- Derived degree-1 alloc indicator `is_alloc := active - is_read - is_write`. -/
def SortedMemRow.isAlloc {F : Type} [Sub F] (r : SortedMemRow F) : F :=
  r.active - r.isRead - r.isWrite

/-- Derived degree-1 same-address continuation indicator `same_addr := is_read + is_write`. -/
def SortedMemRow.sameAddr {F : Type} [Add F] (r : SortedMemRow F) : F :=
  r.isRead + r.isWrite

/-- Derived degree-1 operation tag `op := is_read + 2 * is_write`. -/
def SortedMemRow.op {F : Type} [Add F] [Mul F] [OfNat F 2] (r : SortedMemRow F) : F :=
  r.isRead + (2 : F) * r.isWrite

/-- Decoded operation kind of a `<MEM_TRACE:w>` row. -/
def SortedMemRow.kind {F : Type} [One F] [DecidableEq F] (r : SortedMemRow F) :
    OfflineRam.RamOpKind :=
  if r.isRead = 1 then .read
  else if r.isWrite = 1 then .write
  else .alloc

/-- Project an active `<MEM_TRACE:w>` row to its `SortedRamTuple F`. -/
def SortedMemRow.toTuple {F : Type} [One F] [DecidableEq F] (w : Nat) (r : SortedMemRow F) :
    SortedRamTuple F :=
  (w, r.addr, r.ts, r.kind, r.val)

/-- Inactive all-zero padding row for `<MEM_TRACE:w>`. -/
def SortedMemRow.padding {F : Type} [Zero F] (w : Nat) : SortedMemRow F :=
  { active := 0, addr := 0, ts := 0, isRead := 0, isWrite := 0, d0 := 0, d1 := 0,
    val := List.replicate w 0 }

/-- Algebraic validity of a sorted `<MEM_TRACE:w>` table capturing all 10 AIR constraints:
1–4. Booleanity of `active`, `isRead`, `isWrite`, and `isAlloc := active - isRead - isWrite`.
5–6. First-row boundary: `addr = 0` and `isRead + isWrite = 0`.
7. Active prefix: `active' * (active - 1) = 0`.
8. Address transition: `active' * (addr' - addr - isAlloc') = 0`.
9. Timestamp difference limb equation:
   `(isRead' + isWrite') * (ts' - ts - 1 - d0' - 65536 * d1') = 0`.
10. Read value continuity: `isRead' * (val'[j] - val[j]) = 0` for all `j < w`. -/
structure ValidSortedMemTable {F : Type} [Field F] (w : Nat)
    (rows : List (SortedMemRow F)) : Prop where
  row_val_len : ∀ r ∈ rows, r.val.length = w
  row_active_bool : ∀ r ∈ rows, r.active * (r.active - 1) = 0
  row_isRead_bool : ∀ r ∈ rows, r.isRead * (r.isRead - 1) = 0
  row_isWrite_bool : ∀ r ∈ rows, r.isWrite * (r.isWrite - 1) = 0
  row_isAlloc_bool : ∀ r ∈ rows, r.isAlloc * (r.isAlloc - 1) = 0
  first_addr : ∀ (h : 0 < rows.length), rows[0].addr = 0
  first_not_rw : ∀ (h : 0 < rows.length), rows[0].sameAddr = 0
  adj_active_prefix : ∀ i (hi : i + 1 < rows.length),
    rows[i + 1].active * (rows[i].active - 1) = 0
  adj_addr_step : ∀ i (hi : i + 1 < rows.length),
    rows[i + 1].active * (rows[i + 1].addr - rows[i].addr - rows[i + 1].isAlloc) = 0
  adj_ts_diff : ∀ i (hi : i + 1 < rows.length),
    rows[i + 1].sameAddr *
      (rows[i + 1].ts - rows[i].ts - 1 - rows[i + 1].d0 - (65536 : F) * rows[i + 1].d1) = 0
  adj_read_val : ∀ i (hi : i + 1 < rows.length), ∀ j < w,
    rows[i + 1].isRead * (rows[i + 1].val.getD j 0 - rows[i].val.getD j 0) = 0

/-- 16-bit `<RANGE16>` membership on the `d0, d1` timestamp-difference limbs of every
`sameAddr = 1` row in `<MEM_TRACE:w>`. -/
def SortedMemLimbsInRange16 {F : Type} [Field F] (rows : List (SortedMemRow F)) : Prop :=
  ∀ r ∈ rows, r.sameAddr = 1 →
    (∃ n0 : Nat, n0 < 65536 ∧ r.d0 = (n0 : F)) ∧
    (∃ n1 : Nat, n1 < 65536 ∧ r.d1 = (n1 : F))

/-- Parametric `K`-bit timestamp positivity bound between consecutive same-address rows
in a `<MEM_TRACE:w>` table. -/
def SortedMemTsBound {F : Type} [Field F] (K : Nat) (rows : List (SortedMemRow F)) : Prop :=
  ∀ i (hi : i + 1 < rows.length), rows[i + 1].sameAddr = 1 →
    ∃ d : Nat, d < 2 ^ K ∧ rows[i + 1].ts - rows[i].ts = ((d + 1 : Nat) : F)

/-- `ValidSortedMemTable` plus 16-bit `<RANGE16>` membership on `d0, d1` implies
`SortedMemTsBound 32`. -/
theorem sortedMemTsBound_32_of_limbs {F : Type} [Field F] {w : Nat}
    {rows : List (SortedMemRow F)}
    (hTab : ValidSortedMemTable w rows)
    (hLimbs : SortedMemLimbsInRange16 rows) :
    SortedMemTsBound 32 rows := by
  intro i hi hSame
  obtain ⟨⟨n0, hn0, hd0⟩, ⟨n1, hn1, hd1⟩⟩ := hLimbs rows[i + 1] (List.getElem_mem hi) hSame
  have hDiff := hTab.adj_ts_diff i hi
  rw [hSame, one_mul, hd0, hd1] at hDiff
  refine ⟨n0 + 65536 * n1, by omega, ?_⟩
  push_cast
  linear_combination hDiff

/-- Number of active rows in a `<MEM_TRACE:w>` table. -/
def activeCount {F : Type} [One F] [DecidableEq F] (rows : List (SortedMemRow F)) : Nat :=
  rows.countP (fun r => decide (r.active = 1))

theorem activeCount_le_length {F : Type} [One F] [DecidableEq F]
    (rows : List (SortedMemRow F)) : activeCount rows ≤ rows.length :=
  List.countP_le_length

/-- Cumulative number of `isAlloc = 1` rows in `rows[0 .. i]` (inclusive). -/
def allocRank {F : Type} [Sub F] [One F] [DecidableEq F]
    (rows : List (SortedMemRow F)) (i : Nat) : Nat :=
  (rows.take (i + 1)).countP (fun r => decide (r.isAlloc = 1))

/-! ### 1.1 Structural Lemmas on `ValidSortedMemTable` -/

private theorem eq_zero_or_one_of_mul_sub_one {F : Type} [Field F] {x : F}
    (h : x * (x - 1) = 0) : x = 0 ∨ x = 1 := by
  rcases mul_eq_zero.mp h with hx | hx
  · exact Or.inl hx
  · exact Or.inr (sub_eq_zero.mp hx)

private theorem two_ne_zero_of_smallCast4 {F : Type} [Field F]
    (hSmall : OfflineRam.SmallCast F 4) : (2 : F) ≠ 0 := by
  intro h0
  have := hSmall 2 (by omega) (by simpa using h0)
  omega

private theorem three_ne_zero_of_smallCast4 {F : Type} [Field F]
    (hSmall : OfflineRam.SmallCast F 4) : (3 : F) ≠ 0 := by
  intro h0
  have := hSmall 3 (by omega) (by simpa using h0)
  omega

/-- **1-hot operation encoding & silent padding (`sortedMemTable_onehot`):**
Under `SmallCast F 4` (`char F > 3`), constraints 1–4 enforce:
- Every row has `active ∈ {0, 1}`.
- If `active = 0`: `isRead = 0 ∧ isWrite = 0 ∧ isAlloc = 0 ∧ sameAddr = 0` (silent padding).
- If `active = 1`: exact 1-hot `(isAlloc, isRead, isWrite)` matching `r.kind`, with
  `r.op = (opCode r.kind : F)` and `r.sameAddr = 1 ↔ r.isAlloc = 0`. -/
theorem sortedMemTable_onehot {F : Type} [Field F] [DecidableEq F]
    {w : Nat} {rows : List (SortedMemRow F)}
    (hTab : ValidSortedMemTable w rows)
    (hSmall : OfflineRam.SmallCast F 4) :
    ∀ r ∈ rows,
      (r.active = 0 ∨ r.active = 1) ∧
      (r.active = 0 →
        r.isRead = 0 ∧ r.isWrite = 0 ∧ r.isAlloc = 0 ∧ r.sameAddr = 0) ∧
      (r.active = 1 →
        ((r.isAlloc = 1 ∧ r.isRead = 0 ∧ r.isWrite = 0 ∧ r.sameAddr = 0 ∧
            r.kind = .alloc ∧ r.op = 0) ∨
         (r.isAlloc = 0 ∧ r.isRead = 1 ∧ r.isWrite = 0 ∧ r.sameAddr = 1 ∧
            r.kind = .read ∧ r.op = 1) ∨
         (r.isAlloc = 0 ∧ r.isRead = 0 ∧ r.isWrite = 1 ∧ r.sameAddr = 1 ∧
            r.kind = .write ∧ r.op = 2)) ∧
        r.op = (opCode r.kind : F)) := by
  intro r hr
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_smallCast4 hSmall
  have h3 : (3 : F) ≠ 0 := three_ne_zero_of_smallCast4 hSmall
  have hA := eq_zero_or_one_of_mul_sub_one (hTab.row_active_bool r hr)
  have hR := eq_zero_or_one_of_mul_sub_one (hTab.row_isRead_bool r hr)
  have hW := eq_zero_or_one_of_mul_sub_one (hTab.row_isWrite_bool r hr)
  have hAl := hTab.row_isAlloc_bool r hr
  refine ⟨hA, ?_, ?_⟩
  · intro hA0
    rcases hR with hR0 | hR1 <;> rcases hW with hW0 | hW1
    · refine ⟨hR0, hW0, ?_, ?_⟩
      · simp [SortedMemRow.isAlloc, hA0, hR0, hW0]
      · simp [SortedMemRow.sameAddr, hR0, hW0]
    · exfalso
      have hcalc : r.isAlloc * (r.isAlloc - 1) = (2 : F) := by
        simp only [SortedMemRow.isAlloc, hA0, hR0, hW1]; ring
      rw [hcalc] at hAl; exact h2 hAl
    · exfalso
      have hcalc : r.isAlloc * (r.isAlloc - 1) = (2 : F) := by
        simp only [SortedMemRow.isAlloc, hA0, hR1, hW0]; ring
      rw [hcalc] at hAl; exact h2 hAl
    · exfalso
      have hcalc : r.isAlloc * (r.isAlloc - 1) = (2 : F) * (3 : F) := by
        simp only [SortedMemRow.isAlloc, hA0, hR1, hW1]; ring
      rw [hcalc] at hAl
      rcases mul_eq_zero.mp hAl with h | h
      · exact h2 h
      · exact h3 h
  · intro hA1
    rcases hR with hR0 | hR1 <;> rcases hW with hW0 | hW1
    · have hkind : r.kind = .alloc := by
        simp [SortedMemRow.kind, hR0, hW0, zero_ne_one]
      have hop : r.op = 0 := by simp [SortedMemRow.op, hR0, hW0]
      exact ⟨Or.inl ⟨by simp [SortedMemRow.isAlloc, hA1, hR0, hW0], hR0, hW0,
          by simp [SortedMemRow.sameAddr, hR0, hW0], hkind, hop⟩,
        by simp [hop, hkind, opCode]⟩
    · have hkind : r.kind = .write := by
        simp [SortedMemRow.kind, hR0, hW1, zero_ne_one]
      have hop : r.op = 2 := by simp [SortedMemRow.op, hR0, hW1]
      exact ⟨Or.inr (Or.inr ⟨by simp [SortedMemRow.isAlloc, hA1, hR0, hW1], hR0, hW1,
          by simp [SortedMemRow.sameAddr, hR0, hW1], hkind, hop⟩),
        by simp [hop, hkind, opCode]⟩
    · have hkind : r.kind = .read := by
        simp [SortedMemRow.kind, hR1]
      have hop : r.op = 1 := by simp [SortedMemRow.op, hR1, hW0]
      exact ⟨Or.inr (Or.inl ⟨by simp [SortedMemRow.isAlloc, hA1, hR1, hW0], hR1, hW0,
          by simp [SortedMemRow.sameAddr, hR1, hW0], hkind, hop⟩),
        by simp [hop, hkind, opCode]⟩
    · exfalso
      have hcalc : r.isAlloc * (r.isAlloc - 1) = (2 : F) := by
        simp only [SortedMemRow.isAlloc, hA1, hR1, hW1]; ring
      rw [hcalc] at hAl; exact h2 hAl

/-- **Contiguous active prefix (`sortedMemTable_active_prefix`):**
Active rows of a `ValidSortedMemTable` form the exact prefix `[0, activeCount rows)`,
and all trailing rows `[activeCount rows, rows.length)` have `active = 0`. -/
theorem sortedMemTable_active_prefix {F : Type} [Field F] [DecidableEq F]
    {w : Nat} {rows : List (SortedMemRow F)}
    (hTab : ValidSortedMemTable w rows) :
    let N := activeCount rows
    N ≤ rows.length ∧
    (∀ i (hi : i < N), (rows[i]'(by have := activeCount_le_length rows; omega)).active = 1) ∧
    (∀ i (hi : i < rows.length), N ≤ i → rows[i].active = 0) := by
  have h01 : ∀ i (hi : i < rows.length), rows[i].active = 0 ∨ rows[i].active = 1 :=
    fun i hi => eq_zero_or_one_of_mul_sub_one (hTab.row_active_bool rows[i] (List.getElem_mem hi))
  have hdown : ∀ i j (hj : j < rows.length) (hle : i ≤ j), rows[j].active = 1 →
      (rows[i]'(by omega)).active = 1 := by
    intro i j hj hle hact
    induction j with
    | zero =>
        have hi0 : i = 0 := by omega
        subst hi0; exact hact
    | succ k ih =>
        rcases Nat.eq_or_lt_of_le hle with rfl | hlt
        · exact hact
        · have hprev := hTab.adj_active_prefix k hj
          rw [hact, one_mul] at hprev
          exact ih (by omega) (by omega) (sub_eq_zero.mp hprev)
  let findRes := (List.range rows.length).find? (fun i =>
    decide (if h : i < rows.length then rows[i].active ≠ 1 else false))
  let M : Nat :=
    match findRes with
    | some k => k
    | none => rows.length
  have hMle : M ≤ rows.length := by
    dsimp only [M]
    cases hf : findRes with
    | none => exact le_rfl
    | some k => exact Nat.le_of_lt (List.mem_range.mp (List.mem_of_find?_eq_some hf))
  have hMact : ∀ i (hi : i < M), (rows[i]'(by omega)).active = 1 := by
    intro i hi
    by_contra hne
    dsimp only [M] at hi
    cases hf : findRes with
    | none =>
        rw [hf] at hi
        have hnone := List.find?_eq_none.mp hf i (List.mem_range.mpr hi)
        simp [hi, hne] at hnone
    | some k =>
        rw [hf] at hi
        have ⟨_, idx, hilt, hik, hbefore⟩ := List.find?_eq_some_iff_getElem.mp hf
        simp only [List.length_range, List.getElem_range] at hilt hik
        subst hik
        have hfalse := hbefore i hi
        have hilt' : i < rows.length := by omega
        simp only [List.getElem_range, hilt', ↓reduceDIte, Bool.not_eq_eq_eq_not, Bool.not_true,
          decide_eq_false_iff_not, not_not] at hfalse
        exact hne hfalse
  have hM0_aux : ∀ k, findRes = some k → ∀ hk : k < rows.length, rows[k].active = 0 := by
    intro k hf hk
    have hkNe := of_decide_eq_true
      (List.find?_some (p := fun i => decide (if h : i < rows.length then rows[i].active ≠ 1 else false)) hf)
    simp only [hk, ↓reduceDIte] at hkNe
    rcases h01 k hk with h0 | h1
    · exact h0
    · exact absurd h1 hkNe
  have hMinact : ∀ i (hi : i < rows.length), M ≤ i → rows[i].active = 0 := by
    intro i hi hMi
    have hMlt : M < rows.length := by omega
    have hM0 : (rows[M]'hMlt).active = 0 := by
      cases hf : findRes with
      | none =>
          have hMeq : M = rows.length := by simp [M, hf]
          omega
      | some k =>
          have hMeq : M = k := by simp [M, hf]
          subst hMeq
          exact hM0_aux M hf hMlt
    rcases h01 i hi with h0 | h1
    · exact h0
    · exfalso
      have hM1 := hdown M i hi hMi h1
      rw [hM0] at hM1
      exact zero_ne_one hM1
  have hCountEq : activeCount rows = M := by
    unfold activeCount
    have hsplit : rows = rows.take M ++ rows.drop M := (List.take_append_drop M rows).symm
    conv_lhs => rw [hsplit]
    rw [List.countP_append]
    have h1 : (rows.take M).countP (fun r => decide (r.active = 1)) = M := by
      have hAll : ∀ r ∈ rows.take M, decide (r.active = 1) = true := by
        intro r hr
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
        have hiM : i < M := by simp only [List.length_take] at hi; omega
        rw [List.getElem_take]
        simp [hMact i hiM]
      rw [List.countP_eq_length.mpr hAll, List.length_take]
      omega
    have h2 : (rows.drop M).countP (fun r => decide (r.active = 1)) = 0 := by
      rw [List.countP_eq_zero]
      intro r hr
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
      have hiLen : M + i < rows.length := by simp only [List.length_drop] at hi; omega
      rw [List.getElem_drop]
      simp [hMinact (M + i) hiLen (by omega)]
    rw [h1, h2, Nat.add_zero]
  dsimp only
  refine ⟨hCountEq.symm ▸ hMle,
    fun i hi => hMact i (hCountEq ▸ hi),
    fun i hi hle => hMinact i hi (hCountEq ▸ hle)⟩

/-- **Address equals cumulative allocation count minus one (`sortedMemTable_addr_eq_allocCount`):**
For every active row `i < activeCount rows`:
- `1 ≤ allocRank rows i ≤ i + 1 ≤ activeCount rows`,
- `rows[i].addr = ((allocRank rows i - 1 : Nat) : F)`,
- Row `0` (when `0 < activeCount rows`) is `.alloc` at `addr = 0`, and
- For `i + 1 < activeCount rows`:
  `allocRank rows (i + 1) = allocRank rows i + (if rows[i + 1].isAlloc = 1 then 1 else 0)`. -/
theorem sortedMemTable_addr_eq_allocCount {F : Type} [Field F] [DecidableEq F]
    {w : Nat} {rows : List (SortedMemRow F)}
    (hTab : ValidSortedMemTable w rows)
    (hSmall : OfflineRam.SmallCast F 4) :
    let N := activeCount rows
    (∀ h0 : 0 < N,
      (rows[0]'(by have := (sortedMemTable_active_prefix hTab).1; omega)).isAlloc = 1 ∧
      (rows[0]'(by have := (sortedMemTable_active_prefix hTab).1; omega)).addr = 0) ∧
    (∀ i (hi : i < N),
      1 ≤ allocRank rows i ∧ allocRank rows i ≤ i + 1 ∧
      (rows[i]'(by have := (sortedMemTable_active_prefix hTab).1; omega)).addr =
        ((allocRank rows i - 1 : Nat) : F)) ∧
    (∀ i (hi : i + 1 < N),
      allocRank rows (i + 1) = allocRank rows i +
        if (rows[i + 1]'(by have := (sortedMemTable_active_prefix hTab).1; omega)).isAlloc = 1
        then 1 else 0) := by
  obtain ⟨hNle, hAct, _⟩ := sortedMemTable_active_prefix hTab
  have hRow0 : ∀ h0 : 0 < activeCount rows,
      (rows[0]'(by omega)).isAlloc = 1 ∧ (rows[0]'(by omega)).addr = 0 := by
    intro h0
    have hAct0 : (rows[0]'(by omega)).active = 1 := hAct 0 h0
    have hOh := (sortedMemTable_onehot hTab hSmall _ (List.getElem_mem (by omega))).2.2 hAct0
    have hNotRw := hTab.first_not_rw (by omega)
    have hIsAl : (rows[0]'(by omega)).isAlloc = 1 := by
      rcases hOh.1 with h | h | h
      · exact h.1
      · rw [h.2.2.2.1] at hNotRw; exact absurd hNotRw one_ne_zero
      · rw [h.2.2.2.1] at hNotRw; exact absurd hNotRw one_ne_zero
    exact ⟨hIsAl, hTab.first_addr (by omega)⟩
  have hStepRank : ∀ i (hi : i + 1 < activeCount rows),
      allocRank rows (i + 1) = allocRank rows i +
        if (rows[i + 1]'(by omega)).isAlloc = 1 then 1 else 0 := by
    intro i hi
    unfold allocRank
    have htake : rows.take (i + 1 + 1) = rows.take (i + 1) ++ [rows[i + 1]'(by omega)] :=
      List.take_succ_eq_append_getElem (by omega)
    rw [htake, List.countP_append, List.countP_singleton]
    by_cases hAl : (rows[i + 1]'(by omega)).isAlloc = 1
    · simp [hAl]
    · simp [hAl]
  have hMain : ∀ i (hi : i < activeCount rows),
      1 ≤ allocRank rows i ∧ allocRank rows i ≤ i + 1 ∧
      (rows[i]'(by omega)).addr = ((allocRank rows i - 1 : Nat) : F) := by
    intro i
    induction i with
    | zero =>
        intro h0
        obtain ⟨hAl0, hAd0⟩ := hRow0 h0
        have hRank0 : allocRank rows 0 = 1 := by
          unfold allocRank
          have htake : rows.take 1 = [rows[0]'(by omega)] := by
            have := List.take_succ_eq_append_getElem (l := rows) (i := 0) (by omega)
            simpa using this
          rw [htake, List.countP_singleton, decide_eq_true hAl0]
          rfl
        refine ⟨by omega, by omega, ?_⟩
        rw [hRank0, hAd0]
        simp
    | succ k ih =>
        intro hk1
        obtain ⟨hPos, hLe, hAddrK⟩ := ih (by omega)
        have hRankStep := hStepRank k hk1
        have hAct1 : (rows[k + 1]'(by omega)).active = 1 := hAct (k + 1) hk1
        have hOh := (sortedMemTable_onehot hTab hSmall _ (List.getElem_mem (by omega))).2.2 hAct1
        have hAdj := hTab.adj_addr_step k (by omega)
        rw [hAct1, one_mul] at hAdj
        have hAddrEq : (rows[k + 1]'(by omega)).addr =
            (rows[k]'(by omega)).addr + (rows[k + 1]'(by omega)).isAlloc := by
          linear_combination hAdj
        rcases hOh.1 with h | h | h
        · have hAl1 : (rows[k + 1]'(by omega)).isAlloc = 1 := h.1
          rw [hAl1, if_pos rfl] at hRankStep
          refine ⟨by omega, by omega, ?_⟩
          rw [hAddrEq, hAddrK, hAl1, hRankStep]
          have hNat : allocRank rows k - 1 + 1 = allocRank rows k + 1 - 1 := by omega
          have hCast := congrArg (fun n : Nat => (n : F)) hNat
          simpa [Nat.cast_add] using hCast
        · have hAl0 : (rows[k + 1]'(by omega)).isAlloc = 0 := h.1
          have hNe1 : (rows[k + 1]'(by omega)).isAlloc ≠ 1 := by rw [hAl0]; exact zero_ne_one
          rw [if_neg hNe1] at hRankStep
          refine ⟨by omega, by omega, ?_⟩
          rw [hAddrEq, hAddrK, hAl0, add_zero, hRankStep, Nat.add_zero]
        · have hAl0 : (rows[k + 1]'(by omega)).isAlloc = 0 := h.1
          have hNe1 : (rows[k + 1]'(by omega)).isAlloc ≠ 1 := by rw [hAl0]; exact zero_ne_one
          rw [if_neg hNe1] at hRankStep
          refine ⟨by omega, by omega, ?_⟩
          rw [hAddrEq, hAddrK, hAl0, add_zero, hRankStep, Nat.add_zero]
  exact ⟨hRow0, hMain, hStepRank⟩

/-- **Strict contiguous address blocks (`sortedMemTable_addr_strict_blocks`):**
Under `SmallCast F (max 4 (rows.length + 1))`:
1. `allocRank rows i` is monotone non-decreasing on `[0, N)`, and equals `allocRank rows j`
   iff `rows[i].addr = rows[j].addr`.
2. Equal-address active rows form contiguous blocks (`i ≤ k ≤ j < N` and
   `rows[i].addr = rows[j].addr` implies `rows[k].addr = rows[i].addr`).
3. Every active row strictly after another row with the same address is non-alloc
   (`i < j < N` and `rows[i].addr = rows[j].addr` implies `rows[j].isAlloc = 0` and
   `rows[j].sameAddr = 1`).
4. Every active row `i < N` is `.alloc` iff it starts a new address block
   (`i = 0 ∨ rows[i].addr ≠ rows[i - 1].addr`). -/
theorem sortedMemTable_addr_strict_blocks {F : Type} [Field F] [DecidableEq F]
    {w : Nat} {rows : List (SortedMemRow F)}
    (hTab : ValidSortedMemTable w rows)
    (hSmall : OfflineRam.SmallCast F (max 4 (rows.length + 1))) :
    let N := activeCount rows
    (∀ i j (hj : j < N), i ≤ j → allocRank rows i ≤ allocRank rows j) ∧
    (∀ i j (hi : i < N) (hj : j < N),
      (rows[i]'(by have := activeCount_le_length rows; omega)).addr =
        (rows[j]'(by have := activeCount_le_length rows; omega)).addr ↔
      allocRank rows i = allocRank rows j) ∧
    (∀ i k j (hj : j < N) (hik : i ≤ k) (hkj : k ≤ j),
      (rows[i]'(by have := activeCount_le_length rows; omega)).addr =
        (rows[j]'(by have := activeCount_le_length rows; omega)).addr →
      (rows[k]'(by have := activeCount_le_length rows; omega)).addr =
        (rows[i]'(by have := activeCount_le_length rows; omega)).addr) ∧
    (∀ i j (hj : j < N) (hij : i < j),
      (rows[i]'(by have := activeCount_le_length rows; omega)).addr =
        (rows[j]'(by have := activeCount_le_length rows; omega)).addr →
      (rows[j]'(by have := activeCount_le_length rows; omega)).isAlloc = 0 ∧
      (rows[j]'(by have := activeCount_le_length rows; omega)).sameAddr = 1) ∧
    (∀ i (hi : i < N),
      (rows[i]'(by have := activeCount_le_length rows; omega)).isAlloc = 1 ↔
      (i = 0 ∨ (rows[i]'(by have := activeCount_le_length rows; omega)).addr ≠
        (rows[i - 1]'(by have := activeCount_le_length rows; omega)).addr)) := by
  have hSmall4 : OfflineRam.SmallCast F 4 := OfflineRam.smallCast_mono hSmall (by omega)
  obtain ⟨hNle, hAct, _⟩ := sortedMemTable_active_prefix hTab
  obtain ⟨hRow0, hRankSpec, hRankStep⟩ := sortedMemTable_addr_eq_allocCount hTab hSmall4
  have hMono : ∀ i j (hj : j < activeCount rows), i ≤ j →
      allocRank rows i ≤ allocRank rows j := by
    intro i j hj hle
    induction j with
    | zero =>
        have hi0 : i = 0 := by omega
        subst hi0; exact le_rfl
    | succ k ih =>
        rcases Nat.eq_or_lt_of_le hle with rfl | hlt
        · exact le_rfl
        · have h1 := ih (by omega) (by omega)
          have h2 := hRankStep k hj
          omega
  have hEqIff : ∀ i j (hi : i < activeCount rows) (hj : j < activeCount rows),
      (rows[i]'(by omega)).addr = (rows[j]'(by omega)).addr ↔
      allocRank rows i = allocRank rows j := by
    intro i j hi hj
    obtain ⟨hPosI, hLeI, hAdI⟩ := hRankSpec i hi
    obtain ⟨hPosJ, hLeJ, hAdJ⟩ := hRankSpec j hj
    constructor
    · intro hAdEq
      rw [hAdI, hAdJ] at hAdEq
      have hSubEq := OfflineRam.smallCast_inj hSmall (by omega) (by omega) hAdEq
      omega
    · intro hRankEq
      rw [hAdI, hAdJ, hRankEq]
  have hContig : ∀ i k j (hj : j < activeCount rows) (hik : i ≤ k) (hkj : k ≤ j),
      (rows[i]'(by omega)).addr = (rows[j]'(by omega)).addr →
      (rows[k]'(by omega)).addr = (rows[i]'(by omega)).addr := by
    intro i k j hj hik hkj hAdEq
    have hRij := (hEqIff i j (by omega) hj).mp hAdEq
    have h1 := hMono i k (by omega) hik
    have h2 := hMono k j hj hkj
    exact (hEqIff k i (by omega) (by omega)).mpr (by omega)
  have hLaterNonAlloc : ∀ i j (hj : j < activeCount rows) (hij : i < j),
      (rows[i]'(by omega)).addr = (rows[j]'(by omega)).addr →
      (rows[j]'(by omega)).isAlloc = 0 ∧ (rows[j]'(by omega)).sameAddr = 1 := by
    intro i j hj hij hAdEq
    have hRij := (hEqIff i j (by omega) hj).mp hAdEq
    have hStep := hRankStep (j - 1) (by omega)
    have hjSub : j - 1 + 1 = j := by omega
    simp only [hjSub] at hStep
    have hMon := hMono i (j - 1) (by omega) (by omega)
    have hNotAlloc1 : (rows[j]'(by omega)).isAlloc ≠ 1 := by
      intro h1
      rw [if_pos h1] at hStep
      omega
    have hOh := (sortedMemTable_onehot hTab hSmall4 _ (List.getElem_mem (by omega))).2.2 (hAct j hj)
    rcases hOh.1 with h | h | h
    · exact absurd h.1 hNotAlloc1
    · exact ⟨h.1, h.2.2.2.1⟩
    · exact ⟨h.1, h.2.2.2.1⟩
  have hAllocIff : ∀ i (hi : i < activeCount rows),
      (rows[i]'(by omega)).isAlloc = 1 ↔
      (i = 0 ∨ (rows[i]'(by omega)).addr ≠ (rows[i - 1]'(by omega)).addr) := by
    intro i hi
    cases i with
    | zero =>
        simp only [true_or, iff_true]
        exact (hRow0 hi).1
    | succ k =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or, Nat.add_sub_cancel]
        have hStep := hRankStep k hi
        constructor
        · intro hAl1 hAdEq
          have hRk := (hEqIff (k + 1) k hi (by omega)).mp hAdEq
          rw [if_pos hAl1] at hStep
          omega
        · intro hNe
          by_contra hNot1
          rw [if_neg hNot1, Nat.add_zero] at hStep
          exact hNe ((hEqIff (k + 1) k hi (by omega)).mpr hStep)
  exact ⟨hMono, hEqIff, hContig, hLaterNonAlloc, hAllocIff⟩

/-- **Unique allocation per address (`sortedMemTable_unique_alloc`):**
Under `SmallCast F (max 4 (rows.length + 1))`, at most one active row in `<MEM_TRACE:w>`
has `isAlloc = 1` at any given address `addr`. -/
theorem sortedMemTable_unique_alloc {F : Type} [Field F] [DecidableEq F]
    {w : Nat} {rows : List (SortedMemRow F)}
    (hTab : ValidSortedMemTable w rows)
    (hSmall : OfflineRam.SmallCast F (max 4 (rows.length + 1)))
    {i j : Nat} (hi : i < activeCount rows) (hj : j < activeCount rows)
    (hAli : (rows[i]'(by have := (sortedMemTable_active_prefix hTab).1; omega)).isAlloc = 1)
    (hAlj : (rows[j]'(by have := (sortedMemTable_active_prefix hTab).1; omega)).isAlloc = 1)
    (hAd : (rows[i]'(by have := (sortedMemTable_active_prefix hTab).1; omega)).addr =
      (rows[j]'(by have := (sortedMemTable_active_prefix hTab).1; omega)).addr) :
    i = j := by
  have hBlocks := (sortedMemTable_addr_strict_blocks hTab hSmall).2.2.2.1
  rcases Nat.lt_trichotomy i j with hlt | heq | hgt
  · have h0 := (hBlocks i j hj hlt hAd).1
    rw [h0] at hAlj; exact absurd hAlj zero_ne_one
  · exact heq
  · have h0 := (hBlocks j i hi hgt hAd.symm).1
    rw [h0] at hAli; exact absurd hAli zero_ne_one

/-- **Strict chronological timestamp monotonicity within every address block
(`sortedMemTable_ts_strict_mono`):**
Given `SortedMemTsBound K rows`, natural timestamps `tsNat : Nat → Nat` `< T_max` matching
`rows[k].ts = (tsNat k : F)` on active rows, and `SmallCast F (T_max + 2 ^ K)` +
`SmallCast F (max 4 (rows.length + 1))`, any two active rows `i < j < activeCount rows`
at the same address satisfy `tsNat i < tsNat j`. -/
theorem sortedMemTable_ts_strict_mono {F : Type} [Field F] [DecidableEq F]
    {w K T_max : Nat} {rows : List (SortedMemRow F)}
    (hTab : ValidSortedMemTable w rows)
    (hTsBnd : SortedMemTsBound K rows)
    (hSmallRows : OfflineRam.SmallCast F (max 4 (rows.length + 1)))
    (hSmallTs : OfflineRam.SmallCast F (T_max + 2 ^ K))
    {tsNat : Nat → Nat}
    (hTsCast : ∀ k (hk : k < activeCount rows),
      (rows[k]'(by have := activeCount_le_length rows; omega)).ts = (tsNat k : F) ∧
      tsNat k < T_max)
    {i j : Nat} (hj : j < activeCount rows) (hij : i < j)
    (hAd : (rows[i]'(by have := activeCount_le_length rows; omega)).addr =
      (rows[j]'(by have := activeCount_le_length rows; omega)).addr) :
    tsNat i < tsNat j := by
  obtain ⟨hNle, _, _⟩ := sortedMemTable_active_prefix hTab
  have hBlocks := sortedMemTable_addr_strict_blocks hTab hSmallRows
  have hStep : ∀ k, i ≤ k → k + 1 ≤ j → tsNat k < tsNat (k + 1) := by
    intro k hik hkj
    have hAdK : (rows[k]'(by omega)).addr = (rows[i]'(by omega)).addr :=
      hBlocks.2.2.1 i k j hj hik (by omega) hAd
    have hAdK1 : (rows[k + 1]'(by omega)).addr = (rows[i]'(by omega)).addr :=
      hBlocks.2.2.1 i (k + 1) j hj (by omega) hkj hAd
    have hSame : (rows[k + 1]'(by omega)).sameAddr = 1 :=
      (hBlocks.2.2.2.1 k (k + 1) (by omega) (Nat.lt_succ_self k) (hAdK.trans hAdK1.symm)).2
    have hDiff := hTsBnd k (by omega) hSame
    obtain ⟨hCastK, hLtK⟩ := hTsCast k (by omega)
    obtain ⟨hCastK1, hLtK1⟩ := hTsCast (k + 1) (by omega)
    rw [hCastK1] at hDiff
    exact OfflineRam.prevTs_lt_curTs_nat hSmallTs hLtK1 hLtK hCastK hDiff
  induction j with
  | zero => omega
  | succ m ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hlt
      · exact hStep i le_rfl le_rfl
      · have hAdM : (rows[m]'(by omega)).addr = (rows[i]'(by omega)).addr :=
          hBlocks.2.2.1 i m (m + 1) hj (by omega) (by omega) hAd
        have h1 := ih (by omega) hlt hAdM.symm (fun k hik hkm => hStep k hik (by omega))
        have h2 := hStep m (by omega) le_rfl
        omega

/-- **Read value continuity (`sortedMemTable_read_continuity`):**
On any `ValidSortedMemTable w rows`, whenever row `i + 1` has `isRead = 1`, its full
`w`-word value vector equals the preceding row's value vector (`rows[i + 1].val = rows[i].val`). -/
theorem sortedMemTable_read_continuity {F : Type} [Field F]
    {w : Nat} {rows : List (SortedMemRow F)}
    (hTab : ValidSortedMemTable w rows)
    {i : Nat} (hi : i + 1 < rows.length)
    (hRead : rows[i + 1].isRead = 1) :
    rows[i + 1].val = (rows[i]'(by omega)).val := by
  have hLen1 : rows[i + 1].val.length = w := hTab.row_val_len _ (List.getElem_mem hi)
  have hLen0 : (rows[i]'(by omega)).val.length = w := hTab.row_val_len _ (List.getElem_mem (by omega))
  apply List.ext_getElem (hLen1.trans hLen0.symm)
  intro j hj1 hj0
  have h := hTab.adj_read_val i hi j (hLen1 ▸ hj1)
  rw [hRead, one_mul] at h
  have hEq := sub_eq_zero.mp h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1,
    List.getElem?_eq_getElem hj0] using hEq

/-! ### 1.2 Sorted RAM Bus Ledgers (Integer & Field) -/

private theorem single_one_sum_apply {α β : Type*} [DecidableEq β]
    (l : List α) (f : α → β) (x : β) :
    (l.map fun a => Finsupp.single (f a) (1 : ℤ)).sum x =
      (l.countP (fun a => decide (f a = x)) : ℤ) := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, ih, List.countP_cons]
      by_cases h : f hd = x
      · simp [h, add_comm]
      · simp [h]

private theorem single_one_ite_sum_apply {α β : Type*} [DecidableEq β]
    (l : List α) (p : α → Prop) [DecidablePred p] (f : α → β) (x : β) :
    (l.map fun a => if p a then Finsupp.single (f a) (1 : ℤ) else 0).sum x =
      (l.countP (fun a => decide (p a ∧ f a = x)) : ℤ) := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, ih, List.countP_cons]
      by_cases hp : p hd
      · by_cases hf : f hd = x
        · simp [hp, hf, add_comm]
        · simp [hp, hf]
      · simp [hp]

private theorem single_one_field_sum_apply {α β F : Type*} [Ring F]
    (l : List α) (f : α → β) (x : β) :
    (l.map fun a => Finsupp.single (f a) (1 : F)).sum x =
      (((l.map fun a => Finsupp.single (f a) (1 : ℤ)).sum x : ℤ) : F) := by
  classical
  induction l with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, Int.cast_add, ih]
      by_cases h : f hd = x <;> simp [h]

private theorem single_one_ite_field_sum_apply {α β F : Type*} [Ring F]
    (l : List α) (p : α → Prop) [DecidablePred p] (f : α → β) (x : β) :
    (l.map fun a => if p a then Finsupp.single (f a) (1 : F) else 0).sum x =
      (((l.map fun a => if p a then Finsupp.single (f a) (1 : ℤ) else 0).sum x : ℤ) : F) := by
  classical
  induction l with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, Int.cast_add, ih]
      by_cases hp : p hd
      · by_cases hf : f hd = x <;> simp [hp, hf]
      · simp [hp]

/-- Integer ledger pushing `+1` for each chronological `SortedRamEvent F`. -/
noncomputable def sortedRamPushLedger {F : Type} [NatCast F]
    (events : List (SortedRamEvent F)) : SortedRamTuple F →₀ ℤ :=
  (events.map fun e => Finsupp.single e.toTuple (1 : ℤ)).sum

/-- Integer ledger summing `+1` for each active row of one `<MEM_TRACE:w>` table. -/
noncomputable def sortedRamPullLedgerForTable {F : Type} [One F] [DecidableEq F]
    (w : Nat) (rows : List (SortedMemRow F)) : SortedRamTuple F →₀ ℤ :=
  (rows.map fun r => if r.active = 1 then Finsupp.single (r.toTuple w) (1 : ℤ) else 0).sum

/-- Integer ledger summing `+1` for every active row across all width-bucketed
`<MEM_TRACE:w>` tables. -/
noncomputable def sortedRamPullLedger {F : Type} [One F] [DecidableEq F]
    (tables : List (Nat × List (SortedMemRow F))) : SortedRamTuple F →₀ ℤ :=
  (tables.map fun p => sortedRamPullLedgerForTable p.1 p.2).sum

/-- Net integer ledger on the sorted `RAM` bus: `(events push +1) - (tables pull +1)`. -/
noncomputable def sortedRamLedger {F : Type} [NatCast F] [One F] [DecidableEq F]
    (events : List (SortedRamEvent F)) (tables : List (Nat × List (SortedMemRow F))) :
    SortedRamTuple F →₀ ℤ :=
  sortedRamPushLedger events - sortedRamPullLedger tables

/-- Exact integer balance on the sorted `RAM` bus. -/
def sortedRamBalance {F : Type} [NatCast F] [One F] [DecidableEq F]
    (events : List (SortedRamEvent F)) (tables : List (Nat × List (SortedMemRow F))) : Prop :=
  sortedRamLedger events tables = 0

/-- Field-valued ledger on the sorted `RAM` bus. -/
noncomputable def sortedRamFieldLedger {F : Type} [Ring F] [DecidableEq F]
    (events : List (SortedRamEvent F)) (tables : List (Nat × List (SortedMemRow F))) :
    SortedRamTuple F →₀ F :=
  (events.map fun e => Finsupp.single e.toTuple (1 : F)).sum -
  (tables.map fun p =>
    (p.2.map fun r => if r.active = 1 then Finsupp.single (r.toTuple p.1) (1 : F) else 0).sum).sum

/-- Flatten all active rows across `tables` into their `SortedRamTuple F` multiset. -/
def activeTableTuples {F : Type} [One F] [DecidableEq F]
    (tables : List (Nat × List (SortedMemRow F))) : List (SortedRamTuple F) :=
  tables.flatMap fun p =>
    p.2.filterMap fun r => if r.active = 1 then some (r.toTuple p.1) else none

theorem sortedRamPushLedger_apply {F : Type} [NatCast F] [DecidableEq F]
    (events : List (SortedRamEvent F)) (t : SortedRamTuple F) :
    sortedRamPushLedger events t = ((events.map SortedRamEvent.toTuple).count t : ℤ) := by
  rw [sortedRamPushLedger, single_one_sum_apply, List.count_eq_countP, List.countP_map]
  congr 1; congr 1; funext e
  by_cases h : e.toTuple = t <;> simp [h]

theorem sortedRamPullLedgerForTable_apply {F : Type} [One F] [DecidableEq F]
    (w : Nat) (rows : List (SortedMemRow F)) (t : SortedRamTuple F) :
    sortedRamPullLedgerForTable w rows t =
      ((rows.filterMap fun r => if r.active = 1 then some (r.toTuple w) else none).count t : ℤ) := by
  rw [sortedRamPullLedgerForTable, single_one_ite_sum_apply]
  congr 1
  induction rows with
  | nil => simp
  | cons r rest ih =>
      simp only [List.countP_cons, List.filterMap_cons]
      by_cases hA : r.active = 1
      · simp only [hA, ↓reduceIte, List.count_cons, true_and]
        rw [ih]
        by_cases hT : r.toTuple w = t
        · simp [hT]
        · simp [hT]
      · simp only [hA, ↓reduceIte, false_and, decide_false]
        exact ih

theorem sortedRamPullLedger_apply {F : Type} [One F] [DecidableEq F]
    (tables : List (Nat × List (SortedMemRow F))) (t : SortedRamTuple F) :
    sortedRamPullLedger tables t = ((activeTableTuples tables).count t : ℤ) := by
  induction tables with
  | nil => simp [sortedRamPullLedger, activeTableTuples]
  | cons hd tl ih =>
      simp only [sortedRamPullLedger, List.map_cons, List.sum_cons, Finsupp.add_apply,
        activeTableTuples, List.flatMap_cons, List.count_append, Nat.cast_add] at ih ⊢
      rw [sortedRamPullLedgerForTable_apply, ih]

theorem sortedRamBalance_iff_perm {F : Type} [NatCast F] [One F] [DecidableEq F]
    (events : List (SortedRamEvent F)) (tables : List (Nat × List (SortedMemRow F))) :
    sortedRamBalance events tables ↔
      (events.map SortedRamEvent.toTuple).Perm (activeTableTuples tables) := by
  rw [List.perm_iff_count]
  constructor
  · intro hBal t
    have h0 := congrArg (fun f => f t) hBal
    simp only [sortedRamLedger, Finsupp.sub_apply, Finsupp.zero_apply,
      sortedRamPushLedger_apply, sortedRamPullLedger_apply] at h0
    omega
  · intro hCnt
    ext t
    simp only [sortedRamLedger, Finsupp.sub_apply, Finsupp.zero_apply,
      sortedRamPushLedger_apply, sortedRamPullLedger_apply, hCnt t, sub_self]

theorem sortedRamFieldLedger_apply {F : Type} [Ring F] [DecidableEq F]
    (events : List (SortedRamEvent F)) (tables : List (Nat × List (SortedMemRow F)))
    (t : SortedRamTuple F) :
    sortedRamFieldLedger events tables t = ((sortedRamLedger events tables t : ℤ) : F) := by
  simp only [sortedRamFieldLedger, sortedRamLedger, sortedRamPushLedger, sortedRamPullLedger,
    Finsupp.sub_apply, Int.cast_sub]
  rw [single_one_field_sum_apply events]
  congr 1
  induction tables with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, Int.cast_add, ih]
      congr 1
      exact single_one_ite_field_sum_apply hd.2 (fun r => r.active = 1) (fun r => r.toTuple hd.1) t

theorem sortedRamFieldLedger_eq_zero_of_balance {F : Type} [Ring F] [DecidableEq F]
    {events : List (SortedRamEvent F)} {tables : List (Nat × List (SortedMemRow F))}
    (h : sortedRamBalance events tables) : sortedRamFieldLedger events tables = 0 := by
  ext t
  rw [sortedRamFieldLedger_apply, h]
  simp

/-- Lifting field-valued sorted RAM balance to exact integer balance under
`SmallCast F bound` when `events.length < bound` and `totalTableRows < bound`. -/
theorem sortedRamBalance_of_field_ledger {F : Type} [Field F] [DecidableEq F]
    {events : List (SortedRamEvent F)} {tables : List (Nat × List (SortedMemRow F))}
    {bound : Nat}
    (small : OfflineRam.SmallCast F bound)
    (hEvLen : events.length < bound)
    (hTabLen : (tables.map fun p => p.2.length).sum < bound)
    (hField : sortedRamFieldLedger events tables = 0) :
    sortedRamBalance events tables := by
  ext t
  have hcast : ((sortedRamLedger events tables t : ℤ) : F) = 0 := by
    rw [← sortedRamFieldLedger_apply, hField]; rfl
  have hpush : sortedRamPushLedger events t ≤ events.length := by
    rw [sortedRamPushLedger_apply]
    have hle : (events.map SortedRamEvent.toTuple).count t ≤
        (events.map SortedRamEvent.toTuple).length := List.count_le_length
    simp only [List.length_map] at hle
    exact Int.ofNat_le.mpr hle
  have hpush_nn : 0 ≤ sortedRamPushLedger events t := by
    rw [sortedRamPushLedger_apply]; exact Int.natCast_nonneg _
  have hActLen : (activeTableTuples tables).length ≤ (tables.map fun p => p.2.length).sum := by
    have hAux : ∀ (ts : List (Nat × List (SortedMemRow F))),
        (activeTableTuples ts).length ≤ (ts.map fun p => p.2.length).sum := by
      intro ts
      induction ts with
      | nil => simp [activeTableTuples]
      | cons hd tl ih =>
          simp only [activeTableTuples, List.flatMap_cons, List.length_append, List.map_cons,
            List.sum_cons] at ih ⊢
          have h1 := List.length_filterMap_le
            (fun r : SortedMemRow F => if r.active = 1 then some (r.toTuple hd.1) else none) hd.2
          omega
    exact hAux tables
  have hpull : sortedRamPullLedger tables t ≤ (tables.map fun p => p.2.length).sum := by
    rw [sortedRamPullLedger_apply]
    have hle : (activeTableTuples tables).count t ≤ (activeTableTuples tables).length :=
      List.count_le_length
    exact Int.ofNat_le.mpr (hle.trans hActLen)
  have hpull_nn : 0 ≤ sortedRamPullLedger tables t := by
    rw [sortedRamPullLedger_apply]; exact Int.natCast_nonneg _
  have habs : (sortedRamLedger events tables t).natAbs < bound := by
    have hdef : sortedRamLedger events tables t =
        sortedRamPushLedger events t - sortedRamPullLedger tables t := rfl
    rw [hdef]
    omega
  exact OfflineRam.smallCast_int_eq_zero small habs hcast

/-! ### 1.3 Sequential Semantics (`sortedReplay`) & Spice Witness Synthesis -/

/-- Single-step sequential execution of a 1-lookup `SortedRamEvent F` against `state`. -/
def sortedReplayStep {F : Type} [DecidableEq F] (state : OfflineRam.RamMap F)
    (e : SortedRamEvent F) : Option (OfflineRam.RamMap F) :=
  match e.kind with
  | .alloc =>
      if state (e.width, e.addr) = none ∧ e.val.length = e.width then
        some (Function.update state (e.width, e.addr) (some e.val))
      else none
  | .read =>
      if state (e.width, e.addr) = some e.val then
        some state
      else none
  | .write =>
      if (state (e.width, e.addr)).isSome ∧ e.val.length = e.width then
        some (Function.update state (e.width, e.addr) (some e.val))
      else none

/-- Chronological fold of `sortedReplayStep` over `List (SortedRamEvent F)`. -/
def sortedReplay {F : Type} [DecidableEq F] (state : OfflineRam.RamMap F) :
    List (SortedRamEvent F) → Option (OfflineRam.RamMap F)
  | [] => some state
  | e :: rest =>
      match sortedReplayStep state e with
      | some state' => sortedReplay state' rest
      | none => none

/-- Expected store state induced by a chronological prefix of `SortedRamEvent`s. -/
def sortedExpectedState {F : Type} [DecidableEq F] (events : List (SortedRamEvent F)) :
    OfflineRam.RamMap F :=
  fun (w, a) =>
    ((events.filter (fun e => decide (e.width = w ∧ e.addr = a))).getLast?).map (·.val)

theorem sortedExpectedState_nil {F : Type} [DecidableEq F] :
    sortedExpectedState ([] : List (SortedRamEvent F)) = fun _ => none := rfl

theorem sortedExpectedState_append_singleton {F : Type} [DecidableEq F]
    (pref : List (SortedRamEvent F)) (e : SortedRamEvent F) :
    sortedExpectedState (pref ++ [e]) =
      Function.update (sortedExpectedState pref) (e.width, e.addr) (some e.val) := by
  funext ⟨w, a⟩
  by_cases h : (w, a) = (e.width, e.addr)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    simp [sortedExpectedState, List.filter_append, Function.update]
  · have hne : ¬ (e.width = w ∧ e.addr = a) := by
      intro ⟨hw, ha⟩; exact h (Prod.ext hw.symm ha.symm)
    simp [sortedExpectedState, List.filter_append, h, hne, Function.update]

/-- Annotate a chronological `SortedRamEvent` stream into an `OfflineRam.RamEvent` stream
by tracking the latest `(curTs, val)` per `(width, addr)` cell. -/
def annotateSortedToOfflineAux {F : Type} [NatCast F] [Zero F] [DecidableEq F]
    (lastMap : (Nat × F) → Option (Nat × List F)) :
    List (SortedRamEvent F) → List (OfflineRam.RamEvent F)
  | [] => []
  | e :: rest =>
      let (prevTs, oldVal) :=
        match e.kind, lastMap (e.width, e.addr) with
        | .alloc, _ => ((0 : F), ([] : List F))
        | _, some (pts, pval) => ((pts : F), pval)
        | _, none => ((0 : F), ([] : List F))
      let ev : OfflineRam.RamEvent F :=
        { width := e.width
          addr := e.addr
          kind := e.kind
          prevTs := prevTs
          curTs := e.curTs
          oldVal := oldVal
          newVal := e.val }
      ev :: annotateSortedToOfflineAux
        (Function.update lastMap (e.width, e.addr) (some (e.curTs, e.val))) rest

/-- Construct the full Spice `OfflineRam.RamEvent` stream from chronological `SortedRamEvent`s. -/
def annotateSortedToOffline {F : Type} [NatCast F] [Zero F] [DecidableEq F]
    (events : List (SortedRamEvent F)) : List (OfflineRam.RamEvent F) :=
  annotateSortedToOfflineAux (fun _ => none) events

theorem annotateSortedToOfflineAux_length {F : Type} [NatCast F] [Zero F] [DecidableEq F]
    (lastMap : (Nat × F) → Option (Nat × List F)) (events : List (SortedRamEvent F)) :
    (annotateSortedToOfflineAux lastMap events).length = events.length := by
  induction events generalizing lastMap with
  | nil => rfl
  | cons e rest ih => simp [annotateSortedToOfflineAux, ih]

theorem annotateSortedToOfflineAux_map_core {F : Type} [NatCast F] [Zero F] [DecidableEq F]
    (lastMap : (Nat × F) → Option (Nat × List F)) (events : List (SortedRamEvent F)) :
    (annotateSortedToOfflineAux lastMap events).map
      (fun e => (⟨e.width, e.addr, e.curTs, e.kind, e.newVal⟩ : SortedRamEvent F)) = events := by
  induction events generalizing lastMap with
  | nil => rfl
  | cons e rest ih =>
      simp only [annotateSortedToOfflineAux, List.map_cons, ih]

theorem annotateSortedToOffline_map_core {F : Type} [NatCast F] [Zero F] [DecidableEq F]
    (events : List (SortedRamEvent F)) :
    (annotateSortedToOffline events).map
      (fun e => (⟨e.width, e.addr, e.curTs, e.kind, e.newVal⟩ : SortedRamEvent F)) = events :=
  annotateSortedToOfflineAux_map_core (fun _ => none) events

/-- Extract all allocation entries from the `isAlloc = 1` rows of `<MEM_TRACE:w>` tables. -/
def sortedTablesAllocs {F : Type} [Sub F] [One F] [DecidableEq F]
    (tables : List (Nat × List (SortedMemRow F))) : List (OfflineRam.AllocEntry F) :=
  tables.flatMap fun p =>
    p.2.filterMap fun r =>
      if r.active = 1 ∧ r.isAlloc = 1 then some ⟨p.1, r.addr⟩ else none

/-- Convert `SortedRamEvent`s to `.alloc`-skeleton `OfflineRam.RamEvent`s for reuse of
`OfflineRam.allocBalance` and `Slice.sliceInit_disjoint_from_allocs`. -/
def sortedEventsToAllocSkeleton {F : Type} [Zero F] (events : List (SortedRamEvent F)) :
    List (OfflineRam.RamEvent F) :=
  events.map fun e =>
    { width := e.width, addr := e.addr, kind := e.kind, prevTs := 0, curTs := e.curTs,
      oldVal := [], newVal := e.val }

/-! ### 1.4 Alloc Uniqueness & Slice Disjointness (`sorted_sliceInit_disjoint`) -/

/-- Allocation entries extracted from `<MEM_TRACE:w>` tables are duplicate-free (`AllocTableValid`)
and balance all `.alloc` events in `events` (with zero `<ALLOC:w>` chip!). -/
theorem sorted_tables_allocs_valid_and_balance {F : Type} [Field F] [DecidableEq F]
    {events : List (SortedRamEvent F)} {tables : List (Nat × List (SortedMemRow F))}
    (hNdW : (tables.map Prod.fst).Nodup)
    (hTabs : ∀ p ∈ tables, ValidSortedMemTable p.1 p.2 ∧
      OfflineRam.SmallCast F (max 4 (p.2.length + 1)))
    (hBal : sortedRamBalance events tables) :
    OfflineRam.AllocTableValid (sortedTablesAllocs tables) ∧
    OfflineRam.allocBalance (sortedEventsToAllocSkeleton events) (sortedTablesAllocs tables) := by
  have hTableAllocsNd : ∀ w rows, ValidSortedMemTable w rows →
      OfflineRam.SmallCast F (max 4 (rows.length + 1)) →
      (rows.filterMap fun r =>
        if r.active = 1 ∧ r.isAlloc = 1 then some (⟨w, r.addr⟩ : OfflineRam.AllocEntry F)
        else none).Nodup := by
    intro w rows hTab hSm
    obtain ⟨hNle, hAct, hInact⟩ := sortedMemTable_active_prefix hTab
    have hMapEq : (rows.filterMap fun r =>
        if r.active = 1 ∧ r.isAlloc = 1 then some (⟨w, r.addr⟩ : OfflineRam.AllocEntry F)
        else none) =
      ((List.range (activeCount rows)).filter fun i =>
        decide (if h : i < rows.length then rows[i].isAlloc = 1 else false)).map fun i =>
          if h : i < rows.length then ⟨w, rows[i].addr⟩ else ⟨w, 0⟩ := by
      have hsplit : rows = rows.take (activeCount rows) ++ rows.drop (activeCount rows) :=
        (List.take_append_drop _ _).symm
      conv_lhs => rw [hsplit, List.filterMap_append]
      have hDropNil : (rows.drop (activeCount rows)).filterMap (fun r =>
          if r.active = 1 ∧ r.isAlloc = 1 then some (⟨w, r.addr⟩ : OfflineRam.AllocEntry F)
          else none) = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro r hr
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
        have hk' : activeCount rows + k < rows.length := by
          simp only [List.length_drop] at hk; omega
        rw [List.getElem_drop]
        have hz := hInact (activeCount rows + k) hk' (by omega)
        simp [hz, zero_ne_one]
      rw [hDropNil, List.append_nil]
      have hTake : ∀ k (hk : k ≤ activeCount rows),
          (rows.take k).filterMap (fun r =>
            if r.active = 1 ∧ r.isAlloc = 1 then some (⟨w, r.addr⟩ : OfflineRam.AllocEntry F)
            else none) =
          ((List.range k).filter fun i =>
            decide (if h : i < rows.length then rows[i].isAlloc = 1 else false)).map fun i =>
              if h : i < rows.length then ⟨w, rows[i].addr⟩ else ⟨w, 0⟩ := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ m ih =>
            intro hm
            rw [List.take_succ_eq_append_getElem (by omega), List.filterMap_append,
              List.range_succ, List.filter_append, List.map_append, ih (by omega)]
            congr 1
            have hmLt : m < rows.length := by omega
            have hActM := hAct m (by omega)
            simp only [List.filterMap_cons, List.filterMap_nil, List.filter_cons, List.filter_nil,
              hmLt, ↓reduceDIte, hActM, true_and]
            by_cases hAl : rows[m].isAlloc = 1
            · simp [hAl, hmLt]
            · simp [hAl]
      exact hTake (activeCount rows) le_rfl
    rw [hMapEq]
    have hFiltNd : ((List.range (activeCount rows)).filter fun i =>
        decide (if h : i < rows.length then rows[i].isAlloc = 1 else false)).Nodup :=
      List.Nodup.filter _ List.nodup_range
    rw [List.nodup_map_iff_inj_on hFiltNd]
    intro i hi j hj hEq
    obtain ⟨hiR, hiAl⟩ := List.mem_filter.mp hi
    obtain ⟨hjR, hjAl⟩ := List.mem_filter.mp hj
    have hiN : i < activeCount rows := List.mem_range.mp hiR
    have hjN : j < activeCount rows := List.mem_range.mp hjR
    have hiLen : i < rows.length := by omega
    have hjLen : j < rows.length := by omega
    simp only [hiLen, hjLen, ↓reduceDIte, OfflineRam.AllocEntry.mk.injEq, true_and] at hEq
    have hiAl' : rows[i].isAlloc = 1 := by simpa [hiLen] using of_decide_eq_true hiAl
    have hjAl' : rows[j].isAlloc = 1 := by simpa [hjLen] using of_decide_eq_true hjAl
    exact sortedMemTable_unique_alloc hTab hSm hiN hjN hiAl' hjAl' hEq
  have hValid : OfflineRam.AllocTableValid (sortedTablesAllocs tables) := by
    have hValidAux : ∀ (ts : List (Nat × List (SortedMemRow F))),
        (ts.map Prod.fst).Nodup →
        (∀ p ∈ ts, ValidSortedMemTable p.1 p.2 ∧
          OfflineRam.SmallCast F (max 4 (p.2.length + 1))) →
        (sortedTablesAllocs ts).Nodup := by
      intro ts
      induction ts with
      | nil => intro _ _; simp [sortedTablesAllocs]
      | cons hd tl ih =>
          intro hNd hTs
          simp only [List.map_cons, List.nodup_cons] at hNd
          simp only [sortedTablesAllocs, List.flatMap_cons, List.nodup_append]
          have hHd := hTs hd List.mem_cons_self
          refine ⟨hTableAllocsNd hd.1 hd.2 hHd.1 hHd.2,
            ih hNd.2 (fun p hp => hTs p (List.mem_cons_of_mem _ hp)), ?_⟩
          intro x hx y hy hxy
          subst hxy
          obtain ⟨r, _, hrx⟩ := List.mem_filterMap.mp hx
          split_ifs at hrx
          simp only [Option.some.injEq] at hrx
          subst hrx
          obtain ⟨p, hp, hyp⟩ := List.mem_flatMap.mp hy
          obtain ⟨r', _, hry⟩ := List.mem_filterMap.mp hyp
          split_ifs at hry
          simp only [Option.some.injEq] at hry
          have hw : p.1 = hd.1 := congrArg OfflineRam.AllocEntry.width hry
          exact hNd.1 (List.mem_map.mpr ⟨p, hp, hw⟩)
    exact hValidAux tables hNdW hTabs
  have hPerm := (sortedRamBalance_iff_perm events tables).mp hBal
  have hAllocBal : OfflineRam.allocBalance (sortedEventsToAllocSkeleton events)
      (sortedTablesAllocs tables) := by
    ext ⟨w, a⟩
    simp only [OfflineRam.allocLedger, Finsupp.sub_apply, Finsupp.zero_apply,
      OfflineRam.allocPushLedger_apply, OfflineRam.allocPullLedger_apply]
    have hProjPerm :
        ((events.map SortedRamEvent.toTuple).filter (fun t =>
          decide (t.2.2.2.1 = .alloc ∧ t.1 = w ∧ t.2.1 = a))).Perm
        ((activeTableTuples tables).filter (fun t =>
          decide (t.2.2.2.1 = .alloc ∧ t.1 = w ∧ t.2.1 = a))) :=
      hPerm.filter _
    have hLenEq := hProjPerm.length_eq
    have hLeft :
        ((events.map SortedRamEvent.toTuple).filter (fun t =>
          decide (t.2.2.2.1 = .alloc ∧ t.1 = w ∧ t.2.1 = a))).length =
        (sortedEventsToAllocSkeleton events).countP
          (fun e => decide (e.kind = .alloc ∧ (e.width, e.addr) = (w, a))) := by
      rw [← List.countP_eq_length_filter, List.countP_map, sortedEventsToAllocSkeleton,
        List.countP_map]
      congr 1; funext e
      by_cases hk : e.kind = .alloc <;> by_cases hw : e.width = w <;> by_cases ha : e.addr = a <;>
        simp [SortedRamEvent.toTuple, hk, hw, ha]
    have hRight :
        ((activeTableTuples tables).filter (fun t =>
          decide (t.2.2.2.1 = .alloc ∧ t.1 = w ∧ t.2.1 = a))).length =
        (sortedTablesAllocs tables).countP
          (fun x => decide ((x.width, x.addr) = (w, a))) := by
      rw [← List.countP_eq_length_filter]
      unfold activeTableTuples sortedTablesAllocs
      have hPer : ∀ p ∈ tables,
          (p.2.filterMap (fun r => if r.active = 1 then some (r.toTuple p.1) else none)).countP
            (fun t => decide (t.2.2.2.1 = .alloc ∧ t.1 = w ∧ t.2.1 = a)) =
          (p.2.filterMap (fun r =>
            if r.active = 1 ∧ r.isAlloc = 1 then some (⟨p.1, r.addr⟩ : OfflineRam.AllocEntry F)
            else none)).countP (fun x => decide ((x.width, x.addr) = (w, a))) := by
        intro p hp
        obtain ⟨hTab, hSm⟩ := hTabs p hp
        have hSm4 : OfflineRam.SmallCast F 4 := OfflineRam.smallCast_mono hSm (le_max_left _ _)
        have hOh := sortedMemTable_onehot hTab hSm4
        suffices ∀ (rs : List (SortedMemRow F)),
            (∀ r ∈ rs, r.active = 1 → (r.kind = .alloc ↔ r.isAlloc = 1)) →
            (rs.filterMap (fun r => if r.active = 1 then some (r.toTuple p.1) else none)).countP
              (fun t => decide (t.2.2.2.1 = .alloc ∧ t.1 = w ∧ t.2.1 = a)) =
            (rs.filterMap (fun r =>
              if r.active = 1 ∧ r.isAlloc = 1 then some (⟨p.1, r.addr⟩ : OfflineRam.AllocEntry F)
              else none)).countP (fun x => decide ((x.width, x.addr) = (w, a))) by
          apply this p.2
          intro r hr hA1
          rcases (hOh r hr).2.2 hA1 |>.1 with h | h | h
          · simp [h.1, h.2.2.2.2.1]
          · simp [h.1, h.2.2.2.2.1, zero_ne_one]
          · simp [h.1, h.2.2.2.2.1, zero_ne_one]
        intro rs hrs
        induction rs with
        | nil => simp
        | cons r rest ih =>
            have hih := ih (fun x hx => hrs x (List.mem_cons_of_mem _ hx))
            simp only [List.filterMap_cons]
            by_cases hA : r.active = 1
            · have hIff := hrs r List.mem_cons_self hA
              by_cases hAl : r.isAlloc = 1
              · have hk : r.kind = .alloc := hIff.mpr hAl
                simp only [hA, hAl, and_self, ↓reduceIte, List.countP_cons, SortedMemRow.toTuple,
                  hk, true_and]
                by_cases hwa : p.1 = w ∧ r.addr = a
                · have h1 : decide (p.1 = w ∧ r.addr = a) = true := decide_eq_true hwa
                  have h2 : decide ((p.1, r.addr) = (w, a)) = true :=
                    decide_eq_true (Prod.ext hwa.1 hwa.2)
                  rw [h1, h2]
                  simp only [↓reduceIte]
                  exact congrArg (· + 1) hih
                · have h1 : decide (p.1 = w ∧ r.addr = a) = false := decide_eq_false hwa
                  have h2 : decide ((p.1, r.addr) = (w, a)) = false :=
                    decide_eq_false (fun h => hwa (Prod.mk.inj h))
                  rw [h1, h2]
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  exact hih
              · have hk : r.kind ≠ .alloc := fun h => hAl (hIff.mp h)
                simp only [hA, hAl, and_false, ↓reduceIte, List.countP_cons, SortedMemRow.toTuple,
                  hk, false_and, decide_false]
                exact hih
            · simp only [hA, false_and, ↓reduceIte]
              exact hih
      clear hPerm hProjPerm hLenEq hLeft hValid hBal hNdW
      induction tables with
      | nil => simp
      | cons hd tl ih =>
          simp only [List.flatMap_cons, List.countP_append]
          rw [hPer hd List.mem_cons_self,
            ih (fun p hp => hTabs p (List.mem_cons_of_mem _ hp))
              (fun p hp => hPer p (List.mem_cons_of_mem _ hp))]
    rw [hLeft, hRight] at hLenEq
    omega
  exact ⟨hValid, hAllocBal⟩

/-- **Unique allocation per `(width, addr)` across `events` (`sorted_alloc_unique_per_addr`):**
Balanced against `ValidSortedMemTable`s (with distinct widths), at most one event in
`events` has `kind = .alloc` at any `(width, addr)`. -/
theorem sorted_alloc_unique_per_addr {F : Type} [Field F] [DecidableEq F]
    {events : List (SortedRamEvent F)} {tables : List (Nat × List (SortedMemRow F))}
    (hNdW : (tables.map Prod.fst).Nodup)
    (hTabs : ∀ p ∈ tables, ValidSortedMemTable p.1 p.2 ∧
      OfflineRam.SmallCast F (max 4 (p.2.length + 1)))
    (hBal : sortedRamBalance events tables)
    {i j : Nat} (hi : i < events.length) (hj : j < events.length)
    (hki : events[i].kind = .alloc) (hkj : events[j].kind = .alloc)
    (hw : events[i].width = events[j].width) (ha : events[i].addr = events[j].addr) :
    i = j := by
  obtain ⟨hValid, hAllocBal⟩ := sorted_tables_allocs_valid_and_balance hNdW hTabs hBal
  exact OfflineRam.alloc_unique_per_addr hValid hAllocBal
    (by simp [sortedEventsToAllocSkeleton, hi])
    (by simp [sortedEventsToAllocSkeleton, hj])
    (by simp [sortedEventsToAllocSkeleton, hki])
    (by simp [sortedEventsToAllocSkeleton, hkj])
    (by simp [sortedEventsToAllocSkeleton, hw])
    (by simp [sortedEventsToAllocSkeleton, ha])

/-- Convert active rows of a `<SLICE_INIT:w>` table into `.alloc` `SortedRamEvent`s
(using `curTs := 0` when timestamps are irrelevant for address disjointness). -/
def sliceInitSortedAllocEvents {F : Type} [Field F] [DecidableEq F]
    (w : Nat) (rows : List (Slice.SliceInitRow F)) : List (SortedRamEvent F) :=
  rows.filterMap fun r =>
    if r.active = 1 then
      some { width := w, addr := r.curAddr, curTs := 0, kind := .alloc, val := r.init }
    else none

/-- **Slice Interval Disjointness via `<MEM_TRACE:w>` (`sorted_sliceInit_disjoint`):**
With ZERO `<ALLOC:w>` chip, balancing `<SLICE_INIT:w>` `.alloc` events plus `otherEvents`
against `ValidSortedMemTable`s guarantees that all allocated slice intervals
`[base_i, base_i + len_i)` are pairwise disjoint and disjoint from every single-cell
`.alloc` event in `otherEvents`. -/
theorem sorted_sliceInit_disjoint {F : Type} [Field F] [DecidableEq F]
    {w : Nat} {sliceRows : List (Slice.SliceInitRow F)}
    {otherEvents : List (SortedRamEvent F)}
    {tables : List (Nat × List (SortedMemRow F))}
    (hSliceTab : Slice.ValidSliceInitTable w sliceRows)
    (hSmallSlice : OfflineRam.SmallCast F (sliceRows.length + 2))
    (hNdW : (tables.map Prod.fst).Nodup)
    (hTabs : ∀ p ∈ tables, ValidSortedMemTable p.1 p.2 ∧
      OfflineRam.SmallCast F (max 4 (p.2.length + 1)))
    (hBal : sortedRamBalance (sliceInitSortedAllocEvents w sliceRows ++ otherEvents) tables) :
    ∃ segs : List (Nat × F × F × List F),
      (∀ s ∈ segs, 1 ≤ s.1 ∧ s.1 ≤ sliceRows.length ∧ (s.1 : F) ≠ 0 ∧ s.2.2.2.length = w) ∧
      (segs.map (·.1)).sum ≤ sliceRows.length ∧
      Slice.sliceInitCalls w sliceRows =
        segs.map (fun s =>
          { width := w, tStart := s.2.2.1, len := (s.1 : F),
            init := s.2.2.2, base := s.2.1, tOut := s.2.2.1 + (s.1 : F) }) ∧
      (∀ (i j : Nat) (hi : i < segs.length) (hj : j < segs.length)
         (k₁ k₂ : Nat), k₁ < segs[i].1 → k₂ < segs[j].1 →
         segs[i].2.1 + (k₁ : F) = segs[j].2.1 + (k₂ : F) → i = j ∧ k₁ = k₂) ∧
      (∀ (i : Nat) (hi : i < segs.length) (k : Nat), k < segs[i].1 →
         ∀ e ∈ otherEvents, e.kind = .alloc → e.width = w →
           segs[i].2.1 + (k : F) ≠ e.addr) := by
  obtain ⟨hValid, hAllocBal⟩ := sorted_tables_allocs_valid_and_balance hNdW hTabs hBal
  have hSkelApp : sortedEventsToAllocSkeleton (sliceInitSortedAllocEvents w sliceRows ++ otherEvents) =
      sortedEventsToAllocSkeleton (sliceInitSortedAllocEvents w sliceRows) ++
        sortedEventsToAllocSkeleton otherEvents := by
    simp [sortedEventsToAllocSkeleton]
  rw [hSkelApp] at hAllocBal
  have hKind : ∀ e ∈ sortedEventsToAllocSkeleton (sliceInitSortedAllocEvents w sliceRows),
      e.kind = .alloc := by
    intro e he
    obtain ⟨se, hse, rfl⟩ := List.mem_map.mp he
    obtain ⟨r, _, hsome⟩ := List.mem_filterMap.mp hse
    split_ifs at hsome
    simp only [Option.some.injEq] at hsome
    subst hsome; rfl
  have hProj : (sortedEventsToAllocSkeleton (sliceInitSortedAllocEvents w sliceRows)).map
      (fun e => (⟨e.width, e.addr⟩ : OfflineRam.AllocEntry F)) =
      Slice.sliceInitAllocs w sliceRows := by
    suffices ∀ (rs : List (Slice.SliceInitRow F)),
        (sortedEventsToAllocSkeleton (sliceInitSortedAllocEvents w rs)).map
          (fun e => (⟨e.width, e.addr⟩ : OfflineRam.AllocEntry F)) =
        Slice.sliceInitAllocs w rs from this sliceRows
    intro rs
    unfold sortedEventsToAllocSkeleton sliceInitSortedAllocEvents Slice.sliceInitAllocs
    rw [List.map_map]
    induction rs with
    | nil => simp
    | cons r rest ih =>
        simp only [List.filterMap_cons]
        by_cases hA : r.active = 1
        · simp only [hA, ↓reduceIte, List.map_cons, Function.comp_apply]; exact congrArg _ ih
        · simp only [hA, ↓reduceIte]; exact ih
  have hBalSlice := (Slice.allocBalance_sliceEvents_iff hKind hProj).mp hAllocBal
  obtain ⟨segs, hSegs, hSum, hCalls, _, _, hDisjSegs, hDisjOther⟩ :=
    Slice.sliceInit_disjoint_from_allocs hSliceTab hSmallSlice hValid hBalSlice
  refine ⟨segs, hSegs, hSum, hCalls, hDisjSegs, ?_⟩
  intro i hi k hk e heMem heKind heWidth
  exact hDisjOther i hi k hk _ (List.mem_map.mpr ⟨e, heMem, rfl⟩) heKind heWidth

/-! ### 1.5 Core Soundness Theorem (`sorted_ram_replay_sound`) & Goldilocks Instantiation -/

/-- Two lists that are permutations of each other and both strictly increasing under a `Nat` key
must be identically equal. -/
private theorem perm_eq_of_pairwise_lt {α : Type*} {key : α → Nat} :
    ∀ {l₁ l₂ : List α},
      l₁.Perm l₂ →
      l₁.Pairwise (fun a b => key a < key b) →
      l₂.Pairwise (fun a b => key a < key b) →
      l₁ = l₂
  | [], l₂, hPerm, _, _ => List.Perm.nil_eq hPerm
  | x :: xs, [], hPerm, _, _ => absurd (List.Perm.nil_eq hPerm.symm).symm (List.cons_ne_nil x xs)
  | x :: xs, y :: ys, hPerm, h₁, h₂ => by
      obtain ⟨hxlt, hxs⟩ := List.pairwise_cons.mp h₁
      obtain ⟨hylt, hys⟩ := List.pairwise_cons.mp h₂
      have hxy : x = y := by
        have hxMem : x ∈ y :: ys := hPerm.subset List.mem_cons_self
        have hyMem : y ∈ x :: xs := hPerm.symm.subset List.mem_cons_self
        rcases List.mem_cons.mp hxMem with rfl | hxYs
        · rfl
        · rcases List.mem_cons.mp hyMem with hEq | hyXs
          · exact hEq.symm
          · exfalso
            have h1 := hylt x hxYs
            have h2 := hxlt y hyXs
            omega
      subst hxy
      exact congrArg (x :: ·) (perm_eq_of_pairwise_lt (hPerm.cons_inv) hxs hys)

/-- Contiguous slice characterization: in a `ValidSortedMemTable`, filtering active rows
matching `addr = a` yields a contiguous subslice of `rows` whose first element has
`isAlloc = 1` and whose adjacent elements are adjacent in `rows` with `sameAddr = 1`. -/
private theorem active_addr_filter_contiguous {F : Type} [Field F] [DecidableEq F]
    {w : Nat} {rows : List (SortedMemRow F)}
    (hTab : ValidSortedMemTable w rows)
    (hSmall : OfflineRam.SmallCast F (max 4 (rows.length + 1)))
    (a : F) :
    let rs := rows.filter (fun r => decide (r.active = 1 ∧ r.addr = a))
    ∃ start : Nat,
      start + rs.length ≤ activeCount rows ∧
      (∀ k (hk : k < rs.length),
        ∃ hsk : start + k < rows.length, rs[k]'hk = rows[start + k]'hsk) ∧
      (∀ hpos : 0 < rs.length, (rs[0]'hpos).isAlloc = 1) ∧
      (∀ j (hj : j + 1 < rs.length),
        rs[j + 1].isAlloc = 0 ∧ rs[j + 1].sameAddr = 1) := by
  obtain ⟨hNle, hAct, hInact⟩ := sortedMemTable_active_prefix hTab
  have hBlocks := sortedMemTable_addr_strict_blocks hTab hSmall
  let N := activeCount rows
  let pred : SortedMemRow F → Bool := fun r => decide (r.active = 1 ∧ r.addr = a)
  let idxs := (List.range N).filter fun i =>
    decide (if h : i < rows.length then rows[i].addr = a else false)
  have hFiltEq : rows.filter pred = idxs.map (fun i =>
      if h : i < rows.length then rows[i] else SortedMemRow.padding w) := by
    have hsplit : rows = rows.take N ++ rows.drop N := (List.take_append_drop N rows).symm
    conv_lhs => rw [hsplit, List.filter_append]
    have hDropNil : (rows.drop N).filter pred = [] := by
      rw [List.filter_eq_nil_iff]
      intro r hr
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
      have hk' : N + k < rows.length := by simp only [List.length_drop] at hk; omega
      rw [List.getElem_drop]
      simp [pred, hInact (N + k) hk' (by omega), zero_ne_one]
    rw [hDropNil, List.append_nil]
    have hTake : ∀ m (hm : m ≤ N),
        (rows.take m).filter pred =
        ((List.range m).filter fun i =>
          decide (if h : i < rows.length then rows[i].addr = a else false)).map fun i =>
            if h : i < rows.length then rows[i] else SortedMemRow.padding w := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ k ih =>
          intro hk
          rw [List.take_succ_eq_append_getElem (by omega), List.filter_append,
            List.range_succ, List.filter_append, List.map_append, ih (by omega)]
          congr 1
          have hkLen : k < rows.length := by omega
          have hActK : rows[k].active = 1 := hAct k (by omega)
          simp only [List.filter_cons, List.filter_nil, pred, hActK, true_and, hkLen, ↓reduceDIte]
          by_cases hAd : rows[k].addr = a
          · simp [hAd, hkLen]
          · simp [hAd]
    exact hTake N le_rfl
  dsimp only
  cases hIdxs : idxs with
  | nil =>
      have hNil : rows.filter (fun r => decide (r.active = 1 ∧ r.addr = a)) = [] := by
        simpa [pred, hIdxs] using hFiltEq
      refine ⟨0, ?_, ?_, ?_, ?_⟩
      · rw [hNil]; simp
      · intro k hk; rw [hNil] at hk; simp at hk
      · intro hpos; rw [hNil] at hpos; simp at hpos
      · intro j hj; rw [hNil] at hj; simp at hj
  | cons s rest =>
      have hsIn : s ∈ idxs := by simp [hIdxs]
      obtain ⟨hsR, hsAd⟩ := List.mem_filter.mp hsIn
      have hsN : s < N := List.mem_range.mp hsR
      have hsLen : s < rows.length := by omega
      have hsAdEq : rows[s].addr = a := by
        have := of_decide_eq_true hsAd
        simpa [hsLen] using this
      -- `idxs` is strictly increasing and contiguous, hence `idxs = List.range' s idxs.length`.
      have hIdxsPw : idxs.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
      have hIdxsRange : idxs = List.range' s idxs.length := by
        have hLastMem : idxs.getLast (by simp [hIdxs]) ∈ idxs := List.getLast_mem _
        obtain ⟨hlR, hlAd⟩ := List.mem_filter.mp hLastMem
        have hlN : idxs.getLast (by simp [hIdxs]) < N := List.mem_range.mp hlR
        have hlLen : idxs.getLast (by simp [hIdxs]) < rows.length := by omega
        have hlAdEq : rows[idxs.getLast (by simp [hIdxs])].addr = a := by
          have := of_decide_eq_true hlAd
          simpa [hlLen] using this
        have hStep1 : ∀ k (hk : k + 1 < idxs.length), idxs[k + 1] = idxs[k]'(by omega) + 1 := by
          intro k hk
          have hlt := List.pairwise_iff_getElem.mp hIdxsPw k (k + 1) (by omega) hk (Nat.lt_succ_self k)
          by_contra hne
          let mid := idxs[k]'(by omega) + 1
          have hmidGt : idxs[k]'(by omega) < mid := Nat.lt_succ_self _
          have hmidLt : mid < idxs[k + 1] := by omega
          have hMemK := List.getElem_mem (l := idxs) (by omega : k < idxs.length)
          have hMemK1 := List.getElem_mem (l := idxs) hk
          obtain ⟨hkR, hkAd⟩ := List.mem_filter.mp hMemK
          obtain ⟨hk1R, hk1Ad⟩ := List.mem_filter.mp hMemK1
          have hkN : idxs[k]'(by omega) < N := List.mem_range.mp hkR
          have hk1N : idxs[k + 1] < N := List.mem_range.mp hk1R
          have hkLen : idxs[k]'(by omega) < rows.length := by omega
          have hk1Len : idxs[k + 1] < rows.length := by omega
          have hkAdEq : rows[idxs[k]'(by omega)].addr = a := by
            have := of_decide_eq_true hkAd; simpa [hkLen] using this
          have hk1AdEq : rows[idxs[k + 1]].addr = a := by
            have := of_decide_eq_true hk1Ad; simpa [hk1Len] using this
          have hMidAd : (rows[mid]'(by omega)).addr = a := by
            have hC := hBlocks.2.2.1 (idxs[k]'(by omega)) mid idxs[k + 1] hk1N
              (by omega) (by omega) (hkAdEq.trans hk1AdEq.symm)
            exact hC.trans hkAdEq
          have hMidIn : mid ∈ idxs := List.mem_filter.mpr
            ⟨List.mem_range.mpr (by omega), by simp [show mid < rows.length by omega, hMidAd]⟩
          obtain ⟨m, hm, hmEq⟩ := List.getElem_of_mem hMidIn
          rcases Nat.lt_trichotomy m k with hmk | rfl | hkm
          · have := List.pairwise_iff_getElem.mp hIdxsPw m k hm (by omega) hmk
            omega
          · omega
          · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hkm) with rfl | hk1m
            · rw [hmEq] at hmidLt; omega
            · have := List.pairwise_iff_getElem.mp hIdxsPw (k + 1) m hk hm hk1m
              omega
        have hGet : ∀ k (hk : k < idxs.length), idxs[k]'hk = s + k := by
          intro k
          induction k with
          | zero => intro _; simp [hIdxs]
          | succ m ih =>
              intro hm
              rw [hStep1 m hm, ih (by omega)]
              omega
        apply List.ext_getElem (by simp)
        intro k hk1 hk2
        rw [hGet k hk1, List.getElem_range']
        simp
      have hLenEq : (rows.filter pred).length = idxs.length := by simp [hFiltEq]
      have hEndLe : s + (rows.filter pred).length ≤ N := by
        rw [hLenEq]
        have hLastMem : idxs[idxs.length - 1]'(by simp [hIdxs]) ∈ idxs := List.getElem_mem _
        obtain ⟨hlR, _⟩ := List.mem_filter.mp hLastMem
        have hlN : idxs[idxs.length - 1]'(by simp [hIdxs]) < N := List.mem_range.mp hlR
        have hLastVal : idxs[idxs.length - 1]'(by simp [hIdxs]) = s + (idxs.length - 1) := by
          have hG : (List.range' s idxs.length)[idxs.length - 1]'(by simp [hIdxs]) =
              s + (idxs.length - 1) := by simp
          simpa [← hIdxsRange] using hG
        have hPos : 0 < idxs.length := by simp [hIdxs]
        omega
      have hGetRs : ∀ k (hk : k < (rows.filter pred).length),
          ∃ hsk : s + k < rows.length, (rows.filter pred)[k]'hk = rows[s + k]'hsk := by
        intro k hk
        have hkI : k < idxs.length := hLenEq ▸ hk
        have hElem : idxs[k]'hkI = s + k := by
          have hG : (List.range' s idxs.length)[k]'(by simpa using hkI) = s + k := by simp
          simpa [← hIdxsRange] using hG
        refine ⟨by omega, ?_⟩
        simp only [hFiltEq, List.getElem_map, hElem, show s + k < rows.length by omega, ↓reduceDIte]
      have hFirstAlloc : ∀ hpos : 0 < (rows.filter pred).length,
          ((rows.filter pred)[0]'hpos).isAlloc = 1 := by
        intro hpos
        obtain ⟨hsk, hEq0⟩ := hGetRs 0 hpos
        rw [hEq0]
        simp only [Nat.add_zero]
        apply (hBlocks.2.2.2.2 s hsN).mpr
        cases s with
        | zero => exact Or.inl rfl
        | succ s' =>
            right
            intro hSamePrev
            have hPrevAd : rows[s'].addr = a := hSamePrev.symm.trans hsAdEq
            have hPrevIn : s' ∈ idxs := List.mem_filter.mpr
              ⟨List.mem_range.mpr (by omega), by simp [show s' < rows.length by omega, hPrevAd]⟩
            rw [hIdxsRange] at hPrevIn
            obtain ⟨t, _, ht⟩ := List.mem_range'.mp hPrevIn
            omega
      have hLater : ∀ j (hj : j + 1 < (rows.filter pred).length),
          ((rows.filter pred)[j + 1]'hj).isAlloc = 0 ∧
          ((rows.filter pred)[j + 1]'hj).sameAddr = 1 := by
        intro j hj
        obtain ⟨hsk1, hEq1⟩ := hGetRs (j + 1) hj
        obtain ⟨hsk0, hEq0⟩ := hGetRs j (by omega)
        rw [hEq1]
        have hMem0 := List.getElem_mem (l := rows.filter pred) (by omega : j < (rows.filter pred).length)
        have hMem1 := List.getElem_mem (l := rows.filter pred) hj
        have hAd0 : ((rows.filter pred)[j]'(by omega)).addr = a :=
          (of_decide_eq_true (List.mem_filter.mp hMem0).2).2
        have hAd1 : ((rows.filter pred)[j + 1]'hj).addr = a :=
          (of_decide_eq_true (List.mem_filter.mp hMem1).2).2
        rw [hEq0] at hAd0
        rw [hEq1] at hAd1
        exact hBlocks.2.2.2.1 (s + j) (s + (j + 1)) (by omega) (by omega) (hAd0.trans hAd1.symm)
      exact ⟨s, hEndLe, hGetRs, hFirstAlloc, hLater⟩

/-- Per-cell chain theorem for the sorted memory protocol: for every cell `(w, a)`, the
chronological filtered event stream `es := events.filter (·.width = w ∧ ·.addr = a)`
starts with `.alloc`, all subsequent events are non-alloc with `K`-bit positive timestamp
differences, and every `.read` preserves the preceding event's value! -/
theorem sorted_ram_chain {F : Type} [Field F] [DecidableEq F]
    {T_max K : Nat}
    {events : List (SortedRamEvent F)} {tables : List (Nat × List (SortedMemRow F))}
    (hSorted : events.Pairwise (fun a b => a.curTs < b.curTs))
    (hBound : ∀ e ∈ events, e.curTs < T_max)
    (hNdW : (tables.map Prod.fst).Nodup)
    (hTabs : ∀ p ∈ tables, ValidSortedMemTable p.1 p.2 ∧ SortedMemTsBound K p.2)
    (hBal : sortedRamBalance events tables)
    (hSmall : OfflineRam.SmallCast F (max (T_max + 2 ^ K) ((tables.map fun p => p.2.length).sum + 4)))
    (w : Nat) (a : F) :
    let es := events.filter (fun e => decide (e.width = w ∧ e.addr = a))
    (∀ e0 rest, es = e0 :: rest → e0.kind = .alloc) ∧
    (∀ j (hj : j + 1 < es.length),
      es[j + 1].kind ≠ .alloc ∧
      (es[j + 1].kind = .read → es[j + 1].val = (es[j]'(by omega)).val) ∧
      ∃ d : Nat, d < 2 ^ K ∧
        (es[j + 1].curTs : F) - ((es[j]'(by omega)).curTs : F) = ((d + 1 : Nat) : F)) := by
  intro es
  have hSmallTs : OfflineRam.SmallCast F (T_max + 2 ^ K) :=
    OfflineRam.smallCast_mono hSmall (le_max_left _ _)
  have hSmall4 : OfflineRam.SmallCast F 4 :=
    OfflineRam.smallCast_mono hSmall (le_trans (by omega) (le_max_right _ _))
  have hPermAll := (sortedRamBalance_iff_perm events tables).mp hBal
  let cellPred : SortedRamTuple F → Bool := fun t => decide (t.1 = w ∧ t.2.1 = a)
  have hCellPerm : (es.map SortedRamEvent.toTuple).Perm
      ((activeTableTuples tables).filter cellPred) := by
    have hL : (events.map SortedRamEvent.toTuple).filter cellPred =
        es.map SortedRamEvent.toTuple := by
      rw [List.filter_map]
      rfl
    rw [← hL]
    exact hPermAll.filter cellPred
  cases hFind : tables.find? (fun p => decide (p.1 = w)) with
  | none =>
      have hRightNil : (activeTableTuples tables).filter cellPred = [] := by
        rw [List.filter_eq_nil_iff]
        intro t ht
        unfold activeTableTuples at ht
        obtain ⟨p, hp, htp⟩ := List.mem_flatMap.mp ht
        obtain ⟨r, _, hrEq⟩ := List.mem_filterMap.mp htp
        split_ifs at hrEq
        simp only [Option.some.injEq] at hrEq
        subst hrEq
        have hne : p.1 ≠ w := by
          have := List.find?_eq_none.mp hFind p hp
          simpa using this
        simp [cellPred, SortedMemRow.toTuple, hne]
      rw [hRightNil] at hCellPerm
      have hEsNil : es = [] := List.map_eq_nil_iff.mp (List.Perm.nil_eq hCellPerm.symm).symm
      refine ⟨?_, ?_⟩
      · intro e0 rest h; rw [hEsNil] at h; cases h
      · intro j hj; rw [hEsNil] at hj; simp at hj
  | some p =>
      have hpMem : p ∈ tables := List.mem_of_find?_eq_some hFind
      have hpW : p.1 = w := of_decide_eq_true
        (List.find?_some (p := fun q : Nat × List (SortedMemRow F) => decide (q.1 = w)) hFind)
      rcases p with ⟨w', rows⟩
      dsimp only at hpW
      subst w'
      obtain ⟨hTab, hTsBnd⟩ := hTabs (w, rows) hpMem
      dsimp only at hTab hTsBnd
      have hRowsLeSum : rows.length ≤ (tables.map fun p => p.2.length).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨(w, rows), hpMem, rfl⟩)
      have hSmallRows : OfflineRam.SmallCast F (max 4 (rows.length + 1)) :=
        OfflineRam.smallCast_mono hSmall (le_trans (by omega) (le_max_right _ _))
      -- Filter `activeTableTuples tables` by `cellPred` isolates `(w, rows)` alone!
      let rs := rows.filter (fun r => decide (r.active = 1 ∧ r.addr = a))
      have hRightEq : (activeTableTuples tables).filter cellPred =
          rs.map (SortedMemRow.toTuple w) := by
        have hUnique : ∀ (ts : List (Nat × List (SortedMemRow F))),
            (ts.map Prod.fst).Nodup → (w, rows) ∈ ts →
            (activeTableTuples ts).filter cellPred = rs.map (SortedMemRow.toTuple w) := by
          intro ts
          induction ts with
          | nil => intro _ h; cases h
          | cons hd tl ih =>
              intro hNd hMem
              simp only [List.map_cons, List.nodup_cons] at hNd
              simp only [activeTableTuples, List.flatMap_cons, List.filter_append]
              rcases List.mem_cons.mp hMem with rfl | hTl
              · have hTlNil : ((tl.flatMap fun p => p.2.filterMap fun r =>
                    if r.active = 1 then some (r.toTuple p.1) else none).filter cellPred) = [] := by
                  rw [List.filter_eq_nil_iff]
                  intro t ht
                  obtain ⟨q, hq, htq⟩ := List.mem_flatMap.mp ht
                  obtain ⟨r, _, hrEq⟩ := List.mem_filterMap.mp htq
                  split_ifs at hrEq
                  simp only [Option.some.injEq] at hrEq
                  subst hrEq
                  have hne : q.1 ≠ w := fun h => hNd.1 (List.mem_map.mpr ⟨q, hq, h⟩)
                  simp [cellPred, SortedMemRow.toTuple, hne]
                rw [hTlNil, List.append_nil]
                clear ih hTlNil hNd
                suffices ∀ (xs : List (SortedMemRow F)),
                    (xs.filterMap fun r => if r.active = 1 then some (r.toTuple w) else none).filter
                      cellPred =
                    (xs.filter fun r => decide (r.active = 1 ∧ r.addr = a)).map
                      (SortedMemRow.toTuple w) from this rows
                intro xs
                induction xs with
                | nil => simp
                | cons r rest ihr =>
                    simp only [List.filterMap_cons, List.filter_cons]
                    by_cases hA : r.active = 1
                    · by_cases hAd : r.addr = a
                      · simp only [hA, hAd, and_self, ↓reduceIte, List.filter_cons, cellPred,
                          SortedMemRow.toTuple, decide_true, List.map_cons]
                        exact congrArg _ ihr
                      · simp only [hA, hAd, and_false, ↓reduceIte, List.filter_cons, cellPred,
                          SortedMemRow.toTuple, decide_false, Bool.false_eq_true]
                        exact ihr
                    · simp only [hA, false_and, ↓reduceIte, decide_false, Bool.false_eq_true]
                      exact ihr
              · have hHdNe : hd.1 ≠ w := fun h =>
                  hNd.1 (h ▸ List.mem_map.mpr ⟨(w, rows), hTl, rfl⟩)
                have hHdNil : (hd.2.filterMap fun r =>
                    if r.active = 1 then some (r.toTuple hd.1) else none).filter cellPred = [] := by
                  rw [List.filter_eq_nil_iff]
                  intro t ht
                  obtain ⟨r, _, hrEq⟩ := List.mem_filterMap.mp ht
                  split_ifs at hrEq
                  simp only [Option.some.injEq] at hrEq
                  subst hrEq
                  simp [cellPred, SortedMemRow.toTuple, hHdNe]
                rw [hHdNil, List.nil_append]
                exact ih hNd.2 hTl
        exact hUnique tables hNdW hpMem
      rw [hRightEq] at hCellPerm
      -- Contiguous block structure of `rs` inside `rows`.
      obtain ⟨start, hEndLe, hGetRs, hFirstAlloc, hLater⟩ :=
        active_addr_filter_contiguous hTab hSmallRows a
      change start + rs.length ≤ activeCount rows at hEndLe
      change ∀ k (hk : k < rs.length), ∃ hsk : start + k < rows.length, rs[k]'hk = rows[start + k]'hsk at hGetRs
      change ∀ hpos : 0 < rs.length, (rs[0]'hpos).isAlloc = 1 at hFirstAlloc
      change ∀ j (hj : j + 1 < rs.length), rs[j + 1].isAlloc = 0 ∧ rs[j + 1].sameAddr = 1 at hLater
      -- Lift field timestamps in `es` / `rs` to `Nat` via `es.find?`.
      let tsNatOf (t : F) : Nat :=
        match es.find? (fun e => decide ((e.curTs : F) = t)) with
        | some e => e.curTs
        | none => 0
      have hEsMem : ∀ e ∈ es, e ∈ events := fun e he => (List.mem_filter.mp he).1
      have hTsNatOf_event : ∀ e ∈ es, tsNatOf (e.curTs : F) = e.curTs := by
        intro e he
        dsimp only [tsNatOf]
        cases hf : es.find? (fun x => decide ((x.curTs : F) = (e.curTs : F))) with
        | none =>
            have := List.find?_eq_none.mp hf e he
            simp at this
        | some e' =>
            have he'Mem : e' ∈ es := List.mem_of_find?_eq_some hf
            have he'Eq : (e'.curTs : F) = (e.curTs : F) := of_decide_eq_true
              (List.find?_some (p := fun x : SortedRamEvent F => decide ((x.curTs : F) = (e.curTs : F))) hf)
            have hb1 : e'.curTs < T_max := hBound e' (hEsMem e' he'Mem)
            have hb2 : e.curTs < T_max := hBound e (hEsMem e he)
            exact OfflineRam.smallCast_inj hSmallTs
              (Nat.lt_of_lt_of_le hb1 (Nat.le_add_right _ _))
              (Nat.lt_of_lt_of_le hb2 (Nat.le_add_right _ _)) he'Eq
      have hTsNatOf_row : ∀ r ∈ rs, (Nat.cast (tsNatOf r.ts) : F) = r.ts ∧ tsNatOf r.ts < T_max := by
        intro r hr
        have hTupMem : r.toTuple w ∈ es.map SortedRamEvent.toTuple :=
          hCellPerm.symm.subset (List.mem_map.mpr ⟨r, hr, rfl⟩)
        obtain ⟨e, he, hEq⟩ := List.mem_map.mp hTupMem
        have hTsEq : (e.curTs : F) = r.ts := by
          have := congrArg (fun x : SortedRamTuple F => x.2.2.1) hEq
          simpa [SortedRamEvent.toTuple, SortedMemRow.toTuple] using this
        rw [← hTsEq, hTsNatOf_event e he]
        exact ⟨rfl, hBound e (hEsMem e he)⟩
      -- Both `es.map toTuple` and `rs.map (toTuple w)` are strictly increasing under `tsNatOf`!
      let tupKey (t : SortedRamTuple F) : Nat := tsNatOf t.2.2.1
      have hEsPw : (es.map SortedRamEvent.toTuple).Pairwise (fun x y => tupKey x < tupKey y) := by
        have hEsSort : es.Pairwise (fun x y => x.curTs < y.curTs) := hSorted.filter _
        rw [List.pairwise_map]
        refine List.Pairwise.imp_of_mem ?_ hEsSort
        intro x y hx hy hlt
        simp only [tupKey, SortedRamEvent.toTuple, hTsNatOf_event x hx, hTsNatOf_event y hy]
        exact hlt
      have hRsPw : (rs.map (SortedMemRow.toTuple w)).Pairwise (fun x y => tupKey x < tupKey y) := by
        rw [List.pairwise_map, List.pairwise_iff_getElem]
        intro i j hi hj hij
        have hStep : ∀ k (hik : i ≤ k) (hkj : k + 1 ≤ j),
            tsNatOf (rs[k]'(by omega)).ts < tsNatOf (rs[k + 1]'(by omega)).ts := by
          intro k hik hkj
          have hSame : (rs[k + 1]'(by omega)).sameAddr = 1 := (hLater k (by omega)).2
          obtain ⟨hsk0, hGetK⟩ := hGetRs k (by omega)
          obtain ⟨hsk1, hGetK1⟩ := hGetRs (k + 1) (by omega)
          have hEndLe' : start + rs.length ≤ activeCount rows := hEndLe
          have hNle : activeCount rows ≤ rows.length := activeCount_le_length rows
          have hIdx1 : start + k + 1 < rows.length := by omega
          have hGetK1' : rs[k + 1]'(by omega) = rows[start + k + 1]'hIdx1 :=
            hGetK1.trans (by congr 1)
          have hDiff := hTsBnd (start + k) hIdx1 (by rw [← hGetK1']; exact hSame)
          have hDiff' : ∃ d : Nat, d < 2 ^ K ∧
              (rs[k + 1]'(by omega)).ts - (rs[k]'(by omega)).ts = ((d + 1 : Nat) : F) := by
            rw [hGetK1', hGetK]; exact hDiff
          obtain ⟨hCastK, hLtK⟩ := hTsNatOf_row _ (List.getElem_mem (by omega : k < rs.length))
          obtain ⟨hCastK1, hLtK1⟩ := hTsNatOf_row _ (List.getElem_mem (by omega : k + 1 < rs.length))
          rw [← hCastK1] at hDiff'
          exact OfflineRam.prevTs_lt_curTs_nat hSmallTs hLtK1 hLtK hCastK.symm hDiff'
        simp only [tupKey, SortedMemRow.toTuple]
        induction j with
        | zero => omega
        | succ m ih =>
            rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hlt
            · exact hStep i le_rfl le_rfl
            · exact Nat.lt_trans (ih (by omega) hlt (fun k hk1 hk2 => hStep k hk1 (by omega)))
                (hStep m (by omega) le_rfl)
      -- Permutation + strict ordering on both sides => EXACT EQUALITY of tuple lists!
      have hTupEq : es.map SortedRamEvent.toTuple = rs.map (SortedMemRow.toTuple w) :=
        perm_eq_of_pairwise_lt hCellPerm hEsPw hRsPw
      have hLenEq : es.length = rs.length := by
        have := congrArg List.length hTupEq
        simpa using this
      have hElemEq : ∀ k (hk : k < es.length),
          es[k].kind = (rs[k]'(hLenEq ▸ hk)).kind ∧
          es[k].val = (rs[k]'(hLenEq ▸ hk)).val ∧
          (es[k].curTs : F) = (rs[k]'(hLenEq ▸ hk)).ts := by
        intro k hk
        have h := congrArg (fun l => l[k]?) hTupEq
        simp only [List.getElem?_map, List.getElem?_eq_getElem hk,
          List.getElem?_eq_getElem (hLenEq ▸ hk), Option.map_some, Option.some.injEq,
          SortedRamEvent.toTuple, SortedMemRow.toTuple, Prod.mk.injEq] at h
        exact ⟨h.2.2.2.1, h.2.2.2.2, h.2.2.1⟩
      have hOhRow : ∀ k (hk : k < rs.length),
          ((rs[k]'hk).isAlloc = 1 ↔ (rs[k]'hk).kind = .alloc) ∧
          ((rs[k]'hk).isRead = 1 ↔ (rs[k]'hk).kind = .read) := by
        intro k hk
        have hMem := List.mem_filter.mp (List.getElem_mem hk)
        have hA1 : (rs[k]'hk).active = 1 := (of_decide_eq_true hMem.2).1
        rcases ((sortedMemTable_onehot hTab hSmall4 _ hMem.1).2.2 hA1).1 with h | h | h
        · simp [h.1, h.2.1, h.2.2.2.2.1, zero_ne_one]
        · simp [h.1, h.2.1, h.2.2.2.2.1, zero_ne_one]
        · simp [h.1, h.2.1, h.2.2.2.2.1, zero_ne_one]
      constructor
      · intro e0 rest hCons
        have h0 : 0 < es.length := by simp [hCons]
        have h0r : 0 < rs.length := hLenEq ▸ h0
        have hEq0 := (hElemEq 0 h0).1
        have hAl0 := hFirstAlloc h0r
        have hk0 := (hOhRow 0 h0r).1.mp hAl0
        have he0 : es[0]'h0 = e0 := by simp [hCons]
        rw [← he0, hEq0, hk0]
      · intro j hj
        have hjr : j + 1 < rs.length := hLenEq ▸ hj
        obtain ⟨hAl0, hSame1⟩ := hLater j hjr
        obtain ⟨hk1, hval1, hts1⟩ := hElemEq (j + 1) hj
        obtain ⟨_, hval0, hts0⟩ := hElemEq j (by omega)
        have hNonAlloc : es[j + 1].kind ≠ .alloc := by
          intro h
          rw [hk1] at h
          have h1 := (hOhRow (j + 1) hjr).1.mpr h
          rw [hAl0] at h1
          exact zero_ne_one h1
        have hReadEq : es[j + 1].kind = .read → es[j + 1].val = (es[j]'(by omega)).val := by
          intro hRd
          rw [hk1] at hRd
          have hIsR : (rs[j + 1]'hjr).isRead = 1 := (hOhRow (j + 1) hjr).2.mpr hRd
          obtain ⟨_, hGet0⟩ := hGetRs j (by omega)
          obtain ⟨_, hGet1⟩ := hGetRs (j + 1) hjr
          have hEndLe' : start + rs.length ≤ activeCount rows := hEndLe
          have hNle : activeCount rows ≤ rows.length := activeCount_le_length rows
          have hIdx1 : start + j + 1 < rows.length := by omega
          have hGet1' : rs[j + 1]'hjr = rows[start + j + 1]'hIdx1 :=
            hGet1.trans (by congr 1)
          have hCont := sortedMemTable_read_continuity hTab (i := start + j) hIdx1
            (by rw [← hGet1']; exact hIsR)
          rw [hval1, hval0, hGet1', hGet0]
          exact hCont
        have hDiff : ∃ d : Nat, d < 2 ^ K ∧
            (es[j + 1].curTs : F) - ((es[j]'(by omega)).curTs : F) = ((d + 1 : Nat) : F) := by
          obtain ⟨_, hGet0⟩ := hGetRs j (by omega)
          obtain ⟨_, hGet1⟩ := hGetRs (j + 1) hjr
          have hEndLe' : start + rs.length ≤ activeCount rows := hEndLe
          have hNle : activeCount rows ≤ rows.length := activeCount_le_length rows
          have hIdx1 : start + j + 1 < rows.length := by omega
          have hGet1' : rs[j + 1]'hjr = rows[start + j + 1]'hIdx1 :=
            hGet1.trans (by congr 1)
          have hD := hTsBnd (start + j) hIdx1 (by rw [← hGet1']; exact hSame1)
          rw [hts1, hts0, hGet1', hGet0]
          exact hD
        exact ⟨hNonAlloc, hReadEq, hDiff⟩

/-- Helper: filtering `annotateSortedToOfflineAux` commutes with cell `(w, a)` and
populates exact `prevTs` and `oldVal` from the immediately preceding event. -/
private theorem filter_annotateSortedToOfflineAux_chain {F : Type} [NatCast F] [Zero F]
    [DecidableEq F] (w : Nat) (a : F)
    (lastMap : (Nat × F) → Option (Nat × List F)) (events : List (SortedRamEvent F)) :
    let off := annotateSortedToOfflineAux lastMap events
    let oes := off.filter (fun e => decide (e.width = w ∧ e.addr = a))
    let es := events.filter (fun e => decide (e.width = w ∧ e.addr = a))
    oes.length = es.length ∧
    (∀ k (hk : k < oes.length) (hke : k < es.length),
      oes[k].width = (es[k]'hke).width ∧
      oes[k].addr = (es[k]'hke).addr ∧
      oes[k].kind = (es[k]'hke).kind ∧
      oes[k].curTs = (es[k]'hke).curTs ∧
      oes[k].newVal = (es[k]'hke).val) ∧
    (∀ e0 rest, oes = e0 :: rest → e0.kind ≠ .alloc →
      ∀ pts pval, lastMap (w, a) = some (pts, pval) →
        e0.prevTs = (pts : F) ∧ e0.oldVal = pval) ∧
    (∀ j (hj : j + 1 < oes.length), oes[j + 1].kind ≠ .alloc →
      oes[j + 1].prevTs = ((oes[j]'(by omega)).curTs : F) ∧
      oes[j + 1].oldVal = (oes[j]'(by omega)).newVal) := by
  induction events generalizing lastMap with
  | nil =>
      simp [annotateSortedToOfflineAux]
  | cons e rest ih =>
      let prevTs : F :=
        match e.kind, lastMap (e.width, e.addr) with
        | .alloc, _ => 0
        | _, some (pts, _) => (pts : F)
        | _, none => 0
      let oldVal : List F :=
        match e.kind, lastMap (e.width, e.addr) with
        | .alloc, _ => []
        | _, some (_, pval) => pval
        | _, none => []
      let ev : OfflineRam.RamEvent F :=
        { width := e.width, addr := e.addr, kind := e.kind,
          prevTs := prevTs, curTs := e.curTs, oldVal := oldVal, newVal := e.val }
      let lastMap' := Function.update lastMap (e.width, e.addr) (some (e.curTs, e.val))
      have hRest := ih lastMap'
      have hDef : annotateSortedToOfflineAux lastMap (e :: rest) =
          ev :: annotateSortedToOfflineAux lastMap' rest := by
        simp only [annotateSortedToOfflineAux, ev, prevTs, oldVal, lastMap']
        cases e.kind <;> cases lastMap (e.width, e.addr) <;> rfl
      dsimp only
      simp only [hDef]
      by_cases hWA : e.width = w ∧ e.addr = a
      · rcases hWA with ⟨hw, ha⟩
        have hFiltO : (ev :: annotateSortedToOfflineAux lastMap' rest).filter
            (fun x => decide (x.width = w ∧ x.addr = a)) =
            ev :: (annotateSortedToOfflineAux lastMap' rest).filter
              (fun x => decide (x.width = w ∧ x.addr = a)) := by
          simp [ev, hw, ha]
        have hFiltE : (e :: rest).filter (fun x => decide (x.width = w ∧ x.addr = a)) =
            e :: rest.filter (fun x => decide (x.width = w ∧ x.addr = a)) := by
          simp [hw, ha]
        simp only [hFiltO, hFiltE]
        refine ⟨by simp only [List.length_cons, hRest.1], ?_, ?_, ?_⟩
        · intro k hk hke
          cases k with
          | zero => simp [ev]
          | succ k' =>
              have hk' : k' < ((annotateSortedToOfflineAux lastMap' rest).filter
                  (fun x => decide (x.width = w ∧ x.addr = a))).length := by
                simp only [List.length_cons] at hk; omega
              have hke' : k' < (rest.filter (fun x => decide (x.width = w ∧ x.addr = a))).length := by
                simp only [List.length_cons] at hke; omega
              simpa using hRest.2.1 k' hk' hke'
        · intro e0 rs hCons hne pts pval hMap
          simp only [List.cons.injEq] at hCons
          rcases hCons with ⟨rfl, rfl⟩
          simp only [ev, prevTs, oldVal, hw, ha, hMap] at hne ⊢
          cases hkd : e.kind with
          | alloc => exact absurd hkd hne
          | read => simp
          | write => simp
        · intro j hj hne
          cases j with
          | zero =>
              have hPos : 0 < ((annotateSortedToOfflineAux lastMap' rest).filter
                  (fun x => decide (x.width = w ∧ x.addr = a))).length := by
                simp only [List.length_cons] at hj; omega
              simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hne ⊢
              obtain ⟨e1, rs1, hTail⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hPos)
              have hMap' : lastMap' (w, a) = some (e.curTs, e.val) := by
                simp [lastMap', hw, ha]
              have hGet0 : ((annotateSortedToOfflineAux lastMap' rest).filter
                  (fun x => decide (x.width = w ∧ x.addr = a)))[0]'hPos = e1 := by
                have := congrArg (fun l => l[0]?) hTail
                simp only [List.getElem?_eq_getElem hPos, List.getElem?_cons_zero,
                  Option.some.injEq] at this
                exact this
              have hne1 : e1.kind ≠ .alloc := by rw [← hGet0]; exact hne
              have hRes := hRest.2.2.1 e1 rs1 hTail hne1 e.curTs e.val hMap'
              rw [hGet0]
              exact hRes
          | succ j' =>
              have hj' : j' + 1 < ((annotateSortedToOfflineAux lastMap' rest).filter
                  (fun x => decide (x.width = w ∧ x.addr = a))).length := by
                simp only [List.length_cons] at hj; omega
              exact hRest.2.2.2 j' hj' (by simpa using hne)
      · have hFiltO : (ev :: annotateSortedToOfflineAux lastMap' rest).filter
            (fun x => decide (x.width = w ∧ x.addr = a)) =
            (annotateSortedToOfflineAux lastMap' rest).filter
              (fun x => decide (x.width = w ∧ x.addr = a)) := by
          simp [ev, hWA]
        have hFiltE : (e :: rest).filter (fun x => decide (x.width = w ∧ x.addr = a)) =
            rest.filter (fun x => decide (x.width = w ∧ x.addr = a)) := by
          simp [hWA]
        have hMapSame : lastMap' (w, a) = lastMap (w, a) := by
          have hne : (w, a) ≠ (e.width, e.addr) := fun h =>
            hWA ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩
          simp [lastMap', hne]
        simp only [hFiltO, hFiltE]
        refine ⟨hRest.1, hRest.2.1, ?_, hRest.2.2.2⟩
        intro e0 rs hCons hne pts pval hMap
        exact hRest.2.2.1 e0 rs hCons hne pts pval (hMapSame.trans hMap)

/-- **Parametric Sorted RAM Soundness & Exact Spice Witness Synthesis (`sorted_ram_replay_sound`):**
Given chronological `events : List (SortedRamEvent F)` (strictly increasing `curTs < T_max`,
`val.length = width`), width-distinct `<MEM_TRACE:w>` tables satisfying `ValidSortedMemTable`
and `SortedMemTsBound K`, field-valued or integer `RAM` bus balance, and `SmallCast` bounds:
1. Every `(width, addr)` has at most one `.alloc` in `events`.
2. Direct sequential replay succeeds:
   `sortedReplay (fun _ => none) events = some (sortedExpectedState events)`.
3. Exact Spice witness synthesis: `offEvs := annotateSortedToOffline events`,
   `allocs := OfflineRam.buildAllocs offEvs`, `finals := OfflineRam.buildFinals offEvs`
   preserve `events`, satisfy `OfflineRam.replay (fun _ => none) offEvs = some (sortedExpectedState events)`,
   `OfflineRam.AllocTableValid allocs`, `OfflineRam.allocBalance offEvs allocs`,
   `OfflineRam.ramBalance offEvs finals`, `∀ e ∈ offEvs, e.kind = .read → e.newVal = e.oldVal`,
   and `∀ e ∈ offEvs, OfflineRam.TsRangeBound F K e`! -/
theorem sorted_ram_replay_sound {F : Type} [Field F] [DecidableEq F]
    {T_max K : Nat}
    {events : List (SortedRamEvent F)} {tables : List (Nat × List (SortedMemRow F))}
    (hSorted : events.Pairwise (fun a b => a.curTs < b.curTs))
    (hBound : ∀ e ∈ events, e.curTs < T_max)
    (hWidth : ∀ e ∈ events, e.val.length = e.width)
    (hNdW : (tables.map Prod.fst).Nodup)
    (hTabs : ∀ p ∈ tables, ValidSortedMemTable p.1 p.2 ∧ SortedMemTsBound K p.2)
    (hFieldBal : sortedRamFieldLedger events tables = 0)
    (hSmall : OfflineRam.SmallCast F
      (max (T_max + 2 ^ K) ((tables.map fun p => p.2.length).sum + 4)))
    (hSmallBal : OfflineRam.SmallCast F (events.length + (tables.map fun p => p.2.length).sum + 1)) :
    let offEvs := annotateSortedToOffline events
    let allocs := OfflineRam.buildAllocs offEvs
    let finals := OfflineRam.buildFinals offEvs
    (∀ i j (hi : i < events.length) (hj : j < events.length),
      events[i].kind = .alloc → events[j].kind = .alloc →
      events[i].width = events[j].width → events[i].addr = events[j].addr → i = j) ∧
    sortedReplay (fun _ => none) events = some (sortedExpectedState events) ∧
    offEvs.map (fun e => (⟨e.width, e.addr, e.curTs, e.kind, e.newVal⟩ : SortedRamEvent F)) = events ∧
    (∀ e ∈ offEvs, e.kind = .read → e.newVal = e.oldVal) ∧
    OfflineRam.replay (fun _ => none) offEvs = some (sortedExpectedState events) ∧
    OfflineRam.AllocTableValid allocs ∧
    OfflineRam.allocBalance offEvs allocs ∧
    OfflineRam.ramBalance offEvs finals ∧
    (∀ e ∈ offEvs, OfflineRam.TsRangeBound F K e) := by
  have hBal : sortedRamBalance events tables :=
    sortedRamBalance_of_field_ledger hSmallBal (by omega) (by omega) hFieldBal
  have hTabsSmall : ∀ p ∈ tables, ValidSortedMemTable p.1 p.2 ∧
      OfflineRam.SmallCast F (max 4 (p.2.length + 1)) := by
    intro p hp
    have hle : p.2.length ≤ (tables.map fun q => q.2.length).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)
    exact ⟨(hTabs p hp).1, OfflineRam.smallCast_mono hSmall (le_trans (by omega) (le_max_right _ _))⟩
  have hUnique : ∀ i j (hi : i < events.length) (hj : j < events.length),
      events[i].kind = .alloc → events[j].kind = .alloc →
      events[i].width = events[j].width → events[i].addr = events[j].addr → i = j :=
    fun _ _ hi hj hki hkj hw ha =>
      sorted_alloc_unique_per_addr hNdW hTabsSmall hBal hi hj hki hkj hw ha
  have hChain := sorted_ram_chain hSorted hBound hNdW hTabs hBal hSmall
  -- Direct sequential `sortedReplay` proof by prefix induction.
  have hSortedReplay : sortedReplay (fun _ => none) events = some (sortedExpectedState events) := by
    have hAux : ∀ pref suff, events = pref ++ suff →
        sortedReplay (sortedExpectedState pref) suff = some (sortedExpectedState (pref ++ suff)) := by
      intro pref suff
      induction suff generalizing pref with
      | nil => intro _; simp [sortedReplay]
      | cons e rest ih =>
          intro hEq
          have heMem : e ∈ events := by rw [hEq]; simp
          have hCh := hChain e.width e.addr
          let p : SortedRamEvent F → Bool := fun x => decide (x.width = e.width ∧ x.addr = e.addr)
          have hEs : events.filter p = pref.filter p ++ e :: rest.filter p := by
            rw [hEq, List.filter_append, List.filter_cons]; simp [p]
          have hStep : sortedReplayStep (sortedExpectedState pref) e =
              some (sortedExpectedState (pref ++ [e])) := by
            cases hPref : pref.filter p with
            | nil =>
                have hEs' : events.filter p = e :: rest.filter p := by rw [hEs, hPref]; rfl
                have hKind : e.kind = .alloc := hCh.1 e (rest.filter p) hEs'
                have hNone : sortedExpectedState pref (e.width, e.addr) = none := by
                  unfold sortedExpectedState
                  change ((pref.filter p).getLast?).map (·.val) = none
                  rw [hPref]; rfl
                rw [sortedExpectedState_append_singleton]
                simp [sortedReplayStep, hKind, hNone, hWidth e heMem]
            | cons x xs =>
                let j := xs.length
                have hj : j + 1 < (events.filter p).length := by
                  rw [hEs, hPref, List.length_append, List.length_cons]
                  simp only [List.length_cons, j]; omega
                have hLink := hCh.2 j hj
                have hEj1 : (events.filter p)[j + 1]'hj = e := by
                  simp only [hEs, hPref]
                  rw [List.getElem_append_right (by simp [j])]; simp [j]
                have hEj : (events.filter p)[j]'(by omega) =
                    (x :: xs).getLast (List.cons_ne_nil x xs) := by
                  have hjlt : j < (x :: xs).length := by simp [j]
                  simp only [hEs, hPref]
                  rw [List.getElem_append_left hjlt, List.getLast_eq_getElem]; simp [j]
                rw [hEj1, hEj] at hLink
                have hPrevVal : sortedExpectedState pref (e.width, e.addr) =
                    some ((x :: xs).getLast (List.cons_ne_nil x xs)).val := by
                  unfold sortedExpectedState
                  change ((pref.filter p).getLast?).map (·.val) = _
                  rw [hPref, List.getLast?_eq_some_getLast (List.cons_ne_nil x xs)]
                  rfl
                cases hKind : e.kind with
                | alloc => exact absurd hKind hLink.1
                | read =>
                    have hValEq : e.val = ((x :: xs).getLast (List.cons_ne_nil x xs)).val :=
                      hLink.2.1 hKind
                    have hUpd : Function.update (sortedExpectedState pref) (e.width, e.addr)
                        (some e.val) = sortedExpectedState pref := by
                      funext k
                      by_cases hk : k = (e.width, e.addr)
                      · subst hk; simp [Function.update, hPrevVal, hValEq]
                      · simp [Function.update, hk]
                    rw [sortedExpectedState_append_singleton, hUpd]
                    simp [sortedReplayStep, hKind, hPrevVal, hValEq]
                | write =>
                    rw [sortedExpectedState_append_singleton]
                    simp [sortedReplayStep, hKind, hPrevVal, hWidth e heMem]
          simp only [sortedReplay, hStep]
          simpa [List.append_assoc] using ih (pref ++ [e]) (by simpa [List.append_assoc] using hEq)
    simpa [sortedExpectedState_nil] using hAux [] events rfl
  -- Spice witness properties on `offEvs := annotateSortedToOffline events`.
  set offEvs := annotateSortedToOffline events
  have hMapCore : offEvs.map (fun e => (⟨e.width, e.addr, e.curTs, e.kind, e.newVal⟩ :
      SortedRamEvent F)) = events := annotateSortedToOffline_map_core events
  have hOffChain : ∀ w a,
      let oes := offEvs.filter (fun e => decide (e.width = w ∧ e.addr = a))
      (∀ e0 rest, oes = e0 :: rest → e0.kind = .alloc) ∧
      (∀ j (hj : j + 1 < oes.length),
        oes[j + 1].kind ≠ .alloc ∧
        oes[j + 1].prevTs = ((oes[j]'(by omega)).curTs : F) ∧
        oes[j + 1].oldVal = (oes[j]'(by omega)).newVal ∧
        (oes[j + 1].kind = .read → oes[j + 1].newVal = oes[j + 1].oldVal) ∧
        ∃ d : Nat, d < 2 ^ K ∧
          (oes[j + 1].curTs : F) - oes[j + 1].prevTs = ((d + 1 : Nat) : F)) := by
    intro w a
    dsimp only
    set oes := offEvs.filter (fun e => decide (e.width = w ∧ e.addr = a))
    set es := events.filter (fun e => decide (e.width = w ∧ e.addr = a))
    have hChainAux := filter_annotateSortedToOfflineAux_chain w a (fun _ => none) events
    have hLen : oes.length = es.length := hChainAux.1
    have hElem : ∀ k (hk : k < oes.length) (hke : k < es.length),
        oes[k].width = (es[k]'hke).width ∧ oes[k].addr = (es[k]'hke).addr ∧
        oes[k].kind = (es[k]'hke).kind ∧ oes[k].curTs = (es[k]'hke).curTs ∧
        oes[k].newVal = (es[k]'hke).val := hChainAux.2.1
    have hPrev : ∀ j (hj : j + 1 < oes.length), oes[j + 1].kind ≠ .alloc →
        oes[j + 1].prevTs = ((oes[j]'(by omega)).curTs : F) ∧
        oes[j + 1].oldVal = (oes[j]'(by omega)).newVal := hChainAux.2.2.2
    obtain ⟨hChHead, hChStep⟩ := hChain w a
    refine ⟨?_, ?_⟩
    · intro e0 rest hCons
      have h0 : 0 < oes.length := by
        have hL := congrArg List.length hCons
        change oes.length = (e0 :: rest).length at hL
        simp only [List.length_cons] at hL; omega
      have h0e : 0 < es.length := hLen ▸ h0
      cases hEs : es with
      | nil => simp [hEs] at h0e
      | cons s0 srest =>
          have hK : (oes[0]'h0).kind = (es[0]'h0e).kind := (hElem 0 h0 h0e).2.2.1
          have he0 : oes[0]'h0 = e0 := by
            have hG := congrArg (fun l => l[0]?) hCons
            change oes[0]? = (e0 :: rest)[0]? at hG
            simp only [List.getElem?_eq_getElem h0, List.getElem?_cons_zero, Option.some.injEq] at hG
            exact hG
          have hs0 : es[0]'h0e = s0 := by
            have hG := congrArg (fun l => l[0]?) hEs
            simp only [List.getElem?_eq_getElem h0e, List.getElem?_cons_zero, Option.some.injEq] at hG
            exact hG
          rw [← he0, hK, hs0]
          exact hChHead s0 srest hEs
    · intro j hj
      have hje : j + 1 < es.length := hLen ▸ hj
      have hK1 : (oes[j + 1]'hj).kind = (es[j + 1]'hje).kind := (hElem (j + 1) hj hje).2.2.1
      have hTs1 : (oes[j + 1]'hj).curTs = (es[j + 1]'hje).curTs := (hElem (j + 1) hj hje).2.2.2.1
      have hVal1 : (oes[j + 1]'hj).newVal = (es[j + 1]'hje).val := (hElem (j + 1) hj hje).2.2.2.2
      have hTs0 : (oes[j]'(by omega)).curTs = (es[j]'(by omega)).curTs :=
        (hElem j (by omega) (by omega)).2.2.2.1
      have hVal0 : (oes[j]'(by omega)).newVal = (es[j]'(by omega)).val :=
        (hElem j (by omega) (by omega)).2.2.2.2
      obtain ⟨hNe, hRd, hDiff⟩ := hChStep j hje
      have hNeO : (oes[j + 1]'hj).kind ≠ .alloc := by rw [hK1]; exact hNe
      obtain ⟨hPrevTs, hOldVal⟩ := hPrev j hj hNeO
      refine ⟨hNeO, hPrevTs, hOldVal, ?_, ?_⟩
      · intro hRdO
        change (oes[j + 1]'hj).kind = .read at hRdO
        rw [hK1] at hRdO
        change (oes[j + 1]'hj).newVal = (oes[j + 1]'hj).oldVal
        rw [hOldVal, hVal1, hVal0]
        exact hRd hRdO
      · change ∃ d : Nat, d < 2 ^ K ∧
          ((oes[j + 1]'hj).curTs : F) - (oes[j + 1]'hj).prevTs = ((d + 1 : Nat) : F)
        rw [hPrevTs, hTs1, hTs0]
        exact hDiff
  have hOffRead : ∀ e ∈ offEvs, e.kind = .read → e.newVal = e.oldVal := by
    intro e he hRd
    let oes := offEvs.filter (fun x => decide (x.width = e.width ∧ x.addr = e.addr))
    have hIn : e ∈ oes := List.mem_filter.mpr ⟨he, by simp⟩
    obtain ⟨idx, hidx, hEqE⟩ := List.getElem_of_mem hIn
    cases idx with
    | zero =>
        cases hOes : oes with
        | nil => simp [hOes] at hidx
        | cons e0 rest =>
            have hAl := (hOffChain e.width e.addr).1 e0 rest hOes
            have h0 : oes[0]'hidx = e0 := by simp [hOes]
            have heEq : e = e0 := hEqE.symm.trans h0
            rw [heEq, hAl] at hRd; cases hRd
    | succ j =>
        rw [← hEqE] at hRd ⊢
        exact ((hOffChain e.width e.addr).2 j hidx).2.2.2.1 hRd
  have hOffRange : ∀ e ∈ offEvs, OfflineRam.TsRangeBound F K e := by
    intro e he hNe
    let oes := offEvs.filter (fun x => decide (x.width = e.width ∧ x.addr = e.addr))
    have hIn : e ∈ oes := List.mem_filter.mpr ⟨he, by simp⟩
    obtain ⟨idx, hidx, hEqE⟩ := List.getElem_of_mem hIn
    cases idx with
    | zero =>
        cases hOes : oes with
        | nil => simp [hOes] at hidx
        | cons e0 rest =>
            have hAl := (hOffChain e.width e.addr).1 e0 rest hOes
            have h0 : oes[0]'hidx = e0 := by simp [hOes]
            have heEq : e = e0 := hEqE.symm.trans h0
            exact absurd (heEq ▸ hAl) hNe
    | succ j =>
        rw [← hEqE]
        exact ((hOffChain e.width e.addr).2 j hidx).2.2.2.2
  have hOffWidth : ∀ e ∈ offEvs, e.newVal.length = e.width := by
    intro e he
    have hm : (⟨e.width, e.addr, e.curTs, e.kind, e.newVal⟩ : SortedRamEvent F) ∈ events := by
      rw [← hMapCore]; exact List.mem_map.mpr ⟨e, he, rfl⟩
    exact hWidth _ hm
  have hOffExpectedEq : OfflineRam.expectedState offEvs = sortedExpectedState events := by
    funext ⟨w, a⟩
    unfold OfflineRam.expectedState sortedExpectedState
    let oes := offEvs.filter (fun e => decide (e.width = w ∧ e.addr = a))
    let es := events.filter (fun e => decide (e.width = w ∧ e.addr = a))
    have hChainAux := filter_annotateSortedToOfflineAux_chain w a (fun _ => none) events
    have hLen : oes.length = es.length := hChainAux.1
    change (oes.getLast?).map (·.newVal) = (es.getLast?).map (·.val)
    by_cases h0 : oes.length = 0
    · have hNilO : oes = [] := List.eq_nil_of_length_eq_zero h0
      have hNilE : es = [] := List.eq_nil_of_length_eq_zero (hLen.symm.trans h0)
      simp [hNilO, hNilE]
    · have hPos : 0 < oes.length := Nat.pos_of_ne_zero h0
      have hPosE : 0 < es.length := hLen ▸ hPos
      have hNeO : oes ≠ [] := List.ne_nil_of_length_pos hPos
      have hNeE : es ≠ [] := List.ne_nil_of_length_pos hPosE
      rw [List.getLast?_eq_some_getLast hNeO, List.getLast?_eq_some_getLast hNeE]
      simp only [Option.map_some, Option.some.injEq, List.getLast_eq_getElem]
      have hIdxO : oes.length - 1 < oes.length := Nat.sub_lt hPos Nat.one_pos
      have hIdxE : oes.length - 1 < es.length := hLen ▸ hIdxO
      have hLast : (oes[oes.length - 1]'hIdxO).newVal =
          (es[oes.length - 1]'hIdxE).val := (hChainAux.2.1 (oes.length - 1) hIdxO hIdxE).2.2.2.2
      have hEsGet : (es[oes.length - 1]'hIdxE).val = (es[es.length - 1]'(Nat.sub_lt hPosE Nat.one_pos)).val := by
        have hSub : oes.length - 1 = es.length - 1 := congrArg (· - 1) hLen
        simp only [hSub]
      exact hLast.trans hEsGet
  -- Replay `offEvs` directly from `hOffChain`!
  have hOffReplay : OfflineRam.replay (fun _ => none) offEvs = some (sortedExpectedState events) := by
    rw [← hOffExpectedEq]
    have hAux : ∀ pref suff, offEvs = pref ++ suff →
        OfflineRam.replay (OfflineRam.expectedState pref) suff =
          some (OfflineRam.expectedState (pref ++ suff)) := by
      intro pref suff
      induction suff generalizing pref with
      | nil => intro _; simp [OfflineRam.replay]
      | cons e rest ih =>
          intro hEq
          have heMem : e ∈ offEvs := by rw [hEq]; simp
          have hCh := hOffChain e.width e.addr
          let p : OfflineRam.RamEvent F → Bool :=
            fun x => decide (x.width = e.width ∧ x.addr = e.addr)
          have hEs : offEvs.filter p = pref.filter p ++ e :: rest.filter p := by
            rw [hEq, List.filter_append, List.filter_cons]; simp [p]
          have hStep : OfflineRam.replayStep (OfflineRam.expectedState pref) e =
              some (OfflineRam.expectedState (pref ++ [e])) := by
            cases hPref : pref.filter p with
            | nil =>
                have hEs' : offEvs.filter p = e :: rest.filter p := by rw [hEs, hPref]; rfl
                have hKind : e.kind = .alloc := hCh.1 e (rest.filter p) hEs'
                have hNone : OfflineRam.expectedState pref (e.width, e.addr) = none := by
                  unfold OfflineRam.expectedState
                  change ((pref.filter p).getLast?).map (·.newVal) = none
                  rw [hPref]; rfl
                rw [OfflineRam.expectedState_append_singleton]
                simp [OfflineRam.replayStep, hKind, hNone, hOffWidth e heMem]
            | cons x xs =>
                let j := xs.length
                have hj : j + 1 < (offEvs.filter p).length := by
                  rw [hEs, hPref, List.length_append, List.length_cons]
                  simp only [List.length_cons, j]; omega
                have hLink := hCh.2 j hj
                have hEj1 : (offEvs.filter p)[j + 1]'hj = e := by
                  simp only [hEs, hPref]
                  rw [List.getElem_append_right (by simp [j])]; simp [j]
                have hEj : (offEvs.filter p)[j]'(by omega) =
                    (x :: xs).getLast (List.cons_ne_nil x xs) := by
                  have hjlt : j < (x :: xs).length := by simp [j]
                  simp only [hEs, hPref]
                  rw [List.getElem_append_left hjlt, List.getLast_eq_getElem]; simp [j]
                rw [hEj1, hEj] at hLink
                have hPrevVal : OfflineRam.expectedState pref (e.width, e.addr) = some e.oldVal := by
                  unfold OfflineRam.expectedState
                  change ((pref.filter p).getLast?).map (·.newVal) = some e.oldVal
                  rw [hPref, List.getLast?_eq_some_getLast (List.cons_ne_nil x xs)]
                  exact congrArg some hLink.2.2.1.symm
                cases hKind : e.kind with
                | alloc => exact absurd hKind hLink.1
                | read =>
                    have hValEq : e.newVal = e.oldVal := hLink.2.2.2.1 hKind
                    have hUpd : Function.update (OfflineRam.expectedState pref)
                        (e.width, e.addr) (some e.newVal) = OfflineRam.expectedState pref := by
                      funext k
                      by_cases hk : k = (e.width, e.addr)
                      · subst hk; simp [Function.update, hPrevVal, hValEq]
                      · simp [Function.update, hk]
                    rw [OfflineRam.expectedState_append_singleton, hUpd]
                    simp [OfflineRam.replayStep, hKind, hPrevVal, hValEq]
                | write =>
                    rw [OfflineRam.expectedState_append_singleton]
                    simp [OfflineRam.replayStep, hKind, hPrevVal, hOffWidth e heMem]
          simp only [OfflineRam.replay, hStep]
          simpa [List.append_assoc] using ih (pref ++ [e]) (by simpa [List.append_assoc] using hEq)
    simpa [OfflineRam.expectedState_nil] using hAux [] offEvs rfl
  have hPrevCons : OfflineRam.PrevTsConsistent offEvs :=
    fun w a j hj => ((hOffChain w a).2 j hj).2.1
  exact ⟨hUnique, hSortedReplay, hMapCore, hOffRead, hOffReplay,
    OfflineRam.allocTableValid_buildAllocs hOffReplay,
    OfflineRam.allocBalance_buildAllocs offEvs,
    OfflineRam.ramBalance_buildFinals hOffReplay hPrevCons,
    hOffRange⟩

/-- **Goldilocks Sorted RAM Soundness (`goldilocks_sorted_ram_replay_sound`):**
Concrete specialization at `F := Aiur.Library.U32.Goldilocks.F`, `K = 32`, `T_max = 2 ^ 32`,
taking 16-bit limb membership `SortedMemLimbsInRange16` on each `<MEM_TRACE:w>` table and
discharging all `SmallCast` characteristic bounds automatically! -/
theorem goldilocks_sorted_ram_replay_sound
    {events : List (SortedRamEvent Aiur.Library.U32.Goldilocks.F)}
    {tables : List (Nat × List (SortedMemRow Aiur.Library.U32.Goldilocks.F))}
    (hSorted : events.Pairwise (fun a b => a.curTs < b.curTs))
    (hBound : ∀ e ∈ events, e.curTs < 2 ^ 32)
    (hWidth : ∀ e ∈ events, e.val.length = e.width)
    (hNdW : (tables.map Prod.fst).Nodup)
    (hTabs : ∀ p ∈ tables, ValidSortedMemTable p.1 p.2 ∧ SortedMemLimbsInRange16 p.2)
    (hRowsBound : (tables.map fun p => p.2.length).sum ≤ 2 ^ 39)
    (hEvBound : events.length ≤ 2 ^ 39)
    (hFieldBal : sortedRamFieldLedger events tables = 0) :
    let offEvs := annotateSortedToOffline events
    let allocs := OfflineRam.buildAllocs offEvs
    let finals := OfflineRam.buildFinals offEvs
    (∀ i j (hi : i < events.length) (hj : j < events.length),
      events[i].kind = .alloc → events[j].kind = .alloc →
      events[i].width = events[j].width → events[i].addr = events[j].addr → i = j) ∧
    sortedReplay (fun _ => none) events = some (sortedExpectedState events) ∧
    offEvs.map (fun e => (⟨e.width, e.addr, e.curTs, e.kind, e.newVal⟩ :
      SortedRamEvent Aiur.Library.U32.Goldilocks.F)) = events ∧
    (∀ e ∈ offEvs, e.kind = .read → e.newVal = e.oldVal) ∧
    OfflineRam.replay (fun _ => none) offEvs = some (sortedExpectedState events) ∧
    OfflineRam.AllocTableValid allocs ∧
    OfflineRam.allocBalance offEvs allocs ∧
    OfflineRam.ramBalance offEvs finals ∧
    (∀ e ∈ offEvs, OfflineRam.TsRangeBound Aiur.Library.U32.Goldilocks.F 32 e) := by
  have hMod : Aiur.Library.U32.Goldilocks.modulus = 2 ^ 64 - 2 ^ 32 + 1 := rfl
  have hSmall : OfflineRam.SmallCast Aiur.Library.U32.Goldilocks.F
      (max (2 ^ 32 + 2 ^ 32) ((tables.map fun p => p.2.length).sum + 4)) :=
    OfflineRam.smallCast_zmod Aiur.Library.U32.Goldilocks.modulus (by omega)
  have hSmallBal : OfflineRam.SmallCast Aiur.Library.U32.Goldilocks.F
      (events.length + (tables.map fun p => p.2.length).sum + 1) :=
    OfflineRam.smallCast_zmod Aiur.Library.U32.Goldilocks.modulus (by omega)
  exact sorted_ram_replay_sound (T_max := 2 ^ 32) (K := 32)
    hSorted hBound hWidth hNdW
    (fun p hp => ⟨(hTabs p hp).1, sortedMemTsBound_32_of_limbs (hTabs p hp).1 (hTabs p hp).2⟩)
    hFieldBal hSmall hSmallBal

/-! ### 1.6 Constructive Completeness (`sorted_ram_replay_complete`) -/

/-- Build the `<MEM_TRACE:w>` rows for a single non-empty address block whose first event
is `.alloc` and whose subsequent events are `.read` or `.write` in strictly increasing
`curTs` order. -/
def buildBlockTailRows {F : Type} [NatCast F] [Zero F] [One F]
    (prevTs : Nat) : List (SortedRamEvent F) → List (SortedMemRow F)
  | [] => []
  | e :: rest =>
      let d := e.curTs - prevTs - 1
      let r : SortedMemRow F :=
        { active := 1
          addr := e.addr
          ts := (e.curTs : F)
          isRead := if e.kind = .read then 1 else 0
          isWrite := if e.kind = .write then 1 else 0
          d0 := ((d % 65536 : Nat) : F)
          d1 := ((d / 65536 : Nat) : F)
          val := e.val }
      r :: buildBlockTailRows e.curTs rest

/-- Build the `<MEM_TRACE:w>` rows for one address block `block` (chronologically sorted). -/
def buildBlockRows {F : Type} [NatCast F] [Zero F] [One F] :
    List (SortedRamEvent F) → List (SortedMemRow F)
  | [] => []
  | e0 :: rest =>
      let r0 : SortedMemRow F :=
        { active := 1
          addr := e0.addr
          ts := (e0.curTs : F)
          isRead := 0
          isWrite := 0
          d0 := 0
          d1 := 0
          val := e0.val }
      r0 :: buildBlockTailRows e0.curTs rest

/-- Construct the sorted `<MEM_TRACE:w>` table by bucket-sorting `events` across contiguous
zero-based addresses `0 .. M - 1` (preserving chronological `curTs` order within each
address block), plus `padCount` trailing all-zero inactive rows. -/
def buildSortedMemTable {F : Type} [NatCast F] [Zero F] [One F] [DecidableEq F]
    (w M : Nat) (events : List (SortedRamEvent F)) (padCount : Nat := 0) :
    List (SortedMemRow F) :=
  ((List.range M).flatMap fun (a : Nat) =>
    buildBlockRows (events.filter fun e => decide (e.width = w ∧ e.addr = (a : F)))) ++
  List.replicate padCount (SortedMemRow.padding w)

/-- Extract all 16-bit limb values `(d0, d1)` pushed to `<RANGE16>` by `sameAddr = 1` rows
of a `<MEM_TRACE:w>` table. -/
def extractSortedMemRange16Pushes {F : Type} [Add F] [One F] [DecidableEq F]
    (rows : List (SortedMemRow F)) : List F :=
  rows.flatMap fun r => if r.sameAddr = 1 then [r.d0, r.d1] else []

/-- Helper: successful `sortedReplay` from `sortedExpectedState pref` characterizes every step
and propagates `val.length = width` across `.alloc`, `.read`, and `.write`. -/
private theorem sortedReplay_from_expectedState_aux {F : Type} [DecidableEq F]
    (pref suff : List (SortedRamEvent F)) {finalState : OfflineRam.RamMap F}
    (hPrefW : ∀ x ∈ pref, x.val.length = x.width)
    (hReplay : sortedReplay (sortedExpectedState pref) suff = some finalState) :
    finalState = sortedExpectedState (pref ++ suff) ∧
    (∀ pre e post, suff = pre ++ e :: post →
      e.val.length = e.width ∧
      let p : SortedRamEvent F → Bool := fun x => decide (x.width = e.width ∧ x.addr = e.addr)
      match (pref ++ pre).filter p with
      | [] => e.kind = .alloc
      | x :: xs =>
          e.kind ≠ .alloc ∧
          (e.kind = .read → e.val = ((x :: xs).getLast (List.cons_ne_nil x xs)).val)) := by
  induction suff generalizing pref with
  | nil =>
      simp only [sortedReplay, Option.some.injEq] at hReplay
      exact ⟨by simpa using hReplay.symm, fun _ _ _ h => by simp at h⟩
  | cons hd tl ih =>
      simp only [sortedReplay] at hReplay
      cases hStep : sortedReplayStep (sortedExpectedState pref) hd with
      | none => simp [hStep] at hReplay
      | some state' =>
          rw [hStep] at hReplay
          have hStepInfo :
              state' = sortedExpectedState (pref ++ [hd]) ∧
              hd.val.length = hd.width ∧
              let p : SortedRamEvent F → Bool :=
                fun x => decide (x.width = hd.width ∧ x.addr = hd.addr)
              match pref.filter p with
              | [] => hd.kind = .alloc
              | x :: xs =>
                  hd.kind ≠ .alloc ∧
                  (hd.kind = .read → hd.val = ((x :: xs).getLast (List.cons_ne_nil x xs)).val) := by
            cases hKind : hd.kind with
            | alloc =>
                simp only [sortedReplayStep, hKind] at hStep
                split at hStep
                · rename_i hCond
                  simp only [Option.some.injEq] at hStep
                  refine ⟨by rw [← hStep, sortedExpectedState_append_singleton], hCond.2, ?_⟩
                  dsimp only
                  cases hFilt : pref.filter (fun x => decide (x.width = hd.width ∧ x.addr = hd.addr)) with
                  | nil => rfl
                  | cons x xs =>
                      have hNone := hCond.1
                      unfold sortedExpectedState at hNone
                      dsimp only at hNone
                      rw [hFilt, List.getLast?_eq_some_getLast (List.cons_ne_nil x xs)] at hNone
                      simp at hNone
                · simp at hStep
            | read =>
                simp only [sortedReplayStep, hKind] at hStep
                split at hStep
                · rename_i hCond
                  simp only [Option.some.injEq] at hStep
                  have hUpd : Function.update (sortedExpectedState pref)
                      (hd.width, hd.addr) (some hd.val) = sortedExpectedState pref := by
                    funext k
                    by_cases hk : k = (hd.width, hd.addr)
                    · subst hk; simp [Function.update, hCond]
                    · simp [Function.update, hk]
                  have hState : state' = sortedExpectedState (pref ++ [hd]) := by
                    rw [← hStep, sortedExpectedState_append_singleton, hUpd]
                  cases hFilt : pref.filter (fun x => decide (x.width = hd.width ∧ x.addr = hd.addr)) with
                  | nil =>
                      unfold sortedExpectedState at hCond; dsimp only at hCond
                      rw [hFilt] at hCond; simp at hCond
                  | cons x xs =>
                      unfold sortedExpectedState at hCond; dsimp only at hCond
                      rw [hFilt, List.getLast?_eq_some_getLast (List.cons_ne_nil x xs)] at hCond
                      simp only [Option.map_some, Option.some.injEq] at hCond
                      have hLastMem : (x :: xs).getLast (List.cons_ne_nil x xs) ∈
                          pref.filter (fun y => decide (y.width = hd.width ∧ y.addr = hd.addr)) := by
                        rw [hFilt]; exact List.getLast_mem _
                      obtain ⟨hLastPref, hLastWA⟩ := List.mem_filter.mp hLastMem
                      have hLastW : ((x :: xs).getLast (List.cons_ne_nil x xs)).width = hd.width :=
                        (of_decide_eq_true hLastWA).1
                      have hHdLen : hd.val.length = hd.width := by
                        rw [← hCond, hPrefW _ hLastPref, hLastW]
                      refine ⟨hState, hHdLen, ?_⟩
                      dsimp only
                      rw [hFilt]
                      exact ⟨by decide, fun _ => hCond.symm⟩
                · simp at hStep
            | write =>
                simp only [sortedReplayStep, hKind] at hStep
                split at hStep
                · rename_i hCond
                  simp only [Option.some.injEq] at hStep
                  refine ⟨by rw [← hStep, sortedExpectedState_append_singleton], hCond.2, ?_⟩
                  dsimp only
                  cases hFilt : pref.filter (fun x => decide (x.width = hd.width ∧ x.addr = hd.addr)) with
                  | nil =>
                      have hSome := hCond.1
                      unfold sortedExpectedState at hSome; dsimp only at hSome
                      rw [hFilt] at hSome; simp at hSome
                  | cons x xs =>
                      exact ⟨by decide, fun h => by cases h⟩
                · simp at hStep
          rcases hStepInfo with ⟨rfl, hHdLen, hHdInfo⟩
          have hPrefW' : ∀ x ∈ pref ++ [hd], x.val.length = x.width := by
            intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact hPrefW x hx
            · simp only [List.mem_singleton] at hx; subst hx; exact hHdLen
          rcases ih (pref ++ [hd]) hPrefW' hReplay with ⟨hFinal, hTlInfo⟩
          refine ⟨by simpa [List.append_assoc] using hFinal, ?_⟩
          intro pre e post hEq
          cases pre with
          | nil =>
              simp only [List.nil_append, List.cons.injEq] at hEq
              rcases hEq with ⟨rfl, rfl⟩
              exact ⟨hHdLen, by simpa using hHdInfo⟩
          | cons hd' pre' =>
              simp only [List.cons_append, List.cons.injEq] at hEq
              rcases hEq with ⟨rfl, rfl⟩
              simpa [List.append_assoc] using hTlInfo pre' e post rfl

/-- Successful `sortedReplay` implies the per-cell chain invariant (head is `.alloc`,
tail is non-alloc, reads match previous value, and all values have length `width`). -/
theorem sortedReplay_implies_chain {F : Type} [DecidableEq F]
    {events : List (SortedRamEvent F)} {finalState : OfflineRam.RamMap F}
    (hReplay : sortedReplay (fun _ => none) events = some finalState)
    (w : Nat) (a : F) :
    let es := events.filter (fun e => decide (e.width = w ∧ e.addr = a))
    (∀ e ∈ es, e.val.length = w) ∧
    (∀ e0 rest, es = e0 :: rest → e0.kind = .alloc) ∧
    (∀ j (hj : j + 1 < es.length),
      es[j + 1].kind ≠ .alloc ∧
      (es[j + 1].kind = .read → es[j + 1].val = (es[j]'(by omega)).val)) := by
  intro es
  have hInfo := (sortedReplay_from_expectedState_aux [] events (fun _ h => by cases h)
    (by simpa [sortedExpectedState_nil] using hReplay)).2
  have hSplit : ∀ (l : List (SortedRamEvent F)) (p : SortedRamEvent F → Bool) (k : Nat)
      (hk : k < (l.filter p).length),
      ∃ pre e post, l = pre ++ e :: post ∧ p e = true ∧
        pre.filter p = (l.filter p).take k ∧ e = (l.filter p)[k]'hk := by
    intro l p
    induction l with
    | nil => intro k hk; simp at hk
    | cons hd tl ih =>
        intro k hk
        by_cases hhd : p hd = true
        · cases k with
          | zero => exact ⟨[], hd, tl, rfl, hhd, by simp, by simp [hhd]⟩
          | succ k' =>
              have hk' : k' < (tl.filter p).length := by
                simp only [List.filter_cons, hhd, ↓reduceIte, List.length_cons] at hk; omega
              rcases ih k' hk' with ⟨pre, e, post, htl, hpe, hpre, he⟩
              exact ⟨hd :: pre, e, post, by simp [htl], hpe, by simp [hhd, hpre], by simp [hhd, he]⟩
        · have hhd' : p hd = false := Bool.eq_false_iff.mpr hhd
          have hk' : k < (tl.filter p).length := by simpa [List.filter_cons, hhd'] using hk
          rcases ih k hk' with ⟨pre, e, post, htl, hpe, hpre, he⟩
          exact ⟨hd :: pre, e, post, by simp [htl], hpe, by simp [hhd', hpre], by simp [hhd', he]⟩
  let p : SortedRamEvent F → Bool := fun x => decide (x.width = w ∧ x.addr = a)
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    rcases hSplit events p k hk with ⟨pre, e', post, hEv, hpe, _, he'⟩
    rw [← he']
    have hW := (hInfo pre e' post hEv).1
    have hEqW := (of_decide_eq_true hpe).1
    omega
  · intro e0 rest hEq
    have h0 : 0 < (events.filter p).length := by change 0 < es.length; simp [hEq]
    rcases hSplit events p 0 h0 with ⟨pre, e, post, hEv, hpe, hpre, he⟩
    have he0 : e = e0 := he.trans (by change es[0]'h0 = e0; simp [hEq])
    subst he0
    rcases of_decide_eq_true hpe with ⟨hw, ha⟩
    have hStep := (hInfo pre e post hEv).2
    simp only [List.nil_append] at hStep
    have hpSame : (fun x : SortedRamEvent F => decide (x.width = e.width ∧ x.addr = e.addr)) = p := by
      funext x; simp [p, hw, ha]
    rw [hpSame, hpre] at hStep
    simpa using hStep
  · intro j hj
    rcases hSplit events p (j + 1) hj with ⟨pre, e, post, hEv, hpe, hpre, he⟩
    rcases of_decide_eq_true hpe with ⟨hw, ha⟩
    have hStep := (hInfo pre e post hEv).2
    simp only [List.nil_append] at hStep
    have hpSame : (fun x : SortedRamEvent F => decide (x.width = e.width ∧ x.addr = e.addr)) = p := by
      funext x; simp [p, hw, ha]
    rw [hpSame] at hStep
    have hTakeNe : es.take (j + 1) ≠ [] := by
      intro hnil
      have := congrArg List.length hnil
      simp only [List.length_take, List.length_nil] at this
      omega
    cases hTake : es.take (j + 1) with
    | nil => exact absurd hTake hTakeNe
    | cons x xs =>
        have hPreEq : pre.filter p = x :: xs := hpre.trans hTake
        rw [hPreEq] at hStep
        dsimp only at hStep
        have hLast : (x :: xs).getLast (List.cons_ne_nil x xs) = es[j]'(by omega) := by
          rw [List.getLast_eq_getElem]
          have hlen : (x :: xs).length = j + 1 := by
            have := congrArg List.length hTake; simp only [List.length_take] at this; omega
          have hget : (x :: xs)[(x :: xs).length - 1]'(by simp) =
              (es.take (j + 1))[j]'(by simp; omega) := by
            congr 1
            · exact hTake.symm
            · omega
          rw [hget, List.getElem_take]
        rw [hLast] at hStep
        rw [← he]
        exact hStep

/-- Construct a `<RANGE16>` trace whose `mainRow r 0` counts the multiplicity of `(r : F)`
across all 16-bit limbs pushed by `tables`. -/
def buildRange16TraceForSortedTables {F : Type} [NatCast F] [Add F] [One F] [DecidableEq F]
    (tables : List (Nat × List (SortedMemRow F))) : CircuitTrace F :=
  let pushes := tables.flatMap fun p => extractSortedMemRange16Pushes p.2
  { height := range16Height
    mainRow := fun r _ => ((pushes.count (r : F) : Nat) : F)
    prepRow := fun r _ => (r : F) }

/-- Exact `<RANGE16>` balance for any push list whose elements all lie in `[0, 2^16)`. -/
theorem range16_complete_balance {F : Type} [Field F] [DecidableEq F]
    (hSmall : OfflineRam.SmallCast F range16Height)
    (pushes : List F)
    (hInRange : ∀ x ∈ pushes, ∃ n : Nat, n < range16Height ∧ x = (n : F)) :
    let tr : CircuitTrace F :=
      { height := range16Height
        mainRow := fun r _ => ((pushes.count (r : F) : Nat) : F)
        prepRow := fun r _ => (r : F) }
    Range16PrepValid tr ∧
    (pushes.map fun x => Finsupp.single (encodeRange16Tuple x) (1 : F)).sum +
      inputLedger (lowerRange16Chip (F := F)) tr = 0 := by
  dsimp only
  set tr : CircuitTrace F :=
    { height := range16Height
      mainRow := fun r _ => ((pushes.count (r : F) : Nat) : F)
      prepRow := fun r _ => (r : F) }
  refine ⟨⟨le_rfl, fun _ _ => rfl⟩, ?_⟩
  have hPushAt : ∀ t : List F,
      (pushes.map fun x => Finsupp.single (encodeRange16Tuple x) (1 : F)).sum t =
        match t with
        | [tag, x] => if tag = (range16Tag : F) then (pushes.count x : F) else 0
        | _ => 0 := by
    intro t
    suffices ∀ (ps : List F),
        (ps.map fun x => Finsupp.single (encodeRange16Tuple x) (1 : F)).sum t =
          match t with
          | [tag, x] => if tag = (range16Tag : F) then (ps.count x : F) else 0
          | _ => 0 from this pushes
    intro ps
    induction ps with
    | nil =>
        cases t with
        | nil => simp
        | cons a r1 =>
            cases r1 with
            | nil => simp
            | cons b r2 =>
                cases r2 <;> simp
    | cons y rest ih =>
        rw [List.map_cons, List.sum_cons, Finsupp.add_apply, ih, Finsupp.single_apply]
        cases t with
        | nil => simp [encodeRange16Tuple]
        | cons a rest1 =>
            cases rest1 with
            | nil => simp [encodeRange16Tuple]
            | cons b rest2 =>
                cases rest2 with
                | cons _ _ => simp [encodeRange16Tuple]
                | nil =>
                    simp only [encodeRange16Tuple, List.cons.injEq, and_true, List.count_cons]
                    by_cases ha : a = (range16Tag : F)
                    · subst ha
                      by_cases hyb : y = b
                      · subst hyb; simp [Nat.cast_add, add_comm]
                      · have hbeq : (y == b) = false := beq_false_of_ne hyb
                        have hbeq' : (b == y) = false := beq_false_of_ne (Ne.symm hyb)
                        simp [hyb, hbeq, hbeq']
                    · have hne : (range16Tag : F) ≠ a := Ne.symm ha
                      simp [ha, hne]
  have hPullAt : ∀ t : List F,
      inputLedger (lowerRange16Chip (F := F)) tr t =
        match t with
        | [tag, x] =>
            if tag = (range16Tag : F) ∧ ∃ n : Nat, n < range16Height ∧ x = (n : F) then
              -((pushes.count x : Nat) : F)
            else 0
        | _ => 0 := by
    intro t
    have hLedEq : inputLedger (lowerRange16Chip (F := F)) tr =
        ((List.range range16Height).map fun r : Nat =>
          Finsupp.single [(range16Tag : F), (r : F)]
            (-((pushes.count (r : F) : Nat) : F))).sum := by
      unfold inputLedger inputRowLedger lowerRange16Chip
      simp only [List.map_singleton, List.sum_singleton, airLookupLedger, AirLookup.pull,
        CircuitTrace.evalExpr, AirExpr.eval, tr]
      rfl
    rw [hLedEq]
    have hsumAt : ∀ (rs : List Nat), rs.Nodup → (∀ r ∈ rs, r < range16Height) →
        (rs.map fun r : Nat => Finsupp.single [(range16Tag : F), (r : F)]
          (-((pushes.count (r : F) : Nat) : F))).sum t =
        match t with
        | [tag, x] =>
            if tag = (range16Tag : F) ∧ ∃ r ∈ rs, x = (r : F) then
              -((pushes.count x : Nat) : F)
            else 0
        | _ => 0 := by
      intro rs
      induction rs with
      | nil =>
          intro _ _
          cases t with
          | nil => simp
          | cons a r1 =>
              cases r1 with
              | nil => simp
              | cons b r2 => cases r2 <;> simp
      | cons r rest ih =>
          intro hNd hLt
          rw [List.nodup_cons] at hNd
          rw [List.map_cons, List.sum_cons, Finsupp.add_apply,
            ih hNd.2 (fun x hx => hLt x (List.mem_cons_of_mem _ hx)), Finsupp.single_apply]
          cases t with
          | nil => simp
          | cons a rest1 =>
              cases rest1 with
              | nil => simp
              | cons b rest2 =>
                  cases rest2 with
                  | cons _ _ => simp
                  | nil =>
                      simp only [List.cons.injEq, and_true]
                      by_cases ha : a = (range16Tag : F)
                      · subst ha
                        by_cases hrb : (r : F) = b
                        · subst hrb
                          have hNotRest : ¬ ∃ r' ∈ rest, (r : F) = (r' : F) := by
                            rintro ⟨r', hr', heq⟩
                            have hrEq := OfflineRam.smallCast_inj hSmall
                              (hLt r List.mem_cons_self) (hLt r' (List.mem_cons_of_mem _ hr')) heq
                            exact hNd.1 (hrEq ▸ hr')
                          have hIn : ∃ r' ∈ r :: rest, (r : F) = (r' : F) :=
                            ⟨r, List.mem_cons_self, rfl⟩
                          simp [hNotRest, hIn]
                        · have hIff : (∃ r' ∈ r :: rest, b = (r' : F)) ↔
                              (∃ r' ∈ rest, b = (r' : F)) := by
                            constructor
                            · rintro ⟨r', hr', hEq⟩
                              rcases List.mem_cons.mp hr' with rfl | hr''
                              · exact absurd hEq.symm hrb
                              · exact ⟨r', hr'', hEq⟩
                            · rintro ⟨r', hr', hEq⟩
                              exact ⟨r', List.mem_cons_of_mem _ hr', hEq⟩
                          simp only [true_and, hrb, ↓reduceIte, hIff, zero_add]
                      · have hne : (range16Tag : F) ≠ a := Ne.symm ha
                        simp [ha, hne]
    simpa only [List.mem_range] using
      hsumAt (List.range range16Height) List.nodup_range (fun r hr => List.mem_range.mp hr)
  ext t
  simp only [Finsupp.add_apply, Finsupp.zero_apply, hPushAt, hPullAt]
  cases t with
  | nil => simp
  | cons a rest1 =>
      cases rest1 with
      | nil => simp
      | cons b rest2 =>
          cases rest2 with
          | cons _ _ => simp
          | nil =>
              by_cases ha : a = (range16Tag : F)
              · subst ha
                by_cases hEx : ∃ n : Nat, n < range16Height ∧ b = (n : F)
                · simp only [↓reduceIte, hEx, and_self, add_neg_cancel]
                · have hNotMem : b ∉ pushes := fun hm => hEx (hInRange b hm)
                  simp only [↓reduceIte, hEx, and_false, add_zero,
                    List.count_eq_zero.mpr hNotMem, Nat.cast_zero]
              · simp only [ha, ↓reduceIte, false_and, add_zero]

private theorem buildBlockTailRows_spec {F : Type} [Field F] [DecidableEq F]
    {w : Nat} {a : F} :
    ∀ (prevTs : Nat) (prevVal : List F) (tail : List (SortedRamEvent F)),
      (∀ e ∈ tail, e.width = w ∧ e.addr = a ∧ e.val.length = w ∧ e.kind ≠ .alloc ∧
        e.curTs < 2 ^ 32) →
      tail.Pairwise (fun x y => x.curTs < y.curTs) →
      (∀ e ∈ tail, prevTs < e.curTs) →
      (∀ e0 rest, tail = e0 :: rest → e0.kind = .read → e0.val = prevVal) →
      (∀ j (hj : j + 1 < tail.length),
        tail[j + 1].kind = .read → tail[j + 1].val = (tail[j]'(by omega)).val) →
      let rows := buildBlockTailRows prevTs tail
      rows.length = tail.length ∧
      (∀ r ∈ rows, r.val.length = w ∧ r.active = 1 ∧ r.addr = a ∧
        r.isAlloc = 0 ∧ r.sameAddr = 1 ∧
        r.isRead * (r.isRead - 1) = 0 ∧ r.isWrite * (r.isWrite - 1) = 0 ∧
        (∃ n0 : Nat, n0 < 65536 ∧ r.d0 = (n0 : F)) ∧
        (∃ n1 : Nat, n1 < 65536 ∧ r.d1 = (n1 : F))) ∧
      (∀ (h : 0 < rows.length),
        rows[0].ts - (prevTs : F) - (1 : F) - rows[0].d0 - (65536 : F) * rows[0].d1 = 0 ∧
        (rows[0].isRead = 1 → rows[0].val = prevVal)) ∧
      (∀ i (hi : i + 1 < rows.length),
        rows[i + 1].ts - rows[i].ts - (1 : F) - rows[i + 1].d0 - (65536 : F) * rows[i + 1].d1 = 0 ∧
        (rows[i + 1].isRead = 1 → rows[i + 1].val = rows[i].val)) ∧
      (rows.filterMap fun r => if r.active = 1 then some (r.toTuple w) else none) =
        tail.map SortedRamEvent.toTuple := by
  intro prevTs prevVal tail
  induction tail generalizing prevTs prevVal with
  | nil =>
      intro _ _ _ _ _
      simp [buildBlockTailRows]
  | cons e rest ih =>
      intro hMem hPw hGt hHeadRd hTailRd
      obtain ⟨hEw, hEa, hEvalLen, hEne, hElt⟩ := hMem e List.mem_cons_self
      obtain ⟨hEPw, hRestPw⟩ := List.pairwise_cons.mp hPw
      have hPrevLt : prevTs < e.curTs := hGt e List.mem_cons_self
      have hIh := ih e.curTs e.val
        (fun x hx => hMem x (List.mem_cons_of_mem _ hx))
        hRestPw
        hEPw
        (fun e1 rs hEq hRd => by
          have h0 := hTailRd 0 (by simp [hEq])
          simp only [hEq, List.getElem_cons_succ, List.getElem_cons_zero] at h0
          exact h0 hRd)
        (fun j hj hRd => by
          have h1 := hTailRd (j + 1) (by simp; omega)
          simpa using h1 hRd)
      let d := e.curTs - prevTs - 1
      let r : SortedMemRow F :=
        { active := 1, addr := e.addr, ts := (e.curTs : F),
          isRead := if e.kind = .read then 1 else 0,
          isWrite := if e.kind = .write then 1 else 0,
          d0 := ((d % 65536 : Nat) : F), d1 := ((d / 65536 : Nat) : F), val := e.val }
      have hDlt : d < 2 ^ 32 := by omega
      have hD0lt : d % 65536 < 65536 := by omega
      have hD1lt : d / 65536 < 65536 := by omega
      have hR_props : r.val.length = w ∧ r.active = 1 ∧ r.addr = a ∧
          r.isAlloc = 0 ∧ r.sameAddr = 1 ∧
          r.isRead * (r.isRead - 1) = 0 ∧ r.isWrite * (r.isWrite - 1) = 0 ∧
          (∃ n0 : Nat, n0 < 65536 ∧ r.d0 = (n0 : F)) ∧
          (∃ n1 : Nat, n1 < 65536 ∧ r.d1 = (n1 : F)) ∧
          r.kind = e.kind := by
        cases hkd : e.kind with
        | alloc => exact absurd hkd hEne
        | read =>
            refine ⟨hEvalLen, rfl, hEa, by simp [r, SortedMemRow.isAlloc, hkd],
              by simp [r, SortedMemRow.sameAddr, hkd], by simp [r, hkd], by simp [r, hkd],
              ⟨d % 65536, hD0lt, rfl⟩, ⟨d / 65536, hD1lt, rfl⟩,
              by simp [r, SortedMemRow.kind, hkd]⟩
        | write =>
            refine ⟨hEvalLen, rfl, hEa, by simp [r, SortedMemRow.isAlloc, hkd],
              by simp [r, SortedMemRow.sameAddr, hkd], by simp [r, hkd], by simp [r, hkd],
              ⟨d % 65536, hD0lt, rfl⟩, ⟨d / 65536, hD1lt, rfl⟩,
              by simp [r, SortedMemRow.kind, hkd, zero_ne_one]⟩
      have hDiff0 : r.ts - (prevTs : F) - (1 : F) - r.d0 - (65536 : F) * r.d1 = 0 := by
        have hnat : e.curTs = prevTs + 1 + (d % 65536 + 65536 * (d / 65536)) := by omega
        have hcast := congrArg (fun n : Nat => (n : F)) hnat
        push_cast at hcast
        simp only [r]
        linear_combination hcast
      have hRd0 : r.isRead = 1 → r.val = prevVal := by
        intro hIsR
        have hkRd : e.kind = .read := by
          cases hkd : e.kind with
          | read => rfl
          | alloc => exact absurd hkd hEne
          | write => simp [r, hkd] at hIsR
        exact hHeadRd e rest rfl hkRd
      change
        let rows := r :: buildBlockTailRows e.curTs rest
        rows.length = (e :: rest).length ∧
        (∀ x ∈ rows, x.val.length = w ∧ x.active = 1 ∧ x.addr = a ∧
          x.isAlloc = 0 ∧ x.sameAddr = 1 ∧
          x.isRead * (x.isRead - 1) = 0 ∧ x.isWrite * (x.isWrite - 1) = 0 ∧
          (∃ n0 : Nat, n0 < 65536 ∧ x.d0 = (n0 : F)) ∧
          (∃ n1 : Nat, n1 < 65536 ∧ x.d1 = (n1 : F))) ∧
        (∀ (h : 0 < rows.length),
          rows[0].ts - (prevTs : F) - (1 : F) - rows[0].d0 - (65536 : F) * rows[0].d1 = 0 ∧
          (rows[0].isRead = 1 → rows[0].val = prevVal)) ∧
        (∀ i (hi : i + 1 < rows.length),
          rows[i + 1].ts - rows[i].ts - (1 : F) - rows[i + 1].d0 - (65536 : F) * rows[i + 1].d1 = 0 ∧
          (rows[i + 1].isRead = 1 → rows[i + 1].val = rows[i].val)) ∧
        (rows.filterMap fun x => if x.active = 1 then some (x.toTuple w) else none) =
          (e :: rest).map SortedRamEvent.toTuple
      dsimp only
      refine ⟨by simp [hIh.1], ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨hR_props.1, hR_props.2.1, hR_props.2.2.1, hR_props.2.2.2.1, hR_props.2.2.2.2.1,
            hR_props.2.2.2.2.2.1, hR_props.2.2.2.2.2.2.1, hR_props.2.2.2.2.2.2.2.1,
            hR_props.2.2.2.2.2.2.2.2.1⟩
        · exact hIh.2.1 x hx'
      · intro _
        exact ⟨hDiff0, hRd0⟩
      · intro i hi
        cases i with
        | zero =>
            have h0 : 0 < (buildBlockTailRows e.curTs rest).length := by
              simp only [List.length_cons] at hi; omega
            simpa [r] using hIh.2.2.1 h0
        | succ i' =>
            have hi' : i' + 1 < (buildBlockTailRows e.curTs rest).length := by
              simp only [List.length_cons] at hi; omega
            simpa using hIh.2.2.2.1 i' hi'
      · simp only [List.filterMap_cons, hR_props.2.1, ↓reduceIte, List.map_cons]
        congr 1
        · simp only [SortedMemRow.toTuple, SortedRamEvent.toTuple, r, hR_props.2.2.2.2.2.2.2.2.2, hEw]
        · exact hIh.2.2.2.2

private theorem buildBlockRows_spec {F : Type} [Field F] [DecidableEq F]
    {w : Nat} {a : F} {block : List (SortedRamEvent F)}
    (hNe : block ≠ [])
    (hMem : ∀ e ∈ block, e.width = w ∧ e.addr = a ∧ e.val.length = w ∧ e.curTs < 2 ^ 32)
    (hPw : block.Pairwise (fun x y => x.curTs < y.curTs))
    (hHead : ∀ e0 rest, block = e0 :: rest → e0.kind = .alloc)
    (hTail : ∀ j (hj : j + 1 < block.length),
      block[j + 1].kind ≠ .alloc ∧
      (block[j + 1].kind = .read → block[j + 1].val = (block[j]'(by omega)).val)) :
    let rows := buildBlockRows block
    0 < rows.length ∧
    (∀ r ∈ rows, r.val.length = w ∧ r.active = 1 ∧ r.addr = a ∧
      r.isRead * (r.isRead - 1) = 0 ∧ r.isWrite * (r.isWrite - 1) = 0 ∧
      r.isAlloc * (r.isAlloc - 1) = 0 ∧
      (r.sameAddr = 1 → (∃ n0 : Nat, n0 < 65536 ∧ r.d0 = (n0 : F)) ∧
        (∃ n1 : Nat, n1 < 65536 ∧ r.d1 = (n1 : F)))) ∧
    (∀ (h : 0 < rows.length),
      rows[0].addr = a ∧ rows[0].isAlloc = 1 ∧ rows[0].sameAddr = 0 ∧ rows[0].isRead = 0) ∧
    (∀ i (hi : i + 1 < rows.length),
      rows[i + 1].isAlloc = 0 ∧
      rows[i + 1].sameAddr = 1 ∧
      rows[i + 1].ts - rows[i].ts - 1 - rows[i + 1].d0 - (65536 : F) * rows[i + 1].d1 = 0 ∧
      (rows[i + 1].isRead = 1 → rows[i + 1].val = rows[i].val)) ∧
    (rows.filterMap fun r => if r.active = 1 then some (r.toTuple w) else none) =
      block.map SortedRamEvent.toTuple := by
  cases block with
  | nil => exact absurd rfl hNe
  | cons e0 rest =>
      obtain ⟨hE0w, hE0a, hE0Len, _⟩ := hMem e0 List.mem_cons_self
      have hE0Al : e0.kind = .alloc := hHead e0 rest rfl
      obtain ⟨hE0Pw, hRestPw⟩ := List.pairwise_cons.mp hPw
      have hRestMem : ∀ e ∈ rest, e.width = w ∧ e.addr = a ∧ e.val.length = w ∧
          e.kind ≠ .alloc ∧ e.curTs < 2 ^ 32 := by
        intro e he
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
        obtain ⟨hw, ha, hlen, hlt⟩ := hMem _ (List.mem_cons_of_mem _ he)
        have hne := (hTail k (by simp [hk])).1
        exact ⟨hw, ha, hlen, by simpa using hne, hlt⟩
      have hTailSpec := buildBlockTailRows_spec (w := w) (a := a) e0.curTs e0.val rest
        hRestMem hRestPw hE0Pw
        (fun e1 rs hEq hRd => by
          have h0 := (hTail 0 (by simp [hEq])).2
          simp only [hEq, List.getElem_cons_succ, List.getElem_cons_zero] at h0
          exact h0 hRd)
        (fun j hj hRd => by
          have h1 := (hTail (j + 1) (by simp; omega)).2
          simpa using h1 hRd)
      let r0 : SortedMemRow F :=
        { active := 1, addr := e0.addr, ts := (e0.curTs : F),
          isRead := 0, isWrite := 0, d0 := 0, d1 := 0, val := e0.val }
      change
        let rows := r0 :: buildBlockTailRows e0.curTs rest
        0 < rows.length ∧
        (∀ r ∈ rows, r.val.length = w ∧ r.active = 1 ∧ r.addr = a ∧
          r.isRead * (r.isRead - 1) = 0 ∧ r.isWrite * (r.isWrite - 1) = 0 ∧
          r.isAlloc * (r.isAlloc - 1) = 0 ∧
          (r.sameAddr = 1 → (∃ n0 : Nat, n0 < 65536 ∧ r.d0 = (n0 : F)) ∧
            (∃ n1 : Nat, n1 < 65536 ∧ r.d1 = (n1 : F)))) ∧
        (∀ (h : 0 < rows.length),
          rows[0].addr = a ∧ rows[0].isAlloc = 1 ∧ rows[0].sameAddr = 0 ∧ rows[0].isRead = 0) ∧
        (∀ i (hi : i + 1 < rows.length),
          rows[i + 1].isAlloc = 0 ∧
          rows[i + 1].sameAddr = 1 ∧
          rows[i + 1].ts - rows[i].ts - 1 - rows[i + 1].d0 - (65536 : F) * rows[i + 1].d1 = 0 ∧
          (rows[i + 1].isRead = 1 → rows[i + 1].val = rows[i].val)) ∧
        (rows.filterMap fun r => if r.active = 1 then some (r.toTuple w) else none) =
          (e0 :: rest).map SortedRamEvent.toTuple
      dsimp only
      refine ⟨by simp, ?_, ?_, ?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · refine ⟨hE0Len, rfl, hE0a, by simp [r0], by simp [r0],
            by simp [r0, SortedMemRow.isAlloc], ?_⟩
          intro hS; simp [r0, SortedMemRow.sameAddr] at hS
        · obtain ⟨hl, hA, hAd, hAl, hSm, hR, hW, hD0, hD1⟩ := hTailSpec.2.1 r hr'
          exact ⟨hl, hA, hAd, hR, hW, by rw [hAl]; ring, fun _ => ⟨hD0, hD1⟩⟩
      · intro _
        exact ⟨hE0a, by simp [r0, SortedMemRow.isAlloc], by simp [r0, SortedMemRow.sameAddr], rfl⟩
      · intro i hi
        cases i with
        | zero =>
            have h0 : 0 < (buildBlockTailRows e0.curTs rest).length := by
              simp only [List.length_cons] at hi; omega
            have hM := hTailSpec.2.1 _ (List.getElem_mem h0)
            have hT := hTailSpec.2.2.1 h0
            exact ⟨hM.2.2.2.1, hM.2.2.2.2.1, by simpa [r0] using hT.1, hT.2⟩
        | succ i' =>
            have hi' : i' + 1 < (buildBlockTailRows e0.curTs rest).length := by
              simp only [List.length_cons] at hi; omega
            have hM := hTailSpec.2.1 _ (List.getElem_mem hi')
            have hT := hTailSpec.2.2.2.1 i' hi'
            exact ⟨hM.2.2.2.1, hM.2.2.2.2.1, hT.1, hT.2⟩
      · simp only [List.filterMap_cons, r0, ↓reduceIte, List.map_cons]
        congr 1
        · simp only [SortedMemRow.toTuple, SortedRamEvent.toTuple, SortedMemRow.kind,
            zero_ne_one, ↓reduceIte, hE0Al, hE0w]
        · exact hTailSpec.2.2.2.2

/-- **Constructive Completeness (`sorted_ram_replay_complete`):**
Given any chronological event stream `events` (`Pairwise (·.curTs < ·.curTs)`, `curTs < 2^32`)
whose `sortedReplay` from the empty store succeeds, with contiguous zero-based addresses
`0 .. M - 1` for each `(w, M) ∈ widths`, constructing `buildSortedMemTable w M events (pad w)`
yields:
1. `ValidSortedMemTable w rows`, `SortedMemLimbsInRange16 rows`, and `SortedMemTsBound 32 rows`
   for every `(w, rows) ∈ tables`;
2. Exact integer AND field `RAM` bus balance (`sortedRamBalance events tables` and
   `sortedRamFieldLedger events tables = 0`);
3. Exact `<RANGE16>` balance against `buildRange16TraceForSortedTables tables` (with
   `Range16PrepValid`) under `SmallCast F 65536`! -/
theorem sorted_ram_replay_complete {F : Type} [Field F] [DecidableEq F]
    {events : List (SortedRamEvent F)} {finalState : OfflineRam.RamMap F}
    {widths : List (Nat × Nat)} (pad : Nat → Nat := fun _ => 0)
    (hReplay : sortedReplay (fun _ => none) events = some finalState)
    (hSorted : events.Pairwise (fun a b => a.curTs < b.curTs))
    (hBound : ∀ e ∈ events, e.curTs < 2 ^ 32)
    (hNdW : (widths.map Prod.fst).Nodup)
    (hAddrs : ∀ e ∈ events, ∃ p ∈ widths, e.width = p.1 ∧ ∃ a < p.2, e.addr = (a : F))
    (hContig : ∀ p ∈ widths, ∀ a < p.2, ∃ e ∈ events, e.width = p.1 ∧ e.addr = (a : F))
    (hSmallAddr : ∀ p ∈ widths, OfflineRam.SmallCast F p.2)
    (hSmallR16 : OfflineRam.SmallCast F range16Height) :
    let tables := widths.map fun p => (p.1, buildSortedMemTable p.1 p.2 events (pad p.1))
    let r16Tr := buildRange16TraceForSortedTables tables
    let r16Pushes := tables.flatMap fun p => extractSortedMemRange16Pushes p.2
    (tables.map Prod.fst).Nodup ∧
    (∀ p ∈ tables, ValidSortedMemTable p.1 p.2 ∧
      SortedMemLimbsInRange16 p.2 ∧ SortedMemTsBound 32 p.2) ∧
    sortedRamBalance events tables ∧
    sortedRamFieldLedger events tables = 0 ∧
    Range16PrepValid r16Tr ∧
    (r16Pushes.map fun x => Finsupp.single (encodeRange16Tuple x) (1 : F)).sum +
      inputLedger (lowerRange16Chip (F := F)) r16Tr = 0 := by
  dsimp only
  set tables := widths.map fun p => (p.1, buildSortedMemTable p.1 p.2 events (pad p.1))
  have hTabNd : (tables.map Prod.fst).Nodup := by
    have : tables.map Prod.fst = widths.map Prod.fst := by
      simp [tables, List.map_map, Function.comp_def]
    rwa [this]
  -- Helper: single-table validity and active-tuple permutation for `(w, M) ∈ widths`.
  have hPerWidth : ∀ p ∈ widths,
      let rows := buildSortedMemTable p.1 p.2 events (pad p.1)
      ValidSortedMemTable p.1 rows ∧
      SortedMemLimbsInRange16 rows ∧
      (rows.filterMap fun r => if r.active = 1 then some (r.toTuple p.1) else none).Perm
        ((events.filter fun e => decide (e.width = p.1)).map SortedRamEvent.toTuple) := by
    intro ⟨w, M⟩ hp
    dsimp only
    let block (a : Nat) : List (SortedRamEvent F) :=
      events.filter fun e => decide (e.width = w ∧ e.addr = (a : F))
    let blockRows (a : Nat) : List (SortedMemRow F) := buildBlockRows (block a)
    have hBlkSpec : ∀ a < M,
        0 < (blockRows a).length ∧
        (∀ r ∈ blockRows a, r.val.length = w ∧ r.active = 1 ∧ r.addr = (a : F) ∧
          r.isRead * (r.isRead - 1) = 0 ∧ r.isWrite * (r.isWrite - 1) = 0 ∧
          r.isAlloc * (r.isAlloc - 1) = 0 ∧
          (r.sameAddr = 1 → (∃ n0 : Nat, n0 < 65536 ∧ r.d0 = (n0 : F)) ∧
            (∃ n1 : Nat, n1 < 65536 ∧ r.d1 = (n1 : F)))) ∧
        (∀ (h : 0 < (blockRows a).length),
          (blockRows a)[0].addr = (a : F) ∧ (blockRows a)[0].isAlloc = 1 ∧
          (blockRows a)[0].sameAddr = 0 ∧ (blockRows a)[0].isRead = 0) ∧
        (∀ i (hi : i + 1 < (blockRows a).length),
          (blockRows a)[i + 1].isAlloc = 0 ∧
          (blockRows a)[i + 1].sameAddr = 1 ∧
          (blockRows a)[i + 1].ts - (blockRows a)[i].ts - 1 -
            (blockRows a)[i + 1].d0 - (65536 : F) * (blockRows a)[i + 1].d1 = 0 ∧
          ((blockRows a)[i + 1].isRead = 1 → (blockRows a)[i + 1].val = (blockRows a)[i].val)) ∧
        ((blockRows a).filterMap fun r => if r.active = 1 then some (r.toTuple w) else none) =
          (block a).map SortedRamEvent.toTuple := by
      intro a ha
      obtain ⟨eEx, heEx, hEwEx, hEaEx⟩ := hContig (w, M) hp a ha
      have hNe : block a ≠ [] := by
        intro hnil
        have hm : eEx ∈ block a := List.mem_filter.mpr ⟨heEx, by simp [hEwEx, hEaEx]⟩
        simp [hnil] at hm
      obtain ⟨hLenW, hHead, hTail⟩ := sortedReplay_implies_chain hReplay w (a : F)
      exact buildBlockRows_spec hNe
        (fun e he => by
          obtain ⟨heEv, heWA⟩ := List.mem_filter.mp he
          obtain ⟨hew, hea⟩ := of_decide_eq_true heWA
          exact ⟨hew, hea, hLenW e he, hBound e heEv⟩)
        (hSorted.filter _) hHead hTail
    -- Induct on prefix `k ≤ M` of blocks to get all adjacent transitions across blocks.
    let prefixRows (k : Nat) : List (SortedMemRow F) := (List.range k).flatMap blockRows
    have hPref : ∀ k ≤ M,
        (∀ r ∈ prefixRows k, r.val.length = w ∧ r.active = 1 ∧
          r.isRead * (r.isRead - 1) = 0 ∧ r.isWrite * (r.isWrite - 1) = 0 ∧
          r.isAlloc * (r.isAlloc - 1) = 0 ∧
          (r.sameAddr = 1 → (∃ n0 : Nat, n0 < 65536 ∧ r.d0 = (n0 : F)) ∧
            (∃ n1 : Nat, n1 < 65536 ∧ r.d1 = (n1 : F)))) ∧
        (∀ h0 : 0 < (prefixRows k).length,
          (prefixRows k)[0].addr = 0 ∧ (prefixRows k)[0].sameAddr = 0) ∧
        (∀ hk : 0 < k, ∃ hne : prefixRows k ≠ [],
          ((prefixRows k).getLast hne).addr = ((k - 1 : Nat) : F)) ∧
        (∀ i (hi : i + 1 < (prefixRows k).length),
          (prefixRows k)[i + 1].addr - (prefixRows k)[i].addr - (prefixRows k)[i + 1].isAlloc = 0 ∧
          (prefixRows k)[i + 1].sameAddr *
            ((prefixRows k)[i + 1].ts - (prefixRows k)[i].ts - 1 -
              (prefixRows k)[i + 1].d0 - (65536 : F) * (prefixRows k)[i + 1].d1) = 0 ∧
          ∀ j < w, (prefixRows k)[i + 1].isRead *
            ((prefixRows k)[i + 1].val.getD j 0 - (prefixRows k)[i].val.getD j 0) = 0) := by
      intro k
      induction k with
      | zero =>
          intro _
          exact ⟨by simp [prefixRows], fun h => by simp [prefixRows] at h,
            fun h => by omega, fun _ hi => by simp [prefixRows] at hi⟩
      | succ m ih =>
          intro hm
          have hSplit : prefixRows (m + 1) = prefixRows m ++ blockRows m := by
            simp [prefixRows, List.range_succ, List.flatMap_append]
          obtain ⟨hPmMem, hPmFirst, hPmLast, hPmAdj⟩ := ih (by omega)
          obtain ⟨hBmPos, hBmMem, hBmFirst, hBmAdj, _⟩ := hBlkSpec m (by omega)
          have hBmNe : blockRows m ≠ [] := List.ne_nil_of_length_pos hBmPos
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro r hr
            rw [hSplit] at hr
            rcases List.mem_append.mp hr with h1 | h2
            · exact hPmMem r h1
            · obtain ⟨a1, a2, _, a4, a5, a6, a7⟩ := hBmMem r h2
              exact ⟨a1, a2, a4, a5, a6, a7⟩
          · intro h0
            cases m with
            | zero =>
                have hG : (prefixRows 1)[0]'h0 = (blockRows 0)[0]'hBmPos := by
                  simp [prefixRows]
                have hF := hBmFirst hBmPos
                rw [hG]
                exact ⟨by simpa [Nat.cast_zero] using hF.1, hF.2.2.1⟩
            | succ m' =>
                have hNePrev := (hPmLast (by omega)).1
                have hPosPrev : 0 < (prefixRows (m' + 1)).length :=
                  List.length_pos_of_ne_nil hNePrev
                have hG0 : (prefixRows (m' + 2))[0]'h0 = (prefixRows (m' + 1))[0]'hPosPrev := by
                  simp only [hSplit]
                  exact List.getElem_append_left hPosPrev
                rw [hG0]
                exact hPmFirst hPosPrev
          · intro _
            have hNe : prefixRows (m + 1) ≠ [] := by
              rw [hSplit]; exact List.append_ne_nil_of_right_ne_nil _ hBmNe
            refine ⟨hNe, ?_⟩
            have hLastEq : (prefixRows (m + 1)).getLast hNe = (blockRows m).getLast hBmNe := by
              simp only [hSplit, List.getLast_append_of_ne_nil _ hBmNe]
            rw [hLastEq]
            have hLastMem := List.getLast_mem hBmNe
            simpa using (hBmMem _ hLastMem).2.2.1
          · intro i hi
            rw [hSplit] at hi
            have hLenApp := List.length_append (as := prefixRows m) (bs := blockRows m)
            by_cases hLeft : i + 1 < (prefixRows m).length
            · have hG0 : (prefixRows (m + 1))[i]'(by omega) = (prefixRows m)[i]'(by omega) := by
                simp only [hSplit]; exact List.getElem_append_left (by omega)
              have hG1 : (prefixRows (m + 1))[i + 1]'(by rw [hSplit]; exact hi) =
                  (prefixRows m)[i + 1]'hLeft := by
                simp only [hSplit]; exact List.getElem_append_left hLeft
              rw [hG0, hG1]
              exact hPmAdj i hLeft
            · by_cases hCross : i + 1 = (prefixRows m).length
              · have hmPos : 0 < m := by
                  cases m with
                  | zero => simp [prefixRows] at hCross
                  | succ _ => omega
                obtain ⟨hNePrev, hPrevLast⟩ := hPmLast hmPos
                have hG0 : (prefixRows (m + 1))[i]'(by omega) = (prefixRows m).getLast hNePrev := by
                  have h1 : (prefixRows (m + 1))[i]'(by omega) = (prefixRows m)[i]'(by omega) := by
                    simp only [hSplit]; exact List.getElem_append_left (by omega)
                  rw [h1, List.getLast_eq_getElem]
                  congr 1; omega
                have hG1 : (prefixRows (m + 1))[i + 1]'(by rw [hSplit]; exact hi) =
                    (blockRows m)[0]'hBmPos := by
                  simp only [hSplit]
                  rw [List.getElem_append_right (by omega)]
                  congr 1; omega
                rw [hG0, hG1]
                obtain ⟨hFAd, hFAl, hFSm, hFRd⟩ := hBmFirst hBmPos
                refine ⟨?_, ?_, ?_⟩
                · rw [hFAd, hPrevLast, hFAl]
                  have hNat : m - 1 + 1 = m := by omega
                  have hCast := congrArg (fun n : Nat => (n : F)) hNat
                  push_cast at hCast
                  linear_combination -hCast
                · rw [hFSm, zero_mul]
                · intro j _; rw [hFRd, zero_mul]
              · have hGe : (prefixRows m).length ≤ i := by omega
                let i' := i - (prefixRows m).length
                have hi' : i' + 1 < (blockRows m).length := by omega
                have hG0 : (prefixRows (m + 1))[i]'(by omega) = (blockRows m)[i']'(by omega) := by
                  simp only [hSplit]; rw [List.getElem_append_right hGe]
                have hG1 : (prefixRows (m + 1))[i + 1]'(by rw [hSplit]; exact hi) =
                    (blockRows m)[i' + 1]'hi' := by
                  simp only [hSplit]
                  rw [List.getElem_append_right (by omega)]
                  congr 1; omega
                rw [hG0, hG1]
                obtain ⟨hAl0, hSm1, hTs0, hRdEq⟩ := hBmAdj i' hi'
                have hAd0 := (hBmMem _ (List.getElem_mem (by omega : i' < (blockRows m).length))).2.2.1
                have hAd1 := (hBmMem _ (List.getElem_mem hi')).2.2.1
                refine ⟨?_, ?_, ?_⟩
                · rw [hAd1, hAd0, hAl0]; ring
                · rw [hSm1, one_mul]; exact hTs0
                · intro j hj
                  have hRBool := (hBmMem _ (List.getElem_mem hi')).2.2.2.1
                  rcases eq_zero_or_one_of_mul_sub_one hRBool with h0 | h1
                  · rw [h0, zero_mul]
                  · rw [h1, one_mul, hRdEq h1, sub_self]
    obtain ⟨hPMem, hPFirst, _, hPAdj⟩ := hPref M le_rfl
    let actRows := prefixRows M
    let padRows := List.replicate (pad w) (SortedMemRow.padding (F := F) w)
    have hRowsEq : buildSortedMemTable w M events (pad w) = actRows ++ padRows := by
      unfold buildSortedMemTable
      rfl
    have hPadProps : ∀ r ∈ padRows,
        r.val.length = w ∧ r.active = 0 ∧ r.addr = 0 ∧
        r.isRead = 0 ∧ r.isWrite = 0 ∧ r.isAlloc = 0 ∧ r.sameAddr = 0 := by
      intro r hr
      have hrEq := List.eq_of_mem_replicate hr
      subst hrEq
      exact ⟨by simp [SortedMemRow.padding], rfl, rfl, rfl, rfl,
        by simp [SortedMemRow.padding, SortedMemRow.isAlloc],
        by simp [SortedMemRow.padding, SortedMemRow.sameAddr]⟩
    have hValidTab : ValidSortedMemTable w (buildSortedMemTable w M events (pad w)) :=
      { row_val_len := by
          intro r hr; rw [hRowsEq] at hr
          rcases List.mem_append.mp hr with h1 | h2
          · exact (hPMem r h1).1
          · exact (hPadProps r h2).1
        row_active_bool := by
          intro r hr; rw [hRowsEq] at hr
          rcases List.mem_append.mp hr with h1 | h2
          · rw [(hPMem r h1).2.1]; ring
          · rw [(hPadProps r h2).2.1]; ring
        row_isRead_bool := by
          intro r hr; rw [hRowsEq] at hr
          rcases List.mem_append.mp hr with h1 | h2
          · exact (hPMem r h1).2.2.1
          · rw [(hPadProps r h2).2.2.2.1]; ring
        row_isWrite_bool := by
          intro r hr; rw [hRowsEq] at hr
          rcases List.mem_append.mp hr with h1 | h2
          · exact (hPMem r h1).2.2.2.1
          · rw [(hPadProps r h2).2.2.2.2.1]; ring
        row_isAlloc_bool := by
          intro r hr; rw [hRowsEq] at hr
          rcases List.mem_append.mp hr with h1 | h2
          · exact (hPMem r h1).2.2.2.2.1
          · rw [(hPadProps r h2).2.2.2.2.2.1]; ring
        first_addr := by
          intro h0
          by_cases hActPos : 0 < actRows.length
          · have hG : (buildSortedMemTable w M events (pad w))[0]'h0 = actRows[0]'hActPos := by
              simp only [hRowsEq]; exact List.getElem_append_left hActPos
            rw [hG]; exact (hPFirst hActPos).1
          · have hActNil : actRows = [] := List.eq_nil_of_length_eq_zero (by omega)
            have hMem0 : (buildSortedMemTable w M events (pad w))[0]'h0 ∈ padRows := by
              have hm : (buildSortedMemTable w M events (pad w))[0]'h0 ∈
                  actRows ++ padRows := hRowsEq ▸ List.getElem_mem h0
              simpa [hActNil] using hm
            exact (hPadProps _ hMem0).2.2.1
        first_not_rw := by
          intro h0
          by_cases hActPos : 0 < actRows.length
          · have hG : (buildSortedMemTable w M events (pad w))[0]'h0 = actRows[0]'hActPos := by
              simp only [hRowsEq]; exact List.getElem_append_left hActPos
            rw [hG]; exact (hPFirst hActPos).2
          · have hActNil : actRows = [] := List.eq_nil_of_length_eq_zero (by omega)
            have hMem0 : (buildSortedMemTable w M events (pad w))[0]'h0 ∈ padRows := by
              have hm : (buildSortedMemTable w M events (pad w))[0]'h0 ∈
                  actRows ++ padRows := hRowsEq ▸ List.getElem_mem h0
              simpa [hActNil] using hm
            exact (hPadProps _ hMem0).2.2.2.2.2.2
        adj_active_prefix := by
          intro i hi
          by_cases h1 : i + 1 < actRows.length
          · have hG0 : (buildSortedMemTable w M events (pad w))[i]'(by omega) =
                actRows[i]'(by omega) := by
              simp only [hRowsEq]; exact List.getElem_append_left (by omega)
            rw [hG0, (hPMem _ (List.getElem_mem (by omega : i < actRows.length))).2.1]
            ring
          · have hPadMem : (buildSortedMemTable w M events (pad w))[i + 1]'hi ∈ padRows := by
              have hG : (buildSortedMemTable w M events (pad w))[i + 1]'hi =
                  padRows[i + 1 - actRows.length]'(by rw [hRowsEq, List.length_append] at hi; omega) := by
                simp only [hRowsEq]; exact List.getElem_append_right (by omega)
              rw [hG]; exact List.getElem_mem _
            rw [(hPadProps _ hPadMem).2.1, zero_mul]
        adj_addr_step := by
          intro i hi
          by_cases h1 : i + 1 < actRows.length
          · have hG0 : (buildSortedMemTable w M events (pad w))[i]'(by omega) =
                actRows[i]'(by omega) := by
              simp only [hRowsEq]; exact List.getElem_append_left (by omega)
            have hG1 : (buildSortedMemTable w M events (pad w))[i + 1]'hi = actRows[i + 1]'h1 := by
              simp only [hRowsEq]; exact List.getElem_append_left h1
            rw [hG0, hG1, (hPAdj i h1).1, mul_zero]
          · have hPadMem : (buildSortedMemTable w M events (pad w))[i + 1]'hi ∈ padRows := by
              have hG : (buildSortedMemTable w M events (pad w))[i + 1]'hi =
                  padRows[i + 1 - actRows.length]'(by rw [hRowsEq, List.length_append] at hi; omega) := by
                simp only [hRowsEq]; exact List.getElem_append_right (by omega)
              rw [hG]; exact List.getElem_mem _
            rw [(hPadProps _ hPadMem).2.1, zero_mul]
        adj_ts_diff := by
          intro i hi
          by_cases h1 : i + 1 < actRows.length
          · have hG0 : (buildSortedMemTable w M events (pad w))[i]'(by omega) =
                actRows[i]'(by omega) := by
              simp only [hRowsEq]; exact List.getElem_append_left (by omega)
            have hG1 : (buildSortedMemTable w M events (pad w))[i + 1]'hi = actRows[i + 1]'h1 := by
              simp only [hRowsEq]; exact List.getElem_append_left h1
            rw [hG0, hG1]; exact (hPAdj i h1).2.1
          · have hPadMem : (buildSortedMemTable w M events (pad w))[i + 1]'hi ∈ padRows := by
              have hG : (buildSortedMemTable w M events (pad w))[i + 1]'hi =
                  padRows[i + 1 - actRows.length]'(by rw [hRowsEq, List.length_append] at hi; omega) := by
                simp only [hRowsEq]; exact List.getElem_append_right (by omega)
              rw [hG]; exact List.getElem_mem _
            rw [(hPadProps _ hPadMem).2.2.2.2.2.2, zero_mul]
        adj_read_val := by
          intro i hi j hj
          by_cases h1 : i + 1 < actRows.length
          · have hG0 : (buildSortedMemTable w M events (pad w))[i]'(by omega) =
                actRows[i]'(by omega) := by
              simp only [hRowsEq]; exact List.getElem_append_left (by omega)
            have hG1 : (buildSortedMemTable w M events (pad w))[i + 1]'hi = actRows[i + 1]'h1 := by
              simp only [hRowsEq]; exact List.getElem_append_left h1
            rw [hG0, hG1]; exact (hPAdj i h1).2.2 j hj
          · have hPadMem : (buildSortedMemTable w M events (pad w))[i + 1]'hi ∈ padRows := by
              have hG : (buildSortedMemTable w M events (pad w))[i + 1]'hi =
                  padRows[i + 1 - actRows.length]'(by rw [hRowsEq, List.length_append] at hi; omega) := by
                simp only [hRowsEq]; exact List.getElem_append_right (by omega)
              rw [hG]; exact List.getElem_mem _
            rw [(hPadProps _ hPadMem).2.2.2.1, zero_mul] }
    have hLimbs : SortedMemLimbsInRange16 (buildSortedMemTable w M events (pad w)) := by
      intro r hr hSame
      rw [hRowsEq] at hr
      rcases List.mem_append.mp hr with h1 | h2
      · exact (hPMem r h1).2.2.2.2.2 hSame
      · rw [(hPadProps r h2).2.2.2.2.2.2] at hSame; exact absurd hSame zero_ne_one
    -- Active tuples of `buildSortedMemTable w M` permute `(events.filter (·.width = w)).map toTuple`.
    have hPermW : ((buildSortedMemTable w M events (pad w)).filterMap fun r =>
          if r.active = 1 then some (r.toTuple w) else none).Perm
        ((events.filter fun e => decide (e.width = w)).map SortedRamEvent.toTuple) := by
      rw [hRowsEq, List.filterMap_append]
      have hPadNil : (padRows.filterMap fun r =>
          if r.active = 1 then some (r.toTuple w) else none) = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro r hr
        rw [(hPadProps r hr).2.1]
        simp [zero_ne_one]
      rw [hPadNil, List.append_nil]
      have hActMap : (actRows.filterMap fun r =>
          if r.active = 1 then some (r.toTuple w) else none) =
          ((List.range M).flatMap block).map SortedRamEvent.toTuple := by
        have hAux : ∀ (xs : List Nat), (∀ a ∈ xs, a < M) →
            ((xs.flatMap blockRows).filterMap fun r =>
              if r.active = 1 then some (r.toTuple w) else none) =
            (xs.flatMap block).map SortedRamEvent.toTuple := by
          intro xs hxs
          induction xs with
          | nil => simp
          | cons a rest ih =>
              simp only [List.flatMap_cons, List.filterMap_append, List.map_append]
              rw [(hBlkSpec a (hxs a List.mem_cons_self)).2.2.2.2,
                ih (fun x hx => hxs x (List.mem_cons_of_mem _ hx))]
        exact hAux (List.range M) (fun a ha => List.mem_range.mp ha)
      rw [hActMap]
      apply List.Perm.map
      rw [List.perm_iff_count]
      intro e
      have hSmM := hSmallAddr (w, M) hp
      by_cases hEw : e.width = w
      · by_cases hMemE : e ∈ events
        · obtain ⟨q, hq, hEqW, a0, ha0, hEa0⟩ := hAddrs e hMemE
          have hqEq : q = (w, M) := by
            have h1 : q.1 = w := hEqW.symm.trans hEw
            have hIdx := List.nodup_iff_injective_getElem.mp hNdW
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
            obtain ⟨j, hj, hEqJ⟩ := List.getElem_of_mem hp
            have hEqFst : (widths.map Prod.fst)[i]'(by simp [hi]) =
                (widths.map Prod.fst)[j]'(by simp [hj]) := by
              simp [h1, hEqJ]
            have hij := congrArg Fin.val
              (hIdx (a₁ := ⟨i, by simp [hi]⟩) (a₂ := ⟨j, by simp [hj]⟩) hEqFst)
            subst hij
            exact hEqJ
          subst hqEq
          have hCountBlock : ∀ a < M,
              (block a).count e = if a = a0 then events.count e else 0 := by
            intro a ha
            simp only [block, List.count_eq_countP, List.countP_filter]
            by_cases hAa : a = a0
            · subst hAa
              simp only [↓reduceIte]
              congr 1; funext x
              by_cases hxe : x = e
              · subst hxe; simp [hEw, hEa0]
              · simp [beq_false_of_ne hxe]
            · simp only [hAa, ↓reduceIte]
              rw [List.countP_eq_zero]
              intro x _
              by_cases hxe : x = e
              · subst hxe
                have hneF : (a0 : F) ≠ (a : F) := fun hEq =>
                  hAa (OfflineRam.smallCast_inj hSmM ha0 ha hEq).symm
                simp [hEa0, hneF]
              · simp [beq_false_of_ne hxe]
          have hSumBlocks : ∀ (xs : List Nat), xs.Nodup → (∀ a ∈ xs, a < M) →
              (xs.flatMap block).count e = if a0 ∈ xs then events.count e else 0 := by
            intro xs
            induction xs with
            | nil => intro _ _; simp
            | cons a rest ih =>
                intro hNd hLt
                rw [List.nodup_cons] at hNd
                rw [List.flatMap_cons, List.count_append, hCountBlock a (hLt a List.mem_cons_self),
                  ih hNd.2 (fun x hx => hLt x (List.mem_cons_of_mem _ hx))]
                by_cases hAa : a = a0
                · subst hAa; simp [hNd.1]
                · have hNe : a0 ≠ a := Ne.symm hAa
                  simp [hAa, hNe]
          rw [hSumBlocks (List.range M) List.nodup_range (fun a ha => List.mem_range.mp ha)]
          simp only [List.mem_range, ha0, ↓reduceIte]
          simp only [List.count_eq_countP, List.countP_filter]
          congr 1; funext x
          by_cases hxe : x = e
          · subst hxe; simp [hEw]
          · simp [beq_false_of_ne hxe]
        · have h0L : ((List.range M).flatMap block).count e = 0 := by
            rw [List.count_eq_zero]
            intro hm
            obtain ⟨_, _, hIn⟩ := List.mem_flatMap.mp hm
            exact hMemE (List.mem_filter.mp hIn).1
          have h0R : (events.filter fun x => decide (x.width = w)).count e = 0 := by
            rw [List.count_eq_zero]
            intro hm; exact hMemE (List.mem_filter.mp hm).1
          rw [h0L, h0R]
      · have h0L : ((List.range M).flatMap block).count e = 0 := by
          rw [List.count_eq_zero]
          intro hm
          obtain ⟨_, _, hIn⟩ := List.mem_flatMap.mp hm
          exact hEw (of_decide_eq_true (List.mem_filter.mp hIn).2).1
        have h0R : (events.filter fun x => decide (x.width = w)).count e = 0 := by
          rw [List.count_eq_zero]
          intro hm
          exact hEw (of_decide_eq_true (List.mem_filter.mp hm).2)
        rw [h0L, h0R]
    exact ⟨hValidTab, hLimbs, hPermW⟩
  have hAllValid : ∀ p ∈ tables, ValidSortedMemTable p.1 p.2 ∧
      SortedMemLimbsInRange16 p.2 ∧ SortedMemTsBound 32 p.2 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hV, hL, _⟩ := hPerWidth q hq
    exact ⟨hV, hL, sortedMemTsBound_32_of_limbs hV hL⟩
  have hRamBal : sortedRamBalance events tables := by
    rw [sortedRamBalance_iff_perm]
    have hActPerm : (activeTableTuples tables).Perm
        ((widths.flatMap fun p => events.filter fun e => decide (e.width = p.1)).map
          SortedRamEvent.toTuple) := by
      unfold activeTableTuples
      rw [List.map_flatMap]
      have hMapEq : tables.flatMap (fun p => p.2.filterMap fun r =>
            if r.active = 1 then some (r.toTuple p.1) else none) =
          widths.flatMap (fun p => (buildSortedMemTable p.1 p.2 events (pad p.1)).filterMap fun r =>
            if r.active = 1 then some (r.toTuple p.1) else none) := by
        simp [tables, List.flatMap_map, Function.comp_def]
      rw [hMapEq]
      have hAux : ∀ (ws : List (Nat × Nat)), (∀ p ∈ ws, p ∈ widths) →
          (ws.flatMap fun p => (buildSortedMemTable p.1 p.2 events (pad p.1)).filterMap fun r =>
            if r.active = 1 then some (r.toTuple p.1) else none).Perm
          (ws.flatMap fun p => (events.filter fun e => decide (e.width = p.1)).map
            SortedRamEvent.toTuple) := by
        intro ws hws
        induction ws with
        | nil => simp
        | cons hd tl ih =>
            simp only [List.flatMap_cons]
            exact List.Perm.append (hPerWidth hd (hws hd List.mem_cons_self)).2.2
              (ih fun q hq => hws q (List.mem_cons_of_mem _ hq))
      exact hAux widths (fun _ h => h)
    refine List.Perm.trans ?_ hActPerm.symm
    apply List.Perm.map
    rw [List.perm_iff_count]
    intro e
    by_cases hMemE : e ∈ events
    · obtain ⟨p0, hp0, hEqW, _, _, _⟩ := hAddrs e hMemE
      have hSum : ∀ (ws : List (Nat × Nat)), (ws.map Prod.fst).Nodup →
          (ws.flatMap fun p => events.filter fun x => decide (x.width = p.1)).count e =
          if e.width ∈ ws.map Prod.fst then events.count e else 0 := by
        intro ws
        induction ws with
        | nil => intro _; simp
        | cons hd tl ih =>
            intro hNd
            simp only [List.map_cons, List.nodup_cons] at hNd
            rw [List.flatMap_cons, List.count_append, ih hNd.2]
            have hHd : (events.filter fun x => decide (x.width = hd.1)).count e =
                if e.width = hd.1 then events.count e else 0 := by
              simp only [List.count_eq_countP, List.countP_filter]
              by_cases hw : e.width = hd.1
              · simp only [hw, ↓reduceIte]
                congr 1; funext x
                by_cases hxe : x = e
                · subst hxe; simp [hw]
                · simp [beq_false_of_ne hxe]
              · simp only [hw, ↓reduceIte]
                rw [List.countP_eq_zero]
                intro x _
                by_cases hxe : x = e
                · subst hxe; simp [hw]
                · simp [beq_false_of_ne hxe]
            rw [hHd]
            by_cases hw : e.width = hd.1
            · rw [hw]; simp [hNd.1]
            · simp only [List.map_cons, List.mem_cons, hw, false_or, ↓reduceIte, Nat.zero_add]
      rw [hSum widths hNdW]
      have hInW : e.width ∈ widths.map Prod.fst := List.mem_map.mpr ⟨p0, hp0, hEqW.symm⟩
      simp [hInW]
    · have h0L : events.count e = 0 := List.count_eq_zero.mpr hMemE
      have h0R : (widths.flatMap fun p => events.filter fun x => decide (x.width = p.1)).count e = 0 := by
        rw [List.count_eq_zero]
        intro hm
        obtain ⟨_, _, hIn⟩ := List.mem_flatMap.mp hm
        exact hMemE (List.mem_filter.mp hIn).1
      rw [h0L, h0R]
  have hR16InRange : ∀ x ∈ (tables.flatMap fun p => extractSortedMemRange16Pushes p.2),
      ∃ n < range16Height, x = (n : F) := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.mp hx
    obtain ⟨r, hr, hxr⟩ := List.mem_flatMap.mp hxp
    by_cases hSame : r.sameAddr = 1
    · simp only [hSame, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hxr
      obtain ⟨⟨n0, hn0, hd0⟩, ⟨n1, hn1, hd1⟩⟩ := (hAllValid p hp).2.1 r hr hSame
      rcases hxr with rfl | rfl
      · exact ⟨n0, by unfold range16Height; omega, hd0⟩
      · exact ⟨n1, by unfold range16Height; omega, hd1⟩
    · simp [hSame] at hxr
  obtain ⟨hR16Prep, hR16Bal⟩ := range16_complete_balance hSmallR16 _ hR16InRange
  exact ⟨hTabNd, hAllValid, hRamBal, sortedRamFieldLedger_eq_zero_of_balance hRamBal,
    hR16Prep, hR16Bal⟩

end AbstractSortedRam

/-! ## 2. Exact Multi-STARK Lowering (`<MEM_TRACE:w>`, 2-Lookup `<SLICE_INIT:w>`, 1-Lookup Function Chips) -/

section MultiStarkSortedMemLowering

variable {F : Type} [Field F]

/-- Encode a 1-lookup sorted `RAM` bus tuple `(w, addr, ts, kind, val)` onto `ramTag`:
`[ramTag, w, addr, ts, opCode kind, val_0, ..., val_{w-1}]`. -/
def encodeSortedRamTuple (t : SortedRamTuple F) : List F :=
  [(ramTag : F), (t.1 : F), t.2.1, t.2.2.1, (opCode t.2.2.2.1 : F)] ++ t.2.2.2.2

/-- Injectivity of `encodeSortedRamTuple` on widths `< bound` under `SmallCast F bound`
with `3 ≤ bound`. -/
theorem encodeSortedRamTuple_injOn {bound : Nat} (hSmall : OfflineRam.SmallCast F bound)
    (h3 : 3 ≤ bound) :
    Set.InjOn (encodeSortedRamTuple (F := F)) {t : SortedRamTuple F | t.1 < bound} := by
  intro t₁ ht₁ t₂ ht₂ heq
  rcases t₁ with ⟨w₁, a₁, ts₁, k₁, v₁⟩
  rcases t₂ with ⟨w₂, a₂, ts₂, k₂, v₂⟩
  simp only [encodeSortedRamTuple, List.cons_append, List.nil_append, List.cons.injEq] at heq
  rcases heq with ⟨_, hwEq, rfl, rfl, hkEq, rfl⟩
  have hw : w₁ = w₂ := OfflineRam.smallCast_inj hSmall ht₁ ht₂ hwEq
  have hk : k₁ = k₂ := opCode_cast_inj (OfflineRam.smallCast_mono hSmall h3) hkEq
  subst hw; subst hk
  rfl

/-- Strict algebraic AIR degree counting boundary/transition selectors (`isFirstRow`,
`isLastRow`, `isTransition`) as degree 1 in addition to main/preprocessed columns. -/
def totalAirDegree : AirExpr F → Nat
  | .const _ => 0
  | .main _ | .mainNext _ | .preprocessed _
  | .isFirstRow | .isLastRow | .isTransition => 1
  | .neg a => totalAirDegree a
  | .add a b | .sub a b => max (totalAirDegree a) (totalAirDegree b)
  | .mul a b => totalAirDegree a + totalAirDegree b

/-- Lower `<MEM_TRACE:w>` (`mainWidth = w + 7` for 32-bit clock `K = 32`):
- Cols `0..6`: `active`, `addr`, `ts`, `is_read`, `is_write`, `d0`, `d1`.
- Cols `7..7+w-1`: `val[0..w-1]`.
- Derived degree-1 expressions: `is_alloc := active - is_read - is_write`,
  `same_addr := is_read + is_write`, `op := is_read + 2 * is_write`.
- All 10 AIR constraint groups strictly degree ≤ 3 (both `AirExpr.degree ≤ 2` and
  `totalAirDegree ≤ 3`).
- Exactly 3 lookups: 1 `RAM` pull on `active` + 2 `RANGE16` pushes (`d0`, `d1`) on
  `same_addr`. -/
def lowerSortedMemChip (w : Nat) : CircuitInput F :=
  let active : AirExpr F := .main 0
  let addr : AirExpr F := .main 1
  let ts : AirExpr F := .main 2
  let isRead : AirExpr F := .main 3
  let isWrite : AirExpr F := .main 4
  let d0 : AirExpr F := .main 5
  let d1 : AirExpr F := .main 6
  let isAlloc : AirExpr F := .sub (.sub active isRead) isWrite
  let sameAddr : AirExpr F := .add isRead isWrite
  let opExpr : AirExpr F := .add isRead (.mul (.const (2 : F)) isWrite)
  let nextActive : AirExpr F := .mainNext 0
  let nextAddr : AirExpr F := .mainNext 1
  let nextTs : AirExpr F := .mainNext 2
  let nextIsRead : AirExpr F := .mainNext 3
  let nextIsWrite : AirExpr F := .mainNext 4
  let nextD0 : AirExpr F := .mainNext 5
  let nextD1 : AirExpr F := .mainNext 6
  let nextIsAlloc : AirExpr F := .sub (.sub nextActive nextIsRead) nextIsWrite
  let nextSameAddr : AirExpr F := .add nextIsRead nextIsWrite
  let valArgs := (List.range w).map fun j => AirExpr.main (7 + j)
  let readValConstraints := (List.range w).map fun j =>
    AirExpr.mul (.mul .isTransition nextIsRead) (.sub (.mainNext (7 + j)) (.main (7 + j)))
  let baseConstraints : List (AirExpr F) := [
    .mul active (.sub active (.const (1 : F))),
    .mul isRead (.sub isRead (.const (1 : F))),
    .mul isWrite (.sub isWrite (.const (1 : F))),
    .mul isAlloc (.sub isAlloc (.const (1 : F))),
    .mul .isFirstRow addr,
    .mul .isFirstRow sameAddr,
    .mul (.mul .isTransition nextActive) (.sub active (.const (1 : F))),
    .mul (.mul .isTransition nextActive) (.sub (.sub nextAddr addr) nextIsAlloc),
    .mul (.mul .isTransition nextSameAddr)
      (.sub (.sub (.sub (.sub nextTs ts) (.const (1 : F))) nextD0)
        (.mul (.const (65536 : F)) nextD1))
  ]
  { name := s!"<MEM_TRACE:{w}>"
    mainWidth := w + 7
    constraints := baseConstraints ++ readValConstraints
    lookups := [
      AirLookup.pull active
        ([.const (ramTag : F), .const (w : F), addr, ts, opExpr] ++ valArgs),
      AirLookup.push sameAddr [.const (range16Tag : F), d0],
      AirLookup.push sameAddr [.const (range16Tag : F), d1]
    ]
    lookupGroupSize := 1 }

/-- **Degree bound (`lowerSortedMemChip_degree_le_three`):**
Every AIR constraint of `lowerSortedMemChip w` has `AirExpr.degree ≤ 2` (hence `≤ 3`) and
strict selector-inclusive `totalAirDegree ≤ 3`. -/
theorem lowerSortedMemChip_degree_le_three (w : Nat) :
    ∀ e ∈ (lowerSortedMemChip (F := F) w).constraints,
      e.degree ≤ 2 ∧ e.degree ≤ 3 ∧ totalAirDegree e ≤ 3 := by
  intro e he
  simp only [lowerSortedMemChip, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_map, List.mem_range] at he
  rcases he with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨j, _, rfl⟩
  all_goals
    simp [AirExpr.degree, totalAirDegree]

/-- Decode row `r` of a `<MEM_TRACE:w>` `CircuitTrace F` into a `SortedMemRow F`. -/
def toSortedMemRow (w : Nat) (tr : CircuitTrace F) (r : Nat) : SortedMemRow F :=
  { active := tr.mainRow r 0
    addr := tr.mainRow r 1
    ts := tr.mainRow r 2
    isRead := tr.mainRow r 3
    isWrite := tr.mainRow r 4
    d0 := tr.mainRow r 5
    d1 := tr.mainRow r 6
    val := (List.range w).map fun j => tr.mainRow r (7 + j) }

/-- Extract all trace rows of `<MEM_TRACE:w>` as `List (SortedMemRow F)`. -/
def extractSortedMemRows (w : Nat) (tr : CircuitTrace F) : List (SortedMemRow F) :=
  (List.range tr.height).map (toSortedMemRow w tr)

private theorem sortedRamPullLedgerForTable_to_field [DecidableEq F]
    (w : Nat) (rows : List (SortedMemRow F)) :
    -(Finsupp.mapDomain (encodeSortedRamTuple (F := F))
        ((sortedRamPullLedgerForTable w rows).mapRange intCastAddHom intCastAddHom.map_zero)) =
    (rows.map fun r =>
      if r.active = 1 then
        Finsupp.single (encodeSortedRamTuple (r.toTuple w)) (-1 : F)
      else 0).sum := by
  induction rows with
  | nil => simp [sortedRamPullLedgerForTable]
  | cons r rest ih =>
      simp only [sortedRamPullLedgerForTable, List.map_cons, List.sum_cons,
        Finsupp.mapRange_add intCastAddHom.map_add, Finsupp.mapDomain_add, neg_add] at ih ⊢
      rw [ih]
      by_cases h1 : r.active = 1
      · simp [h1, intCastAddHom, Finsupp.single_neg]
      · simp [h1]

/-- Unconditional bus support of `inputLedger (lowerSortedMemChip w) tr`:
every nonzero tuple lies on `ramTag` or `range16Tag`. -/
theorem lowerSortedMemChip_ledger_support [DecidableEq F] (w : Nat) (tr : CircuitTrace F) :
    ∀ t, inputLedger (lowerSortedMemChip w) tr t ≠ 0 →
      t.head? = some (ramTag : F) ∨ t.head? = some (range16Tag : F) := by
  intro t ht
  unfold inputLedger inputRowLedger at ht
  simp only [Tiling.System.ledger_list_sum, List.map_map] at ht
  obtain ⟨v, hv, hne⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum ht
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hv
  simp only [Function.comp_apply, Tiling.System.ledger_list_sum, List.map_map] at hne
  obtain ⟨v2, hv2, hne2⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum hne
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv2
  simp only [Function.comp_apply, lowerSortedMemChip, List.mem_cons, List.not_mem_nil,
    or_false] at hl hne2
  rcases hl with rfl | rfl | rfl
  · simp only [airLookupLedger, AirLookup.pull, Finsupp.single_apply] at hne2
    split at hne2
    · rename_i heq; rw [← heq]; exact Or.inl (by simp [CircuitTrace.evalExpr, AirExpr.eval])
    · exact absurd rfl hne2
  · simp only [airLookupLedger, AirLookup.push, Finsupp.single_apply] at hne2
    split at hne2
    · rename_i heq; rw [← heq]; exact Or.inr (by simp [CircuitTrace.evalExpr, AirExpr.eval])
    · exact absurd rfl hne2
  · simp only [airLookupLedger, AirLookup.push, Finsupp.single_apply] at hne2
    split at hne2
    · rename_i heq; rw [← heq]; exact Or.inr (by simp [CircuitTrace.evalExpr, AirExpr.eval])
    · exact absurd rfl hne2

/-- **`<MEM_TRACE:w>` Soundness (`lowerSortedMemChip_sound`):**
Given `OfflineRam.SmallCast F 7` and any `CircuitTrace F` satisfying
`InputAirSatisfied (lowerSortedMemChip w) tr`:
1. `rows := extractSortedMemRows w tr` has `rows.length = tr.height` and satisfies
   `ValidSortedMemTable w rows`;
2. `inputLedger (lowerSortedMemChip w) tr` splits cleanly into:
   - `-sortedRamPullLedgerForTable w rows` mapped onto `ramTag` via `encodeSortedRamTuple`, plus
   - `extractSortedMemRange16Pushes rows` pushed onto `range16Tag` via `encodeRange16Tuple`;
3. `restrictBus ramTag` and `restrictBus range16Tag` isolate the two halves exactly;
4. `<RANGE16>` membership of `extractSortedMemRange16Pushes rows` implies
   `SortedMemLimbsInRange16 rows ∧ SortedMemTsBound 32 rows`. -/
theorem lowerSortedMemChip_sound [DecidableEq F]
    (hSmall : OfflineRam.SmallCast F 7) (w : Nat) (tr : CircuitTrace F)
    (hsat : InputAirSatisfied (lowerSortedMemChip w) tr) :
    let rows := extractSortedMemRows w tr
    let L := inputLedger (lowerSortedMemChip w) tr
    let ramPullL := -(Finsupp.mapDomain (encodeSortedRamTuple (F := F))
      ((sortedRamPullLedgerForTable w rows).mapRange intCastAddHom intCastAddHom.map_zero))
    let r16PushL := ((extractSortedMemRange16Pushes rows).map fun x =>
      Finsupp.single (encodeRange16Tuple x) (1 : F)).sum
    rows.length = tr.height ∧
    ValidSortedMemTable w rows ∧
    L = ramPullL + r16PushL ∧
    restrictBus ramTag L = ramPullL ∧
    restrictBus range16Tag L = r16PushL ∧
    ((∀ x ∈ extractSortedMemRange16Pushes rows, ∃ n : Nat, n < 65536 ∧ x = (n : F)) →
      SortedMemLimbsInRange16 rows ∧ SortedMemTsBound 32 rows) := by
  have hBase : ∀ r < tr.height,
      tr.mainRow r 0 * (tr.mainRow r 0 - 1) = 0 ∧
      tr.mainRow r 3 * (tr.mainRow r 3 - 1) = 0 ∧
      tr.mainRow r 4 * (tr.mainRow r 4 - 1) = 0 ∧
      (tr.mainRow r 0 - tr.mainRow r 3 - tr.mainRow r 4) *
        (tr.mainRow r 0 - tr.mainRow r 3 - tr.mainRow r 4 - 1) = 0 ∧
      (if r = 0 then (1 : F) else 0) * tr.mainRow r 1 = 0 ∧
      (if r = 0 then (1 : F) else 0) * (tr.mainRow r 3 + tr.mainRow r 4) = 0 ∧
      ((if r + 1 < tr.height then (1 : F) else 0) * tr.nextRow r 0) *
        (tr.mainRow r 0 - 1) = 0 ∧
      ((if r + 1 < tr.height then (1 : F) else 0) * tr.nextRow r 0) *
        (tr.nextRow r 1 - tr.mainRow r 1 - (tr.nextRow r 0 - tr.nextRow r 3 - tr.nextRow r 4)) = 0 ∧
      ((if r + 1 < tr.height then (1 : F) else 0) * (tr.nextRow r 3 + tr.nextRow r 4)) *
        (tr.nextRow r 2 - tr.mainRow r 2 - 1 - tr.nextRow r 5 - (65536 : F) * tr.nextRow r 6) = 0 ∧
      (∀ j < w, ((if r + 1 < tr.height then (1 : F) else 0) * tr.nextRow r 3) *
        (tr.nextRow r (7 + j) - tr.mainRow r (7 + j)) = 0) := by
    intro r hr
    have hmem : ∀ e ∈ (lowerSortedMemChip (F := F) w).constraints, tr.evalExpr r e = 0 := hsat r hr
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [CircuitTrace.evalExpr, AirExpr.eval] using
        hmem (.mul (.main 0) (.sub (.main 0) (.const 1))) (by simp [lowerSortedMemChip])
    · simpa [CircuitTrace.evalExpr, AirExpr.eval] using
        hmem (.mul (.main 3) (.sub (.main 3) (.const 1))) (by simp [lowerSortedMemChip])
    · simpa [CircuitTrace.evalExpr, AirExpr.eval] using
        hmem (.mul (.main 4) (.sub (.main 4) (.const 1))) (by simp [lowerSortedMemChip])
    · simpa [CircuitTrace.evalExpr, AirExpr.eval] using
        hmem (.mul (.sub (.sub (.main 0) (.main 3)) (.main 4))
          (.sub (.sub (.sub (.main 0) (.main 3)) (.main 4)) (.const 1)))
          (by simp [lowerSortedMemChip])
    · simpa [CircuitTrace.evalExpr, AirExpr.eval] using
        hmem (.mul .isFirstRow (.main 1)) (by simp [lowerSortedMemChip])
    · simpa [CircuitTrace.evalExpr, AirExpr.eval] using
        hmem (.mul .isFirstRow (.add (.main 3) (.main 4))) (by simp [lowerSortedMemChip])
    · simpa [CircuitTrace.evalExpr, AirExpr.eval] using
        hmem (.mul (.mul .isTransition (.mainNext 0)) (.sub (.main 0) (.const 1)))
          (by simp [lowerSortedMemChip])
    · simpa [CircuitTrace.evalExpr, AirExpr.eval] using
        hmem (.mul (.mul .isTransition (.mainNext 0))
          (.sub (.sub (.mainNext 1) (.main 1))
            (.sub (.sub (.mainNext 0) (.mainNext 3)) (.mainNext 4))))
          (by simp [lowerSortedMemChip])
    · simpa [CircuitTrace.evalExpr, AirExpr.eval] using
        hmem (.mul (.mul .isTransition (.add (.mainNext 3) (.mainNext 4)))
          (.sub (.sub (.sub (.sub (.mainNext 2) (.main 2)) (.const 1)) (.mainNext 5))
            (.mul (.const (65536 : F)) (.mainNext 6))))
          (by simp [lowerSortedMemChip])
    · intro j hj
      have hcon : AirExpr.mul (.mul .isTransition (.mainNext 3))
          (.sub (.mainNext (7 + j)) (.main (7 + j))) ∈
          (lowerSortedMemChip (F := F) w).constraints := by
        simp only [lowerSortedMemChip, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inr ⟨j, hj, rfl⟩
      simpa [CircuitTrace.evalExpr, AirExpr.eval] using hmem _ hcon
  have hTable : ValidSortedMemTable w (extractSortedMemRows w tr) :=
    { row_val_len := by
        intro row hrow
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hrow
        simp [toSortedMemRow]
      row_active_bool := by
        intro row hrow
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrow
        exact (hBase r (List.mem_range.mp hr)).1
      row_isRead_bool := by
        intro row hrow
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrow
        exact (hBase r (List.mem_range.mp hr)).2.1
      row_isWrite_bool := by
        intro row hrow
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrow
        exact (hBase r (List.mem_range.mp hr)).2.2.1
      row_isAlloc_bool := by
        intro row hrow
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrow
        exact (hBase r (List.mem_range.mp hr)).2.2.2.1
      first_addr := by
        intro hpos
        have hpos' : 0 < tr.height := by simpa [extractSortedMemRows] using hpos
        have h := (hBase 0 hpos').2.2.2.2.1
        simpa [extractSortedMemRows, toSortedMemRow] using h
      first_not_rw := by
        intro hpos
        have hpos' : 0 < tr.height := by simpa [extractSortedMemRows] using hpos
        have h := (hBase 0 hpos').2.2.2.2.2.1
        simpa [extractSortedMemRows, toSortedMemRow, SortedMemRow.sameAddr] using h
      adj_active_prefix := by
        intro i hi
        have hi' : i + 1 < tr.height := by simpa [extractSortedMemRows] using hi
        have h := (hBase i (by omega)).2.2.2.2.2.2.1
        simpa [extractSortedMemRows, toSortedMemRow, CircuitTrace.nextRow, hi'] using h
      adj_addr_step := by
        intro i hi
        have hi' : i + 1 < tr.height := by simpa [extractSortedMemRows] using hi
        have h := (hBase i (by omega)).2.2.2.2.2.2.2.1
        simpa [extractSortedMemRows, toSortedMemRow, SortedMemRow.isAlloc,
          CircuitTrace.nextRow, hi'] using h
      adj_ts_diff := by
        intro i hi
        have hi' : i + 1 < tr.height := by simpa [extractSortedMemRows] using hi
        have h := (hBase i (by omega)).2.2.2.2.2.2.2.2.1
        simpa [extractSortedMemRows, toSortedMemRow, SortedMemRow.sameAddr,
          CircuitTrace.nextRow, hi'] using h
      adj_read_val := by
        intro i hi j hj
        have hi' : i + 1 < tr.height := by simpa [extractSortedMemRows] using hi
        have h := (hBase i (by omega)).2.2.2.2.2.2.2.2.2 j hj
        simp only [extractSortedMemRows, List.getElem_map, List.getElem_range, toSortedMemRow,
          List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
          Option.getD_some]
        simpa [CircuitTrace.nextRow, hi'] using h }
  have hOne := sortedMemTable_onehot hTable (OfflineRam.smallCast_mono hSmall (by omega))
  set rows := extractSortedMemRows w tr
  set ramPullL := -(Finsupp.mapDomain (encodeSortedRamTuple (F := F))
    ((sortedRamPullLedgerForTable w rows).mapRange
      (intCastAddHom (F := F)) (intCastAddHom (F := F)).map_zero))
  set r16PushL := ((extractSortedMemRange16Pushes rows).map fun x =>
    Finsupp.single (encodeRange16Tuple x) (1 : F)).sum
  have hRowLed : ∀ r < tr.height,
      let row := toSortedMemRow w tr r
      inputRowLedger (lowerSortedMemChip w) tr r =
        (if row.active = 1 then
          Finsupp.single (encodeSortedRamTuple (row.toTuple w)) (-1 : F)
         else 0) +
        (if row.sameAddr = 1 then
          Finsupp.single (encodeRange16Tuple row.d0) (1 : F) +
          Finsupp.single (encodeRange16Tuple row.d1) (1 : F)
         else 0) := by
    intro r hr
    have hMemR : toSortedMemRow w tr r ∈ rows :=
      List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩
    obtain ⟨hA01, hA0, hA1⟩ := hOne (toSortedMemRow w tr r) hMemR
    dsimp only
    unfold inputRowLedger lowerSortedMemChip
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rcases hA01 with hAct0 | hAct1
    · obtain ⟨hR0, hW0, _, hSame0⟩ := hA0 hAct0
      have hAct0' : tr.mainRow r 0 = 0 := hAct0
      have hR0' : tr.mainRow r 3 = 0 := hR0
      have hW0' : tr.mainRow r 4 = 0 := hW0
      simp only [hAct0, hSame0, zero_ne_one, ↓reduceIte, add_zero]
      simp [airLookupLedger, AirLookup.pull, AirLookup.push, CircuitTrace.evalExpr, AirExpr.eval,
        hAct0', hR0', hW0']
    · obtain ⟨hCases, hOpEq⟩ := hA1 hAct1
      have hAct1' : tr.mainRow r 0 = 1 := hAct1
      have hPull : airLookupLedger tr r
          (AirLookup.pull (.main 0)
            ([.const (ramTag : F), .const (w : F), .main 1, .main 2,
              .add (.main 3) (.mul (.const 2) (.main 4))] ++
              ((List.range w).map fun j => AirExpr.main (7 + j)))) =
          Finsupp.single (encodeSortedRamTuple ((toSortedMemRow w tr r).toTuple w)) (-1 : F) := by
        have hOpEval : tr.mainRow r 3 + 2 * tr.mainRow r 4 =
            (opCode (toSortedMemRow w tr r).kind : F) := hOpEq
        simp only [airLookupLedger, AirLookup.pull, encodeSortedRamTuple, SortedMemRow.toTuple,
          toSortedMemRow, CircuitTrace.evalExpr, AirExpr.eval, hAct1', List.map_append,
          List.map_cons, List.map_nil, List.map_map, Function.comp_def, List.cons_append,
          List.nil_append] at hOpEval ⊢
        rw [hOpEval]
      have hSame01 : (toSortedMemRow w tr r).sameAddr = 0 ∨ (toSortedMemRow w tr r).sameAddr = 1 := by
        rcases hCases with h | h | h
        · exact Or.inl h.2.2.2.1
        · exact Or.inr h.2.2.2.1
        · exact Or.inr h.2.2.2.1
      rw [hPull, if_pos hAct1]
      rcases hSame01 with hS0 | hS1
      · have hS0' : tr.mainRow r 3 + tr.mainRow r 4 = 0 := hS0
        simp [hS0, airLookupLedger, AirLookup.push, CircuitTrace.evalExpr, AirExpr.eval, hS0']
      · have hS1' : tr.mainRow r 3 + tr.mainRow r 4 = 1 := hS1
        rw [if_pos hS1]
        simp only [airLookupLedger, AirLookup.push, encodeRange16Tuple,
          toSortedMemRow, CircuitTrace.evalExpr, AirExpr.eval, hS1', List.map_cons, List.map_nil]
  have hLedEq : inputLedger (lowerSortedMemChip w) tr = ramPullL + r16PushL := by
    simp only [ramPullL, r16PushL, sortedRamPullLedgerForTable_to_field]
    unfold inputLedger extractSortedMemRange16Pushes
    have haux : ∀ (rs : List Nat), (∀ r ∈ rs, r < tr.height) →
        (rs.map (inputRowLedger (lowerSortedMemChip w) tr)).sum =
        ((rs.map (toSortedMemRow w tr)).map fun row =>
          if row.active = 1 then
            Finsupp.single (encodeSortedRamTuple (row.toTuple w)) (-1 : F)
          else 0).sum +
        (((rs.map (toSortedMemRow w tr)).flatMap fun row =>
          if row.sameAddr = 1 then [row.d0, row.d1] else []).map fun x =>
            Finsupp.single (encodeRange16Tuple x) (1 : F)).sum := by
      intro rs hrs
      induction rs with
      | nil => simp
      | cons r rest ih =>
          simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
            List.sum_append]
          rw [hRowLed r (hrs r List.mem_cons_self), ih (fun x hx => hrs x (List.mem_cons_of_mem _ hx))]
          by_cases hS : (toSortedMemRow w tr r).sameAddr = 1
          · simp only [hS, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, add_zero]
            abel
          · simp only [hS, ↓reduceIte, List.map_nil, List.sum_nil, add_zero, zero_add]
            abel
    exact haux (List.range tr.height) (fun r hr => List.mem_range.mp hr)
  have hRamSupp : ∀ t, ramPullL t ≠ 0 → t.head? = some (ramTag : F) := by
    intro t ht
    simp only [ramPullL, sortedRamPullLedgerForTable_to_field,
      Tiling.System.ledger_list_sum, List.map_map] at ht
    obtain ⟨v, hv, hne⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum ht
    obtain ⟨row, _, rfl⟩ := List.mem_map.mp hv
    simp only [Function.comp_apply] at hne
    split_ifs at hne with h1
    · simp only [Finsupp.single_apply] at hne
      split at hne
      · rename_i heq; rw [← heq]; rfl
      · exact absurd rfl hne
    · exact absurd rfl hne
  have hR16Supp : ∀ t, r16PushL t ≠ 0 → t.head? = some (range16Tag : F) := by
    intro t ht
    simp only [r16PushL, Tiling.System.ledger_list_sum, List.map_map] at ht
    obtain ⟨v, hv, hne⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum ht
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv
    simp only [Function.comp_apply, Finsupp.single_apply] at hne
    split at hne
    · rename_i heq; rw [← heq]; rfl
    · exact absurd rfl hne
  have hResRam : restrictBus ramTag (inputLedger (lowerSortedMemChip w) tr) = ramPullL := by
    rw [hLedEq, restrictBus_add,
      restrictBus_eq_self_of_support ramTag hRamSupp,
      restrictBus_eq_zero_of_disjoint ramTag fun t ht hEq => by
        rw [hR16Supp t ht] at hEq
        exact (ramTag_ne_range16Tag hSmall).symm (Option.some.inj hEq),
      add_zero]
  have hResR16 : restrictBus range16Tag (inputLedger (lowerSortedMemChip w) tr) = r16PushL := by
    rw [hLedEq, restrictBus_add,
      restrictBus_eq_zero_of_disjoint range16Tag fun t ht hEq => by
        rw [hRamSupp t ht] at hEq
        exact (ramTag_ne_range16Tag hSmall) (Option.some.inj hEq),
      restrictBus_eq_self_of_support range16Tag hR16Supp,
      zero_add]
  have hLimbsImpl :
      (∀ x ∈ extractSortedMemRange16Pushes rows, ∃ n : Nat, n < 65536 ∧ x = (n : F)) →
      SortedMemLimbsInRange16 rows ∧ SortedMemTsBound 32 rows := by
    intro hR16
    have hL : SortedMemLimbsInRange16 rows := by
      intro row hrow hSame
      refine ⟨hR16 row.d0 ?_, hR16 row.d1 ?_⟩
      · exact List.mem_flatMap.mpr ⟨row, hrow, by simp [hSame]⟩
      · exact List.mem_flatMap.mpr ⟨row, hrow, by simp [hSame]⟩
    exact ⟨hL, sortedMemTsBound_32_of_limbs hTable hL⟩
  exact ⟨by simp [rows, extractSortedMemRows], hTable, hLedEq, hResRam, hResR16, hLimbsImpl⟩

/-- Compiled/retuned corollary of `lowerSortedMemChip_sound`. -/
theorem lowerSortedMemChip_sound_compiled [DecidableEq F]
    (hSmall : OfflineRam.SmallCast F 7) (w logBlowup extDegree : Nat)
    (tr : CircuitTrace F)
    (hsat : CircuitAirSatisfied (compileRetune logBlowup extDegree (lowerSortedMemChip w)) tr) :
    let rows := extractSortedMemRows w tr
    let L := circuitLedger (compileRetune logBlowup extDegree (lowerSortedMemChip w)) tr
    let ramPullL := -(Finsupp.mapDomain (encodeSortedRamTuple (F := F))
      ((sortedRamPullLedgerForTable w rows).mapRange intCastAddHom intCastAddHom.map_zero))
    let r16PushL := ((extractSortedMemRange16Pushes rows).map fun x =>
      Finsupp.single (encodeRange16Tuple x) (1 : F)).sum
    rows.length = tr.height ∧
    ValidSortedMemTable w rows ∧
    L = ramPullL + r16PushL ∧
    restrictBus ramTag L = ramPullL ∧
    restrictBus range16Tag L = r16PushL := by
  have hsat' := (compileRetune_airSatisfied_iff (lowerSortedMemChip w)
    logBlowup extDegree tr).mp hsat
  rw [compileRetune_ledger_eq]
  obtain ⟨h1, h2, h3, h4, h5, _⟩ := lowerSortedMemChip_sound hSmall w tr hsat'
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Multi-width `<MEM_TRACE:w>` soundness across `ramWidths`. -/
theorem lowerSortedMemChips_sound [DecidableEq F]
    (hSmall : OfflineRam.SmallCast F 7)
    (ramWidths : List Nat) (memTraces : List (CircuitTrace F))
    (hsat : List.Forall₂ InputAirSatisfied
      (ramWidths.map (lowerSortedMemChip (F := F))) memTraces) :
    let tables := List.zipWith (fun w tr => (w, extractSortedMemRows w tr)) ramWidths memTraces
    let allR16 := tables.flatMap fun p => extractSortedMemRange16Pushes p.2
    let L := (List.zipWith inputLedger
      (ramWidths.map (lowerSortedMemChip (F := F))) memTraces).sum
    tables.map Prod.fst = ramWidths ∧
    (∀ p ∈ tables, ValidSortedMemTable p.1 p.2) ∧
    (tables.map fun p => p.2.length).sum = (memTraces.map CircuitTrace.height).sum ∧
    restrictBus ramTag L =
      -(Finsupp.mapDomain (encodeSortedRamTuple (F := F))
        ((sortedRamPullLedger tables).mapRange intCastAddHom intCastAddHom.map_zero)) ∧
    restrictBus range16Tag L =
      (allR16.map fun x => Finsupp.single (encodeRange16Tuple x) (1 : F)).sum := by
  have hlen : memTraces.length = ramWidths.length := by
    have := hsat.length_eq; simpa using this.symm
  have hper : ∀ i (hi : i < ramWidths.length),
      let w := ramWidths[i]
      let tr := memTraces[i]'(hlen ▸ hi)
      let rows := extractSortedMemRows w tr
      rows.length = tr.height ∧
      ValidSortedMemTable w rows ∧
      restrictBus ramTag (inputLedger (lowerSortedMemChip w) tr) =
        -(Finsupp.mapDomain (encodeSortedRamTuple (F := F))
          ((sortedRamPullLedgerForTable w rows).mapRange intCastAddHom intCastAddHom.map_zero)) ∧
      restrictBus range16Tag (inputLedger (lowerSortedMemChip w) tr) =
        ((extractSortedMemRange16Pushes rows).map fun x =>
          Finsupp.single (encodeRange16Tuple x) (1 : F)).sum := by
    intro i hi
    have hsatI : InputAirSatisfied (lowerSortedMemChip (F := F) ramWidths[i])
        (memTraces[i]'(hlen ▸ hi)) := by
      have := (List.forall₂_iff_get.mp hsat).2 i (by simp [hi]) (by simp [hlen, hi])
      simpa using this
    obtain ⟨h1, h2, _, h4, h5, _⟩ :=
      lowerSortedMemChip_sound hSmall ramWidths[i] (memTraces[i]'(hlen ▸ hi)) hsatI
    exact ⟨h1, h2, h4, h5⟩
  dsimp only
  set tables := List.zipWith (fun w tr => (w, extractSortedMemRows w tr)) ramWidths memTraces
  have hFst : tables.map Prod.fst = ramWidths := by
    apply List.ext_getElem (by simp [tables, hlen])
    intro i hi1 _; simp [tables]
  have hValidAll : ∀ p ∈ tables, ValidSortedMemTable p.1 p.2 := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have hi' : i < ramWidths.length := by simp [tables, hlen] at hi; exact hi
    simp only [tables, List.getElem_zipWith]
    exact (hper i hi').2.1
  have hLenSum : (tables.map fun p => p.2.length).sum = (memTraces.map CircuitTrace.height).sum := by
    congr 1
    apply List.ext_getElem (by simp [tables, hlen])
    intro i hi1 _
    have hi' : i < ramWidths.length := by simp [tables, hlen] at hi1; exact hi1
    simp only [tables, List.getElem_map, List.getElem_zipWith]
    exact (hper i hi').1
  have hRamBus :
      restrictBus ramTag
        (List.zipWith inputLedger (ramWidths.map (lowerSortedMemChip (F := F))) memTraces).sum =
      -(Finsupp.mapDomain (encodeSortedRamTuple (F := F))
        ((sortedRamPullLedger tables).mapRange intCastAddHom intCastAddHom.map_zero)) := by
    rw [restrictBus_list_sum]
    unfold sortedRamPullLedger
    rw [mapRange_list_sum, mapDomain_list_sum]
    have hNegSum : ∀ (Ls : List (Ledger F)), -(Ls.sum) = (Ls.map fun L => -L).sum := by
      intro Ls
      induction Ls with
      | nil => simp
      | cons L rest ih => simp only [List.sum_cons, List.map_cons, neg_add, ih]
    rw [hNegSum, List.map_map, List.map_map, List.map_map]
    congr 1
    apply List.ext_getElem (by simp [tables, hlen])
    intro i hi1 _
    have hi' : i < ramWidths.length := by simp [tables, hlen] at hi1; exact hi1
    simp only [tables, List.getElem_map, List.getElem_zipWith, Function.comp_apply]
    exact (hper i hi').2.2.1
  have hR16Bus :
      restrictBus range16Tag
        (List.zipWith inputLedger (ramWidths.map (lowerSortedMemChip (F := F))) memTraces).sum =
      ((tables.flatMap fun p => extractSortedMemRange16Pushes p.2).map fun x =>
        Finsupp.single (encodeRange16Tuple x) (1 : F)).sum := by
    rw [restrictBus_list_sum, List.map_flatMap]
    have hsumFlat : ∀ {α : Type} (xs : List α) (f : α → List (Ledger F)),
        (xs.flatMap f).sum = (xs.map fun x => (f x).sum).sum := by
      intro α xs f
      induction xs with
      | nil => simp
      | cons x rest ih => simp [List.flatMap_cons, List.sum_append, ih]
    rw [hsumFlat]
    congr 1
    apply List.ext_getElem (by simp [tables, hlen])
    intro i hi1 _
    have hi' : i < ramWidths.length := by simp [tables, hlen] at hi1; exact hi1
    simp only [tables, List.getElem_map, List.getElem_zipWith]
    exact (hper i hi').2.2.2
  exact ⟨hFst, hValidAll, hLenSum, hRamBus, hR16Bus⟩

end MultiStarkSortedMemLowering

/-! ## 3. 2-Lookup `<SLICE_INIT:w>` Lowering & Soundness (`lowerSortedSliceInitChip`) -/

section MultiStarkSortedSliceInitLowering

variable {F : Type} [Field F]

/-- Lower the offloaded 2-lookup `<SLICE_INIT:w>` chip (`mainWidth = 7 + w`):
identical algebraic constraints to `MultiStark.lowerSliceInitChip w` (all 7 constraint
groups of `Slice.ValidSliceInitTable`), but ONLY 2 lookups:
- `pull` on `is_start`: `[sliceInitTag, w, cur_ts, rem, init..., cur_addr, cur_ts + rem]`,
- `push` on `active`: `[ramTag, w, cur_addr, cur_ts, 0, init...]` (`op = 0 = Alloc`).
ZERO `allocTag` lookup! -/
def lowerSortedSliceInitChip (w : Nat) : CircuitInput F :=
  let base := MultiStark.lowerSliceInitChip (F := F) w
  let active : AirExpr F := .main 0
  let isStart : AirExpr F := .main 1
  let curAddr : AirExpr F := .main 3
  let rem : AirExpr F := .main 4
  let curTs : AirExpr F := .main 5
  let initArgs := (List.range w).map fun j => AirExpr.main (7 + j)
  let sliceArgs : List (AirExpr F) :=
    [.const (sliceInitTag : F), .const (w : F), curTs, rem] ++
      initArgs ++ [curAddr, .add curTs rem]
  let ramArgs : List (AirExpr F) :=
    [.const (ramTag : F), .const (w : F), curAddr, curTs, .const (0 : F)] ++ initArgs
  { base with
    lookups := [
      AirLookup.pull isStart sliceArgs,
      AirLookup.push active ramArgs
    ] }

theorem lowerSortedSliceInitChip_constraints_eq (w : Nat) :
    (lowerSortedSliceInitChip (F := F) w).constraints =
      (MultiStark.lowerSliceInitChip (F := F) w).constraints := rfl

theorem lowerSortedSliceInitChip_sat_iff (w : Nat) (tr : CircuitTrace F) :
    InputAirSatisfied (lowerSortedSliceInitChip w) tr ↔
      InputAirSatisfied (MultiStark.lowerSliceInitChip w) tr := Iff.rfl

/-- Extract the 1-lookup sorted RAM `.alloc` tuples emitted by active rows of `<SLICE_INIT:w>`. -/
def sliceInitSortedRamTuples [DecidableEq F] (w : Nat) (rows : List (Slice.SliceInitRow F)) :
    List (SortedRamTuple F) :=
  rows.filterMap fun r =>
    if r.active = 1 then some (w, r.curAddr, r.curTs, .alloc, r.init) else none

theorem sliceInitSortedRamTuples_eq_map [DecidableEq F] (w : Nat)
    (rows : List (Slice.SliceInitRow F)) :
    sliceInitSortedRamTuples w rows =
      (Slice.sliceInitRamEvents w rows).map fun t => (t.1, t.2.1, t.2.2.1, .alloc, t.2.2.2) := by
  induction rows with
  | nil => rfl
  | cons r rest ih =>
      simp only [sliceInitSortedRamTuples, Slice.sliceInitRamEvents, List.filterMap_cons] at ih ⊢
      by_cases h1 : r.active = 1 <;> simp [h1, ih]

/-- **`<SLICE_INIT:w>` (2-Lookup) Soundness (`lowerSortedSliceInitChip_sound`):**
Given any `CircuitTrace F` satisfying `InputAirSatisfied (lowerSortedSliceInitChip w) tr`:
1. `rows := extractSliceInitRows w tr` has `rows.length = tr.height` and satisfies
   `Slice.ValidSliceInitTable w rows`;
2. `inputLedger (lowerSortedSliceInitChip w) tr` equals the exact sum of `SLICE_INIT` pulls
   over `Slice.sliceInitCalls w rows` and 1-lookup `RAM` `op = 0` pushes over
   `sliceInitSortedRamTuples w rows` (ZERO `ALLOC` bus activity). -/
theorem lowerSortedSliceInitChip_sound [DecidableEq F] (w : Nat) (tr : CircuitTrace F)
    (hsat : InputAirSatisfied (lowerSortedSliceInitChip w) tr) :
    let rows := extractSliceInitRows w tr
    rows.length = tr.height ∧
    Slice.ValidSliceInitTable w rows ∧
    inputLedger (lowerSortedSliceInitChip w) tr =
      ((Slice.sliceInitCalls w rows).map fun c =>
        Finsupp.single (encodeSliceInitCall c) (-1 : F)).sum +
      ((sliceInitSortedRamTuples w rows).map fun t =>
        Finsupp.single (encodeSortedRamTuple t) (1 : F)).sum := by
  obtain ⟨hLen, hTab, _⟩ := MultiStark.lowerSliceInitChip_sound w tr hsat
  have hRowLed : ∀ r < tr.height,
      let row := toSliceInitRow w tr r
      inputRowLedger (lowerSortedSliceInitChip w) tr r =
        (if row.isStart = 1 then
          Finsupp.single (encodeSliceInitCall
            { width := w, tStart := row.curTs, len := row.rem, init := row.init,
              base := row.curAddr, tOut := row.curTs + row.rem }) (-1 : F)
         else 0) +
        (if row.active = 1 then
          Finsupp.single (encodeSortedRamTuple (w, row.curAddr, row.curTs, .alloc, row.init)) (1 : F)
         else 0) := by
    intro r hr
    have hMem : toSliceInitRow w tr r ∈ extractSliceInitRows w tr :=
      List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩
    have hAct01 : tr.mainRow r 0 = 0 ∨ tr.mainRow r 0 = 1 := by
      have hb := hTab.row_active_bool _ hMem
      exact eq_zero_or_one_of_mul_sub_one (by dsimp [toSliceInitRow] at hb; linear_combination -hb)
    have hSt01 : tr.mainRow r 1 = 0 ∨ tr.mainRow r 1 = 1 := by
      have hb := hTab.row_isStart_bool _ hMem
      exact eq_zero_or_one_of_mul_sub_one (by dsimp [toSliceInitRow] at hb; linear_combination -hb)
    dsimp only
    unfold inputRowLedger lowerSortedSliceInitChip
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hL0 : airLookupLedger tr r
        (AirLookup.pull (.main 1)
          ([.const (sliceInitTag : F), .const (w : F), .main 5, .main 4] ++
            ((List.range w).map fun j => AirExpr.main (7 + j)) ++
            [.main 3, .add (.main 5) (.main 4)])) =
        if (toSliceInitRow w tr r).isStart = 1 then
          Finsupp.single (encodeSliceInitCall
            { width := w, tStart := (toSliceInitRow w tr r).curTs,
              len := (toSliceInitRow w tr r).rem, init := (toSliceInitRow w tr r).init,
              base := (toSliceInitRow w tr r).curAddr,
              tOut := (toSliceInitRow w tr r).curTs + (toSliceInitRow w tr r).rem }) (-1 : F)
        else 0 := by
      rcases hSt01 with h0 | h1
      · simp [airLookupLedger, AirLookup.pull, CircuitTrace.evalExpr, AirExpr.eval,
          toSliceInitRow, h0]
      · simp only [airLookupLedger, AirLookup.pull, encodeSliceInitCall, toSliceInitRow,
          CircuitTrace.evalExpr, AirExpr.eval, h1, ↓reduceIte, List.map_append, List.map_cons,
          List.map_nil, List.map_map, Function.comp_def, List.cons_append, List.nil_append]
    have hL1 : airLookupLedger tr r
        (AirLookup.push (.main 0)
          ([.const (ramTag : F), .const (w : F), .main 3, .main 5, .const (0 : F)] ++
            ((List.range w).map fun j => AirExpr.main (7 + j)))) =
        if (toSliceInitRow w tr r).active = 1 then
          Finsupp.single (encodeSortedRamTuple
            (w, (toSliceInitRow w tr r).curAddr, (toSliceInitRow w tr r).curTs,
              .alloc, (toSliceInitRow w tr r).init)) (1 : F)
        else 0 := by
      rcases hAct01 with h0 | h1
      · simp [airLookupLedger, AirLookup.push, CircuitTrace.evalExpr, AirExpr.eval,
          toSliceInitRow, h0]
      · simp only [airLookupLedger, AirLookup.push, encodeSortedRamTuple, opCode, Nat.cast_zero,
          toSliceInitRow, CircuitTrace.evalExpr, AirExpr.eval, h1, ↓reduceIte, List.map_append,
          List.map_cons, List.map_nil, List.map_map, Function.comp_def, List.cons_append,
          List.nil_append]
    rw [hL0, hL1]
  have hLed : inputLedger (lowerSortedSliceInitChip w) tr =
      ((Slice.sliceInitCalls w (extractSliceInitRows w tr)).map fun c =>
        Finsupp.single (encodeSliceInitCall c) (-1 : F)).sum +
      ((sliceInitSortedRamTuples w (extractSliceInitRows w tr)).map fun t =>
        Finsupp.single (encodeSortedRamTuple t) (1 : F)).sum := by
    unfold inputLedger extractSliceInitRows
    have haux : ∀ (rs : List Nat), (∀ r ∈ rs, r < tr.height) →
        (rs.map (inputRowLedger (lowerSortedSliceInitChip w) tr)).sum =
        ((Slice.sliceInitCalls w (rs.map (toSliceInitRow w tr))).map fun c =>
          Finsupp.single (encodeSliceInitCall c) (-1 : F)).sum +
        ((sliceInitSortedRamTuples w (rs.map (toSliceInitRow w tr))).map fun t =>
          Finsupp.single (encodeSortedRamTuple t) (1 : F)).sum := by
      intro rs hrs
      induction rs with
      | nil => simp [Slice.sliceInitCalls, sliceInitSortedRamTuples]
      | cons r rest ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [hRowLed r (hrs r List.mem_cons_self),
            ih (fun x hx => hrs x (List.mem_cons_of_mem _ hx))]
          simp only [Slice.sliceInitCalls, sliceInitSortedRamTuples, List.filterMap_cons]
          split_ifs <;> simp <;> abel
    exact haux (List.range tr.height) (fun r hr => List.mem_range.mp hr)
  exact ⟨hLen, hTab, hLed⟩

/-- Compiled/retuned corollary of `lowerSortedSliceInitChip_sound`. -/
theorem lowerSortedSliceInitChip_sound_compiled [DecidableEq F]
    (w logBlowup extDegree : Nat) (tr : CircuitTrace F)
    (hsat : CircuitAirSatisfied (compileRetune logBlowup extDegree (lowerSortedSliceInitChip w)) tr) :
    let rows := extractSliceInitRows w tr
    rows.length = tr.height ∧
    Slice.ValidSliceInitTable w rows ∧
    circuitLedger (compileRetune logBlowup extDegree (lowerSortedSliceInitChip w)) tr =
      ((Slice.sliceInitCalls w rows).map fun c =>
        Finsupp.single (encodeSliceInitCall c) (-1 : F)).sum +
      ((sliceInitSortedRamTuples w rows).map fun t =>
        Finsupp.single (encodeSortedRamTuple t) (1 : F)).sum := by
  have hsat' := (compileRetune_airSatisfied_iff (lowerSortedSliceInitChip w)
    logBlowup extDegree tr).mp hsat
  rw [compileRetune_ledger_eq]
  exact lowerSortedSliceInitChip_sound w tr hsat'

/-- Unconditional bus support of `inputLedger (lowerSortedSliceInitChip w) tr`:
ONLY `{sliceInitTag, ramTag}` (ZERO `allocTag`!). -/
theorem lowerSortedSliceInitChip_ledger_support [DecidableEq F] (w : Nat) (tr : CircuitTrace F) :
    ∀ t, inputLedger (lowerSortedSliceInitChip w) tr t ≠ 0 →
      t.head? = some (sliceInitTag : F) ∨ t.head? = some (ramTag : F) := by
  intro t ht
  unfold inputLedger inputRowLedger at ht
  simp only [Tiling.System.ledger_list_sum, List.map_map] at ht
  obtain ⟨v, hv, hne⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum ht
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hv
  simp only [Function.comp_apply, Tiling.System.ledger_list_sum, List.map_map] at hne
  obtain ⟨v2, hv2, hne2⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum hne
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv2
  simp only [Function.comp_apply, lowerSortedSliceInitChip, List.mem_cons, List.not_mem_nil,
    or_false] at hl hne2
  rcases hl with rfl | rfl
  · simp only [airLookupLedger, AirLookup.pull, Finsupp.single_apply] at hne2
    split at hne2
    · rename_i heq; rw [← heq]; exact Or.inl (by simp [CircuitTrace.evalExpr, AirExpr.eval])
    · exact absurd rfl hne2
  · simp only [airLookupLedger, AirLookup.push, Finsupp.single_apply] at hne2
    split at hne2
    · rename_i heq; rw [← heq]; exact Or.inr (by simp [CircuitTrace.evalExpr, AirExpr.eval])
    · exact absurd rfl hne2

/-- Per-bus projections of `inputLedger (lowerSortedSliceInitChip w) tr` onto `sliceInitTag`
and `ramTag`. -/
theorem lowerSortedSliceInitChip_ledger_buses [DecidableEq F]
    (hSmall : OfflineRam.SmallCast F 7) (w : Nat) (tr : CircuitTrace F)
    (hsat : InputAirSatisfied (lowerSortedSliceInitChip w) tr) :
    let rows := extractSliceInitRows w tr
    let L := inputLedger (lowerSortedSliceInitChip w) tr
    restrictBus sliceInitTag L =
      ((Slice.sliceInitCalls w rows).map fun c =>
        Finsupp.single (encodeSliceInitCall c) (-1 : F)).sum ∧
    restrictBus ramTag L =
      ((sliceInitSortedRamTuples w rows).map fun t =>
        Finsupp.single (encodeSortedRamTuple t) (1 : F)).sum := by
  dsimp only
  obtain ⟨_, _, hLed⟩ := lowerSortedSliceInitChip_sound w tr hsat
  set rows := extractSliceInitRows w tr
  set Lsi : Ledger F :=
    ((Slice.sliceInitCalls w rows).map fun c =>
      Finsupp.single (encodeSliceInitCall c) (-1 : F)).sum
  set Lra : Ledger F :=
    ((sliceInitSortedRamTuples w rows).map fun t =>
      Finsupp.single (encodeSortedRamTuple t) (1 : F)).sum
  have hSuppSi : ∀ t, Lsi t ≠ 0 → t.head? = some (sliceInitTag : F) := by
    intro t ht
    simp only [Lsi, Tiling.System.ledger_list_sum, List.map_map] at ht
    obtain ⟨v, hv, hne⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum ht
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hv
    simp only [Function.comp_apply, Finsupp.single_apply] at hne
    split at hne
    · rename_i heq; rw [← heq]; rfl
    · exact absurd rfl hne
  have hSuppRa : ∀ t, Lra t ≠ 0 → t.head? = some (ramTag : F) := by
    intro t ht
    simp only [Lra, Tiling.System.ledger_list_sum, List.map_map] at ht
    obtain ⟨v, hv, hne⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum ht
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hv
    simp only [Function.comp_apply, Finsupp.single_apply] at hne
    split at hne
    · rename_i heq; rw [← heq]; rfl
    · exact absurd rfl hne
  rw [hLed]
  refine ⟨?_, ?_⟩
  · rw [restrictBus_add,
      restrictBus_eq_self_of_support sliceInitTag hSuppSi,
      restrictBus_eq_zero_of_disjoint sliceInitTag fun t ht hEq => by
        rw [hSuppRa t ht] at hEq
        exact (ramTag_ne_sliceInitTag hSmall) (Option.some.inj hEq),
      add_zero]
  · rw [restrictBus_add,
      restrictBus_eq_zero_of_disjoint ramTag fun t ht hEq => by
        rw [hSuppSi t ht] at hEq
        exact (ramTag_ne_sliceInitTag hSmall).symm (Option.some.inj hEq),
      restrictBus_eq_self_of_support ramTag hSuppRa,
      zero_add]

/-- Multi-width 2-lookup `<SLICE_INIT:w>` soundness across `sliceWidths`. -/
theorem lowerSortedSliceInitChips_sound [DecidableEq F]
    (hSmall : OfflineRam.SmallCast F 7)
    (sliceWidths : List Nat) (sliceInitTraces : List (CircuitTrace F))
    (hsat : List.Forall₂ InputAirSatisfied
      (sliceWidths.map (lowerSortedSliceInitChip (F := F))) sliceInitTraces) :
    let allCalls := (List.zipWith (fun w tr => Slice.sliceInitCalls w (extractSliceInitRows w tr))
      sliceWidths sliceInitTraces).flatten
    let allRam := (List.zipWith (fun w tr => sliceInitSortedRamTuples w (extractSliceInitRows w tr))
      sliceWidths sliceInitTraces).flatten
    let L := (List.zipWith inputLedger
      (sliceWidths.map (lowerSortedSliceInitChip (F := F))) sliceInitTraces).sum
    (∀ i (hi : i < sliceWidths.length),
      Slice.ValidSliceInitTable sliceWidths[i]
        (extractSliceInitRows sliceWidths[i] (sliceInitTraces[i]'(by
          have h := hsat.length_eq; simp at h; omega)))) ∧
    restrictBus sliceInitTag L =
      (allCalls.map fun c => Finsupp.single (encodeSliceInitCall c) (-1 : F)).sum ∧
    restrictBus ramTag L =
      (allRam.map fun t => Finsupp.single (encodeSortedRamTuple t) (1 : F)).sum := by
  have hlen : sliceInitTraces.length = sliceWidths.length := by
    have := hsat.length_eq; simpa using this.symm
  have hper : ∀ i (hi : i < sliceWidths.length),
      let w := sliceWidths[i]
      let tr := sliceInitTraces[i]'(hlen ▸ hi)
      let rows := extractSliceInitRows w tr
      Slice.ValidSliceInitTable w rows ∧
      restrictBus sliceInitTag (inputLedger (lowerSortedSliceInitChip w) tr) =
        ((Slice.sliceInitCalls w rows).map fun c =>
          Finsupp.single (encodeSliceInitCall c) (-1 : F)).sum ∧
      restrictBus ramTag (inputLedger (lowerSortedSliceInitChip w) tr) =
        ((sliceInitSortedRamTuples w rows).map fun t =>
          Finsupp.single (encodeSortedRamTuple t) (1 : F)).sum := by
    intro i hi
    have hsatI : InputAirSatisfied (lowerSortedSliceInitChip (F := F) sliceWidths[i])
        (sliceInitTraces[i]'(hlen ▸ hi)) := by
      have := (List.forall₂_iff_get.mp hsat).2 i (by simp [hi]) (by simp [hlen, hi])
      simpa using this
    exact ⟨(lowerSortedSliceInitChip_sound _ _ hsatI).2.1,
      lowerSortedSliceInitChip_ledger_buses hSmall _ _ hsatI⟩
  dsimp only
  refine ⟨fun i hi => (hper i hi).1, ?_, ?_⟩
  · rw [restrictBus_list_sum, List.map_flatten, List.sum_flatten]
    congr 1
    apply List.ext_getElem (by simp [hlen])
    intro i hi1 _
    have hi : i < sliceWidths.length := by simp [hlen] at hi1; exact hi1
    simp only [List.getElem_map, List.getElem_zipWith]
    exact (hper i hi).2.1
  · rw [restrictBus_list_sum, List.map_flatten, List.sum_flatten]
    congr 1
    apply List.ext_getElem (by simp [hlen])
    intro i hi1 _
    have hi : i < sliceWidths.length := by simp [hlen] at hi1; exact hi1
    simp only [List.getElem_map, List.getElem_zipWith]
    exact (hper i hi).2.2

/-- Exact Goldilocks segment specification for 2-lookup `lowerSortedSliceInitChip`. -/
theorem extractSortedSliceSegmentsGF_spec (w : Nat)
    (tr : CircuitTrace Aiur.Library.U32.Goldilocks.F)
    (hsat : InputAirSatisfied (lowerSortedSliceInitChip w) tr)
    (hH : tr.height + 2 ≤ Aiur.Library.U32.Goldilocks.modulus) :
    let rows := extractSliceInitRows w tr
    let segs := extractSliceSegmentsGF w tr
    Slice.ValidSliceInitTable w rows ∧
    (∀ s ∈ segs, s.width = w ∧ 1 ≤ s.len ∧ s.len ≤ tr.height ∧
      (s.len : Aiur.Library.U32.Goldilocks.F) ≠ 0 ∧ s.init.length = w) ∧
    (segs.map (·.len)).sum ≤ tr.height ∧
    Slice.sliceInitCalls w rows = segs.map (fun s =>
      { width := w, tStart := s.tStart, len := (s.len : Aiur.Library.U32.Goldilocks.F),
        init := s.init, base := s.base,
        tOut := s.tStart + (s.len : Aiur.Library.U32.Goldilocks.F) }) ∧
    sliceInitSortedRamTuples w rows = segs.flatMap (fun s =>
      (List.range s.len).map fun (k : Nat) =>
        (w, s.base + (k : Aiur.Library.U32.Goldilocks.F),
          s.tStart + (k : Aiur.Library.U32.Goldilocks.F),
          OfflineRam.RamOpKind.alloc, s.init)) := by
  obtain ⟨hTab, hSegs, hSum, hCalls, _, hRam⟩ :=
    MultiStark.extractSliceSegmentsGF_spec w tr hsat hH
  refine ⟨hTab, hSegs, hSum, hCalls, ?_⟩
  rw [sliceInitSortedRamTuples_eq_map, hRam, List.map_flatMap]
  apply List.flatMap_congr
  intro s _
  simp [List.map_map, Function.comp_def]

end MultiStarkSortedSliceInitLowering

/-! ## 4. Offloaded 1-Lookup Function Chip IR (`SortedMutChip`) & System Lowering (`lowerSortedMutSystem`) -/

section SortedMutChipAndSystemLowering

/-- Offloaded 1-lookup symbolic RAM operation emitted by a function chip.
Carries ZERO `prevTs` and ZERO `oldValue`! -/
structure SortedRamOp (F : Type) where
  kind : RamOpKind
  width : Nat
  address : ArithExpr F
  curTs : ArithExpr F
  value : MutWireValue (ArithExpr F)
  enable : ArithExpr F
  deriving Repr, BEq

def SortedRamOp.inBounds {F : Type} (numVars : Nat) (op : SortedRamOp F) : Bool :=
  op.address.inBounds numVars &&
  op.curTs.inBounds numVars &&
  op.value.words.all (ArithExpr.inBounds numVars) &&
  op.enable.inBounds numVars

/-- Concrete evaluated 1-lookup RAM operation under a row assignment. -/
structure SortedRamOpEval (F : Type) where
  kind : RamOpKind
  width : Nat
  address : F
  curTs : F
  value : MutWireValue F
  deriving Repr, DecidableEq

def SortedRamOp.eval {F : Type} [Field F] (op : SortedRamOp F) (a : Var → F) :
    SortedRamOpEval F :=
  { kind := op.kind
    width := op.width
    address := op.address.denote a
    curTs := op.curTs.denote a
    value := op.value.map (ArithExpr.denote a) }

def activateSortedRamOp {F : Type} [Field F] (sel : Var) (op : SortedRamOp F) :
    SortedRamOp F :=
  { op with enable := activatePoly sel op.enable }

/-- Chronological event tree for an offloaded 1-lookup mutable function chip. -/
inductive SortedMutEvent (F : Type) where
  | ram (op : SortedRamOp F)
  | call (send : MutSend F)
  | sliceInit (op : SliceInitOp F)
  | choice (arms : List (ArithExpr F × List (SortedMutEvent F)))
  deriving Repr, BEq

mutual
  def SortedMutEvent.inBounds {F : Type} (numVars : Nat) : SortedMutEvent F → Bool
    | .ram op => op.inBounds numVars
    | .call send => send.inBounds numVars && send.timing.isSome
    | .sliceInit op => op.inBounds numVars
    | .choice arms => SortedMutEvent.armsInBounds numVars arms
  termination_by e => sizeOf e

  def SortedMutEvent.listInBounds {F : Type} (numVars : Nat) : List (SortedMutEvent F) → Bool
    | [] => true
    | e :: es => e.inBounds numVars && SortedMutEvent.listInBounds numVars es
  termination_by es => sizeOf es

  def SortedMutEvent.armsInBounds {F : Type} (numVars : Nat) :
      List (ArithExpr F × List (SortedMutEvent F)) → Bool
    | [] => true
    | (sel, evs) :: rest =>
        sel.inBounds numVars && SortedMutEvent.listInBounds numVars evs &&
          SortedMutEvent.armsInBounds numVars rest
  termination_by arms => sizeOf arms
end

mutual
  def SortedMutEvent.activeStepsOf {F : Type} [Field F] [DecidableEq F] (a : Var → F) :
      SortedMutEvent F → List (Telescoping.MutStep (MutCallPayload F) F)
    | .ram op => if op.enable.denote a = 1 then [.ramTick (op.curTs.denote a)] else []
    | .call send =>
        if send.enable.denote a = 1 then
          match send.callClaim? a with
          | some c => [.mutCall c]
          | none => []
        else []
    | .sliceInit op =>
        if op.enable.denote a = 1 then [.mutCall (op.callClaim a)] else []
    | .choice arms => SortedMutEvent.activeStepsArms a arms
  termination_by e => sizeOf e

  def SortedMutEvent.activeSteps {F : Type} [Field F] [DecidableEq F] (a : Var → F) :
      List (SortedMutEvent F) → List (Telescoping.MutStep (MutCallPayload F) F)
    | [] => []
    | e :: es => e.activeStepsOf a ++ SortedMutEvent.activeSteps a es
  termination_by es => sizeOf es

  def SortedMutEvent.activeStepsArms {F : Type} [Field F] [DecidableEq F] (a : Var → F) :
      List (ArithExpr F × List (SortedMutEvent F)) →
      List (Telescoping.MutStep (MutCallPayload F) F)
    | [] => []
    | (sel, evs) :: rest =>
        (if sel.denote a = 1 then SortedMutEvent.activeSteps a evs else []) ++
          SortedMutEvent.activeStepsArms a rest
  termination_by arms => sizeOf arms
end

mutual
  def SortedMutEvent.activeRamOpsOf {F : Type} [Field F] [DecidableEq F] (a : Var → F) :
      SortedMutEvent F → List (SortedRamOp F)
    | .ram op => if op.enable.denote a = 1 then [op] else []
    | .call _ => []
    | .sliceInit _ => []
    | .choice arms => SortedMutEvent.activeRamOpsArms a arms
  termination_by e => sizeOf e

  def SortedMutEvent.activeRamOps {F : Type} [Field F] [DecidableEq F] (a : Var → F) :
      List (SortedMutEvent F) → List (SortedRamOp F)
    | [] => []
    | e :: es => e.activeRamOpsOf a ++ SortedMutEvent.activeRamOps a es
  termination_by es => sizeOf es

  def SortedMutEvent.activeRamOpsArms {F : Type} [Field F] [DecidableEq F] (a : Var → F) :
      List (ArithExpr F × List (SortedMutEvent F)) → List (SortedRamOp F)
    | [] => []
    | (sel, evs) :: rest =>
        (if sel.denote a = 1 then SortedMutEvent.activeRamOps a evs else []) ++
          SortedMutEvent.activeRamOpsArms a rest
  termination_by arms => sizeOf arms
end

mutual
  def SortedMutEvent.activeSliceInitsOf {F : Type} [Field F] [DecidableEq F] (a : Var → F) :
      SortedMutEvent F → List (SliceInitOp F)
    | .ram _ => []
    | .call _ => []
    | .sliceInit op => if op.enable.denote a = 1 then [op] else []
    | .choice arms => SortedMutEvent.activeSliceInitsArms a arms
  termination_by e => sizeOf e

  def SortedMutEvent.activeSliceInits {F : Type} [Field F] [DecidableEq F] (a : Var → F) :
      List (SortedMutEvent F) → List (SliceInitOp F)
    | [] => []
    | e :: es => e.activeSliceInitsOf a ++ SortedMutEvent.activeSliceInits a es
  termination_by es => sizeOf es

  def SortedMutEvent.activeSliceInitsArms {F : Type} [Field F] [DecidableEq F] (a : Var → F) :
      List (ArithExpr F × List (SortedMutEvent F)) → List (SliceInitOp F)
    | [] => []
    | (sel, evs) :: rest =>
        (if sel.denote a = 1 then SortedMutEvent.activeSliceInits a evs else []) ++
          SortedMutEvent.activeSliceInitsArms a rest
  termination_by arms => sizeOf arms
end

mutual
  def SortedMutEvent.activate {F : Type} [Field F] (sel : Var) :
      SortedMutEvent F → SortedMutEvent F
    | .ram op => .ram (activateSortedRamOp sel op)
    | .call send => .call (activateSend sel send)
    | .sliceInit op => .sliceInit (activateSliceInitOp sel op)
    | .choice arms => .choice (SortedMutEvent.activateArms sel arms)
  termination_by e => sizeOf e

  def SortedMutEvent.activateList {F : Type} [Field F] (sel : Var) :
      List (SortedMutEvent F) → List (SortedMutEvent F)
    | [] => []
    | e :: es => e.activate sel :: SortedMutEvent.activateList sel es
  termination_by es => sizeOf es

  def SortedMutEvent.activateArms {F : Type} [Field F] (sel : Var) :
      List (ArithExpr F × List (SortedMutEvent F)) →
      List (ArithExpr F × List (SortedMutEvent F))
    | [] => []
    | (armSel, evs) :: rest =>
        (activatePoly sel armSel, SortedMutEvent.activateList sel evs) ::
          SortedMutEvent.activateArms sel rest
  termination_by arms => sizeOf arms
end

mutual
  def SortedMutEvent.enables {F : Type} : SortedMutEvent F → List (ArithExpr F)
    | .ram op => [op.enable]
    | .call send => [send.enable]
    | .sliceInit op => [op.enable]
    | .choice arms => SortedMutEvent.armsEnables arms
  termination_by e => sizeOf e

  def SortedMutEvent.listEnables {F : Type} : List (SortedMutEvent F) → List (ArithExpr F)
    | [] => []
    | e :: es => e.enables ++ SortedMutEvent.listEnables es
  termination_by es => sizeOf es

  def SortedMutEvent.armsEnables {F : Type} :
      List (ArithExpr F × List (SortedMutEvent F)) → List (ArithExpr F)
    | [] => []
    | (armSel, evs) :: rest =>
        armSel :: SortedMutEvent.listEnables evs ++ SortedMutEvent.armsEnables rest
  termination_by arms => sizeOf arms
end

mutual
  theorem SortedMutEvent.activeStepsOf_ramTicks {F : Type} [Field F] [DecidableEq F] (a : Var → F)
      (e : SortedMutEvent F) :
      (e.activeStepsOf a).filterMap Telescoping.MutStep.ramTimestamp? =
        (e.activeRamOpsOf a).map (fun op => op.curTs.denote a) := by
    cases e with
    | ram op =>
        simp only [SortedMutEvent.activeStepsOf, SortedMutEvent.activeRamOpsOf]
        split <;> simp [Telescoping.MutStep.ramTimestamp?]
    | call send =>
        simp only [SortedMutEvent.activeStepsOf, SortedMutEvent.activeRamOpsOf]
        split
        · cases send.callClaim? a <;> simp [Telescoping.MutStep.ramTimestamp?]
        · simp
    | sliceInit op =>
        simp only [SortedMutEvent.activeStepsOf, SortedMutEvent.activeRamOpsOf]
        split <;> simp [Telescoping.MutStep.ramTimestamp?]
    | choice arms =>
        simp only [SortedMutEvent.activeStepsOf, SortedMutEvent.activeRamOpsOf]
        exact SortedMutEvent.activeStepsArms_ramTicks a arms
  termination_by sizeOf e

  theorem SortedMutEvent.activeSteps_ramTicks {F : Type} [Field F] [DecidableEq F] (a : Var → F)
      (es : List (SortedMutEvent F)) :
      (SortedMutEvent.activeSteps a es).filterMap Telescoping.MutStep.ramTimestamp? =
        (SortedMutEvent.activeRamOps a es).map (fun op => op.curTs.denote a) := by
    cases es with
    | nil => simp [SortedMutEvent.activeSteps, SortedMutEvent.activeRamOps]
    | cons e rest =>
        simp only [SortedMutEvent.activeSteps, SortedMutEvent.activeRamOps,
          List.filterMap_append, List.map_append]
        rw [SortedMutEvent.activeStepsOf_ramTicks, SortedMutEvent.activeSteps_ramTicks]
  termination_by sizeOf es

  theorem SortedMutEvent.activeStepsArms_ramTicks {F : Type} [Field F] [DecidableEq F] (a : Var → F)
      (arms : List (ArithExpr F × List (SortedMutEvent F))) :
      (SortedMutEvent.activeStepsArms a arms).filterMap Telescoping.MutStep.ramTimestamp? =
        (SortedMutEvent.activeRamOpsArms a arms).map (fun op => op.curTs.denote a) := by
    match arms with
    | [] => simp [SortedMutEvent.activeStepsArms, SortedMutEvent.activeRamOpsArms]
    | (sel, evs) :: rest =>
        simp only [SortedMutEvent.activeStepsArms, SortedMutEvent.activeRamOpsArms,
          List.filterMap_append, List.map_append]
        rw [SortedMutEvent.activeStepsArms_ramTicks a rest]
        split
        · rw [SortedMutEvent.activeSteps_ramTicks a evs]
        · simp
  termination_by sizeOf arms
end

/-- An offloaded 1-lookup Mutable Aiur function chip:
ZERO `tsChecks`, ZERO `prevTs`, ZERO `oldValue`, ZERO `ALLOC` lookups! -/
structure SortedMutChip (F : Type) where
  name : String
  isMutable : Bool
  inputs : List (MutWireValue Var)
  output : MutWireValue (ArithExpr F)
  tIn : Option Var := none
  tOut : Option (ArithExpr F) := none
  numVars : Nat
  constraints : List (Constraint F) := []
  sends : List (MutSend F) := []
  memory : List (MutMemoryLookup F) := []
  ramOps : List (SortedRamOp F) := []
  rangeChecks : List (Range48Check F) := []
  sliceInits : List (SliceInitOp F) := []
  events : List (SortedMutEvent F) := []
  deriving Repr

/-- Whether `chip` uses fixed receive multiplicity `active` (no free `mult_col`). -/
def SortedMutChip.usesFixedActiveReceive {F : Type} (chip : SortedMutChip F)
    (noMemoize : Bool) : Bool :=
  chip.isMutable || noMemoize

def SortedMutChip.wellFormed {F : Type} (chip : SortedMutChip F) : Bool :=
  (chip.inputs.flatMap MutWireValue.words).all (· < chip.numVars) &&
  chip.output.words.all (ArithExpr.inBounds chip.numVars) &&
  (match chip.isMutable, chip.tIn, chip.tOut with
   | true, some v, some e => decide (v < chip.numVars) && e.inBounds chip.numVars
   | false, none, none =>
       chip.ramOps.isEmpty && chip.sliceInits.isEmpty &&
       chip.events.isEmpty && chip.sends.all (fun s => s.timing.isNone)
   | _, _, _ => false) &&
  chip.constraints.all (ArithExpr.inBounds chip.numVars) &&
  chip.sends.all (MutSend.inBounds chip.numVars) &&
  chip.memory.all (MutMemoryLookup.inBounds chip.numVars) &&
  chip.ramOps.all (SortedRamOp.inBounds chip.numVars) &&
  chip.rangeChecks.all (Range48Check.inBounds chip.numVars) &&
  chip.sliceInits.all (SliceInitOp.inBounds chip.numVars) &&
  SortedMutEvent.listInBounds chip.numVars chip.events

/-- All enable / arm-selector polynomials guarded by `(1 - active) * g = 0` under activation. -/
def SortedMutChip.activationGuards {F : Type} [Field F] (chip : SortedMutChip F) :
    List (ArithExpr F) :=
  let sel := chip.numVars
  (chip.sends.map fun s => activatePoly sel s.enable) ++
  (chip.memory.map fun m => activatePoly sel m.enable) ++
  (chip.ramOps.map fun op => activatePoly sel op.enable) ++
  (chip.rangeChecks.map fun rc => activatePoly sel rc.enable) ++
  (chip.sliceInits.map fun op => activatePoly sel op.enable) ++
  (SortedMutEvent.listEnables chip.events).map (activatePoly sel)

/-- Activation padding of a `SortedMutChip F` with selector column `chip.numVars`. -/
def SortedMutChip.activate {F : Type} [Field F] (chip : SortedMutChip F) :
    SortedMutChip F :=
  let sel := chip.numVars
  { name := chip.name
    isMutable := chip.isMutable
    inputs := chip.inputs
    output := chip.output
    tIn := chip.tIn
    tOut := chip.tOut
    numVars := chip.numVars + 1
    constraints :=
      booleanPoly sel ::
      chip.constraints.map (activatePoly sel) ++
      chip.activationGuards.map (silentPoly sel)
    sends := chip.sends.map (activateSend sel)
    memory := chip.memory.map (activateMemory sel)
    ramOps := chip.ramOps.map (activateSortedRamOp sel)
    rangeChecks := chip.rangeChecks.map (activateRangeCheck sel)
    sliceInits := chip.sliceInits.map (activateSliceInitOp sel)
    events := SortedMutEvent.activateList sel chip.events }

theorem SortedMutChip.activate_selector_boolean {F : Type} [Field F]
    {chip : SortedMutChip F} {a : Var → F}
    (hsat : Satisfies chip.activate.constraints a) :
    a chip.numVars = 0 ∨ a chip.numVars = 1 := by
  have h := hsat (booleanPoly chip.numVars) (by simp [SortedMutChip.activate])
  simp only [booleanPoly, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote] at h
  exact eq_zero_or_one_of_mul_sub_one h

theorem SortedMutChip.activate_guard_zero {F : Type} [Field F]
    {chip : SortedMutChip F} {a : Var → F}
    (hsat : Satisfies chip.activate.constraints a)
    (hinact : a chip.numVars = 0) {g : ArithExpr F} (hg : g ∈ chip.activationGuards) :
    g.denote a = 0 := by
  have h := hsat (silentPoly chip.numVars g) (by
    simp only [SortedMutChip.activate, List.mem_append, List.mem_map]
    exact Or.inr ⟨g, hg, rfl⟩)
  simpa [silentPoly, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, hinact] using h

theorem SortedMutChip.activate_active_constraints {F : Type} [Field F]
    {chip : SortedMutChip F} {a : Var → F}
    (hsat : Satisfies chip.activate.constraints a) (hact : a chip.numVars = 1) :
    Satisfies chip.constraints a := by
  intro p hp
  have h := hsat (activatePoly chip.numVars p) (by
    simp only [SortedMutChip.activate, List.cons_append, List.mem_cons, List.mem_append, List.mem_map]
    exact Or.inr (Or.inl ⟨p, hp, rfl⟩))
  simpa [activatePoly_active _ _ _ hact] using h

/-- Construct the `Telescoping.ActiveMutRow` of an assignment to a mutable `SortedMutChip F`. -/
def SortedMutChip.toActiveMutRowAssign {F : Type} [Field F] [DecidableEq F]
    (chip : SortedMutChip F) (a : Var → F) :
    Telescoping.ActiveMutRow (MutCallPayload F) F :=
  let payload : MutCallPayload F :=
    (chip.name,
     chip.inputs.map (MutWireValue.map a),
     chip.output.map (ArithExpr.denote a))
  let tInVal := match chip.tIn with | some v => a v | none => 0
  let tOutVal := match chip.tOut with | some e => e.denote a | none => 0
  { claim := ⟨payload, tInVal, tOutVal⟩
    steps := SortedMutEvent.activeSteps a chip.events }

/-- Offloaded 1-lookup Mutable Aiur system. -/
structure SortedMutSystem (F : Type) where
  chips : List (SortedMutChip F)
  enums : MutDeclarations := []
  tables : List (MutTable F) := []
  maps : List MutMapDecl := []
  noMemoize : Bool := false
  deriving Repr

variable {F : Type} [Field F]

/-- Lower one `SortedRamOp F` to its SINGLE Multi-STARK `RAM` push lookup:
`AirLookup.push (lowerPoly op.enable) [ramTag, width, addr, curTs, opCode kind, val_0..val_{w-1}]`. -/
def lowerSortedRamOp (op : SortedRamOp F) : AirLookup F :=
  AirLookup.push (lowerPoly op.enable)
    ([.const (ramTag : F), .const (op.width : F), lowerPoly op.address,
      lowerPoly op.curTs, .const (opCode op.kind.toOffline : F)] ++
      op.value.words.map lowerPoly)

/-- Receive lookup arguments of a `SortedMutChip F`. -/
def sortedMutChipReceiveArgs (callableId : String → Nat) (chip : SortedMutChip F) :
    List (AirExpr F) :=
  let inExprs := (chip.inputs.flatMap MutWireValue.words).map AirExpr.main
  let outExprs := chip.output.words.map lowerPoly
  match chip.isMutable, chip.tIn, chip.tOut with
  | true, some tInVar, some tOutExpr =>
      [.const (callTag : F), .const (callableId chip.name : F), .main tInVar] ++
        inExprs ++ [lowerPoly tOutExpr] ++ outExprs
  | _, _, _ =>
      [.const (callTag : F), .const (callableId chip.name : F)] ++
        inExprs ++ outExprs

/-- Lower an offloaded 1-lookup `SortedMutChip F` to a Multi-STARK `CircuitInput F`:
- 1 `RAM` push per `SortedRamOp` (ZERO `ALLOC`, ZERO `t_prev`, ZERO `old_val`, ZERO `tsChecks`!),
- `rangeChecks` pushed onto `range16Tag`,
- `sliceInits` pushed onto `sliceInitTag`. -/
def lowerSortedMutChip (callableId : String → Nat) (noMemoize : Bool) (chip : SortedMutChip F) :
    CircuitInput F :=
  let act := chip.activate
  let activationCol := chip.numVars
  let receiveArgs := sortedMutChipReceiveArgs callableId act
  let sendLookups := act.sends.map (lowerMutSend callableId)
  let romLookups := act.memory.map lowerMutRomAccess
  let ramLookups := act.ramOps.map lowerSortedRamOp
  let rangeLookups := act.rangeChecks.flatMap lowerRangeCheck
  let sliceInitLookups := act.sliceInits.map lowerSliceInitOp
  let baseConstraints := act.constraints.map lowerPoly
  if chip.usesFixedActiveReceive noMemoize then
    let receiveLookup := AirLookup.pull (.main activationCol) receiveArgs
    { name := chip.name
      mainWidth := chip.numVars + 1
      constraints := baseConstraints
      lookups := receiveLookup :: sendLookups ++ romLookups ++ ramLookups ++ rangeLookups ++
        sliceInitLookups
      lookupGroupSize := 1 }
  else
    let multCol := chip.numVars + 1
    let receiveLookup := AirLookup.pull (.main multCol) receiveArgs
    let paddingConstraint : AirExpr F :=
      .mul (.sub (.const (1 : F)) (.main activationCol)) (.main multCol)
    { name := chip.name
      mainWidth := chip.numVars + 2
      constraints := baseConstraints ++ [paddingConstraint]
      lookups := receiveLookup :: sendLookups ++ romLookups ++ ramLookups ++ rangeLookups ++
        sliceInitLookups
      lookupGroupSize := 1 }

/-- Assemble the complete lowered Multi-STARK circuit list for an offloaded `SortedMutSystem F`:
function chips + fixed tables + `<ROM:w>` + `<MEM_TRACE:w>` + 2-lookup `<SLICE_INIT:w>` +
`<RANGE16>`. ZERO `<ALLOC:w>` and ZERO `<RAM_FINAL:w>` circuits! -/
def lowerSortedMutSystem (callableId : String → Nat) (system : SortedMutSystem F)
    (romWidths ramWidths : List Nat) (sliceWidths : List Nat := [])
    (fixedMaps : List FixedMapMeta := []) (logBlowup : Nat := 2) : List (CircuitInput F) :=
  system.chips.map (lowerSortedMutChip callableId system.noMemoize) ++
    lowerFixedTables (F := F) fixedMaps logBlowup ++
    lowerRomCircuits (F := F) romWidths false ++
    ramWidths.map (lowerSortedMemChip (F := F)) ++
    sliceWidths.map (lowerSortedSliceInitChip (F := F)) ++
    [lowerRange16Chip (F := F)]

/-- Compiled and `lookup_groups::retune`-optimized Multi-STARK system for `SortedMutSystem F`. -/
def lowerSortedMutSystemCompiled [DecidableEq F] (callableId : String → Nat)
    (system : SortedMutSystem F) (romWidths ramWidths : List Nat)
    (sliceWidths : List Nat := []) (fixedMaps : List FixedMapMeta := [])
    (logBlowup : Nat := 2) (extDegree : Nat := goldilocksExtDegree) :
    List (CompiledCircuit F) :=
  (lowerSortedMutSystem callableId system romWidths ramWidths sliceWidths fixedMaps logBlowup).map
    (compileRetune logBlowup extDegree)

/-- Every `Range48Check` in `chip` has 3 limbs `[l0, l1, l2]` whose linear decomposition
is enforced by `chip.constraints`. -/
def SortedRangeChecksConstrained (chip : SortedMutChip F) : Prop :=
  ∀ rc ∈ chip.rangeChecks, ∃ l0 l1 l2 : Var,
    rc.limbs = [l0, l1, l2] ∧
    ArithExpr.mul rc.enable
      (.sub rc.value
        (.add (.add (.var l0) (.mul (.const ((2 ^ 16 : Nat) : F)) (.var l1)))
          (.mul (.const ((2 ^ 32 : Nat) : F)) (.var l2)))) ∈ chip.constraints

private theorem lowerSortedMutChip_satisfies_activate (callableId : String → Nat)
    (noMemoize : Bool) (chip : SortedMutChip F) (tr : CircuitTrace F) (r : Nat)
    (hsat : InputRowSatisfied (lowerSortedMutChip callableId noMemoize chip) tr r) :
    Satisfies chip.activate.constraints (tr.mainRow r) ∧
    (chip.usesFixedActiveReceive noMemoize = false →
      (1 - tr.mainRow r chip.numVars) * tr.mainRow r (chip.numVars + 1) = 0) := by
  constructor
  · intro p hp
    have hmem : lowerPoly p ∈ (lowerSortedMutChip callableId noMemoize chip).constraints := by
      unfold lowerSortedMutChip
      dsimp only
      split_ifs
      · exact List.mem_map.mpr ⟨p, hp, rfl⟩
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
    simpa only [evalExpr_lowerPoly] using hsat (lowerPoly p) hmem
  · intro hnotFixed
    have hmem : AirExpr.mul (.sub (.const (1 : F)) (.main chip.numVars))
        (.main (chip.numVars + 1)) ∈ (lowerSortedMutChip callableId noMemoize chip).constraints := by
      unfold lowerSortedMutChip
      simp [hnotFixed]
    simpa [CircuitTrace.evalExpr, AirExpr.eval] using hsat _ hmem

/-- **Offloaded Function Chip Row Soundness (`lowerSortedMutChip_row_sound`):**
Every row satisfies `active ∈ {0, 1}`, silent padding on `active = 0`, and on `active = 1`:
original `chip.constraints`, exact receive multiplicity `-1` under fixed-active receive,
and `Range48Check.Valid` from `<RANGE16>`. -/
theorem lowerSortedMutChip_row_sound [DecidableEq F]
    (callableId : String → Nat) (noMemoize : Bool) (chip : SortedMutChip F)
    (tr : CircuitTrace F) (r : Nat)
    (hsat : InputRowSatisfied (lowerSortedMutChip callableId noMemoize chip) tr r) :
    let w := tr.mainRow r
    (w chip.numVars = 0 ∨ w chip.numVars = 1) ∧
    (w chip.numVars = 0 →
      (∀ l ∈ (lowerSortedMutChip callableId noMemoize chip).lookups,
        tr.evalExpr r l.multiplicity = 0) ∧
      inputRowLedger (lowerSortedMutChip callableId noMemoize chip) tr r = 0) ∧
    (w chip.numVars = 1 →
      Satisfies chip.constraints w ∧
      (chip.usesFixedActiveReceive noMemoize = true →
        ∀ l, (lowerSortedMutChip callableId noMemoize chip).lookups.head? = some l →
          tr.evalExpr r l.multiplicity = -1) ∧
      (SortedRangeChecksConstrained chip →
        ∀ rc ∈ chip.rangeChecks,
          (rc.enable.denote w ≠ 0 → ∀ v ∈ rc.limbs, ∃ n : Nat, n < 2 ^ 16 ∧ w v = (n : F)) →
          rc.Valid w ∧ (rc.enable.denote w ≠ 0 → Slice.InRange48 F (rc.value.denote w)))) := by
  obtain ⟨hactSat, hpad⟩ := lowerSortedMutChip_satisfies_activate callableId noMemoize chip tr r hsat
  have hbool : tr.mainRow r chip.numVars = 0 ∨ tr.mainRow r chip.numVars = 1 :=
    SortedMutChip.activate_selector_boolean hactSat
  refine ⟨hbool, ?_, ?_⟩
  · intro hinact
    have hmultZero : ∀ l ∈ (lowerSortedMutChip callableId noMemoize chip).lookups,
        tr.evalExpr r l.multiplicity = 0 := by
      intro l hl
      have hguard : ∀ g ∈ chip.activationGuards, g.denote (tr.mainRow r) = 0 :=
        fun g hg => SortedMutChip.activate_guard_zero hactSat hinact hg
      unfold lowerSortedMutChip at hl
      dsimp only at hl
      have hbody : ∀ l' ∈ chip.activate.sends.map (lowerMutSend callableId) ++
          chip.activate.memory.map lowerMutRomAccess ++
          chip.activate.ramOps.map lowerSortedRamOp ++
          chip.activate.rangeChecks.flatMap lowerRangeCheck ++
          chip.activate.sliceInits.map lowerSliceInitOp,
          tr.evalExpr r l'.multiplicity = 0 := by
        intro l' hl'
        simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hl'
        rcases hl' with ((((⟨s, hs, rfl⟩ | ⟨m, hm, rfl⟩) | ⟨op, hop, rfl⟩) |
            ⟨rc, hrc, hlRc⟩) | ⟨op, hop, rfl⟩)
        · obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hs
          have hg : (activateSend chip.numVars s0).enable ∈ chip.activationGuards := by
            simp only [SortedMutChip.activationGuards, activateSend, List.mem_append, List.mem_map]
            exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨s0, hs0, rfl⟩))))
          simpa [lowerMutSend, AirLookup.push, evalExpr_lowerPoly] using hguard _ hg
        · obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
          have hg : (activateMemory chip.numVars m0).enable ∈ chip.activationGuards := by
            simp only [SortedMutChip.activationGuards, activateMemory, List.mem_append, List.mem_map]
            exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨m0, hm0, rfl⟩))))
          simpa [lowerMutRomAccess, AirLookup.push, evalExpr_lowerPoly] using hguard _ hg
        · obtain ⟨op0, hop0, rfl⟩ := List.mem_map.mp hop
          have hg : (activateSortedRamOp chip.numVars op0).enable ∈ chip.activationGuards := by
            simp only [SortedMutChip.activationGuards, activateSortedRamOp, List.mem_append,
              List.mem_map]
            exact Or.inl (Or.inl (Or.inl (Or.inr ⟨op0, hop0, rfl⟩)))
          simpa [lowerSortedRamOp, AirLookup.push, evalExpr_lowerPoly] using hguard _ hg
        · obtain ⟨rc0, hrc0, rfl⟩ := List.mem_map.mp hrc
          have hg : (activateRangeCheck chip.numVars rc0).enable ∈ chip.activationGuards := by
            simp only [SortedMutChip.activationGuards, activateRangeCheck, List.mem_append,
              List.mem_map]
            exact Or.inl (Or.inl (Or.inr ⟨rc0, hrc0, rfl⟩))
          obtain ⟨v, _, rfl⟩ := List.mem_map.mp hlRc
          simpa [AirLookup.push, evalExpr_lowerPoly] using hguard _ hg
        · obtain ⟨op0, hop0, rfl⟩ := List.mem_map.mp hop
          have hg : (activateSliceInitOp chip.numVars op0).enable ∈ chip.activationGuards := by
            simp only [SortedMutChip.activationGuards, activateSliceInitOp, List.mem_append,
              List.mem_map]
            exact Or.inl (Or.inr ⟨op0, hop0, rfl⟩)
          simpa [lowerSliceInitOp, AirLookup.push, evalExpr_lowerPoly] using hguard _ hg
      cases hfix : chip.usesFixedActiveReceive noMemoize with
      | true =>
          simp only [hfix, ↓reduceIte, List.cons_append, List.mem_cons] at hl
          rcases hl with rfl | hl'
          · simp [AirLookup.pull, CircuitTrace.evalExpr, AirExpr.eval, hinact]
          · exact hbody l hl'
      | false =>
          simp only [hfix, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.mem_cons] at hl
          rcases hl with rfl | hl'
          · have hm0 : tr.mainRow r (chip.numVars + 1) = 0 := by
              have hp := hpad hfix
              rw [hinact, sub_zero, one_mul] at hp
              exact hp
            simp [AirLookup.pull, CircuitTrace.evalExpr, AirExpr.eval, hm0]
          · exact hbody l hl'
    refine ⟨hmultZero, ?_⟩
    unfold inputRowLedger
    apply List.sum_eq_zero
    intro L hL
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hL
    simp [airLookupLedger, hmultZero l hl]
  · intro hact
    have horig : Satisfies chip.constraints (tr.mainRow r) :=
      SortedMutChip.activate_active_constraints hactSat hact
    refine ⟨horig, ?_, ?_⟩
    · intro hfix l hl
      unfold lowerSortedMutChip at hl
      simp only [hfix, ↓reduceIte, List.cons_append, List.head?_cons, Option.some.injEq] at hl
      subst hl
      simp [AirLookup.pull, CircuitTrace.evalExpr, AirExpr.eval, hact]
    · intro hrcCon rc hrc hrange
      obtain ⟨l0, l1, l2, hlimbs, hconMem⟩ := hrcCon rc hrc
      have hvalid : rc.Valid (tr.mainRow r) := by
        intro hen
        refine ⟨hrange hen, ?_⟩
        rw [hlimbs]
        have hzero := horig _ hconMem
        simp only [Scalar.Circuit.ArithExpr.denote] at hzero
        have hsub : rc.value.denote (tr.mainRow r) -
            (tr.mainRow r l0 + ((2 ^ 16 : Nat) : F) * tr.mainRow r l1 +
              ((2 ^ 32 : Nat) : F) * tr.mainRow r l2) = 0 :=
          (mul_eq_zero.mp hzero).resolve_left hen
        linear_combination hsub
      exact ⟨hvalid, fun hen => Range48Check.valid_implies_inRange48 hvalid hen⟩

private theorem airLookupLedger_head_eq [DecidableEq F] (tr : CircuitTrace F) (r : Nat)
    (l : AirLookup F) {tag : Nat} (hhead : l.args.head? = some (.const (tag : F))) :
    ∀ t, airLookupLedger tr r l t ≠ 0 → t.head? = some (tag : F) := by
  intro t ht
  simp only [airLookupLedger, Finsupp.single_apply] at ht
  split at ht
  · rename_i heq
    rw [← heq]
    cases hargs : l.args with
    | nil => simp [hargs] at hhead
    | cons a rest =>
        simp only [hargs, List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        simp [CircuitTrace.evalExpr, AirExpr.eval]
  · exact absurd rfl ht

private theorem sortedMutChipReceiveArgs_head (callableId : String → Nat)
    (chip : SortedMutChip F) :
    (sortedMutChipReceiveArgs callableId chip).head? = some (.const (callTag : F)) := by
  unfold sortedMutChipReceiveArgs
  cases chip.isMutable <;> cases chip.tIn <;> cases chip.tOut <;> rfl

private theorem lowerMutSend_head_local (callableId : String → Nat) (s : MutSend F) :
    (lowerMutSend callableId s).args.head? = some (.const (callTag : F)) := by
  unfold lowerMutSend
  cases s.timing <;> rfl

/-- Unconditional 5-bus support of `inputRowLedger (lowerSortedMutChip ...)` (NO `allocTag`!). -/
theorem lowerSortedMutChip_rowLedger_support [DecidableEq F]
    (callableId : String → Nat) (noMemoize : Bool) (chip : SortedMutChip F)
    (tr : CircuitTrace F) (r : Nat) :
    ∀ t, inputRowLedger (lowerSortedMutChip callableId noMemoize chip) tr r t ≠ 0 →
      t.head? = some (callTag : F) ∨ t.head? = some (romTag : F) ∨
      t.head? = some (ramTag : F) ∨ t.head? = some (range16Tag : F) ∨
      t.head? = some (sliceInitTag : F) := by
  intro t ht
  unfold inputRowLedger at ht
  simp only [Tiling.System.ledger_list_sum, List.map_map] at ht
  obtain ⟨v, hv, hne⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum ht
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv
  simp only [Function.comp_apply] at hne
  have hbody : ∀ l' ∈ chip.activate.sends.map (lowerMutSend callableId) ++
      chip.activate.memory.map lowerMutRomAccess ++
      chip.activate.ramOps.map lowerSortedRamOp ++
      chip.activate.rangeChecks.flatMap lowerRangeCheck ++
      chip.activate.sliceInits.map lowerSliceInitOp,
      airLookupLedger tr r l' t ≠ 0 →
        t.head? = some (callTag : F) ∨ t.head? = some (romTag : F) ∨
        t.head? = some (ramTag : F) ∨ t.head? = some (range16Tag : F) ∨
        t.head? = some (sliceInitTag : F) := by
    intro l' hl' hne'
    simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hl'
    rcases hl' with ((((⟨s, _, rfl⟩ | ⟨m, _, rfl⟩) | ⟨op, _, rfl⟩) |
        ⟨rc, _, hlRc⟩) | ⟨op, _, rfl⟩)
    · exact Or.inl (airLookupLedger_head_eq tr r _ (lowerMutSend_head_local callableId s) t hne')
    · exact Or.inr (Or.inl (airLookupLedger_head_eq tr r _ rfl t hne'))
    · exact Or.inr (Or.inr (Or.inl (airLookupLedger_head_eq tr r _ rfl t hne')))
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hlRc
      exact Or.inr (Or.inr (Or.inr (Or.inl (airLookupLedger_head_eq tr r _ rfl t hne'))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (airLookupLedger_head_eq tr r _ rfl t hne'))))
  unfold lowerSortedMutChip at hl
  dsimp only at hl
  split_ifs at hl
  · simp only [List.cons_append, List.mem_cons] at hl
    rcases hl with rfl | hl'
    · exact Or.inl (airLookupLedger_head_eq tr r _
        (sortedMutChipReceiveArgs_head callableId chip.activate) t hne)
    · exact hbody l hl' hne
  · simp only [List.cons_append, List.mem_cons] at hl
    rcases hl with rfl | hl'
    · exact Or.inl (airLookupLedger_head_eq tr r _
        (sortedMutChipReceiveArgs_head callableId chip.activate) t hne)
    · exact hbody l hl' hne

/-- Unconditional 5-bus support of `inputLedger (lowerSortedMutChip ...)`. -/
theorem lowerSortedMutChip_ledger_support [DecidableEq F]
    (callableId : String → Nat) (noMemoize : Bool) (chip : SortedMutChip F)
    (tr : CircuitTrace F) :
    ∀ t, inputLedger (lowerSortedMutChip callableId noMemoize chip) tr t ≠ 0 →
      t.head? = some (callTag : F) ∨ t.head? = some (romTag : F) ∨
      t.head? = some (ramTag : F) ∨ t.head? = some (range16Tag : F) ∨
      t.head? = some (sliceInitTag : F) := by
  intro t ht
  unfold inputLedger at ht
  simp only [Tiling.System.ledger_list_sum, List.map_map] at ht
  obtain ⟨v, hv, hne⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum ht
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hv
  exact lowerSortedMutChip_rowLedger_support callableId noMemoize chip tr r t hne

private theorem restrictBus_sum_of_disjoint_local [DecidableEq F] {src dst : Nat} {L : Ledger F}
    (hne : (src : F) ≠ (dst : F))
    (h : ∀ t, L t ≠ 0 → t.head? = some (src : F)) :
    restrictBus dst L = 0 :=
  restrictBus_eq_zero_of_disjoint dst fun t ht hEq => by
    rw [h t ht] at hEq
    exact hne (Option.some.inj hEq)

/-- Exact 5-bus decomposition of `inputRowLedger (lowerSortedMutChip ...)` on an active row
(`tr.mainRow r chip.numVars = 1`) under `OfflineRam.SmallCast F 7`. -/
theorem lowerSortedMutChip_active_rowLedger_buses [DecidableEq F]
    (hSmall : OfflineRam.SmallCast F 7)
    (callableId : String → Nat) (noMemoize : Bool) (chip : SortedMutChip F)
    (tr : CircuitTrace F) (r : Nat) (hact : tr.mainRow r chip.numVars = 1) :
    let w := tr.mainRow r
    let L := inputRowLedger (lowerSortedMutChip callableId noMemoize chip) tr r
    restrictBus callTag L =
      Finsupp.single ((sortedMutChipReceiveArgs callableId chip).map (tr.evalExpr r))
        (if chip.usesFixedActiveReceive noMemoize then (-1 : F) else -(w (chip.numVars + 1))) +
      (chip.sends.map fun s => airLookupLedger tr r (lowerMutSend callableId s)).sum ∧
    restrictBus romTag L =
      (chip.memory.map fun m => airLookupLedger tr r (lowerMutRomAccess m)).sum ∧
    restrictBus ramTag L =
      (chip.ramOps.map fun op =>
        Finsupp.single (encodeSortedRamTuple
          (op.width, op.address.denote w, op.curTs.denote w, op.kind.toOffline,
            op.value.words.map (ArithExpr.denote w))) (op.enable.denote w)).sum ∧
    restrictBus range16Tag L =
      (chip.rangeChecks.flatMap fun rc =>
        rc.limbs.map fun v =>
          Finsupp.single (encodeRange16Tuple (w v)) (rc.enable.denote w)).sum ∧
    restrictBus sliceInitTag L =
      (chip.sliceInits.map fun op =>
        Finsupp.single (encodeSliceInitCall (sliceInitOpEvalToCall (op.eval w)))
          (op.enable.denote w)).sum := by
  set w := tr.mainRow r
  set recL : Ledger F :=
    Finsupp.single ((sortedMutChipReceiveArgs callableId chip).map (tr.evalExpr r))
      (if chip.usesFixedActiveReceive noMemoize then (-1 : F) else -(w (chip.numVars + 1)))
  set sendL : Ledger F :=
    (chip.sends.map fun s => airLookupLedger tr r (lowerMutSend callableId s)).sum
  set romL : Ledger F :=
    (chip.memory.map fun m => airLookupLedger tr r (lowerMutRomAccess m)).sum
  set ramL : Ledger F :=
    (chip.ramOps.map fun op =>
      Finsupp.single (encodeSortedRamTuple
        (op.width, op.address.denote w, op.curTs.denote w, op.kind.toOffline,
          op.value.words.map (ArithExpr.denote w))) (op.enable.denote w)).sum
  set rcR16L : Ledger F :=
    (chip.rangeChecks.flatMap fun rc =>
      rc.limbs.map fun v =>
        Finsupp.single (encodeRange16Tuple (w v)) (rc.enable.denote w)).sum
  set siL : Ledger F :=
    (chip.sliceInits.map fun op =>
      Finsupp.single (encodeSliceInitCall (sliceInitOpEvalToCall (op.eval w)))
        (op.enable.denote w)).sum
  have hsendsEq :
      ((chip.activate.sends.map (lowerMutSend callableId)).map (airLookupLedger tr r)).sum =
        sendL := by
    simp only [sendL, SortedMutChip.activate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro s _
    change airLookupLedger tr r (lowerMutSend callableId (activateSend chip.numVars s)) =
      airLookupLedger tr r (lowerMutSend callableId s)
    unfold airLookupLedger
    congr 1
    simp only [lowerMutSend, activateSend, AirLookup.push, evalExpr_lowerPoly]
    exact activatePoly_active _ _ _ hact
  have hromEq :
      ((chip.activate.memory.map lowerMutRomAccess).map (airLookupLedger tr r)).sum = romL := by
    simp only [romL, SortedMutChip.activate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro m _
    change airLookupLedger tr r (lowerMutRomAccess (activateMemory chip.numVars m)) =
      airLookupLedger tr r (lowerMutRomAccess m)
    unfold airLookupLedger
    congr 1
    simp only [lowerMutRomAccess, activateMemory, AirLookup.push, evalExpr_lowerPoly]
    exact activatePoly_active _ _ _ hact
  have hramEq :
      ((chip.activate.ramOps.map lowerSortedRamOp).map (airLookupLedger tr r)).sum = ramL := by
    simp only [ramL, SortedMutChip.activate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro op _
    simp only [Function.comp_apply, airLookupLedger, lowerSortedRamOp, activateSortedRamOp,
      AirLookup.push, encodeSortedRamTuple, List.map_append, List.map_cons, List.map_nil,
      List.map_map, Function.comp_def, CircuitTrace.evalExpr, AirExpr.eval, eval_lowerPoly,
      activatePoly_active _ _ _ hact, List.cons_append, List.nil_append, w]
  have hrcRangeEq :
      ((chip.activate.rangeChecks.flatMap lowerRangeCheck).map (airLookupLedger tr r)).sum =
        rcR16L := by
    simp only [rcR16L, SortedMutChip.activate, List.flatMap_map, List.map_flatMap]
    congr 1
    apply List.flatMap_congr
    intro rc _
    simp only [lowerRangeCheck, activateRangeCheck, List.map_map]
    apply List.map_congr_left
    intro v _
    simp only [Function.comp_apply, airLookupLedger, AirLookup.push, encodeRange16Tuple,
      List.map_cons, List.map_nil, CircuitTrace.evalExpr, AirExpr.eval, eval_lowerPoly,
      activatePoly_active _ _ _ hact, w]
  have hsiEq :
      ((chip.activate.sliceInits.map lowerSliceInitOp).map (airLookupLedger tr r)).sum = siL := by
    simp only [siL, SortedMutChip.activate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro op _
    have hwords : (op.init.map (ArithExpr.denote w)).words =
        op.init.words.map (ArithExpr.denote w) := rfl
    simp only [Function.comp_apply, airLookupLedger, lowerSliceInitOp, activateSliceInitOp,
      AirLookup.push, encodeSliceInitCall, sliceInitOpEvalToCall, SliceInitOp.eval,
      hwords, List.map_append, List.map_cons, List.map_nil, List.map_map,
      Function.comp_def, CircuitTrace.evalExpr, AirExpr.eval, eval_lowerPoly,
      activatePoly_active _ _ _ hact, List.cons_append, List.nil_append, w]
  have hsplit : inputRowLedger (lowerSortedMutChip callableId noMemoize chip) tr r =
      recL + sendL + romL + ramL + rcR16L + siL := by
    have hrecArgs : sortedMutChipReceiveArgs callableId chip.activate =
        sortedMutChipReceiveArgs callableId chip := rfl
    unfold inputRowLedger lowerSortedMutChip
    dsimp only
    cases hfix : chip.usesFixedActiveReceive noMemoize with
    | true =>
        simp only [↓reduceIte, List.cons_append, List.map_cons, List.sum_cons,
          List.map_append, List.sum_append, hrecArgs, hsendsEq, hromEq, hramEq,
          hrcRangeEq, hsiEq]
        have hrec : airLookupLedger tr r
            (AirLookup.pull (.main chip.numVars) (sortedMutChipReceiveArgs callableId chip)) =
            recL := by
          simp [recL, hfix, airLookupLedger, AirLookup.pull, CircuitTrace.evalExpr,
            AirExpr.eval, hact, w]
        rw [hrec]; abel
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.map_cons,
          List.sum_cons, List.map_append, List.sum_append, hrecArgs, hsendsEq, hromEq, hramEq,
          hrcRangeEq, hsiEq]
        have hrec : airLookupLedger tr r
            (AirLookup.pull (.main (chip.numVars + 1)) (sortedMutChipReceiveArgs callableId chip)) =
            recL := by
          simp [recL, hfix, airLookupLedger, AirLookup.pull, CircuitTrace.evalExpr,
            AirExpr.eval, w]
        rw [hrec]; abel
  have hrecSupp : ∀ t, recL t ≠ 0 → t.head? = some (callTag : F) := by
    intro t ht
    simp only [recL, Finsupp.single_apply] at ht
    split at ht
    · rename_i heq
      rw [← heq]
      have h := sortedMutChipReceiveArgs_head callableId chip
      cases hargs : sortedMutChipReceiveArgs callableId chip with
      | nil => simp [hargs] at h
      | cons a rest =>
          simp only [hargs, List.head?_cons, Option.some.injEq] at h
          subst h
          simp [CircuitTrace.evalExpr, AirExpr.eval]
    · exact absurd rfl ht
  have hsendSupp : ∀ t, sendL t ≠ 0 → t.head? = some (callTag : F) := by
    intro t ht
    simp only [sendL, Tiling.System.ledger_list_sum, List.map_map] at ht
    obtain ⟨v, hv, hne⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum ht
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hv
    exact airLookupLedger_head_eq tr r _ (lowerMutSend_head_local callableId s) t hne
  have hromSupp : ∀ t, romL t ≠ 0 → t.head? = some (romTag : F) := by
    intro t ht
    simp only [romL, Tiling.System.ledger_list_sum, List.map_map] at ht
    obtain ⟨v, hv, hne⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum ht
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hv
    exact airLookupLedger_head_eq tr r _ rfl t hne
  have hramSupp : ∀ t, ramL t ≠ 0 → t.head? = some (ramTag : F) := by
    intro t ht
    simp only [ramL, Tiling.System.ledger_list_sum, List.map_map] at ht
    obtain ⟨v, hv, hne⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum ht
    obtain ⟨op, _, rfl⟩ := List.mem_map.mp hv
    simp only [Function.comp_apply, Finsupp.single_apply] at hne
    split at hne
    · rename_i heq; rw [← heq]; rfl
    · exact absurd rfl hne
  have hrcR16Supp : ∀ t, rcR16L t ≠ 0 → t.head? = some (range16Tag : F) := by
    intro t ht
    simp only [rcR16L, Tiling.System.ledger_list_sum] at ht
    obtain ⟨v, hv, hne⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum ht
    obtain ⟨L0, hL0, rfl⟩ := List.mem_map.mp hv
    obtain ⟨rc, _, hLrc⟩ := List.mem_flatMap.mp hL0
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hLrc
    simp only [Finsupp.single_apply] at hne
    split at hne
    · rename_i heq; rw [← heq]; rfl
    · exact absurd rfl hne
  have hsiSupp : ∀ t, siL t ≠ 0 → t.head? = some (sliceInitTag : F) := by
    intro t ht
    simp only [siL, Tiling.System.ledger_list_sum, List.map_map] at ht
    obtain ⟨v, hv, hne⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum ht
    obtain ⟨op, _, rfl⟩ := List.mem_map.mp hv
    simp only [Function.comp_apply, Finsupp.single_apply] at hne
    split at hne
    · rename_i heq; rw [← heq]; rfl
    · exact absurd rfl hne
  dsimp only
  rw [hsplit]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [restrictBus_add,
      restrictBus_eq_self_of_support callTag hrecSupp,
      restrictBus_eq_self_of_support callTag hsendSupp,
      restrictBus_sum_of_disjoint_local (callTag_ne_romTag hSmall).symm hromSupp,
      restrictBus_sum_of_disjoint_local (callTag_ne_ramTag hSmall).symm hramSupp,
      restrictBus_sum_of_disjoint_local (callTag_ne_range16Tag hSmall).symm hrcR16Supp,
      restrictBus_sum_of_disjoint_local (callTag_ne_sliceInitTag hSmall).symm hsiSupp,
      add_zero]
    rfl
  · simp only [restrictBus_add,
      restrictBus_sum_of_disjoint_local (callTag_ne_romTag hSmall) hrecSupp,
      restrictBus_sum_of_disjoint_local (callTag_ne_romTag hSmall) hsendSupp,
      restrictBus_eq_self_of_support romTag hromSupp,
      restrictBus_sum_of_disjoint_local (romTag_ne_ramTag hSmall).symm hramSupp,
      restrictBus_sum_of_disjoint_local (romTag_ne_range16Tag hSmall).symm hrcR16Supp,
      restrictBus_sum_of_disjoint_local (romTag_ne_sliceInitTag hSmall).symm hsiSupp,
      zero_add, add_zero]
  · simp only [restrictBus_add,
      restrictBus_sum_of_disjoint_local (callTag_ne_ramTag hSmall) hrecSupp,
      restrictBus_sum_of_disjoint_local (callTag_ne_ramTag hSmall) hsendSupp,
      restrictBus_sum_of_disjoint_local (romTag_ne_ramTag hSmall) hromSupp,
      restrictBus_eq_self_of_support ramTag hramSupp,
      restrictBus_sum_of_disjoint_local (ramTag_ne_range16Tag hSmall).symm hrcR16Supp,
      restrictBus_sum_of_disjoint_local (ramTag_ne_sliceInitTag hSmall).symm hsiSupp,
      zero_add, add_zero]
    rfl
  · simp only [restrictBus_add,
      restrictBus_sum_of_disjoint_local (callTag_ne_range16Tag hSmall) hrecSupp,
      restrictBus_sum_of_disjoint_local (callTag_ne_range16Tag hSmall) hsendSupp,
      restrictBus_sum_of_disjoint_local (romTag_ne_range16Tag hSmall) hromSupp,
      restrictBus_sum_of_disjoint_local (ramTag_ne_range16Tag hSmall) hramSupp,
      restrictBus_eq_self_of_support range16Tag hrcR16Supp,
      restrictBus_sum_of_disjoint_local (range16Tag_ne_sliceInitTag hSmall).symm hsiSupp,
      zero_add, add_zero]
    rfl
  · simp only [restrictBus_add,
      restrictBus_sum_of_disjoint_local (callTag_ne_sliceInitTag hSmall) hrecSupp,
      restrictBus_sum_of_disjoint_local (callTag_ne_sliceInitTag hSmall) hsendSupp,
      restrictBus_sum_of_disjoint_local (romTag_ne_sliceInitTag hSmall) hromSupp,
      restrictBus_sum_of_disjoint_local (ramTag_ne_sliceInitTag hSmall) hramSupp,
      restrictBus_sum_of_disjoint_local (range16Tag_ne_sliceInitTag hSmall) hrcR16Supp,
      restrictBus_eq_self_of_support sliceInitTag hsiSupp,
      zero_add]
    rfl

/-- Partitioned Stage-1 traces matching the 6 circuit groups of `lowerSortedMutSystem`:
function chips, fixed tables, `<ROM:w>`, `<MEM_TRACE:w>`, 2-lookup `<SLICE_INIT:w>`,
`<RANGE16>` (ZERO `<ALLOC:w>`, ZERO `<RAM_FINAL:w>`!). -/
structure SortedMutSystemTraces (F : Type) where
  fnTraces : List (CircuitTrace F)
  tblTraces : List (CircuitTrace F) := []
  romTraces : List (CircuitTrace F) := []
  memTraces : List (CircuitTrace F) := []
  sliceInitTraces : List (CircuitTrace F) := []
  range16Trace : CircuitTrace F

/-- Flatten a `SortedMutSystemTraces F` into the exact circuit-list order of `lowerSortedMutSystem`. -/
def SortedMutSystemTraces.toList (st : SortedMutSystemTraces F) : List (CircuitTrace F) :=
  st.fnTraces ++ st.tblTraces ++ st.romTraces ++ st.memTraces ++
    st.sliceInitTraces ++ [st.range16Trace]

/-- Length compatibility of a `SortedMutSystemTraces F` with `lowerSortedMutSystem`. -/
def SortedMutSystemTraces.LengthsMatch (st : SortedMutSystemTraces F)
    (system : SortedMutSystem F) (romWidths ramWidths : List Nat)
    (sliceWidths : List Nat := []) (fixedMaps : List FixedMapMeta := [])
    (logBlowup : Nat := 2) : Prop :=
  st.fnTraces.length = system.chips.length ∧
  st.tblTraces.length = (lowerFixedTables (F := F) fixedMaps logBlowup).length ∧
  st.romTraces.length = romWidths.length ∧
  st.memTraces.length = ramWidths.length ∧
  st.sliceInitTraces.length = sliceWidths.length

private theorem zipWith_append_eq {α β γ : Type*} (f : α → β → γ)
    {a₁ a₂ : List α} {b₁ b₂ : List β} (h : a₁.length = b₁.length) :
    List.zipWith f (a₁ ++ a₂) (b₁ ++ b₂) = List.zipWith f a₁ b₁ ++ List.zipWith f a₂ b₂ := by
  induction a₁ generalizing b₁ with
  | nil =>
      cases b₁ with
      | nil => rfl
      | cons _ _ => simp at h
  | cons a rest ih =>
      cases b₁ with
      | nil => simp at h
      | cons b brest =>
          simp only [List.cons_append, List.zipWith_cons_cons, List.length_cons] at h ⊢
          exact congrArg (List.cons _) (ih (by omega))

private theorem forall₂_append_iff_eq {α β : Type*} {R : α → β → Prop}
    {a₁ a₂ : List α} {b₁ b₂ : List β} (h : a₁.length = b₁.length) :
    List.Forall₂ R (a₁ ++ a₂) (b₁ ++ b₂) ↔ List.Forall₂ R a₁ b₁ ∧ List.Forall₂ R a₂ b₂ := by
  induction a₁ generalizing b₁ with
  | nil =>
      cases b₁ with
      | nil => simp
      | cons _ _ => simp at h
  | cons a rest ih =>
      cases b₁ with
      | nil => simp at h
      | cons b brest =>
          simp only [List.cons_append, List.forall₂_cons, List.length_cons] at h ⊢
          rw [ih (by omega), and_assoc]

theorem lowerSortedMutSystem_airSatisfied_split (callableId : String → Nat)
    (system : SortedMutSystem F) (romWidths ramWidths : List Nat)
    (sliceWidths : List Nat := []) (fixedMaps : List FixedMapMeta := [])
    (logBlowup : Nat := 2) (st : SortedMutSystemTraces F)
    (hlen : st.LengthsMatch system romWidths ramWidths sliceWidths fixedMaps logBlowup) :
    List.Forall₂ InputAirSatisfied
      (lowerSortedMutSystem callableId system romWidths ramWidths sliceWidths fixedMaps logBlowup)
      st.toList ↔
    (List.Forall₂ InputAirSatisfied
      (system.chips.map (lowerSortedMutChip callableId system.noMemoize)) st.fnTraces ∧
     List.Forall₂ InputAirSatisfied
      (lowerFixedTables (F := F) fixedMaps logBlowup) st.tblTraces ∧
     List.Forall₂ InputAirSatisfied
      (lowerRomCircuits (F := F) romWidths false) st.romTraces ∧
     List.Forall₂ InputAirSatisfied
      (ramWidths.map (lowerSortedMemChip (F := F))) st.memTraces ∧
     List.Forall₂ InputAirSatisfied
      (sliceWidths.map (lowerSortedSliceInitChip (F := F))) st.sliceInitTraces ∧
     InputAirSatisfied (lowerRange16Chip (F := F)) st.range16Trace) := by
  rcases hlen with ⟨hFn, hTbl, hRom, hMem, hSi⟩
  unfold lowerSortedMutSystem SortedMutSystemTraces.toList
  have h1 : (system.chips.map (lowerSortedMutChip callableId system.noMemoize)).length =
      st.fnTraces.length := by simp [hFn]
  have h2 : (lowerFixedTables (F := F) fixedMaps logBlowup).length = st.tblTraces.length := hTbl.symm
  have h3 : (lowerRomCircuits (F := F) romWidths false).length = st.romTraces.length := by
    simp [lowerRomCircuits, hRom]
  have h4 : (ramWidths.map (lowerSortedMemChip (F := F))).length = st.memTraces.length := by
    simp [hMem]
  have h5 : (sliceWidths.map (lowerSortedSliceInitChip (F := F))).length =
      st.sliceInitTraces.length := by simp [hSi]
  rw [forall₂_append_iff_eq (by simp [h1, h2, h3, h4, h5]),
    forall₂_append_iff_eq (by simp [h1, h2, h3, h4]),
    forall₂_append_iff_eq (by simp [h1, h2, h3]),
    forall₂_append_iff_eq (by simp [h1, h2]),
    forall₂_append_iff_eq h1]
  simp only [List.forall₂_cons, List.forall₂_nil_left_iff, and_true, and_assoc]

theorem lowerSortedMutSystem_ledger_split [DecidableEq F] (callableId : String → Nat)
    (system : SortedMutSystem F) (romWidths ramWidths : List Nat)
    (sliceWidths : List Nat := []) (fixedMaps : List FixedMapMeta := [])
    (logBlowup : Nat := 2) (st : SortedMutSystemTraces F)
    (hlen : st.LengthsMatch system romWidths ramWidths sliceWidths fixedMaps logBlowup) :
    (List.zipWith inputLedger
      (lowerSortedMutSystem callableId system romWidths ramWidths sliceWidths fixedMaps logBlowup)
      st.toList).sum =
    (List.zipWith inputLedger
      (system.chips.map (lowerSortedMutChip callableId system.noMemoize)) st.fnTraces).sum +
    (List.zipWith inputLedger
      (lowerFixedTables (F := F) fixedMaps logBlowup) st.tblTraces).sum +
    (List.zipWith inputLedger
      (lowerRomCircuits (F := F) romWidths false) st.romTraces).sum +
    (List.zipWith inputLedger
      (ramWidths.map (lowerSortedMemChip (F := F))) st.memTraces).sum +
    (List.zipWith inputLedger
      (sliceWidths.map (lowerSortedSliceInitChip (F := F))) st.sliceInitTraces).sum +
    inputLedger (lowerRange16Chip (F := F)) st.range16Trace := by
  rcases hlen with ⟨hFn, hTbl, hRom, hMem, hSi⟩
  unfold lowerSortedMutSystem SortedMutSystemTraces.toList
  have h1 : (system.chips.map (lowerSortedMutChip callableId system.noMemoize)).length =
      st.fnTraces.length := by simp [hFn]
  have h2 : (lowerFixedTables (F := F) fixedMaps logBlowup).length = st.tblTraces.length := hTbl.symm
  have h3 : (lowerRomCircuits (F := F) romWidths false).length = st.romTraces.length := by
    simp [lowerRomCircuits, hRom]
  have h4 : (ramWidths.map (lowerSortedMemChip (F := F))).length = st.memTraces.length := by
    simp [hMem]
  have h5 : (sliceWidths.map (lowerSortedSliceInitChip (F := F))).length =
      st.sliceInitTraces.length := by simp [hSi]
  rw [zipWith_append_eq _ (by simp [h1, h2, h3, h4, h5]),
    zipWith_append_eq _ (by simp [h1, h2, h3, h4]),
    zipWith_append_eq _ (by simp [h1, h2, h3]),
    zipWith_append_eq _ (by simp [h1, h2]),
    zipWith_append_eq _ h1]
  simp only [List.sum_append, List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons,
    List.sum_nil, add_zero]

private theorem zipWith_ledger_support_local [DecidableEq F] {P : List F → Prop}
    {inps : List (CircuitInput F)} {trs : List (CircuitTrace F)}
    (h : ∀ inp ∈ inps, ∀ tr ∈ trs, ∀ t, inputLedger inp tr t ≠ 0 → P t) :
    ∀ t, (List.zipWith inputLedger inps trs).sum t ≠ 0 → P t := by
  intro t ht
  simp only [Tiling.System.ledger_list_sum] at ht
  obtain ⟨v, hv, hne⟩ := Aiur.Tiling.Bridge.exists_ne_zero_of_sum ht
  obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hL
  simp only [List.length_zipWith, lt_min_iff] at hi
  simp only [List.getElem_zipWith] at hne
  exact h inps[i] (List.getElem_mem hi.1) trs[i] (List.getElem_mem hi.2) t hne

/-- **5-Bus Ledger Partition (`lowerSortedMutSystem_ledgers_partition`):**
Under `OfflineRam.SmallCast F 7`, a single global LogUp ledger balance across
`lowerSortedMutSystem` is equivalent to 5 independent per-bus equations (`CALL`, `ROM`,
`RAM`, `RANGE16`, `SLICE_INIT`) — with the `ALLOC` bus completely eliminated! -/
theorem lowerSortedMutSystem_ledgers_partition [DecidableEq F]
    (hSmall : OfflineRam.SmallCast F 7)
    (callableId : String → Nat) (system : SortedMutSystem F)
    (romWidths ramWidths : List Nat) (sliceWidths : List Nat := [])
    (fixedMaps : List FixedMapMeta := []) (logBlowup : Nat := 2)
    (st : SortedMutSystemTraces F)
    (hlen : st.LengthsMatch system romWidths ramWidths sliceWidths fixedMaps logBlowup)
    (claimLedger : Ledger F)
    (hclaimSupp : ∀ t, claimLedger t ≠ 0 → t.head? = some (callTag : F)) :
    let fnL := (List.zipWith inputLedger
      (system.chips.map (lowerSortedMutChip callableId system.noMemoize)) st.fnTraces).sum
    let tblL := (List.zipWith inputLedger
      (lowerFixedTables (F := F) fixedMaps logBlowup) st.tblTraces).sum
    let romL := (List.zipWith inputLedger
      (lowerRomCircuits (F := F) romWidths false) st.romTraces).sum
    let memL := (List.zipWith inputLedger
      (ramWidths.map (lowerSortedMemChip (F := F))) st.memTraces).sum
    let sliceInitL := (List.zipWith inputLedger
      (sliceWidths.map (lowerSortedSliceInitChip (F := F))) st.sliceInitTraces).sum
    let range16L := inputLedger (lowerRange16Chip (F := F)) st.range16Trace
    (List.zipWith inputLedger
      (lowerSortedMutSystem callableId system romWidths ramWidths sliceWidths fixedMaps logBlowup)
      st.toList).sum + claimLedger = 0 ↔
    (restrictBus callTag fnL + tblL + claimLedger = 0 ∧
     restrictBus romTag fnL + romL = 0 ∧
     restrictBus ramTag fnL + restrictBus ramTag memL + restrictBus ramTag sliceInitL = 0 ∧
     restrictBus range16Tag fnL + restrictBus range16Tag memL + range16L = 0 ∧
     restrictBus sliceInitTag fnL + restrictBus sliceInitTag sliceInitL = 0) := by
  dsimp only
  set fnL := (List.zipWith inputLedger
    (system.chips.map (lowerSortedMutChip callableId system.noMemoize)) st.fnTraces).sum
  set tblL := (List.zipWith inputLedger
    (lowerFixedTables (F := F) fixedMaps logBlowup) st.tblTraces).sum
  set romL := (List.zipWith inputLedger
    (lowerRomCircuits (F := F) romWidths false) st.romTraces).sum
  set memL := (List.zipWith inputLedger
    (ramWidths.map (lowerSortedMemChip (F := F))) st.memTraces).sum
  set sliceInitL := (List.zipWith inputLedger
    (sliceWidths.map (lowerSortedSliceInitChip (F := F))) st.sliceInitTraces).sum
  set range16L := inputLedger (lowerRange16Chip (F := F)) st.range16Trace
  have htot := lowerSortedMutSystem_ledger_split callableId system romWidths ramWidths
    sliceWidths fixedMaps logBlowup st hlen
  have hfnSupp : ∀ t, fnL t ≠ 0 →
      t.head? = some (callTag : F) ∨ t.head? = some (romTag : F) ∨
      t.head? = some (ramTag : F) ∨ t.head? = some (range16Tag : F) ∨
      t.head? = some (sliceInitTag : F) :=
    zipWith_ledger_support_local fun inp hinp tr _ t ht => by
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hinp
      exact lowerSortedMutChip_ledger_support callableId system.noMemoize c tr t ht
  have htblSupp : ∀ t, tblL t ≠ 0 → t.head? = some (callTag : F) := fun t ht =>
    (lowerFixedTables_ledger_support fixedMaps logBlowup st.tblTraces t ht).1
  have hromSupp : ∀ t, romL t ≠ 0 → t.head? = some (romTag : F) :=
    zipWith_ledger_support_local fun inp hinp tr _ t ht => by
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hinp
      exact lowerScalarRom_ledger_support w tr t ht
  have hmemSupp : ∀ t, memL t ≠ 0 →
      t.head? = some (ramTag : F) ∨ t.head? = some (range16Tag : F) :=
    zipWith_ledger_support_local fun inp hinp tr _ t ht => by
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hinp
      exact lowerSortedMemChip_ledger_support w tr t ht
  have hsiSupp : ∀ t, sliceInitL t ≠ 0 →
      t.head? = some (sliceInitTag : F) ∨ t.head? = some (ramTag : F) :=
    zipWith_ledger_support_local fun inp hinp tr _ t ht => by
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hinp
      exact lowerSortedSliceInitChip_ledger_support w tr t ht
  have hr16Supp : ∀ t, range16L t ≠ 0 → t.head? = some (range16Tag : F) :=
    lowerRange16Chip_ledger_tag st.range16Trace
  have hmemNotCall : restrictBus callTag memL = 0 :=
    restrictBus_eq_zero_of_disjoint callTag fun t ht hEq => by
      rcases hmemSupp t ht with h | h <;> rw [h] at hEq
      · exact (callTag_ne_ramTag hSmall).symm (Option.some.inj hEq)
      · exact (callTag_ne_range16Tag hSmall).symm (Option.some.inj hEq)
  have hmemNotRom : restrictBus romTag memL = 0 :=
    restrictBus_eq_zero_of_disjoint romTag fun t ht hEq => by
      rcases hmemSupp t ht with h | h <;> rw [h] at hEq
      · exact (romTag_ne_ramTag hSmall).symm (Option.some.inj hEq)
      · exact (romTag_ne_range16Tag hSmall).symm (Option.some.inj hEq)
  have hmemNotSi : restrictBus sliceInitTag memL = 0 :=
    restrictBus_eq_zero_of_disjoint sliceInitTag fun t ht hEq => by
      rcases hmemSupp t ht with h | h <;> rw [h] at hEq
      · exact (ramTag_ne_sliceInitTag hSmall) (Option.some.inj hEq)
      · exact (range16Tag_ne_sliceInitTag hSmall) (Option.some.inj hEq)
  have hsiNotCall : restrictBus callTag sliceInitL = 0 :=
    restrictBus_eq_zero_of_disjoint callTag fun t ht hEq => by
      rcases hsiSupp t ht with h | h <;> rw [h] at hEq
      · exact (callTag_ne_sliceInitTag hSmall).symm (Option.some.inj hEq)
      · exact (callTag_ne_ramTag hSmall).symm (Option.some.inj hEq)
  have hsiNotRom : restrictBus romTag sliceInitL = 0 :=
    restrictBus_eq_zero_of_disjoint romTag fun t ht hEq => by
      rcases hsiSupp t ht with h | h <;> rw [h] at hEq
      · exact (romTag_ne_sliceInitTag hSmall).symm (Option.some.inj hEq)
      · exact (romTag_ne_ramTag hSmall).symm (Option.some.inj hEq)
  have hsiNotR16 : restrictBus range16Tag sliceInitL = 0 :=
    restrictBus_eq_zero_of_disjoint range16Tag fun t ht hEq => by
      rcases hsiSupp t ht with h | h <;> rw [h] at hEq
      · exact (range16Tag_ne_sliceInitTag hSmall).symm (Option.some.inj hEq)
      · exact (ramTag_ne_range16Tag hSmall) (Option.some.inj hEq)
  set G : Ledger F := fnL + tblL + romL + memL + sliceInitL + range16L + claimLedger
  have hGCall : restrictBus callTag G = restrictBus callTag fnL + tblL + claimLedger := by
    simp only [G, restrictBus_add,
      restrictBus_eq_self_of_support callTag htblSupp,
      restrictBus_eq_self_of_support callTag hclaimSupp,
      restrictBus_sum_of_disjoint_local (callTag_ne_romTag hSmall).symm hromSupp,
      hmemNotCall, hsiNotCall,
      restrictBus_sum_of_disjoint_local (callTag_ne_range16Tag hSmall).symm hr16Supp,
      add_zero]
  have hGRom : restrictBus romTag G = restrictBus romTag fnL + romL := by
    simp only [G, restrictBus_add,
      restrictBus_eq_self_of_support romTag hromSupp,
      restrictBus_sum_of_disjoint_local (callTag_ne_romTag hSmall) htblSupp,
      restrictBus_sum_of_disjoint_local (callTag_ne_romTag hSmall) hclaimSupp,
      hmemNotRom, hsiNotRom,
      restrictBus_sum_of_disjoint_local (romTag_ne_range16Tag hSmall).symm hr16Supp,
      add_zero]
  have hGRam : restrictBus ramTag G =
      restrictBus ramTag fnL + restrictBus ramTag memL + restrictBus ramTag sliceInitL := by
    simp only [G, restrictBus_add,
      restrictBus_sum_of_disjoint_local (callTag_ne_ramTag hSmall) htblSupp,
      restrictBus_sum_of_disjoint_local (callTag_ne_ramTag hSmall) hclaimSupp,
      restrictBus_sum_of_disjoint_local (romTag_ne_ramTag hSmall) hromSupp,
      restrictBus_sum_of_disjoint_local (ramTag_ne_range16Tag hSmall).symm hr16Supp,
      add_zero]
  have hGR16 : restrictBus range16Tag G =
      restrictBus range16Tag fnL + restrictBus range16Tag memL + range16L := by
    simp only [G, restrictBus_add,
      restrictBus_eq_self_of_support range16Tag hr16Supp,
      restrictBus_sum_of_disjoint_local (callTag_ne_range16Tag hSmall) htblSupp,
      restrictBus_sum_of_disjoint_local (callTag_ne_range16Tag hSmall) hclaimSupp,
      restrictBus_sum_of_disjoint_local (romTag_ne_range16Tag hSmall) hromSupp,
      hsiNotR16, add_zero]
  have hGSi : restrictBus sliceInitTag G =
      restrictBus sliceInitTag fnL + restrictBus sliceInitTag sliceInitL := by
    simp only [G, restrictBus_add,
      restrictBus_sum_of_disjoint_local (callTag_ne_sliceInitTag hSmall) htblSupp,
      restrictBus_sum_of_disjoint_local (callTag_ne_sliceInitTag hSmall) hclaimSupp,
      restrictBus_sum_of_disjoint_local (romTag_ne_sliceInitTag hSmall) hromSupp,
      hmemNotSi,
      restrictBus_sum_of_disjoint_local (range16Tag_ne_sliceInitTag hSmall) hr16Supp,
      add_zero]
  rw [htot]
  change G = 0 ↔ _
  constructor
  · intro hG0
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [← hGCall, hG0, restrictBus_zero]
    · rw [← hGRom, hG0, restrictBus_zero]
    · rw [← hGRam, hG0, restrictBus_zero]
    · rw [← hGR16, hG0, restrictBus_zero]
    · rw [← hGSi, hG0, restrictBus_zero]
  · rintro ⟨hC, hRo, hRa, hR16, hSi⟩
    ext t
    have hAt : ∀ tag : Nat, t.head? = some (tag : F) → restrictBus tag G = 0 → G t = 0 := by
      intro tag htag hzero
      have := congrArg (fun L : Ledger F => L t) hzero
      simpa [restrictBus_apply, htag] using this
    by_cases hc : t.head? = some (callTag : F)
    · exact hAt callTag hc (hGCall.trans hC)
    by_cases hro : t.head? = some (romTag : F)
    · exact hAt romTag hro (hGRom.trans hRo)
    by_cases hra : t.head? = some (ramTag : F)
    · exact hAt ramTag hra (hGRam.trans hRa)
    by_cases hr16 : t.head? = some (range16Tag : F)
    · exact hAt range16Tag hr16 (hGR16.trans hR16)
    by_cases hsi : t.head? = some (sliceInitTag : F)
    · exact hAt sliceInitTag hsi (hGSi.trans hSi)
    have h0fn : fnL t = 0 := by
      by_contra hne
      rcases hfnSupp t hne with h | h | h | h | h
      · exact hc h
      · exact hro h
      · exact hra h
      · exact hr16 h
      · exact hsi h
    have h0tbl : tblL t = 0 := by by_contra hne; exact hc (htblSupp t hne)
    have h0rom : romL t = 0 := by by_contra hne; exact hro (hromSupp t hne)
    have h0mem : memL t = 0 := by
      by_contra hne
      rcases hmemSupp t hne with h | h
      · exact hra h
      · exact hr16 h
    have h0si : sliceInitL t = 0 := by
      by_contra hne
      rcases hsiSupp t hne with h | h
      · exact hsi h
      · exact hra h
    have h0r16 : range16L t = 0 := by by_contra hne; exact hr16 (hr16Supp t hne)
    have h0claim : claimLedger t = 0 := by by_contra hne; exact hc (hclaimSupp t hne)
    simp [G, h0fn, h0tbl, h0rom, h0mem, h0si, h0r16, h0claim]

end SortedMutChipAndSystemLowering

/-! ## 5. Chronological Tree Walk & Goldilocks Multi-STARK Bridge (`lowerSortedMutSystem_goldilocks_bridge`) -/

section SortedGoldilocksBridge

private abbrev GF := Aiur.Library.U32.Goldilocks.F

/-- Source of 1-lookup sorted RAM events for a node in the unified mutable `MutTree`:
either a mutable `SortedMutChip` row's `SortedRamOpEval`s or a 2-lookup `<SLICE_INIT:w>`
segment's bulk `.alloc`s. -/
inductive SortedRowRamSource (F : Type) where
  | fnOps (ops : List (SortedRamOpEval F))
  | sliceSeg (seg : MultiStark.SliceSegment F)
  deriving Repr

/-- Convert an evaluated 1-lookup `SortedRamOpEval F` paired with natural timestamp `curTsNat`
into a `SortedRamEvent F`. -/
def sortedOpEvalToEvent {F : Type} (op : SortedRamOpEval F) (curTsNat : Nat) :
    SortedRamEvent F :=
  { width := op.width
    addr := op.address
    curTs := curTsNat
    kind := op.kind.toOffline
    val := op.value.words }

/-- Convert a `<SLICE_INIT:w>` segment starting at natural timestamp `start` into
chronological `SortedRamEvent F`s (`.alloc`). -/
def sliceSegToSortedEvents {F : Type} [NatCast F] [Add F]
    (seg : MultiStark.SliceSegment F) (start : Nat) : List (SortedRamEvent F) :=
  (List.range seg.len).map fun (k : Nat) =>
    { width := seg.width
      addr := seg.base + (k : F)
      curTs := start + k
      kind := .alloc
      val := seg.init }

/-- Field-timestamped `SortedRamTuple F`s produced by one `SortedRowRamSource F`. -/
def SortedRowRamSource.tuples {F : Type} [NatCast F] [Add F] :
    SortedRowRamSource F → List (SortedRamTuple F)
  | .fnOps ops => ops.map fun op => (op.width, op.address, op.curTs, op.kind.toOffline, op.value.words)
  | .sliceSeg seg =>
      (List.range seg.len).map fun (k : Nat) =>
        (seg.width, seg.base + (k : F), seg.tStart + (k : F), .alloc, seg.init)

/-- Alignment between a `SortedRowRamSource F` and its `ActiveMutRow (MutBusMsg F) F`. -/
def SortedRowRamSource.MatchesRow {F : Type} [Field F] (src : SortedRowRamSource F)
    (row : Telescoping.ActiveMutRow (MutBusMsg F) F) : Prop :=
  match src with
  | .fnOps ops => ops.map (·.curTs) = row.ramTicks
  | .sliceSeg seg => 1 ≤ seg.len ∧ row = sliceSegmentToActiveRow seg

/-- Step-by-step chronological traversal pairing `.ramTick` steps with `SortedRamOpEval F`s. -/
def walkSortedStepsEvents {F : Type} :
    List (Telescoping.MutStep (MutBusMsg F) F) →
    List (SortedRamOpEval F) →
    List (Nat → Nat × List (SortedRamEvent F)) →
    Nat → Nat × List (SortedRamEvent F)
  | [], _, _, cur => (cur, [])
  | .ramTick _ :: rest, op :: ops, children, cur =>
      let (fin, restEvs) := walkSortedStepsEvents rest ops children (cur + 1)
      (fin, sortedOpEvalToEvent op cur :: restEvs)
  | .ramTick _ :: rest, [], children, cur =>
      walkSortedStepsEvents rest [] children (cur + 1)
  | .mutCall _ :: rest, ops, [], cur =>
      walkSortedStepsEvents rest ops [] cur
  | .mutCall _ :: rest, ops, childFn :: restFns, cur =>
      let (afterChild, childEvs) := childFn cur
      let (fin, restEvs) := walkSortedStepsEvents rest ops restFns afterChild
      (fin, childEvs ++ restEvs)

/-- Unified chronological pre-order traversal of a `MutTree` collecting 1-lookup
`SortedRamEvent F`s from both function rows and `<SLICE_INIT:w>` segments. -/
def walkSortedTreeEvents {F : Type} [Field F]
    {rows : List (Telescoping.ActiveMutRow (MutBusMsg F) F)}
    (rowSrc : Fin rows.length → SortedRowRamSource F) :
    Telescoping.MutTree rows → Nat → Nat × List (SortedRamEvent F)
  | .node idx children, start =>
      match rowSrc idx with
      | .fnOps ops =>
          walkSortedStepsEvents (rows[idx]).steps ops
            (children.attach.map fun ⟨c, _⟩ => walkSortedTreeEvents rowSrc c) (start + 1)
      | .sliceSeg seg =>
          (start + seg.len, sliceSegToSortedEvents seg start)

@[simp] theorem walkSortedTreeEvents_node_fnOps {F : Type} [Field F]
    {rows : List (Telescoping.ActiveMutRow (MutBusMsg F) F)}
    (rowSrc : Fin rows.length → SortedRowRamSource F)
    (idx : Fin rows.length) (children : List (Telescoping.MutTree rows)) (start : Nat)
    {ops : List (SortedRamOpEval F)} (hsrc : rowSrc idx = .fnOps ops) :
    walkSortedTreeEvents rowSrc (.node idx children) start =
      walkSortedStepsEvents (rows[idx]).steps ops
        (children.map (walkSortedTreeEvents rowSrc)) (start + 1) := by
  simp [walkSortedTreeEvents, hsrc]

@[simp] theorem walkSortedTreeEvents_node_sliceSeg {F : Type} [Field F]
    {rows : List (Telescoping.ActiveMutRow (MutBusMsg F) F)}
    (rowSrc : Fin rows.length → SortedRowRamSource F)
    (idx : Fin rows.length) (children : List (Telescoping.MutTree rows)) (start : Nat)
    {seg : MultiStark.SliceSegment F} (hsrc : rowSrc idx = .sliceSeg seg) :
    walkSortedTreeEvents rowSrc (.node idx children) start =
      (start + seg.len, sliceSegToSortedEvents seg start) := by
  simp [walkSortedTreeEvents, hsrc]

/-- Chronological list of all `SortedRamEvent F`s extracted from a unified `MutTree`. -/
def treeAllSortedRamEvents {F : Type} [Field F]
    {rows : List (Telescoping.ActiveMutRow (MutBusMsg F) F)}
    (rowSrc : Fin rows.length → SortedRowRamSource F)
    (t : Telescoping.MutTree rows) (start : Nat) : List (SortedRamEvent F) :=
  (walkSortedTreeEvents rowSrc t start).2

private theorem walkStepsWith_ramTicks_fst_local {F : Type} [Field F]
    (ts : List F) (cur : Nat) :
    (Telescoping.walkStepsWith
      (ts.map (fun x => (Telescoping.MutStep.ramTick x : Telescoping.MutStep (MutBusMsg F) F)))
      [] cur).1 = cur + ts.length := by
  induction ts generalizing cur with
  | nil => simp [Telescoping.walkStepsWith]
  | cons x rest ih =>
      simp only [List.map_cons, Telescoping.walkStepsWith, ih, List.length_cons]
      omega

private theorem walkSortedStepsEvents_spec {F : Type} [Field F]
    {rows : List (Telescoping.ActiveMutRow (MutBusMsg F) F)}
    (rowSrc : Fin rows.length → SortedRowRamSource F)
    (steps : List (Telescoping.MutStep (MutBusMsg F) F))
    (ops : List (SortedRamOpEval F))
    (children : List (Telescoping.MutTree rows))
    (cur : Nat) (finF : F)
    (hvalid : Telescoping.ValidSteps (cur : F) steps finF)
    (hmatchOps : ops.map (·.curTs) = steps.filterMap Telescoping.MutStep.ramTimestamp?)
    (hmatchCalls : children.map (fun c => (rows[c.rootIdx]).claim) =
      steps.filterMap Telescoping.MutStep.mutCall?)
    (hchild : ∀ c ∈ children, ∀ s : Nat,
      (rows[c.rootIdx]).claim.tIn = (s : F) →
      (walkSortedTreeEvents rowSrc c s).1 = (c.walkTree s).1 ∧
      (rows[c.rootIdx]).claim.tOut = ((walkSortedTreeEvents rowSrc c s).1 : F) ∧
      s < (walkSortedTreeEvents rowSrc c s).1 ∧
      (∀ e ∈ (walkSortedTreeEvents rowSrc c s).2,
        s ≤ e.curTs ∧ e.curTs < (walkSortedTreeEvents rowSrc c s).1) ∧
      (walkSortedTreeEvents rowSrc c s).2.Pairwise (fun a b => a.curTs < b.curTs) ∧
      ((walkSortedTreeEvents rowSrc c s).2.map SortedRamEvent.toTuple).Perm
        (c.indices.flatMap fun i => (rowSrc i).tuples)) :
    let resO := walkSortedStepsEvents steps ops (children.map (walkSortedTreeEvents rowSrc)) cur
    let resT := Telescoping.walkStepsWith steps (children.map Telescoping.MutTree.walkTree) cur
    resO.1 = resT.1 ∧
    (resO.1 : F) = finF ∧
    cur ≤ resO.1 ∧
    (∀ e ∈ resO.2, cur ≤ e.curTs ∧ e.curTs < resO.1) ∧
    resO.2.Pairwise (fun a b => a.curTs < b.curTs) ∧
    (resO.2.map SortedRamEvent.toTuple).Perm
      ((ops.map fun op => (op.width, op.address, op.curTs, op.kind.toOffline, op.value.words)) ++
        children.flatMap fun c => c.indices.flatMap fun i => (rowSrc i).tuples) := by
  induction steps generalizing ops children cur with
  | nil =>
      cases ops with
      | cons _ _ => simp at hmatchOps
      | nil =>
          cases children with
          | cons _ _ => simp at hmatchCalls
          | nil =>
              simp only [Telescoping.ValidSteps] at hvalid
              simp [walkSortedStepsEvents, Telescoping.walkStepsWith, hvalid]
  | cons step rest ih =>
      cases step with
      | ramTick ts =>
          cases ops with
          | nil => simp [Telescoping.MutStep.ramTimestamp?] at hmatchOps
          | cons op restOps =>
              rcases hvalid with ⟨htsEq, hrestValid⟩
              simp only [List.map_cons, List.filterMap_cons, Telescoping.MutStep.ramTimestamp?,
                List.cons.injEq] at hmatchOps
              rcases hmatchOps with ⟨hcurEq, hrestOps⟩
              have hcalls' : children.map (fun c => (rows[c.rootIdx]).claim) =
                  rest.filterMap Telescoping.MutStep.mutCall? := by
                simpa [List.filterMap_cons, Telescoping.MutStep.mutCall?] using hmatchCalls
              have hrestValid' : Telescoping.ValidSteps ((cur + 1 : Nat) : F) rest finF := by
                simpa [Nat.cast_add, Nat.cast_one] using hrestValid
              have ⟨h1, h2, h3, h4, h5, h6⟩ :=
                ih restOps children (cur + 1) hrestValid' hrestOps hcalls' hchild
              simp only [walkSortedStepsEvents, Telescoping.walkStepsWith, List.map_cons,
                List.cons_append]
              refine ⟨h1, h2, by omega, ?_, ?_, ?_⟩
              · intro e he
                rcases List.mem_cons.mp he with rfl | he'
                · simp [sortedOpEvalToEvent]; omega
                · have ⟨hlo, hhi⟩ := h4 e he'
                  exact ⟨by omega, hhi⟩
              · rw [List.pairwise_cons]
                refine ⟨fun e he => ?_, h5⟩
                have ⟨hlo, _⟩ := h4 e he
                simp only [sortedOpEvalToEvent]; omega
              · have hdesc : (sortedOpEvalToEvent op cur).toTuple =
                    (op.width, op.address, op.curTs, op.kind.toOffline, op.value.words) := by
                  simp [SortedRamEvent.toTuple, sortedOpEvalToEvent, hcurEq, htsEq]
                rw [hdesc]
                exact h6.cons _
      | mutCall c =>
          cases children with
          | nil => simp [Telescoping.MutStep.mutCall?] at hmatchCalls
          | cons ch restCh =>
              rcases hvalid with ⟨hcIn, hrestValid⟩
              have hops' : ops.map (·.curTs) =
                  rest.filterMap Telescoping.MutStep.ramTimestamp? := by
                simpa [List.filterMap_cons, Telescoping.MutStep.ramTimestamp?] using hmatchOps
              simp only [List.map_cons, List.filterMap_cons, Telescoping.MutStep.mutCall?,
                List.cons.injEq] at hmatchCalls
              rcases hmatchCalls with ⟨hchClaim, hrestCalls⟩
              have hchIn : (rows[ch.rootIdx]).claim.tIn = (cur : F) := by rw [hchClaim, hcIn]
              have ⟨hc1, hcOut, hcLt, hcRng, hcPw, hcPerm⟩ :=
                hchild ch List.mem_cons_self cur hchIn
              have hrestValid' :
                  Telescoping.ValidSteps ((walkSortedTreeEvents rowSrc ch cur).1 : F) rest finF := by
                rw [← hcOut, hchClaim]; exact hrestValid
              have ⟨hr1, hr2, hrLe, hrRng, hrPw, hrPerm⟩ :=
                ih ops restCh (walkSortedTreeEvents rowSrc ch cur).1 hrestValid' hops' hrestCalls
                  (fun d hd => hchild d (List.mem_cons_of_mem _ hd))
              simp only [walkSortedStepsEvents, Telescoping.walkStepsWith, List.map_cons,
                List.flatMap_cons]
              refine ⟨?_, hr2, by omega, ?_, ?_, ?_⟩
              · rw [← hc1]; exact hr1
              · intro e he
                rcases List.mem_append.mp he with he₁ | he₂
                · have ⟨hlo, hhi⟩ := hcRng e he₁
                  exact ⟨hlo, lt_of_lt_of_le hhi hrLe⟩
                · have ⟨hlo, hhi⟩ := hrRng e he₂
                  exact ⟨le_trans (le_of_lt hcLt) hlo, hhi⟩
              · rw [List.pairwise_append]
                refine ⟨hcPw, hrPw, fun a ha b hb => ?_⟩
                exact lt_of_lt_of_le (hcRng a ha).2 (hrRng b hb).1
              · rw [List.map_append]
                have h1 := hcPerm.append hrPerm
                have h2 :
                    ((ch.indices.flatMap fun i => (rowSrc i).tuples) ++
                      ((ops.map fun op => (op.width, op.address, op.curTs, op.kind.toOffline,
                          op.value.words)) ++
                        restCh.flatMap fun d => d.indices.flatMap fun i => (rowSrc i).tuples)).Perm
                    ((ops.map fun op => (op.width, op.address, op.curTs, op.kind.toOffline,
                        op.value.words)) ++
                      ((ch.indices.flatMap fun i => (rowSrc i).tuples) ++
                        restCh.flatMap fun d => d.indices.flatMap fun i => (rowSrc i).tuples)) := by
                  rw [← List.append_assoc, ← List.append_assoc]
                  exact List.perm_append_comm.append_right _
                exact h1.trans h2

private theorem walkSortedTreeEvents_spec {F : Type} [Field F]
    {rows : List (Telescoping.ActiveMutRow (MutBusMsg F) F)}
    (rowSrc : Fin rows.length → SortedRowRamSource F)
    (hmatch : ∀ i : Fin rows.length, (rowSrc i).MatchesRow rows[i])
    (htiming : ∀ r ∈ rows, r.ValidTiming)
    (t : Telescoping.MutTree rows) (hwf : t.WellFormed) (start : Nat)
    (hstart : (rows[t.rootIdx]).claim.tIn = (start : F)) :
    let res := walkSortedTreeEvents rowSrc t start
    res.1 = (t.walkTree start).1 ∧
    (rows[t.rootIdx]).claim.tOut = (res.1 : F) ∧
    start < res.1 ∧
    (∀ e ∈ res.2, start ≤ e.curTs ∧ e.curTs < res.1) ∧
    res.2.Pairwise (fun a b => a.curTs < b.curTs) ∧
    (res.2.map SortedRamEvent.toTuple).Perm
      (t.indices.flatMap fun i => (rowSrc i).tuples) := by
  match t with
  | .node idx children =>
      simp only [Telescoping.MutTree.rootIdx] at hstart ⊢
      rw [Telescoping.MutTree.wellFormed_node] at hwf
      rcases hwf with ⟨hcalls, hchWf⟩
      have hsrcMatch := hmatch idx
      cases hsrc : rowSrc idx with
      | fnOps ops =>
          rw [hsrc] at hsrcMatch
          have hvt : (rows[idx]).ValidTiming := htiming _ (List.getElem_mem idx.isLt)
          unfold Telescoping.ActiveMutRow.ValidTiming at hvt
          rw [hstart] at hvt
          have hvt' : Telescoping.ValidSteps ((start + 1 : Nat) : F) (rows[idx]).steps
              (rows[idx]).claim.tOut := by simpa [Nat.cast_add, Nat.cast_one] using hvt
          have hchild : ∀ c ∈ children, ∀ s : Nat,
              (rows[c.rootIdx]).claim.tIn = (s : F) →
              (walkSortedTreeEvents rowSrc c s).1 = (c.walkTree s).1 ∧
              (rows[c.rootIdx]).claim.tOut = ((walkSortedTreeEvents rowSrc c s).1 : F) ∧
              s < (walkSortedTreeEvents rowSrc c s).1 ∧
              (∀ e ∈ (walkSortedTreeEvents rowSrc c s).2,
                s ≤ e.curTs ∧ e.curTs < (walkSortedTreeEvents rowSrc c s).1) ∧
              (walkSortedTreeEvents rowSrc c s).2.Pairwise (fun a b => a.curTs < b.curTs) ∧
              ((walkSortedTreeEvents rowSrc c s).2.map SortedRamEvent.toTuple).Perm
                (c.indices.flatMap fun i => (rowSrc i).tuples) :=
            fun c hc s hs => walkSortedTreeEvents_spec rowSrc hmatch htiming c (hchWf c hc) s hs
          have ⟨h1, h2, h3, h4, h5, h6⟩ :=
            walkSortedStepsEvents_spec rowSrc (rows[idx]).steps ops children (start + 1)
              (rows[idx]).claim.tOut hvt' hsrcMatch hcalls hchild
          simp only [walkSortedTreeEvents_node_fnOps _ _ _ _ hsrc, Telescoping.MutTree.walkTree_node,
            Telescoping.MutTree.indices_node, List.flatMap_cons, List.flatMap_assoc, hsrc,
            SortedRowRamSource.tuples]
          refine ⟨h1, h2.symm, by omega, ?_, h5, h6⟩
          intro e he
          have ⟨hlo, hhi⟩ := h4 e he
          exact ⟨by omega, hhi⟩
      | sliceSeg seg =>
          rw [hsrc] at hsrcMatch
          rcases hsrcMatch with ⟨hlen1, hrowEq⟩
          have hcallsNil : (rows[idx]).mutCalls = [] := by
            rw [hrowEq]; exact sliceSegmentToActiveRow_mutCalls seg
          rw [hcallsNil] at hcalls
          have hchNil : children = [] := List.map_eq_nil_iff.mp hcalls
          subst hchNil
          have htStart : seg.tStart = (start : F) := by
            have h1 : (rows[idx]).claim.tIn = seg.tStart := by
              rw [hrowEq]; rfl
            exact h1.symm.trans hstart
          simp only [walkSortedTreeEvents_node_sliceSeg _ _ _ _ hsrc,
            Telescoping.MutTree.walkTree_node, Telescoping.MutTree.indices_node,
            List.map_nil, List.flatMap_nil, List.flatMap_cons, List.append_nil, hsrc,
            SortedRowRamSource.tuples]
          refine ⟨?_, ?_, by omega, ?_, ?_, ?_⟩
          · rw [hrowEq]
            simp only [sliceSegmentToActiveRow]
            have hwt := walkStepsWith_ramTicks_fst_local
              ((List.range (seg.len - 1)).map fun (k : Nat) =>
                seg.tStart + ((k + 1 : Nat) : F)) (start + 1)
            rw [List.map_map] at hwt
            have hlenR : ((List.range (seg.len - 1)).map fun (k : Nat) =>
                seg.tStart + ((k + 1 : Nat) : F)).length = seg.len - 1 := by simp
            rw [hlenR] at hwt
            have hfn : ((fun x => (Telescoping.MutStep.ramTick x :
                Telescoping.MutStep (MutBusMsg F) F)) ∘
                fun (k : Nat) => seg.tStart + ((k + 1 : Nat) : F)) =
              fun (k : Nat) => Telescoping.MutStep.ramTick (seg.tStart + ((k + 1 : Nat) : F)) := rfl
            rw [hfn] at hwt
            rw [hwt]
            omega
          · rw [hrowEq]
            simp only [sliceSegmentToActiveRow, htStart, Nat.cast_add]
          · intro e he
            unfold sliceSegToSortedEvents at he
            obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
            have hk' := List.mem_range.mp hk
            simp only; omega
          · unfold sliceSegToSortedEvents
            rw [List.pairwise_map]
            exact List.pairwise_lt_range.imp fun h => Nat.add_lt_add_left h start
          · unfold sliceSegToSortedEvents
            rw [List.map_map]
            have heq : (List.map (SortedRamEvent.toTuple ∘ fun (k : Nat) =>
                ({ width := seg.width, addr := seg.base + (k : F), curTs := start + k,
                   kind := .alloc, val := seg.init } : SortedRamEvent F)) (List.range seg.len)) =
              (List.range seg.len).map fun (k : Nat) =>
                (seg.width, seg.base + (k : F), seg.tStart + (k : F), .alloc, seg.init) := by
              apply List.map_congr_left
              intro k _
              simp [Function.comp_def, SortedRamEvent.toTuple, htStart, Nat.cast_add]
            rw [heq]
termination_by t

private theorem walkTree_fst_eq_totalOwnTicks_local {Msg F : Type} [Field F]
    {rows : List (Telescoping.ActiveMutRow Msg F)}
    (t : Telescoping.MutTree rows) (hwf : t.WellFormed) (start : Nat) :
    (t.walkTree start).1 = start + t.totalOwnTicks := by
  have hsteps : ∀ (steps : List (Telescoping.MutStep Msg F))
      (cs : List (Telescoping.MutTree rows)) (cur : Nat),
      cs.length = (steps.filterMap Telescoping.MutStep.mutCall?).length →
      (∀ c ∈ cs, ∀ s, (c.walkTree s).1 = s + c.totalOwnTicks) →
      (Telescoping.walkStepsWith steps (cs.map Telescoping.MutTree.walkTree) cur).1 =
        cur + (steps.filter Telescoping.MutStep.isRamTick).length +
          (cs.map Telescoping.MutTree.totalOwnTicks).sum := by
    intro steps
    induction steps with
    | nil =>
        intro cs cur hlen _
        cases cs with
        | nil => simp [Telescoping.walkStepsWith]
        | cons _ _ => simp at hlen
    | cons step rest ih =>
        intro cs cur hlen hch
        cases step with
        | ramTick _ =>
            simp only [Telescoping.walkStepsWith, List.filter_cons, Telescoping.MutStep.isRamTick,
              ↓reduceIte, List.length_cons]
            have hih := ih cs (cur + 1)
              (by simpa [List.filterMap_cons, Telescoping.MutStep.mutCall?] using hlen) hch
            omega
        | mutCall _ =>
            cases cs with
            | nil => simp [Telescoping.MutStep.mutCall?] at hlen
            | cons ch restCh =>
                simp only [List.map_cons, Telescoping.walkStepsWith, List.sum_cons,
                  List.filter_cons, Telescoping.MutStep.isRamTick, Bool.false_eq_true, ↓reduceIte]
                have hch1 := hch ch List.mem_cons_self cur
                have hih := ih restCh (ch.walkTree cur).1
                  (by simpa [List.filterMap_cons, Telescoping.MutStep.mutCall?] using hlen)
                  (fun d hd => hch d (List.mem_cons_of_mem _ hd))
                omega
  match t with
  | .node idx children =>
      rw [Telescoping.MutTree.wellFormed_node] at hwf
      rcases hwf with ⟨hcalls, hchWf⟩
      have hlen : children.length =
          ((rows[idx]).steps.filterMap Telescoping.MutStep.mutCall?).length := by
        simpa [Telescoping.ActiveMutRow.mutCalls] using congrArg List.length hcalls
      have hch : ∀ c ∈ children, ∀ s, (c.walkTree s).1 = s + c.totalOwnTicks :=
        fun c hc s => walkTree_fst_eq_totalOwnTicks_local c (hchWf c hc) s
      have hstep := hsteps (rows[idx]).steps children (start + 1) hlen hch
      simp only [Telescoping.MutTree.walkTree_node, Telescoping.MutTree.totalOwnTicks_node,
        Telescoping.ActiveMutRow.ownTicks]
      omega
termination_by t

/-! ### 5.1 Compiled Chip Specs & Active-Row Extraction for `SortedMutSystem` -/

/-- Input `(MutTy, wordCount)` signature shapes of a `SortedMutChip F`. -/
def sortedChipInShapes {F : Type} (c : SortedMutChip F) : List (MutTy × Nat) :=
  c.inputs.map fun v => (v.type, v.words.length)

/-- Output `(MutTy, wordCount)` signature shape of a `SortedMutChip F`. -/
def sortedChipOutShape {F : Type} (c : SortedMutChip F) : MutTy × Nat :=
  (c.output.type, c.output.words.length)

/-- Certified invariants on an offloaded 1-lookup `SortedMutChip F`.
Notice: NO `TsChecksConstrained`, NO `read oldVal = newVal` constraint — `<MEM_TRACE:w>`
enforces timestamp monotonicity and read continuity! -/
structure SortedMutChipCompiledSpec {F : Type} [Field F] [DecidableEq F]
    (chip : SortedMutChip F) : Prop where
  wellFormed : chip.wellFormed = true
  rangeConstrained : SortedRangeChecksConstrained chip
  enablesBool : ∀ a : Var → F, Satisfies chip.constraints a →
    (∀ s ∈ chip.sends, s.enable.denote a = 0 ∨ s.enable.denote a = 1) ∧
    (∀ m ∈ chip.memory, m.enable.denote a = 0 ∨ m.enable.denote a = 1) ∧
    (∀ op ∈ chip.ramOps, op.enable.denote a = 0 ∨ op.enable.denote a = 1) ∧
    (∀ rc ∈ chip.rangeChecks, rc.enable.denote a = 0 ∨ rc.enable.denote a = 1) ∧
    (∀ op ∈ chip.sliceInits, op.enable.denote a = 0 ∨ op.enable.denote a = 1)
  ramOpWidth : ∀ op ∈ chip.ramOps, op.value.words.length = op.width
  sliceInitSpec : ∀ op ∈ chip.sliceInits, op.init.words.length = op.width
  mutTiming : chip.isMutable = true → ∀ a : Var → F, Satisfies chip.constraints a →
    (chip.toActiveMutRowAssign a).ValidTiming ∧
    (chip.toActiveMutRowAssign a).mutCalls.Perm
      (chip.sends.filterMap (fun s =>
         if s.enable.denote a = 1 then s.callClaim? a else none) ++
       chip.sliceInits.filterMap (fun op =>
         if op.enable.denote a = 1 then some (op.callClaim a) else none)) ∧
    SortedMutEvent.activeRamOps a chip.events =
      chip.ramOps.filter (fun op => decide (op.enable.denote a = 1)) ∧
    SortedMutEvent.activeSliceInits a chip.events =
      chip.sliceInits.filter (fun op => decide (op.enable.denote a = 1))

/-- Callable-ID separation and signature-shape discipline on `SortedMutSystem F`. -/
structure SortedMutCallableDiscipline {F : Type} [Field F]
    (callableId : String → Nat) (system : SortedMutSystem F)
    (fixedMaps : List FixedMapMeta)
    (root : Telescoping.CallClaim (MutCallPayload F) F) : Prop where
  mutIdsInj : ∀ c₁ ∈ system.chips, c₁.isMutable = true →
    ∀ c₂ ∈ system.chips, c₂.isMutable = true →
    (callableId c₁.name : F) = (callableId c₂.name : F) → c₁ = c₂
  mutNameNotSliceInit : ∀ m ∈ system.chips, m.isMutable = true →
    ∀ w : Nat, m.name ≠ sliceInitChannel w
  pureDisjoint : ∀ c ∈ system.chips, c.isMutable = false →
    ∀ m ∈ system.chips, m.isMutable = true →
    (callableId c.name : F) ≠ (callableId m.name : F)
  pureSendDisjoint : ∀ c ∈ system.chips, ∀ s ∈ c.sends, s.timing = none →
    ∀ m ∈ system.chips, m.isMutable = true →
    (callableId s.channel : F) ≠ (callableId m.name : F)
  fixedMapDisjoint : ∀ fm ∈ fixedMaps,
    ∀ m ∈ system.chips, m.isMutable = true →
    (fm.callableId : F) ≠ (callableId m.name : F)
  mutSendTarget : ∀ c ∈ system.chips, ∀ s ∈ c.sends, s.timing.isSome = true →
    ∃ m ∈ system.chips, m.isMutable = true ∧ m.name = s.channel ∧
      s.args.map (fun v => (v.type, v.words.length)) = sortedChipInShapes m ∧
      (s.result.type, s.result.words.length) = sortedChipOutShape m
  rootTarget : ∃ m ∈ system.chips, m.isMutable = true ∧ m.name = root.msg.1 ∧
    PayloadHasShape (sortedChipInShapes m) (sortedChipOutShape m) root.msg

/-- Extracted record for one active mutable row (`chip.isMutable = true`, `active = 1`)
of a `SortedMutChip F`. -/
structure ExtractedSortedMutRow (F : Type) where
  chip : SortedMutChip F
  assign : Var → F
  activeRow : Telescoping.ActiveMutRow (MutCallPayload F) F
  ramOps : List (SortedRamOpEval F)
  sliceInits : List (SliceInitOpEval F)

/-- Extract all active mutable rows from one `(chip, tr)` pair. -/
def extractSortedChipMutRows {F : Type} [Field F] [DecidableEq F]
    (chip : SortedMutChip F) (tr : CircuitTrace F) : List (ExtractedSortedMutRow F) :=
  if chip.isMutable then
    (List.range tr.height).filterMap fun r =>
      let w := tr.mainRow r
      if w chip.numVars = 1 then
        some {
          chip := chip
          assign := w
          activeRow := chip.toActiveMutRowAssign w
          ramOps := (SortedMutEvent.activeRamOps w chip.events).map (·.eval w)
          sliceInits := (SortedMutEvent.activeSliceInits w chip.events).map (·.eval w)
        }
      else none
  else []

/-- Extract all active mutable rows across `(chips, fnTraces)`. -/
def extractSortedSystemMutRows {F : Type} [Field F] [DecidableEq F]
    (chips : List (SortedMutChip F)) (fnTraces : List (CircuitTrace F)) :
    List (ExtractedSortedMutRow F) :=
  (List.zipWith extractSortedChipMutRows chips fnTraces).flatten

/-- Extract all `RANGE16` limb values pushed by active rows of `(chip, tr)` (`rangeChecks`). -/
def extractSortedChipRange16Pushes {F : Type} [Field F] [DecidableEq F]
    (chip : SortedMutChip F) (tr : CircuitTrace F) : List F :=
  (List.range tr.height).flatMap fun r =>
    let w := tr.mainRow r
    if w chip.numVars = 1 then
      chip.rangeChecks.flatMap fun rc =>
        if rc.enable.denote w = 1 then rc.limbs.map w else []
    else []

/-- Extract all `RANGE16` limb values pushed by function chips across `(chips, fnTraces)`. -/
def extractSortedSystemRange16Pushes {F : Type} [Field F] [DecidableEq F]
    (chips : List (SortedMutChip F)) (fnTraces : List (CircuitTrace F)) : List F :=
  (List.zipWith extractSortedChipRange16Pushes chips fnTraces).flatten

/-- Restrict a `Ledger F` to mutable `CALL` tuples targeting a mutable chip in `system`. -/
noncomputable def restrictSortedMutCalls {F : Type} [Field F] [DecidableEq F]
    (callableId : String → Nat) (system : SortedMutSystem F) (L : Ledger F) : Ledger F :=
  L.filter fun t =>
    t.head? = some (callTag : F) ∧
    ∃ m ∈ system.chips, m.isMutable = true ∧ t.tail.head? = some (callableId m.name : F)

private theorem restrictSortedMutCalls_zero {F : Type} [Field F] [DecidableEq F]
    (callableId : String → Nat) (system : SortedMutSystem F) :
    restrictSortedMutCalls (F := F) callableId system 0 = 0 := by
  ext t; simp [restrictSortedMutCalls, Finsupp.filter_apply]

private theorem restrictSortedMutCalls_add {F : Type} [Field F] [DecidableEq F]
    (callableId : String → Nat) (system : SortedMutSystem F) (L₁ L₂ : Ledger F) :
    restrictSortedMutCalls callableId system (L₁ + L₂) =
      restrictSortedMutCalls callableId system L₁ + restrictSortedMutCalls callableId system L₂ := by
  ext t
  simp only [restrictSortedMutCalls, Finsupp.filter_apply, Finsupp.add_apply]
  split_ifs <;> simp

private theorem restrictSortedMutCalls_list_sum {F : Type} [Field F] [DecidableEq F]
    (callableId : String → Nat) (system : SortedMutSystem F) :
    ∀ Ls : List (Ledger F),
      restrictSortedMutCalls callableId system Ls.sum =
        (Ls.map (restrictSortedMutCalls callableId system)).sum
  | [] => by simp [restrictSortedMutCalls_zero]
  | L :: Ls => by simp [restrictSortedMutCalls_add, restrictSortedMutCalls_list_sum callableId system Ls]

private theorem restrictSortedMutCalls_restrictBus_call {F : Type} [Field F] [DecidableEq F]
    (callableId : String → Nat) (system : SortedMutSystem F) (L : Ledger F) :
    restrictSortedMutCalls callableId system (restrictBus callTag L) =
      restrictSortedMutCalls callableId system L := by
  ext t
  simp only [restrictSortedMutCalls, restrictBus_apply, Finsupp.filter_apply]
  split_ifs with h1 h2
  · rfl
  · exact absurd h1.1 h2
  · rfl

private theorem restrictSortedMutCalls_single_eq {F : Type} [Field F] [DecidableEq F]
    (callableId : String → Nat) (system : SortedMutSystem F)
    {t : List F} {v : F} (hhead : t.head? = some (callTag : F))
    (hmut : ∃ m ∈ system.chips, m.isMutable = true ∧ t.tail.head? = some (callableId m.name : F)) :
    restrictSortedMutCalls callableId system (Finsupp.single t v) = Finsupp.single t v := by
  ext k
  simp only [restrictSortedMutCalls, Finsupp.filter_apply]
  split_ifs with hk
  · rfl
  · simp only [Finsupp.single_apply]
    split_ifs with heq
    · subst heq; exact absurd ⟨hhead, hmut⟩ hk
    · rfl

private theorem restrictSortedMutCalls_single_zero {F : Type} [Field F] [DecidableEq F]
    (callableId : String → Nat) (system : SortedMutSystem F)
    {t : List F} {v : F}
    (hdisj : ∀ m ∈ system.chips, m.isMutable = true → t.tail.head? ≠ some (callableId m.name : F)) :
    restrictSortedMutCalls callableId system (Finsupp.single t v) = 0 := by
  ext k
  simp only [restrictSortedMutCalls, Finsupp.filter_apply, Finsupp.zero_apply]
  split_ifs with hk
  · simp only [Finsupp.single_apply]
    split_ifs with heq
    · subst heq
      rcases hk with ⟨_, m, hm, hmMut, htail⟩
      exact absurd htail (hdisj m hm hmMut)
    · rfl
  · rfl

private theorem sortedPure_chip_wellFormed_parts {F : Type} {chip : SortedMutChip F}
    (hwf : chip.wellFormed = true) (hpure : chip.isMutable = false) :
    chip.tIn = none ∧ chip.tOut = none ∧ chip.ramOps = [] ∧
      chip.sliceInits = [] ∧ chip.events = [] ∧ ∀ s ∈ chip.sends, s.timing = none := by
  simp only [SortedMutChip.wellFormed, hpure, Bool.and_eq_true, List.all_eq_true] at hwf
  have hmut := hwf.1.1.1.1.1.1.1.2
  cases htIn : chip.tIn with
  | some _ => simp [htIn] at hmut
  | none =>
      cases htOut : chip.tOut with
      | some _ => simp [htIn, htOut] at hmut
      | none =>
          simp only [htIn, htOut, Bool.and_eq_true, List.isEmpty_iff,
            List.all_eq_true, Option.isNone_iff_eq_none] at hmut
          exact ⟨rfl, rfl, hmut.1.1.1, hmut.1.1.2, hmut.1.2, hmut.2⟩

private theorem sortedMut_chip_wellFormed_timing {F : Type} {chip : SortedMutChip F}
    (hwf : chip.wellFormed = true) (hmut : chip.isMutable = true) :
    ∃ v e, chip.tIn = some v ∧ chip.tOut = some e := by
  simp only [SortedMutChip.wellFormed, hmut, Bool.and_eq_true] at hwf
  have hm := hwf.1.1.1.1.1.1.1.2
  cases htIn : chip.tIn with
  | none => simp [htIn] at hm
  | some v =>
      cases htOut : chip.tOut with
      | none => simp [htIn, htOut] at hm
      | some e => exact ⟨v, e, rfl, rfl⟩

private theorem sortedMutChip_receiveArgs_eval_mut {F : Type} [Field F] [DecidableEq F]
    (callableId : String → Nat) {chip : SortedMutChip F}
    (hmut : chip.isMutable = true) (hwf : chip.wellFormed = true)
    (tr : CircuitTrace F) (r : Nat) :
    (sortedMutChipReceiveArgs callableId chip).map (tr.evalExpr r) =
      encodeMutCallClaim callableId (chip.toActiveMutRowAssign (tr.mainRow r)).claim := by
  obtain ⟨v, e, hv, he⟩ := sortedMut_chip_wellFormed_timing hwf hmut
  have hwords : ∀ {α β : Type} (f : α → β) (w : MutWireValue α), (w.map f).words = w.words.map f :=
    fun _ _ => rfl
  simp only [sortedMutChipReceiveArgs, hmut, hv, he, encodeMutCallClaim,
    SortedMutChip.toActiveMutRowAssign, List.map_append, List.map_cons, List.map_nil,
    List.map_map, Function.comp_def, CircuitTrace.evalExpr, AirExpr.eval, eval_lowerPoly,
    List.flatMap_map, List.map_flatMap, hwords]

private theorem mutSend_eval_mut_local {F : Type} [Field F]
    (callableId : String → Nat) {s : MutSend F}
    {tIn : ArithExpr F} {tOut : Var} (htim : s.timing = some (tIn, tOut))
    (tr : CircuitTrace F) (r : Nat) :
    (lowerMutSend callableId s).args.map (tr.evalExpr r) =
      encodeMutCallClaim callableId
        ⟨(s.channel, s.args.map (MutWireValue.map (ArithExpr.denote (tr.mainRow r))),
          s.result.map (tr.mainRow r)), tIn.denote (tr.mainRow r), tr.mainRow r tOut⟩ := by
  have hwords : ∀ {α β : Type} (f : α → β) (w : MutWireValue α), (w.map f).words = w.words.map f :=
    fun _ _ => rfl
  simp only [lowerMutSend, htim, AirLookup.push, encodeMutCallClaim, List.map_append,
    List.map_cons, List.map_nil, List.map_map, Function.comp_def, CircuitTrace.evalExpr,
    AirExpr.eval, eval_lowerPoly, List.flatMap_map, List.map_flatMap, hwords]

private theorem sum_flatMap_eq_sum_map_sum_local {α M : Type*} [AddCommMonoid M]
    (xs : List α) (f : α → List M) :
    (xs.flatMap f).sum = (xs.map fun x => (f x).sum).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem sortedChip_range16_ledger_eq {F : Type} [Field F] [DecidableEq F]
    (hSmall : OfflineRam.SmallCast F 7)
    (callableId : String → Nat) (noMemoize : Bool) (chip : SortedMutChip F)
    (tr : CircuitTrace F)
    (hsat : InputAirSatisfied (lowerSortedMutChip callableId noMemoize chip) tr)
    (hbool : ∀ a : Var → F, Satisfies chip.constraints a →
      ∀ rc ∈ chip.rangeChecks, rc.enable.denote a = 0 ∨ rc.enable.denote a = 1) :
    restrictBus range16Tag (inputLedger (lowerSortedMutChip callableId noMemoize chip) tr) =
      ((extractSortedChipRange16Pushes chip tr).map fun x =>
        Finsupp.single (encodeRange16Tuple x) (1 : F)).sum := by
  have hrow : ∀ r < tr.height,
      restrictBus range16Tag (inputRowLedger (lowerSortedMutChip callableId noMemoize chip) tr r) =
      ((if tr.mainRow r chip.numVars = 1 then
          chip.rangeChecks.flatMap fun rc =>
            if rc.enable.denote (tr.mainRow r) = 1 then rc.limbs.map (tr.mainRow r) else []
        else []).map fun x => Finsupp.single (encodeRange16Tuple x) (1 : F)).sum := by
    intro r hr
    obtain ⟨h01, hinact, hactSound⟩ :=
      lowerSortedMutChip_row_sound callableId noMemoize chip tr r (hsat r hr)
    rcases h01 with h0 | h1
    · rw [(hinact h0).2, restrictBus_zero]; simp [h0]
    · have hcon := (hactSound h1).1
      have hboolRc := hbool (tr.mainRow r) hcon
      have hB := (lowerSortedMutChip_active_rowLedger_buses hSmall callableId noMemoize chip tr r h1).2.2.2.1
      simp only [h1, ↓reduceIte]
      rw [hB, List.map_flatMap, sum_flatMap_eq_sum_map_sum_local, sum_flatMap_eq_sum_map_sum_local]
      congr 1
      apply List.map_congr_left
      intro rc hrc
      rcases hboolRc rc hrc with hc0 | hc1
      · simp [hc0]
      · simp [hc1, List.map_map, Function.comp_def]
  unfold inputLedger extractSortedChipRange16Pushes
  rw [restrictBus_list_sum, List.map_map]
  have haux : ∀ (rs : List Nat), (∀ r ∈ rs, r < tr.height) →
      (rs.map (restrictBus range16Tag ∘ inputRowLedger (lowerSortedMutChip callableId noMemoize chip) tr)).sum =
      ((rs.flatMap fun r =>
        if tr.mainRow r chip.numVars = 1 then
          chip.rangeChecks.flatMap fun rc =>
            if rc.enable.denote (tr.mainRow r) = 1 then rc.limbs.map (tr.mainRow r) else []
        else []).map fun x => Finsupp.single (encodeRange16Tuple x) (1 : F)).sum := by
    intro rs hrs
    induction rs with
    | nil => simp
    | cons r rest ih =>
        simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
          List.sum_append, Function.comp_apply]
        rw [hrow r (hrs r List.mem_cons_self), ih (fun x hx => hrs x (List.mem_cons_of_mem _ hx))]
  exact haux (List.range tr.height) (fun r hr => List.mem_range.mp hr)

private theorem lowerSortedMutChip_extracted_ledgers {F : Type} [Field F] [DecidableEq F]
    (hSmall : OfflineRam.SmallCast F 7)
    (callableId : String → Nat) {system : SortedMutSystem F} {fixedMaps : List FixedMapMeta}
    {root : Telescoping.CallClaim (MutCallPayload F) F}
    (hdisc : SortedMutCallableDiscipline callableId system fixedMaps root)
    {chip : SortedMutChip F} (hmem : chip ∈ system.chips)
    (hspec : SortedMutChipCompiledSpec chip)
    (tr : CircuitTrace F)
    (hsat : InputAirSatisfied (lowerSortedMutChip callableId system.noMemoize chip) tr) :
    let ers := extractSortedChipMutRows chip tr
    let r16s := extractSortedChipRange16Pushes chip tr
    let L := inputLedger (lowerSortedMutChip callableId system.noMemoize chip) tr
    restrictSortedMutCalls callableId system L + restrictBus sliceInitTag L =
      (ers.map fun er =>
        let br := mapRowMsg eraseMutCallPayload er.activeRow
        Finsupp.single (encodeMutBusClaim callableId br.claim) (-1 : F) +
        (br.mutCalls.map fun c =>
          Finsupp.single (encodeMutBusClaim callableId c) (1 : F)).sum).sum ∧
    restrictBus ramTag L =
      ((ers.flatMap (·.ramOps)).map fun op =>
        Finsupp.single (encodeSortedRamTuple
          (op.width, op.address, op.curTs, op.kind.toOffline, op.value.words)) (1 : F)).sum ∧
    restrictBus range16Tag L =
      (r16s.map fun x => Finsupp.single (encodeRange16Tuple x) (1 : F)).sum := by
  have hrow : ∀ r < tr.height,
      let w := tr.mainRow r
      let rowL := inputRowLedger (lowerSortedMutChip callableId system.noMemoize chip) tr r
      (restrictSortedMutCalls callableId system rowL + restrictBus sliceInitTag rowL =
        if chip.isMutable = true ∧ w chip.numVars = 1 then
          let br := mapRowMsg eraseMutCallPayload (chip.toActiveMutRowAssign w)
          Finsupp.single (encodeMutBusClaim callableId br.claim) (-1 : F) +
            (br.mutCalls.map fun c => Finsupp.single (encodeMutBusClaim callableId c) (1 : F)).sum
        else 0) ∧
      (restrictBus ramTag rowL =
        if chip.isMutable = true ∧ w chip.numVars = 1 then
          (((SortedMutEvent.activeRamOps w chip.events).map (·.eval w)).map fun op =>
            Finsupp.single (encodeSortedRamTuple
              (op.width, op.address, op.curTs, op.kind.toOffline, op.value.words)) (1 : F)).sum
        else 0) := by
    intro r hr
    obtain ⟨h01, hinact, hactSound⟩ :=
      lowerSortedMutChip_row_sound callableId system.noMemoize chip tr r (hsat r hr)
    rcases h01 with h0 | h1
    · have hrow0 : inputRowLedger (lowerSortedMutChip callableId system.noMemoize chip) tr r = 0 :=
        (hinact h0).2
      simp only [hrow0, h0, zero_ne_one, and_false, ↓reduceIte, restrictSortedMutCalls_zero,
        restrictBus_zero, add_zero, and_self]
    · have hcon : Satisfies chip.constraints (tr.mainRow r) := (hactSound h1).1
      obtain ⟨hboolS, _, hboolR, _, hboolSi⟩ := hspec.enablesBool (tr.mainRow r) hcon
      obtain ⟨hBcall, _, hBram, _, hBsi⟩ :=
        lowerSortedMutChip_active_rowLedger_buses hSmall callableId system.noMemoize chip tr r h1
      cases hmut : chip.isMutable with
      | false =>
          obtain ⟨_, _, hramNil, hsiNil, _, hpureSends⟩ :=
            sortedPure_chip_wellFormed_parts hspec.wellFormed hmut
          have hcall0 : restrictSortedMutCalls callableId system
              (inputRowLedger (lowerSortedMutChip callableId system.noMemoize chip) tr r) = 0 := by
            rw [← restrictSortedMutCalls_restrictBus_call, hBcall, restrictSortedMutCalls_add]
            have hrec0 : restrictSortedMutCalls callableId system
                (Finsupp.single ((sortedMutChipReceiveArgs callableId chip).map (tr.evalExpr r))
                  (if chip.usesFixedActiveReceive system.noMemoize = true then (-1 : F)
                   else -(tr.mainRow r (chip.numVars + 1)))) = 0 := by
              apply restrictSortedMutCalls_single_zero
              intro m hm hmMut htail
              simp only [sortedMutChipReceiveArgs, hmut, List.map_append, List.map_cons,
                CircuitTrace.evalExpr, AirExpr.eval, List.cons_append, List.tail_cons,
                List.head?_cons, Option.some.injEq] at htail
              exact hdisc.pureDisjoint chip hmem hmut m hm hmMut htail
            have hsend0 : restrictSortedMutCalls callableId system
                (chip.sends.map fun s => airLookupLedger tr r (lowerMutSend callableId s)).sum = 0 := by
              rw [restrictSortedMutCalls_list_sum]
              apply List.sum_eq_zero
              intro L hL
              obtain ⟨L0, hL0, rfl⟩ := List.mem_map.mp hL
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hL0
              have htimNone := hpureSends s hs
              unfold airLookupLedger
              apply restrictSortedMutCalls_single_zero
              intro m hm hmMut htail
              simp only [lowerMutSend, htimNone, AirLookup.push, List.map_append,
                List.map_cons, CircuitTrace.evalExpr, AirExpr.eval, List.cons_append,
                List.tail_cons, List.head?_cons, Option.some.injEq] at htail
              exact hdisc.pureSendDisjoint chip hmem s hs htimNone m hm hmMut htail
            rw [hrec0, hsend0, add_zero]
          refine ⟨by simp [hcall0, hBsi, hsiNil], by simp [hBram, hramNil]⟩
      | true =>
          obtain ⟨_, hcallsPerm, hramOpsEq, _⟩ := hspec.mutTiming hmut (tr.mainRow r) hcon
          have hfix : chip.usesFixedActiveReceive system.noMemoize = true := by
            simp [SortedMutChip.usesFixedActiveReceive, hmut]
          have hcallMut : restrictSortedMutCalls callableId system
              (inputRowLedger (lowerSortedMutChip callableId system.noMemoize chip) tr r) =
              Finsupp.single (encodeMutCallClaim callableId (chip.toActiveMutRowAssign (tr.mainRow r)).claim)
                (-1 : F) +
              ((chip.sends.filterMap fun s =>
                if s.enable.denote (tr.mainRow r) = 1 then s.callClaim? (tr.mainRow r) else none).map
                fun c => Finsupp.single (encodeMutCallClaim callableId c) (1 : F)).sum := by
            rw [← restrictSortedMutCalls_restrictBus_call, hBcall, restrictSortedMutCalls_add,
              sortedMutChip_receiveArgs_eval_mut callableId hmut hspec.wellFormed tr r]
            simp only [hfix, ↓reduceIte]
            have hrecKeep : restrictSortedMutCalls callableId system
                (Finsupp.single (encodeMutCallClaim callableId
                  (chip.toActiveMutRowAssign (tr.mainRow r)).claim) (-1 : F)) =
                Finsupp.single (encodeMutCallClaim callableId
                  (chip.toActiveMutRowAssign (tr.mainRow r)).claim) (-1 : F) := by
              apply restrictSortedMutCalls_single_eq
              · simp [encodeMutCallClaim]
              · exact ⟨chip, hmem, hmut, by simp [encodeMutCallClaim, SortedMutChip.toActiveMutRowAssign]⟩
            rw [hrecKeep]
            congr 1
            rw [restrictSortedMutCalls_list_sum]
            have hsAux : ∀ (ss : List (MutSend F)),
                (∀ s ∈ ss, s ∈ chip.sends) →
                ((ss.map fun s => airLookupLedger tr r (lowerMutSend callableId s)).map
                  (restrictSortedMutCalls callableId system)).sum =
                ((ss.filterMap fun s =>
                  if s.enable.denote (tr.mainRow r) = 1 then s.callClaim? (tr.mainRow r) else none).map
                  fun c => Finsupp.single (encodeMutCallClaim callableId c) (1 : F)).sum := by
              intro ss hss
              induction ss with
              | nil => simp
              | cons s rest ih =>
                  have hsIn := hss s List.mem_cons_self
                  have hih := ih (fun x hx => hss x (List.mem_cons_of_mem _ hx))
                  simp only [List.map_cons, List.sum_cons, List.filterMap_cons]
                  rw [hih]
                  cases htim : s.timing with
                  | none =>
                      have hzero : restrictSortedMutCalls callableId system
                          (airLookupLedger tr r (lowerMutSend callableId s)) = 0 := by
                        unfold airLookupLedger
                        apply restrictSortedMutCalls_single_zero
                        intro m hm hmMut htail
                        simp only [lowerMutSend, htim, AirLookup.push, List.map_append,
                          List.map_cons, CircuitTrace.evalExpr, AirExpr.eval, List.cons_append,
                          List.tail_cons, List.head?_cons, Option.some.injEq] at htail
                        exact hdisc.pureSendDisjoint chip hmem s hsIn htim m hm hmMut htail
                      have hcallNone : s.callClaim? (tr.mainRow r) = none := by
                        simp [MutSend.callClaim?, MutSend.message, MutMessage.callClaim?, htim]
                      rw [hzero, zero_add]
                      split_ifs <;> simp [hcallNone]
                  | some pair =>
                      rcases pair with ⟨tInE, tOutV⟩
                      obtain ⟨m, hm, hmMut, hmName, _, _⟩ :=
                        hdisc.mutSendTarget chip hmem s hsIn (by simp [htim])
                      rcases hboolS s hsIn with hs0 | hs1
                      · have hl0 : airLookupLedger tr r (lowerMutSend callableId s) = 0 := by
                          unfold airLookupLedger
                          have hmul : tr.evalExpr r (lowerMutSend callableId s).multiplicity = 0 := by
                            simpa [lowerMutSend, AirLookup.push, evalExpr_lowerPoly] using hs0
                          simp [hmul]
                        simp [hl0, restrictSortedMutCalls_zero, hs0]
                      · have hclaim : s.callClaim? (tr.mainRow r) = some
                            ⟨(s.channel, s.args.map (MutWireValue.map (ArithExpr.denote (tr.mainRow r))),
                              s.result.map (tr.mainRow r)), tInE.denote (tr.mainRow r),
                              tr.mainRow r tOutV⟩ := by
                          simp [MutSend.callClaim?, MutSend.message, MutMessage.callClaim?,
                            MutMessage.payload, htim]
                        have hlEq : airLookupLedger tr r (lowerMutSend callableId s) =
                            Finsupp.single (encodeMutCallClaim callableId
                              ⟨(s.channel, s.args.map (MutWireValue.map (ArithExpr.denote (tr.mainRow r))),
                                s.result.map (tr.mainRow r)), tInE.denote (tr.mainRow r),
                                tr.mainRow r tOutV⟩) (1 : F) := by
                          unfold airLookupLedger
                          rw [mutSend_eval_mut_local callableId htim tr r]
                          have hmul : tr.evalExpr r (lowerMutSend callableId s).multiplicity = 1 := by
                            simpa [lowerMutSend, AirLookup.push, evalExpr_lowerPoly] using hs1
                          rw [hmul]
                        have hkeep : restrictSortedMutCalls callableId system
                            (airLookupLedger tr r (lowerMutSend callableId s)) =
                            Finsupp.single (encodeMutCallClaim callableId
                              ⟨(s.channel, s.args.map (MutWireValue.map (ArithExpr.denote (tr.mainRow r))),
                                s.result.map (tr.mainRow r)), tInE.denote (tr.mainRow r),
                                tr.mainRow r tOutV⟩) (1 : F) := by
                          rw [hlEq]
                          apply restrictSortedMutCalls_single_eq
                          · simp [encodeMutCallClaim]
                          · exact ⟨m, hm, hmMut, by simp [encodeMutCallClaim, hmName]⟩
                        simp [hs1, hclaim, hkeep]
            exact hsAux chip.sends (fun _ h => h)
          have hsiMut : restrictBus sliceInitTag
              (inputRowLedger (lowerSortedMutChip callableId system.noMemoize chip) tr r) =
              ((chip.sliceInits.filterMap fun op =>
                if op.enable.denote (tr.mainRow r) = 1 then some (op.callClaim (tr.mainRow r))
                else none).map fun c =>
                  Finsupp.single (encodeMutBusClaim callableId
                    (mapClaimMsg eraseMutCallPayload c)) (1 : F)).sum := by
            rw [hBsi]
            have haux : ∀ (ops : List (SliceInitOp F)),
                (∀ op ∈ ops, op ∈ chip.sliceInits) →
                (ops.map fun op =>
                  Finsupp.single (encodeSliceInitCall (sliceInitOpEvalToCall (op.eval (tr.mainRow r))))
                    (op.enable.denote (tr.mainRow r))).sum =
                ((ops.filterMap fun op =>
                  if op.enable.denote (tr.mainRow r) = 1 then some (op.callClaim (tr.mainRow r))
                  else none).map fun c =>
                    Finsupp.single (encodeMutBusClaim callableId
                      (mapClaimMsg eraseMutCallPayload c)) (1 : F)).sum := by
              intro ops hops
              induction ops with
              | nil => simp
              | cons op rest ih =>
                  have hopIn := hops op List.mem_cons_self
                  have hih := ih (fun x hx => hops x (List.mem_cons_of_mem _ hx))
                  simp only [List.map_cons, List.sum_cons, List.filterMap_cons]
                  rcases hboolSi op hopIn with h0 | h1'
                  · simp [h0, hih]
                  · simp only [h1', ↓reduceIte, List.map_cons, List.sum_cons]
                    rw [hih]
                    congr 1
                    have herase := eraseMutCallPayload_sliceInitOp op (tr.mainRow r)
                      (hspec.sliceInitSpec op hopIn)
                    have hwords : (op.init.map (ArithExpr.denote (tr.mainRow r))).words =
                        op.init.words.map (ArithExpr.denote (tr.mainRow r)) := rfl
                    simp only [SliceInitOp.callClaim, mapClaimMsg, herase, encodeMutBusClaim,
                      sliceInitOpEvalToCall, SliceInitOp.eval, hwords]
            exact haux chip.sliceInits (fun _ h => h)
          have hcombined : restrictSortedMutCalls callableId system
              (inputRowLedger (lowerSortedMutChip callableId system.noMemoize chip) tr r) +
              restrictBus sliceInitTag
                (inputRowLedger (lowerSortedMutChip callableId system.noMemoize chip) tr r) =
              let br := mapRowMsg eraseMutCallPayload (chip.toActiveMutRowAssign (tr.mainRow r))
              Finsupp.single (encodeMutBusClaim callableId br.claim) (-1 : F) +
              (br.mutCalls.map fun c =>
                Finsupp.single (encodeMutBusClaim callableId c) (1 : F)).sum := by
            dsimp only
            rw [hcallMut, hsiMut, add_assoc]
            have hrecBus : encodeMutBusClaim callableId
                (mapRowMsg eraseMutCallPayload (chip.toActiveMutRowAssign (tr.mainRow r))).claim =
                encodeMutCallClaim callableId (chip.toActiveMutRowAssign (tr.mainRow r)).claim := by
              have hne : ∀ w, (chip.toActiveMutRowAssign (tr.mainRow r)).claim.msg.1 ≠
                  sliceInitChannel w :=
                fun w => hdisc.mutNameNotSliceInit chip hmem hmut w
              simp [mapRowMsg, mapClaimMsg, eraseMutCallPayload_of_ne_sliceInit hne,
                encodeMutBusClaim]
            rw [hrecBus]
            congr 1
            have hsendBus :
                ((chip.sends.filterMap fun s =>
                  if s.enable.denote (tr.mainRow r) = 1 then s.callClaim? (tr.mainRow r) else none).map
                  fun c => Finsupp.single (encodeMutCallClaim callableId c) (1 : F)) =
                ((chip.sends.filterMap fun s =>
                  if s.enable.denote (tr.mainRow r) = 1 then s.callClaim? (tr.mainRow r) else none).map
                  fun c => Finsupp.single (encodeMutBusClaim callableId
                    (mapClaimMsg eraseMutCallPayload c)) (1 : F)) := by
              apply List.map_congr_left
              intro c hc
              obtain ⟨s, hs, hsome⟩ := List.mem_filterMap.mp hc
              split_ifs at hsome with hsEn
              cases htim : s.timing with
              | none => simp [MutSend.callClaim?, MutSend.message, MutMessage.callClaim?, htim] at hsome
              | some pair =>
                  simp only [MutSend.callClaim?, MutSend.message, MutMessage.callClaim?,
                    MutMessage.payload, htim, Option.map_some, Option.some.injEq] at hsome
                  subst hsome
                  obtain ⟨m, hm, hmMut, hmName, _, _⟩ :=
                    hdisc.mutSendTarget chip hmem s hs (by simp [htim])
                  have hne : ∀ w, s.channel ≠ sliceInitChannel w := by
                    intro w; rw [← hmName]; exact hdisc.mutNameNotSliceInit m hm hmMut w
                  simp [mapClaimMsg, eraseMutCallPayload_mk_of_ne_sliceInit hne, encodeMutBusClaim]
            rw [hsendBus, ← List.sum_append, ← List.map_append, mapRowMsg_mutCalls, List.map_map]
            exact ((hcallsPerm.map (fun c =>
              Finsupp.single (encodeMutBusClaim callableId
                (mapClaimMsg eraseMutCallPayload c)) (1 : F))).sum_eq).symm
          have hramMut : restrictBus ramTag
              (inputRowLedger (lowerSortedMutChip callableId system.noMemoize chip) tr r) =
              (((SortedMutEvent.activeRamOps (tr.mainRow r) chip.events).map (·.eval (tr.mainRow r))).map
                fun op =>
                  Finsupp.single (encodeSortedRamTuple
                    (op.width, op.address, op.curTs, op.kind.toOffline, op.value.words)) (1 : F)).sum := by
            rw [hBram, hramOpsEq, List.map_map]
            have haux : ∀ (ops : List (SortedRamOp F)),
                (∀ op ∈ ops, op.enable.denote (tr.mainRow r) = 0 ∨ op.enable.denote (tr.mainRow r) = 1) →
                (ops.map fun op =>
                  Finsupp.single (encodeSortedRamTuple
                    (op.width, op.address.denote (tr.mainRow r), op.curTs.denote (tr.mainRow r),
                      op.kind.toOffline, op.value.words.map (ArithExpr.denote (tr.mainRow r))))
                    (op.enable.denote (tr.mainRow r))).sum =
                ((ops.filter fun op => decide (op.enable.denote (tr.mainRow r) = 1)).map
                  ((fun op : SortedRamOpEval F =>
                    Finsupp.single (encodeSortedRamTuple
                      (op.width, op.address, op.curTs, op.kind.toOffline, op.value.words)) (1 : F)) ∘
                    fun op => op.eval (tr.mainRow r))).sum := by
              intro ops hops
              induction ops with
              | nil => simp
              | cons op rest ih =>
                  have hih := ih (fun x hx => hops x (List.mem_cons_of_mem _ hx))
                  simp only [List.map_cons, List.sum_cons, List.filter_cons]
                  rcases hops op List.mem_cons_self with h0 | h1'
                  · simp [h0, hih]
                  · simp only [h1', decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
                    have hwords : (op.value.map (ArithExpr.denote (tr.mainRow r))).words =
                        op.value.words.map (ArithExpr.denote (tr.mainRow r)) := rfl
                    exact congrArg₂ (· + ·) (by simp [SortedRamOp.eval, hwords]) hih
            exact haux chip.ramOps hboolR
          refine ⟨by simp [h1, hcombined], by simp [h1, hramMut]⟩
  have hsumFilterMap : ∀ {α : Type} (rs : List Nat) (f : Nat → Ledger F)
      (g : Nat → Option α) (h : α → Ledger F),
      (∀ r ∈ rs, f r = match g r with | some a => h a | none => 0) →
      (rs.map f).sum = ((rs.filterMap g).map h).sum := by
    intro α rs f g h heq
    induction rs with
    | nil => simp
    | cons r rest ih =>
        simp only [List.map_cons, List.sum_cons, List.filterMap_cons]
        rw [heq r List.mem_cons_self, ih (fun x hx => heq x (List.mem_cons_of_mem _ hx))]
        cases g r <;> simp
  have hsumAdd : ∀ (rs : List Nat) (f g : Nat → Ledger F),
      (rs.map f).sum + (rs.map g).sum = (rs.map fun r => f r + g r).sum := by
    intro rs f g
    induction rs with
    | nil => simp
    | cons r rest ih => simp [List.map_cons, List.sum_cons, ← ih]; abel
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · unfold inputLedger extractSortedChipMutRows
    rw [restrictSortedMutCalls_list_sum, restrictBus_list_sum, List.map_map, List.map_map, hsumAdd]
    cases hmut : chip.isMutable with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.map_nil, List.sum_nil]
        apply List.sum_eq_zero
        intro L hL
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hL
        have h := (hrow r (List.mem_range.mp hr)).1
        simpa [hmut] using h
    | true =>
        simp only [↓reduceIte]
        exact hsumFilterMap (List.range tr.height) _ _ _ fun r hr => by
          have h := (hrow r (List.mem_range.mp hr)).1
          dsimp only at h ⊢
          split_ifs with h1 <;> simpa [hmut, h1] using h
  · unfold inputLedger extractSortedChipMutRows
    rw [restrictBus_list_sum, List.map_map]
    cases hmut : chip.isMutable with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.flatMap_nil, List.map_nil, List.sum_nil]
        apply List.sum_eq_zero
        intro L hL
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hL
        have h := (hrow r (List.mem_range.mp hr)).2
        simpa [hmut] using h
    | true =>
        simp only [↓reduceIte, List.map_flatMap, sum_flatMap_eq_sum_map_sum_local]
        exact hsumFilterMap (List.range tr.height) _ _ _ fun r hr => by
          have h := (hrow r (List.mem_range.mp hr)).2
          split_ifs with h1 <;> simpa [hmut, h1] using h
  · exact sortedChip_range16_ledger_eq hSmall callableId system.noMemoize chip tr hsat
      (fun a ha => (hspec.enablesBool a ha).2.2.2.1)

/-! ### 5.2 Bus-to-Model Lifts & `lowerSortedMutSystem_goldilocks_bridge` -/

/-- Assign each index in `fnBusRows ++ segBusRows` its `SortedRowRamSource GF`. -/
def sortedBusRowRamSource (extracted : List (ExtractedSortedMutRow GF))
    (sliceSegs : List (MultiStark.SliceSegment GF))
    (i : Fin (extracted.map (fun er => mapRowMsg eraseMutCallPayload er.activeRow) ++
      sliceSegs.map sliceSegmentToActiveRow).length) : SortedRowRamSource GF :=
  if h : i.val < extracted.length then
    .fnOps (extracted[i.val]'h).ramOps
  else
    .sliceSeg (sliceSegs[i.val - extracted.length]'(by
      have hi := i.isLt
      simp only [List.length_append, List.length_map] at hi
      omega))

private theorem sorted_mapDomain_neg {α β G : Type*} [AddCommGroup G] (f : α → β) (L : α →₀ G) :
    Finsupp.mapDomain f (-L) = -(Finsupp.mapDomain f L) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← Finsupp.mapDomain_add, neg_add_cancel, Finsupp.mapDomain_zero]

private theorem sortedMutBusFieldBal_of_buses
    (callableId : String → Nat) (system : SortedMutSystem GF)
    (sliceWidths : List Nat) (fixedMaps : List FixedMapMeta) (logBlowup : Nat)
    (fnTraces tblTraces sliceInitTraces : List (CircuitTrace GF))
    (root : Telescoping.CallClaim (MutCallPayload GF) GF)
    (hspec : ∀ c ∈ system.chips, SortedMutChipCompiledSpec c)
    (hdisc : SortedMutCallableDiscipline callableId system fixedMaps root)
    (hSliceOpWidthsSmall : ∀ c ∈ system.chips, ∀ op ∈ c.sliceInits,
      op.width < Aiur.Library.U32.Goldilocks.modulus)
    (hSliceWidthsSmall : ∀ w ∈ sliceWidths, w < Aiur.Library.U32.Goldilocks.modulus)
    (hBusCall :
      restrictBus callTag
        (List.zipWith inputLedger
          (system.chips.map (lowerSortedMutChip callableId system.noMemoize)) fnTraces).sum +
      (List.zipWith inputLedger
        (lowerFixedTables (F := GF) fixedMaps logBlowup) tblTraces).sum +
      Finsupp.single (encodeMutCallClaim callableId root) (1 : GF) = 0)
    (hBusSi :
      restrictBus sliceInitTag
        (List.zipWith inputLedger
          (system.chips.map (lowerSortedMutChip callableId system.noMemoize)) fnTraces).sum +
      restrictBus sliceInitTag
        (List.zipWith inputLedger
          (sliceWidths.map (lowerSortedSliceInitChip (F := GF))) sliceInitTraces).sum = 0)
    (hfnBusEq :
      restrictSortedMutCalls callableId system
        (List.zipWith inputLedger
          (system.chips.map (lowerSortedMutChip callableId system.noMemoize)) fnTraces).sum +
      restrictBus sliceInitTag
        (List.zipWith inputLedger
          (system.chips.map (lowerSortedMutChip callableId system.noMemoize)) fnTraces).sum =
      ((extractSortedSystemMutRows system.chips fnTraces).map fun er =>
        let br := mapRowMsg eraseMutCallPayload er.activeRow
        Finsupp.single (encodeMutBusClaim callableId br.claim) (-1 : GF) +
        (br.mutCalls.map fun cl =>
          Finsupp.single (encodeMutBusClaim callableId cl) (1 : GF)).sum).sum)
    (hsiBusEq :
      restrictBus sliceInitTag
        (List.zipWith inputLedger
          (sliceWidths.map (lowerSortedSliceInitChip (F := GF))) sliceInitTraces).sum =
      ((extractSystemSliceSegmentsGF sliceWidths sliceInitTraces).map fun seg =>
        Finsupp.single (encodeMutBusClaim callableId (sliceSegmentToActiveRow seg).claim)
          (-1 : GF)).sum)
    (hErChip : ∀ er ∈ extractSortedSystemMutRows system.chips fnTraces,
      er.chip ∈ system.chips ∧ er.chip.isMutable = true ∧
      Satisfies er.chip.constraints er.assign ∧
      er.activeRow = er.chip.toActiveMutRowAssign er.assign)
    (hSegInfo : ∀ seg ∈ extractSystemSliceSegmentsGF sliceWidths sliceInitTraces,
      seg.width ∈ sliceWidths ∧ seg.init.length = seg.width) :
    let extracted := extractSortedSystemMutRows system.chips fnTraces
    let sliceSegs := extractSystemSliceSegmentsGF sliceWidths sliceInitTraces
    let allBusRows :=
      extracted.map (fun er => mapRowMsg eraseMutCallPayload er.activeRow) ++
      sliceSegs.map sliceSegmentToActiveRow
    let rootBus : Telescoping.CallClaim (MutBusMsg GF) GF :=
      ⟨.fnCall root.msg, root.tIn, root.tOut⟩
    Telescoping.provideLedger allBusRows - Telescoping.demandLedger allBusRows rootBus = 0 := by
  dsimp only
  set extracted := extractSortedSystemMutRows system.chips fnTraces
  set sliceSegs := extractSystemSliceSegmentsGF sliceWidths sliceInitTraces
  set fnBusRows := extracted.map (fun er => mapRowMsg eraseMutCallPayload er.activeRow)
  set segBusRows := sliceSegs.map sliceSegmentToActiveRow
  set allBusRows := fnBusRows ++ segBusRows
  set rootBus : Telescoping.CallClaim (MutBusMsg GF) GF := ⟨.fnCall root.msg, root.tIn, root.tOut⟩
  have hprojCall := congrArg (restrictSortedMutCalls callableId system) hBusCall
  rw [restrictSortedMutCalls_zero, restrictSortedMutCalls_add, restrictSortedMutCalls_add,
    restrictSortedMutCalls_restrictBus_call] at hprojCall
  have htbl0 : restrictSortedMutCalls callableId system
      (List.zipWith inputLedger (lowerFixedTables (F := GF) fixedMaps logBlowup)
        tblTraces).sum = 0 := by
    ext t
    simp only [restrictSortedMutCalls, Finsupp.filter_apply, Finsupp.zero_apply]
    split_ifs with ht
    · by_contra hne
      obtain ⟨_, fm, hfm, htail⟩ :=
        lowerFixedTables_ledger_support fixedMaps logBlowup tblTraces t hne
      rcases ht with ⟨_, m, hm, hmMut, htailM⟩
      rw [htail] at htailM
      exact hdisc.fixedMapDisjoint fm hfm m hm hmMut (Option.some.inj htailM)
    · rfl
  have hrootKeep : restrictSortedMutCalls callableId system
      (Finsupp.single (encodeMutCallClaim callableId root) (1 : GF)) =
      Finsupp.single (encodeMutCallClaim callableId root) (1 : GF) := by
    apply restrictSortedMutCalls_single_eq
    · simp [encodeMutCallClaim]
    · obtain ⟨m, hm, hmMut, hmName, _⟩ := hdisc.rootTarget
      exact ⟨m, hm, hmMut, by simp [encodeMutCallClaim, hmName]⟩
  rw [htbl0, add_zero, hrootKeep] at hprojCall
  have hCombZero :
      (allBusRows.map fun br =>
        Finsupp.single (encodeMutBusClaim callableId br.claim) (-1 : GF) +
        (br.mutCalls.map fun cl =>
          Finsupp.single (encodeMutBusClaim callableId cl) (1 : GF)).sum).sum +
      Finsupp.single (encodeMutBusClaim callableId rootBus) (1 : GF) = 0 := by
    have hsumZero :
        (restrictSortedMutCalls callableId system
          (List.zipWith inputLedger
            (system.chips.map (lowerSortedMutChip callableId system.noMemoize)) fnTraces).sum +
          Finsupp.single (encodeMutCallClaim callableId root) (1 : GF)) +
        (restrictBus sliceInitTag
          (List.zipWith inputLedger
            (system.chips.map (lowerSortedMutChip callableId system.noMemoize)) fnTraces).sum +
          restrictBus sliceInitTag
            (List.zipWith inputLedger
              (sliceWidths.map (lowerSortedSliceInitChip (F := GF))) sliceInitTraces).sum) = 0 := by
      rw [hprojCall, hBusSi, add_zero]
    have hrearr :
        (restrictSortedMutCalls callableId system
          (List.zipWith inputLedger
            (system.chips.map (lowerSortedMutChip callableId system.noMemoize)) fnTraces).sum +
          restrictBus sliceInitTag
            (List.zipWith inputLedger
              (system.chips.map (lowerSortedMutChip callableId system.noMemoize)) fnTraces).sum) +
        restrictBus sliceInitTag
          (List.zipWith inputLedger
            (sliceWidths.map (lowerSortedSliceInitChip (F := GF))) sliceInitTraces).sum +
        Finsupp.single (encodeMutCallClaim callableId root) (1 : GF) = 0 := by
      rw [← hsumZero]; abel
    rw [hfnBusEq, hsiBusEq] at hrearr
    have hallExpand :
        (allBusRows.map fun br =>
          Finsupp.single (encodeMutBusClaim callableId br.claim) (-1 : GF) +
          (br.mutCalls.map fun cl =>
            Finsupp.single (encodeMutBusClaim callableId cl) (1 : GF)).sum).sum =
        (extracted.map fun er =>
          let br := mapRowMsg eraseMutCallPayload er.activeRow
          Finsupp.single (encodeMutBusClaim callableId br.claim) (-1 : GF) +
          (br.mutCalls.map fun cl =>
            Finsupp.single (encodeMutBusClaim callableId cl) (1 : GF)).sum).sum +
        (sliceSegs.map fun seg =>
          Finsupp.single (encodeMutBusClaim callableId (sliceSegmentToActiveRow seg).claim)
            (-1 : GF)).sum := by
      simp only [allBusRows, fnBusRows, segBusRows, List.map_append, List.sum_append,
        List.map_map, Function.comp_def, sliceSegmentToActiveRow_mutCalls, List.map_nil,
        List.sum_nil, add_zero]
    rw [hallExpand]
    simpa [encodeMutBusClaim, rootBus] using hrearr
  have hmapEq :
      Finsupp.mapDomain (encodeMutBusClaim (F := GF) callableId)
        (Telescoping.provideLedger allBusRows - Telescoping.demandLedger allBusRows rootBus) =
      -((allBusRows.map fun br =>
          Finsupp.single (encodeMutBusClaim callableId br.claim) (-1 : GF) +
          (br.mutCalls.map fun cl =>
            Finsupp.single (encodeMutBusClaim callableId cl) (1 : GF)).sum).sum +
        Finsupp.single (encodeMutBusClaim callableId rootBus) (1 : GF)) := by
    rw [sub_eq_add_neg, Finsupp.mapDomain_add]
    have hprov : Finsupp.mapDomain (encodeMutBusClaim (F := GF) callableId)
        (Telescoping.provideLedger allBusRows) =
        (allBusRows.map fun br =>
          Finsupp.single (encodeMutBusClaim callableId br.claim) (1 : GF)).sum := by
      rw [Telescoping.provideLedger_eq_sum, mapDomain_list_sum]
      simp only [List.map_map, Function.comp_def, Finsupp.mapDomain_single]
    have hdem : Finsupp.mapDomain (encodeMutBusClaim (F := GF) callableId)
        (-(Telescoping.demandLedger allBusRows rootBus)) =
        -(Finsupp.single (encodeMutBusClaim callableId rootBus) (1 : GF)) +
        -((allBusRows.map fun br =>
          (br.mutCalls.map fun cl =>
            Finsupp.single (encodeMutBusClaim callableId cl) (1 : GF)).sum).sum) := by
      rw [sorted_mapDomain_neg, Telescoping.demandLedger_eq_single_add, Finsupp.mapDomain_add,
        Finsupp.mapDomain_single, neg_add, mapDomain_list_sum]
      congr 1; congr 1
      simp only [List.map_flatMap, sum_flatMap_eq_sum_map_sum_local, List.map_map,
        Function.comp_def, Finsupp.mapDomain_single]
    rw [hprov, hdem]
    have hnegSum :
        -((allBusRows.map fun br =>
            Finsupp.single (encodeMutBusClaim callableId br.claim) (-1 : GF) +
            (br.mutCalls.map fun cl =>
              Finsupp.single (encodeMutBusClaim callableId cl) (1 : GF)).sum).sum) =
        (allBusRows.map fun br =>
          Finsupp.single (encodeMutBusClaim callableId br.claim) (1 : GF)).sum +
        -((allBusRows.map fun br =>
          (br.mutCalls.map fun cl =>
            Finsupp.single (encodeMutBusClaim callableId cl) (1 : GF)).sum).sum) := by
      clear hCombZero hprov hdem hBusCall hBusSi hfnBusEq hsiBusEq hErChip hSegInfo
        hprojCall htbl0 hrootKeep
      induction allBusRows with
      | nil => simp
      | cons br rest ih =>
          simp only [List.map_cons, List.sum_cons, neg_add, Finsupp.single_neg, neg_neg] at ih ⊢
          rw [ih]; abel
    rw [neg_add, hnegSum]; abel
  have hmapZero :
      Finsupp.mapDomain (encodeMutBusClaim (F := GF) callableId)
        (Telescoping.provideLedger allBusRows - Telescoping.demandLedger allBusRows rootBus) = 0 := by
    rw [hmapEq, hCombZero, neg_zero]
  have hMod : OfflineRam.SmallCast GF Aiur.Library.U32.Goldilocks.modulus :=
    OfflineRam.smallCast_zmod Aiur.Library.U32.Goldilocks.modulus le_rfl
  let inSh : String → List (MutTy × Nat) := fun nm =>
    match system.chips.find? (fun c => c.isMutable && (c.name == nm)) with
    | some m => sortedChipInShapes m
    | none => []
  let outSh : String → MutTy × Nat := fun nm =>
    match system.chips.find? (fun c => c.isMutable && (c.name == nm)) with
    | some m => sortedChipOutShape m
    | none => (.field, 0)
  have hfindMut : ∀ m ∈ system.chips, m.isMutable = true →
      system.chips.find? (fun c => c.isMutable && (c.name == m.name)) = some m := by
    intro m hm hmut
    cases hf : system.chips.find? (fun c => c.isMutable && (c.name == m.name)) with
    | none =>
        have hnone := List.find?_eq_none.mp hf m hm
        simp [hmut] at hnone
    | some m' =>
        have hm'Mem := List.mem_of_find?_eq_some hf
        have hm'Pred := List.find?_some (p := fun c : SortedMutChip GF => c.isMutable && (c.name == m.name)) hf
        simp only [Bool.and_eq_true, beq_iff_eq] at hm'Pred
        have heq : m' = m := hdisc.mutIdsInj m' hm'Mem hm'Pred.1 m hm hmut (by rw [hm'Pred.2])
        rw [heq]
  let Sfn : Set (Telescoping.CallClaim (MutCallPayload GF) GF) :=
    {c | ∃ m ∈ system.chips, m.isMutable = true ∧ m.name = c.msg.1 ∧
         PayloadHasShape (sortedChipInShapes m) (sortedChipOutShape m) c.msg}
  have hinjFn : Set.InjOn (encodeMutCallClaim (F := GF) callableId) Sfn := by
    refine encodeMutCallClaim_injOn callableId inSh outSh Sfn ?_ ?_
    · intro c₁ hc₁ c₂ hc₂ hidEq
      obtain ⟨m₁, hm₁, hm₁Mut, hm₁Name, _⟩ := hc₁
      obtain ⟨m₂, hm₂, hm₂Mut, hm₂Name, _⟩ := hc₂
      have hmEq : m₁ = m₂ := hdisc.mutIdsInj m₁ hm₁ hm₁Mut m₂ hm₂ hm₂Mut
        (by rw [hm₁Name, hm₂Name]; exact hidEq)
      rw [← hm₁Name, ← hm₂Name, hmEq]
    · intro c hc
      obtain ⟨m, hm, hmut, hname, hsh⟩ := hc
      simpa only [inSh, outSh, ← hname, hfindMut m hm hmut] using hsh
  let S : Set (Telescoping.CallClaim (MutBusMsg GF) GF) :=
    {c | match c.msg with
         | .fnCall p => (⟨p, c.tIn, c.tOut⟩ : Telescoping.CallClaim (MutCallPayload GF) GF) ∈ Sfn
         | .sliceInit w _ init _ => w < Aiur.Library.U32.Goldilocks.modulus ∧ init.length = w}
  have hinjS : Set.InjOn (encodeMutBusClaim (F := GF) callableId) S := by
    intro c₁ hc₁ c₂ hc₂ heq
    rcases c₁ with ⟨m₁, tI₁, tO₁⟩
    rcases c₂ with ⟨m₂, tI₂, tO₂⟩
    cases m₁ with
    | fnCall p₁ =>
        cases m₂ with
        | fnCall p₂ =>
            have h := hinjFn hc₁ hc₂ heq
            simp only [Telescoping.CallClaim.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩; rfl
        | sliceInit w₂ len₂ init₂ base₂ =>
            have hhd := congrArg List.head? heq
            simp only [encodeMutBusClaim, encodeMutCallClaim, encodeSliceInitCall,
              List.cons_append, List.head?_cons, Option.some.injEq] at hhd
            exact absurd hhd (callTag_ne_sliceInitTag smallCast_goldilocks_seven)
    | sliceInit w₁ len₁ init₁ base₁ =>
        cases m₂ with
        | fnCall p₂ =>
            have hhd := congrArg List.head? heq
            simp only [encodeMutBusClaim, encodeMutCallClaim, encodeSliceInitCall,
              List.cons_append, List.head?_cons, Option.some.injEq] at hhd
            exact absurd hhd.symm (callTag_ne_sliceInitTag smallCast_goldilocks_seven)
        | sliceInit w₂ len₂ init₂ base₂ =>
            have h := encodeSliceInitCall_injOn hMod hc₁ hc₂ heq
            simp only [Slice.SliceInitCall.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
  have hwt : ∀ {α β : Type} (f : α → β) (w : MutWireValue α), (w.map f).type = w.type :=
    fun _ _ => rfl
  have hww : ∀ {α β : Type} (f : α → β) (w : MutWireValue α), (w.map f).words = w.words.map f :=
    fun _ _ => rfl
  have hclaimInS : ∀ c ∈ allBusRows.map (·.claim), c ∈ S := by
    intro c hc
    obtain ⟨br, hbr, rfl⟩ := List.mem_map.mp hc
    rcases List.mem_append.mp hbr with hfn | hseg
    · obtain ⟨er, her, rfl⟩ := List.mem_map.mp hfn
      obtain ⟨hcmem, hcmut, _, har⟩ := hErChip er her
      have hne : ∀ w, er.activeRow.claim.msg.1 ≠ sliceInitChannel w := by
        rw [har]; exact fun w => hdisc.mutNameNotSliceInit er.chip hcmem hcmut w
      simp only [S, Set.mem_setOf_eq, mapRowMsg, mapClaimMsg,
        eraseMutCallPayload_of_ne_sliceInit hne]
      rw [har]
      refine ⟨er.chip, hcmem, hcmut, rfl, ?_, ?_⟩
      · simp [SortedMutChip.toActiveMutRowAssign, sortedChipInShapes, List.map_map,
          Function.comp_def, hwt, hww]
      · simp [SortedMutChip.toActiveMutRowAssign, sortedChipOutShape, hwt, hww]
    · obtain ⟨seg, hsegMem, rfl⟩ := List.mem_map.mp hseg
      obtain ⟨hwMem, hinitLen⟩ := hSegInfo seg hsegMem
      exact ⟨hSliceWidthsSmall seg.width hwMem, hinitLen⟩
  have hdemInS : ∀ c ∈ rootBus :: allBusRows.flatMap (·.mutCalls), c ∈ S := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hmemD
    · exact hdisc.rootTarget
    · obtain ⟨br, hbr, hcBr⟩ := List.mem_flatMap.mp hmemD
      rcases List.mem_append.mp hbr with hfn | hseg
      · obtain ⟨er, her, rfl⟩ := List.mem_map.mp hfn
        obtain ⟨hcmem, hcmut, hcon, har⟩ := hErChip er her
        rw [mapRowMsg_mutCalls] at hcBr
        obtain ⟨rawC, hrawC, rfl⟩ := List.mem_map.mp hcBr
        have hperm := ((hspec er.chip hcmem).mutTiming hcmut er.assign hcon).2.1
        rw [har] at hrawC
        have hrawIn := hperm.subset hrawC
        rcases List.mem_append.mp hrawIn with hsendIn | hsiIn
        · obtain ⟨s, hs, hsome⟩ := List.mem_filterMap.mp hsendIn
          split_ifs at hsome with hen1
          cases htim : s.timing with
          | none => simp [MutSend.callClaim?, MutSend.message, MutMessage.callClaim?, htim] at hsome
          | some pair =>
              simp only [MutSend.callClaim?, MutSend.message, MutMessage.callClaim?,
                MutMessage.payload, htim, Option.map_some, Option.some.injEq] at hsome
              subst hsome
              obtain ⟨m, hm, hmMut, hmName, hInS, hOutS⟩ :=
                hdisc.mutSendTarget er.chip hcmem s hs (by simp [htim])
              have hne : ∀ w, s.channel ≠ sliceInitChannel w := by
                intro w; rw [← hmName]; exact hdisc.mutNameNotSliceInit m hm hmMut w
              simp only [S, Set.mem_setOf_eq, mapClaimMsg,
                eraseMutCallPayload_mk_of_ne_sliceInit hne]
              refine ⟨m, hm, hmMut, hmName, ?_, ?_⟩
              · simpa [List.map_map, Function.comp_def, hwt, hww] using hInS
              · simpa [hwt, hww] using hOutS
        · obtain ⟨op, hop, hsome⟩ := List.mem_filterMap.mp hsiIn
          split_ifs at hsome with hen1
          simp only [Option.some.injEq] at hsome
          subst hsome
          have herase := eraseMutCallPayload_sliceInitOp op er.assign
            ((hspec er.chip hcmem).sliceInitSpec op hop)
          simp only [S, Set.mem_setOf_eq, mapClaimMsg, SliceInitOp.callClaim, herase]
          refine ⟨hSliceOpWidthsSmall er.chip hcmem op hop, ?_⟩
          simpa using (hspec er.chip hcmem).sliceInitSpec op hop
      · obtain ⟨seg, _, rfl⟩ := List.mem_map.mp hseg
        simp [sliceSegmentToActiveRow_mutCalls] at hcBr
  have hlistSupp : ∀ {α : Type} (xs : List α) (a : α),
      Telescoping.listLedger (F := GF) xs a ≠ 0 → a ∈ xs := by
    intro α xs a hne
    classical
    have hcnt : (xs.count a : GF) ≠ 0 := by simpa [Telescoping.listLedger_apply] using hne
    have hpos : xs.count a ≠ 0 := fun h0 => hcnt (by simp [h0])
    exact List.count_pos_iff.mp (Nat.pos_of_ne_zero hpos)
  refine mapDomain_eq_zero_of_injOn (S := S) ?_ hinjS hmapZero
  intro c hc
  have hne : (Telescoping.provideLedger allBusRows -
      Telescoping.demandLedger allBusRows rootBus) c ≠ 0 :=
    Finsupp.mem_support_iff.mp hc
  simp only [Finsupp.sub_apply] at hne
  by_cases hp : Telescoping.provideLedger allBusRows c ≠ 0
  · exact hclaimInS c (hlistSupp _ c hp)
  · push Not at hp
    have hd : Telescoping.demandLedger allBusRows rootBus c ≠ 0 := by
      intro h0; exact hne (by simp [hp, h0])
    exact hdemInS c (hlistSupp _ c hd)

private theorem sortedRamFieldBal_of_busRam
    (hMod : OfflineRam.SmallCast GF Aiur.Library.U32.Goldilocks.modulus)
    (fnOps : List (SortedRamOpEval GF)) (sliceSegs : List (MultiStark.SliceSegment GF))
    (events : List (SortedRamEvent GF))
    (memTables : List (Nat × List (SortedMemRow GF)))
    (hPerm : (events.map SortedRamEvent.toTuple).Perm
      ((fnOps.map fun op => (op.width, op.address, op.curTs, op.kind.toOffline, op.value.words)) ++
        sliceSegs.flatMap fun s =>
          (List.range s.len).map fun (k : Nat) =>
            (s.width, s.base + (k : GF), s.tStart + (k : GF), .alloc, s.init)))
    (hBus :
      (fnOps.map fun op =>
        Finsupp.single (encodeSortedRamTuple
          (op.width, op.address, op.curTs, op.kind.toOffline, op.value.words)) (1 : GF)).sum +
      -(Finsupp.mapDomain (encodeSortedRamTuple (F := GF))
        ((sortedRamPullLedger memTables).mapRange
          (intCastAddHom (F := GF)) (intCastAddHom (F := GF)).map_zero)) +
      ((sliceSegs.flatMap fun s =>
        (List.range s.len).map fun (k : Nat) =>
          (s.width, s.base + (k : GF), s.tStart + (k : GF),
            OfflineRam.RamOpKind.alloc, s.init)).map fun t =>
        Finsupp.single (encodeSortedRamTuple t) (1 : GF)).sum = 0)
    (hTableWidthSmall : ∀ p ∈ memTables, p.1 < Aiur.Library.U32.Goldilocks.modulus)
    (hEvWidthSmall : ∀ e ∈ events, e.width < Aiur.Library.U32.Goldilocks.modulus) :
    sortedRamFieldLedger events memTables = 0 := by
  have hPermSum :
      (events.map fun e => Finsupp.single (encodeSortedRamTuple e.toTuple) (1 : GF)).sum =
      (fnOps.map fun op =>
        Finsupp.single (encodeSortedRamTuple
          (op.width, op.address, op.curTs, op.kind.toOffline, op.value.words)) (1 : GF)).sum +
      ((sliceSegs.flatMap fun s =>
        (List.range s.len).map fun (k : Nat) =>
          (s.width, s.base + (k : GF), s.tStart + (k : GF),
            OfflineRam.RamOpKind.alloc, s.init)).map fun t =>
        Finsupp.single (encodeSortedRamTuple t) (1 : GF)).sum := by
    have h := (hPerm.map (fun t => Finsupp.single (encodeSortedRamTuple t) (1 : GF))).sum_eq
    simpa [List.map_map, List.map_append, List.sum_append, Function.comp_def] using h
  have hPushMap :
      Finsupp.mapDomain (encodeSortedRamTuple (F := GF))
        ((sortedRamPushLedger events).mapRange
          (intCastAddHom (F := GF)) (intCastAddHom (F := GF)).map_zero) =
      (events.map fun e => Finsupp.single (encodeSortedRamTuple e.toTuple) (1 : GF)).sum := by
    unfold sortedRamPushLedger
    rw [mapRange_list_sum, mapDomain_list_sum, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro e _
    simp [Function.comp_def, intCastAddHom]
  have hMapZero :
      Finsupp.mapDomain (encodeSortedRamTuple (F := GF))
        (sortedRamFieldLedger events memTables) = 0 := by
    have hSplit : sortedRamFieldLedger events memTables =
        (sortedRamPushLedger events).mapRange
          (intCastAddHom (F := GF)) (intCastAddHom (F := GF)).map_zero -
        (sortedRamPullLedger memTables).mapRange
          (intCastAddHom (F := GF)) (intCastAddHom (F := GF)).map_zero := by
      ext t
      rw [sortedRamFieldLedger_apply]
      simp only [sortedRamLedger, Finsupp.sub_apply, Finsupp.mapRange_apply, intCastAddHom,
        Int.coe_castAddHom, Int.cast_sub]
    rw [hSplit, sub_eq_add_neg, Finsupp.mapDomain_add, sorted_mapDomain_neg, hPushMap, hPermSum]
    exact Eq.trans (by abel) hBus
  have h3 : 3 ≤ Aiur.Library.U32.Goldilocks.modulus := by
    unfold Aiur.Library.U32.Goldilocks.modulus; norm_num
  refine mapDomain_eq_zero_of_injOn
    (S := {t : SortedRamTuple GF | t.1 < Aiur.Library.U32.Goldilocks.modulus})
    ?_ (encodeSortedRamTuple_injOn hMod h3) hMapZero
  intro t ht
  change t.1 < Aiur.Library.U32.Goldilocks.modulus
  have hne : sortedRamFieldLedger events memTables t ≠ 0 := Finsupp.mem_support_iff.mp ht
  rw [sortedRamFieldLedger_apply] at hne
  have hneZ : sortedRamLedger events memTables t ≠ 0 := fun h0 => hne (by simp [h0])
  simp only [sortedRamLedger, Finsupp.sub_apply] at hneZ
  by_cases hp : sortedRamPushLedger events t ≠ 0
  · rw [sortedRamPushLedger_apply] at hp
    have hpos : 0 < (events.map SortedRamEvent.toTuple).count t := by omega
    obtain ⟨e, he, het⟩ := List.mem_map.mp (List.count_pos_iff.mp hpos)
    have hw : e.width = t.1 := congrArg Prod.fst het
    rw [← hw]; exact hEvWidthSmall e he
  · push Not at hp
    have hq : sortedRamPullLedger memTables t ≠ 0 := by
      intro h0; exact hneZ (by simp [hp, h0])
    rw [sortedRamPullLedger_apply] at hq
    have hpos : 0 < (activeTableTuples memTables).count t := by omega
    have hu : t ∈ activeTableTuples memTables := List.count_pos_iff.mp hpos
    unfold activeTableTuples at hu
    obtain ⟨p, hpMem, hup⟩ := List.mem_flatMap.mp hu
    obtain ⟨r, _, hsome⟩ := List.mem_filterMap.mp hup
    split_ifs at hsome with h1
    simp only [Option.some.injEq] at hsome
    rw [← hsome]
    exact hTableWidthSmall p hpMem

private theorem perm_flatMap_sorted {α β : Type*} (f : α → List β) {l₁ l₂ : List α}
    (h : l₁.Perm l₂) : (l₁.flatMap f).Perm (l₂.flatMap f) := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => simp only [List.flatMap_cons]; exact ih.append_left _
  | swap x y l =>
      simp only [List.flatMap_cons, ← List.append_assoc]
      exact List.perm_append_comm.append_right _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem system_sortedFnTraces_extracted_ledgers
    (callableId : String → Nat) (system : SortedMutSystem GF)
    (fixedMaps : List FixedMapMeta) (root : Telescoping.CallClaim (MutCallPayload GF) GF)
    (fnTraces : List (CircuitTrace GF))
    (hsatFn : List.Forall₂ InputAirSatisfied
      (system.chips.map (lowerSortedMutChip callableId system.noMemoize)) fnTraces)
    (hspec : ∀ c ∈ system.chips, SortedMutChipCompiledSpec c)
    (hdisc : SortedMutCallableDiscipline callableId system fixedMaps root) :
    let extracted := extractSortedSystemMutRows system.chips fnTraces
    let fnL := (List.zipWith inputLedger
      (system.chips.map (lowerSortedMutChip callableId system.noMemoize)) fnTraces).sum
    restrictSortedMutCalls callableId system fnL + restrictBus sliceInitTag fnL =
      (extracted.map fun er =>
        let br := mapRowMsg eraseMutCallPayload er.activeRow
        Finsupp.single (encodeMutBusClaim callableId br.claim) (-1 : GF) +
        (br.mutCalls.map fun cl =>
          Finsupp.single (encodeMutBusClaim callableId cl) (1 : GF)).sum).sum ∧
    restrictBus ramTag fnL =
      ((extracted.flatMap (·.ramOps)).map fun op =>
        Finsupp.single (encodeSortedRamTuple
          (op.width, op.address, op.curTs, op.kind.toOffline, op.value.words)) (1 : GF)).sum ∧
    restrictBus range16Tag fnL =
      ((extractSortedSystemRange16Pushes system.chips fnTraces).map fun x =>
        Finsupp.single (encodeRange16Tuple x) (1 : GF)).sum ∧
    (∀ er ∈ extracted,
      er.chip ∈ system.chips ∧ er.chip.isMutable = true ∧
      Satisfies er.chip.constraints er.assign ∧
      er.activeRow = er.chip.toActiveMutRowAssign er.assign ∧
      er.ramOps = (SortedMutEvent.activeRamOps er.assign er.chip.events).map (·.eval er.assign)) := by
  dsimp only
  have hfnLen : fnTraces.length = system.chips.length := by
    have := hsatFn.length_eq; simpa using this.symm
  have hfnPer : ∀ (i : Nat) (hi : i < system.chips.length),
      let c := system.chips[i]
      let tr := fnTraces[i]'(hfnLen ▸ hi)
      let ers := extractSortedChipMutRows c tr
      let r16s := extractSortedChipRange16Pushes c tr
      let L := inputLedger (lowerSortedMutChip callableId system.noMemoize c) tr
      InputAirSatisfied (lowerSortedMutChip callableId system.noMemoize c) tr ∧
      restrictSortedMutCalls callableId system L + restrictBus sliceInitTag L =
        (ers.map fun er =>
          let br := mapRowMsg eraseMutCallPayload er.activeRow
          Finsupp.single (encodeMutBusClaim callableId br.claim) (-1 : GF) +
          (br.mutCalls.map fun cl =>
            Finsupp.single (encodeMutBusClaim callableId cl) (1 : GF)).sum).sum ∧
      restrictBus ramTag L =
        ((ers.flatMap (·.ramOps)).map fun op =>
          Finsupp.single (encodeSortedRamTuple
            (op.width, op.address, op.curTs, op.kind.toOffline, op.value.words)) (1 : GF)).sum ∧
      restrictBus range16Tag L =
        (r16s.map fun x => Finsupp.single (encodeRange16Tuple x) (1 : GF)).sum := by
    intro i hi
    have hsatI : InputAirSatisfied (lowerSortedMutChip callableId system.noMemoize system.chips[i])
        (fnTraces[i]'(hfnLen ▸ hi)) := by
      have := (List.forall₂_iff_get.mp hsatFn).2 i (by simp [hi]) (by simp [hfnLen, hi])
      simpa using this
    exact ⟨hsatI, lowerSortedMutChip_extracted_ledgers smallCast_goldilocks_seven callableId hdisc
      (List.getElem_mem hi) (hspec _ (List.getElem_mem hi)) _ hsatI⟩
  have hflatFlatten : ∀ {α β : Type} (l : List (List α)) (f : α → List β),
      l.flatten.flatMap f = (l.map (·.flatMap f)).flatten := by
    intro α β l f
    induction l with
    | nil => simp
    | cons x xs ih => simp [List.flatMap_append, ih]
  have hsumAdd : ∀ (Ls : List (Ledger GF)),
      (Ls.map (restrictSortedMutCalls callableId system)).sum +
        (Ls.map (restrictBus sliceInitTag)).sum =
      (Ls.map fun L => restrictSortedMutCalls callableId system L + restrictBus sliceInitTag L).sum := by
    intro Ls
    induction Ls with
    | nil => simp
    | cons L rest ih => simp [List.map_cons, List.sum_cons, ← ih]; abel
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [restrictSortedMutCalls_list_sum, restrictBus_list_sum, hsumAdd]
    simp only [extractSortedSystemMutRows, List.map_flatten, List.sum_flatten]
    congr 1
    apply List.ext_getElem (by simp [hfnLen])
    intro i hi1 _
    have hi : i < system.chips.length := by simp [hfnLen] at hi1; exact hi1
    simp only [List.getElem_map, List.getElem_zipWith]
    exact (hfnPer i hi).2.1
  · rw [restrictBus_list_sum]
    simp only [extractSortedSystemMutRows, hflatFlatten, List.map_flatten, List.sum_flatten]
    congr 1
    apply List.ext_getElem (by simp [hfnLen])
    intro i hi1 _
    have hi : i < system.chips.length := by simp [hfnLen] at hi1; exact hi1
    simp only [List.getElem_map, List.getElem_zipWith]
    exact (hfnPer i hi).2.2.1
  · rw [restrictBus_list_sum]
    simp only [extractSortedSystemRange16Pushes, List.map_flatten, List.sum_flatten]
    congr 1
    apply List.ext_getElem (by simp [hfnLen])
    intro i hi1 _
    have hi : i < system.chips.length := by simp [hfnLen] at hi1; exact hi1
    simp only [List.getElem_map, List.getElem_zipWith]
    exact (hfnPer i hi).2.2.2
  · intro er her
    unfold extractSortedSystemMutRows at her
    obtain ⟨ers, hers, herIn⟩ := List.mem_flatten.mp her
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hers
    have hi' : i < system.chips.length := by simp [hfnLen] at hi; exact hi
    simp only [List.getElem_zipWith] at herIn
    unfold extractSortedChipMutRows at herIn
    split_ifs at herIn with hmut
    · obtain ⟨r, hr, hsome⟩ := List.mem_filterMap.mp herIn
      dsimp only at hsome
      split_ifs at hsome with hact
      simp only [Option.some.injEq] at hsome
      subst hsome
      have hsatI := (hfnPer i hi').1
      have hcon := ((lowerSortedMutChip_row_sound callableId system.noMemoize system.chips[i]
        (fnTraces[i]'(hfnLen ▸ hi')) r (hsatI r (List.mem_range.mp hr))).2.2 hact).1
      exact ⟨List.getElem_mem hi', hmut, hcon, rfl, rfl⟩
    · cases herIn

private theorem system_sortedSliceInitTraces_segments_spec
    (callableId : String → Nat)
    (sliceWidths : List Nat) (sliceInitTraces : List (CircuitTrace GF))
    (hsatSlice : List.Forall₂ InputAirSatisfied
      (sliceWidths.map (lowerSortedSliceInitChip (F := GF))) sliceInitTraces)
    (hSliceHeightSmall : ∀ tr ∈ sliceInitTraces,
      tr.height + 2 ≤ Aiur.Library.U32.Goldilocks.modulus) :
    let sliceSegs := extractSystemSliceSegmentsGF sliceWidths sliceInitTraces
    let sliceInitL := (List.zipWith inputLedger
      (sliceWidths.map (lowerSortedSliceInitChip (F := GF))) sliceInitTraces).sum
    (∀ i (hi : i < sliceWidths.length),
      Slice.ValidSliceInitTable sliceWidths[i]
        (extractSliceInitRows sliceWidths[i] (sliceInitTraces[i]'(by
          have h := hsatSlice.length_eq; simp at h; omega)))) ∧
    (∀ s ∈ sliceSegs, s.width ∈ sliceWidths ∧ 1 ≤ s.len ∧ s.init.length = s.width) ∧
    (sliceSegs.map (·.len)).sum ≤ (sliceInitTraces.map CircuitTrace.height).sum ∧
    restrictBus sliceInitTag sliceInitL =
      (sliceSegs.map fun seg =>
        Finsupp.single (encodeMutBusClaim callableId (sliceSegmentToActiveRow seg).claim)
          (-1 : GF)).sum ∧
    restrictBus ramTag sliceInitL =
      ((sliceSegs.flatMap fun s =>
        (List.range s.len).map fun (k : Nat) =>
          (s.width, s.base + (k : GF), s.tStart + (k : GF),
            OfflineRam.RamOpKind.alloc, s.init)).map fun t =>
        Finsupp.single (encodeSortedRamTuple t) (1 : GF)).sum := by
  dsimp only
  have hlen : sliceInitTraces.length = sliceWidths.length := by
    have := hsatSlice.length_eq; simpa using this.symm
  obtain ⟨hSliceTabs, hBusSi, hBusRam⟩ :=
    lowerSortedSliceInitChips_sound smallCast_goldilocks_seven sliceWidths sliceInitTraces hsatSlice
  have hper : ∀ i (hi : i < sliceWidths.length),
      let w := sliceWidths[i]
      let tr := sliceInitTraces[i]'(hlen ▸ hi)
      let rows := extractSliceInitRows w tr
      let segs := extractSliceSegmentsGF w tr
      (∀ s ∈ segs, s.width = w ∧ 1 ≤ s.len ∧ s.len ≤ tr.height ∧
        (s.len : GF) ≠ 0 ∧ s.init.length = w) ∧
      (segs.map (·.len)).sum ≤ tr.height ∧
      Slice.sliceInitCalls w rows = segs.map (fun s =>
        { width := w, tStart := s.tStart, len := (s.len : GF), init := s.init,
          base := s.base, tOut := s.tStart + (s.len : GF) }) ∧
      sliceInitSortedRamTuples w rows = segs.flatMap (fun s =>
        (List.range s.len).map fun (k : Nat) =>
          (w, s.base + (k : GF), s.tStart + (k : GF), OfflineRam.RamOpKind.alloc, s.init)) := by
    intro i hi
    have hsatI : InputAirSatisfied (lowerSortedSliceInitChip (F := GF) sliceWidths[i])
        (sliceInitTraces[i]'(hlen ▸ hi)) := by
      have := (List.forall₂_iff_get.mp hsatSlice).2 i (by simp [hi]) (by simp [hlen, hi])
      simpa using this
    exact (extractSortedSliceSegmentsGF_spec _ _ hsatI
      (hSliceHeightSmall _ (List.getElem_mem (hlen ▸ hi)))).2
  have hSegInfo : ∀ s ∈ extractSystemSliceSegmentsGF sliceWidths sliceInitTraces,
      s.width ∈ sliceWidths ∧ 1 ≤ s.len ∧ s.init.length = s.width := by
    intro s hs
    obtain ⟨segs, hsegs, hsIn⟩ := List.mem_flatten.mp hs
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hsegs
    have hi' : i < sliceWidths.length := by simp [hlen] at hi; exact hi
    simp only [List.getElem_zipWith] at hsIn
    obtain ⟨hw, h1, _, _, hlenW⟩ := (hper i hi').1 s hsIn
    exact ⟨hw ▸ List.getElem_mem hi', h1, hw ▸ hlenW⟩
  have hSegSum : ((extractSystemSliceSegmentsGF sliceWidths sliceInitTraces).map (·.len)).sum ≤
      (sliceInitTraces.map CircuitTrace.height).sum := by
    unfold extractSystemSliceSegmentsGF
    rw [List.map_flatten, List.sum_flatten]
    have hle : ∀ (xs ys : List Nat) (h : xs.length = ys.length),
        (∀ i (hi : i < xs.length), xs[i] ≤ ys[i]'(h ▸ hi)) → xs.sum ≤ ys.sum := by
      intro xs
      induction xs with
      | nil => intro ys h _; cases ys <;> simp at h ⊢
      | cons x rest ih =>
          intro ys h hall
          cases ys with
          | nil => simp at h
          | cons y yrest =>
              have h0 : x ≤ y := by
                have := hall 0 (by simp)
                simpa using this
              have hrest := ih yrest (by simpa using h) (fun i hi => by
                have := hall (i + 1) (by simp [hi]); simpa using this)
              simp only [List.sum_cons]; omega
    apply hle _ _ (by simp [hlen])
    intro i hi
    have hi' : i < sliceWidths.length := by simp [hlen] at hi; exact hi
    simp only [List.getElem_map, List.getElem_zipWith]
    exact (hper i hi').2.1
  have hCallsEq :
      (List.zipWith (fun w tr => Slice.sliceInitCalls w (extractSliceInitRows w tr))
        sliceWidths sliceInitTraces).flatten =
      (extractSystemSliceSegmentsGF sliceWidths sliceInitTraces).map fun s =>
        { width := s.width, tStart := s.tStart, len := (s.len : GF), init := s.init,
          base := s.base, tOut := s.tStart + (s.len : GF) } := by
    unfold extractSystemSliceSegmentsGF
    rw [List.map_flatten]
    congr 1
    apply List.ext_getElem (by simp [hlen])
    intro i hi1 _
    have hi : i < sliceWidths.length := by simp [hlen] at hi1; exact hi1
    simp only [List.getElem_zipWith, List.getElem_map]
    rw [(hper i hi).2.2.1]
    apply List.map_congr_left
    intro s hs
    have hw := ((hper i hi).1 s hs).1
    simp [hw]
  have hRamEq :
      (List.zipWith (fun w tr => sliceInitSortedRamTuples w (extractSliceInitRows w tr))
        sliceWidths sliceInitTraces).flatten =
      (extractSystemSliceSegmentsGF sliceWidths sliceInitTraces).flatMap fun s =>
        (List.range s.len).map fun (k : Nat) =>
          (s.width, s.base + (k : GF), s.tStart + (k : GF), OfflineRam.RamOpKind.alloc, s.init) := by
    unfold extractSystemSliceSegmentsGF
    have hff : ∀ (ls : List (List (MultiStark.SliceSegment GF)))
        (f : MultiStark.SliceSegment GF → List (SortedRamTuple GF)),
        ls.flatten.flatMap f = (ls.map (·.flatMap f)).flatten := by
      intro ls f; induction ls with | nil => simp | cons _ _ ih => simp [List.flatMap_append, ih]
    rw [hff]
    congr 1
    apply List.ext_getElem (by simp [hlen])
    intro i hi1 _
    have hi : i < sliceWidths.length := by simp [hlen] at hi1; exact hi1
    simp only [List.getElem_zipWith, List.getElem_map]
    rw [(hper i hi).2.2.2]
    apply List.flatMap_congr
    intro s hs
    have hw := ((hper i hi).1 s hs).1
    simp [hw]
  refine ⟨hSliceTabs, hSegInfo, hSegSum, ?_, ?_⟩
  · rw [hBusSi, hCallsEq, List.map_map]
    rfl
  · rw [hBusRam, hRamEq]

/-- **End-to-End Goldilocks Multi-STARK Bridge for Offloaded `<MEM_TRACE:w>`
(`lowerSortedMutSystem_goldilocks_bridge`):**
Starting directly from Stage-1 AIR satisfaction (`InputAirSatisfied`) and a SINGLE global
LogUp ledger balance across `lowerSortedMutSystem` over `Goldilocks.F` (function chips +
fixed tables + `<ROM:w>` + `<MEM_TRACE:w>` + 2-lookup `<SLICE_INIT:w>` + `<RANGE16>`,
with ZERO `<ALLOC:w>` and ZERO `<RAM_FINAL:w>`):
1. Every `<MEM_TRACE:w>` trace yields `ValidSortedMemTable w rows ∧ SortedMemLimbsInRange16 rows ∧
   SortedMemTsBound 32 rows`;
2. Every 2-lookup `<SLICE_INIT:w>` trace yields `Slice.ValidSliceInitTable w rows`;
3. Every active `Range48Check` in every function chip satisfies `rc.Valid w`;
4. There exists a UNIQUE finite execution tree `t : Telescoping.MutTree allBusRows`
   whose chronological pre-order 1-lookup `events := treeAllSortedRamEvents rowSrc t 0`
   satisfy strict timestamp ordering (`curTs < 2^32`), exact `sortedRamBalance`, unique
   allocation per `(width, addr)`, successful `sortedReplay`, AND synthesize the exact
   Spice witness (`offEvs := annotateSortedToOffline events`, `allocs`, `finals`) satisfying
   `OfflineRam.replay`, `AllocTableValid`, `allocBalance`, `ramBalance`, and
   `OfflineRam.TsRangeBound GF 32`! -/
theorem lowerSortedMutSystem_goldilocks_bridge
    (callableId : String → Nat) (system : SortedMutSystem GF)
    (romWidths ramWidths : List Nat) (sliceWidths : List Nat := [])
    (fixedMaps : List FixedMapMeta := []) (logBlowup : Nat := 2)
    (st : SortedMutSystemTraces GF)
    (hlen : st.LengthsMatch system romWidths ramWidths sliceWidths fixedMaps logBlowup)
    (root : Telescoping.CallClaim (MutCallPayload GF) GF)
    (hrootZero : root.tIn = 0)
    (hsat : List.Forall₂ InputAirSatisfied
      (lowerSortedMutSystem callableId system romWidths ramWidths sliceWidths fixedMaps logBlowup)
      st.toList)
    (hbal : (List.zipWith inputLedger
      (lowerSortedMutSystem callableId system romWidths ramWidths sliceWidths fixedMaps logBlowup)
      st.toList).sum +
      Finsupp.single (encodeMutCallClaim callableId root) (1 : GF) = 0)
    (hspec : ∀ c ∈ system.chips, SortedMutChipCompiledSpec c)
    (hdisc : SortedMutCallableDiscipline callableId system fixedMaps root)
    (hprep : Range16PrepValid st.range16Trace)
    (hRamWidthsNd : ramWidths.Nodup)
    (hRamWidthsSmall : ∀ w ∈ ramWidths, w < Aiur.Library.U32.Goldilocks.modulus)
    (hSliceWidthsSmall : ∀ w ∈ sliceWidths, w < Aiur.Library.U32.Goldilocks.modulus)
    (hOpWidthsSmall : ∀ c ∈ system.chips, ∀ op ∈ c.ramOps,
      op.width < Aiur.Library.U32.Goldilocks.modulus)
    (hSliceInitOpWidthsSmall : ∀ c ∈ system.chips, ∀ op ∈ c.sliceInits,
      op.width < Aiur.Library.U32.Goldilocks.modulus)
    (hOwnTotal :
      ((extractSortedSystemMutRows system.chips st.fnTraces).map (·.activeRow.ownTicks)).sum +
        (st.sliceInitTraces.map CircuitTrace.height).sum ≤ 2 ^ 32)
    (hSends : 1 + ((extractSortedSystemMutRows system.chips st.fnTraces).flatMap
      (·.activeRow.mutCalls)).length < Aiur.Library.U32.Goldilocks.modulus)
    (hMemRowsBound : (st.memTraces.map CircuitTrace.height).sum ≤ 2 ^ 39)
    (hRange16Len :
      (extractSortedSystemRange16Pushes system.chips st.fnTraces).length +
        ((List.zipWith (fun w tr => extractSortedMemRows w tr) ramWidths st.memTraces).flatMap
          extractSortedMemRange16Pushes).length <
        Aiur.Library.U32.Goldilocks.modulus) :
    let extracted := extractSortedSystemMutRows system.chips st.fnTraces
    let sliceSegs := extractSystemSliceSegmentsGF sliceWidths st.sliceInitTraces
    let allBusRows :=
      extracted.map (fun er => mapRowMsg eraseMutCallPayload er.activeRow) ++
      sliceSegs.map sliceSegmentToActiveRow
    let rowSrc := sortedBusRowRamSource extracted sliceSegs
    let rootBus : Telescoping.CallClaim (MutBusMsg GF) GF :=
      ⟨.fnCall root.msg, root.tIn, root.tOut⟩
    let memTables := List.zipWith (fun w tr => (w, extractSortedMemRows w tr)) ramWidths st.memTraces
    (allBusRows.map (·.ownTicks)).sum ≤ 2 ^ 32 ∧
    (∀ p ∈ memTables, ValidSortedMemTable p.1 p.2 ∧
      SortedMemLimbsInRange16 p.2 ∧ SortedMemTsBound 32 p.2) ∧
    (∀ i (hi : i < sliceWidths.length),
      Slice.ValidSliceInitTable sliceWidths[i]
        (extractSliceInitRows sliceWidths[i] (st.sliceInitTraces[i]'(hlen.2.2.2.2 ▸ hi)))) ∧
    (∀ i (hi : i < system.chips.length) r (hr : r < (st.fnTraces[i]'(hlen.1 ▸ hi)).height),
      let chip := system.chips[i]
      let w := (st.fnTraces[i]'(hlen.1 ▸ hi)).mainRow r
      w chip.numVars = 1 → ∀ rc ∈ chip.rangeChecks, rc.Valid w) ∧
    ∃! t : Telescoping.MutTree allBusRows,
      t.WellFormed ∧
      (allBusRows[t.rootIdx]).claim = rootBus ∧
      t.indices.Perm (List.finRange allBusRows.length) ∧
      (∀ i : Fin allBusRows.length, ∃ a b : Nat,
        (allBusRows[i]).claim.tIn = (a : GF) ∧
        (allBusRows[i]).claim.tOut = (b : GF) ∧
        a < b ∧ b ≤ (allBusRows.map (·.ownTicks)).sum) ∧
      (∀ p ∈ Telescoping.treeRamTimestamps t 0,
        p.2 = (p.1 : GF) ∧ 1 ≤ p.1 ∧ p.1 < (allBusRows.map (·.ownTicks)).sum) ∧
      ((Telescoping.treeRamTimestamps t 0).map Prod.snd).Perm
        (allBusRows.flatMap (·.ramTicks)) ∧
      ((Telescoping.treeRamTimestamps t 0).map Prod.fst).Pairwise (· < ·) ∧
      ((Telescoping.treeRamTimestamps t 0).map Prod.fst).Nodup ∧
      ((Telescoping.treeRamTimestamps t 0).map Prod.snd).Nodup ∧
      (allBusRows.flatMap (·.ramTicks)).Nodup ∧
      let events := treeAllSortedRamEvents rowSrc t 0
      let offEvs := annotateSortedToOffline events
      let allocs := OfflineRam.buildAllocs offEvs
      let finals := OfflineRam.buildFinals offEvs
      events.Pairwise (fun a b => a.curTs < b.curTs) ∧
      (∀ e ∈ events, e.curTs < 2 ^ 32) ∧
      sortedRamBalance events memTables ∧
      (∀ i j (hi : i < events.length) (hj : j < events.length),
        events[i].kind = .alloc → events[j].kind = .alloc →
        events[i].width = events[j].width → events[i].addr = events[j].addr → i = j) ∧
      sortedReplay (fun _ => none) events = some (sortedExpectedState events) ∧
      offEvs.map (fun e => (⟨e.width, e.addr, e.curTs, e.kind, e.newVal⟩ : SortedRamEvent GF)) = events ∧
      (∀ e ∈ offEvs, e.kind = .read → e.newVal = e.oldVal) ∧
      OfflineRam.replay (fun _ => none) offEvs = some (sortedExpectedState events) ∧
      OfflineRam.AllocTableValid allocs ∧
      OfflineRam.allocBalance offEvs allocs ∧
      OfflineRam.ramBalance offEvs finals ∧
      (∀ e ∈ offEvs, OfflineRam.TsRangeBound GF 32 e) := by
  dsimp only
  set extracted := extractSortedSystemMutRows system.chips st.fnTraces
  set sliceSegs := extractSystemSliceSegmentsGF sliceWidths st.sliceInitTraces
  set allBusRows :=
    extracted.map (fun er => mapRowMsg eraseMutCallPayload er.activeRow) ++
    sliceSegs.map sliceSegmentToActiveRow
  set rowSrc := sortedBusRowRamSource extracted sliceSegs
  set rootBus : Telescoping.CallClaim (MutBusMsg GF) GF := ⟨.fnCall root.msg, root.tIn, root.tOut⟩
  set memTables := List.zipWith (fun w tr => (w, extractSortedMemRows w tr)) ramWidths st.memTraces
  have hMod : OfflineRam.SmallCast GF Aiur.Library.U32.Goldilocks.modulus :=
    OfflineRam.smallCast_zmod Aiur.Library.U32.Goldilocks.modulus le_rfl
  have h7 : OfflineRam.SmallCast GF 7 := smallCast_goldilocks_seven
  have hModVal : Aiur.Library.U32.Goldilocks.modulus = 2 ^ 64 - 2 ^ 32 + 1 := rfl
  have h32LtMod : 2 ^ 32 < Aiur.Library.U32.Goldilocks.modulus := by omega
  -- 1. Split AIR satisfaction and global LogUp balance into the 5 protocol buses.
  obtain ⟨hsatFn, _, _, hsatMem, hsatSlice, _⟩ :=
    (lowerSortedMutSystem_airSatisfied_split callableId system romWidths ramWidths sliceWidths
      fixedMaps logBlowup st hlen).mp hsat
  have hclaimSupp : ∀ t, Finsupp.single (encodeMutCallClaim callableId root) (1 : GF) t ≠ 0 →
      t.head? = some (callTag : GF) := by
    intro t ht
    simp only [Finsupp.single_apply] at ht
    split at ht
    · rename_i heq; rw [← heq]; rfl
    · exact absurd rfl ht
  obtain ⟨hBusCall, _, hBusRam, hBusR16, hBusSi⟩ :=
    (lowerSortedMutSystem_ledgers_partition h7 callableId system romWidths ramWidths sliceWidths
      fixedMaps logBlowup st hlen _ hclaimSupp).mp hbal
  -- 2. Aggregate function-chip, `<MEM_TRACE:w>`, and 2-lookup `<SLICE_INIT:w>` ledgers.
  obtain ⟨hfnBusEq, hfnRamEq, hfnR16Eq, hErInfo⟩ :=
    system_sortedFnTraces_extracted_ledgers callableId system fixedMaps root st.fnTraces
      hsatFn hspec hdisc
  obtain ⟨hMemFst, hMemValidAll, hMemLenSum, hMemRamEq, hMemR16Eq⟩ :=
    lowerSortedMemChips_sound h7 ramWidths st.memTraces hsatMem
  have hSliceHeightSmall : ∀ tr ∈ st.sliceInitTraces,
      tr.height + 2 ≤ Aiur.Library.U32.Goldilocks.modulus := by
    intro tr htr
    have hle : tr.height ≤ (st.sliceInitTraces.map CircuitTrace.height).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨tr, htr, rfl⟩)
    omega
  obtain ⟨hSliceTabs, hSegInfo, hSegLenSum, hSiCallEq, hSiRamEq⟩ :=
    system_sortedSliceInitTraces_segments_spec callableId sliceWidths st.sliceInitTraces
      hsatSlice hSliceHeightSmall
  change (sliceSegs.map (·.len)).sum ≤ (st.sliceInitTraces.map CircuitTrace.height).sum at hSegLenSum
  -- 3. Shared `<RANGE16>` soundness discharges BOTH function `rangeChecks` AND `<MEM_TRACE:w>` `(d0, d1)`!
  set fnR16Pushes := extractSortedSystemRange16Pushes system.chips st.fnTraces
  set memR16Pushes := memTables.flatMap fun p => extractSortedMemRange16Pushes p.2
  have hMemR16ListEq : memR16Pushes =
      (List.zipWith (fun w tr => extractSortedMemRows w tr) ramWidths st.memTraces).flatMap
        extractSortedMemRange16Pushes := by
    simp only [memR16Pushes, memTables]
    have haux : ∀ (ws : List Nat) (trs : List (CircuitTrace GF)),
        (List.zipWith (fun w tr => (w, extractSortedMemRows w tr)) ws trs).flatMap
          (fun p => extractSortedMemRange16Pushes p.2) =
        (List.zipWith (fun w tr => extractSortedMemRows w tr) ws trs).flatMap
          extractSortedMemRange16Pushes := by
      intro ws
      induction ws with
      | nil => intro trs; simp
      | cons w ws ih =>
          intro trs
          cases trs with
          | nil => simp
          | cons tr trs => simp [List.flatMap_cons, ih]
    exact haux ramWidths st.memTraces
  have hAllR16Sound : ∀ x ∈ fnR16Pushes ++ memR16Pushes, ∃ n : Nat, n < 2 ^ 16 ∧ x = (n : GF) := by
    apply lowerRange16Chip_sound hMod st.range16Trace hprep (fnR16Pushes ++ memR16Pushes)
    · rw [List.length_append, hMemR16ListEq]; exact hRange16Len
    · rw [List.map_append, List.sum_append, ← hfnR16Eq, ← hMemR16Eq]
      exact hBusR16
  have hMemTablesFull : ∀ p ∈ memTables,
      ValidSortedMemTable p.1 p.2 ∧ SortedMemLimbsInRange16 p.2 ∧ SortedMemTsBound 32 p.2 := by
    intro p hp
    have hV := hMemValidAll p hp
    have hLimbs : SortedMemLimbsInRange16 p.2 := by
      intro row hrow hSame
      have hd0 := hAllR16Sound row.d0 (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨p, hp, List.mem_flatMap.mpr ⟨row, hrow, by simp [hSame]⟩⟩))
      have hd1 := hAllR16Sound row.d1 (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨p, hp, List.mem_flatMap.mpr ⟨row, hrow, by simp [hSame]⟩⟩))
      exact ⟨by simpa using hd0, by simpa using hd1⟩
    exact ⟨hV, hLimbs, sortedMemTsBound_32_of_limbs hV hLimbs⟩
  have hRange48Valid :
      ∀ i (hi : i < system.chips.length) r (hr : r < (st.fnTraces[i]'(hlen.1 ▸ hi)).height),
        let chip := system.chips[i]
        let w := (st.fnTraces[i]'(hlen.1 ▸ hi)).mainRow r
        w chip.numVars = 1 → ∀ rc ∈ chip.rangeChecks, rc.Valid w := by
    intro i hi r hr chip w hact rc hrc
    have hsatI : InputAirSatisfied (lowerSortedMutChip callableId system.noMemoize system.chips[i])
        (st.fnTraces[i]'(hlen.1 ▸ hi)) := by
      have := (List.forall₂_iff_get.mp hsatFn).2 i (by simp [hi]) (by simp [hlen.1, hi])
      simpa using this
    obtain ⟨hcon, _, hrcFn⟩ :=
      ((lowerSortedMutChip_row_sound callableId system.noMemoize system.chips[i]
        (st.fnTraces[i]'(hlen.1 ▸ hi)) r (hsatI r hr)).2.2 hact)
    have hsp := hspec system.chips[i] (List.getElem_mem hi)
    refine (hrcFn hsp.rangeConstrained rc hrc fun hen v hv => ?_).1
    have hen1 : rc.enable.denote ((st.fnTraces[i]'(hlen.1 ▸ hi)).mainRow r) = 1 := by
      rcases (hsp.enablesBool _ hcon).2.2.2.1 rc hrc with h0 | h1'
      · exact absurd h0 hen
      · exact h1'
    apply hAllR16Sound
    refine List.mem_append_left _ (List.mem_flatten.mpr ⟨extractSortedChipRange16Pushes system.chips[i]
      (st.fnTraces[i]'(hlen.1 ▸ hi)), ?_, ?_⟩)
    · exact List.mem_iff_getElem.mpr ⟨i, by simp [hlen.1, hi], by simp⟩
    · unfold extractSortedChipRange16Pushes
      refine List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr, ?_⟩
      have hact' : (st.fnTraces[i]'(hlen.1 ▸ hi)).mainRow r system.chips[i].numVars = 1 := hact
      simp only [hact', ↓reduceIte]
      refine List.mem_flatMap.mpr ⟨rc, hrc, ?_⟩
      simp only [hen1, ↓reduceIte]
      exact List.mem_map.mpr ⟨v, hv, rfl⟩
  -- 4. Unified `CALL + SLICE_INIT` field balance → unique `MutTree` with timestamps `< 2^32`.
  have hBusFieldBal :
      Telescoping.provideLedger allBusRows - Telescoping.demandLedger allBusRows rootBus = 0 :=
    sortedMutBusFieldBal_of_buses callableId system sliceWidths fixedMaps logBlowup
      st.fnTraces st.tblTraces st.sliceInitTraces root hspec hdisc
      hSliceInitOpWidthsSmall hSliceWidthsSmall hBusCall hBusSi hfnBusEq hSiCallEq
      (fun er her => let h := hErInfo er her; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
      (fun s hs => let h := hSegInfo s hs; ⟨h.1, h.2.2⟩)
  have hOwnBound : (allBusRows.map (·.ownTicks)).sum ≤ 2 ^ 32 := by
    have hFnOwn : ((extracted.map fun er => mapRowMsg eraseMutCallPayload er.activeRow).map
        (·.ownTicks)).sum = (extracted.map (·.activeRow.ownTicks)).sum := by
      simp only [List.map_map, Function.comp_def, mapRowMsg_ownTicks]
    have hSegOwn : ((sliceSegs.map sliceSegmentToActiveRow).map (·.ownTicks)).sum =
        (sliceSegs.map (·.len)).sum := by
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro s hs
      exact sliceSegmentToActiveRow_ownTicks s (hSegInfo s hs).2.1
    simp only [allBusRows, List.map_append, List.sum_append, hFnOwn, hSegOwn]
    omega
  have hAllLenLeOwn : allBusRows.length ≤ (allBusRows.map (·.ownTicks)).sum := by
    have haux : ∀ (rs : List (Telescoping.ActiveMutRow (MutBusMsg GF) GF)),
        rs.length ≤ (rs.map (·.ownTicks)).sum := by
      intro rs
      induction rs with
      | nil => simp
      | cons r rest ih =>
          have hpos := r.ownTicks_pos
          simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
    exact haux allBusRows
  have hAllSendsLt : 1 + (allBusRows.flatMap (·.mutCalls)).length <
      Aiur.Library.U32.Goldilocks.modulus := by
    have hEq : (allBusRows.flatMap (·.mutCalls)).length =
        (extracted.flatMap (·.activeRow.mutCalls)).length := by
      have hsegNil : (sliceSegs.map sliceSegmentToActiveRow).flatMap (·.mutCalls) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro r hr
        obtain ⟨s, _, rfl⟩ := List.mem_map.mp hr
        exact sliceSegmentToActiveRow_mutCalls s
      simp only [allBusRows, List.flatMap_append, hsegNil, List.append_nil,
        List.flatMap_map, List.length_flatMap, Function.comp_def,
        mapRowMsg_mutCalls, List.length_map]
    omega
  have hMutBal : Telescoping.MutCallBalanced allBusRows rootBus :=
    Telescoping.mutCallBalanced_of_field_ledger (p := Aiur.Library.U32.Goldilocks.modulus)
      hBusFieldBal (by omega) hAllSendsLt
  have hTiming : ∀ r ∈ allBusRows, r.ValidTiming := by
    intro r hr
    rcases List.mem_append.mp hr with hfn | hseg
    · obtain ⟨er, her, rfl⟩ := List.mem_map.mp hfn
      obtain ⟨hcmem, hcmut, hcon, har, _⟩ := hErInfo er her
      apply mapRowMsg_validTiming
      rw [har]
      exact ((hspec er.chip hcmem).mutTiming hcmut er.assign hcon).1
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hseg
      exact sliceSegmentToActiveRow_validTiming s (hSegInfo s hs).2.1
  have hChar : ∀ k : Nat, 0 < k → k ≤ (allBusRows.map (·.ownTicks)).sum → (k : GF) ≠ 0 := by
    intro k hkpos hkle h0
    have hk := hMod k (by omega) h0
    omega
  obtain ⟨t, ⟨htWf, htRoot, htPerm⟩, htUniq⟩ :=
    Telescoping.rooted_tree_unique hMutBal hTiming hChar
  have htNat := Telescoping.tree_nat_timestamps htWf htRoot htPerm hTiming hChar hrootZero
  rcases htNat with ⟨htIntervals, htTicksSpec, htTicksPerm, htTicksPw, htTicksNd1, htTicksNd2,
    htFlatNd⟩
  -- 5. Connect chronological `treeAllSortedRamEvents` to `goldilocks_sorted_ram_replay_sound`.
  have hRowSrcMatch : ∀ i : Fin allBusRows.length,
      (rowSrc i).MatchesRow allBusRows[i] := by
    intro i
    unfold SortedRowRamSource.MatchesRow rowSrc sortedBusRowRamSource
    split_ifs with hlt
    · dsimp only
      have hget : allBusRows[i] = mapRowMsg eraseMutCallPayload (extracted[i.val]'hlt).activeRow := by
        have hlt' : i.val < (extracted.map fun er => mapRowMsg eraseMutCallPayload er.activeRow).length := by
          simpa using hlt
        change (extracted.map (fun er => mapRowMsg eraseMutCallPayload er.activeRow) ++
          sliceSegs.map sliceSegmentToActiveRow)[i.val] = _
        rw [List.getElem_append_left hlt']; simp
      obtain ⟨_, _, _, har, hrops⟩ := hErInfo (extracted[i.val]'hlt) (List.getElem_mem hlt)
      rw [hget, mapRowMsg_ramTicks, har, hrops, List.map_map]
      simpa [SortedMutChip.toActiveMutRowAssign, Telescoping.ActiveMutRow.ramTicks,
        SortedRamOp.eval, Function.comp_def] using
        (SortedMutEvent.activeSteps_ramTicks (extracted[i.val]'hlt).assign
          (extracted[i.val]'hlt).chip.events).symm
    · dsimp only
      have hge : (extracted.map fun er => mapRowMsg eraseMutCallPayload er.activeRow).length ≤ i.val := by
        simp; omega
      have hidx : i.val - extracted.length < sliceSegs.length := by
        have hi := i.isLt
        simp only [allBusRows, List.length_append, List.length_map] at hi
        omega
      refine ⟨(hSegInfo _ (List.getElem_mem hidx)).2.1, ?_⟩
      change (extracted.map (fun er => mapRowMsg eraseMutCallPayload er.activeRow) ++
        sliceSegs.map sliceSegmentToActiveRow)[i.val] = _
      rw [List.getElem_append_right hge]; simp
  have hRootStart : (allBusRows[t.rootIdx]).claim.tIn = ((0 : Nat) : GF) := by
    rw [htRoot]; simpa [rootBus] using hrootZero
  obtain ⟨hWalkFst, _, _, hWalkRng, hEventsSorted, hWalkPerm⟩ :=
    walkSortedTreeEvents_spec (rows := allBusRows) rowSrc hRowSrcMatch hTiming t htWf 0 hRootStart
  set events := treeAllSortedRamEvents rowSrc t 0
  have hTotEq : (t.walkTree 0).1 = (allBusRows.map (·.ownTicks)).sum := by
    have hfin := walkTree_fst_eq_totalOwnTicks_local t htWf 0
    have htot : t.totalOwnTicks = (allBusRows.map (·.ownTicks)).sum := by
      rw [t.totalOwnTicks_eq_indices_sum, (htPerm.map _).sum_eq]
      have hfinRange : ((List.finRange allBusRows.length).map
          fun i : Fin allBusRows.length => (allBusRows[i]).ownTicks) =
          allBusRows.map (·.ownTicks) := by
        apply List.ext_getElem (by simp)
        intro k hk1 _; simp
      exact congrArg List.sum hfinRange
    omega
  have hEventsBound : ∀ e ∈ events, e.curTs < 2 ^ 32 := by
    intro e he
    have hhi := (hWalkRng e he).2
    omega
  have hPermTuples :
      (events.map SortedRamEvent.toTuple).Perm
        (((extracted.flatMap (·.ramOps)).map fun op =>
            (op.width, op.address, op.curTs, op.kind.toOffline, op.value.words)) ++
          sliceSegs.flatMap fun s =>
            (List.range s.len).map fun (k : Nat) =>
              (s.width, s.base + (k : GF), s.tStart + (k : GF), .alloc, s.init)) := by
    have hpermFin : (t.indices.flatMap fun i => (rowSrc i).tuples).Perm
        ((List.finRange allBusRows.length).flatMap fun i => (rowSrc i).tuples) :=
      perm_flatMap_sorted (fun i => (rowSrc i).tuples) htPerm
    have hfinEq :
        ((List.finRange allBusRows.length).flatMap fun i => (rowSrc i).tuples) =
        ((extracted.flatMap (·.ramOps)).map fun op =>
          (op.width, op.address, op.curTs, op.kind.toOffline, op.value.words)) ++
        sliceSegs.flatMap fun s =>
          (List.range s.len).map fun (k : Nat) =>
            (s.width, s.base + (k : GF), s.tStart + (k : GF), .alloc, s.init) := by
      have hfinSplit : List.finRange allBusRows.length =
          (List.finRange extracted.length).map (fun i =>
            ⟨i.val, by simp only [allBusRows, List.length_append, List.length_map]; omega⟩) ++
          (List.finRange sliceSegs.length).map (fun j =>
            ⟨extracted.length + j.val, by
              have hj := j.isLt
              simp only [allBusRows, List.length_append, List.length_map]; omega⟩) := by
        apply List.ext_getElem (by simp [allBusRows])
        intro k hk1 _
        simp only [List.getElem_finRange]
        by_cases hk : k < extracted.length
        · rw [List.getElem_append_left (by simp [hk])]; simp
        · rw [List.getElem_append_right (by simp; omega)]; apply Fin.ext; simp; omega
      rw [hfinSplit, List.flatMap_append, List.flatMap_map, List.flatMap_map]
      congr 1
      · have hleft : ((List.finRange extracted.length).flatMap fun i =>
            (rowSrc ⟨i.val, by simp only [allBusRows, List.length_append, List.length_map]; omega⟩).tuples) =
            (extracted.map fun er => er.ramOps.map fun op =>
              (op.width, op.address, op.curTs, op.kind.toOffline, op.value.words)).flatten := by
          rw [List.flatMap_def]
          congr 1
          apply List.ext_getElem (by simp)
          intro k hk1 _
          have hk : k < extracted.length := by simpa using hk1
          simp [rowSrc, sortedBusRowRamSource, hk, SortedRowRamSource.tuples]
        rw [hleft, ← List.flatMap_def, List.map_flatMap]
      · have hright : ((List.finRange sliceSegs.length).flatMap fun j =>
            (rowSrc ⟨extracted.length + j.val, by
              have hj := j.isLt
              simp only [allBusRows, List.length_append, List.length_map]; omega⟩).tuples) =
            (sliceSegs.map fun s => (List.range s.len).map fun (k : Nat) =>
              (s.width, s.base + (k : GF), s.tStart + (k : GF), .alloc, s.init)).flatten := by
          rw [List.flatMap_def]
          congr 1
          apply List.ext_getElem (by simp)
          intro k hk1 _
          have hk : k < sliceSegs.length := by simpa using hk1
          simp [rowSrc, sortedBusRowRamSource, SortedRowRamSource.tuples]
        rw [hright, ← List.flatMap_def]
    exact hWalkPerm.trans (hfinEq ▸ hpermFin)
  have hEvLocal : ∀ e ∈ events,
      e.val.length = e.width ∧ e.width < Aiur.Library.U32.Goldilocks.modulus := by
    intro e he
    have htMem := hPermTuples.subset (List.mem_map.mpr ⟨e, he, rfl⟩)
    rcases List.mem_append.mp htMem with hfnT | hsegT
    · obtain ⟨op, hop, hteq⟩ := List.mem_map.mp hfnT
      obtain ⟨er, her, hopIn⟩ := List.mem_flatMap.mp hop
      obtain ⟨hcmem, hcmut, hcon, _, hrops⟩ := hErInfo er her
      rw [hrops] at hopIn
      obtain ⟨sop, hsop, rfl⟩ := List.mem_map.mp hopIn
      have hsopMem : sop ∈ er.chip.ramOps := by
        have hEq := ((hspec er.chip hcmem).mutTiming hcmut er.assign hcon).2.2.1
        rw [hEq] at hsop
        exact (List.mem_filter.mp hsop).1
      simp only [SortedRamEvent.toTuple, Prod.mk.injEq] at hteq
      rcases hteq with ⟨hw, _, _, _, hval⟩
      refine ⟨?_, ?_⟩
      · rw [← hval, ← hw]
        have hww : (sop.value.map (ArithExpr.denote er.assign)).words =
            sop.value.words.map (ArithExpr.denote er.assign) := rfl
        simp [SortedRamOp.eval, hww, (hspec er.chip hcmem).ramOpWidth sop hsopMem]
      · rw [← hw]; exact hOpWidthsSmall er.chip hcmem sop hsopMem
    · obtain ⟨s, hs, htIn⟩ := List.mem_flatMap.mp hsegT
      obtain ⟨k, _, hteq⟩ := List.mem_map.mp htIn
      simp only [SortedRamEvent.toTuple, Prod.mk.injEq] at hteq
      rcases hteq with ⟨hw, _, _, _, hval⟩
      obtain ⟨hwMem, _, hinitLen⟩ := hSegInfo s hs
      exact ⟨by rw [← hval, ← hw]; exact hinitLen,
        by rw [← hw]; exact hSliceWidthsSmall s.width hwMem⟩
  have hRamFieldBal : sortedRamFieldLedger events memTables = 0 := by
    rw [hfnRamEq, hMemRamEq, hSiRamEq] at hBusRam
    exact sortedRamFieldBal_of_busRam hMod _ sliceSegs events memTables hPermTuples hBusRam
      (fun p hp => hRamWidthsSmall p.1 (hMemFst ▸ List.mem_map.mpr ⟨p, hp, rfl⟩))
      (fun e he => (hEvLocal e he).2)
  have hEvBound39 : events.length ≤ 2 ^ 39 := by
    -- Strictly increasing `curTs < 2 ^ 32` implies `events.length ≤ 2 ^ 32 ≤ 2 ^ 39`!
    have hLen32 : ∀ (es : List (SortedRamEvent GF)) (lo : Nat),
        es.Pairwise (fun a b => a.curTs < b.curTs) →
        (∀ e ∈ es, lo ≤ e.curTs ∧ e.curTs < 2 ^ 32) →
        es.length ≤ 2 ^ 32 - lo := by
      intro es
      induction es with
      | nil => intro _ _ _; simp
      | cons e rest ih =>
          intro lo hpw hrng
          rw [List.pairwise_cons] at hpw
          have he := hrng e List.mem_cons_self
          have hrest := ih (e.curTs + 1) hpw.2 (fun x hx =>
            ⟨hpw.1 x hx, (hrng x (List.mem_cons_of_mem _ hx)).2⟩)
          simp only [List.length_cons]; omega
    have h32 := hLen32 events 0 hEventsSorted (fun e he => ⟨Nat.zero_le _, hEventsBound e he⟩)
    omega
  have hMemRowsLe39 : (memTables.map fun p => p.2.length).sum ≤ 2 ^ 39 := by
    rw [hMemLenSum]; exact hMemRowsBound
  have hSmallBal : OfflineRam.SmallCast GF
      (events.length + (memTables.map fun p => p.2.length).sum + 1) :=
    OfflineRam.smallCast_zmod Aiur.Library.U32.Goldilocks.modulus (by
      unfold Aiur.Library.U32.Goldilocks.modulus; omega)
  have hRamBal : sortedRamBalance events memTables :=
    sortedRamBalance_of_field_ledger hSmallBal (by omega) (by omega) hRamFieldBal
  obtain ⟨hUniqAl, hSRep, hMapCore, hOffRd, hOffRep, hAlValid, hAlBal, hRmBal, hTsRng⟩ :=
    goldilocks_sorted_ram_replay_sound
      hEventsSorted hEventsBound (fun e he => (hEvLocal e he).1)
      (hMemFst.symm ▸ hRamWidthsNd)
      (fun p hp => ⟨(hMemTablesFull p hp).1, (hMemTablesFull p hp).2.1⟩)
      hMemRowsLe39 hEvBound39 hRamFieldBal
  refine ⟨hOwnBound, hMemTablesFull, hSliceTabs, hRange48Valid, t,
    ⟨htWf, htRoot, htPerm, htIntervals, htTicksSpec, htTicksPerm, htTicksPw,
     htTicksNd1, htTicksNd2, htFlatNd,
     hEventsSorted, hEventsBound, hRamBal, hUniqAl, hSRep, hMapCore, hOffRd, hOffRep,
     hAlValid, hAlBal, hRmBal, hTsRng⟩,
    fun t' ht' => htUniq t' ⟨ht'.1, ht'.2.1, ht'.2.2.1⟩⟩

/-- Compiled/retuned corollary of `lowerSortedMutSystem_goldilocks_bridge`, starting directly
from `CircuitAirSatisfied` and `circuitLedger` over `lowerSortedMutSystemCompiled`. -/
theorem lowerSortedMutSystemCompiled_goldilocks_bridge
    (callableId : String → Nat) (system : SortedMutSystem GF)
    (romWidths ramWidths : List Nat) (sliceWidths : List Nat := [])
    (fixedMaps : List FixedMapMeta := [])
    (logBlowup : Nat := 2) (extDegree : Nat := goldilocksExtDegree)
    (st : SortedMutSystemTraces GF)
    (hlen : st.LengthsMatch system romWidths ramWidths sliceWidths fixedMaps logBlowup)
    (root : Telescoping.CallClaim (MutCallPayload GF) GF)
    (hrootZero : root.tIn = 0)
    (hsat : List.Forall₂ CircuitAirSatisfied
      (lowerSortedMutSystemCompiled callableId system romWidths ramWidths sliceWidths fixedMaps
        logBlowup extDegree)
      st.toList)
    (hbal : (List.zipWith circuitLedger
      (lowerSortedMutSystemCompiled callableId system romWidths ramWidths sliceWidths fixedMaps
        logBlowup extDegree)
      st.toList).sum +
      Finsupp.single (encodeMutCallClaim callableId root) (1 : GF) = 0)
    (hspec : ∀ c ∈ system.chips, SortedMutChipCompiledSpec c)
    (hdisc : SortedMutCallableDiscipline callableId system fixedMaps root)
    (hprep : Range16PrepValid st.range16Trace)
    (hRamWidthsNd : ramWidths.Nodup)
    (hRamWidthsSmall : ∀ w ∈ ramWidths, w < Aiur.Library.U32.Goldilocks.modulus)
    (hSliceWidthsSmall : ∀ w ∈ sliceWidths, w < Aiur.Library.U32.Goldilocks.modulus)
    (hOpWidthsSmall : ∀ c ∈ system.chips, ∀ op ∈ c.ramOps,
      op.width < Aiur.Library.U32.Goldilocks.modulus)
    (hSliceInitOpWidthsSmall : ∀ c ∈ system.chips, ∀ op ∈ c.sliceInits,
      op.width < Aiur.Library.U32.Goldilocks.modulus)
    (hOwnTotal :
      ((extractSortedSystemMutRows system.chips st.fnTraces).map (·.activeRow.ownTicks)).sum +
        (st.sliceInitTraces.map CircuitTrace.height).sum ≤ 2 ^ 32)
    (hSends : 1 + ((extractSortedSystemMutRows system.chips st.fnTraces).flatMap
      (·.activeRow.mutCalls)).length < Aiur.Library.U32.Goldilocks.modulus)
    (hMemRowsBound : (st.memTraces.map CircuitTrace.height).sum ≤ 2 ^ 39)
    (hRange16Len :
      (extractSortedSystemRange16Pushes system.chips st.fnTraces).length +
        ((List.zipWith (fun w tr => extractSortedMemRows w tr) ramWidths st.memTraces).flatMap
          extractSortedMemRange16Pushes).length <
        Aiur.Library.U32.Goldilocks.modulus) :
    let extracted := extractSortedSystemMutRows system.chips st.fnTraces
    let sliceSegs := extractSystemSliceSegmentsGF sliceWidths st.sliceInitTraces
    let allBusRows :=
      extracted.map (fun er => mapRowMsg eraseMutCallPayload er.activeRow) ++
      sliceSegs.map sliceSegmentToActiveRow
    let rowSrc := sortedBusRowRamSource extracted sliceSegs
    let rootBus : Telescoping.CallClaim (MutBusMsg GF) GF :=
      ⟨.fnCall root.msg, root.tIn, root.tOut⟩
    let memTables := List.zipWith (fun w tr => (w, extractSortedMemRows w tr)) ramWidths st.memTraces
    (allBusRows.map (·.ownTicks)).sum ≤ 2 ^ 32 ∧
    (∀ p ∈ memTables, ValidSortedMemTable p.1 p.2 ∧
      SortedMemLimbsInRange16 p.2 ∧ SortedMemTsBound 32 p.2) ∧
    (∀ i (hi : i < sliceWidths.length),
      Slice.ValidSliceInitTable sliceWidths[i]
        (extractSliceInitRows sliceWidths[i] (st.sliceInitTraces[i]'(hlen.2.2.2.2 ▸ hi)))) ∧
    (∀ i (hi : i < system.chips.length) r (hr : r < (st.fnTraces[i]'(hlen.1 ▸ hi)).height),
      let chip := system.chips[i]
      let w := (st.fnTraces[i]'(hlen.1 ▸ hi)).mainRow r
      w chip.numVars = 1 → ∀ rc ∈ chip.rangeChecks, rc.Valid w) ∧
    ∃! t : Telescoping.MutTree allBusRows,
      t.WellFormed ∧
      (allBusRows[t.rootIdx]).claim = rootBus ∧
      t.indices.Perm (List.finRange allBusRows.length) ∧
      (∀ i : Fin allBusRows.length, ∃ a b : Nat,
        (allBusRows[i]).claim.tIn = (a : GF) ∧
        (allBusRows[i]).claim.tOut = (b : GF) ∧
        a < b ∧ b ≤ (allBusRows.map (·.ownTicks)).sum) ∧
      (∀ p ∈ Telescoping.treeRamTimestamps t 0,
        p.2 = (p.1 : GF) ∧ 1 ≤ p.1 ∧ p.1 < (allBusRows.map (·.ownTicks)).sum) ∧
      ((Telescoping.treeRamTimestamps t 0).map Prod.snd).Perm
        (allBusRows.flatMap (·.ramTicks)) ∧
      ((Telescoping.treeRamTimestamps t 0).map Prod.fst).Pairwise (· < ·) ∧
      ((Telescoping.treeRamTimestamps t 0).map Prod.fst).Nodup ∧
      ((Telescoping.treeRamTimestamps t 0).map Prod.snd).Nodup ∧
      (allBusRows.flatMap (·.ramTicks)).Nodup ∧
      let events := treeAllSortedRamEvents rowSrc t 0
      let offEvs := annotateSortedToOffline events
      let allocs := OfflineRam.buildAllocs offEvs
      let finals := OfflineRam.buildFinals offEvs
      events.Pairwise (fun a b => a.curTs < b.curTs) ∧
      (∀ e ∈ events, e.curTs < 2 ^ 32) ∧
      sortedRamBalance events memTables ∧
      (∀ i j (hi : i < events.length) (hj : j < events.length),
        events[i].kind = .alloc → events[j].kind = .alloc →
        events[i].width = events[j].width → events[i].addr = events[j].addr → i = j) ∧
      sortedReplay (fun _ => none) events = some (sortedExpectedState events) ∧
      offEvs.map (fun e => (⟨e.width, e.addr, e.curTs, e.kind, e.newVal⟩ : SortedRamEvent GF)) = events ∧
      (∀ e ∈ offEvs, e.kind = .read → e.newVal = e.oldVal) ∧
      OfflineRam.replay (fun _ => none) offEvs = some (sortedExpectedState events) ∧
      OfflineRam.AllocTableValid allocs ∧
      OfflineRam.allocBalance offEvs allocs ∧
      OfflineRam.ramBalance offEvs finals ∧
      (∀ e ∈ offEvs, OfflineRam.TsRangeBound GF 32 e) := by
  have hsatUncomp : List.Forall₂ InputAirSatisfied
      (lowerSortedMutSystem callableId system romWidths ramWidths sliceWidths fixedMaps logBlowup)
      st.toList := by
    unfold lowerSortedMutSystemCompiled at hsat
    rw [List.forall₂_map_left_iff] at hsat
    exact hsat.imp fun inp tr h => (compileRetune_airSatisfied_iff inp logBlowup extDegree tr).mp h
  have hbalUncomp : (List.zipWith inputLedger
      (lowerSortedMutSystem callableId system romWidths ramWidths sliceWidths fixedMaps logBlowup)
      st.toList).sum +
      Finsupp.single (encodeMutCallClaim callableId root) (1 : GF) = 0 := by
    have hzip : List.zipWith circuitLedger
        (lowerSortedMutSystemCompiled callableId system romWidths ramWidths sliceWidths fixedMaps
          logBlowup extDegree)
        st.toList =
        List.zipWith inputLedger
          (lowerSortedMutSystem callableId system romWidths ramWidths sliceWidths fixedMaps logBlowup)
          st.toList := by
      unfold lowerSortedMutSystemCompiled
      have hlenEq : st.toList.length =
          (lowerSortedMutSystem callableId system romWidths ramWidths sliceWidths fixedMaps
            logBlowup).length := hsatUncomp.length_eq.symm
      apply List.ext_getElem (by simp [hlenEq])
      intro i hi1 _
      simp only [List.getElem_zipWith, List.getElem_map]
      exact compileRetune_ledger_eq _ logBlowup extDegree _
    rwa [hzip] at hbal
  exact lowerSortedMutSystem_goldilocks_bridge callableId system romWidths ramWidths sliceWidths
    fixedMaps logBlowup st hlen root hrootZero hsatUncomp hbalUncomp hspec hdisc hprep
    hRamWidthsNd hRamWidthsSmall hSliceWidthsSmall hOpWidthsSmall hSliceInitOpWidthsSmall
    hOwnTotal hSends hMemRowsBound hRange16Len

end SortedGoldilocksBridge

/-! ## 6. End-to-End Goldilocks `EvalFn` Soundness (`sorted_mutable_circuit_sound_goldilocks`) -/

section EndToEndEvalFnSoundness

private abbrev GF' := Aiur.Library.U32.Goldilocks.F

/-- Role of each logical witness column `v < orig.numVars` of a compiled Spice `MutChip F`
when lowered to an offloaded 1-lookup `SortedMutChip F`:
either retained at physical column `col < sorted.numVars`, or a stripped Spice-only column
(`prevTs`, 3 timestamp-difference limbs `l0, l1, l2`, or write `oldVal` word `j`) whose value
is deterministically reconstructed from the `<MEM_TRACE:w>` Spice witness at `(enable, curTs)`. -/
inductive SortedVarRole (F : Type) where
  | kept (col : Var)
  | spicePrevTs (enable : ArithExpr F) (curTs : ArithExpr F)
  | spiceLimb0 (enable : ArithExpr F) (curTs : ArithExpr F)
  | spiceLimb1 (enable : ArithExpr F) (curTs : ArithExpr F)
  | spiceLimb2 (enable : ArithExpr F) (curTs : ArithExpr F)
  | spiceOldVal (enable : ArithExpr F) (curTs : ArithExpr F) (wordIdx : Nat)
  deriving Repr

/-- Whether an `ArithExpr F` references only `.kept` variables under `role`. -/
def usesKept {F : Type} (role : Var → SortedVarRole F) : ArithExpr F → Bool
  | .const _ => true
  | .var v => match role v with | .kept _ => true | _ => false
  | .add a b | .sub a b | .mul a b => usesKept role a && usesKept role b

/-- Project a kept variable `v` to its column index in `sorted`. -/
def keptCol {F : Type} (role : Var → SortedVarRole F) (v : Var) : Var :=
  match role v with
  | .kept p => p
  | _ => 0

/-- Rewrite an `ArithExpr F` using only `.kept` variables into `sorted` column indices. -/
def stripExpr {F : Type} [Zero F] (role : Var → SortedVarRole F) : ArithExpr F → ArithExpr F
  | .const c => .const c
  | .var v => match role v with | .kept p => .var p | _ => .const 0
  | .add a b => .add (stripExpr role a) (stripExpr role b)
  | .sub a b => .sub (stripExpr role a) (stripExpr role b)
  | .mul a b => .mul (stripExpr role a) (stripExpr role b)

def stripWireExpr {F : Type} [Zero F] (role : Var → SortedVarRole F)
    (w : MutWireValue (ArithExpr F)) : MutWireValue (ArithExpr F) :=
  w.map (stripExpr role)

def stripWireVar {F : Type} (role : Var → SortedVarRole F)
    (w : MutWireValue Var) : MutWireValue Var :=
  w.map (keptCol role)

def sendUsesKept {F : Type} (role : Var → SortedVarRole F) (s : MutSend F) : Prop :=
  usesKept role s.enable = true ∧
  (∀ w ∈ s.args, ∀ e ∈ w.words, usesKept role e = true) ∧
  (∀ v ∈ s.result.words, ∃ p, role v = .kept p) ∧
  match s.timing with
  | none => True
  | some (tIn, tOut) => usesKept role tIn = true ∧ ∃ p, role tOut = .kept p

def stripSend {F : Type} [Zero F] (role : Var → SortedVarRole F) (s : MutSend F) : MutSend F :=
  { channel := s.channel
    args := s.args.map (stripWireExpr role)
    result := stripWireVar role s.result
    timing := s.timing.map fun (tIn, tOut) => (stripExpr role tIn, keptCol role tOut)
    enable := stripExpr role s.enable }

def memUsesKept {F : Type} (role : Var → SortedVarRole F) (m : MutMemoryLookup F) : Prop :=
  usesKept role m.address = true ∧
  usesKept role m.enable = true ∧
  ∀ e ∈ m.value.words, usesKept role e = true

def stripMemory {F : Type} [Zero F] (role : Var → SortedVarRole F) (m : MutMemoryLookup F) :
    MutMemoryLookup F :=
  { address := stripExpr role m.address
    value := stripWireExpr role m.value
    enable := stripExpr role m.enable }

def rcUsesKept {F : Type} (role : Var → SortedVarRole F) (rc : Range48Check F) : Prop :=
  usesKept role rc.value = true ∧
  usesKept role rc.enable = true ∧
  ∀ v ∈ rc.limbs, ∃ p, role v = .kept p

def stripRangeCheck {F : Type} [Zero F] (role : Var → SortedVarRole F) (rc : Range48Check F) :
    Range48Check F :=
  { value := stripExpr role rc.value
    limbs := rc.limbs.map (keptCol role)
    enable := stripExpr role rc.enable }

def sliceInitUsesKept {F : Type} (role : Var → SortedVarRole F) (op : SliceInitOp F) : Prop :=
  usesKept role op.tIn = true ∧
  usesKept role op.len = true ∧
  usesKept role op.base = true ∧
  usesKept role op.tOut = true ∧
  usesKept role op.enable = true ∧
  ∀ e ∈ op.init.words, usesKept role e = true

def stripSliceInit {F : Type} [Zero F] (role : Var → SortedVarRole F) (op : SliceInitOp F) :
    SliceInitOp F :=
  { width := op.width
    tIn := stripExpr role op.tIn
    len := stripExpr role op.len
    init := stripWireExpr role op.init
    base := stripExpr role op.base
    tOut := stripExpr role op.tOut
    enable := stripExpr role op.enable }

/-- Structural correspondence between one Spice `RamOp F` in `orig` and its stripped
1-lookup `SortedRamOp F` in `sorted`. -/
structure SortedRamOpLink {F : Type} [Zero F] (role : Var → SortedVarRole F)
    (op : RamOp F) (sop : SortedRamOp F) : Prop where
  kindEq : op.kind = sop.kind
  widthEq : op.width = sop.width
  addrKept : usesKept role op.address = true
  addrEq : stripExpr role op.address = sop.address
  curTsKept : usesKept role op.curTs = true
  curTsEq : stripExpr role op.curTs = sop.curTs
  enableKept : usesKept role op.enable = true
  enableEq : stripExpr role op.enable = sop.enable
  valTypeEq : op.newValue.type = sop.value.type
  valKept : ∀ e ∈ op.newValue.words, usesKept role e = true
  valEq : op.newValue.words.map (stripExpr role) = sop.value.words
  allocSpec : op.kind = .alloc → op.prevTs = .const 0 ∧ op.oldValue.words = []
  readSpec : op.kind = .read →
    (∃ vPrev, op.prevTs = .var vPrev ∧ role vPrev = .spicePrevTs sop.enable sop.curTs) ∧
    op.oldValue.words = op.newValue.words
  writeSpec : op.kind = .write →
    (∃ vPrev, op.prevTs = .var vPrev ∧ role vPrev = .spicePrevTs sop.enable sop.curTs) ∧
    op.oldValue.words.length = op.width ∧
    ∀ j (hj : j < op.oldValue.words.length),
      ∃ vj, op.oldValue.words[j] = .var vj ∧ role vj = .spiceOldVal sop.enable sop.curTs j

/- Structural correspondence between event trees of `orig : MutChip F` and `sorted : SortedMutChip F`. -/
mutual
  def SortedMutEventLink {F : Type} [Zero F] (role : Var → SortedVarRole F) :
      MutEvent F → SortedMutEvent F → Prop
    | .ram op, .ram sop => SortedRamOpLink role op sop
    | .call s, .call ss => sendUsesKept role s ∧ stripSend role s = ss
    | .sliceInit op, .sliceInit sop => sliceInitUsesKept role op ∧ stripSliceInit role op = sop
    | .choice arms, .choice sarms => SortedMutEventArmsLink role arms sarms
    | _, _ => False

  def SortedMutEventListLink {F : Type} [Zero F] (role : Var → SortedVarRole F) :
      List (MutEvent F) → List (SortedMutEvent F) → Prop
    | [], [] => True
    | e :: es, se :: ses => SortedMutEventLink role e se ∧ SortedMutEventListLink role es ses
    | _, _ => False

  def SortedMutEventArmsLink {F : Type} [Zero F] (role : Var → SortedVarRole F) :
      List (ArithExpr F × List (MutEvent F)) → List (ArithExpr F × List (SortedMutEvent F)) → Prop
    | [], [] => True
    | (sel, evs) :: rest, (ssel, sevs) :: srest =>
        usesKept role sel = true ∧ stripExpr role sel = ssel ∧
        SortedMutEventListLink role evs sevs ∧ SortedMutEventArmsLink role rest srest
    | _, _ => False
end

/-- Proof-carrying link under an explicit variable-role map `role : Var → SortedVarRole F`
certifying that `sorted : SortedMutChip F` is obtained from a compiled Spice `orig : MutChip F`
by stripping Spice-only RAM witness columns (`prevTs`, 3×16-bit `tsChecks` limbs, write `oldVal`)
and `tsDiffPoly` constraints while retaining every non-Spice constraint, send, ROM lookup,
48-bit slice range check, `<SLICE_INIT:w>` op, and 1-lookup `SortedRamOp`. -/
structure SortedChipLinkWithRole {F : Type} [Field F] [DecidableEq F] (role : Var → SortedVarRole F)
    (orig : MutChip F) (sorted : SortedMutChip F) : Prop where
  nameEq : orig.name = sorted.name
  mutEq : orig.isMutable = sorted.isMutable
  inputsKept : ∀ w ∈ orig.inputs, ∀ v ∈ w.words, ∃ p, role v = .kept p
  inputsEq : orig.inputs.map (stripWireVar role) = sorted.inputs
  outputKept : ∀ e ∈ orig.output.words, usesKept role e = true
  outputEq : stripWireExpr role orig.output = sorted.output
  tInMatch : match orig.tIn, sorted.tIn with
    | some v, some p => role v = .kept p
    | none, none => True
    | _, _ => False
  tOutMatch : match orig.tOut, sorted.tOut with
    | some e, some se => usesKept role e = true ∧ stripExpr role e = se
    | none, none => True
    | _, _ => False
  constraintsLink : ∀ c ∈ orig.constraints,
    (usesKept role c = true ∧ stripExpr role c ∈ sorted.constraints) ∨
    (∃ chk ∈ orig.tsChecks, ∃ l0 l1 l2 : Var,
      chk.limbs = [l0, l1, l2] ∧
      c = ArithExpr.mul chk.enable (Compiler.tsDiffPoly chk.curTs chk.prevTs l0 l1 l2))
  sendsKept : ∀ s ∈ orig.sends, sendUsesKept role s
  sendsEq : orig.sends.map (stripSend role) = sorted.sends
  memKept : ∀ m ∈ orig.memory, memUsesKept role m
  memEq : orig.memory.map (stripMemory role) = sorted.memory
  rcKept : ∀ rc ∈ orig.rangeChecks, rcUsesKept role rc
  rcEq : orig.rangeChecks.map (stripRangeCheck role) = sorted.rangeChecks
  siKept : ∀ op ∈ orig.sliceInits, sliceInitUsesKept role op
  siEq : orig.sliceInits.map (stripSliceInit role) = sorted.sliceInits
  tsChecksLink : ∀ chk ∈ orig.tsChecks,
    usesKept role chk.enable = true ∧
    usesKept role chk.curTs = true ∧
    ∃ vPrev l0 l1 l2 : Var,
      chk.prevTs = .var vPrev ∧
      chk.limbs = [l0, l1, l2] ∧
      role vPrev = .spicePrevTs (stripExpr role chk.enable) (stripExpr role chk.curTs) ∧
      role l0 = .spiceLimb0 (stripExpr role chk.enable) (stripExpr role chk.curTs) ∧
      role l1 = .spiceLimb1 (stripExpr role chk.enable) (stripExpr role chk.curTs) ∧
      role l2 = .spiceLimb2 (stripExpr role chk.enable) (stripExpr role chk.curTs) ∧
      ∃ sop ∈ sorted.ramOps, sop.kind ≠ .alloc ∧
        sop.enable = stripExpr role chk.enable ∧
        sop.curTs = stripExpr role chk.curTs
  ramOpsLink : List.Forall₂ (SortedRamOpLink role) orig.ramOps sorted.ramOps
  eventsLink : SortedMutEventListLink role orig.events sorted.events
  eventsSendsSub : ∀ a : Var → F, ∀ s,
    ActiveEvent.call s ∈ MutEvent.activeEvents a orig.events → s ∈ orig.sends
  eventsSiSub : ∀ a : Var → F, ∀ op,
    ActiveEvent.sliceInit op ∈ MutEvent.activeEvents a orig.events → op ∈ orig.sliceInits

/-- Existence of a valid variable-role link between `orig : MutChip F` and `sorted : SortedMutChip F`. -/
def SortedChipLink {F : Type} [Field F] [DecidableEq F]
    (orig : MutChip F) (sorted : SortedMutChip F) : Prop :=
  ∃ role : Var → SortedVarRole F, SortedChipLinkWithRole role orig sorted

/-- System-level link between a compiled Spice `MutSystem F` and its offloaded 1-lookup
`SortedMutSystem F`. -/
structure SortedSystemLink {F : Type} [Field F] [DecidableEq F]
    (origSys : MutSystem F) (sortedSys : SortedMutSystem F) : Prop where
  chipsLink : List.Forall₂ SortedChipLink origSys.chips sortedSys.chips
  enumsEq : origSys.enums = sortedSys.enums
  tablesEq : origSys.tables = sortedSys.tables
  mapsEq : origSys.maps = sortedSys.maps
  noMemoizeEq : origSys.noMemoize = sortedSys.noMemoize

/-- Look up the unique synthesized Spice `OfflineRam.RamEvent GF` for a given field timestamp. -/
def spiceWitnessForTs (offEvs : List (OfflineRam.RamEvent GF')) (tsF : GF') :
    Option (OfflineRam.RamEvent GF') :=
  offEvs.find? fun e => decide ((e.curTs : GF') = tsF)

/-- Lift a `sorted` row assignment `a : Var → GF` to a full Spice assignment for `orig`
by populating every stripped Spice variable from `wit := spiceWitnessForTs offEvs`. -/
def liftSortedAssignGF (role : Var → SortedVarRole GF') (a : Var → GF')
    (wit : GF' → Option (OfflineRam.RamEvent GF')) (v : Var) : GF' :=
  match role v with
  | .kept p => a p
  | .spicePrevTs en curTs =>
      if en.denote a = 1 then
        match wit (curTs.denote a) with
        | some e => e.prevTs
        | none => 0
      else 0
  | .spiceLimb0 en curTs =>
      if en.denote a = 1 then
        match wit (curTs.denote a) with
        | some e => ((((e.curTs : GF') - e.prevTs - 1).val % 65536 : Nat) : GF')
        | none => 0
      else 0
  | .spiceLimb1 en curTs =>
      if en.denote a = 1 then
        match wit (curTs.denote a) with
        | some e => (((((e.curTs : GF') - e.prevTs - 1).val / 65536) % 65536 : Nat) : GF')
        | none => 0
      else 0
  | .spiceLimb2 _ _ => 0
  | .spiceOldVal en curTs j =>
      if en.denote a = 1 then
        match wit (curTs.denote a) with
        | some e => e.oldVal.getD j 0
        | none => 0
      else 0

/-- Construct the lifted Spice `Row GF` of length `orig.numVars` for `orig : MutChip GF`. -/
def liftSortedRowGF (orig : MutChip GF') (role : Var → SortedVarRole GF') (a : Var → GF')
    (wit : GF' → Option (OfflineRam.RamEvent GF')) : Row GF' :=
  ⟨orig.name, (List.range orig.numVars).map (liftSortedAssignGF role a wit)⟩

private theorem liftSortedRowGF_length (orig : MutChip GF') (role : Var → SortedVarRole GF')
    (a : Var → GF') (wit : GF' → Option (OfflineRam.RamEvent GF')) :
    (liftSortedRowGF orig role a wit).values.length = orig.numVars := by
  simp [liftSortedRowGF]

private theorem liftSortedRowGF_assignment_lt {orig : MutChip GF'}
    {role : Var → SortedVarRole GF'} {a : Var → GF'}
    {wit : GF' → Option (OfflineRam.RamEvent GF')} {v : Var} (hv : v < orig.numVars) :
    (liftSortedRowGF orig role a wit).assignment v = liftSortedAssignGF role a wit v := by
  simp [liftSortedRowGF, Row.assignment, Scalar.Circuit.Row.assignment, hv]

private theorem denote_liftSortedAssignGF_of_usesKept {role : Var → SortedVarRole GF'}
    {a : Var → GF'} {wit : GF' → Option (OfflineRam.RamEvent GF')}
    {e : ArithExpr GF'} (hk : usesKept role e = true) :
    e.denote (liftSortedAssignGF role a wit) = (stripExpr role e).denote a := by
  induction e with
  | const _ => rfl
  | var v =>
      simp only [usesKept] at hk
      cases hrv : role v <;> simp [hrv] at hk
      simp [stripExpr, liftSortedAssignGF, hrv, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote]
  | add x y ihx ihy =>
      simp only [usesKept, Bool.and_eq_true] at hk
      simp [stripExpr, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, ihx hk.1, ihy hk.2]
  | sub x y ihx ihy =>
      simp only [usesKept, Bool.and_eq_true] at hk
      simp [stripExpr, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, ihx hk.1, ihy hk.2]
  | mul x y ihx ihy =>
      simp only [usesKept, Bool.and_eq_true] at hk
      simp [stripExpr, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, ihx hk.1, ihy hk.2]

private theorem denote_congr_inBounds_local {numVars : Nat} {a b : Var → GF'}
    (h : ∀ v < numVars, a v = b v) {e : ArithExpr GF'} (hb : e.inBounds numVars = true) :
    e.denote a = e.denote b := by
  induction e with
  | const _ => rfl
  | var v =>
      simp only [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, decide_eq_true_eq] at hb
      exact h v hb
  | add x y ihx ihy =>
      simp only [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, Bool.and_eq_true] at hb
      simp [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, ihx hb.1, ihy hb.2]
  | sub x y ihx ihy =>
      simp only [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, Bool.and_eq_true] at hb
      simp [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, ihx hb.1, ihy hb.2]
  | mul x y ihx ihy =>
      simp only [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, Bool.and_eq_true] at hb
      simp [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, ihx hb.1, ihy hb.2]

private theorem denote_liftSortedRowGF_of_usesKept {orig : MutChip GF'}
    {role : Var → SortedVarRole GF'} {a : Var → GF'}
    {wit : GF' → Option (OfflineRam.RamEvent GF')} {e : ArithExpr GF'}
    (hb : e.inBounds orig.numVars = true) (hk : usesKept role e = true) :
    e.denote (liftSortedRowGF orig role a wit).assignment = (stripExpr role e).denote a := by
  rw [denote_congr_inBounds_local (fun _ hv => liftSortedRowGF_assignment_lt hv) hb]
  exact denote_liftSortedAssignGF_of_usesKept hk

private theorem spiceWitnessForTs_eq_some {offEvs : List (OfflineRam.RamEvent GF')}
    (hNd : (offEvs.map fun e => (e.curTs : GF')).Nodup)
    {e : OfflineRam.RamEvent GF'} (he : e ∈ offEvs) :
    spiceWitnessForTs offEvs (e.curTs : GF') = some e := by
  induction offEvs with
  | nil => cases he
  | cons x rest ih =>
      simp only [List.map_cons, List.nodup_cons] at hNd
      unfold spiceWitnessForTs
      rw [List.find?_cons]
      rcases List.mem_cons.mp he with rfl | he'
      · simp
      · have hne : (x.curTs : GF') ≠ (e.curTs : GF') := fun h =>
          hNd.1 (List.mem_map.mpr ⟨e, he', h.symm⟩)
        simp only [decide_eq_false hne]
        exact ih hNd.2 he'

private theorem offEvs_curTs_nodup_of_sorted
    {events : List (SortedRamEvent GF')} {offEvs : List (OfflineRam.RamEvent GF')}
    (hSorted : events.Pairwise (fun a b => a.curTs < b.curTs))
    (hBound : ∀ e ∈ events, e.curTs < 2 ^ 32)
    (hCore : offEvs.map (fun e => (⟨e.width, e.addr, e.curTs, e.kind, e.newVal⟩ :
      SortedRamEvent GF')) = events) :
    (offEvs.map fun e => (e.curTs : GF')).Nodup := by
  have hMapNat : offEvs.map (·.curTs) = events.map (·.curTs) := by
    rw [← hCore, List.map_map]; rfl
  have hMapGF : offEvs.map (fun e => (e.curTs : GF')) =
      (events.map (·.curTs)).map (fun n : Nat => (n : GF')) := by
    rw [← hMapNat, List.map_map]; rfl
  rw [hMapGF]
  have hSmall : OfflineRam.SmallCast GF' (2 ^ 32) :=
    OfflineRam.smallCast_zmod Aiur.Library.U32.Goldilocks.modulus (by
      unfold Aiur.Library.U32.Goldilocks.modulus; norm_num)
  have hAux : ∀ (es : List (SortedRamEvent GF')),
      es.Pairwise (fun a b => a.curTs < b.curTs) →
      (∀ e ∈ es, e.curTs < 2 ^ 32) →
      ((es.map (·.curTs)).map (fun n : Nat => (n : GF'))).Nodup := by
    intro es
    induction es with
    | nil => intro _ _; simp
    | cons e rest ih =>
        intro hpw hb
        rw [List.pairwise_cons] at hpw
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hpw.2 (fun x hx => hb x (List.mem_cons_of_mem _ hx))⟩
        intro hmem
        obtain ⟨n, hn, hcast⟩ := List.mem_map.mp hmem
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hn
        have hlt := hpw.1 x hx
        have heq := OfflineRam.smallCast_inj hSmall
          (hb x (List.mem_cons_of_mem _ hx)) (hb e List.mem_cons_self) hcast
        omega
  exact hAux events hSorted hBound

private theorem offEvs_oldVal_length_of_replay
    {offEvs : List (OfflineRam.RamEvent GF')} {finalState : OfflineRam.RamMap GF'}
    (hRep : OfflineRam.replay (fun _ => none) offEvs = some finalState) :
    ∀ e ∈ offEvs, e.kind ≠ .alloc → e.oldVal.length = e.width := by
  have hAux : ∀ (st : OfflineRam.RamMap GF') (es : List (OfflineRam.RamEvent GF'))
      (fin : OfflineRam.RamMap GF'),
      (∀ w a v, st (w, a) = some v → v.length = w) →
      OfflineRam.replay st es = some fin →
      ∀ e ∈ es, e.kind ≠ .alloc → e.oldVal.length = e.width := by
    intro st es
    induction es generalizing st with
    | nil => intro _ _ _ _ h; cases h
    | cons e rest ih =>
        intro fin hInv hR x hx hne
        simp only [OfflineRam.replay] at hR
        cases hStep : OfflineRam.replayStep st e with
        | none => simp [hStep] at hR
        | some st1 =>
            rw [hStep] at hR
            have hInv1 : ∀ w a v, st1 (w, a) = some v → v.length = w := by
              intro w a v hv
              cases hk : e.kind <;> simp only [OfflineRam.replayStep, hk] at hStep
              · cases hcur : st (e.width, e.addr) with
                | some _ => simp [hcur] at hStep
                | none =>
                    simp only [hcur] at hStep
                    split_ifs at hStep with hw
                    simp only [Option.some.injEq] at hStep
                    rw [← hStep] at hv
                    by_cases heq : (w, a) = (e.width, e.addr)
                    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                      simp only [Function.update_self, Option.some.injEq] at hv
                      exact hv ▸ hw.2
                    · rw [Function.update_of_ne heq] at hv
                      exact hInv w a v hv
              · cases hcur : st (e.width, e.addr) with
                | none => simp [hcur] at hStep
                | some cur =>
                    simp only [hcur] at hStep
                    split_ifs at hStep with hcond
                    simp only [Option.some.injEq] at hStep
                    rw [← hStep] at hv
                    exact hInv w a v hv
              · cases hcur : st (e.width, e.addr) with
                | none => simp [hcur] at hStep
                | some cur =>
                    simp only [hcur] at hStep
                    split_ifs at hStep with hcond
                    simp only [Option.some.injEq] at hStep
                    rw [← hStep] at hv
                    by_cases heq : (w, a) = (e.width, e.addr)
                    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                      simp only [Function.update_self, Option.some.injEq] at hv
                      exact hv ▸ hcond.2
                    · rw [Function.update_of_ne heq] at hv
                      exact hInv w a v hv
            rcases List.mem_cons.mp hx with rfl | hx'
            · cases hk : x.kind with
              | alloc => exact absurd hk hne
              | read =>
                  simp only [OfflineRam.replayStep, hk] at hStep
                  cases hcur : st (x.width, x.addr) with
                  | none => simp [hcur] at hStep
                  | some cur =>
                      simp only [hcur] at hStep
                      split_ifs at hStep with hcond
                      rw [← Option.some.inj hcond.1]; exact hInv x.width x.addr cur hcur
              | write =>
                  simp only [OfflineRam.replayStep, hk] at hStep
                  cases hcur : st (x.width, x.addr) with
                  | none => simp [hcur] at hStep
                  | some cur =>
                      simp only [hcur] at hStep
                      split_ifs at hStep with hcond
                      rw [← Option.some.inj hcond.1]; exact hInv x.width x.addr cur hcur
            · exact ih st1 fin hInv1 hR x hx' hne
  exact hAux (fun _ => none) offEvs finalState (fun _ _ _ h => by cases h) hRep

/-- Core mutual event-lifting lemma relating `orig.events` (at `origRow.assignment`) to
`sorted.events` (at `a : Var → GF`). -/
private theorem lift_events_correspondence
    {orig : MutChip GF'} {role : Var → SortedVarRole GF'}
    {a : Var → GF'} {wit : GF' → Option (OfflineRam.RamEvent GF')}
    (hNameNotSi : ∀ s : MutSend GF', s ∈ orig.sends → s.timing.isSome = true →
      ∀ w, s.channel ≠ sliceInitChannel w)
    (hSiWidth : ∀ op : SliceInitOp GF', op ∈ orig.sliceInits → op.init.words.length = op.width)
    (hSiBool : ∀ op : SliceInitOp GF', op ∈ orig.sliceInits →
      (stripExpr role op.enable).denote a = 0 ∨ (stripExpr role op.enable).denote a = 1) :
    let origA := (liftSortedRowGF orig role a wit).assignment
    ∀ (es : List (MutEvent GF')) (ses : List (SortedMutEvent GF')),
      MutEvent.listInBounds orig.numVars es = true →
      SortedMutEventListLink role es ses →
      (∀ s, ActiveEvent.call s ∈ MutEvent.activeEvents origA es → s ∈ orig.sends) →
      (∀ op, ActiveEvent.sliceInit op ∈ MutEvent.activeEvents origA es → op ∈ orig.sliceInits) →
      (MutEvent.activeSteps origA es = SortedMutEvent.activeSteps a ses) ∧
      (List.Forall₂ (SortedRamOpLink role) (MutEvent.activeRamOps origA es)
        (SortedMutEvent.activeRamOps a ses)) ∧
      ((MutEvent.activeSliceInits origA es).map (·.toSliceInitCall origA) =
        ((SortedMutEvent.activeSteps a ses).filterMap Telescoping.MutStep.mutCall?).filterMap
          fun c => match eraseMutCallPayload c.msg with
            | .sliceInit w len init base => some ⟨w, c.tIn, len, init, base, c.tOut⟩
            | .fnCall _ => none) ∧
      (((MutEvent.activeEvents origA es).filterMap fun
          | .call s => s.callClaim? origA
          | .ram _ | .sliceInit _ => none) =
        ((SortedMutEvent.activeSteps a ses).filterMap Telescoping.MutStep.mutCall?).filterMap
          fun c => match eraseMutCallPayload c.msg with
            | .fnCall p => some ⟨p, c.tIn, c.tOut⟩
            | .sliceInit _ _ _ _ => none) := by
  intro origA
  have hSendEq : ∀ s : MutSend GF', s.inBounds orig.numVars = true → sendUsesKept role s →
      s.message origA = (stripSend role s).message a ∧
      s.callClaim? origA = (stripSend role s).callClaim? a := by
    intro s hb hk
    simp only [MutSend.inBounds, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hb
    rcases hk with ⟨henK, hargsK, hresK, htimK⟩
    have hMsg : s.message origA = (stripSend role s).message a := by
      unfold MutSend.message stripSend
      congr 1
      · rw [List.map_map]
        apply List.map_congr_left
        intro w hw
        cases w with | mk ty ws =>
          simp only [Function.comp_apply, stripWireExpr, MutWireValue.map, List.map_map,
            MutWireValue.mk.injEq, true_and]
          apply List.map_congr_left
          intro e he
          exact denote_liftSortedRowGF_of_usesKept
            (hb.1.2 e (List.mem_flatMap.mpr ⟨⟨ty, ws⟩, hw, he⟩)) (hargsK ⟨ty, ws⟩ hw e he)
      · cases hres : s.result with | mk ty ws =>
          simp only [stripWireVar, MutWireValue.map, List.map_map, MutWireValue.mk.injEq, true_and]
          apply List.map_congr_left
          intro v hv
          have hvLt : v < orig.numVars := hb.1.1.1 v (by simp [hres, hv])
          obtain ⟨p, hp⟩ := hresK v (by simp [hres, hv])
          simp [origA, liftSortedRowGF_assignment_lt hvLt, liftSortedAssignGF, keptCol, hp]
      · cases htim : s.timing with
        | none => rfl
        | some pair =>
            rcases pair with ⟨tIn, tOut⟩
            simp only [htim, Bool.and_eq_true, decide_eq_true_eq] at hb htimK
            obtain ⟨p, hp⟩ := htimK.2
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
            exact ⟨denote_liftSortedRowGF_of_usesKept hb.2.1 htimK.1,
              by simp [origA, liftSortedRowGF_assignment_lt hb.2.2, liftSortedAssignGF, keptCol, hp]⟩
    exact ⟨hMsg, by simp [MutSend.callClaim?, hMsg]⟩
  have hSiEq : ∀ op : SliceInitOp GF', op.inBounds orig.numVars = true → sliceInitUsesKept role op →
      op.callClaim origA = (stripSliceInit role op).callClaim a ∧
      op.toSliceInitCall origA = (stripSliceInit role op).toSliceInitCall a := by
    intro op hb hk
    simp only [SliceInitOp.inBounds, Bool.and_eq_true, List.all_eq_true] at hb
    rcases hk with ⟨htInK, hlenK, hbaseK, htOutK, _, hinitK⟩
    have hCall : op.toSliceInitCall origA = (stripSliceInit role op).toSliceInitCall a := by
      unfold SliceInitOp.toSliceInitCall stripSliceInit
      congr 1
      · exact denote_liftSortedRowGF_of_usesKept hb.1.1.1.1.1 htInK
      · exact denote_liftSortedRowGF_of_usesKept hb.1.1.1.1.2 hlenK
      · simp only [stripWireExpr, MutWireValue.map, List.map_map]
        apply List.map_congr_left
        intro e he
        exact denote_liftSortedRowGF_of_usesKept (hb.1.1.1.2 e he) (hinitK e he)
      · exact denote_liftSortedRowGF_of_usesKept hb.1.1.2 hbaseK
      · exact denote_liftSortedRowGF_of_usesKept hb.1.2 htOutK
    have hClaim : op.callClaim origA = (stripSliceInit role op).callClaim a := by
      unfold SliceInitOp.callClaim SliceInitOp.callPayload stripSliceInit
      congr 1
      · simp only [Prod.mk.injEq, true_and, List.cons.injEq, and_true, MutWireValue.field,
          MutWireValue.mk.injEq, List.map_cons, List.map_nil]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · exact denote_liftSortedRowGF_of_usesKept hb.1.1.1.1.2 hlenK
        · cases hi : op.init with | mk ty ws =>
            simp only [stripWireExpr, MutWireValue.map, List.map_map, MutWireValue.mk.injEq, true_and]
            apply List.map_congr_left
            intro e he
            exact denote_liftSortedRowGF_of_usesKept (hb.1.1.1.2 e (by simp [hi, he]))
              (hinitK e (by simp [hi, he]))
        · exact denote_liftSortedRowGF_of_usesKept hb.1.1.2 hbaseK
      · exact denote_liftSortedRowGF_of_usesKept hb.1.1.1.1.1 htInK
      · exact denote_liftSortedRowGF_of_usesKept hb.1.2 htOutK
    exact ⟨hClaim, hCall⟩
  have main : ∀ n : Nat,
      (∀ (e : MutEvent GF') (se : SortedMutEvent GF'), sizeOf e ≤ n →
        e.inBounds orig.numVars = true → SortedMutEventLink role e se →
        (∀ s, ActiveEvent.call s ∈ e.activeEventsOf origA → s ∈ orig.sends) →
        (∀ op, ActiveEvent.sliceInit op ∈ e.activeEventsOf origA → op ∈ orig.sliceInits) →
        (e.activeStepsOf origA = se.activeStepsOf a) ∧
        (List.Forall₂ (SortedRamOpLink role) (e.activeRamOpsOf origA) (se.activeRamOpsOf a)) ∧
        ((e.activeSliceInitsOf origA).map (·.toSliceInitCall origA) =
          ((se.activeStepsOf a).filterMap Telescoping.MutStep.mutCall?).filterMap
            fun c => match eraseMutCallPayload c.msg with
              | .sliceInit w len init base => some ⟨w, c.tIn, len, init, base, c.tOut⟩
              | .fnCall _ => none) ∧
        (((e.activeEventsOf origA).filterMap fun
            | .call s => s.callClaim? origA | .ram _ | .sliceInit _ => none) =
          ((se.activeStepsOf a).filterMap Telescoping.MutStep.mutCall?).filterMap
            fun c => match eraseMutCallPayload c.msg with
              | .fnCall p => some ⟨p, c.tIn, c.tOut⟩ | .sliceInit _ _ _ _ => none)) ∧
      (∀ (es : List (MutEvent GF')) (ses : List (SortedMutEvent GF')), sizeOf es ≤ n →
        MutEvent.listInBounds orig.numVars es = true →
        SortedMutEventListLink role es ses →
        (∀ s, ActiveEvent.call s ∈ MutEvent.activeEvents origA es → s ∈ orig.sends) →
        (∀ op, ActiveEvent.sliceInit op ∈ MutEvent.activeEvents origA es → op ∈ orig.sliceInits) →
        (MutEvent.activeSteps origA es = SortedMutEvent.activeSteps a ses) ∧
        (List.Forall₂ (SortedRamOpLink role) (MutEvent.activeRamOps origA es)
          (SortedMutEvent.activeRamOps a ses)) ∧
        ((MutEvent.activeSliceInits origA es).map (·.toSliceInitCall origA) =
          ((SortedMutEvent.activeSteps a ses).filterMap Telescoping.MutStep.mutCall?).filterMap
            fun c => match eraseMutCallPayload c.msg with
              | .sliceInit w len init base => some ⟨w, c.tIn, len, init, base, c.tOut⟩
              | .fnCall _ => none) ∧
        (((MutEvent.activeEvents origA es).filterMap fun
            | .call s => s.callClaim? origA | .ram _ | .sliceInit _ => none) =
          ((SortedMutEvent.activeSteps a ses).filterMap Telescoping.MutStep.mutCall?).filterMap
            fun c => match eraseMutCallPayload c.msg with
              | .fnCall p => some ⟨p, c.tIn, c.tOut⟩ | .sliceInit _ _ _ _ => none)) := by
    intro n
    induction n with
    | zero =>
        refine ⟨fun e _ hsz => by cases e <;> simp at hsz,
                fun es _ hsz => by cases es <;> simp at hsz⟩
    | succ m ih =>
        refine ⟨?_, ?_⟩
        · intro e se hsz hb hlink hS hSi
          cases e with
          | ram op =>
              cases se with
              | ram sop =>
                  have hop : SortedRamOpLink role op sop := hlink
                  simp only [MutEvent.inBounds, RamOp.inBounds, Bool.and_eq_true] at hb
                  have hen : op.enable.denote origA = sop.enable.denote a := by
                    rw [← hop.enableEq]; exact denote_liftSortedRowGF_of_usesKept hb.2 hop.enableKept
                  have hcur : op.curTs.denote origA = sop.curTs.denote a := by
                    rw [← hop.curTsEq]
                    exact denote_liftSortedRowGF_of_usesKept hb.1.1.1.2 hop.curTsKept
                  simp only [MutEvent.activeStepsOf, SortedMutEvent.activeStepsOf,
                    MutEvent.activeRamOpsOf, SortedMutEvent.activeRamOpsOf,
                    MutEvent.activeSliceInitsOf, MutEvent.activeEventsOf, hen, hcur]
                  split_ifs <;> simp [hop, Telescoping.MutStep.mutCall?]
              | call _ | sliceInit _ | choice _ => cases hlink
          | call s =>
              cases se with
              | call ss =>
                  rcases hlink with ⟨hs, rfl⟩
                  simp only [MutEvent.inBounds, Bool.and_eq_true] at hb
                  have hbS := hb.1
                  have htimSome := hb.2
                  have henB : s.enable.inBounds orig.numVars = true := by
                    simp only [MutSend.inBounds, Bool.and_eq_true] at hbS; exact hbS.1.1.2
                  have hen : s.enable.denote origA = (stripSend role s).enable.denote a :=
                    denote_liftSortedRowGF_of_usesKept henB hs.1
                  have hcc := (hSendEq s hbS hs).2
                  simp only [MutEvent.activeStepsOf, SortedMutEvent.activeStepsOf,
                    MutEvent.activeRamOpsOf, SortedMutEvent.activeRamOpsOf,
                    MutEvent.activeSliceInitsOf, MutEvent.activeEventsOf, hen]
                  by_cases h1 : (stripSend role s).enable.denote a = 1
                  · have hsIn : s ∈ orig.sends := hS s (by simp [MutEvent.activeEventsOf, hen, h1])
                    have hne : ∀ w, s.channel ≠ sliceInitChannel w := hNameNotSi s hsIn htimSome
                    cases htim : s.timing with
                    | none => simp [htim] at htimSome
                    | some pair =>
                        have hccVal : s.callClaim? origA =
                            some ⟨(s.channel, s.args.map (MutWireValue.map (ArithExpr.denote origA)),
                              s.result.map origA), pair.1.denote origA, origA pair.2⟩ := by
                          simp [MutSend.callClaim?, MutSend.message, MutMessage.callClaim?,
                            MutMessage.payload, htim]
                        have hccS : (stripSend role s).callClaim? a = s.callClaim? origA := hcc.symm
                        simp only [h1, ↓reduceIte, hccS, hccVal, List.map_nil, List.filterMap_cons,
                          List.filterMap_nil, Telescoping.MutStep.mutCall?,
                          eraseMutCallPayload_mk_of_ne_sliceInit hne, List.forall₂_nil_left_iff,
                          and_self, true_and]
                  · simp [h1]
              | ram _ | sliceInit _ | choice _ => cases hlink
          | sliceInit op =>
              cases se with
              | sliceInit sop =>
                  rcases hlink with ⟨hop, rfl⟩
                  simp only [MutEvent.inBounds] at hb
                  have hbSi : op.inBounds orig.numVars = true := hb
                  have henB : op.enable.inBounds orig.numVars = true := by
                    simp only [SliceInitOp.inBounds, Bool.and_eq_true] at hbSi; exact hbSi.2
                  have hen : op.enable.denote origA = (stripSliceInit role op).enable.denote a :=
                    denote_liftSortedRowGF_of_usesKept henB hop.2.2.2.2.1
                  obtain ⟨hClaim, hCall⟩ := hSiEq op hbSi hop
                  simp only [MutEvent.activeStepsOf, SortedMutEvent.activeStepsOf,
                    MutEvent.activeRamOpsOf, SortedMutEvent.activeRamOpsOf,
                    MutEvent.activeSliceInitsOf, MutEvent.activeEventsOf, hen]
                  by_cases h1 : (stripSliceInit role op).enable.denote a = 1
                  · have hopIn : op ∈ orig.sliceInits :=
                      hSi op (by simp [MutEvent.activeEventsOf, hen, h1])
                    have hwS : (stripSliceInit role op).init.words.length = (stripSliceInit role op).width := by
                      simp [stripSliceInit, stripWireExpr, MutWireValue.map, hSiWidth op hopIn]
                    have herase : eraseMutCallPayload ((stripSliceInit role op).callClaim a).msg =
                        .sliceInit (stripSliceInit role op).width
                          ((stripSliceInit role op).len.denote a)
                          ((stripSliceInit role op).init.words.map (ArithExpr.denote a))
                          ((stripSliceInit role op).base.denote a) :=
                      eraseMutCallPayload_sliceInitOp (stripSliceInit role op) a hwS
                    have h1ne0 : ((1 : GF') ≠ 0) = True := eq_true one_ne_zero
                    simp only [h1, h1ne0, ↓reduceIte, List.map_cons, List.map_nil,
                      List.filterMap_cons, List.filterMap_nil, Telescoping.MutStep.mutCall?,
                      herase]
                    exact ⟨congrArg (fun c => [Telescoping.MutStep.mutCall c]) hClaim,
                      .nil, congrArg (fun c => [c]) hCall, trivial⟩
                  · have h0 : (stripSliceInit role op).enable.denote a = 0 := by
                      by_contra hne0
                      have hopIn : op ∈ orig.sliceInits :=
                        hSi op (by simp [MutEvent.activeEventsOf, hen, hne0])
                      rcases hSiBool op hopIn with h0' | h1'
                      · exact hne0 h0'
                      · exact h1 h1'
                    simp [h1, h0]
              | ram _ | call _ | choice _ => cases hlink
          | choice arms =>
              cases se with
              | choice sarms =>
                  have harml : SortedMutEventArmsLink role arms sarms := hlink
                  have hArms : ∀ (as : List (ArithExpr GF' × List (MutEvent GF')))
                      (sas : List (ArithExpr GF' × List (SortedMutEvent GF'))),
                      sizeOf as ≤ m →
                      MutEvent.armsInBounds orig.numVars as = true →
                      SortedMutEventArmsLink role as sas →
                      (∀ s, ActiveEvent.call s ∈ MutEvent.activeEventsArms origA as → s ∈ orig.sends) →
                      (∀ op, ActiveEvent.sliceInit op ∈ MutEvent.activeEventsArms origA as → op ∈ orig.sliceInits) →
                      (MutEvent.activeStepsArms origA as = SortedMutEvent.activeStepsArms a sas) ∧
                      (List.Forall₂ (SortedRamOpLink role) (MutEvent.activeRamOpsArms origA as)
                        (SortedMutEvent.activeRamOpsArms a sas)) ∧
                      ((MutEvent.activeSliceInitsArms origA as).map (·.toSliceInitCall origA) =
                        ((SortedMutEvent.activeStepsArms a sas).filterMap Telescoping.MutStep.mutCall?).filterMap
                          fun c => match eraseMutCallPayload c.msg with
                            | .sliceInit w len init base => some ⟨w, c.tIn, len, init, base, c.tOut⟩
                            | .fnCall _ => none) ∧
                      (((MutEvent.activeEventsArms origA as).filterMap fun
                          | .call s => s.callClaim? origA | .ram _ | .sliceInit _ => none) =
                        ((SortedMutEvent.activeStepsArms a sas).filterMap Telescoping.MutStep.mutCall?).filterMap
                          fun c => match eraseMutCallPayload c.msg with
                            | .fnCall p => some ⟨p, c.tIn, c.tOut⟩ | .sliceInit _ _ _ _ => none) := by
                    intro as
                    induction as with
                    | nil =>
                        intro sas _ _ hlA _ _
                        cases sas with
                        | nil => simp [MutEvent.activeStepsArms, SortedMutEvent.activeStepsArms,
                            MutEvent.activeRamOpsArms, SortedMutEvent.activeRamOpsArms,
                            MutEvent.activeSliceInitsArms, MutEvent.activeEventsArms]
                        | cons _ _ => cases hlA
                    | cons arm rest ihA =>
                        intro sas hszA hbA hlA hSA hSiA
                        cases sas with
                        | nil => cases hlA
                        | cons sarm srest =>
                            rcases arm with ⟨sel, evs⟩
                            rcases sarm with ⟨ssel, sevs⟩
                            rcases hlA with ⟨hSelK, hSelEq, hEvsL, hRestL⟩
                            simp only [MutEvent.armsInBounds, Bool.and_eq_true] at hbA
                            have hselEq : sel.denote origA = ssel.denote a := by
                              rw [← hSelEq]; exact denote_liftSortedRowGF_of_usesKept hbA.1.1 hSelK
                            have hszEvs : sizeOf evs ≤ m := by
                              simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec] at hszA; omega
                            have hszRest : sizeOf rest ≤ m := by
                              simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec] at hszA; omega
                            have hSRest : ∀ s, ActiveEvent.call s ∈ MutEvent.activeEventsArms origA rest →
                                s ∈ orig.sends := fun s hs => hSA s (by
                              simp only [MutEvent.activeEventsArms]; split_ifs
                              · exact List.mem_append_right _ hs
                              · exact hs)
                            have hSiRest : ∀ op, ActiveEvent.sliceInit op ∈ MutEvent.activeEventsArms origA rest →
                                op ∈ orig.sliceInits := fun op hop => hSiA op (by
                              simp only [MutEvent.activeEventsArms]; split_ifs
                              · exact List.mem_append_right _ hop
                              · exact hop)
                            obtain ⟨hr1, hr2, hr3, hr4⟩ := ihA srest hszRest hbA.2 hRestL hSRest hSiRest
                            simp only [MutEvent.activeStepsArms, SortedMutEvent.activeStepsArms,
                              MutEvent.activeRamOpsArms, SortedMutEvent.activeRamOpsArms,
                              MutEvent.activeSliceInitsArms, MutEvent.activeEventsArms, hselEq]
                            by_cases h1 : ssel.denote a = 1
                            · have hSEvs : ∀ s, ActiveEvent.call s ∈ MutEvent.activeEvents origA evs →
                                  s ∈ orig.sends := fun s hs => hSA s (by
                                simp only [MutEvent.activeEventsArms, hselEq, h1, ↓reduceIte]
                                exact List.mem_append_left _ hs)
                              have hSiEvs : ∀ op, ActiveEvent.sliceInit op ∈ MutEvent.activeEvents origA evs →
                                  op ∈ orig.sliceInits := fun op hop => hSiA op (by
                                simp only [MutEvent.activeEventsArms, hselEq, h1, ↓reduceIte]
                                exact List.mem_append_left _ hop)
                              obtain ⟨he1, he2, he3, he4⟩ := ih.2 evs sevs hszEvs hbA.1.2 hEvsL hSEvs hSiEvs
                              simp only [h1, ↓reduceIte, List.map_append, List.filterMap_append,
                                he1, hr1, he3, hr3, he4, hr4]
                              exact ⟨trivial, Compiler.forall₂_append he2 hr2, trivial, trivial⟩
                            · simp only [h1, ↓reduceIte, List.nil_append, hr1, hr2, hr3, hr4, and_self]
                  have hszA : sizeOf arms ≤ m := by
                    simp only [MutEvent.choice.sizeOf_spec] at hsz; omega
                  simp only [MutEvent.inBounds] at hb
                  simp only [MutEvent.activeEventsOf] at hS hSi
                  simp only [MutEvent.activeStepsOf, SortedMutEvent.activeStepsOf,
                    MutEvent.activeRamOpsOf, SortedMutEvent.activeRamOpsOf,
                    MutEvent.activeSliceInitsOf, MutEvent.activeEventsOf]
                  exact hArms arms sarms hszA hb harml hS hSi
              | ram _ | call _ | sliceInit _ => cases hlink
        · intro es ses hsz hb hlink hS hSi
          cases es with
          | nil =>
              cases ses with
              | nil =>
                  simp [MutEvent.activeSteps, SortedMutEvent.activeSteps,
                    MutEvent.activeRamOps, SortedMutEvent.activeRamOps,
                    MutEvent.activeSliceInits, MutEvent.activeEvents]
              | cons _ _ => cases hlink
          | cons e rest =>
              cases ses with
              | nil => cases hlink
              | cons se srest =>
                  rcases hlink with ⟨hHd, hTl⟩
                  simp only [MutEvent.listInBounds_cons, Bool.and_eq_true] at hb
                  have hszE : sizeOf e ≤ m := by simp only [List.cons.sizeOf_spec] at hsz; omega
                  have hszR : sizeOf rest ≤ m := by simp only [List.cons.sizeOf_spec] at hsz; omega
                  obtain ⟨he1, he2, he3, he4⟩ := ih.1 e se hszE hb.1 hHd
                    (fun s hs => hS s (by rw [MutEvent.activeEvents_cons]; exact List.mem_append_left _ hs))
                    (fun op hop => hSi op (by rw [MutEvent.activeEvents_cons]; exact List.mem_append_left _ hop))
                  obtain ⟨hr1, hr2, hr3, hr4⟩ := ih.2 rest srest hszR hb.2 hTl
                    (fun s hs => hS s (by rw [MutEvent.activeEvents_cons]; exact List.mem_append_right _ hs))
                    (fun op hop => hSi op (by rw [MutEvent.activeEvents_cons]; exact List.mem_append_right _ hop))
                  simp only [MutEvent.activeSteps_cons, SortedMutEvent.activeSteps,
                    MutEvent.activeRamOps_cons, SortedMutEvent.activeRamOps,
                    MutEvent.activeSliceInits_cons, MutEvent.activeEvents_cons,
                    List.map_append, List.filterMap_append, he1, hr1, he3, hr3, he4, hr4]
                  exact ⟨trivial, Compiler.forall₂_append he2 hr2, trivial, trivial⟩
  intro es ses hb hl hS hSi
  exact (main (sizeOf es)).2 es ses le_rfl hb hl hS hSi

private theorem tree_wellFormed_claims_perm {Msg F : Type}
    {rows : List (Telescoping.ActiveMutRow Msg F)}
    (u : Telescoping.MutTree rows) (hwfU : u.WellFormed) :
    (u.indices.map fun i => (rows[i]).claim).Perm
      ((rows[u.rootIdx]).claim :: u.indices.flatMap fun i => (rows[i]).mutCalls) := by
  match u with
  | .node idx children =>
      rw [Telescoping.MutTree.wellFormed_node] at hwfU
      rcases hwfU with ⟨hcalls, hchWf⟩
      simp only [Telescoping.MutTree.indices_node, Telescoping.MutTree.rootIdx,
        List.map_cons, List.flatMap_cons]
      apply List.Perm.cons
      have hKids : ∀ (cs : List (Telescoping.MutTree rows)),
          (∀ c ∈ cs, (c.indices.map fun i => (rows[i]).claim).Perm
            ((rows[c.rootIdx]).claim :: c.indices.flatMap fun i => (rows[i]).mutCalls)) →
          ((cs.flatMap Telescoping.MutTree.indices).map fun i => (rows[i]).claim).Perm
            (cs.map (fun c => (rows[c.rootIdx]).claim) ++
              (cs.flatMap Telescoping.MutTree.indices).flatMap fun i => (rows[i]).mutCalls) := by
        intro cs hcs
        induction cs with
        | nil => simp
        | cons c rest ih =>
            have hc := hcs c List.mem_cons_self
            have hr := ih (fun d hd => hcs d (List.mem_cons_of_mem _ hd))
            simp only [List.flatMap_cons, List.map_append, List.map_cons, List.cons_append,
              List.flatMap_append]
            have h1 := hc.append hr
            simp only [List.cons_append] at h1
            refine h1.trans (List.Perm.cons _ ?_)
            rw [← List.append_assoc, ← List.append_assoc]
            exact List.perm_append_comm.append_right _
      have hK := hKids children (fun c hc => tree_wellFormed_claims_perm c (hchWf c hc))
      rw [hcalls] at hK
      simpa only [List.flatMap_assoc] using hK
termination_by u

private theorem annotateSortedToOffline_alloc_prev_old
    {events : List (SortedRamEvent GF')} {e : OfflineRam.RamEvent GF'}
    (he : e ∈ annotateSortedToOffline events) (hk : e.kind = .alloc) :
    e.prevTs = 0 ∧ e.oldVal = [] := by
  have hAux : ∀ (stM : Nat × GF' → Option (Nat × List GF')) (es : List (SortedRamEvent GF')),
      ∀ x ∈ annotateSortedToOfflineAux stM es, x.kind = .alloc → x.prevTs = 0 ∧ x.oldVal = [] := by
    intro stM es
    induction es generalizing stM with
    | nil => intro _ h; cases h
    | cons s0 srest ihS =>
        intro x hx hxAl
        cases hsk : s0.kind <;> simp only [annotateSortedToOfflineAux, hsk, List.mem_cons] at hx
        · rcases hx with rfl | hx'
          · exact ⟨rfl, rfl⟩
          · exact ihS _ x hx' hxAl
        · rcases hx with rfl | hx'
          · cases hxAl
          · exact ihS _ x hx' hxAl
        · rcases hx with rfl | hx'
          · cases hxAl
          · exact ihS _ x hx' hxAl
  exact hAux (fun _ => none) events e he hk

/-- Lift one active mutable `SortedMutChip` row to a valid Spice `Row GF'` of the linked
compiled `orig : MutChip GF'` using the `<MEM_TRACE:w>` synthesized witness `offEvs`. -/
private theorem lift_one_sorted_row
    {program : MutProgram GF'} {origSys : MutSystem GF'}
    (hOrigCompiled : compile program = .ok origSys)
    {sortedSys : SortedMutSystem GF'}
    {callableId : String → Nat} {fixedMaps : List FixedMapMeta}
    {rootClaim : Telescoping.CallClaim (MutCallPayload GF') GF'}
    (hdisc : SortedMutCallableDiscipline callableId sortedSys fixedMaps rootClaim)
    {rom : MutWireROM GF'}
    {orig : MutChip GF'} {sorted : SortedMutChip GF'}
    (hMemOrig : orig ∈ origSys.chips) (hMemSorted : sorted ∈ sortedSys.chips)
    (hSp : SortedMutChipCompiledSpec sorted)
    (role : Var → SortedVarRole GF') (hCL : SortedChipLinkWithRole role orig sorted)
    {a : Var → GF'}
    (hmut : sorted.isMutable = true) (hcon : Satisfies sorted.constraints a)
    (hrcValid : ∀ rc ∈ sorted.rangeChecks, rc.Valid a)
    (hRomMem : ∀ m ∈ sorted.memory, m.Valid rom a)
    (hPureValid : ∀ s ∈ sorted.sends, s.enable.denote a = 1 → s.timing = none →
      PureDerives origSys rom (s.message a))
    {events : List (SortedRamEvent GF')}
    (hOffRd : ∀ e ∈ annotateSortedToOffline events, e.kind = .read → e.newVal = e.oldVal)
    (hOffOldLen : ∀ e ∈ annotateSortedToOffline events, e.kind ≠ .alloc → e.oldVal.length = e.width)
    (hTsRng : ∀ e ∈ annotateSortedToOffline events, OfflineRam.TsRangeBound GF' 32 e)
    (hActiveSopWit : ∀ sop ∈ sorted.ramOps, sop.enable.denote a = 1 →
      ∃ e ∈ annotateSortedToOffline events,
        spiceWitnessForTs (annotateSortedToOffline events) (sop.curTs.denote a) = some e ∧
        e.width = sop.width ∧ e.addr = sop.address.denote a ∧
        (e.curTs : GF') = sop.curTs.denote a ∧
        e.kind = sop.kind.toOffline ∧
        e.newVal = (sop.value.map (ArithExpr.denote a)).words) :
    let wit := spiceWitnessForTs (annotateSortedToOffline events)
    let row := liftSortedRowGF orig role a wit
    let activeRow := sorted.toActiveMutRowAssign a
    let ramOps := (SortedMutEvent.activeRamOps a sorted.events).map (·.eval a)
    orig.isMutable = true ∧
    orig.ValidRow rom row ∧
    (∀ msg ∈ orig.premises row, msg.timing = none → PureDerives origSys rom msg) ∧
    orig.toActiveMutRow row = activeRow ∧
    orig.activeSliceInitCalls row =
      ((mapRowMsg eraseMutCallPayload activeRow).mutCalls).filterMap
        (fun c => match c.msg with
          | .sliceInit w len init base => some ⟨w, c.tIn, len, init, base, c.tOut⟩
          | .fnCall _ => none) ∧
    orig.activeFnMutCalls row =
      ((mapRowMsg eraseMutCallPayload activeRow).mutCalls).filterMap
        (fun c => match c.msg with
          | .fnCall p => some ⟨p, c.tIn, c.tOut⟩
          | .sliceInit _ _ _ _ => none) ∧
    (orig.activeRamOps row).map (fun op => (op.eval row.assignment).toFieldTuple) =
      ramOps.map fun sop =>
        match wit sop.curTs with
        | some e => offlineEventToFieldTuple e
        | none => (sop.width, sop.address, sop.kind.toOffline, 0, sop.curTs, [], sop.value.words) := by
  dsimp only
  let wit := spiceWitnessForTs (annotateSortedToOffline events)
  let row := liftSortedRowGF orig role a wit
  have hOrigWf : orig.wellFormed = true := (compile_wellFormed hOrigCompiled hMemOrig).1
  have hOrigMut : orig.isMutable = true := hCL.mutEq.trans hmut
  have hWfParts :
      (orig.inputs.flatMap MutWireValue.words).all (· < orig.numVars) = true ∧
      orig.output.words.all (ArithExpr.inBounds orig.numVars) = true ∧
      orig.constraints.all (ArithExpr.inBounds orig.numVars) = true ∧
      orig.sends.all (MutSend.inBounds orig.numVars) = true ∧
      orig.memory.all (MutMemoryLookup.inBounds orig.numVars) = true ∧
      orig.ramOps.all (RamOp.inBounds orig.numVars) = true ∧
      orig.tsChecks.all (TsRangeCheck.inBounds orig.numVars) = true ∧
      orig.rangeChecks.all (Range48Check.inBounds orig.numVars) = true ∧
      orig.sliceInits.all (SliceInitOp.inBounds orig.numVars) = true ∧
      MutEvent.listInBounds orig.numVars orig.events = true := by
    have hw := hOrigWf
    simp only [MutChip.wellFormed, Bool.and_eq_true] at hw
    exact ⟨hw.1.1.1.1.1.1.1.1.1.1, hw.1.1.1.1.1.1.1.1.1.2, hw.1.1.1.1.1.1.1.2,
      hw.1.1.1.1.1.1.2, hw.1.1.1.1.1.2, hw.1.1.1.1.2, hw.1.1.1.2, hw.1.1.2, hw.1.2, hw.2⟩
  have hTsCheckOk : ∀ chk ∈ orig.tsChecks,
      chk.Valid row.assignment ∧
      (∀ l0 l1 l2 : Var, chk.limbs = [l0, l1, l2] →
        (ArithExpr.mul chk.enable (Compiler.tsDiffPoly chk.curTs chk.prevTs l0 l1 l2)).denote
          row.assignment = 0) := by
    intro chk hchk
    have hbChk : chk.inBounds orig.numVars = true :=
      (List.all_eq_true.mp hWfParts.2.2.2.2.2.2.1) chk hchk
    simp only [TsRangeCheck.inBounds, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq] at hbChk
    obtain ⟨henK, hcurK, vPrev, l0, l1, l2, hprevEq, hlimbsEq, hrPrev, hr0, hr1, hr2,
      sop, hsopMem, hsopNe, hsopEn, hsopCur⟩ := hCL.tsChecksLink chk hchk
    have hvPrevLt : vPrev < orig.numVars := by
      rw [hprevEq] at hbChk
      simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using hbChk.1.1.2
    have hl0Lt : l0 < orig.numVars := hbChk.1.2 l0 (by simp [hlimbsEq])
    have hl1Lt : l1 < orig.numVars := hbChk.1.2 l1 (by simp [hlimbsEq])
    have hl2Lt : l2 < orig.numVars := hbChk.1.2 l2 (by simp [hlimbsEq])
    have henEq : chk.enable.denote row.assignment = sop.enable.denote a := by
      rw [hsopEn]; exact denote_liftSortedRowGF_of_usesKept hbChk.2 henK
    have hcurEq : chk.curTs.denote row.assignment = sop.curTs.denote a := by
      rw [hsopCur]; exact denote_liftSortedRowGF_of_usesKept hbChk.1.1.1 hcurK
    have hEn01 : sop.enable.denote a = 0 ∨ sop.enable.denote a = 1 :=
      (hSp.enablesBool a hcon).2.2.1 sop hsopMem
    have hValidChk : chk.Valid row.assignment := by
      intro hen1
      rw [henEq] at hen1
      obtain ⟨e, heMem, hwitEq, _, _, heCur, heKind, _⟩ := hActiveSopWit sop hsopMem hen1
      have heNeAlloc : e.kind ≠ .alloc := by
        rw [heKind]; intro h; exact hsopNe ((RamOpKind.toOffline_eq_alloc sop.kind).mp h)
      obtain ⟨d, hd32, hdiff⟩ := hTsRng e heMem heNeAlloc
      have hdEq : ((e.curTs : GF') - e.prevTs - 1).val = d := by
        have hsub : (e.curTs : GF') - e.prevTs - 1 = (d : GF') := by
          push_cast at hdiff; linear_combination hdiff
        rw [hsub]
        exact ZMod.val_natCast_of_lt (by unfold Aiur.Library.U32.Goldilocks.modulus; omega)
      have hprevVal : chk.prevTs.denote row.assignment = e.prevTs := by
        rw [hprevEq]
        simp [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, row, wit,
          liftSortedRowGF_assignment_lt hvPrevLt, liftSortedAssignGF, hrPrev,
          ← hsopEn, ← hsopCur, hen1, hwitEq]
      have hl0Val : row.assignment l0 = ((d % 65536 : Nat) : GF') := by
        simp [row, wit, liftSortedRowGF_assignment_lt hl0Lt, liftSortedAssignGF, hr0,
          ← hsopEn, ← hsopCur, hen1, hwitEq, hdEq]
      have hl1Val : row.assignment l1 = (((d / 65536) % 65536 : Nat) : GF') := by
        simp [row, wit, liftSortedRowGF_assignment_lt hl1Lt, liftSortedAssignGF, hr1,
          ← hsopEn, ← hsopCur, hen1, hwitEq, hdEq]
      have hl2Val : row.assignment l2 = (0 : GF') := by
        simp [row, wit, liftSortedRowGF_assignment_lt hl2Lt, liftSortedAssignGF, hr2]
      rw [hlimbsEq]
      refine ⟨?_, ?_⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨d % 65536, by omega, hl0Val⟩
        · exact ⟨(d / 65536) % 65536, by omega, hl1Val⟩
        · exact ⟨0, by omega, by simpa using hl2Val⟩
      · dsimp only
        rw [hcurEq, ← heCur, hprevVal, hl0Val, hl1Val, hl2Val]
        have hdNat : d = d % 65536 + 65536 * ((d / 65536) % 65536) := by omega
        have hdCast : (d : GF') = ((d % 65536 : Nat) : GF') +
            ((2 ^ 16 : Nat) : GF') * (((d / 65536) % 65536 : Nat) : GF') := by
          have hc := congrArg (fun k : Nat => (k : GF')) hdNat
          push_cast at hc ⊢
          linear_combination hc
        push_cast at hdiff hdCast ⊢
        linear_combination hdiff + hdCast
    refine ⟨hValidChk, fun l0' l1' l2' hlEq => ?_⟩
    rw [hlimbsEq] at hlEq
    simp only [List.cons.injEq, and_true] at hlEq
    rcases hlEq with ⟨rfl, rfl, rfl⟩
    change chk.enable.denote row.assignment *
      (Compiler.tsDiffPoly chk.curTs chk.prevTs l0 l1 l2).denote row.assignment = 0
    rcases hEn01 with h0 | h1
    · rw [henEq, h0, zero_mul]
    · have hv := (hValidChk (henEq.trans h1)).2
      rw [hlimbsEq] at hv
      dsimp only at hv
      rw [henEq, h1, one_mul]
      change (chk.curTs.denote row.assignment - chk.prevTs.denote row.assignment - 1) -
        ((row.assignment l0 + ((2 ^ 16 : Nat) : GF') * row.assignment l1) +
          ((2 ^ 32 : Nat) : GF') * row.assignment l2) = 0
      push_cast at hv ⊢
      linear_combination hv
  have hRowValid : orig.ValidRow rom row := by
    refine ⟨hOrigWf, liftSortedRowGF_length orig role a wit, ?_, ?_, ?_, ?_⟩
    · intro c hc
      rcases hCL.constraintsLink c hc with ⟨hcK, hcS⟩ | ⟨chk, hchk, l0, l1, l2, hlEq, rfl⟩
      · have hbC : c.inBounds orig.numVars = true := (List.all_eq_true.mp hWfParts.2.2.1) c hc
        exact (denote_liftSortedRowGF_of_usesKept (orig := orig) (role := role) (a := a)
          (wit := wit) hbC hcK).trans (hcon _ hcS)
      · exact (hTsCheckOk chk hchk).2 l0 l1 l2 hlEq
    · intro m hm hen1
      have hbM : m.inBounds orig.numVars = true :=
        (List.all_eq_true.mp hWfParts.2.2.2.2.1) m hm
      simp only [MutMemoryLookup.inBounds, Bool.and_eq_true, List.all_eq_true] at hbM
      obtain ⟨haddrK, henK, hvalK⟩ := hCL.memKept m hm
      have hmS : stripMemory role m ∈ sorted.memory := by
        rw [← hCL.memEq]; exact List.mem_map.mpr ⟨m, hm, rfl⟩
      have henEq : m.enable.denote row.assignment = (stripMemory role m).enable.denote a :=
        denote_liftSortedRowGF_of_usesKept hbM.1.2 henK
      have haddrEq : m.address.denote row.assignment = (stripMemory role m).address.denote a :=
        denote_liftSortedRowGF_of_usesKept hbM.1.1 haddrK
      have hvalEq : m.value.map (ArithExpr.denote row.assignment) =
          (stripMemory role m).value.map (ArithExpr.denote a) := by
        cases hv : m.value with | mk ty ws =>
          simp only [stripMemory, stripWireExpr, hv, MutWireValue.map, List.map_map,
            MutWireValue.mk.injEq, true_and]
          apply List.map_congr_left
          intro e he
          exact denote_liftSortedRowGF_of_usesKept (hbM.2 e (by simp [hv, he]))
            (hvalK e (by simp [hv, he]))
      rw [haddrEq, hvalEq]
      exact hRomMem (stripMemory role m) hmS (henEq.symm.trans hen1)
    · intro chk hchk; exact (hTsCheckOk chk hchk).1
    · intro rc hrc henNe
      have hbRc : rc.inBounds orig.numVars = true :=
        (List.all_eq_true.mp hWfParts.2.2.2.2.2.2.2.1) rc hrc
      simp only [Range48Check.inBounds, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq] at hbRc
      obtain ⟨hvalK, henK, hlimbsK⟩ := hCL.rcKept rc hrc
      have hrcS : stripRangeCheck role rc ∈ sorted.rangeChecks := by
        rw [← hCL.rcEq]; exact List.mem_map.mpr ⟨rc, hrc, rfl⟩
      have henEq : rc.enable.denote row.assignment = (stripRangeCheck role rc).enable.denote a :=
        denote_liftSortedRowGF_of_usesKept hbRc.2 henK
      have hvalEq : rc.value.denote row.assignment = (stripRangeCheck role rc).value.denote a :=
        denote_liftSortedRowGF_of_usesKept hbRc.1.1 hvalK
      have hlimbVal : ∀ v ∈ rc.limbs, row.assignment v = a (keptCol role v) := by
        intro v hv
        obtain ⟨p, hp⟩ := hlimbsK v hv
        simp [row, liftSortedRowGF_assignment_lt (hbRc.1.2 v hv), liftSortedAssignGF, keptCol, hp]
      obtain ⟨hBndS, hEqS⟩ := hrcValid (stripRangeCheck role rc) hrcS (henEq.symm ▸ henNe)
      refine ⟨?_, ?_⟩
      · intro v hv
        rw [hlimbVal v hv]
        exact hBndS (keptCol role v) (List.mem_map.mpr ⟨v, hv, rfl⟩)
      · rcases hl : rc.limbs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | rest⟩⟩⟩
        · simp only [stripRangeCheck, hl, List.map_nil] at hEqS
        · simp only [stripRangeCheck, hl, List.map_cons, List.map_nil] at hEqS
        · simp only [stripRangeCheck, hl, List.map_cons, List.map_nil] at hEqS
        · simp only [stripRangeCheck, hl, List.map_cons, List.map_nil] at hEqS
          dsimp only
          rw [hvalEq, hlimbVal v0 (by simp [hl]), hlimbVal v1 (by simp [hl]),
            hlimbVal v2 (by simp [hl])]
          exact hEqS
        · simp only [stripRangeCheck, hl, List.map_cons] at hEqS
  have hPureLift : ∀ msg ∈ orig.premises row, msg.timing = none → PureDerives origSys rom msg := by
    intro msg hmsg htimNone
    unfold MutChip.premises at hmsg
    obtain ⟨s, hs, hsome⟩ := List.mem_filterMap.mp hmsg
    split_ifs at hsome with hen1
    simp only [Option.some.injEq] at hsome
    subst hsome
    have hbS : s.inBounds orig.numVars = true := (List.all_eq_true.mp hWfParts.2.2.2.1) s hs
    have hSK := hCL.sendsKept s hs
    have henB : s.enable.inBounds orig.numVars = true := by
      simp only [MutSend.inBounds, Bool.and_eq_true] at hbS; exact hbS.1.1.2
    have henEq : s.enable.denote row.assignment = (stripSend role s).enable.denote a :=
      denote_liftSortedRowGF_of_usesKept henB hSK.1
    have hsInSorted : stripSend role s ∈ sorted.sends := by
      rw [← hCL.sendsEq]; exact List.mem_map.mpr ⟨s, hs, rfl⟩
    have htimS : (stripSend role s).timing = none := by
      cases ht : s.timing with
      | none => simp [stripSend, ht]
      | some _ => simp [MutSend.message, ht] at htimNone
    have hmsgEq : s.message row.assignment = (stripSend role s).message a := by
      simp only [MutSend.inBounds, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hbS
      rcases hSK with ⟨_, hargsK, hresK, _⟩
      unfold MutSend.message stripSend
      congr 1
      · rw [List.map_map]
        apply List.map_congr_left
        intro w hw
        cases w with | mk ty ws =>
          simp only [Function.comp_apply, stripWireExpr, MutWireValue.map, List.map_map,
            MutWireValue.mk.injEq, true_and]
          apply List.map_congr_left
          intro e he
          exact denote_liftSortedRowGF_of_usesKept
            (hbS.1.2 e (List.mem_flatMap.mpr ⟨⟨ty, ws⟩, hw, he⟩)) (hargsK ⟨ty, ws⟩ hw e he)
      · cases hres : s.result with | mk ty ws =>
          simp only [stripWireVar, MutWireValue.map, List.map_map, MutWireValue.mk.injEq, true_and]
          apply List.map_congr_left
          intro v hv
          obtain ⟨p, hp⟩ := hresK v (by simp [hres, hv])
          simp [row, liftSortedRowGF_assignment_lt (hbS.1.1.1 v (by simp [hres, hv])),
            liftSortedAssignGF, keptCol, hp]
      · cases ht : s.timing with
        | none => rfl
        | some _ => simp [MutSend.message, ht] at htimNone
    rw [hmsgEq]
    exact hPureValid (stripSend role s) hsInSorted (henEq.symm.trans hen1) htimS
  have hNameNotSiOrig : ∀ s ∈ orig.sends, s.timing.isSome = true →
      ∀ w, s.channel ≠ sliceInitChannel w := by
    intro s hs htim w
    have hsS : stripSend role s ∈ sorted.sends := by
      rw [← hCL.sendsEq]; exact List.mem_map.mpr ⟨s, hs, rfl⟩
    have htimS : (stripSend role s).timing.isSome = true := by
      cases ht : s.timing <;> simp [stripSend, ht] at htim ⊢
    obtain ⟨m, hm, hmMut, hmName, _, _⟩ := hdisc.mutSendTarget sorted hMemSorted _ hsS htimS
    have hchS : (stripSend role s).channel = s.channel := rfl
    rw [← hchS, ← hmName]
    exact hdisc.mutNameNotSliceInit m hm hmMut w
  have hSiWidthOrig : ∀ op ∈ orig.sliceInits, op.init.words.length = op.width := by
    intro op hop
    have hopS : stripSliceInit role op ∈ sorted.sliceInits := by
      rw [← hCL.siEq]; exact List.mem_map.mpr ⟨op, hop, rfl⟩
    simpa [stripSliceInit, stripWireExpr, MutWireValue.map] using hSp.sliceInitSpec _ hopS
  have hSiBoolOrig : ∀ op ∈ orig.sliceInits,
      (stripExpr role op.enable).denote a = 0 ∨ (stripExpr role op.enable).denote a = 1 := by
    intro op hop
    have hopS : stripSliceInit role op ∈ sorted.sliceInits := by
      rw [← hCL.siEq]; exact List.mem_map.mpr ⟨op, hop, rfl⟩
    exact (hSp.enablesBool a hcon).2.2.2.2 _ hopS
  obtain ⟨hStepsEq, hRamOpsLink, hSiCallsEq, hFnCallsEq⟩ :=
    lift_events_correspondence hNameNotSiOrig hSiWidthOrig hSiBoolOrig
      orig.events sorted.events hWfParts.2.2.2.2.2.2.2.2.2 hCL.eventsLink
      (hCL.eventsSendsSub row.assignment) (hCL.eventsSiSub row.assignment)
  have hClaimEq : (orig.toActiveMutRow row).claim = (sorted.toActiveMutRowAssign a).claim := by
    unfold MutChip.toActiveMutRow MutChip.toActiveMutRowAssign SortedMutChip.toActiveMutRowAssign
    dsimp only
    have hInEq : orig.inputs.map (MutWireValue.map row.assignment) =
        sorted.inputs.map (MutWireValue.map a) := by
      rw [← hCL.inputsEq, List.map_map]
      apply List.map_congr_left
      intro w hw
      cases w with | mk ty ws =>
        simp only [Function.comp_apply, stripWireVar, MutWireValue.map, List.map_map,
          MutWireValue.mk.injEq, true_and]
        apply List.map_congr_left
        intro v hv
        have hvLt : v < orig.numVars :=
          of_decide_eq_true ((List.all_eq_true.mp hWfParts.1) v
            (List.mem_flatMap.mpr ⟨⟨ty, ws⟩, hw, hv⟩))
        obtain ⟨p, hp⟩ := hCL.inputsKept ⟨ty, ws⟩ hw v hv
        simp [row, liftSortedRowGF_assignment_lt hvLt, liftSortedAssignGF, keptCol, hp]
    have hOutEq : orig.output.map (ArithExpr.denote row.assignment) =
        sorted.output.map (ArithExpr.denote a) := by
      rw [← hCL.outputEq]
      cases ho : orig.output with | mk ty ws =>
        simp only [stripWireExpr, MutWireValue.map, List.map_map, MutWireValue.mk.injEq, true_and]
        apply List.map_congr_left
        intro e he
        exact denote_liftSortedRowGF_of_usesKept
          ((List.all_eq_true.mp hWfParts.2.1) e (by simp [ho, he]))
          (hCL.outputKept e (by simp [ho, he]))
    have hTimOrig : ∃ v e, orig.tIn = some v ∧ orig.tOut = some e ∧
        v < orig.numVars ∧ e.inBounds orig.numVars = true := by
      have hw := hOrigWf
      simp only [MutChip.wellFormed, hOrigMut, Bool.and_eq_true] at hw
      have hm := hw.1.1.1.1.1.1.1.1.2
      cases htI : orig.tIn with
      | none => simp [htI] at hm
      | some v =>
          cases htO : orig.tOut with
          | none => simp [htI, htO] at hm
          | some e =>
              simp only [htI, htO, Bool.and_eq_true, decide_eq_true_eq] at hm
              exact ⟨v, e, rfl, rfl, hm.1, hm.2⟩
    obtain ⟨vI, eO, hvI, heO, hvILt, heOB⟩ := hTimOrig
    obtain ⟨pI, seO, hpI, hseO⟩ := sortedMut_chip_wellFormed_timing hSp.wellFormed hmut
    have htInMatch := hCL.tInMatch
    have htOutMatch := hCL.tOutMatch
    simp only [hvI, hpI] at htInMatch
    simp only [heO, hseO] at htOutMatch
    have hTInEq : row.assignment vI = a pI := by
      simp [row, liftSortedRowGF_assignment_lt hvILt, liftSortedAssignGF, htInMatch]
    have hTOutEq : eO.denote row.assignment = seO.denote a := by
      rw [← htOutMatch.2]; exact denote_liftSortedRowGF_of_usesKept heOB htOutMatch.1
    simp only [hCL.nameEq, hInEq, hOutEq, hvI, heO, hpI, hseO, hTInEq, hTOutEq]
  have hActRowEq : orig.toActiveMutRow row = sorted.toActiveMutRowAssign a := by
    cases hL : orig.toActiveMutRow row with | mk cl stp =>
    cases hR : sorted.toActiveMutRowAssign a with | mk cl' stp' =>
    have hcl : cl = cl' := by simpa [hL, hR] using hClaimEq
    have hst : stp = stp' := by
      have h1 : (orig.toActiveMutRow row).steps = (sorted.toActiveMutRowAssign a).steps := hStepsEq
      simpa [hL, hR] using h1
    subst hcl; subst hst; rfl
  have hSiCallsBus : orig.activeSliceInitCalls row =
      ((mapRowMsg eraseMutCallPayload (sorted.toActiveMutRowAssign a)).mutCalls).filterMap
        (fun c => match c.msg with
          | .sliceInit w len init base => some ⟨w, c.tIn, len, init, base, c.tOut⟩
          | .fnCall _ => none) := by
    rw [mapRowMsg_mutCalls, List.filterMap_map]
    simpa only [MutChip.activeSliceInitCalls, MutChip.activeSliceInits,
      SortedMutChip.toActiveMutRowAssign, Telescoping.ActiveMutRow.mutCalls,
      Function.comp_def, mapClaimMsg] using hSiCallsEq
  have hFnCallsBus : orig.activeFnMutCalls row =
      ((mapRowMsg eraseMutCallPayload (sorted.toActiveMutRowAssign a)).mutCalls).filterMap
        (fun c => match c.msg with
          | .fnCall p => some ⟨p, c.tIn, c.tOut⟩
          | .sliceInit _ _ _ _ => none) := by
    rw [mapRowMsg_mutCalls, List.filterMap_map]
    unfold MutChip.activeFnMutCalls SortedMutChip.toActiveMutRowAssign Telescoping.ActiveMutRow.mutCalls
    dsimp only [Function.comp_def, mapClaimMsg]
    refine (List.filterMap_congr fun x _ => by cases x <;> rfl).trans
      (hFnCallsEq.trans (List.filterMap_congr fun c _ => by
        cases eraseMutCallPayload c.msg <;> rfl))
  have hRamOpsMatch :
      (orig.activeRamOps row).map (fun op => (op.eval row.assignment).toFieldTuple) =
      ((SortedMutEvent.activeRamOps a sorted.events).map (·.eval a)).map fun sop =>
        match wit sop.curTs with
        | some e => offlineEventToFieldTuple e
        | none => (sop.width, sop.address, sop.kind.toOffline, 0, sop.curTs, [], sop.value.words) := by
    rw [List.map_map]
    have hSubMem : ∀ op ∈ orig.activeRamOps row, op ∈ orig.ramOps := by
      intro op hop
      have hEq := (compile_mutable_validTiming hOrigCompiled hMemOrig hOrigMut hRowValid.2.2.1).2.2.2.1
      change op ∈ MutEvent.activeRamOps row.assignment orig.events at hop
      rw [hEq] at hop; exact (List.mem_filter.mp hop).1
    have hSubSop : ∀ sop ∈ SortedMutEvent.activeRamOps a sorted.events,
        sop ∈ sorted.ramOps ∧ sop.enable.denote a = 1 := by
      intro sop hsop
      rw [(hSp.mutTiming hmut a hcon).2.2.1] at hsop
      have h := List.mem_filter.mp hsop
      exact ⟨h.1, of_decide_eq_true h.2⟩
    have hAux : ∀ (ops : List (RamOp GF')) (sops : List (SortedRamOp GF')),
        List.Forall₂ (SortedRamOpLink role) ops sops →
        (∀ op ∈ ops, op ∈ orig.ramOps) →
        (∀ sop ∈ sops, sop ∈ sorted.ramOps ∧ sop.enable.denote a = 1) →
        ops.map (fun op => (op.eval row.assignment).toFieldTuple) =
        sops.map ((fun sop : SortedRamOpEval GF' =>
          match wit sop.curTs with
          | some e => offlineEventToFieldTuple e
          | none => (sop.width, sop.address, sop.kind.toOffline, 0, sop.curTs, [], sop.value.words)) ∘
          fun sop => sop.eval a) := by
      intro ops sops hfl hops hsops
      induction hfl with
      | nil => rfl
      | @cons op sop orest srest hOpL _ ih =>
          simp only [List.map_cons, List.cons.injEq]
          refine ⟨?_, ih (fun x hx => hops x (List.mem_cons_of_mem _ hx))
            (fun x hx => hsops x (List.mem_cons_of_mem _ hx))⟩
          have hopIn := hops op List.mem_cons_self
          obtain ⟨hsopIn, hsopEn1⟩ := hsops sop List.mem_cons_self
          have hbOp : op.inBounds orig.numVars = true :=
            (List.all_eq_true.mp hWfParts.2.2.2.2.2.1) op hopIn
          simp only [RamOp.inBounds, Bool.and_eq_true, List.all_eq_true] at hbOp
          obtain ⟨e, heMem, hwitEq, heW, heAddr, heCur, heKind, heNew⟩ :=
            hActiveSopWit sop hsopIn hsopEn1
          have hAddrEq : op.address.denote row.assignment = e.addr := by
            rw [heAddr, ← hOpL.addrEq]
            exact denote_liftSortedRowGF_of_usesKept hbOp.1.1.1.1.1 hOpL.addrKept
          have hCurEq : op.curTs.denote row.assignment = (e.curTs : GF') := by
            rw [heCur, ← hOpL.curTsEq]
            exact denote_liftSortedRowGF_of_usesKept hbOp.1.1.1.2 hOpL.curTsKept
          have hNewEq : (op.newValue.map (ArithExpr.denote row.assignment)).words = e.newVal := by
            rw [heNew]
            change op.newValue.words.map (ArithExpr.denote row.assignment) =
              sop.value.words.map (ArithExpr.denote a)
            rw [← hOpL.valEq, List.map_map]
            apply List.map_congr_left
            intro ex hex
            exact denote_liftSortedRowGF_of_usesKept (hbOp.1.2 ex hex) (hOpL.valKept ex hex)
          simp only [Function.comp_apply, SortedRamOp.eval, wit, hwitEq, RamOpEval.toFieldTuple,
            RamOp.eval, offlineEventToFieldTuple, Prod.mk.injEq]
          refine ⟨hOpL.widthEq.trans heW.symm, hAddrEq,
            by rw [hOpL.kindEq, heKind], ?_, hCurEq, ?_, hNewEq⟩
          · cases hk : op.kind with
            | alloc =>
                have hprev0 := (hOpL.allocSpec hk).1
                have heAl : e.kind = .alloc := by rw [heKind, ← hOpL.kindEq, hk]; rfl
                rw [hprev0, (annotateSortedToOffline_alloc_prev_old heMem heAl).1]; rfl
            | read =>
                obtain ⟨⟨vPrev, hvPrev, hrPrev⟩, _⟩ := hOpL.readSpec hk
                have hvLt : vPrev < orig.numVars := by
                  rw [hvPrev] at hbOp
                  simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using hbOp.1.1.1.1.2
                rw [hvPrev]
                simp [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, row, wit,
                  liftSortedRowGF_assignment_lt hvLt, liftSortedAssignGF, hrPrev, hsopEn1, hwitEq]
            | write =>
                obtain ⟨⟨vPrev, hvPrev, hrPrev⟩, _, _⟩ := hOpL.writeSpec hk
                have hvLt : vPrev < orig.numVars := by
                  rw [hvPrev] at hbOp
                  simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using hbOp.1.1.1.1.2
                rw [hvPrev]
                simp [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, row, wit,
                  liftSortedRowGF_assignment_lt hvLt, liftSortedAssignGF, hrPrev, hsopEn1, hwitEq]
          · cases hk : op.kind with
            | alloc =>
                have holdNil := (hOpL.allocSpec hk).2
                have heAl : e.kind = .alloc := by rw [heKind, ← hOpL.kindEq, hk]; rfl
                change op.oldValue.words.map (ArithExpr.denote row.assignment) = e.oldVal
                rw [holdNil, (annotateSortedToOffline_alloc_prev_old heMem heAl).2]; rfl
            | read =>
                obtain ⟨_, holdEqNew⟩ := hOpL.readSpec hk
                have heRd : e.kind = .read := by rw [heKind, ← hOpL.kindEq, hk]; rfl
                change op.oldValue.words.map (ArithExpr.denote row.assignment) = e.oldVal
                rw [holdEqNew, ← hOffRd e heMem heRd]
                exact hNewEq
            | write =>
                obtain ⟨_, holdLen, holdVars⟩ := hOpL.writeSpec hk
                have heWr : e.kind = .write := by rw [heKind, ← hOpL.kindEq, hk]; rfl
                have heOldL : e.oldVal.length = e.width := hOffOldLen e heMem (by rw [heWr]; decide)
                change op.oldValue.words.map (ArithExpr.denote row.assignment) = e.oldVal
                apply List.ext_getElem (by rw [List.length_map, holdLen, hOpL.widthEq, ← heW, heOldL])
                intro j hj1 hj2
                have hjOp : j < op.oldValue.words.length := by simpa using hj1
                obtain ⟨vj, hvjEq, hrj⟩ := holdVars j hjOp
                have hvjLt : vj < orig.numVars := by
                  have hmemEx : op.oldValue.words[j]'hjOp ∈ op.oldValue.words := List.getElem_mem hjOp
                  have hbEx := hbOp.1.1.2 _ hmemEx
                  rw [hvjEq] at hbEx
                  simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using hbEx
                rw [List.getElem_map, hvjEq]
                simp only [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, row, wit,
                  liftSortedRowGF_assignment_lt hvjLt, liftSortedAssignGF, hrj, hsopEn1, hwitEq,
                  ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2,
                  Option.getD_some]
    exact hAux (orig.activeRamOps row) (SortedMutEvent.activeRamOps a sorted.events)
      hRamOpsLink hSubMem hSubSop
  exact ⟨hOrigMut, hRowValid, hPureLift, hActRowEq, hSiCallsBus, hFnCallsBus, hRamOpsMatch⟩

/-- **Headline End-to-End Goldilocks Soundness for Offloaded `<MEM_TRACE:w>`
(`sorted_mutable_circuit_sound_goldilocks`):**
Given a compiled program `compile program = .ok origSys`, an offloaded 1-lookup
`sortedSys : SortedMutSystem GF` linked via `SortedSystemLink origSys sortedSys`
(ZERO `t_prev`, ZERO `old_val`, ZERO `tsChecks`, ZERO `ALLOC` lookups in function chips,
2-lookup `<SLICE_INIT:w>`, and sorted `<MEM_TRACE:w>`), a public pointer-free entry
`checkEntry program name = .ok ()`, and an accepted Stage-1 Goldilocks trace of
`lowerSortedMutSystem` (satisfying `InputAirSatisfied` + global LogUp ledger balance,
plus ROM/pure hooks on active rows):
constructs an `AcceptedMutTrace origSys` using the `<MEM_TRACE:w>` synthesized Spice witness
and invokes `Soundness.mutable_circuit_sound` to conclude big-step `EvalFn` starting from
empty heap and empty RAM `([], [])`, synchronized via `WidthRamSync` and `Represents`! -/
theorem sorted_mutable_circuit_sound_goldilocks
    {program : MutProgram GF'}
    {origSys : MutSystem GF'}
    (hOrigCompiled : compile program = .ok origSys)
    {sortedSys : SortedMutSystem GF'}
    (hLink : SortedSystemLink origSys sortedSys)
    {name : String} (hentry : checkEntry program name = .ok ())
    (callableId : String → Nat)
    (romWidths ramWidths : List Nat) (sliceWidths : List Nat := [])
    (fixedMaps : List FixedMapMeta := []) (logBlowup : Nat := 2)
    (st : SortedMutSystemTraces GF')
    (hlen : st.LengthsMatch sortedSys romWidths ramWidths sliceWidths fixedMaps logBlowup)
    {wires : List (MutWireValue GF')} {output : MutWireValue GF'} {tOut : GF'}
    (hsat : List.Forall₂ InputAirSatisfied
      (lowerSortedMutSystem callableId sortedSys romWidths ramWidths sliceWidths fixedMaps logBlowup)
      st.toList)
    (hbal : (List.zipWith inputLedger
      (lowerSortedMutSystem callableId sortedSys romWidths ramWidths sliceWidths fixedMaps logBlowup)
      st.toList).sum +
      Finsupp.single (encodeMutCallClaim callableId ⟨(name, wires, output), 0, tOut⟩) (1 : GF') = 0)
    (hspec : ∀ c ∈ sortedSys.chips, SortedMutChipCompiledSpec c)
    (hdisc : SortedMutCallableDiscipline callableId sortedSys fixedMaps
      ⟨(name, wires, output), 0, tOut⟩)
    (hprep : Range16PrepValid st.range16Trace)
    (hRamWidthsNd : ramWidths.Nodup)
    (hRamWidthsSmall : ∀ w ∈ ramWidths, w < Aiur.Library.U32.Goldilocks.modulus)
    (hSliceWidthsSmall : ∀ w ∈ sliceWidths, w < Aiur.Library.U32.Goldilocks.modulus)
    (hOpWidthsSmall : ∀ c ∈ sortedSys.chips, ∀ op ∈ c.ramOps,
      op.width < Aiur.Library.U32.Goldilocks.modulus)
    (hSliceInitOpWidthsSmall : ∀ c ∈ sortedSys.chips, ∀ op ∈ c.sliceInits,
      op.width < Aiur.Library.U32.Goldilocks.modulus)
    (hOwnTotal :
      ((extractSortedSystemMutRows sortedSys.chips st.fnTraces).map (·.activeRow.ownTicks)).sum +
        (st.sliceInitTraces.map CircuitTrace.height).sum ≤ 2 ^ 32)
    (hSends : 1 + ((extractSortedSystemMutRows sortedSys.chips st.fnTraces).flatMap
      (·.activeRow.mutCalls)).length < Aiur.Library.U32.Goldilocks.modulus)
    (hMemRowsBound : (st.memTraces.map CircuitTrace.height).sum ≤ 2 ^ 39)
    (hRange16Len :
      (extractSortedSystemRange16Pushes sortedSys.chips st.fnTraces).length +
        ((List.zipWith (fun w tr => extractSortedMemRows w tr) ramWidths st.memTraces).flatMap
          extractSortedMemRange16Pushes).length <
        Aiur.Library.U32.Goldilocks.modulus)
    (rom : MutWireROM GF') (hromValid : rom.Valid)
    (hRomMem : ∀ er ∈ extractSortedSystemMutRows sortedSys.chips st.fnTraces,
      ∀ m ∈ er.chip.memory, m.Valid rom er.assign)
    (hPureValid : ∀ er ∈ extractSortedSystemMutRows sortedSys.chips st.fnTraces,
      ∀ s ∈ er.chip.sends, s.enable.denote er.assign = 1 → s.timing = none →
        PureDerives origSys rom (s.message er.assign))
    {args : List (MutSourceValue GF')} {result : MutValue GF'}
    (hargs : Compiler.DecodesValues program.enums wires (entryValues args))
    (hres : output.decode program.enums = some result) :
    ∃ (source : MutSourceValue GF') (heap : MutHeap GF') (ram : MutRam GF')
      (wr : List (GF' × MutValue GF')),
      EvalFn program name args ([], []) source (heap, ram) ∧
      WidthRamSync program.enums (rom.decode program.enums) heap ram wr ∧
      Represents (rom.decode program.enums) heap (ramSchema wr) source result := by
  let rootClaim : Telescoping.CallClaim (MutCallPayload GF') GF' := ⟨(name, wires, output), 0, tOut⟩
  set extracted := extractSortedSystemMutRows sortedSys.chips st.fnTraces
  set sliceSegs := extractSystemSliceSegmentsGF sliceWidths st.sliceInitTraces
  set allBusRows :=
    extracted.map (fun er => mapRowMsg eraseMutCallPayload er.activeRow) ++
    sliceSegs.map sliceSegmentToActiveRow
  set rowSrc := sortedBusRowRamSource extracted sliceSegs
  set rootBus : Telescoping.CallClaim (MutBusMsg GF') GF' :=
    ⟨.fnCall rootClaim.msg, rootClaim.tIn, rootClaim.tOut⟩
  -- 1. Invoke `lowerSortedMutSystem_goldilocks_bridge` to obtain the unique `MutTree` and Spice witness.
  obtain ⟨hOwn32, hMemFull, hSliceTabs, hRange48Valid, t,
    ⟨htWf, htRoot, htPerm, _, _, _, _, _, _, _,
     hEventsSorted, hEventsBound, _, _, _, hMapCore, hOffRd, hOffRep,
     hAlValid, hAlBal, hRmBal, hTsRng⟩, _⟩ :=
    lowerSortedMutSystem_goldilocks_bridge callableId sortedSys romWidths ramWidths sliceWidths
      fixedMaps logBlowup st hlen rootClaim rfl hsat hbal hspec hdisc hprep hRamWidthsNd
      hRamWidthsSmall hSliceWidthsSmall hOpWidthsSmall hSliceInitOpWidthsSmall
      hOwnTotal hSends hMemRowsBound hRange16Len
  set events := treeAllSortedRamEvents rowSrc t 0
  set offEvs := annotateSortedToOffline events
  set allocs := OfflineRam.buildAllocs offEvs
  set finals := OfflineRam.buildFinals offEvs
  set wit := spiceWitnessForTs offEvs
  -- 2. Establish `offEvs` timestamp uniqueness & `oldVal` width, plus `events` ↔ `(extracted, sliceSegs)` perm.
  have hOffNd : (offEvs.map fun e => (e.curTs : GF')).Nodup :=
    offEvs_curTs_nodup_of_sorted hEventsSorted hEventsBound hMapCore
  have hOffOldLen : ∀ e ∈ offEvs, e.kind ≠ .alloc → e.oldVal.length = e.width :=
    offEvs_oldVal_length_of_replay hOffRep
  have hfnLen : st.fnTraces.length = sortedSys.chips.length := hlen.1
  have hOrigLen : origSys.chips.length = sortedSys.chips.length := hLink.chipsLink.length_eq
  obtain ⟨hsatFn, _, _, _, hsatSlice, _⟩ :=
    (lowerSortedMutSystem_airSatisfied_split callableId sortedSys romWidths ramWidths sliceWidths
      fixedMaps logBlowup st hlen).mp hsat
  -- Gather per-row metadata including `(i, r)` index in `fnTraces` so we have `Range48Check.Valid`.
  have hErFull : ∀ er ∈ extracted,
      ∃ (i : Nat) (hi : i < sortedSys.chips.length) (r : Nat)
        (hr : r < (st.fnTraces[i]'(hfnLen ▸ hi)).height),
        er.chip = sortedSys.chips[i] ∧
        er.assign = (st.fnTraces[i]'(hfnLen ▸ hi)).mainRow r ∧
        er.assign er.chip.numVars = 1 ∧
        er.chip.isMutable = true ∧
        Satisfies er.chip.constraints er.assign ∧
        er.activeRow = er.chip.toActiveMutRowAssign er.assign ∧
        er.ramOps = (SortedMutEvent.activeRamOps er.assign er.chip.events).map (·.eval er.assign) ∧
        (∀ rc ∈ er.chip.rangeChecks, rc.Valid er.assign) := by
    intro er her
    unfold extracted extractSortedSystemMutRows at her
    obtain ⟨ers, hers, herIn⟩ := List.mem_flatten.mp her
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hers
    have hi' : i < sortedSys.chips.length := by simp [hfnLen] at hi; exact hi
    simp only [List.getElem_zipWith] at herIn
    unfold extractSortedChipMutRows at herIn
    split_ifs at herIn with hmut
    · obtain ⟨r, hr, hsome⟩ := List.mem_filterMap.mp herIn
      dsimp only at hsome
      split_ifs at hsome with hact
      simp only [Option.some.injEq] at hsome
      subst hsome
      have hr' : r < (st.fnTraces[i]'(hfnLen ▸ hi')).height := List.mem_range.mp hr
      have hsatI : InputAirSatisfied (lowerSortedMutChip callableId sortedSys.noMemoize sortedSys.chips[i])
          (st.fnTraces[i]'(hfnLen ▸ hi')) := by
        have := (List.forall₂_iff_get.mp hsatFn).2 i (by simp [hi']) (by simp [hfnLen, hi'])
        simpa using this
      have hcon := ((lowerSortedMutChip_row_sound callableId sortedSys.noMemoize sortedSys.chips[i]
        (st.fnTraces[i]'(hfnLen ▸ hi')) r (hsatI r hr')).2.2 hact).1
      exact ⟨i, hi', r, hr', rfl, rfl, hact, hmut, hcon, rfl, rfl,
        hRange48Valid i hi' r hr' hact⟩
    · cases herIn
  -- Also reconstruct `hPermTuples` cleanly via `walkSortedTreeEvents_spec`.
  have hModVal : Aiur.Library.U32.Goldilocks.modulus = 2 ^ 64 - 2 ^ 32 + 1 := rfl
  have hSliceHeightSmall : ∀ tr ∈ st.sliceInitTraces,
      tr.height + 2 ≤ Aiur.Library.U32.Goldilocks.modulus := by
    intro tr htr
    have hle : tr.height ≤ (st.sliceInitTraces.map CircuitTrace.height).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨tr, htr, rfl⟩)
    omega
  obtain ⟨_, hSegInfo, _, _, _⟩ :=
    system_sortedSliceInitTraces_segments_spec callableId sliceWidths st.sliceInitTraces
      hsatSlice hSliceHeightSmall
  have hTiming : ∀ r ∈ allBusRows, r.ValidTiming := by
    intro r hr
    rcases List.mem_append.mp hr with hfn | hseg
    · obtain ⟨er, her, rfl⟩ := List.mem_map.mp hfn
      obtain ⟨i, hi, _, _, hchEq, _, _, hmut, hcon, har, _, _⟩ := hErFull er her
      apply mapRowMsg_validTiming
      rw [har]
      exact ((hspec er.chip (hchEq ▸ List.getElem_mem hi)).mutTiming hmut er.assign hcon).1
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hseg
      exact sliceSegmentToActiveRow_validTiming s (hSegInfo s hs).2.1
  have hRowSrcMatch : ∀ i : Fin allBusRows.length, (rowSrc i).MatchesRow allBusRows[i] := by
    intro i
    unfold SortedRowRamSource.MatchesRow rowSrc sortedBusRowRamSource
    split_ifs with hlt
    · dsimp only
      have hget : allBusRows[i] = mapRowMsg eraseMutCallPayload (extracted[i.val]'hlt).activeRow := by
        have hlt' : i.val < (extracted.map fun er => mapRowMsg eraseMutCallPayload er.activeRow).length := by
          simpa using hlt
        change (extracted.map (fun er => mapRowMsg eraseMutCallPayload er.activeRow) ++
          sliceSegs.map sliceSegmentToActiveRow)[i.val] = _
        rw [List.getElem_append_left hlt']; simp
      obtain ⟨_, _, _, _, _, _, _, _, _, har, hrops, _⟩ := hErFull (extracted[i.val]'hlt) (List.getElem_mem hlt)
      rw [hget, mapRowMsg_ramTicks, har, hrops, List.map_map]
      simpa [SortedMutChip.toActiveMutRowAssign, Telescoping.ActiveMutRow.ramTicks,
        SortedRamOp.eval, Function.comp_def] using
        (SortedMutEvent.activeSteps_ramTicks (extracted[i.val]'hlt).assign
          (extracted[i.val]'hlt).chip.events).symm
    · dsimp only
      have hge : (extracted.map fun er => mapRowMsg eraseMutCallPayload er.activeRow).length ≤ i.val := by
        simp; omega
      have hidx : i.val - extracted.length < sliceSegs.length := by
        have hi := i.isLt
        simp only [allBusRows, List.length_append, List.length_map] at hi
        omega
      refine ⟨(hSegInfo _ (List.getElem_mem hidx)).2.1, ?_⟩
      change (extracted.map (fun er => mapRowMsg eraseMutCallPayload er.activeRow) ++
        sliceSegs.map sliceSegmentToActiveRow)[i.val] = _
      rw [List.getElem_append_right hge]; simp
  have hRootStart : (allBusRows[t.rootIdx]).claim.tIn = ((0 : Nat) : GF') := by
    rw [htRoot]; simp [rootBus, rootClaim, Nat.cast_zero]
  have hWalkPerm := (walkSortedTreeEvents_spec (rows := allBusRows) rowSrc hRowSrcMatch hTiming
    t htWf 0 hRootStart).2.2.2.2.2
  have hPermTuples :
      (events.map SortedRamEvent.toTuple).Perm
        (((extracted.flatMap (·.ramOps)).map fun op =>
            (op.width, op.address, op.curTs, op.kind.toOffline, op.value.words)) ++
          sliceSegs.flatMap fun s =>
            (List.range s.len).map fun (k : Nat) =>
              (s.width, s.base + (k : GF'), s.tStart + (k : GF'), .alloc, s.init)) := by
    have hpermFin := perm_flatMap_sorted (fun i => (rowSrc i).tuples) htPerm
    have hfinEq :
        ((List.finRange allBusRows.length).flatMap fun i => (rowSrc i).tuples) =
        ((extracted.flatMap (·.ramOps)).map fun op =>
          (op.width, op.address, op.curTs, op.kind.toOffline, op.value.words)) ++
        sliceSegs.flatMap fun s =>
          (List.range s.len).map fun (k : Nat) =>
            (s.width, s.base + (k : GF'), s.tStart + (k : GF'), .alloc, s.init) := by
      have hfinSplit : List.finRange allBusRows.length =
          (List.finRange extracted.length).map (fun i =>
            ⟨i.val, by simp only [allBusRows, List.length_append, List.length_map]; omega⟩) ++
          (List.finRange sliceSegs.length).map (fun j =>
            ⟨extracted.length + j.val, by
              have hj := j.isLt
              simp only [allBusRows, List.length_append, List.length_map]; omega⟩) := by
        apply List.ext_getElem (by simp [allBusRows])
        intro k hk1 _
        simp only [List.getElem_finRange]
        by_cases hk : k < extracted.length
        · rw [List.getElem_append_left (by simp [hk])]; simp
        · rw [List.getElem_append_right (by simp; omega)]; apply Fin.ext; simp; omega
      rw [hfinSplit, List.flatMap_append, List.flatMap_map, List.flatMap_map]
      congr 1
      · have hleft : ((List.finRange extracted.length).flatMap fun i =>
            (rowSrc ⟨i.val, by simp only [allBusRows, List.length_append, List.length_map]; omega⟩).tuples) =
            (extracted.map fun er => er.ramOps.map fun op =>
              (op.width, op.address, op.curTs, op.kind.toOffline, op.value.words)).flatten := by
          rw [List.flatMap_def]
          congr 1
          apply List.ext_getElem (by simp)
          intro k hk1 _
          have hk : k < extracted.length := by simpa using hk1
          simp [rowSrc, sortedBusRowRamSource, hk, SortedRowRamSource.tuples]
        rw [hleft, ← List.flatMap_def, List.map_flatMap]
      · have hright : ((List.finRange sliceSegs.length).flatMap fun j =>
            (rowSrc ⟨extracted.length + j.val, by
              have hj := j.isLt
              simp only [allBusRows, List.length_append, List.length_map]; omega⟩).tuples) =
            (sliceSegs.map fun s => (List.range s.len).map fun (k : Nat) =>
              (s.width, s.base + (k : GF'), s.tStart + (k : GF'), .alloc, s.init)).flatten := by
          rw [List.flatMap_def]
          congr 1
          apply List.ext_getElem (by simp)
          intro k hk1 _
          have hk : k < sliceSegs.length := by simpa using hk1
          simp [rowSrc, sortedBusRowRamSource, SortedRowRamSource.tuples]
        rw [hright, ← List.flatMap_def]
    exact hWalkPerm.trans (hfinEq ▸ hpermFin)
  -- Helper: every `SortedRamTuple` in `extracted.flatMap (·.ramOps)` or `sliceSegs` hits a unique `e ∈ offEvs`.
  have hTupleHitsOffEv : ∀ tup ∈
      ((extracted.flatMap (·.ramOps)).map fun op =>
        (op.width, op.address, op.curTs, op.kind.toOffline, op.value.words)) ++
      sliceSegs.flatMap (fun s =>
        (List.range s.len).map fun (k : Nat) =>
          (s.width, s.base + (k : GF'), s.tStart + (k : GF'), .alloc, s.init)),
      ∃ e ∈ offEvs,
        wit tup.2.2.1 = some e ∧
        e.width = tup.1 ∧ e.addr = tup.2.1 ∧ (e.curTs : GF') = tup.2.2.1 ∧
        e.kind = tup.2.2.2.1 ∧ e.newVal = tup.2.2.2.2 := by
    intro tup htup
    have hInEvs : tup ∈ events.map SortedRamEvent.toTuple := hPermTuples.symm.subset htup
    rw [← hMapCore, List.map_map] at hInEvs
    obtain ⟨e, he, hEq⟩ := List.mem_map.mp hInEvs
    simp only [Function.comp_apply, SortedRamEvent.toTuple] at hEq
    rcases Prod.mk.inj hEq with ⟨h1, h2⟩
    rcases Prod.mk.inj h2 with ⟨h2, h3⟩
    rcases Prod.mk.inj h3 with ⟨h3, h4⟩
    rcases Prod.mk.inj h4 with ⟨h4, h5⟩
    refine ⟨e, he, ?_, h1, h2, h3, h4, h5⟩
    rw [← h3]
    exact spiceWitnessForTs_eq_some hOffNd he
  -- 3. Lift each `(er : ExtractedSortedMutRow GF)` to `(origChip, liftedRow)`!
  -- Map each `sorted` chip `c` in `sortedSys.chips` to its linked `(origChip, SortedChipLink)`.
  have hFindOrig : ∀ er ∈ extracted,
      ∃ (orig : MutChip GF') (hMemOrig : orig ∈ origSys.chips)
        (hCL : SortedChipLink orig er.chip), True := by
    intro er her
    obtain ⟨i, hi, _, _, hchEq, _, _, _, _, _, _, _⟩ := hErFull er her
    have hiOrig : i < origSys.chips.length := hOrigLen ▸ hi
    have hCL : SortedChipLink origSys.chips[i] sortedSys.chips[i] :=
      (List.forall₂_iff_get.mp hLink.chipsLink).2 i hiOrig hi
    exact ⟨origSys.chips[i], List.getElem_mem hiOrig, hchEq ▸ hCL, trivial⟩
  -- 4. Build the lifted list `liftedMutRows : List (MutChip GF × Row GF)` aligned 1-for-1 with `extracted`.
  have hLiftedList : ∃ liftedMutRows : List (MutChip GF' × Row GF'),
      List.Forall₂ (fun (p : MutChip GF' × Row GF') (er : ExtractedSortedMutRow GF') =>
        p.1 ∈ origSys.chips ∧ p.1.isMutable = true ∧ p.1.ValidRow rom p.2 ∧
        (∀ msg ∈ p.1.premises p.2, msg.timing = none → PureDerives origSys rom msg) ∧
        p.1.toActiveMutRow p.2 = er.activeRow ∧
        p.1.activeSliceInitCalls p.2 =
          ((mapRowMsg eraseMutCallPayload er.activeRow).mutCalls).filterMap
            (fun c => match c.msg with
              | .sliceInit w len init base => some ⟨w, c.tIn, len, init, base, c.tOut⟩
              | .fnCall _ => none) ∧
        p.1.activeFnMutCalls p.2 =
          ((mapRowMsg eraseMutCallPayload er.activeRow).mutCalls).filterMap
            (fun c => match c.msg with
              | .fnCall p => some ⟨p, c.tIn, c.tOut⟩
              | .sliceInit _ _ _ _ => none) ∧
        (p.1.activeRamOps p.2).map (fun op => (op.eval p.2.assignment).toFieldTuple) =
          er.ramOps.map fun sop =>
            match wit sop.curTs with
            | some e => offlineEventToFieldTuple e
            | none => (sop.width, sop.address, sop.kind.toOffline, 0, sop.curTs, [], sop.value.words))
        liftedMutRows extracted := by
    have hAux : ∀ (ers : List (ExtractedSortedMutRow GF')), (∀ er ∈ ers, er ∈ extracted) →
        ∃ ls : List (MutChip GF' × Row GF'),
          List.Forall₂ (fun (p : MutChip GF' × Row GF') (er : ExtractedSortedMutRow GF') =>
            p.1 ∈ origSys.chips ∧ p.1.isMutable = true ∧ p.1.ValidRow rom p.2 ∧
            (∀ msg ∈ p.1.premises p.2, msg.timing = none → PureDerives origSys rom msg) ∧
            p.1.toActiveMutRow p.2 = er.activeRow ∧
            p.1.activeSliceInitCalls p.2 =
              ((mapRowMsg eraseMutCallPayload er.activeRow).mutCalls).filterMap
                (fun c => match c.msg with
                  | .sliceInit w len init base => some ⟨w, c.tIn, len, init, base, c.tOut⟩
                  | .fnCall _ => none) ∧
            p.1.activeFnMutCalls p.2 =
              ((mapRowMsg eraseMutCallPayload er.activeRow).mutCalls).filterMap
                (fun c => match c.msg with
                  | .fnCall p => some ⟨p, c.tIn, c.tOut⟩
                  | .sliceInit _ _ _ _ => none) ∧
            (p.1.activeRamOps p.2).map (fun op => (op.eval p.2.assignment).toFieldTuple) =
              er.ramOps.map fun sop =>
                match wit sop.curTs with
                | some e => offlineEventToFieldTuple e
                | none => (sop.width, sop.address, sop.kind.toOffline, 0, sop.curTs, [], sop.value.words))
            ls ers := by
      intro ers hers
      induction ers with
      | nil => exact ⟨[], .nil⟩
      | cons er rest ih =>
          have herIn := hers er List.mem_cons_self
          obtain ⟨orig, hMemOrig, ⟨role, hCL⟩, _⟩ := hFindOrig er herIn
          obtain ⟨i, hi, _, _, hchEq, _, _, hmut, hcon, har, hrops, hrcValid⟩ := hErFull er herIn
          have hMemSorted : er.chip ∈ sortedSys.chips := hchEq ▸ List.getElem_mem hi
          have hSp := hspec er.chip hMemSorted
          have hActiveSopWit : ∀ sop ∈ er.chip.ramOps, sop.enable.denote er.assign = 1 →
              ∃ e ∈ annotateSortedToOffline events,
                spiceWitnessForTs (annotateSortedToOffline events) (sop.curTs.denote er.assign) = some e ∧
                e.width = sop.width ∧ e.addr = sop.address.denote er.assign ∧
                (e.curTs : GF') = sop.curTs.denote er.assign ∧
                e.kind = sop.kind.toOffline ∧
                e.newVal = (sop.value.map (ArithExpr.denote er.assign)).words := by
            intro sop hsop hen1
            have hsopAct : sop ∈ SortedMutEvent.activeRamOps er.assign er.chip.events := by
              rw [(hSp.mutTiming hmut er.assign hcon).2.2.1]
              exact List.mem_filter.mpr ⟨hsop, by simp [hen1]⟩
            have hevalMem : sop.eval er.assign ∈ er.ramOps := by
              rw [hrops]; exact List.mem_map.mpr ⟨sop, hsopAct, rfl⟩
            exact hTupleHitsOffEv _ (List.mem_append_left _ (List.mem_map.mpr
              ⟨sop.eval er.assign, List.mem_flatMap.mpr ⟨er, herIn, hevalMem⟩, rfl⟩))
          have h1 := lift_one_sorted_row hOrigCompiled hdisc hMemOrig hMemSorted hSp role hCL
            hmut hcon hrcValid (hRomMem er herIn) (hPureValid er herIn)
            hOffRd hOffOldLen hTsRng hActiveSopWit
          rw [← har, ← hrops] at h1
          obtain ⟨lsRest, hRest⟩ := ih (fun x hx => hers x (List.mem_cons_of_mem _ hx))
          exact ⟨(orig, liftSortedRowGF orig role er.assign wit) :: lsRest,
            .cons ⟨hMemOrig, h1⟩ hRest⟩
    exact hAux extracted (fun _ h => h)
  obtain ⟨liftedMutRows, hLifted⟩ := hLiftedList
  -- 5. Assemble `sliceInitTables` and derive all 4 `AcceptedMutTrace` bus balances!
  let sliceInitTables : List (Nat × List (Slice.SliceInitRow GF')) :=
    List.zipWith (fun w tr => (w, extractSliceInitRows w tr)) sliceWidths st.sliceInitTraces
  have hSiTablesValid : ∀ p ∈ sliceInitTables, Slice.ValidSliceInitTable p.1 p.2 := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have hi' : i < sliceWidths.length := by simp [sliceInitTables, hlen.2.2.2.2] at hi; exact hi
    simp only [sliceInitTables, List.getElem_zipWith]
    exact hSliceTabs i hi'
  have hSiTablesBound : ∀ p ∈ sliceInitTables, p.2.length < sliceBound := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have hi' : i < sliceWidths.length := by simp [sliceInitTables, hlen.2.2.2.2] at hi; exact hi
    simp only [sliceInitTables, List.getElem_zipWith, extractSliceInitRows, List.length_map,
      List.length_range]
    have htrLe : (st.sliceInitTraces[i]'(hlen.2.2.2.2 ▸ hi')).height ≤
        (st.sliceInitTraces.map CircuitTrace.height).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨_, List.getElem_mem (hlen.2.2.2.2 ▸ hi'), rfl⟩)
    unfold sliceBound
    omega
  -- Derive `Telescoping.MutCallBalanced allBusRows rootBus` from `t`!
  have hMutCallBalAll : Telescoping.MutCallBalanced allBusRows rootBus := by
    have hT := tree_wellFormed_claims_perm t htWf
    rw [htRoot] at hT
    have hFinMap : (List.finRange allBusRows.length).map (fun i => (allBusRows[i]).claim) =
        allBusRows.map (·.claim) := by
      apply List.ext_getElem (by simp); intro k hk1 _; simp
    have hFinFlat : (List.finRange allBusRows.length).flatMap (fun i => (allBusRows[i]).mutCalls) =
        allBusRows.flatMap (·.mutCalls) := by
      have h1 : (List.finRange allBusRows.length).map (fun i => allBusRows[i]) = allBusRows := by
        apply List.ext_getElem (by simp); intro k hk1 _; simp
      conv_rhs => rw [← h1]
      rw [List.flatMap_map]
    exact (hFinMap ▸ (htPerm.symm.map _)).trans (hT.trans ((hFinFlat ▸ perm_flatMap_sorted _ htPerm).cons rootBus))
  -- Project `hMutCallBalAll` to `fnMutCallBalanced` and `sliceInitCallBalanced`!
  let projFn : Telescoping.CallClaim (MutBusMsg GF') GF' →
      Option (Telescoping.CallClaim (MutCallPayload GF') GF') := fun c =>
    match c.msg with
    | .fnCall p => some ⟨p, c.tIn, c.tOut⟩
    | .sliceInit _ _ _ _ => none
  let projSi : Telescoping.CallClaim (MutBusMsg GF') GF' →
      Option (Slice.SliceInitCall GF') := fun c =>
    match c.msg with
    | .sliceInit w len init base => some ⟨w, c.tIn, len, init, base, c.tOut⟩
    | .fnCall _ => none
  have hProvFn : (allBusRows.map (·.claim)).filterMap projFn =
      liftedMutRows.map fun p => (p.1.toActiveMutRow p.2).claim := by
    have h1 : (allBusRows.map (·.claim)).filterMap projFn = extracted.map (·.activeRow.claim) := by
      simp only [allBusRows, List.map_append, List.filterMap_append, List.map_map,
        List.filterMap_map]
      have hSegNil : sliceSegs.filterMap (projFn ∘ (·.claim) ∘ sliceSegmentToActiveRow) = [] := by
        rw [List.filterMap_eq_nil_iff]; intro s _; rfl
      rw [hSegNil, List.append_nil]
      have hAux : ∀ ers : List (ExtractedSortedMutRow GF'), (∀ er ∈ ers, er ∈ extracted) →
          ers.filterMap (projFn ∘ (·.claim) ∘ fun er => mapRowMsg eraseMutCallPayload er.activeRow) =
          ers.map (·.activeRow.claim) := by
        intro ers hers
        induction ers with
        | nil => rfl
        | cons er rest ih =>
            have herIn := hers er List.mem_cons_self
            obtain ⟨i, hi, _, _, hchEq, _, _, hmut, _, har, _, _⟩ := hErFull er herIn
            have hne : ∀ w, er.activeRow.claim.msg.1 ≠ sliceInitChannel w := by
              rw [har]; exact fun w => hdisc.mutNameNotSliceInit er.chip (hchEq ▸ List.getElem_mem hi) hmut w
            simp only [List.filterMap_cons, List.map_cons, Function.comp_apply, mapRowMsg,
              mapClaimMsg, eraseMutCallPayload_of_ne_sliceInit hne, projFn]
            exact congrArg (List.cons _) (ih fun x hx => hers x (List.mem_cons_of_mem _ hx))
      exact hAux extracted (fun _ h => h)
    rw [h1]
    have hMapEq : ∀ (ls : List (MutChip GF' × Row GF')) (ers : List (ExtractedSortedMutRow GF')),
        List.Forall₂ (fun p er => p.1.toActiveMutRow p.2 = er.activeRow) ls ers →
        ers.map (·.activeRow.claim) = ls.map fun p => (p.1.toActiveMutRow p.2).claim := by
      intro ls ers hfl
      induction hfl with
      | nil => rfl
      | @cons p er _ _ hHd _ ih => simp only [List.map_cons, hHd, ih]
    exact hMapEq liftedMutRows extracted (hLifted.imp fun _ _ h => h.2.2.2.2.1)
  have hDemFn : (rootBus :: allBusRows.flatMap (·.mutCalls)).filterMap projFn =
      rootClaim :: liftedMutRows.flatMap fun p => p.1.activeFnMutCalls p.2 := by
    simp only [List.filterMap_cons, projFn, rootBus, List.cons.injEq]
    refine ⟨trivial, ?_⟩
    have h1 : (allBusRows.flatMap (·.mutCalls)).filterMap projFn =
        extracted.flatMap fun er =>
          ((mapRowMsg eraseMutCallPayload er.activeRow).mutCalls).filterMap projFn := by
      simp only [allBusRows, List.flatMap_append, List.filterMap_append, List.flatMap_map]
      have hSegNil : (sliceSegs.flatMap fun s => (sliceSegmentToActiveRow s).mutCalls) = [] := by
        rw [List.flatMap_eq_nil_iff]; intro s _; exact sliceSegmentToActiveRow_mutCalls s
      rw [hSegNil, List.filterMap_nil, List.append_nil]
      have hFM : ∀ ers : List (ExtractedSortedMutRow GF'),
          (ers.flatMap fun er => (mapRowMsg eraseMutCallPayload er.activeRow).mutCalls).filterMap projFn =
          ers.flatMap fun er => ((mapRowMsg eraseMutCallPayload er.activeRow).mutCalls).filterMap projFn := by
        intro ers; induction ers with
        | nil => rfl
        | cons _ _ ih => simp [List.flatMap_cons, List.filterMap_append, ih]
      exact hFM extracted
    rw [h1]
    have hFlatEq : ∀ (ls : List (MutChip GF' × Row GF')) (ers : List (ExtractedSortedMutRow GF')),
        List.Forall₂ (fun p er => p.1.activeFnMutCalls p.2 =
          ((mapRowMsg eraseMutCallPayload er.activeRow).mutCalls).filterMap projFn) ls ers →
        (ers.flatMap fun er => ((mapRowMsg eraseMutCallPayload er.activeRow).mutCalls).filterMap projFn) =
        ls.flatMap fun p => p.1.activeFnMutCalls p.2 := by
      intro ls ers hfl
      induction hfl with
      | nil => rfl
      | @cons p er _ _ hHd _ ih => simp only [List.flatMap_cons, hHd, ih]
    exact hFlatEq liftedMutRows extracted (hLifted.imp fun _ _ h => h.2.2.2.2.2.2.1)
  have hFnCallBal : fnMutCallBalanced liftedMutRows rootClaim := by
    unfold fnMutCallBalanced
    rw [← hProvFn, ← hDemFn]
    exact hMutCallBalAll.filterMap projFn
  have hProvSi : (allBusRows.map (·.claim)).filterMap projSi =
      allSliceInitProvidedCalls sliceInitTables := by
    have hCallsEq : allSliceInitProvidedCalls sliceInitTables =
        sliceSegs.map fun s =>
          { width := s.width, tStart := s.tStart, len := (s.len : GF'), init := s.init,
            base := s.base, tOut := s.tStart + (s.len : GF') } := by
      unfold allSliceInitProvidedCalls sliceInitTables sliceSegs extractSystemSliceSegmentsGF
      rw [List.map_flatten, List.flatMap_def]
      congr 1
      apply List.ext_getElem (by simp [hlen.2.2.2.2])
      intro i hi1 _
      have hi : i < sliceWidths.length := by simp [hlen.2.2.2.2] at hi1; exact hi1
      simp only [List.getElem_map, List.getElem_zipWith]
      have hsatI : InputAirSatisfied (lowerSortedSliceInitChip (F := GF') sliceWidths[i])
          (st.sliceInitTraces[i]'(hlen.2.2.2.2 ▸ hi)) := by
        have := (List.forall₂_iff_get.mp hsatSlice).2 i (by simp [hi]) (by simp [hlen.2.2.2.2, hi])
        simpa using this
      obtain ⟨_, hSegW, _, hCallsI, _⟩ := extractSortedSliceSegmentsGF_spec _ _ hsatI
        (hSliceHeightSmall _ (List.getElem_mem (hlen.2.2.2.2 ▸ hi)))
      rw [hCallsI]
      apply List.map_congr_left
      intro s hs
      have hw := (hSegW s hs).1
      simp [hw]
    rw [hCallsEq]
    simp only [allBusRows, List.map_append, List.filterMap_append, List.map_map,
      List.filterMap_map]
    have hFnNil : extracted.filterMap
        (projSi ∘ (·.claim) ∘ fun er => mapRowMsg eraseMutCallPayload er.activeRow) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro er her
      obtain ⟨i, hi, _, _, hchEq, _, _, hmut, _, har, _, _⟩ := hErFull er her
      have hne : ∀ w, er.activeRow.claim.msg.1 ≠ sliceInitChannel w := by
        rw [har]; exact fun w => hdisc.mutNameNotSliceInit er.chip (hchEq ▸ List.getElem_mem hi) hmut w
      simp [Function.comp_apply, mapRowMsg, mapClaimMsg,
        eraseMutCallPayload_of_ne_sliceInit hne, projSi]
    rw [hFnNil, List.nil_append]
    have hSegMap : ∀ ss : List (MultiStark.SliceSegment GF'),
        ss.filterMap (projSi ∘ (·.claim) ∘ sliceSegmentToActiveRow) =
        ss.map fun s =>
          { width := s.width, tStart := s.tStart, len := (s.len : GF'), init := s.init,
            base := s.base, tOut := s.tStart + (s.len : GF') } := by
      intro ss; induction ss with
      | nil => rfl
      | cons s rest ih => simp [Function.comp_apply, sliceSegmentToActiveRow, projSi, ih]
    exact hSegMap sliceSegs
  have hDemSi : (rootBus :: allBusRows.flatMap (·.mutCalls)).filterMap projSi =
      allSliceInitDemandedCalls liftedMutRows := by
    simp only [List.filterMap_cons, projSi, rootBus]
    have h1 : (allBusRows.flatMap (·.mutCalls)).filterMap projSi =
        extracted.flatMap fun er =>
          ((mapRowMsg eraseMutCallPayload er.activeRow).mutCalls).filterMap projSi := by
      simp only [allBusRows, List.flatMap_append, List.filterMap_append, List.flatMap_map]
      have hSegNil : (sliceSegs.flatMap fun s => (sliceSegmentToActiveRow s).mutCalls) = [] := by
        rw [List.flatMap_eq_nil_iff]; intro s _; exact sliceSegmentToActiveRow_mutCalls s
      rw [hSegNil, List.filterMap_nil, List.append_nil]
      have hFM : ∀ ers : List (ExtractedSortedMutRow GF'),
          (ers.flatMap fun er => (mapRowMsg eraseMutCallPayload er.activeRow).mutCalls).filterMap projSi =
          ers.flatMap fun er => ((mapRowMsg eraseMutCallPayload er.activeRow).mutCalls).filterMap projSi := by
        intro ers; induction ers with
        | nil => rfl
        | cons _ _ ih => simp [List.flatMap_cons, List.filterMap_append, ih]
      exact hFM extracted
    rw [h1]
    unfold allSliceInitDemandedCalls
    have hFlatEq : ∀ (ls : List (MutChip GF' × Row GF')) (ers : List (ExtractedSortedMutRow GF')),
        List.Forall₂ (fun p er => p.1.activeSliceInitCalls p.2 =
          ((mapRowMsg eraseMutCallPayload er.activeRow).mutCalls).filterMap projSi) ls ers →
        (ers.flatMap fun er => ((mapRowMsg eraseMutCallPayload er.activeRow).mutCalls).filterMap projSi) =
        ls.flatMap fun p => p.1.activeSliceInitCalls p.2 := by
      intro ls ers hfl
      induction hfl with
      | nil => rfl
      | @cons p er _ _ hHd _ ih => simp only [List.flatMap_cons, hHd, ih]
    exact hFlatEq liftedMutRows extracted (hLifted.imp fun _ _ h => h.2.2.2.2.2.1)
  have hSiCallBal : sliceInitCallBalanced liftedMutRows sliceInitTables := by
    unfold sliceInitCallBalanced
    rw [← hProvSi, ← hDemSi]
    exact hMutCallBalAll.filterMap projSi
  -- Derive `rawAllocBalanceWithSlices` and `rawRamBalanceWithSlices` via `hPermTuples`!
  let gTuple : SortedRamTuple GF' →
      Nat × GF' × OfflineRam.RamOpKind × GF' × GF' × List GF' × List GF' := fun t =>
    match wit t.2.2.1 with
    | some e => offlineEventToFieldTuple e
    | none => (t.1, t.2.1, t.2.2.2.1, 0, t.2.2.1, [], t.2.2.2.2)
  have hOffEvPermRaw :
      (offEvs.map offlineEventToFieldTuple).Perm
        ((activeRamOpsEval liftedMutRows).map RamOpEval.toFieldTuple ++
         (allSliceInitRamEvents sliceInitTables).map sliceRamTupleToFieldTuple) := by
    have hLHS : (events.map SortedRamEvent.toTuple).map gTuple =
        offEvs.map offlineEventToFieldTuple := by
      rw [← hMapCore, List.map_map, List.map_map]
      apply List.map_congr_left
      intro e he
      simp only [Function.comp_apply, SortedRamEvent.toTuple, gTuple, wit,
        spiceWitnessForTs_eq_some hOffNd he]
    have hRHS1 :
        ((extracted.flatMap (·.ramOps)).map fun op =>
          (op.width, op.address, op.curTs, op.kind.toOffline, op.value.words)).map gTuple =
        (activeRamOpsEval liftedMutRows).map RamOpEval.toFieldTuple := by
      unfold activeRamOpsEval
      rw [List.map_map, List.map_flatMap, List.map_flatMap]
      have hAux : ∀ (ls : List (MutChip GF' × Row GF')) (ers : List (ExtractedSortedMutRow GF')),
          List.Forall₂ (fun (p : MutChip GF' × Row GF') (er : ExtractedSortedMutRow GF') =>
            (p.1.activeRamOps p.2).map (fun op => (op.eval p.2.assignment).toFieldTuple) =
            er.ramOps.map fun sop =>
              match wit sop.curTs with
              | some e => offlineEventToFieldTuple e
              | none => (sop.width, sop.address, sop.kind.toOffline, 0, sop.curTs, [], sop.value.words))
            ls ers →
          (ers.flatMap fun er => er.ramOps.map (gTuple ∘ fun op =>
            (op.width, op.address, op.curTs, op.kind.toOffline, op.value.words))) =
          (ls.flatMap fun p => ((p.1.activeRamOps p.2).map (·.eval p.2.assignment)).map
            RamOpEval.toFieldTuple) := by
        intro ls ers hfl
        induction hfl with
        | nil => rfl
        | @cons p er _ _ hHd _ ih =>
            simp only [List.flatMap_cons, List.map_map, ih]
            congr 1
            exact hHd.symm
      exact hAux liftedMutRows extracted (hLifted.imp fun _ _ h => h.2.2.2.2.2.2.2)
    have hRHS2 :
        (sliceSegs.flatMap fun s =>
          (List.range s.len).map fun (k : Nat) =>
            (s.width, s.base + (k : GF'), s.tStart + (k : GF'), .alloc, s.init)).map gTuple =
        (allSliceInitRamEvents sliceInitTables).map sliceRamTupleToFieldTuple := by
      have hSiRamEq : allSliceInitRamEvents sliceInitTables =
          sliceSegs.flatMap fun s =>
            (List.range s.len).map fun (k : Nat) =>
              (s.width, s.base + (k : GF'), s.tStart + (k : GF'), s.init) := by
        unfold allSliceInitRamEvents sliceInitTables sliceSegs extractSystemSliceSegmentsGF
        have hff : ∀ (ls : List (List (MultiStark.SliceSegment GF')))
            (f : MultiStark.SliceSegment GF' → List (OfflineRam.RamTuple GF')),
            ls.flatten.flatMap f = (ls.map (·.flatMap f)).flatten := by
          intro ls f; induction ls with | nil => simp | cons _ _ ih => simp [List.flatMap_append, ih]
        rw [hff, List.flatMap_def]
        congr 1
        apply List.ext_getElem (by simp [hlen.2.2.2.2])
        intro i hi1 _
        have hi : i < sliceWidths.length := by simp [hlen.2.2.2.2] at hi1; exact hi1
        simp only [List.getElem_map, List.getElem_zipWith]
        have hsatI : InputAirSatisfied (lowerSortedSliceInitChip (F := GF') sliceWidths[i])
            (st.sliceInitTraces[i]'(hlen.2.2.2.2 ▸ hi)) := by
          have := (List.forall₂_iff_get.mp hsatSlice).2 i (by simp [hi]) (by simp [hlen.2.2.2.2, hi])
          simpa using this
        obtain ⟨_, hSegW, _, _, _, hRamI⟩ :=
          MultiStark.extractSliceSegmentsGF_spec _ _ hsatI
            (hSliceHeightSmall _ (List.getElem_mem (hlen.2.2.2.2 ▸ hi)))
        rw [hRamI]
        apply List.flatMap_congr
        intro s hs
        have hw := (hSegW s hs).1
        simp [hw]
      rw [hSiRamEq, List.map_flatMap, List.map_flatMap]
      apply List.flatMap_congr
      intro s hs
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro k hk
      have htupMem : (s.width, s.base + (k : GF'), s.tStart + (k : GF'),
          OfflineRam.RamOpKind.alloc, s.init) ∈
          ((extracted.flatMap (·.ramOps)).map fun op =>
            (op.width, op.address, op.curTs, op.kind.toOffline, op.value.words)) ++
          sliceSegs.flatMap (fun s =>
            (List.range s.len).map fun (k : Nat) =>
              (s.width, s.base + (k : GF'), s.tStart + (k : GF'), .alloc, s.init)) :=
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, hs, List.mem_map.mpr ⟨k, hk, rfl⟩⟩)
      obtain ⟨e, heMem, hwitEq, heW, heAddr, heCur, heKind, heNew⟩ := hTupleHitsOffEv _ htupMem
      obtain ⟨hePrev0, heOldNil⟩ := annotateSortedToOffline_alloc_prev_old heMem heKind
      simp only [Function.comp_apply, gTuple, hwitEq, offlineEventToFieldTuple,
        sliceRamTupleToFieldTuple, heW, heAddr, heKind, hePrev0, heCur, heOldNil, heNew]
    have hMapP := hPermTuples.map gTuple
    rw [hLHS, List.map_append, hRHS1, hRHS2] at hMapP
    exact hMapP
  have hSiMapAllocs : (allSliceInitRamEvents sliceInitTables).map
      (fun u => (⟨u.1, u.2.1⟩ : OfflineRam.AllocEntry GF')) = allSliceInitAllocs sliceInitTables := by
    unfold allSliceInitRamEvents allSliceInitAllocs
    rw [List.map_flatMap]
    apply List.flatMap_congr
    intro tbl _
    induction tbl.2 with
    | nil => rfl
    | cons r rs ih =>
        simp only [Slice.sliceInitRamEvents, Slice.sliceInitAllocs, List.filterMap_cons] at ih ⊢
        by_cases h1 : r.active = 1 <;> simp [h1, ih]
  have hRawAllocBal : rawAllocBalanceWithSlices liftedMutRows sliceInitTables allocs :=
    (allocBalance_execTree_iff_raw hSiMapAllocs hOffEvPermRaw).mp hAlBal
  have hRawRamBal : rawRamBalanceWithSlices liftedMutRows sliceInitTables finals :=
    (ramBalance_execTree_iff_raw hOffEvPermRaw).mp hRmBal
  -- 6. Construct `AcceptedMutTrace origSys` and invoke `Soundness.mutable_circuit_sound`!
  have hLiftedMemLeft : ∀ p ∈ liftedMutRows,
      ∃ er ∈ extracted,
        p.1 ∈ origSys.chips ∧ p.1.isMutable = true ∧ p.1.ValidRow rom p.2 ∧
        (∀ msg ∈ p.1.premises p.2, msg.timing = none → PureDerives origSys rom msg) := by
    have hAux : ∀ {ls : List (MutChip GF' × Row GF')} {ers : List (ExtractedSortedMutRow GF')},
        List.Forall₂ (fun (p : MutChip GF' × Row GF') (er : ExtractedSortedMutRow GF') =>
          p.1 ∈ origSys.chips ∧ p.1.isMutable = true ∧ p.1.ValidRow rom p.2 ∧
          (∀ msg ∈ p.1.premises p.2, msg.timing = none → PureDerives origSys rom msg)) ls ers →
        ∀ p ∈ ls, ∃ er ∈ ers,
          p.1 ∈ origSys.chips ∧ p.1.isMutable = true ∧ p.1.ValidRow rom p.2 ∧
          (∀ msg ∈ p.1.premises p.2, msg.timing = none → PureDerives origSys rom msg) := by
      intro ls ers hfl
      induction hfl with
      | nil => intro _ h; cases h
      | @cons p er _ _ hHd _ ih =>
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨er, List.mem_cons_self, hHd⟩
          · obtain ⟨er', her', hP⟩ := ih x hx'
            exact ⟨er', List.mem_cons_of_mem _ her', hP⟩
    exact hAux (hLifted.imp fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
  let trace : AcceptedMutTrace origSys ⟨name, wires, output, some (0, tOut)⟩ :=
    { rom := rom
      romValid := hromValid
      mutRows := liftedMutRows
      mutRowsValid := fun p hp => by
        obtain ⟨_, _, h1, h2, h3, _⟩ := hLiftedMemLeft p hp
        exact ⟨h1, h2, h3⟩
      pureValid := fun p hp msg hmsg htim => by
        obtain ⟨_, _, _, _, _, h4⟩ := hLiftedMemLeft p hp
        exact h4 msg hmsg htim
      rootClaim := rootClaim
      rootClaimEq := rfl
      rootTInZero := rfl
      sliceInitTables := sliceInitTables
      sliceInitTablesValid := hSiTablesValid
      sliceInitTablesBound := hSiTablesBound
      mutCallBal := hFnCallBal
      sliceInitCallBal := hSiCallBal
      allocs := allocs
      allocsValid := hAlValid
      finals := finals
      allocBal := hRawAllocBal
      ramBal := hRawRamBal }
  have hTraceOwnLe : trace.totalOwnTicks ≤ 2 ^ 32 := by
    have hActEq : trace.activeRows = extracted.map (·.activeRow) := by
      have hMapEq : ∀ (ls : List (MutChip GF' × Row GF')) (ers : List (ExtractedSortedMutRow GF')),
          List.Forall₂ (fun p er => p.1.toActiveMutRow p.2 = er.activeRow) ls ers →
          ls.map (fun p => p.1.toActiveMutRow p.2) = ers.map (·.activeRow) := by
        intro ls ers hfl
        induction hfl with
        | nil => rfl
        | @cons p er _ _ hHd _ ih => simp only [List.map_cons, hHd, ih]
      exact hMapEq liftedMutRows extracted (hLifted.imp fun _ _ h => h.2.2.2.2.1)
    have hSiLenEq : trace.totalSliceInitRows = (st.sliceInitTraces.map CircuitTrace.height).sum := by
      change (sliceInitTables.map fun t => t.2.length).sum =
        (st.sliceInitTraces.map CircuitTrace.height).sum
      congr 1
      apply List.ext_getElem (by simp [sliceInitTables, hlen.2.2.2.2])
      intro i hi1 _
      simp [sliceInitTables, extractSliceInitRows]
    unfold AcceptedMutTrace.totalOwnTicks
    rw [hActEq, List.map_map, hSiLenEq]
    exact hOwnTotal
  have hSmall50 : OfflineRam.SmallCast GF' (trace.totalOwnTicks + 2 ^ 50) :=
    OfflineRam.smallCast_zmod Aiur.Library.U32.Goldilocks.modulus (by omega)
  exact mutable_circuit_sound hOrigCompiled hentry trace hSmall50 hargs hres

/-- Convenience corollary for `MutProgram Nat` lifted via `program.toField GF`, concluding
`EvalFn (program.toField GF) name args ([], []) source (heap, ram) ∧ WidthRamSync ... ∧ Represents ...`. -/
theorem sorted_mutable_circuit_sound_goldilocks_toField
    {program : MutProgram Nat}
    {origSys : MutSystem GF'}
    (hOrigCompiled : compile (program.toField GF') = .ok origSys)
    {sortedSys : SortedMutSystem GF'}
    (hLink : SortedSystemLink origSys sortedSys)
    {name : String} (hentry : checkEntry (program.toField GF') name = .ok ())
    (callableId : String → Nat)
    (romWidths ramWidths : List Nat) (sliceWidths : List Nat := [])
    (fixedMaps : List FixedMapMeta := []) (logBlowup : Nat := 2)
    (st : SortedMutSystemTraces GF')
    (hlen : st.LengthsMatch sortedSys romWidths ramWidths sliceWidths fixedMaps logBlowup)
    {wires : List (MutWireValue GF')} {output : MutWireValue GF'} {tOut : GF'}
    (hsat : List.Forall₂ InputAirSatisfied
      (lowerSortedMutSystem callableId sortedSys romWidths ramWidths sliceWidths fixedMaps logBlowup)
      st.toList)
    (hbal : (List.zipWith inputLedger
      (lowerSortedMutSystem callableId sortedSys romWidths ramWidths sliceWidths fixedMaps logBlowup)
      st.toList).sum +
      Finsupp.single (encodeMutCallClaim callableId ⟨(name, wires, output), 0, tOut⟩) (1 : GF') = 0)
    (hspec : ∀ c ∈ sortedSys.chips, SortedMutChipCompiledSpec c)
    (hdisc : SortedMutCallableDiscipline callableId sortedSys fixedMaps
      ⟨(name, wires, output), 0, tOut⟩)
    (hprep : Range16PrepValid st.range16Trace)
    (hRamWidthsNd : ramWidths.Nodup)
    (hRamWidthsSmall : ∀ w ∈ ramWidths, w < Aiur.Library.U32.Goldilocks.modulus)
    (hSliceWidthsSmall : ∀ w ∈ sliceWidths, w < Aiur.Library.U32.Goldilocks.modulus)
    (hOpWidthsSmall : ∀ c ∈ sortedSys.chips, ∀ op ∈ c.ramOps,
      op.width < Aiur.Library.U32.Goldilocks.modulus)
    (hSliceInitOpWidthsSmall : ∀ c ∈ sortedSys.chips, ∀ op ∈ c.sliceInits,
      op.width < Aiur.Library.U32.Goldilocks.modulus)
    (hOwnTotal :
      ((extractSortedSystemMutRows sortedSys.chips st.fnTraces).map (·.activeRow.ownTicks)).sum +
        (st.sliceInitTraces.map CircuitTrace.height).sum ≤ 2 ^ 32)
    (hSends : 1 + ((extractSortedSystemMutRows sortedSys.chips st.fnTraces).flatMap
      (·.activeRow.mutCalls)).length < Aiur.Library.U32.Goldilocks.modulus)
    (hMemRowsBound : (st.memTraces.map CircuitTrace.height).sum ≤ 2 ^ 39)
    (hRange16Len :
      (extractSortedSystemRange16Pushes sortedSys.chips st.fnTraces).length +
        ((List.zipWith (fun w tr => extractSortedMemRows w tr) ramWidths st.memTraces).flatMap
          extractSortedMemRange16Pushes).length <
        Aiur.Library.U32.Goldilocks.modulus)
    (rom : MutWireROM GF') (hromValid : rom.Valid)
    (hRomMem : ∀ er ∈ extractSortedSystemMutRows sortedSys.chips st.fnTraces,
      ∀ m ∈ er.chip.memory, m.Valid rom er.assign)
    (hPureValid : ∀ er ∈ extractSortedSystemMutRows sortedSys.chips st.fnTraces,
      ∀ s ∈ er.chip.sends, s.enable.denote er.assign = 1 → s.timing = none →
        PureDerives origSys rom (s.message er.assign))
    {args : List (MutSourceValue GF')} {result : MutValue GF'}
    (hargs : Compiler.DecodesValues (program.toField GF').enums wires (entryValues args))
    (hres : output.decode (program.toField GF').enums = some result) :
    ∃ (source : MutSourceValue GF') (heap : MutHeap GF') (ram : MutRam GF')
      (wr : List (GF' × MutValue GF')),
      EvalFn (program.toField GF') name args ([], []) source (heap, ram) ∧
      WidthRamSync (program.toField GF').enums (rom.decode (program.toField GF').enums) heap ram wr ∧
      Represents (rom.decode (program.toField GF').enums) heap (ramSchema wr) source result :=
  sorted_mutable_circuit_sound_goldilocks hOrigCompiled hLink hentry callableId romWidths ramWidths
    sliceWidths fixedMaps logBlowup st hlen hsat hbal hspec hdisc hprep hRamWidthsNd
    hRamWidthsSmall hSliceWidthsSmall hOpWidthsSmall hSliceInitOpWidthsSmall hOwnTotal hSends
    hMemRowsBound hRange16Len rom hromValid hRomMem hPureValid hargs hres

end EndToEndEvalFnSoundness

/-! ## 7. Concrete Goldilocks Non-Vacuity Witness (`sorted_mutable_circuit_sound_goldilocks_nonvacuity`) -/

section SortedNonVacuityWitness

open Aiur.Mutable.MultiStark

/-- Concrete mutable program (`Nat` literals, lifted via `.toField GF`) exercising:
1. Two distinct single-cell allocations (`p0` at `addr = 0`, `p1` at `addr = 1`),
2. Out-of-order `Write` and `Read` across addresses (`p1` then `p0`, sorted by `(addr, ts)` in `<MEM_TRACE:1>`),
3. `AllocSlice` of length 2 (`addr = 2, 3`, via 2-lookup `<SLICE_INIT:1>` with ZERO `ALLOC` lookups),
4. `SliceWrite` and `SliceRead` at index 1 (`addr = 3`), leaving `addr = 2` untouched:
`sorted_demo(x) =
  let p0 = alloc(x);
  let p1 = alloc(x + 1);
  let _  = write(p1, x + 2);
  let _  = write(p0, x + 3);
  let a  = read(p1);
  let b  = read(p0);
  let s  = alloc_slice(x + 4, 2);
  let _  = slice_write(s, 1, x + 5);
  (a + b) + slice_read(s, 1)`. -/
def nonvacuitySortedProgram : MutProgram Nat :=
  { functions := [{
      name := "sorted_demo"
      isMutable := true
      params := [("x", .field)]
      result := .field
      body :=
        .letValue (.bind "p0") (.alloc (.var "x"))
          (.letValue (.bind "p1") (.alloc (.binary .add (.var "x") (.literal 1)))
            (.letValue .wildcard (.write (.var "p1") (.binary .add (.var "x") (.literal 2)))
              (.letValue .wildcard (.write (.var "p0") (.binary .add (.var "x") (.literal 3)))
                (.letValue (.bind "a") (.read (.var "p1"))
                  (.letValue (.bind "b") (.read (.var "p0"))
                    (.letValue (.bind "s") (.allocSlice (.binary .add (.var "x") (.literal 4)) (.literal 2))
                      (.letValue .wildcard (.sliceWrite (.var "s") (.literal 1) (.binary .add (.var "x") (.literal 5)))
                        (.binary .add (.binary .add (.var "a") (.var "b"))
                          (.sliceRead (.var "s") (.literal 1))))))))))
    }] }

private def nvT1 : ArithExpr GF' := .add (.var 2) (.const 1)
private def nvT2 : ArithExpr GF' := .add nvT1 (.const 1)
private def nvT3 : ArithExpr GF' := .add nvT2 (.const 1)
private def nvT4 : ArithExpr GF' := .add nvT3 (.const 1)
private def nvT5 : ArithExpr GF' := .add nvT4 (.const 1)
private def nvT6 : ArithExpr GF' := .add nvT5 (.const 1)
private def nvT7 : ArithExpr GF' := .add nvT6 (.const 1)
private def nvOrigT10 : ArithExpr GF' := .add (.var 29) (.const 1)
private def nvSortT10 : ArithExpr GF' := .add (.var 11) (.const 1)

private def nvOrigOpAlloc0 : RamOp GF' :=
  { kind := .alloc, width := 1, address := .var 3, prevTs := .const 0, curTs := nvT1,
    oldValue := ⟨.field, []⟩, newValue := ⟨.field, [.var 0]⟩, enable := .const 1 }
private def nvOrigOpAlloc1 : RamOp GF' :=
  { kind := .alloc, width := 1, address := .var 4, prevTs := .const 0, curTs := nvT2,
    oldValue := ⟨.field, []⟩, newValue := ⟨.field, [.add (.var 0) (.const 1)]⟩, enable := .const 1 }
private def nvOrigOpW1 : RamOp GF' :=
  { kind := .write, width := 1, address := .var 4, prevTs := .var 6, curTs := nvT3,
    oldValue := ⟨.field, [.var 5]⟩, newValue := ⟨.field, [.add (.var 0) (.const 2)]⟩, enable := .const 1 }
private def nvOrigOpW0 : RamOp GF' :=
  { kind := .write, width := 1, address := .var 3, prevTs := .var 11, curTs := nvT4,
    oldValue := ⟨.field, [.var 10]⟩, newValue := ⟨.field, [.add (.var 0) (.const 3)]⟩, enable := .const 1 }
private def nvOrigOpR1 : RamOp GF' :=
  { kind := .read, width := 1, address := .var 4, prevTs := .var 16, curTs := nvT5,
    oldValue := ⟨.field, [.var 15]⟩, newValue := ⟨.field, [.var 15]⟩, enable := .const 1 }
private def nvOrigOpR0 : RamOp GF' :=
  { kind := .read, width := 1, address := .var 3, prevTs := .var 21, curTs := nvT6,
    oldValue := ⟨.field, [.var 20]⟩, newValue := ⟨.field, [.var 20]⟩, enable := .const 1 }
private def nvOrigOpSlice : SliceInitOp GF' :=
  { width := 1, tIn := nvT7, len := .const 2,
    init := ⟨.field, [.add (.var 0) (.const 4)]⟩, base := .var 28, tOut := .var 29, enable := .var 26 }
private def nvOrigOpSW : RamOp GF' :=
  { kind := .write, width := 1, address := .add (.var 28) (.const 1), prevTs := .var 37,
    curTs := .var 29, oldValue := ⟨.field, [.var 36]⟩,
    newValue := ⟨.field, [.add (.var 0) (.const 5)]⟩, enable := .const 1 }
private def nvOrigOpSR : RamOp GF' :=
  { kind := .read, width := 1, address := .add (.var 28) (.const 1), prevTs := .var 48,
    curTs := nvOrigT10, oldValue := ⟨.field, [.var 47]⟩,
    newValue := ⟨.field, [.var 47]⟩, enable := .const 1 }

private def nvOrigChkW1 : TsRangeCheck GF' := ⟨nvT3, .var 6, [7, 8, 9], .const 1⟩
private def nvOrigChkW0 : TsRangeCheck GF' := ⟨nvT4, .var 11, [12, 13, 14], .const 1⟩
private def nvOrigChkR1 : TsRangeCheck GF' := ⟨nvT5, .var 16, [17, 18, 19], .const 1⟩
private def nvOrigChkR0 : TsRangeCheck GF' := ⟨nvT6, .var 21, [22, 23, 24], .const 1⟩
private def nvOrigChkSW : TsRangeCheck GF' := ⟨.var 29, .var 37, [38, 39, 40], .const 1⟩
private def nvOrigChkSR : TsRangeCheck GF' := ⟨nvOrigT10, .var 48, [49, 50, 51], .const 1⟩

private def nvOrigRcW1 : Range48Check GF' := ⟨.const 1, [30, 31, 32], .const 1⟩
private def nvOrigRcW2 : Range48Check GF' := ⟨.sub (.sub (.const 2) (.const 1)) (.const 1), [33, 34, 35], .const 1⟩
private def nvOrigRcR1 : Range48Check GF' := ⟨.const 1, [41, 42, 43], .const 1⟩
private def nvOrigRcR2 : Range48Check GF' := ⟨.sub (.sub (.const 2) (.const 1)) (.const 1), [44, 45, 46], .const 1⟩

private def nvOrigChip : MutChip GF' :=
  { name := "sorted_demo"
    isMutable := true
    inputs := [⟨.field, [0]⟩]
    output := ⟨.field, [.var 1]⟩
    tIn := some 2
    tOut := some (.add nvOrigT10 (.const 1))
    numVars := 52
    constraints := [
      -- alloc p0 + let
      .mul (.const 1) (.sub (.const 1) (.const 1)),
      .mul (.const 1) (.sub (.const 1) (.const 1)),
      -- alloc p1 + let
      .mul (.const 1) (.sub (.const 1) (.const 1)),
      .mul (.const 1) (.sub (.const 1) (.const 1)),
      -- write p1 + let
      .mul (.const 1) (.sub (.const 1) (.const 1)),
      .mul (.const 1) (Compiler.tsDiffPoly nvT3 (.var 6) 7 8 9),
      .mul (.const 1) (.sub (.const 1) (.const 1)),
      -- write p0 + let
      .mul (.const 1) (.sub (.const 1) (.const 1)),
      .mul (.const 1) (Compiler.tsDiffPoly nvT4 (.var 11) 12 13 14),
      .mul (.const 1) (.sub (.const 1) (.const 1)),
      -- read p1 + let
      .mul (.const 1) (.sub (.const 1) (.const 1)),
      .mul (.const 1) (Compiler.tsDiffPoly nvT5 (.var 16) 17 18 19),
      .mul (.const 1) (.sub (.const 1) (.const 1)),
      -- read p0 + let
      .mul (.const 1) (.sub (.const 1) (.const 1)),
      .mul (.const 1) (Compiler.tsDiffPoly nvT6 (.var 21) 22 23 24),
      .mul (.const 1) (.sub (.const 1) (.const 1)),
      -- alloc_slice + let
      .mul (.const 1) (.sub (.const 1) (.const 1)),
      .mul (.var 25) (.sub (.var 25) (.const 1)),
      .mul (.const 1) (.mul (.var 25) (.const 2)),
      .sub (.var 26) (.mul (.const 1) (.sub (.const 1) (.var 25))),
      .mul (.var 26) (.sub (.var 26) (.const 1)),
      .mul (.var 26) (.sub (.const 1) (.mul (.const 2) (.var 27))),
      .mul (.sub (.const 1) (.var 26)) (.var 28),
      .mul (.sub (.const 1) (.var 26)) (.sub (.var 29) nvT7),
      .mul (.var 26) (.sub (.sub (.var 29) nvT7) (.const 2)),
      .mul (.const 1) (.sub (.const 1) (.const 1)),
      -- slice_write + let
      .mul (.const 1) (.sub (.const 1) (.const 1)),
      .mul (.const 1) (Compiler.range48Poly (.const 1) 30 31 32),
      .mul (.const 1) (.sub (.const 1) (.const 1)),
      .mul (.const 1) (Compiler.range48Poly (.sub (.sub (.const 2) (.const 1)) (.const 1)) 33 34 35),
      .mul (.const 1) (.sub (.const 1) (.const 1)),
      .mul (.const 1) (Compiler.tsDiffPoly (.var 29) (.var 37) 38 39 40),
      .mul (.const 1) (.sub (.const 1) (.const 1)),
      -- slice_read
      .mul (.const 1) (.sub (.const 1) (.const 1)),
      .mul (.const 1) (Compiler.range48Poly (.const 1) 41 42 43),
      .mul (.const 1) (.sub (.const 1) (.const 1)),
      .mul (.const 1) (Compiler.range48Poly (.sub (.sub (.const 2) (.const 1)) (.const 1)) 44 45 46),
      .mul (.const 1) (.sub (.const 1) (.const 1)),
      .mul (.const 1) (Compiler.tsDiffPoly nvOrigT10 (.var 48) 49 50 51),
      -- output = (a + b) + c
      .mul (.const 1) (.sub (.var 1) (.add (.add (.var 15) (.var 20)) (.var 47)))
    ]
    sends := []
    memory := []
    ramOps := [nvOrigOpAlloc0, nvOrigOpAlloc1, nvOrigOpW1, nvOrigOpW0, nvOrigOpR1, nvOrigOpR0,
      nvOrigOpSW, nvOrigOpSR]
    tsChecks := [nvOrigChkW1, nvOrigChkW0, nvOrigChkR1, nvOrigChkR0, nvOrigChkSW, nvOrigChkSR]
    rangeChecks := [nvOrigRcW1, nvOrigRcW2, nvOrigRcR1, nvOrigRcR2]
    sliceInits := [nvOrigOpSlice]
    events := [.ram nvOrigOpAlloc0, .ram nvOrigOpAlloc1, .ram nvOrigOpW1, .ram nvOrigOpW0,
      .ram nvOrigOpR1, .ram nvOrigOpR0, .sliceInit nvOrigOpSlice, .ram nvOrigOpSW, .ram nvOrigOpSR] }

private def nvOrigSys : MutSystem GF' := ⟨[nvOrigChip], [], [], [], false⟩

/-- Variable-role assignment stripping ALL 27 Spice-only columns (`6 × tPrev + 18 × limbs + 3 × oldVal`)
and compacting the 25 kept columns to `[0..24]`. -/
private def nvRole : Var → SortedVarRole GF'
  | 0 => .kept 0
  | 1 => .kept 1
  | 2 => .kept 2
  | 3 => .kept 3
  | 4 => .kept 4
  | 5 => .spiceOldVal (.const 1) nvT3 0
  | 6 => .spicePrevTs (.const 1) nvT3
  | 7 => .spiceLimb0 (.const 1) nvT3
  | 8 => .spiceLimb1 (.const 1) nvT3
  | 9 => .spiceLimb2 (.const 1) nvT3
  | 10 => .spiceOldVal (.const 1) nvT4 0
  | 11 => .spicePrevTs (.const 1) nvT4
  | 12 => .spiceLimb0 (.const 1) nvT4
  | 13 => .spiceLimb1 (.const 1) nvT4
  | 14 => .spiceLimb2 (.const 1) nvT4
  | 15 => .kept 5
  | 16 => .spicePrevTs (.const 1) nvT5
  | 17 => .spiceLimb0 (.const 1) nvT5
  | 18 => .spiceLimb1 (.const 1) nvT5
  | 19 => .spiceLimb2 (.const 1) nvT5
  | 20 => .kept 6
  | 21 => .spicePrevTs (.const 1) nvT6
  | 22 => .spiceLimb0 (.const 1) nvT6
  | 23 => .spiceLimb1 (.const 1) nvT6
  | 24 => .spiceLimb2 (.const 1) nvT6
  | 25 => .kept 7
  | 26 => .kept 8
  | 27 => .kept 9
  | 28 => .kept 10
  | 29 => .kept 11
  | 30 => .kept 12
  | 31 => .kept 13
  | 32 => .kept 14
  | 33 => .kept 15
  | 34 => .kept 16
  | 35 => .kept 17
  | 36 => .spiceOldVal (.const 1) (.var 11) 0
  | 37 => .spicePrevTs (.const 1) (.var 11)
  | 38 => .spiceLimb0 (.const 1) (.var 11)
  | 39 => .spiceLimb1 (.const 1) (.var 11)
  | 40 => .spiceLimb2 (.const 1) (.var 11)
  | 41 => .kept 18
  | 42 => .kept 19
  | 43 => .kept 20
  | 44 => .kept 21
  | 45 => .kept 22
  | 46 => .kept 23
  | 47 => .kept 24
  | 48 => .spicePrevTs (.const 1) nvSortT10
  | 49 => .spiceLimb0 (.const 1) nvSortT10
  | 50 => .spiceLimb1 (.const 1) nvSortT10
  | 51 => .spiceLimb2 (.const 1) nvSortT10
  | _ => .kept 0

private def nvSortOpAlloc0 : SortedRamOp GF' :=
  { kind := .alloc, width := 1, address := .var 3, curTs := nvT1,
    value := ⟨.field, [.var 0]⟩, enable := .const 1 }
private def nvSortOpAlloc1 : SortedRamOp GF' :=
  { kind := .alloc, width := 1, address := .var 4, curTs := nvT2,
    value := ⟨.field, [.add (.var 0) (.const 1)]⟩, enable := .const 1 }
private def nvSortOpW1 : SortedRamOp GF' :=
  { kind := .write, width := 1, address := .var 4, curTs := nvT3,
    value := ⟨.field, [.add (.var 0) (.const 2)]⟩, enable := .const 1 }
private def nvSortOpW0 : SortedRamOp GF' :=
  { kind := .write, width := 1, address := .var 3, curTs := nvT4,
    value := ⟨.field, [.add (.var 0) (.const 3)]⟩, enable := .const 1 }
private def nvSortOpR1 : SortedRamOp GF' :=
  { kind := .read, width := 1, address := .var 4, curTs := nvT5,
    value := ⟨.field, [.var 5]⟩, enable := .const 1 }
private def nvSortOpR0 : SortedRamOp GF' :=
  { kind := .read, width := 1, address := .var 3, curTs := nvT6,
    value := ⟨.field, [.var 6]⟩, enable := .const 1 }
private def nvSortOpSlice : SliceInitOp GF' :=
  { width := 1, tIn := nvT7, len := .const 2,
    init := ⟨.field, [.add (.var 0) (.const 4)]⟩, base := .var 10, tOut := .var 11, enable := .var 8 }
private def nvSortOpSW : SortedRamOp GF' :=
  { kind := .write, width := 1, address := .add (.var 10) (.const 1), curTs := .var 11,
    value := ⟨.field, [.add (.var 0) (.const 5)]⟩, enable := .const 1 }
private def nvSortOpSR : SortedRamOp GF' :=
  { kind := .read, width := 1, address := .add (.var 10) (.const 1), curTs := nvSortT10,
    value := ⟨.field, [.var 24]⟩, enable := .const 1 }

private def nvSortRcW1 : Range48Check GF' := ⟨.const 1, [12, 13, 14], .const 1⟩
private def nvSortRcW2 : Range48Check GF' := ⟨.sub (.sub (.const 2) (.const 1)) (.const 1), [15, 16, 17], .const 1⟩
private def nvSortRcR1 : Range48Check GF' := ⟨.const 1, [18, 19, 20], .const 1⟩
private def nvSortRcR2 : Range48Check GF' := ⟨.sub (.sub (.const 2) (.const 1)) (.const 1), [21, 22, 23], .const 1⟩

private def nvSortedChip : SortedMutChip GF' :=
  { name := "sorted_demo"
    isMutable := true
    inputs := [⟨.field, [0]⟩]
    output := ⟨.field, [.var 1]⟩
    tIn := some 2
    tOut := some (.add nvSortT10 (.const 1))
    numVars := 25
    constraints := [
      .mul (.const 1) (.sub (.const 1) (.const 1)),
      .mul (.var 7) (.sub (.var 7) (.const 1)),
      .mul (.const 1) (.mul (.var 7) (.const 2)),
      .sub (.var 8) (.mul (.const 1) (.sub (.const 1) (.var 7))),
      .mul (.var 8) (.sub (.var 8) (.const 1)),
      .mul (.var 8) (.sub (.const 1) (.mul (.const 2) (.var 9))),
      .mul (.sub (.const 1) (.var 8)) (.var 10),
      .mul (.sub (.const 1) (.var 8)) (.sub (.var 11) nvT7),
      .mul (.var 8) (.sub (.sub (.var 11) nvT7) (.const 2)),
      .mul (.const 1) (Compiler.range48Poly (.const 1) 12 13 14),
      .mul (.const 1) (Compiler.range48Poly (.sub (.sub (.const 2) (.const 1)) (.const 1)) 15 16 17),
      .mul (.const 1) (Compiler.range48Poly (.const 1) 18 19 20),
      .mul (.const 1) (Compiler.range48Poly (.sub (.sub (.const 2) (.const 1)) (.const 1)) 21 22 23),
      .mul (.const 1) (.sub (.var 1) (.add (.add (.var 5) (.var 6)) (.var 24)))
    ]
    sends := []
    memory := []
    ramOps := [nvSortOpAlloc0, nvSortOpAlloc1, nvSortOpW1, nvSortOpW0, nvSortOpR1, nvSortOpR0,
      nvSortOpSW, nvSortOpSR]
    rangeChecks := [nvSortRcW1, nvSortRcW2, nvSortRcR1, nvSortRcR2]
    sliceInits := [nvSortOpSlice]
    events := [.ram nvSortOpAlloc0, .ram nvSortOpAlloc1, .ram nvSortOpW1, .ram nvSortOpW0,
      .ram nvSortOpR1, .ram nvSortOpR0, .sliceInit nvSortOpSlice, .ram nvSortOpSW, .ram nvSortOpSR] }

private def nvSortedSys : SortedMutSystem GF' := ⟨[nvSortedChip], [], [], [], false⟩

private def nvCallableId : String → Nat
  | "sorted_demo" => 0
  | _ => 1

private def nvRootClaim : Telescoping.CallClaim (MutCallPayload GF') GF' :=
  ⟨("sorted_demo", [⟨.field, [10]⟩], ⟨.field, [40]⟩), 0, 11⟩

private def nvFnRow : Nat → GF'
  | 0 => 10
  | 1 => 40
  | 2 => 0
  | 3 => 0
  | 4 => 1
  | 5 => 12
  | 6 => 13
  | 7 => 0
  | 8 => 1
  | 9 => (2 : GF')⁻¹
  | 10 => 2
  | 11 => 9
  | 12 => 1
  | 18 => 1
  | 24 => 15
  | 25 => 1
  | _ => 0

private def nvFnTrace : CircuitTrace GF' :=
  { height := 1, mainRow := fun _ => nvFnRow, prepRow := fun _ _ => 0 }

/-- 11-row `<MEM_TRACE:1>` trace sorted by `(addr, ts)`:
- `addr=0`: `(ts=1, alloc, 10)`, `(ts=4, write, 13, d0=2)`, `(ts=6, read, 13, d0=1)`
- `addr=1`: `(ts=2, alloc, 11)`, `(ts=3, write, 12, d0=0)`, `(ts=5, read, 12, d0=1)`
- `addr=2`: `(ts=7, alloc, 14)` (from `<SLICE_INIT:1>`)
- `addr=3`: `(ts=8, alloc, 14)` (from `<SLICE_INIT:1>`), `(ts=9, write, 15, d0=0)`, `(ts=10, read, 15, d0=0)`
- Row 10: all-zero inactive padding row. -/
private def nvMemRow : Nat → Nat → GF'
  | 0  => fun | 0 => 1 | 1 => 0 | 2 => 1  | 7 => 10 | _ => 0
  | 1  => fun | 0 => 1 | 1 => 0 | 2 => 4  | 4 => 1 | 5 => 2 | 7 => 13 | _ => 0
  | 2  => fun | 0 => 1 | 1 => 0 | 2 => 6  | 3 => 1 | 5 => 1 | 7 => 13 | _ => 0
  | 3  => fun | 0 => 1 | 1 => 1 | 2 => 2  | 7 => 11 | _ => 0
  | 4  => fun | 0 => 1 | 1 => 1 | 2 => 3  | 4 => 1 | 7 => 12 | _ => 0
  | 5  => fun | 0 => 1 | 1 => 1 | 2 => 5  | 3 => 1 | 5 => 1 | 7 => 12 | _ => 0
  | 6  => fun | 0 => 1 | 1 => 2 | 2 => 7  | 7 => 14 | _ => 0
  | 7  => fun | 0 => 1 | 1 => 3 | 2 => 8  | 7 => 14 | _ => 0
  | 8  => fun | 0 => 1 | 1 => 3 | 2 => 9  | 4 => 1 | 7 => 15 | _ => 0
  | 9  => fun | 0 => 1 | 1 => 3 | 2 => 10 | 3 => 1 | 7 => 15 | _ => 0
  | _  => fun _ => 0

private def nvMemTrace : CircuitTrace GF' :=
  { height := 11, mainRow := nvMemRow, prepRow := fun _ _ => 0 }

private def nvSliceRow : Nat → Nat → GF'
  | 0 => fun | 0 => 1 | 1 => 1 | 3 => 2 | 4 => 2 | 5 => 7 | 6 => 1 | 7 => 14 | _ => 0
  | 1 => fun | 0 => 1 | 2 => 1 | 3 => 3 | 4 => 1 | 5 => 8 | 7 => 14 | _ => 0
  | _ => fun _ => 0

private def nvSliceTrace : CircuitTrace GF' :=
  { height := 2, mainRow := nvSliceRow, prepRow := fun _ _ => 0 }

private def nvRange16Trace : CircuitTrace GF' :=
  { height := range16Height
    mainRow := fun r _ => match r with | 0 => 19 | 1 => 4 | 2 => 1 | _ => 0
    prepRow := fun r _ => (r : GF') }

private def nvSortedTraces : SortedMutSystemTraces GF' :=
  { fnTraces := [nvFnTrace]
    tblTraces := []
    romTraces := []
    memTraces := [nvMemTrace]
    sliceInitTraces := [nvSliceTrace]
    range16Trace := nvRange16Trace }

private theorem nv_lowerFixedTables_nil : lowerFixedTables (F := GF') [] 2 = [] := by
  simp [lowerFixedTables, MultiStarkSpec.groupFixedMaps]

private theorem nv_sorted_name_ne_sliceInit (w : Nat) : "sorted_demo" ≠ sliceInitChannel w := by
  intro h
  have hhd := congrArg (fun s : String => s.toList.head?) h
  have hsi : (sliceInitChannel w).toList.head? = some '<' := by
    simp [sliceInitChannel, String.toList_append]; left; rfl
  rw [hsi] at hhd; simp at hhd

private theorem nv_orig_tc : typecheck (nonvacuitySortedProgram.toField GF') = .ok () := by
  have hdecls : checkMutDeclarations ([] : MutDeclarations) = .ok () := rfl
  have h1 : ("p0" == "x") = false := rfl
  have h2 : ("p1" == "x") = false := rfl
  have h3 : ("p1" == "p0") = false := rfl
  have h4 : ("a" == "x") = false := rfl
  have h5 : ("a" == "p0") = false := rfl
  have h6 : ("a" == "p1") = false := rfl
  have h7 : ("b" == "x") = false := rfl
  have h8 : ("b" == "p0") = false := rfl
  have h9 : ("b" == "p1") = false := rfl
  have h10 : ("b" == "a") = false := rfl
  have h11 : ("s" == "x") = false := rfl
  have h12 : ("s" == "a") = false := rfl
  have h13 : ("s" == "b") = false := rfl
  simp only [nonvacuitySortedProgram, MutProgram.toField, MutProgram.map, MutFunction.map,
    MutExpr.map, MutPattern.map, typecheck, hdecls, checkTables, findDuplicate, checkFunction,
    MutTy.checkNames, inferType, checkPattern, patternTypes, requireType,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    bind, Except.bind, pure, Except.pure, Except.mapError,
    List.map_cons, List.map_nil, List.forIn_cons, List.forIn_nil, List.find?_cons,
    List.cons_append, List.nil_append, List.any_cons, List.any_nil, List.elem_eq_mem,
    List.mem_cons, List.not_mem_nil, or_false, beq_self_eq_true, bne_self_eq_false,
    Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte, decide_true, decide_false,
    not_true_eq_false, not_false_eq_true, eq_self]

private theorem nv_orig_wf : nvOrigChip.wellFormed = true := by
  have hEv : MutEvent.listInBounds 52 nvOrigChip.events = true := by
    simp only [nvOrigChip, nvOrigOpAlloc0, nvOrigOpAlloc1, nvOrigOpW1, nvOrigOpW0, nvOrigOpR1,
      nvOrigOpR0, nvOrigOpSlice, nvOrigOpSW, nvOrigOpSR, nvT1, nvT2, nvT3, nvT4, nvT5, nvT6,
      nvT7, nvOrigT10, MutEvent.listInBounds_cons, MutEvent.listInBounds_nil, MutEvent.inBounds,
      RamOp.inBounds, SliceInitOp.inBounds, ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
      List.all_cons, List.all_nil, Bool.and_true, Bool.true_and]
    decide
  rw [MutChip.wellFormed]
  change ((((((((((_ && _) && _) && _) && _) && _) && _) && _) && _) && _) &&
    MutEvent.listInBounds 52 nvOrigChip.events) = true
  rw [hEv]
  simp only [nvOrigChip, nvOrigOpAlloc0, nvOrigOpAlloc1, nvOrigOpW1,
    nvOrigOpW0, nvOrigOpR1, nvOrigOpR0, nvOrigOpSlice, nvOrigOpSW, nvOrigOpSR, nvOrigChkW1,
    nvOrigChkW0, nvOrigChkR1, nvOrigChkR0, nvOrigChkSW, nvOrigChkSR, nvOrigRcW1, nvOrigRcW2,
    nvOrigRcR1, nvOrigRcR2, nvT1, nvT2, nvT3, nvT4, nvT5, nvT6, nvT7, nvOrigT10,
    Compiler.tsDiffPoly, Compiler.range48Poly, RamOp.inBounds, SliceInitOp.inBounds,
    TsRangeCheck.inBounds, Range48Check.inBounds, ArithExpr.inBounds,
    Scalar.Circuit.ArithExpr.inBounds, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.all_cons, List.all_nil, Bool.and_true, Bool.true_and]
  decide

private theorem nv_orig_lower :
    Compiler.lowerFunction (nonvacuitySortedProgram.toField GF')
      { name := "sorted_demo", isMutable := true, params := [("x", .field)], result := .field,
        body :=
          .letValue (.bind "p0") (.alloc (.var "x"))
            (.letValue (.bind "p1") (.alloc (.binary .add (.var "x") (.literal 1)))
              (.letValue .wildcard (.write (.var "p1") (.binary .add (.var "x") (.literal 2)))
                (.letValue .wildcard (.write (.var "p0") (.binary .add (.var "x") (.literal 3)))
                  (.letValue (.bind "a") (.read (.var "p1"))
                    (.letValue (.bind "b") (.read (.var "p0"))
                      (.letValue (.bind "s") (.allocSlice (.binary .add (.var "x") (.literal 4)) (.literal 2))
                        (.letValue .wildcard (.sliceWrite (.var "s") (.literal 1) (.binary .add (.var "x") (.literal 5)))
                          (.binary .add (.binary .add (.var "a") (.var "b"))
                            (.sliceRead (.var "s") (.literal 1)))))))))) } = .ok nvOrigChip := by
  have hlayF : MutDeclarations.layout [] .field = .ok .field := by
    simp [MutDeclarations.layout, MutDeclarations.expand, MutTy.checkNames, MutTy.layoutWith,
      bind, Except.bind, pure, Except.pure]
  have h1 : ("p0" == "x") = false := rfl
  have h2 : ("p1" == "x") = false := rfl
  have h3 : ("p1" == "p0") = false := rfl
  have h4 : ("a" == "x") = false := rfl
  have h5 : ("a" == "p0") = false := rfl
  have h6 : ("a" == "p1") = false := rfl
  have h7 : ("b" == "x") = false := rfl
  have h8 : ("b" == "p0") = false := rfl
  have h9 : ("b" == "p1") = false := rfl
  have h10 : ("b" == "a") = false := rfl
  have h11 : ("s" == "x") = false := rfl
  have h12 : ("s" == "a") = false := rfl
  have h13 : ("s" == "b") = false := rfl
  unfold Compiler.lowerFunction
  simp only [↓reduceIte, StateT.run, bind, Except.bind, StateT.bind, StateT.pure, pure,
    Except.pure, Compiler.freshValues, Compiler.freshValue, Compiler.freshWords,
    Compiler.fresh, Compiler.getLayout, Compiler.validateValues, Compiler.validateValue,
    Compiler.validate, Compiler.lowerExpr, Compiler.lowerPattern, Compiler.asField,
    Compiler.constrainValue, Compiler.constrainWords, Compiler.constrain, Compiler.guarded,
    Compiler.boolean, Compiler.emitRamOp, Compiler.emitTsCheck, Compiler.emitRange48,
    Compiler.emitRangeCheck, Compiler.emitSliceInit,
    nonvacuitySortedProgram, MutProgram.toField, MutProgram.map, MutFunction.map,
    MutExpr.map, hlayF, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    MutLayout.width, Except.mapError, liftM, monadLift, MonadLift.monadLift, StateT.lift,
    get, getThe, MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, List.range',
    List.zip_cons_cons, List.zip_nil_right, List.find?_cons, List.cons_append,
    List.nil_append, List.length_cons, List.length_nil, beq_self_eq_true, eq_self,
    Bool.false_eq_true, Bool.not_true, ne_eq, not_true_eq_false,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    MutWireValue.map, MutWireValue.field, MutWireValue.mutPtr, MutWireValue.mutSlice,
    MutWireValue.tuple, Array.toList_push,
    nvOrigChip, nvOrigOpAlloc0, nvOrigOpAlloc1, nvOrigOpW1, nvOrigOpW0, nvOrigOpR1,
    nvOrigOpR0, nvOrigOpSlice, nvOrigOpSW, nvOrigOpSR, nvOrigChkW1, nvOrigChkW0, nvOrigChkR1,
    nvOrigChkR0, nvOrigChkSW, nvOrigChkSR, nvOrigRcW1, nvOrigRcW2, nvOrigRcR1, nvOrigRcR2,
    nvT1, nvT2, nvT3, nvT4, nvT5, nvT6, nvT7, nvOrigT10]

private theorem nv_orig_compiled :
    compile (nonvacuitySortedProgram.toField GF') = .ok nvOrigSys := by
  unfold compile
  rw [nv_orig_tc]
  have henums : (nonvacuitySortedProgram.toField GF').enums = [] := rfl
  have hfuns : (nonvacuitySortedProgram.toField GF').functions =
      [{ name := "sorted_demo", isMutable := true, params := [("x", .field)], result := .field,
         body :=
           .letValue (.bind "p0") (.alloc (.var "x"))
             (.letValue (.bind "p1") (.alloc (.binary .add (.var "x") (.literal 1)))
               (.letValue .wildcard (.write (.var "p1") (.binary .add (.var "x") (.literal 2)))
                 (.letValue .wildcard (.write (.var "p0") (.binary .add (.var "x") (.literal 3)))
                   (.letValue (.bind "a") (.read (.var "p1"))
                     (.letValue (.bind "b") (.read (.var "p0"))
                       (.letValue (.bind "s") (.allocSlice (.binary .add (.var "x") (.literal 4)) (.literal 2))
                         (.letValue .wildcard (.sliceWrite (.var "s") (.literal 1) (.binary .add (.var "x") (.literal 5)))
                           (.binary .add (.binary .add (.var "a") (.var "b"))
                             (.sliceRead (.var "s") (.literal 1)))))))))) }] := by
    simp [nonvacuitySortedProgram, MutProgram.toField, MutProgram.map, MutFunction.map,
      MutExpr.map, MutPattern.map]
  rw [henums, hfuns]
  simp only [Except.mapError, bind, Except.bind, pure, Except.pure,
    List.forIn_nil, List.mapM_cons, List.mapM_nil, nv_orig_lower,
    checkMutChips, List.not_mem_nil, ↓reduceIte, nv_orig_wf, Bool.not_true, Bool.false_eq_true]
  rfl

private theorem nv_entry_ok : checkEntry (nonvacuitySortedProgram.toField GF') "sorted_demo" = .ok () := by
  have hlayF : MutDeclarations.layout [] .field = .ok .field := by
    simp [MutDeclarations.layout, MutDeclarations.expand, MutTy.checkNames, MutTy.layoutWith,
      bind, Except.bind, pure, Except.pure]
  rw [checkEntry_ok]
  refine ⟨⟨[("x", .field)], .field, true⟩,
    by simp [nonvacuitySortedProgram, MutProgram.toField, MutProgram.map, MutFunction.map,
      MutProgram.findSignature?, MutProgram.findFunction?], ?_⟩
  intro ty hty
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hty
  subst hty
  simp [MutTy.pointerFree, nonvacuitySortedProgram, MutProgram.toField, MutProgram.map,
    hlayF, MutLayout.pointerFree]

private theorem nv_system_link : SortedSystemLink nvOrigSys nvSortedSys := by
  have hOpAlloc0 : SortedRamOpLink nvRole nvOrigOpAlloc0 nvSortOpAlloc0 :=
    { kindEq := rfl, widthEq := rfl,
      addrKept := rfl, addrEq := rfl,
      curTsKept := rfl, curTsEq := rfl,
      enableKept := rfl, enableEq := rfl,
      valTypeEq := rfl,
      valKept := fun e he => by simp [nvOrigOpAlloc0] at he; subst he; rfl,
      valEq := rfl,
      allocSpec := fun _ => ⟨rfl, rfl⟩
      readSpec := fun h => (nomatch h)
      writeSpec := fun h => (nomatch h) }
  have hOpAlloc1 : SortedRamOpLink nvRole nvOrigOpAlloc1 nvSortOpAlloc1 :=
    { kindEq := rfl, widthEq := rfl,
      addrKept := rfl, addrEq := rfl,
      curTsKept := rfl, curTsEq := rfl,
      enableKept := rfl, enableEq := rfl,
      valTypeEq := rfl,
      valKept := fun e he => by simp [nvOrigOpAlloc1] at he; subst he; rfl,
      valEq := rfl,
      allocSpec := fun _ => ⟨rfl, rfl⟩
      readSpec := fun h => (nomatch h)
      writeSpec := fun h => (nomatch h) }
  have hOpW1 : SortedRamOpLink nvRole nvOrigOpW1 nvSortOpW1 :=
    { kindEq := rfl, widthEq := rfl,
      addrKept := rfl, addrEq := rfl,
      curTsKept := rfl, curTsEq := rfl,
      enableKept := rfl, enableEq := rfl,
      valTypeEq := rfl,
      valKept := fun e he => by simp [nvOrigOpW1] at he; subst he; rfl,
      valEq := rfl,
      allocSpec := fun h => (nomatch h)
      readSpec := fun h => (nomatch h)
      writeSpec := fun _ => ⟨⟨6, rfl, rfl⟩, rfl, fun j hj => by
        have hj0 : j = 0 := by simp [nvOrigOpW1] at hj; omega
        subst hj0; exact ⟨5, rfl, rfl⟩⟩ }
  have hOpW0 : SortedRamOpLink nvRole nvOrigOpW0 nvSortOpW0 :=
    { kindEq := rfl, widthEq := rfl,
      addrKept := rfl, addrEq := rfl,
      curTsKept := rfl, curTsEq := rfl,
      enableKept := rfl, enableEq := rfl,
      valTypeEq := rfl,
      valKept := fun e he => by simp [nvOrigOpW0] at he; subst he; rfl,
      valEq := rfl,
      allocSpec := fun h => (nomatch h)
      readSpec := fun h => (nomatch h)
      writeSpec := fun _ => ⟨⟨11, rfl, rfl⟩, rfl, fun j hj => by
        have hj0 : j = 0 := by simp [nvOrigOpW0] at hj; omega
        subst hj0; exact ⟨10, rfl, rfl⟩⟩ }
  have hOpR1 : SortedRamOpLink nvRole nvOrigOpR1 nvSortOpR1 :=
    { kindEq := rfl, widthEq := rfl,
      addrKept := rfl, addrEq := rfl,
      curTsKept := rfl, curTsEq := rfl,
      enableKept := rfl, enableEq := rfl,
      valTypeEq := rfl,
      valKept := fun e he => by simp [nvOrigOpR1] at he; subst he; rfl,
      valEq := rfl,
      allocSpec := fun h => (nomatch h)
      readSpec := fun _ => ⟨⟨16, rfl, rfl⟩, rfl⟩
      writeSpec := fun h => (nomatch h) }
  have hOpR0 : SortedRamOpLink nvRole nvOrigOpR0 nvSortOpR0 :=
    { kindEq := rfl, widthEq := rfl,
      addrKept := rfl, addrEq := rfl,
      curTsKept := rfl, curTsEq := rfl,
      enableKept := rfl, enableEq := rfl,
      valTypeEq := rfl,
      valKept := fun e he => by simp [nvOrigOpR0] at he; subst he; rfl,
      valEq := rfl,
      allocSpec := fun h => (nomatch h)
      readSpec := fun _ => ⟨⟨21, rfl, rfl⟩, rfl⟩
      writeSpec := fun h => (nomatch h) }
  have hOpSW : SortedRamOpLink nvRole nvOrigOpSW nvSortOpSW :=
    { kindEq := rfl, widthEq := rfl,
      addrKept := rfl, addrEq := rfl,
      curTsKept := rfl, curTsEq := rfl,
      enableKept := rfl, enableEq := rfl,
      valTypeEq := rfl,
      valKept := fun e he => by simp [nvOrigOpSW] at he; subst he; rfl,
      valEq := rfl,
      allocSpec := fun h => (nomatch h)
      readSpec := fun h => (nomatch h)
      writeSpec := fun _ => ⟨⟨37, rfl, rfl⟩, rfl, fun j hj => by
        have hj0 : j = 0 := by simp [nvOrigOpSW] at hj; omega
        subst hj0; exact ⟨36, rfl, rfl⟩⟩ }
  have hOpSR : SortedRamOpLink nvRole nvOrigOpSR nvSortOpSR :=
    { kindEq := rfl, widthEq := rfl,
      addrKept := rfl, addrEq := rfl,
      curTsKept := rfl, curTsEq := rfl,
      enableKept := rfl, enableEq := rfl,
      valTypeEq := rfl,
      valKept := fun e he => by simp [nvOrigOpSR] at he; subst he; rfl,
      valEq := rfl,
      allocSpec := fun h => (nomatch h)
      readSpec := fun _ => ⟨⟨48, rfl, rfl⟩, rfl⟩
      writeSpec := fun h => (nomatch h) }
  have hSiKept : sliceInitUsesKept nvRole nvOrigOpSlice :=
    ⟨rfl, rfl, rfl, rfl, rfl, fun e he => by simp [nvOrigOpSlice] at he; subst he; rfl⟩
  have hChipLink : SortedChipLinkWithRole nvRole nvOrigChip nvSortedChip :=
    { nameEq := rfl
      mutEq := rfl
      inputsKept := fun w hw v hv => by
        simp [nvOrigChip] at hw; subst hw; simp at hv; subst hv; exact ⟨0, rfl⟩
      inputsEq := rfl
      outputKept := fun e he => by simp [nvOrigChip] at he; subst he; rfl
      outputEq := rfl
      tInMatch := rfl
      tOutMatch := ⟨rfl, rfl⟩
      constraintsLink := by
        intro c hc
        simp only [nvOrigChip, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl ⟨rfl, by simp [nvSortedChip, stripExpr]⟩
        · exact Or.inl ⟨rfl, by simp [nvSortedChip, stripExpr]⟩
        · exact Or.inl ⟨rfl, by simp [nvSortedChip, stripExpr]⟩
        · exact Or.inl ⟨rfl, by simp [nvSortedChip, stripExpr]⟩
        · exact Or.inl ⟨rfl, by simp [nvSortedChip, stripExpr]⟩
        · exact Or.inr ⟨nvOrigChkW1, by simp [nvOrigChip], 7, 8, 9, rfl, rfl⟩
        · exact Or.inl ⟨rfl, by simp [nvSortedChip, stripExpr]⟩
        · exact Or.inl ⟨rfl, by simp [nvSortedChip, stripExpr]⟩
        · exact Or.inr ⟨nvOrigChkW0, by simp [nvOrigChip], 12, 13, 14, rfl, rfl⟩
        · exact Or.inl ⟨rfl, by simp [nvSortedChip, stripExpr]⟩
        · exact Or.inl ⟨rfl, by simp [nvSortedChip, stripExpr]⟩
        · exact Or.inr ⟨nvOrigChkR1, by simp [nvOrigChip], 17, 18, 19, rfl, rfl⟩
        · exact Or.inl ⟨rfl, by simp [nvSortedChip, stripExpr]⟩
        · exact Or.inl ⟨rfl, by simp [nvSortedChip, stripExpr]⟩
        · exact Or.inr ⟨nvOrigChkR0, by simp [nvOrigChip], 22, 23, 24, rfl, rfl⟩
        · exact Or.inl ⟨rfl, by simp [nvSortedChip, stripExpr]⟩
        · exact Or.inl ⟨rfl, by simp [nvSortedChip, stripExpr]⟩
        · exact Or.inl ⟨rfl, by simp [nvSortedChip, stripExpr, nvRole]⟩
        · exact Or.inl ⟨rfl, by simp [nvSortedChip, stripExpr, nvRole]⟩
        · exact Or.inl ⟨rfl, by simp [nvSortedChip, stripExpr, nvRole]⟩
        · exact Or.inl ⟨rfl, by simp [nvSortedChip, stripExpr, nvRole]⟩
        · exact Or.inl ⟨rfl, by simp [nvSortedChip, stripExpr, nvRole]⟩
        · exact Or.inl ⟨rfl, by simp [nvSortedChip, stripExpr, nvRole]⟩
        · exact Or.inl ⟨rfl, by simp [nvSortedChip, stripExpr, nvRole, nvT7, nvT6, nvT5, nvT4, nvT3, nvT2, nvT1]⟩
        · exact Or.inl ⟨rfl, by simp [nvSortedChip, stripExpr, nvRole, nvT7, nvT6, nvT5, nvT4, nvT3, nvT2, nvT1]⟩
        · exact Or.inl ⟨rfl, by simp [nvSortedChip, stripExpr]⟩
        · exact Or.inl ⟨rfl, by simp [nvSortedChip, stripExpr]⟩
        · exact Or.inl ⟨rfl, by simp [nvSortedChip, Compiler.range48Poly, stripExpr, nvRole]⟩
        · exact Or.inl ⟨rfl, by simp [nvSortedChip, stripExpr]⟩
        · exact Or.inl ⟨rfl, by simp [nvSortedChip, Compiler.range48Poly, stripExpr, nvRole]⟩
        · exact Or.inl ⟨rfl, by simp [nvSortedChip, stripExpr]⟩
        · exact Or.inr ⟨nvOrigChkSW, by simp [nvOrigChip], 38, 39, 40, rfl, rfl⟩
        · exact Or.inl ⟨rfl, by simp [nvSortedChip, stripExpr]⟩
        · exact Or.inl ⟨rfl, by simp [nvSortedChip, stripExpr]⟩
        · exact Or.inl ⟨rfl, by simp [nvSortedChip, Compiler.range48Poly, stripExpr, nvRole]⟩
        · exact Or.inl ⟨rfl, by simp [nvSortedChip, stripExpr]⟩
        · exact Or.inl ⟨rfl, by simp [nvSortedChip, Compiler.range48Poly, stripExpr, nvRole]⟩
        · exact Or.inl ⟨rfl, by simp [nvSortedChip, stripExpr]⟩
        · exact Or.inr ⟨nvOrigChkSR, by simp [nvOrigChip], 49, 50, 51, rfl, rfl⟩
        · exact Or.inl ⟨rfl, by simp [nvSortedChip, stripExpr, nvRole]⟩
      sendsKept := fun _ h => nomatch h
      sendsEq := rfl
      memKept := fun _ h => nomatch h
      memEq := rfl
      rcKept := by
        intro rc hrc
        simp only [nvOrigChip, List.mem_cons, List.not_mem_nil, or_false] at hrc
        rcases hrc with rfl | rfl | rfl | rfl
        · exact ⟨rfl, rfl, fun v hv => by simp [nvOrigRcW1] at hv; rcases hv with rfl | rfl | rfl <;> exact ⟨_, rfl⟩⟩
        · exact ⟨rfl, rfl, fun v hv => by simp [nvOrigRcW2] at hv; rcases hv with rfl | rfl | rfl <;> exact ⟨_, rfl⟩⟩
        · exact ⟨rfl, rfl, fun v hv => by simp [nvOrigRcR1] at hv; rcases hv with rfl | rfl | rfl <;> exact ⟨_, rfl⟩⟩
        · exact ⟨rfl, rfl, fun v hv => by simp [nvOrigRcR2] at hv; rcases hv with rfl | rfl | rfl <;> exact ⟨_, rfl⟩⟩
      rcEq := rfl
      siKept := fun op hop => by simp [nvOrigChip] at hop; subst hop; exact hSiKept
      siEq := rfl
      tsChecksLink := by
        intro chk hchk
        simp only [nvOrigChip, List.mem_cons, List.not_mem_nil, or_false] at hchk
        rcases hchk with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨rfl, rfl, 6, 7, 8, 9, rfl, rfl, rfl, rfl, rfl, rfl, nvSortOpW1, by simp [nvSortedChip], by decide, rfl, rfl⟩
        · exact ⟨rfl, rfl, 11, 12, 13, 14, rfl, rfl, rfl, rfl, rfl, rfl, nvSortOpW0, by simp [nvSortedChip], by decide, rfl, rfl⟩
        · exact ⟨rfl, rfl, 16, 17, 18, 19, rfl, rfl, rfl, rfl, rfl, rfl, nvSortOpR1, by simp [nvSortedChip], by decide, rfl, rfl⟩
        · exact ⟨rfl, rfl, 21, 22, 23, 24, rfl, rfl, rfl, rfl, rfl, rfl, nvSortOpR0, by simp [nvSortedChip], by decide, rfl, rfl⟩
        · exact ⟨rfl, rfl, 37, 38, 39, 40, rfl, rfl, rfl, rfl, rfl, rfl, nvSortOpSW, by simp [nvSortedChip], by decide, rfl, rfl⟩
        · exact ⟨rfl, rfl, 48, 49, 50, 51, rfl, rfl, rfl, rfl, rfl, rfl, nvSortOpSR, by simp [nvSortedChip], by decide, rfl, rfl⟩
      ramOpsLink :=
        .cons hOpAlloc0 (.cons hOpAlloc1 (.cons hOpW1 (.cons hOpW0 (.cons hOpR1 (.cons hOpR0
          (.cons hOpSW (.cons hOpSR .nil)))))))
      eventsLink :=
        ⟨hOpAlloc0, hOpAlloc1, hOpW1, hOpW0, hOpR1, hOpR0, ⟨hSiKept, rfl⟩, hOpSW, hOpSR, trivial⟩
      eventsSendsSub := by
        intro a s hs
        simp only [nvOrigChip, MutEvent.activeEvents_cons, MutEvent.activeEvents_nil,
          MutEvent.activeEventsOf, nvOrigOpAlloc0, nvOrigOpAlloc1, nvOrigOpW1, nvOrigOpW0,
          nvOrigOpR1, nvOrigOpR0, nvOrigOpSlice, nvOrigOpSW, nvOrigOpSR,
          ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, ↓reduceIte,
          List.cons_append, List.nil_append, List.mem_cons] at hs
        rcases hs with h | h | h | h | h | h | h
        · cases h
        · cases h
        · cases h
        · cases h
        · cases h
        · cases h
        · by_cases h26 : a 26 = 0 <;> simp [h26] at h
      eventsSiSub := by
        intro a op hop
        simp only [nvOrigChip, MutEvent.activeEvents_cons, MutEvent.activeEvents_nil,
          MutEvent.activeEventsOf, nvOrigOpAlloc0, nvOrigOpAlloc1, nvOrigOpW1, nvOrigOpW0,
          nvOrigOpR1, nvOrigOpR0, nvOrigOpSlice, nvOrigOpSW, nvOrigOpSR,
          ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, ↓reduceIte,
          List.cons_append, List.nil_append, List.mem_cons] at hop
        rcases hop with h | h | h | h | h | h | h
        · cases h
        · cases h
        · cases h
        · cases h
        · cases h
        · cases h
        · by_cases h26 : a 26 = 0 <;> simp [h26] at h
          subst h; simp [nvOrigChip, nvOrigOpSlice] }
  exact ⟨.cons ⟨nvRole, hChipLink⟩ .nil, rfl, rfl, rfl, rfl⟩

private theorem nv_sorted_spec : ∀ c ∈ nvSortedSys.chips, SortedMutChipCompiledSpec c := by
  intro c hc
  simp only [nvSortedSys, List.mem_singleton] at hc
  subst hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [SortedMutChip.wellFormed, nvSortedChip, nvSortOpAlloc0, nvSortOpAlloc1, nvSortOpW1,
      nvSortOpW0, nvSortOpR1, nvSortOpR0, nvSortOpSlice, nvSortOpSW, nvSortOpSR,
      nvSortRcW1, nvSortRcW2, nvSortRcR1, nvSortRcR2, nvT1, nvT2, nvT3, nvT4, nvT5, nvT6,
      nvT7, nvSortT10, Compiler.range48Poly, SortedMutEvent.listInBounds,
      SortedMutEvent.inBounds, SortedRamOp.inBounds, SliceInitOp.inBounds,
      Range48Check.inBounds, ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.all_cons, List.all_nil,
      Bool.and_true]
    decide
  · intro rc hrc
    simp only [nvSortedChip, List.mem_cons, List.not_mem_nil, or_false] at hrc
    rcases hrc with rfl | rfl | rfl | rfl
    · exact ⟨12, 13, 14, rfl, by simp [nvSortedChip, nvSortRcW1, Compiler.range48Poly]⟩
    · exact ⟨15, 16, 17, rfl, by simp [nvSortedChip, nvSortRcW2, Compiler.range48Poly]⟩
    · exact ⟨18, 19, 20, rfl, by simp [nvSortedChip, nvSortRcR1, Compiler.range48Poly]⟩
    · exact ⟨21, 22, 23, rfl, by simp [nvSortedChip, nvSortRcR2, Compiler.range48Poly]⟩
  · intro a hcon
    refine ⟨by simp [nvSortedChip], by simp [nvSortedChip], ?_, ?_, ?_⟩
    · intro op hop
      simp only [nvSortedChip, List.mem_cons, List.not_mem_nil, or_false] at hop
      rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [nvSortOpAlloc0, nvSortOpAlloc1, nvSortOpW1, nvSortOpW0, nvSortOpR1, nvSortOpR0,
          nvSortOpSW, nvSortOpSR, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote]
    · intro rc hrc
      simp only [nvSortedChip, List.mem_cons, List.not_mem_nil, or_false] at hrc
      rcases hrc with rfl | rfl | rfl | rfl <;>
        simp [nvSortRcW1, nvSortRcW2, nvSortRcR1, nvSortRcR2, ArithExpr.denote,
          Scalar.Circuit.ArithExpr.denote]
    · intro op hop
      simp only [nvSortedChip, List.mem_singleton] at hop
      subst hop
      have hneBool := hcon (.mul (.var 8) (.sub (.var 8) (.const 1))) (by simp [nvSortedChip])
      simp only [Scalar.Circuit.ArithExpr.denote, mul_eq_zero, sub_eq_zero] at hneBool
      exact hneBool
  · intro op hop
    simp only [nvSortedChip, List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro op hop
    simp only [nvSortedChip, List.mem_singleton] at hop
    subst hop; rfl
  · intro _ a hcon
    have h8Bool : a 8 = 0 ∨ a 8 = 1 := by
      have h := hcon (.mul (.var 8) (.sub (.var 8) (.const 1))) (by simp [nvSortedChip])
      simp only [Scalar.Circuit.ArithExpr.denote, mul_eq_zero, sub_eq_zero] at h
      exact h
    have h8Eq0 : (1 - a 8) * (a 11 - (a 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1)) = 0 := by
      have h := hcon (.mul (.sub (.const 1) (.var 8)) (.sub (.var 11) nvT7)) (by simp [nvSortedChip])
      simpa [nvT7, nvT6, nvT5, nvT4, nvT3, nvT2, nvT1, Scalar.Circuit.ArithExpr.denote] using h
    have h1ne0 : ((1 : GF') ≠ 0) = True := eq_true one_ne_zero
    have h0ne0 : ((0 : GF') ≠ 0) = False := eq_false (not_not.mpr rfl)
    have h0eq1 : ((0 : GF') = 1) = False := eq_false zero_ne_one
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases h8Bool with h80 | h81
      · have ha11 : a 11 = a 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by
          rw [h80, sub_zero, one_mul, sub_eq_zero] at h8Eq0; exact h8Eq0
        simp only [SortedMutChip.toActiveMutRowAssign, nvSortedChip, SortedMutEvent.activeSteps,
          SortedMutEvent.activeStepsOf, nvSortOpAlloc0, nvSortOpAlloc1, nvSortOpW1, nvSortOpW0,
          nvSortOpR1, nvSortOpR0, nvSortOpSlice, nvSortOpSW, nvSortOpSR, nvT1, nvT2, nvT3, nvT4,
          nvT5, nvT6, nvT7, nvSortT10, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
          h80, h0ne0, ↓reduceIte, List.cons_append, List.nil_append,
          Telescoping.ActiveMutRow.ValidTiming, Telescoping.ValidSteps]
        exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, ha11,
          congrArg (· + 1) ha11, by rw [ha11]; rfl⟩
      · simp only [SortedMutChip.toActiveMutRowAssign, nvSortedChip, SortedMutEvent.activeSteps,
          SortedMutEvent.activeStepsOf, nvSortOpAlloc0, nvSortOpAlloc1, nvSortOpW1, nvSortOpW0,
          nvSortOpR1, nvSortOpR0, nvSortOpSlice, nvSortOpSW, nvSortOpSR, nvT1, nvT2, nvT3, nvT4,
          nvT5, nvT6, nvT7, nvSortT10, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
          h81, h1ne0, ↓reduceIte, List.cons_append, List.nil_append,
          Telescoping.ActiveMutRow.ValidTiming, Telescoping.ValidSteps, SliceInitOp.callClaim]
        exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    · rcases h8Bool with h80 | h81
      · simp only [SortedMutChip.toActiveMutRowAssign, nvSortedChip, SortedMutEvent.activeSteps,
          SortedMutEvent.activeStepsOf, nvSortOpAlloc0, nvSortOpAlloc1, nvSortOpW1, nvSortOpW0,
          nvSortOpR1, nvSortOpR0, nvSortOpSlice, nvSortOpSW, nvSortOpSR, ArithExpr.denote,
          Scalar.Circuit.ArithExpr.denote, h80, h0ne0, h0eq1, ↓reduceIte,
          Telescoping.ActiveMutRow.mutCalls, Telescoping.MutStep.mutCall?,
          List.cons_append, List.nil_append, List.filterMap_cons, List.filterMap_nil,
          List.filter_cons, List.filter_nil, List.map_nil, List.Perm.refl]
      · simp only [SortedMutChip.toActiveMutRowAssign, nvSortedChip, SortedMutEvent.activeSteps,
          SortedMutEvent.activeStepsOf, nvSortOpAlloc0, nvSortOpAlloc1, nvSortOpW1, nvSortOpW0,
          nvSortOpR1, nvSortOpR0, nvSortOpSlice, nvSortOpSW, nvSortOpSR, ArithExpr.denote,
          Scalar.Circuit.ArithExpr.denote, h81, h1ne0, ↓reduceIte,
          Telescoping.ActiveMutRow.mutCalls, Telescoping.MutStep.mutCall?,
          List.cons_append, List.nil_append, List.filterMap_cons, List.filterMap_nil,
          List.filter_cons, List.filter_nil, List.map_cons, List.map_nil, decide_true,
          List.Perm.refl]
    · simp only [nvSortedChip, SortedMutEvent.activeRamOps, SortedMutEvent.activeRamOpsOf,
        nvSortOpAlloc0, nvSortOpAlloc1, nvSortOpW1, nvSortOpW0, nvSortOpR1, nvSortOpR0,
        nvSortOpSlice, nvSortOpSW, nvSortOpSR, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
        ↓reduceIte, List.cons_append, List.nil_append, List.filter_cons, List.filter_nil,
        decide_true]
    · rcases h8Bool with h80 | h81
      · simp [nvSortedChip, SortedMutEvent.activeSliceInits, SortedMutEvent.activeSliceInitsOf,
          nvSortOpAlloc0, nvSortOpAlloc1, nvSortOpW1, nvSortOpW0, nvSortOpR1, nvSortOpR0,
          nvSortOpSlice, nvSortOpSW, nvSortOpSR, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
          h80, zero_ne_one]
      · simp only [nvSortedChip, SortedMutEvent.activeSliceInits, SortedMutEvent.activeSliceInitsOf,
          nvSortOpAlloc0, nvSortOpAlloc1, nvSortOpW1, nvSortOpW0, nvSortOpR1, nvSortOpR0,
          nvSortOpSlice, nvSortOpSW, nvSortOpSR, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
          h81, h1ne0, ↓reduceIte, List.cons_append, List.nil_append, List.filter_cons,
          List.filter_nil, decide_true]

private theorem nv_sorted_disc :
    SortedMutCallableDiscipline nvCallableId nvSortedSys [] nvRootClaim := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c₁ hc₁ _ c₂ hc₂ _ _
    simp only [nvSortedSys, List.mem_singleton] at hc₁ hc₂
    rw [hc₁, hc₂]
  · intro m hm _ w
    simp only [nvSortedSys, List.mem_singleton] at hm
    subst hm; exact nv_sorted_name_ne_sliceInit w
  · intro c hc hpure
    simp only [nvSortedSys, List.mem_singleton] at hc; subst hc; simp [nvSortedChip] at hpure
  · intro c hc s hs
    simp only [nvSortedSys, List.mem_singleton] at hc; subst hc; simp [nvSortedChip] at hs
  · intro fm hfm; cases hfm
  · intro c hc s hs
    simp only [nvSortedSys, List.mem_singleton] at hc; subst hc; simp [nvSortedChip] at hs
  · exact ⟨nvSortedChip, by simp [nvSortedSys], rfl, rfl,
      by simp [PayloadHasShape, sortedChipInShapes, sortedChipOutShape, nvSortedChip, nvRootClaim]⟩

private theorem nv_mem_row_sat (r : Nat) (f t : GF') (nxt : Nat → GF')
    (hF : (if r = 0 then (1 : GF') else 0) = f)
    (hT : (if r + 1 < nvMemTrace.height then (1 : GF') else 0) = t)
    (hN : nvMemTrace.nextRow r = nxt)
    (h0 : nvMemRow r 0 * (nvMemRow r 0 - 1) = 0)
    (h1 : nvMemRow r 3 * (nvMemRow r 3 - 1) = 0)
    (h2 : nvMemRow r 4 * (nvMemRow r 4 - 1) = 0)
    (h3 : (nvMemRow r 0 - nvMemRow r 3 - nvMemRow r 4) *
      (nvMemRow r 0 - nvMemRow r 3 - nvMemRow r 4 - 1) = 0)
    (h4 : f * nvMemRow r 1 = 0)
    (h5 : f * (nvMemRow r 3 + nvMemRow r 4) = 0)
    (h6 : t * nxt 0 * (nvMemRow r 0 - 1) = 0)
    (h7 : t * nxt 0 * (nxt 1 - nvMemRow r 1 - (nxt 0 - nxt 3 - nxt 4)) = 0)
    (h8 : t * (nxt 3 + nxt 4) * (nxt 2 - nvMemRow r 2 - 1 - nxt 5 - 65536 * nxt 6) = 0)
    (h9 : t * nxt 3 * (nxt 7 - nvMemRow r 7) = 0) :
    ∀ e ∈ (lowerSortedMemChip (F := GF') 1).constraints, nvMemTrace.evalExpr r e = 0 := by
  intro e he
  simp only [lowerSortedMemChip, List.range_one, List.map_cons, List.map_nil, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;>
  · rw [CircuitTrace.evalExpr, hN, hF, hT]
    simp only [AirExpr.eval, nvMemTrace, Nat.add_zero, Nat.cast_ofNat]
    assumption

private theorem nv_mem_sat : InputAirSatisfied (lowerSortedMemChip (F := GF') 1) nvMemTrace := by
  intro r hr
  have hrLt : r < 11 := hr
  match r with
  | 0  => exact nv_mem_row_sat 0  1 1 (nvMemRow 1)  rfl rfl rfl (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring)
  | 1  => exact nv_mem_row_sat 1  0 1 (nvMemRow 2)  rfl rfl rfl (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring)
  | 2  => exact nv_mem_row_sat 2  0 1 (nvMemRow 3)  rfl rfl rfl (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring)
  | 3  => exact nv_mem_row_sat 3  0 1 (nvMemRow 4)  rfl rfl rfl (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring)
  | 4  => exact nv_mem_row_sat 4  0 1 (nvMemRow 5)  rfl rfl rfl (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring)
  | 5  => exact nv_mem_row_sat 5  0 1 (nvMemRow 6)  rfl rfl rfl (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring)
  | 6  => exact nv_mem_row_sat 6  0 1 (nvMemRow 7)  rfl rfl rfl (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring)
  | 7  => exact nv_mem_row_sat 7  0 1 (nvMemRow 8)  rfl rfl rfl (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring)
  | 8  => exact nv_mem_row_sat 8  0 1 (nvMemRow 9)  rfl rfl rfl (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring)
  | 9  => exact nv_mem_row_sat 9  0 1 (nvMemRow 10) rfl rfl rfl (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring)
  | 10 => exact nv_mem_row_sat 10 0 0 (nvMemRow 0)  rfl rfl rfl (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring) (by simp only [nvMemRow]; ring)
  | n + 11 => omega

private theorem nv_slice_sat : InputAirSatisfied (lowerSortedSliceInitChip (F := GF') 1) nvSliceTrace := by
  intro r hr e he
  have hrLt : r < 2 := hr
  simp only [lowerSortedSliceInitChip, lowerSliceInitChip, List.range_one, List.map_cons,
    List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
  match r with
  | 0 =>
      have hF : (if (0 : Nat) = 0 then (1 : GF') else 0) = 1 := rfl
      have hL : (if (0 : Nat) + 1 = nvSliceTrace.height then (1 : GF') else 0) = 0 := rfl
      have hT : (if (0 : Nat) + 1 < nvSliceTrace.height then (1 : GF') else 0) = 1 := rfl
      have hN : nvSliceTrace.nextRow 0 = nvSliceRow 1 := rfl
      rcases he with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;>
      · rw [CircuitTrace.evalExpr, hN, hF, hL, hT]
        simp only [AirExpr.eval, nvSliceTrace, nvSliceRow, Nat.add_zero]
        ring
  | 1 =>
      have hF : (if (1 : Nat) = 0 then (1 : GF') else 0) = 0 := rfl
      have hL : (if (1 : Nat) + 1 = nvSliceTrace.height then (1 : GF') else 0) = 1 := rfl
      have hT : (if (1 : Nat) + 1 < nvSliceTrace.height then (1 : GF') else 0) = 0 := rfl
      have hN : nvSliceTrace.nextRow 1 = nvSliceRow 0 := rfl
      rcases he with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;>
      · rw [CircuitTrace.evalExpr, hN, hF, hL, hT]
        simp only [AirExpr.eval, nvSliceTrace, nvSliceRow, Nat.add_zero]
        ring
  | n + 2 => omega

private theorem nv_sorted_sat :
    List.Forall₂ InputAirSatisfied
      (lowerSortedMutSystem nvCallableId nvSortedSys [] [1] [1] [] 2) nvSortedTraces.toList := by
  have h2ne : (2 : GF') ≠ 0 := by decide
  have hfnSat : InputAirSatisfied (lowerSortedMutChip nvCallableId false nvSortedChip) nvFnTrace := by
    intro r hr
    have hr0 : r = 0 := by simpa [nvFnTrace] using hr
    subst hr0
    intro e he
    have hfix : nvSortedChip.usesFixedActiveReceive false = true := rfl
    simp only [lowerSortedMutChip, hfix, ↓reduceIte, List.mem_map] at he
    obtain ⟨p, hp, rfl⟩ := he
    rw [evalExpr_lowerPoly]
    change p.denote nvFnRow = 0
    simp only [SortedMutChip.activate, List.mem_append, List.mem_cons, List.mem_map] at hp
    rcases hp with (rfl | ⟨q, hq, rfl⟩) | ⟨g, _, rfl⟩
    · simp [booleanPoly, Scalar.Circuit.ArithExpr.denote, nvSortedChip, nvFnRow]
    · simp only [nvSortedChip, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [activatePoly, nvSortedChip, nvT7, nvT6, nvT5, nvT4, nvT3, nvT2, nvT1,
        Compiler.range48Poly, Scalar.Circuit.ArithExpr.denote, nvFnRow, mul_inv_cancel₀ h2ne]
      all_goals ring
    · simp [silentPoly, Scalar.Circuit.ArithExpr.denote, nvSortedChip, nvFnRow]
  have hr16Sat : InputAirSatisfied (lowerRange16Chip (F := GF')) nvRange16Trace := by
    intro r _ e he; simp [lowerRange16Chip] at he
  simp only [lowerSortedMutSystem, nv_lowerFixedTables_nil, lowerRomCircuits, nvSortedSys,
    SortedMutSystemTraces.toList, nvSortedTraces, List.map_cons, List.map_nil, List.nil_append,
    List.cons_append]
  exact .cons hfnSat (.cons nv_mem_sat (.cons nv_slice_sat (.cons hr16Sat .nil)))

private theorem nv_mem_ledger :
    inputLedger (lowerSortedMemChip (F := GF') 1) nvMemTrace =
      Finsupp.single [(ramTag : GF'), 1, 0, 1, 0, 10] (-1 : GF') +
      Finsupp.single [(ramTag : GF'), 1, 0, 4, 2, 13] (-1 : GF') +
      Finsupp.single [(ramTag : GF'), 1, 0, 6, 1, 13] (-1 : GF') +
      Finsupp.single [(ramTag : GF'), 1, 1, 2, 0, 11] (-1 : GF') +
      Finsupp.single [(ramTag : GF'), 1, 1, 3, 2, 12] (-1 : GF') +
      Finsupp.single [(ramTag : GF'), 1, 1, 5, 1, 12] (-1 : GF') +
      Finsupp.single [(ramTag : GF'), 1, 2, 7, 0, 14] (-1 : GF') +
      Finsupp.single [(ramTag : GF'), 1, 3, 8, 0, 14] (-1 : GF') +
      Finsupp.single [(ramTag : GF'), 1, 3, 9, 2, 15] (-1 : GF') +
      Finsupp.single [(ramTag : GF'), 1, 3, 10, 1, 15] (-1 : GF') +
      Finsupp.single [(range16Tag : GF'), 2] (1 : GF') +
      Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
      Finsupp.single [(range16Tag : GF'), 1] (1 : GF') +
      Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
      Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
      Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
      Finsupp.single [(range16Tag : GF'), 1] (1 : GF') +
      Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
      Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
      Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
      Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
      Finsupp.single [(range16Tag : GF'), 0] (1 : GF') := by
  have hrow : ∀ r, inputRowLedger (lowerSortedMemChip (F := GF') 1) nvMemTrace r =
      Finsupp.single [(ramTag : GF'), 1, nvMemRow r 1, nvMemRow r 2,
        nvMemRow r 3 + 2 * nvMemRow r 4, nvMemRow r 7] (-(nvMemRow r 0)) +
      Finsupp.single [(range16Tag : GF'), nvMemRow r 5] (nvMemRow r 3 + nvMemRow r 4) +
      Finsupp.single [(range16Tag : GF'), nvMemRow r 6] (nvMemRow r 3 + nvMemRow r 4) := by
    intro r
    simp only [inputRowLedger, lowerSortedMemChip, nvMemTrace, List.range_one, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.cons_append, List.nil_append,
      airLookupLedger, AirLookup.pull, AirLookup.push, CircuitTrace.evalExpr, AirExpr.eval,
      Nat.cast_one, add_assoc]
  have hrange11 : List.range nvMemTrace.height = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := rfl
  unfold inputLedger
  rw [hrange11]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hrow, nvMemRow,
    neg_zero, zero_add, mul_zero, mul_one, Finsupp.single_zero]
  abel

private theorem nv_sorted_bal :
    (List.zipWith inputLedger
      (lowerSortedMutSystem nvCallableId nvSortedSys [] [1] [1] [] 2) nvSortedTraces.toList).sum +
      Finsupp.single (encodeMutCallClaim nvCallableId nvRootClaim) (1 : GF') = 0 := by
  have ha01 : (0 : GF') + 1 = 1 := by ring
  have ha11 : (1 : GF') + 1 = 2 := by ring
  have ha21 : (2 : GF') + 1 = 3 := by ring
  have ha31 : (3 : GF') + 1 = 4 := by ring
  have ha41 : (4 : GF') + 1 = 5 := by ring
  have ha51 : (5 : GF') + 1 = 6 := by ring
  have ha61 : (6 : GF') + 1 = 7 := by ring
  have ha91 : (9 : GF') + 1 = 10 := by ring
  have ha101 : (10 : GF') + 1 = 11 := by ring
  have ha102 : (10 : GF') + 2 = 12 := by ring
  have ha103 : (10 : GF') + 3 = 13 := by ring
  have ha104 : (10 : GF') + 4 = 14 := by ring
  have ha105 : (10 : GF') + 5 = 15 := by ring
  have ha72 : (7 : GF') + 2 = 9 := by ring
  have hfnL : inputLedger (lowerSortedMutChip nvCallableId false nvSortedChip) nvFnTrace =
      Finsupp.single [(callTag : GF'), 0, 0, 10, 11, 40] (-1 : GF') +
      Finsupp.single [(ramTag : GF'), 1, 0, 1, 0, 10] (1 : GF') +
      Finsupp.single [(ramTag : GF'), 1, 1, 2, 0, 11] (1 : GF') +
      Finsupp.single [(ramTag : GF'), 1, 1, 3, 2, 12] (1 : GF') +
      Finsupp.single [(ramTag : GF'), 1, 0, 4, 2, 13] (1 : GF') +
      Finsupp.single [(ramTag : GF'), 1, 1, 5, 1, 12] (1 : GF') +
      Finsupp.single [(ramTag : GF'), 1, 0, 6, 1, 13] (1 : GF') +
      Finsupp.single [(ramTag : GF'), 1, 3, 9, 2, 15] (1 : GF') +
      Finsupp.single [(ramTag : GF'), 1, 3, 10, 1, 15] (1 : GF') +
      Finsupp.single [(range16Tag : GF'), 1] (1 : GF') +
      Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
      Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
      Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
      Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
      Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
      Finsupp.single [(range16Tag : GF'), 1] (1 : GF') +
      Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
      Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
      Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
      Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
      Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
      Finsupp.single [(sliceInitTag : GF'), 1, 7, 2, 14, 2, 9] (1 : GF') := by
    simp only [inputLedger, inputRowLedger, nvFnTrace, List.range_one, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, lowerSortedMutChip, nvSortedChip,
      SortedMutChip.usesFixedActiveReceive, Bool.true_or, ↓reduceIte, SortedMutChip.activate,
      sortedMutChipReceiveArgs, lowerSortedRamOp, lowerRangeCheck, lowerSliceInitOp,
      activateSortedRamOp, activateRangeCheck, activateSliceInitOp, activatePoly,
      RamOpKind.toOffline, opCode,
      nvSortOpAlloc0, nvSortOpAlloc1, nvSortOpW1, nvSortOpW0, nvSortOpR1, nvSortOpR0,
      nvSortOpSlice, nvSortOpSW, nvSortOpSR, nvSortRcW1, nvSortRcW2, nvSortRcR1, nvSortRcR2,
      nvT1, nvT2, nvT3, nvT4, nvT5, nvT6, nvT7, nvSortT10, airLookupLedger, AirLookup.pull,
      AirLookup.push, CircuitTrace.evalExpr, AirExpr.eval, eval_lowerPoly,
      Scalar.Circuit.ArithExpr.denote, nvFnRow, List.append_nil, List.nil_append,
      List.cons_append, List.flatMap_cons, List.flatMap_nil, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, nvCallableId, sub_self, sub_zero, mul_zero, zero_mul, mul_one, one_mul,
      ha01, ha11, ha21, ha31, ha41, ha51, ha61, ha91, ha101, ha102, ha103, ha104, ha105]
    abel
  have hsliceL : inputLedger (lowerSortedSliceInitChip (F := GF') 1) nvSliceTrace =
      Finsupp.single [(sliceInitTag : GF'), 1, 7, 2, 14, 2, 9] (-1 : GF') +
      Finsupp.single [(ramTag : GF'), 1, 2, 7, 0, 14] (1 : GF') +
      Finsupp.single [(ramTag : GF'), 1, 3, 8, 0, 14] (1 : GF') := by
    have hrange2 : List.range 2 = [0, 1] := rfl
    simp only [inputLedger, inputRowLedger, nvSliceTrace, hrange2, lowerSortedSliceInitChip,
      List.range_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.cons_append, List.nil_append, airLookupLedger, AirLookup.pull, AirLookup.push,
      CircuitTrace.evalExpr, AirExpr.eval, nvSliceRow, Nat.cast_zero, Nat.cast_one,
      neg_zero, Finsupp.single_zero, ha72]
    abel
  have hr16L : inputLedger (lowerRange16Chip (F := GF')) nvRange16Trace =
      Finsupp.single [(range16Tag : GF'), 0] (-19 : GF') +
      Finsupp.single [(range16Tag : GF'), 1] (-4 : GF') +
      Finsupp.single [(range16Tag : GF'), 2] (-1 : GF') := by
    unfold inputLedger
    have hrange : List.range nvRange16Trace.height =
        0 :: 1 :: 2 :: (List.range (range16Height - 3)).map (· + 3) := by
      have h3 : nvRange16Trace.height = ((range16Height - 3) + 1) + 1 + 1 := by
        simp [nvRange16Trace, range16Height]
      rw [h3, List.range_succ_eq_map, List.range_succ_eq_map, List.range_succ_eq_map]
      simp [List.map_map, Function.comp_def, Nat.add_assoc]
    rw [hrange, List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
      List.sum_cons]
    have htail : (((List.range (range16Height - 3)).map (· + 3)).map
        (inputRowLedger (lowerRange16Chip (F := GF')) nvRange16Trace)).sum = 0 := by
      apply List.sum_eq_zero
      intro L hL
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hL
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hr
      simp [inputRowLedger, lowerRange16Chip, airLookupLedger, AirLookup.pull,
        CircuitTrace.evalExpr, AirExpr.eval, nvRange16Trace]
    rw [htail, add_zero]
    simp [inputRowLedger, lowerRange16Chip, airLookupLedger, AirLookup.pull,
      CircuitTrace.evalExpr, AirExpr.eval, nvRange16Trace]
    abel
  have hrootEnc : encodeMutCallClaim nvCallableId nvRootClaim =
      [(callTag : GF'), 0, 0, 10, 11, 40] := by
    simp [encodeMutCallClaim, nvRootClaim, nvCallableId]
  have h0sum :
      (Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 0] (-19 : GF')) = 0 := by
    simp only [← Finsupp.single_add]
    have h : (1 : GF') + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (-19 : GF') = 0 := by ring
    rw [h, Finsupp.single_zero]
  have h1sum :
      (Finsupp.single [(range16Tag : GF'), 1] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 1] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 1] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 1] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 1] (-4 : GF')) = 0 := by
    simp only [← Finsupp.single_add]
    have h : (1 : GF') + 1 + 1 + 1 + (-4 : GF') = 0 := by ring
    rw [h, Finsupp.single_zero]
  simp only [lowerSortedMutSystem, nv_lowerFixedTables_nil, lowerRomCircuits, nvSortedSys,
    SortedMutSystemTraces.toList, nvSortedTraces, List.map_cons, List.map_nil, List.nil_append,
    List.cons_append, List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons,
    List.sum_nil, add_zero]
  rw [hfnL, nv_mem_ledger, hsliceL, hr16L, hrootEnc]
  have hcancel :
      ((Finsupp.single [(callTag : GF'), 0, 0, 10, 11, 40] (-1 : GF') +
        Finsupp.single [(ramTag : GF'), 1, 0, 1, 0, 10] (1 : GF') +
        Finsupp.single [(ramTag : GF'), 1, 1, 2, 0, 11] (1 : GF') +
        Finsupp.single [(ramTag : GF'), 1, 1, 3, 2, 12] (1 : GF') +
        Finsupp.single [(ramTag : GF'), 1, 0, 4, 2, 13] (1 : GF') +
        Finsupp.single [(ramTag : GF'), 1, 1, 5, 1, 12] (1 : GF') +
        Finsupp.single [(ramTag : GF'), 1, 0, 6, 1, 13] (1 : GF') +
        Finsupp.single [(ramTag : GF'), 1, 3, 9, 2, 15] (1 : GF') +
        Finsupp.single [(ramTag : GF'), 1, 3, 10, 1, 15] (1 : GF') +
        Finsupp.single [(range16Tag : GF'), 1] (1 : GF') +
        Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
        Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
        Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
        Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
        Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
        Finsupp.single [(range16Tag : GF'), 1] (1 : GF') +
        Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
        Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
        Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
        Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
        Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
        Finsupp.single [(sliceInitTag : GF'), 1, 7, 2, 14, 2, 9] (1 : GF')) +
      ((Finsupp.single [(ramTag : GF'), 1, 0, 1, 0, 10] (-1 : GF') +
        Finsupp.single [(ramTag : GF'), 1, 0, 4, 2, 13] (-1 : GF') +
        Finsupp.single [(ramTag : GF'), 1, 0, 6, 1, 13] (-1 : GF') +
        Finsupp.single [(ramTag : GF'), 1, 1, 2, 0, 11] (-1 : GF') +
        Finsupp.single [(ramTag : GF'), 1, 1, 3, 2, 12] (-1 : GF') +
        Finsupp.single [(ramTag : GF'), 1, 1, 5, 1, 12] (-1 : GF') +
        Finsupp.single [(ramTag : GF'), 1, 2, 7, 0, 14] (-1 : GF') +
        Finsupp.single [(ramTag : GF'), 1, 3, 8, 0, 14] (-1 : GF') +
        Finsupp.single [(ramTag : GF'), 1, 3, 9, 2, 15] (-1 : GF') +
        Finsupp.single [(ramTag : GF'), 1, 3, 10, 1, 15] (-1 : GF') +
        Finsupp.single [(range16Tag : GF'), 2] (1 : GF') +
        Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
        Finsupp.single [(range16Tag : GF'), 1] (1 : GF') +
        Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
        Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
        Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
        Finsupp.single [(range16Tag : GF'), 1] (1 : GF') +
        Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
        Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
        Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
        Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
        Finsupp.single [(range16Tag : GF'), 0] (1 : GF')) +
       ((Finsupp.single [(sliceInitTag : GF'), 1, 7, 2, 14, 2, 9] (-1 : GF') +
         Finsupp.single [(ramTag : GF'), 1, 2, 7, 0, 14] (1 : GF') +
         Finsupp.single [(ramTag : GF'), 1, 3, 8, 0, 14] (1 : GF')) +
        (Finsupp.single [(range16Tag : GF'), 0] (-19 : GF') +
         Finsupp.single [(range16Tag : GF'), 1] (-4 : GF') +
         Finsupp.single [(range16Tag : GF'), 2] (-1 : GF'))))) +
      Finsupp.single [(callTag : GF'), 0, 0, 10, 11, 40] (1 : GF') =
      (Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 0] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 0] (-19 : GF')) +
      (Finsupp.single [(range16Tag : GF'), 1] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 1] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 1] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 1] (1 : GF') +
       Finsupp.single [(range16Tag : GF'), 1] (-4 : GF')) := by
    simp only [Finsupp.single_neg]
    abel
  rw [hcancel, h0sum, h1sum, add_zero]

/-- **Concrete Goldilocks Non-Vacuity Witness (`sorted_mutable_circuit_sound_goldilocks_nonvacuity`):**
Compiles `nonvacuitySortedProgram.toField GF` to the 52-column Spice chip `origSys`, strips all
27 Spice-only columns (`tPrev`, `l0..l2`, `oldVal`) and all 6 `tsChecks` to obtain the 25-column
1-lookup `sortedSys`, builds concrete Stage-1 Goldilocks traces exercising:
- 2 distinct `Alloc` cells (`addr = 0, 1`),
- out-of-order `Write`/`Read` across `addr = 0, 1` sorted by `(addr, ts)` in an 11-row `<MEM_TRACE:1>`
  chip (including a trailing zero-padded inactive row and non-zero `d0 ∈ {0, 1, 2}`),
- `AllocSlice` + `SliceWrite` + `SliceRead` via the 2-lookup `<SLICE_INIT:1>` chip (ZERO `ALLOC` lookups),
and concretely instantiates:
1. `lowerSortedMemChip_degree_le_three` (every constraint has strict total degree ≤ 3),
2. `InputAirSatisfied` on every lowered circuit in `lowerSortedMutSystem`,
3. Global LogUp ledger balance = 0 across all 5 buses (`CALL`, `ROM`, `RAM`, `RANGE16`, `SLICE_INIT`),
4. `lowerSortedMemChip_sound` (`ValidSortedMemTable 1`),
5. `lowerSortedSliceInitChip_sound` (`Slice.ValidSliceInitTable 1`),
6. `sorted_ram_replay_sound` (direct chronological replay + Spice witness synthesis on the 10-event trace),
7. `lowerSortedMutSystem_goldilocks_bridge` (unique `MutTree` + `OfflineRam.replay`), and
8. `sorted_mutable_circuit_sound_goldilocks_toField` → big-step
   `EvalFn (nonvacuitySortedProgram.toField GF) "sorted_demo" [.field 10] ([], []) (.field 40) (heap, ram)`! -/
theorem sorted_mutable_circuit_sound_goldilocks_nonvacuity :
    let GF := Aiur.Library.U32.Goldilocks.F
    ∃ (origSys : MutSystem GF) (sortedSys : SortedMutSystem GF)
      (origChip : MutChip GF) (sortedChip : SortedMutChip GF)
      (callableId : String → Nat)
      (st : SortedMutSystemTraces GF)
      (memTr sliceTr : CircuitTrace GF)
      (events : List (SortedRamEvent GF))
      (finalSortedState : Nat × GF → Option (List GF))
      (finalOfflineState : Nat × GF → Option (List GF))
      (heap : MutHeap GF) (ram : MutRam GF),
      compile (nonvacuitySortedProgram.toField GF) = .ok origSys ∧
      checkEntry (nonvacuitySortedProgram.toField GF) "sorted_demo" = .ok () ∧
      origChip ∈ origSys.chips ∧
      sortedChip ∈ sortedSys.chips ∧
      sortedChip.numVars < origChip.numVars ∧
      origChip.tsChecks.length = 6 ∧
      SortedSystemLink origSys sortedSys ∧
      (∀ e ∈ (lowerSortedMemChip (F := GF) 1).constraints, totalAirDegree e ≤ 3) ∧
      List.Forall₂ InputAirSatisfied
        (lowerSortedMutSystem callableId sortedSys [] [1] [1] [] 2) st.toList ∧
      ((List.zipWith inputLedger
          (lowerSortedMutSystem callableId sortedSys [] [1] [1] [] 2) st.toList).sum +
        Finsupp.single (encodeMutCallClaim callableId
          ⟨("sorted_demo", [⟨.field, [10]⟩], ⟨.field, [40]⟩), 0, 11⟩) (1 : GF) = 0) ∧
      ValidSortedMemTable 1 (extractSortedMemRows 1 memTr) ∧
      Slice.ValidSliceInitTable 1 (extractSliceInitRows 1 sliceTr) ∧
      sortedReplay (fun _ => none) events = some finalSortedState ∧
      OfflineRam.replay (fun _ => none) (annotateSortedToOffline events) = some finalOfflineState ∧
      EvalFn (nonvacuitySortedProgram.toField GF) "sorted_demo"
        [.field 10] ([], []) (.field 40) (heap, ram) := by
  let GF := Aiur.Library.U32.Goldilocks.F
  let prog : MutProgram GF := nonvacuitySortedProgram.toField GF
  have hlen : nvSortedTraces.LengthsMatch nvSortedSys [] [1] [1] [] 2 := by
    simp [SortedMutSystemTraces.LengthsMatch, nvSortedTraces, nvSortedSys, nv_lowerFixedTables_nil]
  have hprep : Range16PrepValid nvSortedTraces.range16Trace := ⟨le_rfl, fun _ _ => rfl⟩
  have hMod1 : 1 < Aiur.Library.U32.Goldilocks.modulus := by
    unfold Aiur.Library.U32.Goldilocks.modulus; norm_num
  have hMod2 : 2 < Aiur.Library.U32.Goldilocks.modulus := by
    unfold Aiur.Library.U32.Goldilocks.modulus; norm_num
  have hMod24 : 12 + 12 < Aiur.Library.U32.Goldilocks.modulus := by
    unfold Aiur.Library.U32.Goldilocks.modulus; norm_num
  have h1ne0 : ((1 : GF') ≠ 0) = True := eq_true one_ne_zero
  have hOwnTotal :
      ((extractSortedSystemMutRows nvSortedSys.chips nvSortedTraces.fnTraces).map
          (·.activeRow.ownTicks)).sum +
        (nvSortedTraces.sliceInitTraces.map CircuitTrace.height).sum ≤ 2 ^ 32 := by
    have hsum :
        ((extractSortedSystemMutRows nvSortedSys.chips nvSortedTraces.fnTraces).map
          (·.activeRow.ownTicks)).sum = 9 := by
      simp only [extractSortedSystemMutRows, extractSortedChipMutRows, nvSortedSys, nvSortedTraces,
        nvSortedChip, nvFnTrace, nvFnRow, SortedMutChip.toActiveMutRowAssign,
        SortedMutEvent.activeSteps, SortedMutEvent.activeStepsOf, nvSortOpAlloc0, nvSortOpAlloc1,
        nvSortOpW1, nvSortOpW0, nvSortOpR1, nvSortOpR0, nvSortOpSlice, nvSortOpSW, nvSortOpSR,
        ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, Telescoping.ActiveMutRow.ownTicks,
        Telescoping.MutStep.isRamTick, List.zipWith_cons_cons, List.zipWith_nil_left,
        List.flatten_cons, List.flatten_nil, List.append_nil, List.range_one, List.filterMap_cons,
        List.filterMap_nil, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, ne_eq, one_ne_zero, not_false_eq_true,
        Bool.false_eq_true, ↓reduceIte,
        List.cons_append, List.nil_append, List.filter_cons, List.filter_nil,
        List.length_cons, List.length_nil]
    rw [hsum]; simp [nvSortedTraces, nvSliceTrace]
  have hSends : 1 + ((extractSortedSystemMutRows nvSortedSys.chips nvSortedTraces.fnTraces).flatMap
      (·.activeRow.mutCalls)).length < Aiur.Library.U32.Goldilocks.modulus := by
    have hlen1 : ((extractSortedSystemMutRows nvSortedSys.chips nvSortedTraces.fnTraces).flatMap
        (·.activeRow.mutCalls)).length = 1 := by
      simp only [extractSortedSystemMutRows, extractSortedChipMutRows, nvSortedSys, nvSortedTraces,
        nvSortedChip, nvFnTrace, nvFnRow, SortedMutChip.toActiveMutRowAssign,
        SortedMutEvent.activeSteps, SortedMutEvent.activeStepsOf, nvSortOpAlloc0, nvSortOpAlloc1,
        nvSortOpW1, nvSortOpW0, nvSortOpR1, nvSortOpR0, nvSortOpSlice, nvSortOpSW, nvSortOpSR,
        ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, Telescoping.ActiveMutRow.mutCalls,
        Telescoping.MutStep.mutCall?, List.zipWith_cons_cons, List.zipWith_nil_left,
        List.flatten_cons, List.flatten_nil, List.append_nil, List.range_one, List.filterMap_cons,
        List.filterMap_nil, List.flatMap_cons, List.flatMap_nil, ne_eq, one_ne_zero,
        not_false_eq_true, ↓reduceIte,
        List.cons_append, List.nil_append, List.length_cons, List.length_nil]
    rw [hlen1]; exact hMod2
  have hMemRowsBound : (nvSortedTraces.memTraces.map CircuitTrace.height).sum ≤ 2 ^ 39 := by
    simp [nvSortedTraces, nvMemTrace]
  have hRange16Len :
      (extractSortedSystemRange16Pushes nvSortedSys.chips nvSortedTraces.fnTraces).length +
        ((List.zipWith (fun w tr => extractSortedMemRows w tr) [1] nvSortedTraces.memTraces).flatMap
          extractSortedMemRange16Pushes).length <
        Aiur.Library.U32.Goldilocks.modulus := by
    have h1 : (extractSortedSystemRange16Pushes nvSortedSys.chips nvSortedTraces.fnTraces).length = 12 := by
      simp [extractSortedSystemRange16Pushes, extractSortedChipRange16Pushes, nvSortedSys,
        nvSortedTraces, nvSortedChip, nvFnTrace, nvFnRow, nvSortRcW1, nvSortRcW2, nvSortRcR1,
        nvSortRcR2, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote]
    have h2 : ((List.zipWith (fun w tr => extractSortedMemRows w tr) [1]
        nvSortedTraces.memTraces).flatMap extractSortedMemRange16Pushes).length = 12 := by
      have h0eq1 : ((0 : GF') = 1) = False := eq_false zero_ne_one
      have hstep : ∀ r, (if (toSortedMemRow 1 nvMemTrace r).sameAddr = 1 then
          [(toSortedMemRow 1 nvMemTrace r).d0, (toSortedMemRow 1 nvMemTrace r).d1] else []).length =
          if nvMemRow r 3 + nvMemRow r 4 = 1 then 2 else 0 := by
        intro r
        simp only [toSortedMemRow, SortedMemRow.sameAddr, nvMemTrace]
        by_cases h : nvMemRow r 3 + nvMemRow r 4 = 1 <;> simp [h]
      have hrange11 : List.range nvMemTrace.height = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := rfl
      simp only [nvSortedTraces, List.zipWith_cons_cons, List.zipWith_nil_left, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, extractSortedMemRange16Pushes, extractSortedMemRows,
        List.flatMap_map, List.length_flatMap, hrange11, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, hstep, nvMemRow, zero_add, h0eq1, ↓reduceIte]
      rfl
    rw [h1, h2]; exact hMod24
  have hOpWidthsSmall : ∀ c ∈ nvSortedSys.chips, ∀ op ∈ c.ramOps,
      op.width < Aiur.Library.U32.Goldilocks.modulus := by
    intro c hc op hop
    simp only [nvSortedSys, List.mem_singleton] at hc; subst hc
    simp only [nvSortedChip, List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hMod1
  have hSiWidthsSmall : ∀ c ∈ nvSortedSys.chips, ∀ op ∈ c.sliceInits,
      op.width < Aiur.Library.U32.Goldilocks.modulus := by
    intro c hc op hop
    simp only [nvSortedSys, List.mem_singleton] at hc; subst hc
    simp only [nvSortedChip, List.mem_singleton] at hop; subst hop; exact hMod1
  -- 1. Explicitly instantiate `lowerSortedMemChip_sound` and `lowerSortedSliceInitChip_sound` directly!
  obtain ⟨_, hsatMem, hsatSlice⟩ :
      InputAirSatisfied (lowerSortedMutChip nvCallableId false nvSortedChip) nvFnTrace ∧
      InputAirSatisfied (lowerSortedMemChip (F := GF') 1) nvMemTrace ∧
      InputAirSatisfied (lowerSortedSliceInitChip (F := GF') 1) nvSliceTrace := by
    have hs := nv_sorted_sat
    simp only [lowerSortedMutSystem, nv_lowerFixedTables_nil, lowerRomCircuits, nvSortedSys,
      SortedMutSystemTraces.toList, nvSortedTraces, List.map_cons, List.map_nil, List.nil_append,
      List.cons_append, List.forall₂_cons] at hs
    exact ⟨hs.1, hs.2.1, hs.2.2.1⟩
  have hMemTab : ValidSortedMemTable 1 (extractSortedMemRows 1 nvMemTrace) :=
    (lowerSortedMemChip_sound smallCast_goldilocks_seven 1 nvMemTrace hsatMem).2.1
  have hSliceTab : Slice.ValidSliceInitTable 1 (extractSliceInitRows 1 nvSliceTrace) :=
    (lowerSortedSliceInitChip_sound 1 nvSliceTrace hsatSlice).2.1
  -- 2. Instantiate `lowerSortedMutSystem_goldilocks_bridge` AND explicitly invoke `sorted_ram_replay_sound`!
  obtain ⟨_, hMemFull, _, _, t,
    ⟨_, _, _, _, _, _, _, _, _, _, hEvSorted, hEvBound, hMemBal, _, _, _, _, _, _, _, _, _⟩, _⟩ :=
    lowerSortedMutSystem_goldilocks_bridge nvCallableId nvSortedSys [] [1] [1] [] 2 nvSortedTraces
      hlen nvRootClaim rfl nv_sorted_sat nv_sorted_bal nv_sorted_spec nv_sorted_disc hprep
      (by simp) (by simp [hMod1]) (by simp [hMod1]) hOpWidthsSmall hSiWidthsSmall
      hOwnTotal hSends hMemRowsBound hRange16Len
  let events := treeAllSortedRamEvents
    (sortedBusRowRamSource (extractSortedSystemMutRows nvSortedSys.chips nvSortedTraces.fnTraces)
      (extractSystemSliceSegmentsGF [1] nvSortedTraces.sliceInitTraces)) t 0
  have hMemBal' : sortedRamBalance events [(1, extractSortedMemRows 1 nvMemTrace)] := by
    simpa [events, nvSortedTraces] using hMemBal
  have hEvValLen : ∀ e ∈ events, e.val.length = e.width := by
    intro e he
    have hbal0 : sortedRamLedger events [(1, extractSortedMemRows 1 nvMemTrace)] e.toTuple = 0 := by
      have := congrArg (fun L => L e.toTuple) hMemBal'
      exact this
    simp only [sortedRamLedger, Finsupp.sub_apply] at hbal0
    have hpushPos : 0 < sortedRamPushLedger events e.toTuple := by
      rw [sortedRamPushLedger_apply]
      exact Int.natCast_pos.mpr (List.count_pos_iff.mpr (List.mem_map.mpr ⟨e, he, rfl⟩))
    have hpullPos : 0 < sortedRamPullLedger [(1, extractSortedMemRows 1 nvMemTrace)] e.toTuple := by
      omega
    rw [sortedRamPullLedger_apply, activeTableTuples] at hpullPos
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hpullPos
    have hcntPos : 0 < ((extractSortedMemRows 1 nvMemTrace).filterMap fun r =>
        if r.active = 1 then some (r.toTuple 1) else none).count e.toTuple :=
      Int.natCast_pos.mp hpullPos
    obtain ⟨row, hrowMem, hrowEq⟩ := List.mem_filterMap.mp (List.count_pos_iff.mp hcntPos)
    split_ifs at hrowEq with hact
    simp only [Option.some.injEq, SortedMemRow.toTuple, SortedRamEvent.toTuple, Prod.mk.injEq] at hrowEq
    rcases hrowEq with ⟨hw, _, _, _, hval⟩
    rw [← hval, ← hw]
    exact hMemTab.row_val_len row hrowMem
  have hEvLenLe : events.length ≤ 2 ^ 32 := by
    have hAux : ∀ (l : List Nat) (lo B : Nat),
        l.Pairwise (· < ·) → (∀ n ∈ l, lo ≤ n ∧ n < B) → l.length ≤ B - lo := by
      intro l
      induction l with
      | nil => intro _ _ _ _; simp
      | cons x rest ih =>
          intro lo B hpw hb
          rw [List.pairwise_cons] at hpw
          have hx := hb x List.mem_cons_self
          have hrest := ih (x + 1) B hpw.2 (fun y hy => ⟨by have := hpw.1 y hy; omega, (hb y (List.mem_cons_of_mem _ hy)).2⟩)
          simp only [List.length_cons]
          omega
    have hmapLen := hAux (events.map (·.curTs)) 0 (2 ^ 32)
      (List.pairwise_map.mpr hEvSorted)
      (fun n hn => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp hn; exact ⟨Nat.zero_le _, hEvBound e he⟩)
    simpa using hmapLen
  have hMemRowsLen : (extractSortedMemRows 1 nvMemTrace).length = 11 := by
    simp [extractSortedMemRows, nvMemTrace]
  have hSmallReplay : OfflineRam.SmallCast GF'
      (max (2 ^ 32 + 2 ^ 32) (([(1, extractSortedMemRows 1 nvMemTrace)].map fun p => p.2.length).sum + 4)) :=
    OfflineRam.smallCast_zmod Aiur.Library.U32.Goldilocks.modulus (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hMemRowsLen]
      unfold Aiur.Library.U32.Goldilocks.modulus; norm_num)
  have hSmallBal : OfflineRam.SmallCast GF'
      (events.length + ([(1, extractSortedMemRows 1 nvMemTrace)].map fun p => p.2.length).sum + 1) :=
    OfflineRam.smallCast_zmod Aiur.Library.U32.Goldilocks.modulus (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hMemRowsLen]
      unfold Aiur.Library.U32.Goldilocks.modulus; omega)
  have hDirectReplay := sorted_ram_replay_sound (F := GF') (T_max := 2 ^ 32) (K := 32)
    hEvSorted hEvBound hEvValLen (by simp)
    (fun p hp => by
      simp only [List.mem_singleton] at hp; subst hp
      have hm := hMemFull (1, extractSortedMemRows 1 nvMemTrace) (by simp [nvSortedTraces])
      exact ⟨hm.1, hm.2.2⟩)
    (sortedRamFieldLedger_eq_zero_of_balance hMemBal')
    hSmallReplay hSmallBal
  -- 3. Instantiate `sorted_mutable_circuit_sound_goldilocks_toField` → big-step `EvalFn`!
  have hargs : Compiler.DecodesValues prog.enums [⟨.field, [10]⟩]
      (entryValues ([.field 10] : List (MutSourceValue GF))) := by
    simp only [entryValues, List.map_cons, List.map_nil, MutValue.mapAddress]
    exact .cons (Compiler.decode_field prog.enums 10) .nil
  have hres : (⟨.field, [40]⟩ : MutWireValue GF).decode prog.enums = some (.field 40) :=
    Compiler.decode_field prog.enums 40
  obtain ⟨source, heap, ram, _, heval, _, hrep⟩ :=
    sorted_mutable_circuit_sound_goldilocks_toField nv_orig_compiled nv_system_link nv_entry_ok
      nvCallableId [] [1] [1] [] 2 nvSortedTraces hlen nv_sorted_sat nv_sorted_bal
      nv_sorted_spec nv_sorted_disc hprep (by simp) (by simp [hMod1]) (by simp [hMod1])
      hOpWidthsSmall hSiWidthsSmall hOwnTotal hSends hMemRowsBound hRange16Len
      {} (by intro _ h; cases h)
      (by intro er her m hm
          have : er.chip = nvSortedChip := by
            simp only [extractSortedSystemMutRows, extractSortedChipMutRows, nvSortedSys,
              nvSortedTraces, List.zipWith_cons_cons, List.zipWith_nil_left, List.flatten_cons,
              List.flatten_nil, List.append_nil, nvSortedChip, ↓reduceIte, nvFnTrace,
              List.range_one, List.filterMap_cons, List.filterMap_nil, nvFnRow,
              List.mem_singleton] at her
            rw [her]; rfl
          rw [this] at hm; simp [nvSortedChip] at hm)
      (by intro er her s hs
          have : er.chip = nvSortedChip := by
            simp only [extractSortedSystemMutRows, extractSortedChipMutRows, nvSortedSys,
              nvSortedTraces, List.zipWith_cons_cons, List.zipWith_nil_left, List.flatten_cons,
              List.flatten_nil, List.append_nil, nvSortedChip, ↓reduceIte, nvFnTrace,
              List.range_one, List.filterMap_cons, List.filterMap_nil, nvFnRow,
              List.mem_singleton] at her
            rw [her]; rfl
          rw [this] at hs; simp [nvSortedChip] at hs)
      hargs hres
  cases hrep
  exact ⟨nvOrigSys, nvSortedSys, nvOrigChip, nvSortedChip, nvCallableId, nvSortedTraces,
    nvMemTrace, nvSliceTrace, events,
    sortedExpectedState events, sortedExpectedState events, heap, ram,
    nv_orig_compiled, nv_entry_ok,
    by simp [nvOrigSys], by simp [nvSortedSys],
    by decide, rfl, nv_system_link,
    fun e he => (lowerSortedMemChip_degree_le_three 1 e he).2.2,
    nv_sorted_sat, nv_sorted_bal,
    hMemTab, hSliceTab,
    hDirectReplay.2.1, hDirectReplay.2.2.2.2.1, heval⟩

end SortedNonVacuityWitness

end Aiur.Mutable.Circuit.SortedRam

