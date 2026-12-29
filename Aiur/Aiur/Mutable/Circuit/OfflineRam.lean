import Aiur.Library.U32.Goldilocks
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Offline Memory Checking (Pigeonhole RAM Chain) Soundness and Completeness

Self-contained mathematical model of offline memory checking for mutable
width-indexed pointers in Aiur.

## Protocol Model

Each mutable memory operation produces a `RamEvent F` carrying:
- `(width, addr)` identifying the mutable cell,
- `kind ∈ {alloc, read, write}`,
- `curTs : Nat`, the exact strictly increasing timestamp assigned by the
  telescoping execution tree,
- `prevTs : F`, the prover-supplied timestamp of the previous access to
  `(width, addr)` (checked for `.read`/`.write`),
- `oldVal`, `newVal : List F`, the cell contents before and after the operation.

Offline checking relies on three bus/arithmetic invariants:
1. **Allocation uniqueness (`AllocTableValid`, `allocBalance`):**
   An allocation table of distinct `(width, addr)` pairs balances all `.alloc`
   events on the allocation bus (`AllocTuple F →₀ ℤ`, lifted from `AllocTuple F →₀ F`
   under `SmallCast`).
2. **RAM multiset balance (`ramBalance`):**
   Every event pushes `(width, addr, (curTs : F), newVal)` with `+1`; every
   non-alloc event pulls `(width, addr, prevTs, oldVal)` with `-1`; every
   entry of an arbitrary (unsorted, unrestricted) `finals` list pulls
   `(width, addr, lastTs, lastVal)` with `-1`; the net `RamTuple F →₀ ℤ`
   ledger is `0` (lifted from `RamTuple F →₀ F` under `SmallCast`).
3. **Timestamp positivity (`TsRangeBound F K`):**
   Every non-alloc event satisfies `(curTs : F) - prevTs = (d + 1 : F)` for
   some `d < 2 ^ K` (e.g. `K = 48` via three 16-bit limbs).

## Main Results

- `prevTs_lt_curTs_nat`: Under `SmallCast F (T_max + 2 ^ K)`, the field range
  check enforces strict natural-number ordering `pNat < curTs`.
- `alloc_unique_per_addr`: Allocation table validity and balance force at most
  one `.alloc` event per `(width, addr)`.
- `ram_chain_pigeonhole`: For every `(width, addr)`, the filtered chronological
  event sequence starts with `.alloc` and links each subsequent non-alloc event's
  `(prevTs, oldVal)` to the immediately preceding event's `((curTs : F), newVal)`.
- `ram_replay_sound`: Chronological sequential replay from the empty store
  succeeds (`∃ finalState, replay (fun _ => none) events = some finalState`).
- `goldilocks_ram_replay_sound`: Concrete instantiation at
  `F := Aiur.Library.U32.Goldilocks.F`, `T_max = 2 ^ 44`, `K = 48`.
- `ram_replay_complete`, `ram_replay_complete_annotated`,
  `ram_replay_complete_consecutive`: Constructive completeness producing
  `allocs` and `finals` satisfying all bus balances and timestamp range bounds.
-/

namespace Aiur.Mutable.Circuit.OfflineRam

/-! ## 1. Characteristic & `SmallCast` Helpers -/

/-- Naturals below `bound` are nonzero in `F` unless zero.
Definitionally equal to `Aiur.Tiling.SmallCast`. -/
abbrev SmallCast (F : Type) [Field F] (bound : Nat) : Prop :=
  ∀ n < bound, (n : F) = 0 → n = 0

theorem smallCast_mono {F : Type} [Field F] {b₁ b₂ : Nat}
    (h : SmallCast F b₂) (hle : b₁ ≤ b₂) : SmallCast F b₁ :=
  fun n hn hzero => h n (Nat.lt_of_lt_of_le hn hle) hzero

theorem smallCast_of_charP {F : Type} [Field F] (p : Nat) [CharP F p]
    {bound : Nat} (hp : bound ≤ p) : SmallCast F bound := by
  intro n hn hzero
  have hdvd : p ∣ n := (CharP.cast_eq_zero_iff F p n).mp hzero
  exact Nat.eq_zero_of_dvd_of_lt hdvd (Nat.lt_of_lt_of_le hn hp)

theorem smallCast_of_charZero {F : Type} [Field F] [CharZero F] (bound : Nat) :
    SmallCast F bound := by
  intro n _ hzero
  exact Nat.cast_eq_zero.mp hzero

theorem smallCast_of_injOn {F : Type} [Field F] {bound : Nat}
    (h : ∀ x y : Nat, x < bound → y < bound → (x : F) = (y : F) → x = y) :
    SmallCast F bound := by
  intro n hn hzero
  have h0 : 0 < bound := Nat.lt_of_le_of_lt (Nat.zero_le n) hn
  exact h n 0 hn h0 (by simpa using hzero)

theorem smallCast_zmod (p : Nat) [Fact p.Prime] {bound : Nat} (h : bound ≤ p) :
    SmallCast (ZMod p) bound :=
  smallCast_of_charP p h

theorem smallCast_inj {F : Type} [Field F] {bound : Nat}
    (small : SmallCast F bound) {a b : Nat} (ha : a < bound) (hb : b < bound)
    (heq : (a : F) = (b : F)) : a = b := by
  rcases Nat.lt_or_ge a b with hlt | hge
  · have hzero : ((b - a : Nat) : F) = 0 := by
      rw [Nat.cast_sub hlt.le, heq, sub_self]
    have hsub := small (b - a) (by omega) hzero
    omega
  · have hzero : ((a - b : Nat) : F) = 0 := by
      rw [Nat.cast_sub hge, heq, sub_self]
    have hsub := small (a - b) (by omega) hzero
    omega

theorem smallCast_int_eq_zero {F : Type} [Field F] {bound : Nat}
    (small : SmallCast F bound) {z : ℤ} (hz : z.natAbs < bound)
    (heq : (z : F) = 0) : z = 0 := by
  cases z with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast] at hz
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at heq
    have hn := small n hz heq
    subst hn
    rfl
  | negSucc n =>
    simp only [Int.natAbs_negSucc] at hz
    simp only [Int.cast_negSucc] at heq
    have hpos : ((n + 1 : Nat) : F) = 0 := neg_eq_zero.mp heq
    have hzero := small (n + 1) hz hpos
    omega

/-! ## 2. Data Structures -/

/-- Operation kind for a mutable RAM event. -/
inductive RamOpKind where
  | alloc
  | read
  | write
  deriving Repr, BEq, DecidableEq

/-- A single chronological event on the offline RAM bus. -/
structure RamEvent (F : Type) where
  width : Nat
  addr : F
  kind : RamOpKind
  prevTs : F
  curTs : Nat
  oldVal : List F
  newVal : List F
  deriving Repr, BEq, DecidableEq

/-- An allocation-table entry granting fresh ownership of `(width, addr)`. -/
structure AllocEntry (F : Type) where
  width : Nat
  addr : F
  deriving Repr, BEq, DecidableEq

/-- An allocation table is valid when all `(width, addr)` entries are distinct. -/
def AllocTableValid {F : Type} (allocs : List (AllocEntry F)) : Prop :=
  allocs.Nodup

/-- Consecutive allocation entries `0 .. count - 1` for a single `width`. -/
def consecutiveAllocsForWidth {F : Type} [NatCast F] (width count : Nat) :
    List (AllocEntry F) :=
  (List.range count).map fun (i : Nat) => ({ width := width, addr := (i : F) } : AllocEntry F)

/-- Consecutive allocation entries `0 .. count - 1` across multiple `(width, count)` pairs. -/
def consecutiveAllocs {F : Type} [NatCast F] (widths : List (Nat × Nat)) :
    List (AllocEntry F) :=
  widths.flatMap fun p => consecutiveAllocsForWidth p.1 p.2

theorem allocTableValid_consecutiveForWidth {F : Type} [Field F]
    {width count bound : Nat} (small : SmallCast F bound) (hCount : count ≤ bound) :
    AllocTableValid (consecutiveAllocsForWidth (F := F) width count) := by
  unfold AllocTableValid consecutiveAllocsForWidth
  rw [List.nodup_map_iff_inj_on List.nodup_range]
  intro i hi j hj heq
  rw [List.mem_range] at hi hj
  have haddr : (i : F) = (j : F) := congrArg AllocEntry.addr heq
  exact smallCast_inj small (Nat.lt_of_lt_of_le hi hCount)
    (Nat.lt_of_lt_of_le hj hCount) haddr

theorem mem_consecutiveAllocsForWidth {F : Type} [NatCast F] {width count : Nat}
    {a : AllocEntry F} (ha : a ∈ consecutiveAllocsForWidth (F := F) width count) :
    a.width = width := by
  unfold consecutiveAllocsForWidth at ha
  rcases List.mem_map.mp ha with ⟨_, _, rfl⟩
  rfl

theorem allocTableValid_consecutive {F : Type} [Field F]
    {widths : List (Nat × Nat)} {bound : Nat}
    (hDistinct : (widths.map Prod.fst).Nodup)
    (small : SmallCast F bound)
    (hBound : ∀ p ∈ widths, p.2 ≤ bound) :
    AllocTableValid (consecutiveAllocs (F := F) widths) := by
  unfold AllocTableValid consecutiveAllocs
  induction widths with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hDistinct
    simp only [List.flatMap_cons, List.nodup_append]
    refine ⟨allocTableValid_consecutiveForWidth small (hBound hd (by simp)),
      ih hDistinct.2 (fun p hp => hBound p (by simp [hp])), ?_⟩
    intro x hx y hy hxy
    subst hxy
    have hxw : x.width = hd.1 := mem_consecutiveAllocsForWidth hx
    rcases List.mem_flatMap.mp hy with ⟨p, hp, hxp⟩
    have hpw : x.width = p.1 := mem_consecutiveAllocsForWidth hxp
    have hmem : hd.1 ∈ tl.map Prod.fst := List.mem_map.mpr ⟨p, hp, by omega⟩
    exact hDistinct.1 hmem

theorem allocTableValid_consecutive_of_charP {F : Type} [Field F] (p : Nat) [CharP F p]
    {widths : List (Nat × Nat)}
    (hDistinct : (widths.map Prod.fst).Nodup)
    (hBound : ∀ q ∈ widths, q.2 ≤ p) :
    AllocTableValid (consecutiveAllocs (F := F) widths) :=
  allocTableValid_consecutive hDistinct (smallCast_of_charP p (le_refl p)) hBound

theorem allocTableValid_consecutive_of_charZero {F : Type} [Field F] [CharZero F]
    {widths : List (Nat × Nat)}
    (hDistinct : (widths.map Prod.fst).Nodup) :
    AllocTableValid (consecutiveAllocs (F := F) widths) :=
  allocTableValid_consecutive hDistinct
    (smallCast_of_charZero ((widths.map Prod.snd).sum + 1))
    (fun q hq => by
      have hle : q.2 ≤ (widths.map Prod.snd).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨q, hq, rfl⟩)
      omega)

/-- A final-state sweep entry pulling a cell's final `(lastTs, lastVal)` from the RAM bus.
No sorting or distinctness assumption is placed on `finals`. -/
structure FinalEntry (F : Type) where
  width : Nat
  addr : F
  lastTs : F
  lastVal : List F
  deriving Repr, BEq, DecidableEq

/-! ## 3. Bus Tuples, Integer & Field Ledgers, and Bridges -/

/-- Allocation bus tuple `(width, addr)`. -/
abbrev AllocTuple (F : Type) := Nat × F

/-- RAM bus tuple `(width, addr, ts, val)`. -/
abbrev RamTuple (F : Type) := Nat × F × F × List F

/-- Helper: counting occurrences via `Finsupp.single _ (1 : ℤ)`. -/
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

/-- Helper: counting conditional occurrences via `if p a then Finsupp.single (f a) 1 else 0`. -/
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

/-- Helper: evaluating a field `Finsupp.single _ (1 : F)` list sum equals casting the `ℤ` sum. -/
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

/-- Helper: evaluating a conditional field `Finsupp.single _ (1 : F)` list sum equals casting the `ℤ` sum. -/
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

/-- Integer ledger pushing `+1` for each allocation-table entry. -/
noncomputable def allocPushLedger {F : Type} (allocs : List (AllocEntry F)) :
    AllocTuple F →₀ ℤ :=
  (allocs.map fun a => Finsupp.single (a.width, a.addr) (1 : ℤ)).sum

/-- Integer ledger summing `+1` for each `.alloc` event. -/
noncomputable def allocPullLedger {F : Type} (events : List (RamEvent F)) :
    AllocTuple F →₀ ℤ :=
  (events.map fun e =>
    if e.kind = .alloc then Finsupp.single (e.width, e.addr) (1 : ℤ) else 0).sum

/-- Net integer ledger on the allocation bus: `(allocs push +1) - (alloc events pull +1)`. -/
noncomputable def allocLedger {F : Type} (events : List (RamEvent F))
    (allocs : List (AllocEntry F)) : AllocTuple F →₀ ℤ :=
  allocPushLedger allocs - allocPullLedger events

/-- Exact integer balance on the allocation bus. -/
def allocBalance {F : Type} (events : List (RamEvent F))
    (allocs : List (AllocEntry F)) : Prop :=
  allocLedger events allocs = 0

/-- Field-valued ledger on the allocation bus. -/
noncomputable def allocFieldLedger {F : Type} [Ring F]
    (events : List (RamEvent F)) (allocs : List (AllocEntry F)) :
    AllocTuple F →₀ F :=
  (allocs.map fun a => Finsupp.single (a.width, a.addr) (1 : F)).sum -
  (events.map fun e =>
    if e.kind = .alloc then Finsupp.single (e.width, e.addr) (1 : F) else 0).sum

theorem allocPushLedger_apply {F : Type} [DecidableEq F]
    (allocs : List (AllocEntry F)) (t : AllocTuple F) :
    allocPushLedger allocs t =
      (allocs.countP (fun a => decide ((a.width, a.addr) = t)) : ℤ) :=
  single_one_sum_apply allocs (fun a => (a.width, a.addr)) t

theorem allocPullLedger_apply {F : Type} [DecidableEq F]
    (events : List (RamEvent F)) (t : AllocTuple F) :
    allocPullLedger events t =
      (events.countP (fun e => decide (e.kind = .alloc ∧ (e.width, e.addr) = t)) : ℤ) :=
  single_one_ite_sum_apply events (fun e => e.kind = .alloc) (fun e => (e.width, e.addr)) t

theorem allocFieldLedger_apply {F : Type} [Ring F]
    (events : List (RamEvent F)) (allocs : List (AllocEntry F)) (t : AllocTuple F) :
    allocFieldLedger events allocs t = ((allocLedger events allocs t : ℤ) : F) := by
  simp only [allocFieldLedger, allocLedger, allocPushLedger, allocPullLedger,
    Finsupp.sub_apply, Int.cast_sub]
  rw [single_one_field_sum_apply allocs, single_one_ite_field_sum_apply events]

theorem allocFieldLedger_eq_combined {F : Type} [Ring F]
    (events : List (RamEvent F)) (allocs : List (AllocEntry F)) :
    allocFieldLedger events allocs =
      (allocs.map fun a => Finsupp.single (a.width, a.addr) (1 : F)).sum +
      (events.map fun e =>
        if e.kind = .alloc then Finsupp.single (e.width, e.addr) (-1 : F) else 0).sum := by
  unfold allocFieldLedger
  rw [sub_eq_add_neg]
  congr 1
  induction events with
  | nil => simp
  | cons e rest ih =>
    simp only [List.map_cons, List.sum_cons, neg_add, ih]
    by_cases h : e.kind = .alloc <;> simp [h]

theorem allocFieldLedger_eq_zero_of_balance {F : Type} [Ring F]
    {events : List (RamEvent F)} {allocs : List (AllocEntry F)}
    (h : allocBalance events allocs) : allocFieldLedger events allocs = 0 := by
  ext t
  rw [allocFieldLedger_apply, h]
  simp

/-- Lifting field-valued allocation-bus balance to exact integer balance under `SmallCast`. -/
theorem allocBalance_of_field_ledger {F : Type} [Field F]
    {events : List (RamEvent F)} {allocs : List (AllocEntry F)} {bound : Nat}
    (small : SmallCast F bound)
    (hAllocs : allocs.length < bound)
    (hEvents : events.length < bound)
    (hField : allocFieldLedger events allocs = 0) :
    allocBalance events allocs := by
  classical
  ext t
  have hcast : ((allocLedger events allocs t : ℤ) : F) = 0 := by
    rw [← allocFieldLedger_apply, hField]
    rfl
  have hpush : allocPushLedger allocs t ≤ allocs.length := by
    rw [allocPushLedger_apply]
    exact Int.ofNat_le.mpr List.countP_le_length
  have hpush_nn : 0 ≤ allocPushLedger allocs t := by
    rw [allocPushLedger_apply]
    exact Int.natCast_nonneg _
  have hpull : allocPullLedger events t ≤ events.length := by
    rw [allocPullLedger_apply]
    exact Int.ofNat_le.mpr List.countP_le_length
  have hpull_nn : 0 ≤ allocPullLedger events t := by
    rw [allocPullLedger_apply]
    exact Int.natCast_nonneg _
  have habs : (allocLedger events allocs t).natAbs < bound := by
    have hdef : allocLedger events allocs t =
        allocPushLedger allocs t - allocPullLedger events t := rfl
    omega
  exact smallCast_int_eq_zero small habs hcast

theorem allocBalance_perm_allocs {F : Type} {events : List (RamEvent F)}
    {allocs₁ allocs₂ : List (AllocEntry F)} (hPerm : allocs₁.Perm allocs₂) :
    allocBalance events allocs₁ ↔ allocBalance events allocs₂ := by
  classical
  have hPush : allocPushLedger allocs₁ = allocPushLedger allocs₂ := by
    ext t
    rw [allocPushLedger_apply, allocPushLedger_apply]
    rw [hPerm.countP_eq]
  simp [allocBalance, allocLedger, hPush]

/-- Integer ledger pushing `+1` for each event's post-state `(width, addr, curTs, newVal)`. -/
noncomputable def ramPushLedger {F : Type} [NatCast F] (events : List (RamEvent F)) :
    RamTuple F →₀ ℤ :=
  (events.map fun e => Finsupp.single (e.width, e.addr, (e.curTs : F), e.newVal) (1 : ℤ)).sum

/-- Integer ledger summing `+1` for each non-alloc event's pre-state `(width, addr, prevTs, oldVal)`. -/
noncomputable def ramEventPullLedger {F : Type} (events : List (RamEvent F)) :
    RamTuple F →₀ ℤ :=
  (events.map fun e =>
    if e.kind ≠ .alloc then Finsupp.single (e.width, e.addr, e.prevTs, e.oldVal) (1 : ℤ) else 0).sum

/-- Integer ledger summing `+1` for each final sweep entry `(width, addr, lastTs, lastVal)`. -/
noncomputable def ramFinalPullLedger {F : Type} (finals : List (FinalEntry F)) :
    RamTuple F →₀ ℤ :=
  (finals.map fun f => Finsupp.single (f.width, f.addr, f.lastTs, f.lastVal) (1 : ℤ)).sum

/-- Net integer ledger on the RAM bus:
`(events push +1) - (non-alloc events pull +1) - (finals pull +1)`. -/
noncomputable def ramLedger {F : Type} [NatCast F]
    (events : List (RamEvent F)) (finals : List (FinalEntry F)) :
    RamTuple F →₀ ℤ :=
  ramPushLedger events - ramEventPullLedger events - ramFinalPullLedger finals

/-- Exact integer balance on the RAM bus. -/
def ramBalance {F : Type} [NatCast F]
    (events : List (RamEvent F)) (finals : List (FinalEntry F)) : Prop :=
  ramLedger events finals = 0

/-- Field-valued ledger on the RAM bus. -/
noncomputable def ramFieldLedger {F : Type} [Ring F]
    (events : List (RamEvent F)) (finals : List (FinalEntry F)) :
    RamTuple F →₀ F :=
  (events.map fun e => Finsupp.single (e.width, e.addr, (e.curTs : F), e.newVal) (1 : F)).sum -
  (events.map fun e =>
    if e.kind ≠ .alloc then Finsupp.single (e.width, e.addr, e.prevTs, e.oldVal) (1 : F) else 0).sum -
  (finals.map fun f => Finsupp.single (f.width, f.addr, f.lastTs, f.lastVal) (1 : F)).sum

theorem ramPushLedger_apply {F : Type} [NatCast F] [DecidableEq F]
    (events : List (RamEvent F)) (t : RamTuple F) :
    ramPushLedger events t =
      (events.countP (fun e => decide ((e.width, e.addr, (e.curTs : F), e.newVal) = t)) : ℤ) :=
  single_one_sum_apply events (fun e => (e.width, e.addr, (e.curTs : F), e.newVal)) t

theorem ramEventPullLedger_apply {F : Type} [DecidableEq F]
    (events : List (RamEvent F)) (t : RamTuple F) :
    ramEventPullLedger events t =
      (events.countP (fun e =>
        decide (e.kind ≠ .alloc ∧ (e.width, e.addr, e.prevTs, e.oldVal) = t)) : ℤ) :=
  single_one_ite_sum_apply events (fun e => e.kind ≠ .alloc)
    (fun e => (e.width, e.addr, e.prevTs, e.oldVal)) t

theorem ramFinalPullLedger_apply {F : Type} [DecidableEq F]
    (finals : List (FinalEntry F)) (t : RamTuple F) :
    ramFinalPullLedger finals t =
      (finals.countP (fun f => decide ((f.width, f.addr, f.lastTs, f.lastVal) = t)) : ℤ) :=
  single_one_sum_apply finals (fun f => (f.width, f.addr, f.lastTs, f.lastVal)) t

theorem ramFieldLedger_apply {F : Type} [Ring F]
    (events : List (RamEvent F)) (finals : List (FinalEntry F)) (t : RamTuple F) :
    ramFieldLedger events finals t = ((ramLedger events finals t : ℤ) : F) := by
  simp only [ramFieldLedger, ramLedger, ramPushLedger, ramEventPullLedger, ramFinalPullLedger,
    Finsupp.sub_apply, Int.cast_sub]
  rw [single_one_field_sum_apply events, single_one_ite_field_sum_apply events,
    single_one_field_sum_apply finals]

theorem ramFieldLedger_eq_combined {F : Type} [Ring F]
    (events : List (RamEvent F)) (finals : List (FinalEntry F)) :
    ramFieldLedger events finals =
      (events.map fun e =>
        Finsupp.single (e.width, e.addr, (e.curTs : F), e.newVal) (1 : F) +
        (if e.kind ≠ .alloc then
          Finsupp.single (e.width, e.addr, e.prevTs, e.oldVal) (-1 : F) else 0)).sum +
      (finals.map fun f =>
        Finsupp.single (f.width, f.addr, f.lastTs, f.lastVal) (-1 : F)).sum := by
  unfold ramFieldLedger
  have hEv :
      (events.map fun e => Finsupp.single (e.width, e.addr, (e.curTs : F), e.newVal) (1 : F)).sum -
      (events.map fun e =>
        if e.kind ≠ .alloc then
          Finsupp.single (e.width, e.addr, e.prevTs, e.oldVal) (1 : F) else 0).sum =
      (events.map fun e =>
        Finsupp.single (e.width, e.addr, (e.curTs : F), e.newVal) (1 : F) +
        (if e.kind ≠ .alloc then
          Finsupp.single (e.width, e.addr, e.prevTs, e.oldVal) (-1 : F) else 0)).sum := by
    induction events with
    | nil => simp
    | cons e rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [sub_eq_add_neg, neg_add, ← ih]
      by_cases h : e.kind = .alloc
      · simp only [h, ne_eq, not_true_eq_false, ↓reduceIte, neg_zero, add_zero]
        abel
      · simp only [ne_eq, h, not_false_eq_true, ↓reduceIte, Finsupp.single_neg]
        abel
  have hFin :
      -((finals.map fun f =>
        Finsupp.single (f.width, f.addr, f.lastTs, f.lastVal) (1 : F)).sum) =
      (finals.map fun f =>
        Finsupp.single (f.width, f.addr, f.lastTs, f.lastVal) (-1 : F)).sum := by
    induction finals with
    | nil => simp
    | cons f rest ih =>
      simp only [List.map_cons, List.sum_cons, neg_add, ih, Finsupp.single_neg]
  rw [hEv, sub_eq_add_neg, hFin]

theorem ramFieldLedger_eq_zero_of_balance {F : Type} [Ring F]
    {events : List (RamEvent F)} {finals : List (FinalEntry F)}
    (h : ramBalance events finals) : ramFieldLedger events finals = 0 := by
  ext t
  rw [ramFieldLedger_apply, h]
  simp

/-- Lifting field-valued RAM-bus balance to exact integer balance under `SmallCast`
when `events.length + finals.length < bound`. -/
theorem ramBalance_of_field_ledger {F : Type} [Field F]
    {events : List (RamEvent F)} {finals : List (FinalEntry F)} {bound : Nat}
    (small : SmallCast F bound)
    (hLen : events.length + finals.length < bound)
    (hField : ramFieldLedger events finals = 0) :
    ramBalance events finals := by
  classical
  ext t
  have hcast : ((ramLedger events finals t : ℤ) : F) = 0 := by
    rw [← ramFieldLedger_apply, hField]
    rfl
  have hpush : ramPushLedger events t ≤ events.length := by
    rw [ramPushLedger_apply]
    exact Int.ofNat_le.mpr List.countP_le_length
  have hpush_nn : 0 ≤ ramPushLedger events t := by
    rw [ramPushLedger_apply]
    exact Int.natCast_nonneg _
  have hepull : ramEventPullLedger events t ≤ events.length := by
    rw [ramEventPullLedger_apply]
    exact Int.ofNat_le.mpr List.countP_le_length
  have hepull_nn : 0 ≤ ramEventPullLedger events t := by
    rw [ramEventPullLedger_apply]
    exact Int.natCast_nonneg _
  have hfpull : ramFinalPullLedger finals t ≤ finals.length := by
    rw [ramFinalPullLedger_apply]
    exact Int.ofNat_le.mpr List.countP_le_length
  have hfpull_nn : 0 ≤ ramFinalPullLedger finals t := by
    rw [ramFinalPullLedger_apply]
    exact Int.natCast_nonneg _
  have habs : (ramLedger events finals t).natAbs < bound := by
    have hdef : ramLedger events finals t =
        ramPushLedger events t - ramEventPullLedger events t - ramFinalPullLedger finals t := rfl
    omega
  exact smallCast_int_eq_zero small habs hcast

/-! ## 4. Timestamp Range Bounds & 3×16-bit Limbs -/

/-- `K`-bit positivity bound on timestamp increments for non-alloc events:
`(curTs : F) - prevTs = ((d + 1 : Nat) : F)` for some `d < 2 ^ K`. -/
def TsRangeBound (F : Type) [Field F] (K : Nat) (e : RamEvent F) : Prop :=
  e.kind ≠ .alloc → ∃ d : Nat, d < 2 ^ K ∧ (e.curTs : F) - e.prevTs = ((d + 1 : Nat) : F)

/-- Three 16-bit limbs decomposing `(curTs : F) - prevTs - 1` witness `TsRangeBound F 48`. -/
theorem tsRangeBound_of_three_u16_limbs {F : Type} [Field F] {e : RamEvent F}
    (h : e.kind ≠ .alloc →
      ∃ l0 l1 l2 : Nat,
        l0 < 2 ^ 16 ∧ l1 < 2 ^ 16 ∧ l2 < 2 ^ 16 ∧
        (e.curTs : F) - e.prevTs - 1 =
          (l0 : F) + (2 ^ 16 : F) * (l1 : F) + (2 ^ 32 : F) * (l2 : F)) :
    TsRangeBound F 48 e := by
  intro hne
  rcases h hne with ⟨l0, l1, l2, h0, h1, h2, heq⟩
  refine ⟨l0 + 2 ^ 16 * l1 + 2 ^ 32 * l2, by omega, ?_⟩
  push_cast
  linear_combination heq

/-- Conversely, `TsRangeBound F 48` yields a 3×16-bit limb decomposition. -/
theorem three_u16_limbs_of_tsRangeBound {F : Type} [Field F] {e : RamEvent F}
    (h : TsRangeBound F 48 e) :
    e.kind ≠ .alloc →
      ∃ l0 l1 l2 : Nat,
        l0 < 2 ^ 16 ∧ l1 < 2 ^ 16 ∧ l2 < 2 ^ 16 ∧
        (e.curTs : F) - e.prevTs - 1 =
          (l0 : F) + (2 ^ 16 : F) * (l1 : F) + (2 ^ 32 : F) * (l2 : F) := by
  intro hne
  rcases h hne with ⟨d, hd, heq⟩
  refine ⟨d % 2 ^ 16, (d / 2 ^ 16) % 2 ^ 16, d / 2 ^ 32, by omega, by omega, by omega, ?_⟩
  have hnat : d = d % 2 ^ 16 + 2 ^ 16 * ((d / 2 ^ 16) % 2 ^ 16) + 2 ^ 32 * (d / 2 ^ 32) := by
    omega
  have hcast : (d : F) =
      ((d % 2 ^ 16 : Nat) : F) + (2 ^ 16 : F) * (((d / 2 ^ 16) % 2 ^ 16 : Nat) : F) +
        (2 ^ 32 : F) * ((d / 2 ^ 32 : Nat) : F) := by
    conv_lhs => rw [hnat]
    push_cast
    ring
  push_cast at heq
  linear_combination heq + hcast

/-- Under `SmallCast F (T_max + 2 ^ K)` (for instance `CharP F p` with `T_max + 2 ^ K ≤ p`,
a fortiori `T_max + 2 ^ K + 1 ≤ p`, or `CharZero F`), the range-checked difference
`(curTs : F) - prevTs = ((d + 1 : Nat) : F)` with `d < 2 ^ K` implies strict natural-number
ordering `pNat < curTs`. -/
theorem prevTs_lt_curTs_nat {F : Type} [Field F]
    {T_max K curTs pNat : Nat} {prevTs : F}
    (small : SmallCast F (T_max + 2 ^ K))
    (hCur : curTs < T_max) (hPrev : pNat < T_max)
    (hCast : prevTs = (pNat : F))
    (hDiff : ∃ d : Nat, d < 2 ^ K ∧ (curTs : F) - prevTs = ((d + 1 : Nat) : F)) :
    pNat < curTs := by
  rcases hDiff with ⟨d, hd, heq⟩
  have hEqF : (curTs : F) = ((pNat + d + 1 : Nat) : F) := by
    rw [hCast] at heq
    push_cast at heq ⊢
    linear_combination heq
  have hCurBound : curTs < T_max + 2 ^ K := Nat.lt_of_lt_of_le hCur (Nat.le_add_right _ _)
  have hSumBound : pNat + d + 1 < T_max + 2 ^ K := by omega
  have hNat : curTs = pNat + d + 1 := smallCast_inj small hCurBound hSumBound hEqF
  omega

/-! ## 5. Sequential Mutable Store Semantics (`Replay`) -/

/-- Mutable store mapping `(width, addr)` to its currently stored word list. -/
abbrev RamMap (F : Type) := (Nat × F) → Option (List F)

/-- Single-step sequential execution of a `RamEvent` against `state`. -/
def replayStep {F : Type} [DecidableEq F] (state : RamMap F) (e : RamEvent F) :
    Option (RamMap F) :=
  match e.kind with
  | .alloc =>
    if state (e.width, e.addr) = none ∧ e.newVal.length = e.width then
      some (Function.update state (e.width, e.addr) (some e.newVal))
    else
      none
  | .read =>
    if state (e.width, e.addr) = some e.oldVal ∧ e.newVal = e.oldVal then
      some state
    else
      none
  | .write =>
    if state (e.width, e.addr) = some e.oldVal ∧ e.newVal.length = e.width then
      some (Function.update state (e.width, e.addr) (some e.newVal))
    else
      none

/-- Chronological fold of `replayStep` over a list of `RamEvent`s. -/
def replay {F : Type} [DecidableEq F] (state : RamMap F) :
    List (RamEvent F) → Option (RamMap F)
  | [] => some state
  | e :: rest =>
    match replayStep state e with
    | some state' => replay state' rest
    | none => none

/-- The store state induced by a chronological prefix of events:
each `(w, a)` holds the `newVal` of its latest event, or `none` if never accessed. -/
def expectedState {F : Type} [DecidableEq F] (events : List (RamEvent F)) : RamMap F :=
  fun (w, a) =>
    ((events.filter (fun e => decide (e.width = w ∧ e.addr = a))).getLast?).map (·.newVal)

theorem expectedState_nil {F : Type} [DecidableEq F] :
    expectedState ([] : List (RamEvent F)) = fun _ => none := rfl

theorem expectedState_append_singleton {F : Type} [DecidableEq F]
    (pref : List (RamEvent F)) (e : RamEvent F) :
    expectedState (pref ++ [e]) =
      Function.update (expectedState pref) (e.width, e.addr) (some e.newVal) := by
  funext ⟨w, a⟩
  by_cases h : (w, a) = (e.width, e.addr)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    simp [expectedState, List.filter_append, Function.update]
  · have hne : ¬ (e.width = w ∧ e.addr = a) := by
      intro ⟨hw, ha⟩
      exact h (Prod.ext hw.symm ha.symm)
    simp [expectedState, List.filter_append, h, hne, Function.update]

/-! ## 6. Core Soundness Theorems -/

/-- Helper: if two distinct indices satisfy `p`, then `countP p ≥ 2`. -/
private theorem two_le_countP_of_ne {α : Type*} {l : List α} {p : α → Bool}
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (hne : i ≠ j)
    (hpi : p l[i] = true) (hpj : p l[j] = true) :
    2 ≤ l.countP p := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons hd tl ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j' =>
        simp only [List.getElem_cons_zero] at hpi
        simp only [List.getElem_cons_succ] at hpj
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
        have hpos : 0 < tl.countP p :=
          List.countP_pos_iff.mpr ⟨tl[j'], List.getElem_mem hj, hpj⟩
        simp only [List.countP_cons, hpi, ↓reduceIte]
        omega
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_succ] at hpi
        simp only [List.getElem_cons_zero] at hpj
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
        have hpos : 0 < tl.countP p :=
          List.countP_pos_iff.mpr ⟨tl[i'], List.getElem_mem hi, hpi⟩
        simp only [List.countP_cons, hpj, ↓reduceIte]
        omega
      | succ j' =>
        simp only [List.getElem_cons_succ] at hpi hpj
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi hj
        have hne' : i' ≠ j' := fun h => hne (congrArg Nat.succ h)
        have htl := ih hi hj hne' hpi hpj
        simp only [List.countP_cons]
        split <;> omega

/-- Helper: in a `Nodup` list, any element appears at most once under `countP (decide (· = x))`. -/
private theorem nodup_countP_eq_le_one {α : Type*} [DecidableEq α]
    {l : List α} (hnd : l.Nodup) (x : α) :
    l.countP (fun y => decide (y = x)) ≤ 1 := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.countP_cons]
    by_cases h : hd = x
    · subst h
      have hzero : tl.countP (fun y => decide (y = hd)) = 0 := by
        rw [List.countP_eq_zero]
        intro y hy
        simp only [decide_eq_true_eq]
        exact fun heq => hnd.1 (heq ▸ hy)
      simp [hzero]
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2

/-- Helper: in a `Nodup` list of `AllocEntry F`, at most one entry maps to a given `(width, addr)`. -/
private theorem allocPushLedger_le_one {F : Type} [DecidableEq F]
    {allocs : List (AllocEntry F)} (hValid : AllocTableValid allocs)
    (t : AllocTuple F) : allocPushLedger allocs t ≤ 1 := by
  rw [allocPushLedger_apply]
  have heq : allocs.countP (fun a => decide ((a.width, a.addr) = t)) =
      allocs.countP (fun a => decide (a = ⟨t.1, t.2⟩)) := by
    congr 1
    funext entry
    rcases entry with ⟨w, a⟩
    rcases t with ⟨tw, ta⟩
    by_cases hw : w = tw <;> by_cases ha : a = ta <;> simp [hw, ha]
  rw [heq]
  exact Int.ofNat_le.mpr (nodup_countP_eq_le_one hValid ⟨t.1, t.2⟩)

/-- Allocation table validity and allocation-bus balance force at most one `.alloc`
event per `(width, addr)` across `events`. -/
theorem alloc_unique_per_addr {F : Type} [DecidableEq F]
    {events : List (RamEvent F)} {allocs : List (AllocEntry F)}
    (hValid : AllocTableValid allocs)
    (hBal : allocBalance events allocs)
    {i j : Nat} (hi : i < events.length) (hj : j < events.length)
    (hki : events[i].kind = .alloc) (hkj : events[j].kind = .alloc)
    (hw : events[i].width = events[j].width) (ha : events[i].addr = events[j].addr) :
    i = j := by
  by_contra hne
  let t : AllocTuple F := (events[i].width, events[i].addr)
  have hle1 : allocPushLedger allocs t ≤ 1 := allocPushLedger_le_one hValid t
  have hbal_t : allocPushLedger allocs t = allocPullLedger events t := by
    have h0 := congrArg (fun f => f t) hBal
    simp only [allocLedger, Finsupp.sub_apply, Finsupp.zero_apply] at h0
    omega
  have hge2 : 2 ≤ events.countP (fun e => decide (e.kind = .alloc ∧ (e.width, e.addr) = t)) :=
    two_le_countP_of_ne hi hj hne
      (by simp [t, hki])
      (by simp [t, hkj, hw, ha])
  rw [allocPullLedger_apply] at hbal_t
  omega

/-- Helper: in `events.filter (·.width = w ∧ ·.addr = a)`, at most one event has `kind = .alloc`. -/
private theorem filtered_alloc_count_le_one {F : Type} [DecidableEq F]
    {events : List (RamEvent F)} {allocs : List (AllocEntry F)}
    (hValid : AllocTableValid allocs) (hBal : allocBalance events allocs)
    (w : Nat) (a : F) :
    (events.filter (fun e => decide (e.width = w ∧ e.addr = a))).countP
      (fun e => decide (e.kind = .alloc)) ≤ 1 := by
  rw [List.countP_filter]
  have hpred : (fun e : RamEvent F =>
      (decide (e.kind = .alloc) && decide (e.width = w ∧ e.addr = a))) =
      (fun e : RamEvent F => decide (e.kind = .alloc ∧ (e.width, e.addr) = (w, a))) := by
    funext e
    by_cases hk : e.kind = .alloc <;> by_cases hw : e.width = w <;> by_cases ha : e.addr = a <;>
      simp [hk, hw, ha]
  rw [hpred]
  have hle1 : allocPushLedger allocs (w, a) ≤ 1 := allocPushLedger_le_one hValid (w, a)
  have hbal_t : allocPushLedger allocs (w, a) = allocPullLedger events (w, a) := by
    have h0 := congrArg (fun f => f (w, a)) hBal
    simp only [allocLedger, Finsupp.sub_apply, Finsupp.zero_apply] at h0
    omega
  rw [allocPullLedger_apply] at hbal_t
  omega

/-- Helper: `Pairwise (<)` on `curTs` implies strict monotonicity by index. -/
private theorem pairwise_lt_getElem {F : Type} {es : List (RamEvent F)}
    (hSorted : es.Pairwise (fun a b => a.curTs < b.curTs))
    {i j : Nat} (hi : i < es.length) (hj : j < es.length) (hij : i < j) :
    es[i].curTs < es[j].curTs :=
  List.pairwise_iff_getElem.mp hSorted i j hi hj hij

/-- Helper: `Pairwise (<)` on `curTs` reflects strict inequality to indices. -/
private theorem pairwise_lt_idx_of_curTs_lt {F : Type} {es : List (RamEvent F)}
    (hSorted : es.Pairwise (fun a b => a.curTs < b.curTs))
    {i j : Nat} (hi : i < es.length) (hj : j < es.length)
    (hlt : es[i].curTs < es[j].curTs) : i < j := by
  by_contra hge
  rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hji
  · exact Nat.lt_irrefl _ hlt
  · have hrev := pairwise_lt_getElem hSorted hj hi hji
    omega

/-- **Core Offline RAM Pigeonhole Soundness Theorem (`ram_chain_pigeonhole`).**

Given a chronologically sorted event stream with timestamps `< T_max`, a valid
balanced allocation table, a balanced RAM ledger (with an unrestricted `finals`
list), `K`-bit timestamp positivity bounds on all non-alloc events, and
`SmallCast F (T_max + 2 ^ K)`:

For every cell `(w, a)`, letting `es := events.filter (fun e => decide (e.width = w ∧ e.addr = a))`:
1. If `es = e0 :: rest`, then `e0.kind = .alloc`.
2. For every `j` with `j + 1 < es.length`, `es[j + 1]` is non-alloc and pulls
   exactly `es[j]`'s timestamp `(es[j].curTs : F)` and value `es[j].newVal`. -/
theorem ram_chain_pigeonhole {F : Type} [Field F] [DecidableEq F]
    {T_max K : Nat}
    {events : List (RamEvent F)} {allocs : List (AllocEntry F)} {finals : List (FinalEntry F)}
    (hSorted : events.Pairwise (fun a b => a.curTs < b.curTs))
    (hBound : ∀ e ∈ events, e.curTs < T_max)
    (hValid : AllocTableValid allocs)
    (hAllocBal : allocBalance events allocs)
    (hRamBal : ramBalance events finals)
    (hRange : ∀ e ∈ events, TsRangeBound F K e)
    (hSmall : SmallCast F (T_max + 2 ^ K))
    (w : Nat) (a : F) :
    let es := events.filter (fun e => decide (e.width = w ∧ e.addr = a))
    (∀ e0 rest, es = e0 :: rest → e0.kind = .alloc) ∧
    (∀ j (hj : j + 1 < es.length),
      es[j + 1].kind ≠ .alloc ∧
      es[j + 1].prevTs = ((es[j]'(by omega)).curTs : F) ∧
      es[j + 1].oldVal = (es[j]'(by omega)).newVal) := by
  intro es
  have hEsSorted : es.Pairwise (fun x y => x.curTs < y.curTs) :=
    hSorted.filter _
  have hEsMem : ∀ e ∈ es, e ∈ events ∧ e.width = w ∧ e.addr = a := by
    intro e he
    have hm := List.mem_filter.mp he
    exact ⟨hm.1, of_decide_eq_true hm.2⟩
  -- Pointwise RAM inequality on `(w, a, ts, val)`: event pulls ≤ pushes in `es`.
  have hPullLePush : ∀ (ts : F) (val : List F),
      es.countP (fun e => decide (e.kind ≠ .alloc ∧ e.prevTs = ts ∧ e.oldVal = val)) ≤
      es.countP (fun e => decide ((e.curTs : F) = ts ∧ e.newVal = val)) := by
    intro ts val
    let t : RamTuple F := (w, a, ts, val)
    have h0 := congrArg (fun f => f t) hRamBal
    simp only [ramLedger, Finsupp.sub_apply, Finsupp.zero_apply] at h0
    have hfpull_nn : 0 ≤ ramFinalPullLedger finals t := by
      rw [ramFinalPullLedger_apply]
      exact Int.natCast_nonneg _
    have hleZ : ramEventPullLedger events t ≤ ramPushLedger events t := by omega
    rw [ramEventPullLedger_apply, ramPushLedger_apply] at hleZ
    have hleN : events.countP (fun e =>
        decide (e.kind ≠ .alloc ∧ (e.width, e.addr, e.prevTs, e.oldVal) = t)) ≤
        events.countP (fun e =>
          decide ((e.width, e.addr, (e.curTs : F), e.newVal) = t)) :=
      Int.ofNat_le.mp hleZ
    have hEqPull : es.countP (fun e => decide (e.kind ≠ .alloc ∧ e.prevTs = ts ∧ e.oldVal = val)) =
        events.countP (fun e =>
          decide (e.kind ≠ .alloc ∧ (e.width, e.addr, e.prevTs, e.oldVal) = t)) := by
      rw [List.countP_filter]
      congr 1
      funext e
      by_cases hw : e.width = w <;> by_cases ha : e.addr = a <;>
        by_cases hk : e.kind ≠ .alloc <;> by_cases hts : e.prevTs = ts <;>
        by_cases hv : e.oldVal = val <;> simp [t, hw, ha, hk, hts, hv]
    have hEqPush : es.countP (fun e => decide ((e.curTs : F) = ts ∧ e.newVal = val)) =
        events.countP (fun e =>
          decide ((e.width, e.addr, (e.curTs : F), e.newVal) = t)) := by
      rw [List.countP_filter]
      congr 1
      funext e
      by_cases hw : e.width = w <;> by_cases ha : e.addr = a <;>
        by_cases hts : (e.curTs : F) = ts <;> by_cases hv : e.newVal = val <;>
        simp [t, hw, ha, hts, hv]
    rw [hEqPull, hEqPush]
    exact hleN
  -- Distinct indices in `es` have distinct cast timestamps `(es[m].curTs : F)`.
  have hTsInj : ∀ {i j : Nat} (hi : i < es.length) (hj : j < es.length),
      (es[i].curTs : F) = (es[j].curTs : F) → i = j := by
    intro i j hi hj hcast
    have hbi : es[i].curTs < T_max := hBound _ (hEsMem _ (List.getElem_mem hi)).1
    have hbj : es[j].curTs < T_max := hBound _ (hEsMem _ (List.getElem_mem hj)).1
    have hnat : es[i].curTs = es[j].curTs :=
      smallCast_inj hSmall
        (Nat.lt_of_lt_of_le hbi (Nat.le_add_right _ _))
        (Nat.lt_of_lt_of_le hbj (Nat.le_add_right _ _)) hcast
    rcases Nat.lt_trichotomy i j with hlt | heq | hgt
    · have := pairwise_lt_getElem hEsSorted hi hj hlt
      omega
    · exact heq
    · have := pairwise_lt_getElem hEsSorted hj hi hgt
      omega
  -- Hence every `(ts, val)` is pushed at most once in `es`.
  have hPushLeOne : ∀ (ts : F) (val : List F),
      es.countP (fun e => decide ((e.curTs : F) = ts ∧ e.newVal = val)) ≤ 1 := by
    intro ts val
    by_contra hgt
    have h2 : 2 ≤ es.countP (fun e => decide ((e.curTs : F) = ts ∧ e.newVal = val)) := by omega
    have hSub : ∀ (l : List (RamEvent F)) (p : RamEvent F → Bool),
        2 ≤ l.countP p →
        ∃ i j, ∃ (hi : i < l.length) (hj : j < l.length),
          i ≠ j ∧ p l[i] = true ∧ p l[j] = true := by
      intro l p
      induction l with
      | nil => simp
      | cons hd tl ih =>
        intro hcnt
        simp only [List.countP_cons] at hcnt
        by_cases hhd : p hd = true
        · simp only [hhd, ↓reduceIte] at hcnt
          have hpos : 0 < tl.countP p := by omega
          rcases List.countP_pos_iff.mp hpos with ⟨x, hxmem, hxp⟩
          rcases List.getElem_of_mem hxmem with ⟨j, hj, rfl⟩
          exact ⟨0, j + 1, by simp, by simp [hj], Nat.zero_ne_add_one j,
            by simpa using hhd, by simpa using hxp⟩
        · simp only [hhd] at hcnt
          have hcnt' : 2 ≤ tl.countP p := by simpa using hcnt
          rcases ih hcnt' with ⟨i, j, hi, hj, hne, hpi, hpj⟩
          exact ⟨i + 1, j + 1, by simp [hi], by simp [hj], by omega,
            by simpa using hpi, by simpa using hpj⟩
    rcases hSub es (fun e => decide ((e.curTs : F) = ts ∧ e.newVal = val)) h2 with
      ⟨i, j, hi, hj, hne, hpi, hpj⟩
    have hti : (es[i].curTs : F) = ts := (of_decide_eq_true hpi).1
    have htj : (es[j].curTs : F) = ts := (of_decide_eq_true hpj).1
    exact hne (hTsInj hi hj (hti.trans htj.symm))
  -- Every non-alloc event `es[i]` has a unique strictly earlier predecessor `k < i`.
  have hPredExists : ∀ {i : Nat} (hi : i < es.length), es[i].kind ≠ .alloc →
      ∃ k, ∃ (hk : k < es.length),
        k < i ∧ es[i].prevTs = (es[k].curTs : F) ∧ es[i].oldVal = es[k].newVal := by
    intro i hi hne
    have hPullPos : 1 ≤ es.countP (fun e =>
        decide (e.kind ≠ .alloc ∧ e.prevTs = es[i].prevTs ∧ e.oldVal = es[i].oldVal)) := by
      have hpos : 0 < es.countP (fun e =>
          decide (e.kind ≠ .alloc ∧ e.prevTs = es[i].prevTs ∧ e.oldVal = es[i].oldVal)) :=
        List.countP_pos_iff.mpr ⟨es[i], List.getElem_mem hi, by simp [hne]⟩
      omega
    have hPushPos : 0 < es.countP (fun e =>
        decide ((e.curTs : F) = es[i].prevTs ∧ e.newVal = es[i].oldVal)) := by
      have := hPullLePush es[i].prevTs es[i].oldVal
      omega
    rcases List.countP_pos_iff.mp hPushPos with ⟨x, hxmem, hxp⟩
    rcases List.getElem_of_mem hxmem with ⟨k, hk, rfl⟩
    rcases of_decide_eq_true hxp with ⟨hts, hval⟩
    have hCurBound : es[i].curTs < T_max := hBound _ (hEsMem _ (List.getElem_mem hi)).1
    have hPrevBound : es[k].curTs < T_max := hBound _ (hEsMem _ (List.getElem_mem hk)).1
    have hDiff := hRange _ (hEsMem _ (List.getElem_mem hi)).1 hne
    have hTsLt : es[k].curTs < es[i].curTs :=
      prevTs_lt_curTs_nat hSmall hCurBound hPrevBound hts.symm hDiff
    have hklt : k < i := pairwise_lt_idx_of_curTs_lt hEsSorted hk hi hTsLt
    exact ⟨k, hk, hklt, hts.symm, hval.symm⟩
  -- Two distinct non-alloc events cannot pull the same predecessor `k`.
  have hPredInj : ∀ {i₁ i₂ k : Nat} (hi₁ : i₁ < es.length) (hi₂ : i₂ < es.length)
      (hk : k < es.length),
      es[i₁].kind ≠ .alloc → es[i₂].kind ≠ .alloc →
      es[i₁].prevTs = (es[k].curTs : F) → es[i₁].oldVal = es[k].newVal →
      es[i₂].prevTs = (es[k].curTs : F) → es[i₂].oldVal = es[k].newVal →
      i₁ = i₂ := by
    intro i₁ i₂ k hi₁ hi₂ hk hne₁ hne₂ hts₁ hv₁ hts₂ hv₂
    by_contra hne
    have hge2 : 2 ≤ es.countP (fun e =>
        decide (e.kind ≠ .alloc ∧ e.prevTs = (es[k].curTs : F) ∧ e.oldVal = es[k].newVal)) :=
      two_le_countP_of_ne hi₁ hi₂ hne
        (by simp [hne₁, hts₁, hv₁])
        (by simp [hne₂, hts₂, hv₂])
    have hlePush := hPullLePush (es[k].curTs : F) es[k].newVal
    have hleOne := hPushLeOne (es[k].curTs : F) es[k].newVal
    omega
  -- Part 1: If `es = e0 :: rest`, then `e0.kind = .alloc`.
  have hHeadAlloc : ∀ e0 rest, es = e0 :: rest → e0.kind = .alloc := by
    intro e0 rest heq
    by_contra hne
    have h0 : 0 < es.length := by simp [heq]
    have hne0 : es[0].kind ≠ .alloc := by simpa [heq] using hne
    rcases hPredExists h0 hne0 with ⟨k, _, hklt, _, _⟩
    omega
  -- Every index `j + 1 < es.length` is non-alloc (by `filtered_alloc_count_le_one`).
  have hTailNonAlloc : ∀ j (hj : j + 1 < es.length), es[j + 1].kind ≠ .alloc := by
    intro j hj halloc
    have h0 : 0 < es.length := by omega
    have h0Alloc : es[0].kind = .alloc := by
      have hCons : ∃ e0 rest, es = e0 :: rest := List.exists_cons_of_ne_nil (by
        intro hnil; simp [hnil] at h0)
      rcases hCons with ⟨e0, rest, hEq⟩
      have ha0 := hHeadAlloc e0 rest hEq
      have hget0 : es[0] = e0 := by simp [hEq]
      rw [hget0]
      exact ha0
    have hge2 : 2 ≤ es.countP (fun e => decide (e.kind = .alloc)) :=
      two_le_countP_of_ne h0 hj (Nat.zero_ne_add_one j)
        (by simp [h0Alloc]) (by simp [halloc])
    have hle1 : es.countP (fun e => decide (e.kind = .alloc)) ≤ 1 :=
      filtered_alloc_count_le_one hValid hAllocBal w a
    omega
  -- Part 2: Strong induction on `j`: `es[j + 1]` must pull `es[j]`.
  have hChain : ∀ j (hj : j + 1 < es.length),
      es[j + 1].kind ≠ .alloc ∧
      es[j + 1].prevTs = ((es[j]'(by omega)).curTs : F) ∧
      es[j + 1].oldVal = (es[j]'(by omega)).newVal := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      have hne := hTailNonAlloc j hj
      rcases hPredExists hj hne with ⟨k, hk, hklt, hts, hval⟩
      have hkj : k = j := by
        by_contra hkne
        have hlt : k < j := by omega
        have hk1 : k + 1 < es.length := by omega
        rcases ih k hlt hk1 with ⟨hne_k1, hts_k1, hval_k1⟩
        have heqIdx : k + 1 = j + 1 :=
          hPredInj hk1 hj hk hne_k1 hne hts_k1 hval_k1 hts hval
        omega
      subst hkj
      exact ⟨hne, hts, hval⟩
  exact ⟨hHeadAlloc, hChain⟩

/-- `ram_chain_pigeonhole` specialized to any field of characteristic `p` with
`T_max + 2 ^ K + 1 ≤ p`. -/
theorem ram_chain_pigeonhole_of_charP {F : Type} [Field F] [DecidableEq F] (p : Nat) [CharP F p]
    {T_max K : Nat}
    {events : List (RamEvent F)} {allocs : List (AllocEntry F)} {finals : List (FinalEntry F)}
    (hSorted : events.Pairwise (fun a b => a.curTs < b.curTs))
    (hBound : ∀ e ∈ events, e.curTs < T_max)
    (hValid : AllocTableValid allocs)
    (hAllocBal : allocBalance events allocs)
    (hRamBal : ramBalance events finals)
    (hRange : ∀ e ∈ events, TsRangeBound F K e)
    (hChar : T_max + 2 ^ K + 1 ≤ p)
    (w : Nat) (a : F) :
    let es := events.filter (fun e => decide (e.width = w ∧ e.addr = a))
    (∀ e0 rest, es = e0 :: rest → e0.kind = .alloc) ∧
    (∀ j (hj : j + 1 < es.length),
      es[j + 1].kind ≠ .alloc ∧
      es[j + 1].prevTs = ((es[j]'(by omega)).curTs : F) ∧
      es[j + 1].oldVal = (es[j]'(by omega)).newVal) :=
  ram_chain_pigeonhole hSorted hBound hValid hAllocBal hRamBal hRange
    (smallCast_of_charP p (by omega)) w a

/-- `ram_chain_pigeonhole` specialized to any field of characteristic zero. -/
theorem ram_chain_pigeonhole_of_charZero {F : Type} [Field F] [DecidableEq F] [CharZero F]
    {T_max K : Nat}
    {events : List (RamEvent F)} {allocs : List (AllocEntry F)} {finals : List (FinalEntry F)}
    (hSorted : events.Pairwise (fun a b => a.curTs < b.curTs))
    (hBound : ∀ e ∈ events, e.curTs < T_max)
    (hValid : AllocTableValid allocs)
    (hAllocBal : allocBalance events allocs)
    (hRamBal : ramBalance events finals)
    (hRange : ∀ e ∈ events, TsRangeBound F K e)
    (w : Nat) (a : F) :
    let es := events.filter (fun e => decide (e.width = w ∧ e.addr = a))
    (∀ e0 rest, es = e0 :: rest → e0.kind = .alloc) ∧
    (∀ j (hj : j + 1 < es.length),
      es[j + 1].kind ≠ .alloc ∧
      es[j + 1].prevTs = ((es[j]'(by omega)).curTs : F) ∧
      es[j + 1].oldVal = (es[j]'(by omega)).newVal) :=
  ram_chain_pigeonhole hSorted hBound hValid hAllocBal hRamBal hRange
    (smallCast_of_charZero (T_max + 2 ^ K)) w a

/-- Exact characterization of sequential replay under the offline RAM invariants:
replaying `events` from the empty store produces `some (expectedState events)`. -/
theorem ram_replay_eq_expectedState {F : Type} [Field F] [DecidableEq F]
    {T_max K : Nat}
    {events : List (RamEvent F)} {allocs : List (AllocEntry F)} {finals : List (FinalEntry F)}
    (hSorted : events.Pairwise (fun a b => a.curTs < b.curTs))
    (hBound : ∀ e ∈ events, e.curTs < T_max)
    (hRead : ∀ e ∈ events, e.kind = .read → e.newVal = e.oldVal)
    (hWidth : ∀ e ∈ events, e.newVal.length = e.width)
    (hValid : AllocTableValid allocs)
    (hAllocBal : allocBalance events allocs)
    (hRamBal : ramBalance events finals)
    (hRange : ∀ e ∈ events, TsRangeBound F K e)
    (hSmall : SmallCast F (T_max + 2 ^ K)) :
    replay (fun _ => none) events = some (expectedState events) := by
  have hAux : ∀ pref suff, events = pref ++ suff →
      replay (expectedState pref) suff = some (expectedState (pref ++ suff)) := by
    intro pref suff
    induction suff generalizing pref with
    | nil =>
      intro _
      simp [replay]
    | cons e rest ih =>
      intro heq
      have heMem : e ∈ events := by rw [heq]; simp
      have hChain := ram_chain_pigeonhole hSorted hBound hValid hAllocBal hRamBal hRange hSmall
        e.width e.addr
      let p : RamEvent F → Bool := fun x => decide (x.width = e.width ∧ x.addr = e.addr)
      have hEs : events.filter p = pref.filter p ++ e :: rest.filter p := by
        rw [heq, List.filter_append, List.filter_cons]
        simp [p]
      have hStep : replayStep (expectedState pref) e = some (expectedState (pref ++ [e])) := by
        cases hPref : pref.filter p with
        | nil =>
          have hEs' : events.filter p = e :: rest.filter p := by rw [hEs, hPref]; rfl
          have hKind : e.kind = .alloc := hChain.1 e (rest.filter p) hEs'
          have hNone : expectedState pref (e.width, e.addr) = none := by
            unfold expectedState
            change ((pref.filter p).getLast?).map (·.newVal) = none
            rw [hPref]
            rfl
          have hLen : e.newVal.length = e.width := hWidth e heMem
          rw [expectedState_append_singleton]
          simp [replayStep, hKind, hNone, hLen]
        | cons x xs =>
          let j := xs.length
          have hj : j + 1 < (events.filter p).length := by
            rw [hEs, hPref, List.length_append, List.length_cons]
            simp only [List.length_cons, j]
            omega
          have hLink := hChain.2 j hj
          have hEj1 : (events.filter p)[j + 1]'hj = e := by
            simp only [hEs, hPref]
            rw [List.getElem_append_right (by simp [j])]
            simp [j]
          have hEj : (events.filter p)[j]'(by omega) = (x :: xs).getLast (List.cons_ne_nil x xs) := by
            have hjlt : j < (x :: xs).length := by simp [j]
            simp only [hEs, hPref]
            rw [List.getElem_append_left hjlt, List.getLast_eq_getElem]
            simp [j]
          rw [hEj1, hEj] at hLink
          have hPrevVal : expectedState pref (e.width, e.addr) = some e.oldVal := by
            unfold expectedState
            change ((pref.filter p).getLast?).map (·.newVal) = some e.oldVal
            rw [hPref, List.getLast?_eq_some_getLast (List.cons_ne_nil x xs)]
            exact congrArg some hLink.2.2.symm
          cases hKind : e.kind with
          | alloc => exact absurd hKind hLink.1
          | read =>
            have hValEq : e.newVal = e.oldVal := hRead e heMem hKind
            have hUpd : Function.update (expectedState pref) (e.width, e.addr) (some e.newVal) =
                expectedState pref := by
              funext k
              by_cases hk : k = (e.width, e.addr)
              · subst hk
                simp [Function.update, hPrevVal, hValEq]
              · simp [Function.update, hk]
            rw [expectedState_append_singleton, hUpd]
            simp [replayStep, hKind, hPrevVal, hValEq]
          | write =>
            have hLen : e.newVal.length = e.width := hWidth e heMem
            rw [expectedState_append_singleton]
            simp [replayStep, hKind, hPrevVal, hLen]
      simp only [replay, hStep]
      have hNext := ih (pref ++ [e]) (by simpa [List.append_assoc] using heq)
      simpa [List.append_assoc] using hNext
  simpa [expectedState_nil] using hAux [] events rfl

/-- **Offline RAM Sequential Replay Soundness (`ram_replay_sound`).**

Under the offline RAM invariants (strictly increasing timestamps `< T_max`,
read preservation, width consistency, valid balanced allocation table, balanced
RAM ledger, `K`-bit timestamp range bounds, and `SmallCast F (T_max + 2 ^ K)`),
sequential chronological replay from the empty store succeeds. -/
theorem ram_replay_sound {F : Type} [Field F] [DecidableEq F]
    {T_max K : Nat}
    {events : List (RamEvent F)} {allocs : List (AllocEntry F)} {finals : List (FinalEntry F)}
    (hSorted : events.Pairwise (fun a b => a.curTs < b.curTs))
    (hBound : ∀ e ∈ events, e.curTs < T_max)
    (hRead : ∀ e ∈ events, e.kind = .read → e.newVal = e.oldVal)
    (hWidth : ∀ e ∈ events, e.newVal.length = e.width)
    (hValid : AllocTableValid allocs)
    (hAllocBal : allocBalance events allocs)
    (hRamBal : ramBalance events finals)
    (hRange : ∀ e ∈ events, TsRangeBound F K e)
    (hSmall : SmallCast F (T_max + 2 ^ K)) :
    ∃ finalState, replay (fun _ => none) events = some finalState :=
  ⟨expectedState events,
    ram_replay_eq_expectedState hSorted hBound hRead hWidth hValid hAllocBal hRamBal hRange hSmall⟩

/-- `ram_replay_sound` specialized to any field of prime characteristic `p` with
`T_max + 2 ^ K + 1 ≤ p`. -/
theorem ram_replay_sound_of_charP {F : Type} [Field F] [DecidableEq F] (p : Nat) [CharP F p]
    {T_max K : Nat}
    {events : List (RamEvent F)} {allocs : List (AllocEntry F)} {finals : List (FinalEntry F)}
    (hSorted : events.Pairwise (fun a b => a.curTs < b.curTs))
    (hBound : ∀ e ∈ events, e.curTs < T_max)
    (hRead : ∀ e ∈ events, e.kind = .read → e.newVal = e.oldVal)
    (hWidth : ∀ e ∈ events, e.newVal.length = e.width)
    (hValid : AllocTableValid allocs)
    (hAllocBal : allocBalance events allocs)
    (hRamBal : ramBalance events finals)
    (hRange : ∀ e ∈ events, TsRangeBound F K e)
    (hChar : T_max + 2 ^ K + 1 ≤ p) :
    ∃ finalState, replay (fun _ => none) events = some finalState :=
  ram_replay_sound hSorted hBound hRead hWidth hValid hAllocBal hRamBal hRange
    (smallCast_of_charP p (by omega))

/-- `ram_replay_sound` specialized to any field of characteristic zero. -/
theorem ram_replay_sound_of_charZero {F : Type} [Field F] [DecidableEq F] [CharZero F]
    {T_max K : Nat}
    {events : List (RamEvent F)} {allocs : List (AllocEntry F)} {finals : List (FinalEntry F)}
    (hSorted : events.Pairwise (fun a b => a.curTs < b.curTs))
    (hBound : ∀ e ∈ events, e.curTs < T_max)
    (hRead : ∀ e ∈ events, e.kind = .read → e.newVal = e.oldVal)
    (hWidth : ∀ e ∈ events, e.newVal.length = e.width)
    (hValid : AllocTableValid allocs)
    (hAllocBal : allocBalance events allocs)
    (hRamBal : ramBalance events finals)
    (hRange : ∀ e ∈ events, TsRangeBound F K e) :
    ∃ finalState, replay (fun _ => none) events = some finalState :=
  ram_replay_sound hSorted hBound hRead hWidth hValid hAllocBal hRamBal hRange
    (smallCast_of_charZero (T_max + 2 ^ K))

/-! ## 7. Goldilocks Concrete Instantiation (`T_max = 2 ^ 44`, `K = 48`) -/

/-- The Goldilocks modulus `2^64 - 2^32 + 1` comfortably exceeds `2^44 + 2^48 + 1`. -/
theorem goldilocks_ts_bound :
    2 ^ 44 + 2 ^ 48 + 1 < Aiur.Library.U32.Goldilocks.modulus := by
  norm_num [Aiur.Library.U32.Goldilocks.modulus]

/-- Concrete Goldilocks soundness corollary at `T_max = 2 ^ 44`, `K = 48`. -/
theorem goldilocks_ram_replay_sound
    {events : List (RamEvent Aiur.Library.U32.Goldilocks.F)}
    {allocs : List (AllocEntry Aiur.Library.U32.Goldilocks.F)}
    {finals : List (FinalEntry Aiur.Library.U32.Goldilocks.F)}
    (hSorted : events.Pairwise (fun a b => a.curTs < b.curTs))
    (hBound : ∀ e ∈ events, e.curTs < 2 ^ 44)
    (hRead : ∀ e ∈ events, e.kind = .read → e.newVal = e.oldVal)
    (hWidth : ∀ e ∈ events, e.newVal.length = e.width)
    (hValid : AllocTableValid allocs)
    (hAllocBal : allocBalance events allocs)
    (hRamBal : ramBalance events finals)
    (hRange : ∀ e ∈ events, TsRangeBound Aiur.Library.U32.Goldilocks.F 48 e) :
    ∃ finalState, replay (fun _ => none) events = some finalState :=
  ram_replay_sound (T_max := 2 ^ 44) (K := 48)
    hSorted hBound hRead hWidth hValid hAllocBal hRamBal hRange
    (smallCast_zmod Aiur.Library.U32.Goldilocks.modulus (by
      have := goldilocks_ts_bound
      omega))

/-- Concrete Goldilocks soundness corollary starting directly from field-valued
bus ledgers (`allocFieldLedger = 0` and `ramFieldLedger = 0`). -/
theorem goldilocks_ram_replay_sound_of_field_ledger
    {events : List (RamEvent Aiur.Library.U32.Goldilocks.F)}
    {allocs : List (AllocEntry Aiur.Library.U32.Goldilocks.F)}
    {finals : List (FinalEntry Aiur.Library.U32.Goldilocks.F)}
    (hSorted : events.Pairwise (fun a b => a.curTs < b.curTs))
    (hBound : ∀ e ∈ events, e.curTs < 2 ^ 44)
    (hRead : ∀ e ∈ events, e.kind = .read → e.newVal = e.oldVal)
    (hWidth : ∀ e ∈ events, e.newVal.length = e.width)
    (hValid : AllocTableValid allocs)
    (hAllocsLen : allocs.length < Aiur.Library.U32.Goldilocks.modulus)
    (hRamLen : events.length + finals.length < Aiur.Library.U32.Goldilocks.modulus)
    (hAllocField : allocFieldLedger events allocs = 0)
    (hRamField : ramFieldLedger events finals = 0)
    (hRange : ∀ e ∈ events, TsRangeBound Aiur.Library.U32.Goldilocks.F 48 e) :
    ∃ finalState, replay (fun _ => none) events = some finalState := by
  have hSmallMod : SmallCast Aiur.Library.U32.Goldilocks.F Aiur.Library.U32.Goldilocks.modulus :=
    smallCast_zmod Aiur.Library.U32.Goldilocks.modulus (le_refl _)
  have hAllocBal : allocBalance events allocs :=
    allocBalance_of_field_ledger hSmallMod hAllocsLen (by omega) hAllocField
  have hRamBal : ramBalance events finals :=
    ramBalance_of_field_ledger hSmallMod hRamLen hRamField
  exact goldilocks_ram_replay_sound hSorted hBound hRead hWidth hValid hAllocBal hRamBal hRange

/-! ## 8. Completeness Constructions and Theorems -/

/-- Witness condition that every non-first event at each `(width, addr)` records the
immediately preceding event's cast timestamp in `prevTs`. -/
def PrevTsConsistent {F : Type} [NatCast F] [DecidableEq F]
    (events : List (RamEvent F)) : Prop :=
  ∀ (w : Nat) (a : F),
    let es := events.filter (fun e => decide (e.width = w ∧ e.addr = a))
    ∀ j (hj : j + 1 < es.length),
      es[j + 1].prevTs = ((es[j]'(by omega)).curTs : F)

/-- Auxiliary pass populating each event's `prevTs` from the latest timestamp map. -/
def annotatePrevTsAux {F : Type} [NatCast F] [DecidableEq F]
    (tsMap : (Nat × F) → Option Nat) : List (RamEvent F) → List (RamEvent F)
  | [] => []
  | e :: rest =>
    let e' : RamEvent F :=
      match tsMap (e.width, e.addr) with
      | some prev => { e with prevTs := (prev : F) }
      | none => e
    e' :: annotatePrevTsAux (Function.update tsMap (e.width, e.addr) (some e.curTs)) rest

/-- Populates `prevTs` across a chronological event stream without altering
`width`, `addr`, `kind`, `curTs`, `oldVal`, or `newVal`. -/
def annotatePrevTs {F : Type} [NatCast F] [DecidableEq F]
    (events : List (RamEvent F)) : List (RamEvent F) :=
  annotatePrevTsAux (fun _ => none) events

/-- Extract the allocation table from all `.alloc` events in `events`. -/
def buildAllocs {F : Type} (events : List (RamEvent F)) : List (AllocEntry F) :=
  (events.filter (fun e => decide (e.kind = .alloc))).map fun e => ⟨e.width, e.addr⟩

/-- Construct the final sweep table: one entry per allocated cell, holding the
`(curTs : F)` and `newVal` of that cell's last event. -/
def buildFinals {F : Type} [NatCast F] [DecidableEq F]
    (events : List (RamEvent F)) : List (FinalEntry F) :=
  (buildAllocs events).filterMap fun a =>
    ((events.filter (fun e => decide (e.width = a.width ∧ e.addr = a.addr))).getLast?).map
      fun e => ⟨a.width, a.addr, (e.curTs : F), e.newVal⟩

/-- Helper: successful `replay` from `expectedState pref` characterizes every step
of `suff` and shows `finalState = expectedState (pref ++ suff)`. -/
private theorem replay_from_expectedState_aux {F : Type} [DecidableEq F]
    (pref suff : List (RamEvent F)) {finalState : RamMap F}
    (hReplay : replay (expectedState pref) suff = some finalState) :
    finalState = expectedState (pref ++ suff) ∧
    (∀ pre e post, suff = pre ++ e :: post →
      let p : RamEvent F → Bool := fun x => decide (x.width = e.width ∧ x.addr = e.addr)
      match (pref ++ pre).filter p with
      | [] => e.kind = .alloc ∧ e.newVal.length = e.width
      | x :: xs =>
        e.kind ≠ .alloc ∧
        e.oldVal = ((x :: xs).getLast (List.cons_ne_nil x xs)).newVal) := by
  induction suff generalizing pref with
  | nil =>
    simp only [replay, Option.some.injEq] at hReplay
    refine ⟨by simpa using hReplay.symm, ?_⟩
    intro pre e post hEq
    exact absurd hEq (by simp)
  | cons hd tl ih =>
    simp only [replay] at hReplay
    cases hStep : replayStep (expectedState pref) hd with
    | none => simp [hStep] at hReplay
    | some state' =>
      rw [hStep] at hReplay
      have hStepInfo :
          state' = expectedState (pref ++ [hd]) ∧
          let p : RamEvent F → Bool := fun x => decide (x.width = hd.width ∧ x.addr = hd.addr)
          match pref.filter p with
          | [] => hd.kind = .alloc ∧ hd.newVal.length = hd.width
          | x :: xs =>
            hd.kind ≠ .alloc ∧
            hd.oldVal = ((x :: xs).getLast (List.cons_ne_nil x xs)).newVal := by
        cases hKind : hd.kind with
        | alloc =>
          simp only [replayStep, hKind] at hStep
          split at hStep
          · rename_i hCond
            simp only [Option.some.injEq] at hStep
            have hState : state' = expectedState (pref ++ [hd]) := by
              rw [← hStep, expectedState_append_singleton]
            refine ⟨hState, ?_⟩
            dsimp only
            cases hFilt : pref.filter (fun x => decide (x.width = hd.width ∧ x.addr = hd.addr)) with
            | nil => exact ⟨rfl, hCond.2⟩
            | cons x xs =>
              have hSome : expectedState pref (hd.width, hd.addr) = none := hCond.1
              unfold expectedState at hSome
              dsimp only at hSome
              rw [hFilt, List.getLast?_eq_some_getLast (List.cons_ne_nil x xs)] at hSome
              simp at hSome
          · simp at hStep
        | read =>
          simp only [replayStep, hKind] at hStep
          split at hStep
          · rename_i hCond
            simp only [Option.some.injEq] at hStep
            have hUpd : Function.update (expectedState pref) (hd.width, hd.addr) (some hd.newVal) =
                expectedState pref := by
              funext k
              by_cases hk : k = (hd.width, hd.addr)
              · subst hk
                simp [Function.update, hCond.1, hCond.2]
              · simp [Function.update, hk]
            have hState : state' = expectedState (pref ++ [hd]) := by
              rw [← hStep, expectedState_append_singleton, hUpd]
            refine ⟨hState, ?_⟩
            dsimp only
            cases hFilt : pref.filter (fun x => decide (x.width = hd.width ∧ x.addr = hd.addr)) with
            | nil =>
              have hNone : expectedState pref (hd.width, hd.addr) = some hd.oldVal := hCond.1
              unfold expectedState at hNone
              dsimp only at hNone
              rw [hFilt] at hNone
              simp at hNone
            | cons x xs =>
              have hEqVal : expectedState pref (hd.width, hd.addr) = some hd.oldVal := hCond.1
              unfold expectedState at hEqVal
              dsimp only at hEqVal
              rw [hFilt, List.getLast?_eq_some_getLast (List.cons_ne_nil x xs)] at hEqVal
              simp only [Option.map_some, Option.some.injEq] at hEqVal
              exact ⟨by decide, hEqVal.symm⟩
          · simp at hStep
        | write =>
          simp only [replayStep, hKind] at hStep
          split at hStep
          · rename_i hCond
            simp only [Option.some.injEq] at hStep
            have hState : state' = expectedState (pref ++ [hd]) := by
              rw [← hStep, expectedState_append_singleton]
            refine ⟨hState, ?_⟩
            dsimp only
            cases hFilt : pref.filter (fun x => decide (x.width = hd.width ∧ x.addr = hd.addr)) with
            | nil =>
              have hNone : expectedState pref (hd.width, hd.addr) = some hd.oldVal := hCond.1
              unfold expectedState at hNone
              dsimp only at hNone
              rw [hFilt] at hNone
              simp at hNone
            | cons x xs =>
              have hEqVal : expectedState pref (hd.width, hd.addr) = some hd.oldVal := hCond.1
              unfold expectedState at hEqVal
              dsimp only at hEqVal
              rw [hFilt, List.getLast?_eq_some_getLast (List.cons_ne_nil x xs)] at hEqVal
              simp only [Option.map_some, Option.some.injEq] at hEqVal
              exact ⟨by decide, hEqVal.symm⟩
          · simp at hStep
      rcases hStepInfo with ⟨rfl, hHdInfo⟩
      rcases ih (pref ++ [hd]) hReplay with ⟨hFinal, hTlInfo⟩
      refine ⟨by simpa [List.append_assoc] using hFinal, ?_⟩
      intro pre e post hEq
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hEq
        rcases hEq with ⟨rfl, rfl⟩
        simpa using hHdInfo
      | cons hd' pre' =>
        simp only [List.cons_append, List.cons.injEq] at hEq
        rcases hEq with ⟨rfl, rfl⟩
        simpa [List.append_assoc] using hTlInfo pre' e post rfl

/-- Helper: successful replay from `fun _ => none` implies the chain structure on every cell. -/
theorem replay_implies_chain {F : Type} [DecidableEq F]
    {events : List (RamEvent F)} {finalState : RamMap F}
    (hReplay : replay (fun _ => none) events = some finalState)
    (w : Nat) (a : F) :
    let es := events.filter (fun e => decide (e.width = w ∧ e.addr = a))
    (∀ e0 rest, es = e0 :: rest → e0.kind = .alloc) ∧
    (∀ j (hj : j + 1 < es.length),
      es[j + 1].kind ≠ .alloc ∧
      es[j + 1].oldVal = (es[j]'(by omega)).newVal) := by
  intro es
  have hInfo := (replay_from_expectedState_aux [] events (by simpa [expectedState_nil] using hReplay)).2
  have hSplit : ∀ (l : List (RamEvent F)) (p : RamEvent F → Bool) (k : Nat)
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
        | zero =>
          refine ⟨[], hd, tl, rfl, hhd, by simp, ?_⟩
          simp [hhd]
        | succ k' =>
          have hk' : k' < (tl.filter p).length := by
            simp only [List.filter_cons, hhd, ↓reduceIte, List.length_cons] at hk
            omega
          rcases ih k' hk' with ⟨pre, e, post, htl, hpe, hpre, he⟩
          refine ⟨hd :: pre, e, post, by simp [htl], hpe, ?_, ?_⟩
          · simp [hhd, hpre]
          · simp [hhd, he]
      · have hhd' : p hd = false := Bool.eq_false_iff.mpr hhd
        have hk' : k < (tl.filter p).length := by
          simpa [List.filter_cons, hhd'] using hk
        rcases ih k hk' with ⟨pre, e, post, htl, hpe, hpre, he⟩
        refine ⟨hd :: pre, e, post, by simp [htl], hpe, ?_, ?_⟩
        · simp [hhd', hpre]
        · simp [hhd', he]
  let p : RamEvent F → Bool := fun x => decide (x.width = w ∧ x.addr = a)
  constructor
  · intro e0 rest hEq
    have h0 : 0 < (events.filter p).length := by
      change 0 < es.length
      simp [hEq]
    rcases hSplit events p 0 h0 with ⟨pre, e, post, hEv, hpe, hpre, he⟩
    have he0 : e = e0 := by
      have hget : (events.filter p)[0]'h0 = e0 := by
        change es[0]'h0 = e0
        simp [hEq]
      exact he.trans hget
    subst he0
    rcases of_decide_eq_true hpe with ⟨hw, ha⟩
    have hStep := hInfo pre e post hEv
    simp only [List.nil_append] at hStep
    have hpSame : (fun x : RamEvent F => decide (x.width = e.width ∧ x.addr = e.addr)) = p := by
      funext x; simp [p, hw, ha]
    rw [hpSame, hpre] at hStep
    simpa using hStep.1
  · intro j hj
    rcases hSplit events p (j + 1) hj with ⟨pre, e, post, hEv, hpe, hpre, he⟩
    rcases of_decide_eq_true hpe with ⟨hw, ha⟩
    have hStep := hInfo pre e post hEv
    simp only [List.nil_append] at hStep
    have hpSame : (fun x : RamEvent F => decide (x.width = e.width ∧ x.addr = e.addr)) = p := by
      funext x; simp [p, hw, ha]
    rw [hpSame] at hStep
    have hTakeNe : (es.take (j + 1)) ≠ [] := by
      intro hnil
      have hlen := congrArg List.length hnil
      simp only [List.length_take, List.length_nil] at hlen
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
          have := congrArg List.length hTake
          simp only [List.length_take] at this
          omega
        have hget : (x :: xs)[(x :: xs).length - 1]'(by simp) =
            (es.take (j + 1))[j]'(by simp; omega) := by
          congr 1
          · exact hTake.symm
          · omega
        rw [hget, List.getElem_take]
      rw [hLast] at hStep
      have heEq : e = es[j + 1]'hj := he
      rw [← heEq]
      exact hStep

/-- Helper: `buildAllocs events` is `Nodup` whenever `replay (fun _ => none) events` succeeds. -/
theorem allocTableValid_buildAllocs {F : Type} [DecidableEq F]
    {events : List (RamEvent F)} {finalState : RamMap F}
    (hReplay : replay (fun _ => none) events = some finalState) :
    AllocTableValid (buildAllocs events) := by
  unfold AllocTableValid buildAllocs
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  simp only [List.length_map] at hi hj
  simp only [List.getElem_map] at heq
  apply Fin.ext
  by_contra hne
  let allocEvs := events.filter (fun e => decide (e.kind = .alloc))
  have hwi : allocEvs[i].width = allocEvs[j].width := congrArg AllocEntry.width heq
  have hai : allocEvs[i].addr = allocEvs[j].addr := congrArg AllocEntry.addr heq
  let w := allocEvs[i].width
  let a := allocEvs[i].addr
  have hChain := replay_implies_chain hReplay w a
  have hCountLe1 : (events.filter (fun e => decide (e.width = w ∧ e.addr = a))).countP
      (fun e => decide (e.kind = .alloc)) ≤ 1 := by
    let es := events.filter (fun e => decide (e.width = w ∧ e.addr = a))
    change es.countP (fun e => decide (e.kind = .alloc)) ≤ 1
    cases hEs : es with
    | nil => simp
    | cons e0 rest =>
      simp only [List.countP_cons]
      have hRestZero : rest.countP (fun e => decide (e.kind = .alloc)) = 0 := by
        rw [List.countP_eq_zero]
        intro x hx
        rcases List.getElem_of_mem hx with ⟨k, hk, rfl⟩
        have hk1 : k + 1 < es.length := by simp [hEs, hk]
        have hne_k := (hChain.2 k hk1).1
        have hget : es[k + 1]'hk1 = rest[k]'hk := by simp [hEs]
        rw [hget] at hne_k
        simp [hne_k]
      rw [hRestZero]
      split <;> omega
  have hge2 : 2 ≤ allocEvs.countP (fun e => decide (e.width = w ∧ e.addr = a)) :=
    two_le_countP_of_ne hi hj hne
      (by simp [w, a])
      (by simp [w, a, hwi, hai])
  have hSameCount : allocEvs.countP (fun e => decide (e.width = w ∧ e.addr = a)) =
      (events.filter (fun e => decide (e.width = w ∧ e.addr = a))).countP
        (fun e => decide (e.kind = .alloc)) := by
    simp only [allocEvs, List.countP_filter]
    congr 1
    funext e
    by_cases hk : e.kind = .alloc <;> by_cases hw : e.width = w <;> by_cases ha : e.addr = a <;>
      simp [hk, hw, ha]
  omega

/-- Helper: `allocBalance events (buildAllocs events)` holds unconditionally for any event list. -/
theorem allocBalance_buildAllocs {F : Type} (events : List (RamEvent F)) :
    allocBalance events (buildAllocs events) := by
  classical
  ext t
  simp only [allocLedger, Finsupp.sub_apply, Finsupp.zero_apply,
    allocPushLedger_apply, allocPullLedger_apply, buildAllocs]
  rw [List.countP_map, List.countP_filter]
  have hpred : (fun a : RamEvent F =>
      (((fun x : AllocEntry F => decide ((x.width, x.addr) = t)) ∘
        fun e : RamEvent F => ({ width := e.width, addr := e.addr } : AllocEntry F)) a &&
        decide (a.kind = .alloc))) =
      (fun e : RamEvent F => decide (e.kind = .alloc ∧ (e.width, e.addr) = t)) := by
    funext e
    by_cases hk : e.kind = .alloc <;> by_cases ht : (e.width, e.addr) = t <;> simp [hk, ht]
  rw [hpred, sub_self]

/-- Helper: telescoping cancellation on a single-cell linked event chain `es`. -/
private theorem ram_chain_telescope {F : Type} [NatCast F]
    {w : Nat} {a : F} {es : List (RamEvent F)} (hNe : es ≠ [])
    (hAddr : ∀ e ∈ es, e.width = w ∧ e.addr = a)
    (hHead : ∀ e0 rest, es = e0 :: rest → e0.kind = .alloc)
    (hLink : ∀ j (hj : j + 1 < es.length),
      es[j + 1].kind ≠ .alloc ∧
      es[j + 1].prevTs = ((es[j]'(by omega)).curTs : F) ∧
      es[j + 1].oldVal = (es[j]'(by omega)).newVal) :
    ramPushLedger es - ramEventPullLedger es =
      Finsupp.single (w, a, ((es.getLast hNe).curTs : F), (es.getLast hNe).newVal) (1 : ℤ) := by
  induction es using List.reverseRecOn with
  | nil => exact absurd rfl hNe
  | append_singleton xs x ih =>
    by_cases hxsNil : xs = []
    · subst hxsNil
      have hxAddr := hAddr x (by simp)
      have hxAlloc : x.kind = .alloc := hHead x [] rfl
      simp [ramPushLedger, ramEventPullLedger, hxAddr.1, hxAddr.2, hxAlloc]
    · have hxsLenPos : 0 < xs.length := List.length_pos_of_ne_nil hxsNil
      have hxsAddr : ∀ e ∈ xs, e.width = w ∧ e.addr = a :=
        fun e he => hAddr e (List.mem_append_left [x] he)
      have hxsHead : ∀ e0 rest, xs = e0 :: rest → e0.kind = .alloc := by
        intro e0 rest heq
        exact hHead e0 (rest ++ [x]) (by simp [heq])
      have hxsLink : ∀ j (hj : j + 1 < xs.length),
          xs[j + 1].kind ≠ .alloc ∧
          xs[j + 1].prevTs = ((xs[j]'(by omega)).curTs : F) ∧
          xs[j + 1].oldVal = (xs[j]'(by omega)).newVal := by
        intro j hj
        have hj' : j + 1 < (xs ++ [x]).length := by simp; omega
        have hl := hLink j hj'
        rw [List.getElem_append_left hj, List.getElem_append_left (by omega : j < xs.length)] at hl
        exact hl
      have hIH := ih hxsNil hxsAddr hxsHead hxsLink
      have hLastIdx : xs.length - 1 + 1 < (xs ++ [x]).length := by
        simp; omega
      have hxLink := hLink (xs.length - 1) hLastIdx
      have hGetX : (xs ++ [x])[xs.length - 1 + 1]'hLastIdx = x := by
        have hlen : xs.length - 1 + 1 = xs.length := Nat.sub_add_cancel hxsLenPos
        rw [List.getElem_append_right (by omega)]
        have hsub : xs.length - 1 + 1 - xs.length = 0 := by omega
        simp [hsub]
      have hGetLast : (xs ++ [x])[xs.length - 1]'(by omega) = xs.getLast hxsNil := by
        rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
      rw [hGetX, hGetLast] at hxLink
      have hxAddr := hAddr x (by simp)
      have hPushApp : ramPushLedger (xs ++ [x]) =
          ramPushLedger xs + Finsupp.single (w, a, (x.curTs : F), x.newVal) (1 : ℤ) := by
        simp [ramPushLedger, List.map_append, List.sum_append, hxAddr.1, hxAddr.2]
      have hPullApp : ramEventPullLedger (xs ++ [x]) =
          ramEventPullLedger xs +
            Finsupp.single (w, a, ((xs.getLast hxsNil).curTs : F),
              (xs.getLast hxsNil).newVal) (1 : ℤ) := by
        simp [ramEventPullLedger, List.map_append, List.sum_append, hxLink.1,
          hxAddr.1, hxAddr.2, hxLink.2.1, hxLink.2.2]
      rw [hPushApp, hPullApp]
      have hLastEq : (xs ++ [x]).getLast hNe = x := List.getLast_append_singleton (l := xs)
      rw [hLastEq]
      ext t
      have hIHt := congrArg (fun f => f t) hIH
      simp only [Finsupp.sub_apply, Finsupp.add_apply] at hIHt ⊢
      omega

/-- Helper: `ramBalance events (buildFinals events)` holds whenever `replay` succeeds
and `PrevTsConsistent events` holds. -/
theorem ramBalance_buildFinals {F : Type} [NatCast F] [DecidableEq F]
    {events : List (RamEvent F)} {finalState : RamMap F}
    (hReplay : replay (fun _ => none) events = some finalState)
    (hPrevTs : PrevTsConsistent events) :
    ramBalance events (buildFinals events) := by
  classical
  ext ⟨w, a, ts, val⟩
  let t : RamTuple F := (w, a, ts, val)
  let es := events.filter (fun e => decide (e.width = w ∧ e.addr = a))
  have hPushEq : ramPushLedger events t = ramPushLedger es t := by
    rw [ramPushLedger_apply, ramPushLedger_apply]
    simp only [es, List.countP_filter]
    congr 1
    congr 1
    funext e
    by_cases hw : e.width = w <;> by_cases ha : e.addr = a <;>
      by_cases hts : (e.curTs : F) = ts <;> by_cases hv : e.newVal = val <;>
      simp [t, hw, ha, hts, hv]
  have hPullEq : ramEventPullLedger events t = ramEventPullLedger es t := by
    rw [ramEventPullLedger_apply, ramEventPullLedger_apply]
    simp only [es, List.countP_filter]
    congr 1
    congr 1
    funext e
    by_cases hw : e.width = w <;> by_cases ha : e.addr = a <;>
      by_cases hk : e.kind ≠ .alloc <;> by_cases hts : e.prevTs = ts <;>
      by_cases hv : e.oldVal = val <;> simp [t, hw, ha, hk, hts, hv]
  have hNodupAllocs : (buildAllocs events).Nodup := allocTableValid_buildAllocs hReplay
  have hChain := replay_implies_chain hReplay w a
  have hPrev := hPrevTs w a
  have hFinalEq : ramFinalPullLedger (buildFinals events) t =
      if hNe : es ≠ [] then
        Finsupp.single (w, a, ((es.getLast hNe).curTs : F), (es.getLast hNe).newVal) (1 : ℤ) t
      else 0 := by
    let g : AllocEntry F → Option (FinalEntry F) := fun entry =>
      ((events.filter (fun e => decide (e.width = entry.width ∧ e.addr = entry.addr))).getLast?).map
        fun e => ⟨entry.width, entry.addr, (e.curTs : F), e.newVal⟩
    have hSumFilterMap : ∀ (as : List (AllocEntry F)), as.Nodup →
        ramFinalPullLedger (as.filterMap g) t =
          if (⟨w, a⟩ : AllocEntry F) ∈ as then
            match g ⟨w, a⟩ with
            | some f => Finsupp.single (f.width, f.addr, f.lastTs, f.lastVal) (1 : ℤ) t
            | none => 0
          else 0 := by
      intro as
      induction as with
      | nil => intro _; simp [ramFinalPullLedger]
      | cons hd tl ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        have htl := ih hnd.2
        by_cases hhd : hd = ⟨w, a⟩
        · subst hhd
          simp only [List.mem_cons, true_or, ↓reduceIte]
          have hNotMem : (⟨w, a⟩ : AllocEntry F) ∉ tl := hnd.1
          simp only [hNotMem, ↓reduceIte] at htl
          cases hghd : g ⟨w, a⟩ with
          | none =>
            simpa [List.filterMap_cons, hghd] using htl
          | some f =>
            simp only [List.filterMap_cons, hghd]
            change (Finsupp.single (f.width, f.addr, f.lastTs, f.lastVal) (1 : ℤ) +
              ramFinalPullLedger (tl.filterMap g)) t = _
            rw [Finsupp.add_apply, htl, add_zero]
        · have hmemIff : ((⟨w, a⟩ : AllocEntry F) ∈ hd :: tl) ↔
              ((⟨w, a⟩ : AllocEntry F) ∈ tl) := by
            simp [Ne.symm hhd]
          rw [if_congr hmemIff rfl rfl]
          cases hghd : g hd with
          | none =>
            simpa [List.filterMap_cons, hghd] using htl
          | some f =>
            have hfAddr : (f.width, f.addr) ≠ (w, a) := by
              simp only [g, Option.map_eq_some_iff] at hghd
              rcases hghd with ⟨e, _, rfl⟩
              intro heq
              apply hhd
              cases hd
              exact (AllocEntry.mk.injEq _ _ _ _).mpr (Prod.mk.inj heq)
            have hZero : Finsupp.single (f.width, f.addr, f.lastTs, f.lastVal) (1 : ℤ) t = 0 := by
              rw [Finsupp.single_apply]
              split
              · rename_i heq
                exfalso
                apply hfAddr
                have h1 := congrArg Prod.fst heq.symm
                have h2 := congrArg (fun x => x.2.1) heq.symm
                exact Prod.ext h1 h2
              · rfl
            simp only [List.filterMap_cons, hghd]
            change (Finsupp.single (f.width, f.addr, f.lastTs, f.lastVal) (1 : ℤ) +
              ramFinalPullLedger (tl.filterMap g)) t = _
            rw [Finsupp.add_apply, hZero, zero_add]
            exact htl
    have hEval := hSumFilterMap (buildAllocs events) hNodupAllocs
    change ramFinalPullLedger ((buildAllocs events).filterMap g) t = _
    rw [hEval]
    symm
    split
    · rename_i hNe
      symm
      have hMem : (⟨w, a⟩ : AllocEntry F) ∈ buildAllocs events := by
        cases hEs : es with
        | nil => exact absurd hEs hNe
        | cons e0 rest =>
          have hAlloc : e0.kind = .alloc := hChain.1 e0 rest hEs
          have he0Mem : e0 ∈ es := by simp [hEs]
          rcases List.mem_filter.mp he0Mem with ⟨he0Ev, he0WA⟩
          rcases of_decide_eq_true he0WA with ⟨hw0, ha0⟩
          unfold buildAllocs
          exact List.mem_map.mpr ⟨e0, List.mem_filter.mpr ⟨he0Ev, by simp [hAlloc]⟩,
            by simp [hw0, ha0]⟩
      simp only [hMem, ↓reduceIte, g]
      have hLast : es.getLast? = some (es.getLast hNe) := List.getLast?_eq_some_getLast hNe
      change (match es.getLast?.map (fun e => (⟨w, a, (e.curTs : F), e.newVal⟩ : FinalEntry F)) with
        | some f => Finsupp.single (f.width, f.addr, f.lastTs, f.lastVal) (1 : ℤ) t
        | none => 0) = _
      rw [hLast]
      rfl
    · rename_i hNe
      symm
      push Not at hNe
      have hNotMem : (⟨w, a⟩ : AllocEntry F) ∉ buildAllocs events := by
        intro hmem
        unfold buildAllocs at hmem
        rcases List.mem_map.mp hmem with ⟨e, he, heq⟩
        rcases List.mem_filter.mp he with ⟨heEv, _⟩
        have hw : e.width = w := congrArg AllocEntry.width heq
        have ha : e.addr = a := congrArg AllocEntry.addr heq
        have hInEs : e ∈ es := List.mem_filter.mpr ⟨heEv, by simp [hw, ha]⟩
        simp [hNe] at hInEs
      simp [hNotMem]
  simp only [ramLedger, Finsupp.sub_apply, Finsupp.zero_apply]
  change ramPushLedger events t - ramEventPullLedger events t -
      ramFinalPullLedger (buildFinals events) t = 0
  rw [hPushEq, hPullEq, hFinalEq]
  split
  · rename_i hNe
    have hTel := ram_chain_telescope hNe
      (fun e he => of_decide_eq_true (List.mem_filter.mp he).2)
      hChain.1
      (fun j hj => ⟨(hChain.2 j hj).1, hPrev j hj, (hChain.2 j hj).2⟩)
    have hTelt := congrArg (fun f => f t) hTel
    simp only [Finsupp.sub_apply] at hTelt
    omega
  · rename_i hNe
    push Not at hNe
    simp [hNe, ramPushLedger, ramEventPullLedger]

/-- Helper: `TsRangeBound F K` holds for every event when timestamps are strictly
increasing `< T_max ≤ 2 ^ K` and `PrevTsConsistent` holds. -/
theorem tsRangeBound_of_replay {F : Type} [Field F] [DecidableEq F]
    {T_max K : Nat} {events : List (RamEvent F)} {finalState : RamMap F}
    (hReplay : replay (fun _ => none) events = some finalState)
    (hPrevTs : PrevTsConsistent events)
    (hSorted : events.Pairwise (fun a b => a.curTs < b.curTs))
    (hBound : ∀ e ∈ events, e.curTs < T_max)
    (hTK : T_max ≤ 2 ^ K) :
    ∀ e ∈ events, TsRangeBound F K e := by
  intro e heMem hne
  let es := events.filter (fun x => decide (x.width = e.width ∧ x.addr = e.addr))
  have hEsSorted : es.Pairwise (fun x y => x.curTs < y.curTs) := hSorted.filter _
  have hChain := replay_implies_chain hReplay e.width e.addr
  have hPrev := hPrevTs e.width e.addr
  have heInEs : e ∈ es := List.mem_filter.mpr ⟨heMem, by simp⟩
  rcases List.getElem_of_mem heInEs with ⟨idx, hidx, heEq⟩
  cases idx with
  | zero =>
    exfalso
    cases hEs : es with
    | nil => simp [hEs] at hidx
    | cons e0 rest =>
      have hAlloc : e0.kind = .alloc := hChain.1 e0 rest hEs
      have : e0 = e := by simpa [hEs] using heEq
      exact hne (this ▸ hAlloc)
  | succ j =>
    have hPrevEq : e.prevTs = ((es[j]'(by omega)).curTs : F) := by
      have hp := hPrev j hidx
      change es[j + 1].prevTs = ((es[j]'(by omega)).curTs : F) at hp
      rw [heEq] at hp
      exact hp
    have hLt : (es[j]'(by omega)).curTs < e.curTs := by
      have := pairwise_lt_getElem hEsSorted (by omega) hidx (Nat.lt_succ_self j)
      simpa [heEq] using this
    have hCurBound : e.curTs < T_max := hBound e heMem
    refine ⟨e.curTs - (es[j]'(by omega)).curTs - 1, by omega, ?_⟩
    rw [hPrevEq]
    have hAdd : e.curTs - (es[j]'(by omega)).curTs - 1 + 1 =
        e.curTs - (es[j]'(by omega)).curTs := by omega
    rw [hAdd, Nat.cast_sub (le_of_lt hLt)]

/-- **Offline RAM Completeness Theorem (`ram_replay_complete`).**

Given any chronologically sorted event stream whose sequential `replay` from the
empty store succeeds, with consistent `prevTs` pointers and timestamps `< T_max ≤ 2 ^ K`,
the constructed `allocs := buildAllocs events` and `finals := buildFinals events`
satisfy `AllocTableValid`, `allocBalance`, `ramBalance`, and `TsRangeBound F K`. -/
theorem ram_replay_complete {F : Type} [Field F] [DecidableEq F]
    {T_max K : Nat} {events : List (RamEvent F)} {finalState : RamMap F}
    (hReplay : replay (fun _ => none) events = some finalState)
    (hPrevTs : PrevTsConsistent events)
    (hSorted : events.Pairwise (fun a b => a.curTs < b.curTs))
    (hBound : ∀ e ∈ events, e.curTs < T_max)
    (hTK : T_max ≤ 2 ^ K) :
    AllocTableValid (buildAllocs events) ∧
    allocBalance events (buildAllocs events) ∧
    ramBalance events (buildFinals events) ∧
    (∀ e ∈ events, TsRangeBound F K e) :=
  ⟨allocTableValid_buildAllocs hReplay,
   allocBalance_buildAllocs events,
   ramBalance_buildFinals hReplay hPrevTs,
   tsRangeBound_of_replay hReplay hPrevTs hSorted hBound hTK⟩

/-- Completeness variant for consecutive per-width allocation tables `0 .. N - 1`
when `buildAllocs events` is a permutation of `consecutiveAllocs widths`. -/
theorem ram_replay_complete_consecutive {F : Type} [Field F] [DecidableEq F]
    {T_max K : Nat} {events : List (RamEvent F)} {finalState : RamMap F}
    {widths : List (Nat × Nat)}
    (hReplay : replay (fun _ => none) events = some finalState)
    (hPrevTs : PrevTsConsistent events)
    (hSorted : events.Pairwise (fun a b => a.curTs < b.curTs))
    (hBound : ∀ e ∈ events, e.curTs < T_max)
    (hTK : T_max ≤ 2 ^ K)
    (hAllocs : (buildAllocs events).Perm (consecutiveAllocs (F := F) widths)) :
    AllocTableValid (consecutiveAllocs (F := F) widths) ∧
    allocBalance events (consecutiveAllocs (F := F) widths) ∧
    ramBalance events (buildFinals events) ∧
    (∀ e ∈ events, TsRangeBound F K e) := by
  rcases ram_replay_complete hReplay hPrevTs hSorted hBound hTK with
    ⟨hValid, hAllocBal, hRamBal, hRange⟩
  exact ⟨hAllocs.nodup_iff.mp hValid,
    (allocBalance_perm_allocs hAllocs).mp hAllocBal,
    hRamBal, hRange⟩

/-- Completeness field-ledger corollary: the constructed `allocs` and `finals`
also satisfy `allocFieldLedger = 0` and `ramFieldLedger = 0`. -/
theorem ram_replay_complete_field_ledgers {F : Type} [Field F] [DecidableEq F]
    {events : List (RamEvent F)} {finalState : RamMap F}
    (hReplay : replay (fun _ => none) events = some finalState)
    (hPrevTs : PrevTsConsistent events) :
    allocFieldLedger events (buildAllocs events) = 0 ∧
    ramFieldLedger events (buildFinals events) = 0 :=
  ⟨allocFieldLedger_eq_zero_of_balance (allocBalance_buildAllocs events),
   ramFieldLedger_eq_zero_of_balance (ramBalance_buildFinals hReplay hPrevTs)⟩

/-! ### `annotatePrevTs` Properties & Unannotated Completeness -/

private theorem replayStep_with_prevTs {F : Type} [DecidableEq F]
    (state : RamMap F) (e : RamEvent F) (ts : F) :
    replayStep state { e with prevTs := ts } = replayStep state e := by
  cases e with
  | mk width addr kind prevTs curTs oldVal newVal =>
    cases kind <;> rfl

theorem replay_annotatePrevTsAux {F : Type} [NatCast F] [DecidableEq F]
    (state : RamMap F) (tsMap : (Nat × F) → Option Nat) (events : List (RamEvent F)) :
    replay state (annotatePrevTsAux tsMap events) = replay state events := by
  induction events generalizing state tsMap with
  | nil => rfl
  | cons e rest ih =>
    simp only [annotatePrevTsAux, replay]
    have hStep : replayStep state (match tsMap (e.width, e.addr) with
        | some prev => { e with prevTs := (prev : F) }
        | none => e) = replayStep state e := by
      cases tsMap (e.width, e.addr) with
      | none => rfl
      | some prev => exact replayStep_with_prevTs state e (prev : F)
    rw [hStep]
    cases replayStep state e with
    | none => rfl
    | some state' => exact ih state' _

theorem replay_annotatePrevTs {F : Type} [NatCast F] [DecidableEq F]
    (state : RamMap F) (events : List (RamEvent F)) :
    replay state (annotatePrevTs events) = replay state events :=
  replay_annotatePrevTsAux state (fun _ => none) events

theorem annotatePrevTsAux_map_curTs {F : Type} [NatCast F] [DecidableEq F]
    (tsMap : (Nat × F) → Option Nat) (events : List (RamEvent F)) :
    (annotatePrevTsAux tsMap events).map (·.curTs) = events.map (·.curTs) := by
  induction events generalizing tsMap with
  | nil => rfl
  | cons e rest ih =>
    simp only [annotatePrevTsAux, List.map_cons, ih]
    cases tsMap (e.width, e.addr) <;> rfl

theorem pairwise_annotatePrevTs {F : Type} [NatCast F] [DecidableEq F]
    {events : List (RamEvent F)}
    (hSorted : events.Pairwise (fun a b => a.curTs < b.curTs)) :
    (annotatePrevTs events).Pairwise (fun a b => a.curTs < b.curTs) := by
  have hMap : (events.map (·.curTs)).Pairwise (· < ·) :=
    (List.pairwise_map (f := RamEvent.curTs) (R := (· < ·))).mpr hSorted
  rw [← annotatePrevTsAux_map_curTs (fun _ => none) events] at hMap
  exact (List.pairwise_map (f := RamEvent.curTs) (R := (· < ·))).mp hMap

theorem curTs_bound_annotatePrevTs {F : Type} [NatCast F] [DecidableEq F]
    {T_max : Nat} {events : List (RamEvent F)}
    (hBound : ∀ e ∈ events, e.curTs < T_max) :
    ∀ e ∈ annotatePrevTs events, e.curTs < T_max := by
  intro e he
  have hmem : e.curTs ∈ (annotatePrevTs events).map (·.curTs) :=
    List.mem_map.mpr ⟨e, he, rfl⟩
  rw [annotatePrevTs, annotatePrevTsAux_map_curTs] at hmem
  rcases List.mem_map.mp hmem with ⟨e', he', hcur⟩
  rw [← hcur]
  exact hBound e' he'

/-- Filtering `annotatePrevTsAux` commutes with the cell predicate `(w, a)` and
sets each subsequent element's `prevTs` to the previous element's `curTs`. -/
private theorem filter_annotatePrevTsAux_chain {F : Type} [NatCast F] [DecidableEq F]
    (w : Nat) (a : F) (tsMap : (Nat × F) → Option Nat) (events : List (RamEvent F)) :
    let es := (annotatePrevTsAux tsMap events).filter (fun e => decide (e.width = w ∧ e.addr = a))
    (∀ e0 rest, es = e0 :: rest →
      ∀ prev, tsMap (w, a) = some prev → e0.prevTs = (prev : F)) ∧
    (∀ j (hj : j + 1 < es.length),
      es[j + 1].prevTs = ((es[j]'(by omega)).curTs : F)) := by
  induction events generalizing tsMap with
  | nil =>
    simp [annotatePrevTsAux]
  | cons e rest ih =>
    let e' : RamEvent F :=
      match tsMap (e.width, e.addr) with
      | some prev => { e with prevTs := (prev : F) }
      | none => e
    have he'WA : e'.width = e.width ∧ e'.addr = e.addr ∧ e'.curTs = e.curTs := by
      cases h : tsMap (e.width, e.addr) <;> simp [e', h]
    let tsMap' := Function.update tsMap (e.width, e.addr) (some e.curTs)
    have hRest := ih tsMap'
    change
      let es := (e' :: annotatePrevTsAux tsMap' rest).filter
        (fun (x : RamEvent F) => decide (x.width = w ∧ x.addr = a))
      (∀ e0 rest, es = e0 :: rest →
        ∀ prev, tsMap (w, a) = some prev → e0.prevTs = (prev : F)) ∧
      (∀ j (hj : j + 1 < es.length),
        es[j + 1].prevTs = ((es[j]'(by omega)).curTs : F))
    by_cases hWA : e.width = w ∧ e.addr = a
    · rcases hWA with ⟨hw, ha⟩
      have hFiltCons : (e' :: annotatePrevTsAux tsMap' rest).filter
          (fun (x : RamEvent F) => decide (x.width = w ∧ x.addr = a)) =
          e' :: (annotatePrevTsAux tsMap' rest).filter
            (fun (x : RamEvent F) => decide (x.width = w ∧ x.addr = a)) := by
        simp [he'WA.1, he'WA.2.1, hw, ha]
      dsimp only
      simp only [hFiltCons]
      constructor
      · intro e0 rs heq prev hts
        simp only [List.cons.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        simp [e', hw, ha, hts]
      · intro j hj
        cases j with
        | zero =>
          have hTailPos : 0 < ((annotatePrevTsAux tsMap' rest).filter
              (fun (x : RamEvent F) => decide (x.width = w ∧ x.addr = a))).length := by
            simp only [List.length_cons] at hj
            omega
          have hTailCons : ∃ e1 rs1, (annotatePrevTsAux tsMap' rest).filter
              (fun (x : RamEvent F) => decide (x.width = w ∧ x.addr = a)) = e1 :: rs1 :=
            List.exists_cons_of_ne_nil (by
              intro hnil
              rw [hnil] at hTailPos
              exact Nat.lt_irrefl 0 hTailPos)
          rcases hTailCons with ⟨e1, rs1, hTail⟩
          have hts' : tsMap' (w, a) = some e.curTs := by
            simp [tsMap', hw, ha]
          have he1 := hRest.1 e1 rs1 hTail e.curTs hts'
          simp only [List.getElem_cons_succ, List.getElem_cons_zero, he'WA.2.2]
          have hget : ((annotatePrevTsAux tsMap' rest).filter
              (fun (x : RamEvent F) => decide (x.width = w ∧ x.addr = a)))[0]'hTailPos = e1 := by
            simp only [hTail, List.getElem_cons_zero]
          rw [hget]
          exact he1
        | succ j' =>
          have hj' : j' + 1 < ((annotatePrevTsAux tsMap' rest).filter
              (fun (x : RamEvent F) => decide (x.width = w ∧ x.addr = a))).length := by
            simp only [List.length_cons] at hj
            omega
          simpa using hRest.2 j' hj'
    · have hFiltCons : (e' :: annotatePrevTsAux tsMap' rest).filter
          (fun (x : RamEvent F) => decide (x.width = w ∧ x.addr = a)) =
          (annotatePrevTsAux tsMap' rest).filter
            (fun (x : RamEvent F) => decide (x.width = w ∧ x.addr = a)) := by
        simp [he'WA.1, he'WA.2.1, hWA]
      have htsSame : tsMap' (w, a) = tsMap (w, a) := by
        have hne : (w, a) ≠ (e.width, e.addr) := by
          intro heq
          exact hWA ⟨(Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2.symm⟩
        simp [tsMap', hne]
      dsimp only
      simp only [hFiltCons]
      constructor
      · intro e0 rs heq prev hts
        exact hRest.1 e0 rs heq prev (htsSame.trans hts)
      · exact hRest.2

theorem prevTsConsistent_annotatePrevTs {F : Type} [NatCast F] [DecidableEq F]
    (events : List (RamEvent F)) : PrevTsConsistent (annotatePrevTs events) := by
  intro w a
  exact (filter_annotatePrevTsAux_chain w a (fun _ => none) events).2

/-- **Unannotated Completeness (`ram_replay_complete_annotated`).**

Starting from ANY chronologically sorted list `rawEvents` whose sequential `replay`
succeeds (without requiring `prevTs` to be pre-populated), `annotatePrevTs rawEvents`
populates `prevTs`, preserves `replay` and timestamps, and yields valid balanced
`buildAllocs` and `buildFinals` tables together with `TsRangeBound F K`. -/
theorem ram_replay_complete_annotated {F : Type} [Field F] [DecidableEq F]
    {T_max K : Nat} {rawEvents : List (RamEvent F)} {finalState : RamMap F}
    (hReplay : replay (fun _ => none) rawEvents = some finalState)
    (hSorted : rawEvents.Pairwise (fun a b => a.curTs < b.curTs))
    (hBound : ∀ e ∈ rawEvents, e.curTs < T_max)
    (hTK : T_max ≤ 2 ^ K) :
    let events := annotatePrevTs rawEvents
    replay (fun _ => none) events = some finalState ∧
    events.Pairwise (fun a b => a.curTs < b.curTs) ∧
    (∀ e ∈ events, e.curTs < T_max) ∧
    AllocTableValid (buildAllocs events) ∧
    allocBalance events (buildAllocs events) ∧
    ramBalance events (buildFinals events) ∧
    (∀ e ∈ events, TsRangeBound F K e) := by
  intro events
  have hRep' : replay (fun _ => none) events = some finalState := by
    rw [replay_annotatePrevTs]
    exact hReplay
  have hSort' : events.Pairwise (fun a b => a.curTs < b.curTs) :=
    pairwise_annotatePrevTs hSorted
  have hBound' : ∀ e ∈ events, e.curTs < T_max :=
    curTs_bound_annotatePrevTs hBound
  have hPrev' : PrevTsConsistent events :=
    prevTsConsistent_annotatePrevTs rawEvents
  rcases ram_replay_complete hRep' hPrev' hSort' hBound' hTK with
    ⟨hValid, hAllocBal, hRamBal, hRange⟩
  exact ⟨hRep', hSort', hBound', hValid, hAllocBal, hRamBal, hRange⟩

end Aiur.Mutable.Circuit.OfflineRam
