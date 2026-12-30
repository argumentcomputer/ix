/-!
# Abstract C1/C2 Shared-Nothing & Fork-Join Concurrency Model (`IxCC.Sys.Thread.Model`)

Kernel-pure, universe-0 (`Type 0`, zero imports beyond `Init`, zero `sorry`, zero custom axioms)
formalization of Rust Parity Plan §5.3 stages **C1** (shared-nothing threads over disjoint
memory regions) and **C2** (pure fork-join over shared read-only memory):

- **No relaxed memory model, no atomic refcounts, no data races by construction.**
- Every worker `i : Fin n` owns an exclusively writable memory region `regions i : Region`
  (covering its own stack, heap region, and per-thread output/status slot), pairwise disjoint
  from every other worker's region (`regions i` disjoint from `regions j` for `i ≠ j`) and
  disjoint from shared read-only memory `ro` (`.text`, `.rodata`, immutable launch arguments).
- **Rely-Guarantee contract (`LocalThread ro own σ`)**:
  - *Guarantee (`writeLocal`)*: every step modifies only addresses inside `own`.
  - *Rely (`readLocal`)*: every step depends only on addresses inside `own ∪ ro`.

### Main Proved Theorems
1. `disjoint_step_commute`: steps of any two distinct threads `i ≠ j` commute identically.
2. `schedule_perm_eq`: any two schedules with equal per-thread step counts yield the exact
   same final `ParState` (both all local states and the entire global memory).
3. `runSchedule_local_eq_isolated`: under ANY interleaving `sched`, every thread `i`'s local
   state and memory slice inside `regions i` equal running thread `i` alone in isolation for
   `sched.count i` steps, while all memory outside `⋃ i, regions i` (including `ro`) is
   preserved byte-for-byte.
4. `forkJoin_eq_seq` & `forkJoin_deterministic`: ANY completing parallel schedule produces
   the exact same final state as sequential execution `runSeqCounts`.
5. `forkJoin_reduce_eq` & `forkJoin_lift_soundness`: directly lifts per-thread sequential
   compiler soundness theorems (`VerifySoundShipped`, `RcReplay.soundUnified`, `X86.LinkedAt`) to
   N-core parallel execution without modifying `Own.Plain`, `Cfg.Rc`, `Lir`, or `Xv`.
-/

set_option autoImplicit false

namespace IxCC.Sys.Thread

/-! ## Memory, Segments, and Writable Regions -/

/-- Flat byte-addressed memory state. -/
abbrev Mem := Nat → UInt8

/-- Contiguous half-open address interval `[base, base + size)`. -/
structure Segment where
  base : Nat
  size : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Address membership predicate for a contiguous segment. -/
def Segment.contains (seg : Segment) (a : Nat) : Prop :=
  seg.base ≤ a ∧ a < seg.base + seg.size

/-- Decidable boolean membership check for a contiguous segment. -/
def Segment.containsBool (seg : Segment) (a : Nat) : Bool :=
  decide (seg.base ≤ a) && decide (a < seg.base + seg.size)

theorem Segment.containsBool_iff (seg : Segment) (a : Nat) :
    seg.containsBool a = true ↔ seg.contains a := by
  simp [Segment.containsBool, Segment.contains]

/-- Two contiguous segments share no address. -/
def Segment.disjoint (s₁ s₂ : Segment) : Prop :=
  ∀ a, ¬ (s₁.contains a ∧ s₂.contains a)

theorem Segment.disjoint_symm {s₁ s₂ : Segment} (h : s₁.disjoint s₂) : s₂.disjoint s₁ :=
  fun a ⟨h₂, h₁⟩ => h a ⟨h₁, h₂⟩

theorem Segment.disjoint_of_le {s₁ s₂ : Segment} (h : s₁.base + s₁.size ≤ s₂.base) :
    s₁.disjoint s₂ := by
  intro a ⟨⟨_, h1⟩, ⟨h2, _⟩⟩
  omega

theorem Segment.disjoint_of_ge {s₁ s₂ : Segment} (h : s₂.base + s₂.size ≤ s₁.base) :
    s₁.disjoint s₂ :=
  Segment.disjoint_symm (Segment.disjoint_of_le h)

/-- A decidable memory region (supporting both single segments and multi-segment worker
footprints such as `stack_i ∪ heap_i ∪ slot_i`). -/
structure Region where
  mem : Nat → Bool

namespace Region

/-- Membership predicate of a `Region`. -/
def contains (r : Region) (a : Nat) : Prop :=
  r.mem a = true

/-- Embed one contiguous `Segment` as a `Region`. -/
def ofSegment (seg : Segment) : Region :=
  ⟨seg.containsBool⟩

/-- Union of two `Region`s. -/
def union (r₁ r₂ : Region) : Region :=
  ⟨fun a => r₁.mem a || r₂.mem a⟩

/-- Union of a finite list of contiguous `Segment`s. -/
def ofSegments (segs : List Segment) : Region :=
  ⟨fun a => segs.any fun s => s.containsBool a⟩

/-- Two regions share no address. -/
def disjoint (r₁ r₂ : Region) : Prop :=
  ∀ a, ¬ (r₁.contains a ∧ r₂.contains a)

theorem disjoint_symm {r₁ r₂ : Region} (h : r₁.disjoint r₂) : r₂.disjoint r₁ :=
  fun a ⟨h₂, h₁⟩ => h a ⟨h₁, h₂⟩

theorem ofSegment_contains (seg : Segment) (a : Nat) :
    (ofSegment seg).contains a ↔ seg.contains a :=
  Segment.containsBool_iff seg a

theorem ofSegment_disjoint {s₁ s₂ : Segment} (h : s₁.disjoint s₂) :
    (ofSegment s₁).disjoint (ofSegment s₂) := by
  intro a ⟨h₁, h₂⟩
  exact h a ⟨(ofSegment_contains s₁ a).1 h₁, (ofSegment_contains s₂ a).1 h₂⟩

theorem union_contains (r₁ r₂ : Region) (a : Nat) :
    (r₁.union r₂).contains a ↔ r₁.contains a ∨ r₂.contains a := by
  simp [union, contains]

theorem union_disjoint_left {r₁ r₂ r₃ : Region}
    (h₁ : r₁.disjoint r₃) (h₂ : r₂.disjoint r₃) : (r₁.union r₂).disjoint r₃ := by
  intro a ⟨hu, h3⟩
  rcases (union_contains r₁ r₂ a).1 hu with ha | hb
  · exact h₁ a ⟨ha, h3⟩
  · exact h₂ a ⟨hb, h3⟩

theorem union_disjoint_right {r₁ r₂ r₃ : Region}
    (h₁ : r₁.disjoint r₂) (h₂ : r₁.disjoint r₃) : r₁.disjoint (r₂.union r₃) :=
  Region.disjoint_symm (union_disjoint_left (Region.disjoint_symm h₁) (Region.disjoint_symm h₂))

/-- Overwrite `dst` with bytes from `src` inside `r`, keeping `dst` outside `r`. -/
def patch (r : Region) (src dst : Mem) : Mem :=
  fun a => if r.mem a then src a else dst a

theorem patch_in (r : Region) (src dst : Mem) {a : Nat} (ha : r.contains a) :
    r.patch src dst a = src a := by
  simp only [patch, contains] at ha ⊢
  rw [ha]
  simp

theorem patch_out (r : Region) (src dst : Mem) {a : Nat} (ha : ¬ r.contains a) :
    r.patch src dst a = dst a := by
  have hf : r.mem a = false := by
    cases h : r.mem a with
    | false => rfl
    | true => exact False.elim (ha h)
  simp [patch, hf]

theorem patch_self (r : Region) (m : Mem) : r.patch m m = m := by
  funext a
  simp [patch]

theorem patch_idem (r : Region) (m₁ m₂ m : Mem) :
    r.patch m₁ (r.patch m₂ m) = r.patch m₁ m := by
  funext a
  cases h : r.mem a <;> simp [patch, h]

theorem patch_eq_of_outside {r : Region} {m m' : Mem}
    (h : ∀ a, ¬ r.contains a → m' a = m a) : r.patch m' m = m' := by
  funext a
  cases hm : r.mem a with
  | true => simp [patch, hm]
  | false =>
      simp only [patch, hm, Bool.false_eq_true, ↓reduceIte]
      exact (h a (by simp [contains, hm])).symm

theorem patch_comm {r₁ r₂ : Region} (hd : r₁.disjoint r₂) (m₁ m₂ m : Mem) :
    r₁.patch m₁ (r₂.patch m₂ m) = r₂.patch m₂ (r₁.patch m₁ m) := by
  funext a
  cases h1 : r₁.mem a with
  | true =>
      have h2 : r₂.mem a = false := by
        cases h2' : r₂.mem a with
        | false => rfl
        | true => exact False.elim (hd a ⟨h1, h2'⟩)
      simp [patch, h1, h2]
  | false =>
      simp [patch, h1]

end Region

/-- Read-only memory `ro` is disjoint from writable region `own`. -/
def RoDisjoint (ro : Nat → Prop) (own : Region) : Prop :=
  ∀ a, ro a → ¬ own.contains a

/-- Two memories agree at every address satisfying `P`. -/
def MemAgreeOn (P : Nat → Prop) (m₁ m₂ : Mem) : Prop :=
  ∀ a, P a → m₁ a = m₂ a

theorem MemAgreeOn.symm {P : Nat → Prop} {m₁ m₂ : Mem} (h : MemAgreeOn P m₁ m₂) :
    MemAgreeOn P m₂ m₁ :=
  fun a ha => (h a ha).symm

theorem MemAgreeOn.trans {P : Nat → Prop} {m₁ m₂ m₃ : Mem}
    (h₁ : MemAgreeOn P m₁ m₂) (h₂ : MemAgreeOn P m₂ m₃) : MemAgreeOn P m₁ m₃ :=
  fun a ha => (h₁ a ha).trans (h₂ a ha)

/-! ## Rely-Guarantee Localized Sequential Thread (`LocalThread`) -/

/-- A sequential worker thread executing against shared read-only memory `ro` and
an exclusively owned writable region `own`. -/
structure LocalThread (ro : Nat → Prop) (own : Region) (σ : Type) where
  /-- Initial private state (registers, instruction pointer, flags). -/
  init : σ
  /-- Single small-step transition; `none` denotes halted/exited. -/
  step : σ → Mem → Option (σ × Mem)
  /-- **Guarantee (write isolation)**: no byte outside `own` is ever modified. -/
  writeLocal : ∀ s m s' m', step s m = some (s', m') → ∀ a, ¬ own.contains a → m' a = m a
  /-- **Rely (read locality)**: stepping on any memory agreeing on `own ∪ ro` yields the
  exact same local state and the exact same writes inside `own`, preserving outside bytes. -/
  readLocal : ∀ s m₁ m₂,
    MemAgreeOn (fun a => own.contains a ∨ ro a) m₁ m₂ →
    (step s m₁).map (fun p => (p.1, own.patch p.2 m₂)) = step s m₂

namespace LocalThread

/-- Totalized single step: advances if active, idempotent no-op once halted (`none`). -/
def stepOne {ro : Nat → Prop} {own : Region} {σ : Type}
    (t : LocalThread ro own σ) (s : σ) (m : Mem) : σ × Mem :=
  match t.step s m with
  | some p => p
  | none => (s, m)

/-- Run a single thread in isolation for `k` steps. -/
def runN {ro : Nat → Prop} {own : Region} {σ : Type}
    (t : LocalThread ro own σ) : Nat → σ → Mem → σ × Mem
  | 0, s, m => (s, m)
  | k + 1, s, m =>
      let p := t.stepOne s m
      t.runN k p.1 p.2

theorem stepOne_writeLocal {ro : Nat → Prop} {own : Region} {σ : Type}
    (t : LocalThread ro own σ) (s : σ) (m : Mem) :
    ∀ a, ¬ own.contains a → (t.stepOne s m).2 a = m a := by
  intro a ha
  unfold stepOne
  cases hs : t.step s m with
  | none => rfl
  | some p => exact t.writeLocal s m p.1 p.2 hs a ha

theorem stepOne_readLocal {ro : Nat → Prop} {own : Region} {σ : Type}
    (t : LocalThread ro own σ) (s : σ) {m₁ m₂ : Mem}
    (hag : MemAgreeOn (fun a => own.contains a ∨ ro a) m₁ m₂) :
    t.stepOne s m₂ = ((t.stepOne s m₁).1, own.patch (t.stepOne s m₁).2 m₂) := by
  have hrl := t.readLocal s m₁ m₂ hag
  unfold stepOne
  cases hs : t.step s m₁ with
  | none =>
      rw [hs] at hrl
      simp only [Option.map_none] at hrl
      rw [← hrl]
      have hpat : own.patch m₁ m₂ = m₂ := by
        funext a
        cases hm : own.mem a with
        | true =>
            simp only [Region.patch, hm, ↓reduceIte]
            exact hag a (.inl hm)
        | false =>
            simp [Region.patch, hm]
      rw [hpat]
  | some p =>
      rw [hs] at hrl
      simp only [Option.map_some] at hrl
      rw [← hrl]

theorem runN_writeLocal {ro : Nat → Prop} {own : Region} {σ : Type}
    (t : LocalThread ro own σ) :
    ∀ (k : Nat) (s : σ) (m : Mem) (a : Nat), ¬ own.contains a → (t.runN k s m).2 a = m a
  | 0, _, _, _, _ => rfl
  | k + 1, s, m, a, ha => by
      simp only [runN]
      have h1 := t.stepOne_writeLocal s m a ha
      have h2 := t.runN_writeLocal k (t.stepOne s m).1 (t.stepOne s m).2 a ha
      exact h2.trans h1

theorem runN_readLocal {ro : Nat → Prop} {own : Region} {σ : Type}
    (t : LocalThread ro own σ) (hro : RoDisjoint ro own) :
    ∀ (k : Nat) (s : σ) (m₁ m₂ : Mem),
      MemAgreeOn (fun a => own.contains a ∨ ro a) m₁ m₂ →
      t.runN k s m₂ = ((t.runN k s m₁).1, own.patch (t.runN k s m₁).2 m₂)
  | 0, s, m₁, m₂, hag => by
      simp only [runN]
      have hpat : own.patch m₁ m₂ = m₂ := by
        funext a
        cases hm : own.mem a with
        | true =>
            simp only [Region.patch, hm, ↓reduceIte]
            exact hag a (.inl hm)
        | false =>
            simp [Region.patch, hm]
      rw [hpat]
  | k + 1, s, m₁, m₂, hag => by
      simp only [runN]
      have hs := t.stepOne_readLocal s hag
      rw [hs]
      have hag' : MemAgreeOn (fun a => own.contains a ∨ ro a)
          (t.stepOne s m₁).2 (own.patch (t.stepOne s m₁).2 m₂) := by
        intro a ha
        rcases ha with hin | hroa
        · rw [own.patch_in _ _ hin]
        · have hout : ¬ own.contains a := hro a hroa
          rw [own.patch_out _ _ hout, t.stepOne_writeLocal s m₁ a hout]
          exact hag a (.inr hroa)
      have ih := t.runN_readLocal hro k (t.stepOne s m₁).1 (t.stepOne s m₁).2
        (own.patch (t.stepOne s m₁).2 m₂) hag'
      rw [ih, Region.patch_idem]

theorem runN_add {ro : Nat → Prop} {own : Region} {σ : Type}
    (t : LocalThread ro own σ) :
    ∀ (k₁ k₂ : Nat) (s : σ) (m : Mem),
      t.runN (k₁ + k₂) s m = let p := t.runN k₁ s m; t.runN k₂ p.1 p.2
  | 0, k₂, s, m => by simp [runN]
  | k₁ + 1, k₂, s, m => by
      have hadd : k₁ + 1 + k₂ = (k₁ + k₂) + 1 := by omega
      rw [hadd]
      simp only [runN]
      exact t.runN_add k₁ k₂ (t.stepOne s m).1 (t.stepOne s m).2

theorem runN_of_halted {ro : Nat → Prop} {own : Region} {σ : Type}
    (t : LocalThread ro own σ) {s : σ} {m : Mem} (hh : t.step s m = none) :
    ∀ k : Nat, t.runN k s m = (s, m)
  | 0 => rfl
  | k + 1 => by
      simp only [runN, stepOne, hh]
      exact t.runN_of_halted hh k

end LocalThread

/-! ## Multi-Core Fork-Join Parallel System & Arbitrary Interleaving Schedules -/

/-- An `n`-thread shared-nothing parallel system over shared read-only memory `ro`
and pairwise disjoint writable worker regions `regions i`. -/
structure ParSystem (n : Nat) (ro : Nat → Prop) (σ : Type) where
  regions : Fin n → Region
  threads : (i : Fin n) → LocalThread ro (regions i) σ
  disjoint : ∀ i j : Fin n, i ≠ j → (regions i).disjoint (regions j)
  roDisjoint : ∀ i : Fin n, RoDisjoint ro (regions i)

/-- Joint machine state of `n` threads plus shared address space `mem`. -/
structure ParState (n : Nat) (σ : Type) where
  locals : Fin n → σ
  mem : Mem

/-- An arbitrary finite interleaving schedule choosing which thread steps next. -/
abbrev Schedule (n : Nat) := List (Fin n)

namespace ParSystem

variable {n : Nat} {ro : Nat → Prop} {σ : Type}

/-- Initial fork state: every worker starts at its `init` state on `initMem`. -/
def initState (sys : ParSystem n ro σ) (initMem : Mem) : ParState n σ :=
  { locals := fun i => (sys.threads i).init, mem := initMem }

/-- Execute one step of thread `i` in the shared address space. -/
def stepThread (sys : ParSystem n ro σ) (st : ParState n σ) (i : Fin n) : ParState n σ :=
  let p := (sys.threads i).stepOne (st.locals i) st.mem
  { locals := fun j => if j = i then p.1 else st.locals j
    mem := p.2 }

/-- Execute an arbitrary interleaving schedule `sched`. -/
def runSchedule (sys : ParSystem n ro σ) (st : ParState n σ) : Schedule n → ParState n σ
  | [] => st
  | i :: rest => sys.runSchedule (sys.stepThread st i) rest

theorem runSchedule_append (sys : ParSystem n ro σ) (st : ParState n σ)
    (s₁ s₂ : Schedule n) :
    sys.runSchedule st (s₁ ++ s₂) = sys.runSchedule (sys.runSchedule st s₁) s₂ := by
  induction s₁ generalizing st with
  | nil => rfl
  | cons i rest ih => exact ih (sys.stepThread st i)

/-- **Core Confluence Theorem (`disjoint_step_commute`)**:
steps of any two distinct threads `i ≠ j` operating on disjoint writable regions and shared
read-only memory commute identically on BOTH local states and global memory. -/
theorem disjoint_step_commute (sys : ParSystem n ro σ) (st : ParState n σ)
    {i j : Fin n} (hne : i ≠ j) :
    sys.stepThread (sys.stepThread st i) j = sys.stepThread (sys.stepThread st j) i := by
  have hdij : (sys.regions i).disjoint (sys.regions j) := sys.disjoint i j hne
  have hdji : (sys.regions j).disjoint (sys.regions i) := Region.disjoint_symm hdij
  let pi := (sys.threads i).stepOne (st.locals i) st.mem
  let pj := (sys.threads j).stepOne (st.locals j) st.mem
  -- `pi.2` agrees with `st.mem` on `regions j ∪ ro`
  have hag_j : MemAgreeOn (fun a => (sys.regions j).contains a ∨ ro a) st.mem pi.2 := by
    intro a ha
    have hout : ¬ (sys.regions i).contains a := by
      rcases ha with hj | hro
      · exact fun hi => hdij a ⟨hi, hj⟩
      · exact sys.roDisjoint i a hro
    exact ((sys.threads i).stepOne_writeLocal (st.locals i) st.mem a hout).symm
  -- `pj.2` agrees with `st.mem` on `regions i ∪ ro`
  have hag_i : MemAgreeOn (fun a => (sys.regions i).contains a ∨ ro a) st.mem pj.2 := by
    intro a ha
    have hout : ¬ (sys.regions j).contains a := by
      rcases ha with hi | hro
      · exact fun hj => hdij a ⟨hi, hj⟩
      · exact sys.roDisjoint j a hro
    exact ((sys.threads j).stepOne_writeLocal (st.locals j) st.mem a hout).symm
  have hstep_j : (sys.threads j).stepOne (st.locals j) pi.2 = (pj.1, (sys.regions j).patch pj.2 pi.2) :=
    (sys.threads j).stepOne_readLocal (st.locals j) hag_j
  have hstep_i : (sys.threads i).stepOne (st.locals i) pj.2 = (pi.1, (sys.regions i).patch pi.2 pj.2) :=
    (sys.threads i).stepOne_readLocal (st.locals i) hag_i
  have hpi_patch : (sys.regions i).patch pi.2 st.mem = pi.2 :=
    Region.patch_eq_of_outside ((sys.threads i).stepOne_writeLocal (st.locals i) st.mem)
  have hpj_patch : (sys.regions j).patch pj.2 st.mem = pj.2 :=
    Region.patch_eq_of_outside ((sys.threads j).stepOne_writeLocal (st.locals j) st.mem)
  have hmem_eq : (sys.regions j).patch pj.2 pi.2 = (sys.regions i).patch pi.2 pj.2 := by
    rw [← hpi_patch, Region.patch_comm hdji, hpj_patch, hpi_patch]
  have hne' : j ≠ i := Ne.symm hne
  cases st with
  | mk locals mem =>
      simp only [stepThread, hne, hne', ↓reduceIte]
      change ParState.mk (fun k => if k = j then ((sys.threads j).stepOne (locals j) pi.2).1
                                   else if k = i then pi.1 else locals k)
                         ((sys.threads j).stepOne (locals j) pi.2).2 =
             ParState.mk (fun k => if k = i then ((sys.threads i).stepOne (locals i) pj.2).1
                                   else if k = j then pj.1 else locals k)
                         ((sys.threads i).stepOne (locals i) pj.2).2
      rw [hstep_j, hstep_i, hmem_eq]
      congr 1
      funext k
      by_cases hkj : k = j
      · subst hkj; simp [hne']
      · by_cases hki : k = i
        · subst hki; simp [hne]
        · simp [hkj, hki]

/-- Any single step commutes with any schedule (regardless of thread identity). -/
theorem stepThread_comm_any (sys : ParSystem n ro σ) (st : ParState n σ) (i j : Fin n) :
    sys.stepThread (sys.stepThread st i) j = sys.stepThread (sys.stepThread st j) i := by
  by_cases h : i = j
  · subst h; rfl
  · exact sys.disjoint_step_commute st h

/-- Pushing one step `i` past any schedule `sched` leaves the resulting state identical. -/
theorem stepThread_comm_runSchedule (sys : ParSystem n ro σ) (st : ParState n σ)
    (i : Fin n) (sched : Schedule n) :
    sys.runSchedule (sys.stepThread st i) sched = sys.stepThread (sys.runSchedule st sched) i := by
  induction sched generalizing st with
  | nil => rfl
  | cons j rest ih =>
      simp only [runSchedule]
      rw [sys.stepThread_comm_any st i j]
      exact ih (sys.stepThread st j)

/-- Repeat thread `i` `k` times consecutively. -/
def repeatThread (i : Fin n) (k : Nat) : Schedule n :=
  List.replicate k i

/-- Canonical sequential schedule executing thread `0` for `counts 0` steps, then thread `1`
for `counts 1` steps, ..., up to thread `n - 1` for `counts (n - 1)` steps. -/
def canonicalScheduleFrom (counts : Fin n → Nat) : List (Fin n) → Schedule n
  | [] => []
  | i :: rest => repeatThread i (counts i) ++ canonicalScheduleFrom counts rest

/-- Canonical sequential schedule across all `n` threads in `Fin.list n` order. -/
def canonicalSchedule (counts : Fin n → Nat) : Schedule n :=
  canonicalScheduleFrom counts (List.finRange n)

private theorem runSchedule_canonical_inc (sys : ParSystem n ro σ) (counts : Fin n → Nat)
    (i : Fin n) :
    ∀ (l : List (Fin n)) (st : ParState n σ),
      i ∈ l → l.Nodup →
      sys.runSchedule st (canonicalScheduleFrom (fun j => if j = i then counts i + 1 else counts j) l) =
        sys.stepThread (sys.runSchedule st (canonicalScheduleFrom counts l)) i
  | [], _, hmem, _ => by cases hmem
  | j :: rest, st, hmem, hnd => by
      rw [List.nodup_cons] at hnd
      obtain ⟨hnotmem, hndRest⟩ := hnd
      simp only [canonicalScheduleFrom, runSchedule_append]
      by_cases hji : j = i
      · subst hji
        have hrest_eq :
            canonicalScheduleFrom (fun k => if k = j then counts j + 1 else counts k) rest =
              canonicalScheduleFrom counts rest := by
          clear hmem hndRest
          induction rest with
          | nil => rfl
          | cons a as ih =>
              have ha : a ≠ j := fun h => hnotmem (h ▸ List.mem_cons_self ..)
              have hnot' : j ∉ as := fun h => hnotmem (List.mem_cons_of_mem _ h)
              simp only [canonicalScheduleFrom, ha, ↓reduceIte]
              rw [ih hnot']
        rw [hrest_eq]
        simp only [↓reduceIte, repeatThread, List.replicate_succ, runSchedule]
        rw [sys.stepThread_comm_runSchedule _ j (List.replicate (counts j) j),
            sys.stepThread_comm_runSchedule _ j (canonicalScheduleFrom counts rest)]
      · have hmemRest : i ∈ rest := by
          rcases List.mem_cons.1 hmem with rfl | hr
          · exact False.elim (hji rfl)
          · exact hr
        simp only [hji, ↓reduceIte]
        exact runSchedule_canonical_inc sys counts i rest
          (sys.runSchedule st (repeatThread j (counts j))) hmemRest hndRest

/-- **Canonical Sequentialization Lemma**: running ANY interleaving schedule `sched` yields
the EXACT same state as running the canonical sequential schedule with the same per-thread
step counts `fun i => sched.count i`. -/
theorem runSchedule_eq_canonical (sys : ParSystem n ro σ) (st : ParState n σ)
    (sched : Schedule n) :
    sys.runSchedule st sched = sys.runSchedule st (canonicalSchedule (fun i => sched.count i)) := by
  induction sched generalizing st with
  | nil =>
      suffices h : ∀ l : List (Fin n), canonicalScheduleFrom (fun _ => 0) l = [] by
        simp [canonicalSchedule, h, runSchedule]
      intro l
      induction l with
      | nil => rfl
      | cons _ rest ih => simp [canonicalScheduleFrom, repeatThread, ih]
  | cons i rest ih =>
      simp only [runSchedule]
      rw [ih (sys.stepThread st i), sys.stepThread_comm_runSchedule]
      have hcnt : (fun j : Fin n => (i :: rest).count j) =
          (fun j : Fin n => if j = i then rest.count i + 1 else rest.count j) := by
        funext j
        by_cases hji : j = i
        · subst hji; simp
        · simp [Ne.symm hji, hji]
      rw [hcnt]
      unfold canonicalSchedule
      exact (runSchedule_canonical_inc sys (fun j => rest.count j) i (List.finRange n) st
        (List.mem_finRange i) (List.nodup_finRange n)).symm

/-- **Schedule Permutation Equivalence (`schedule_perm_eq`)**:
any two parallel interleaving schedules that execute each thread the same number of times
produce the EXACT same final state (all local states and every byte of memory). -/
theorem schedule_perm_eq (sys : ParSystem n ro σ) (st : ParState n σ)
    {sched₁ sched₂ : Schedule n}
    (hcnt : ∀ i : Fin n, sched₁.count i = sched₂.count i) :
    sys.runSchedule st sched₁ = sys.runSchedule st sched₂ := by
  rw [sys.runSchedule_eq_canonical st sched₁, sys.runSchedule_eq_canonical st sched₂]
  have hfun : (fun i => sched₁.count i) = (fun i => sched₂.count i) := funext hcnt
  rw [hfun]

/-! ## Isolation & Lift to Single-Thread Execution -/

/-- Run thread `i` alone in isolation on `initMem` for `k` steps. -/
def isolatedRun (sys : ParSystem n ro σ) (initMem : Mem) (i : Fin n) (k : Nat) : σ × Mem :=
  (sys.threads i).runN k (sys.threads i).init initMem

private theorem runSchedule_other_preserves (sys : ParSystem n ro σ) (i : Fin n) :
    ∀ (sched : Schedule n) (st : ParState n σ),
      i ∉ sched →
      (sys.runSchedule st sched).locals i = st.locals i ∧
      MemAgreeOn (fun a => (sys.regions i).contains a ∨ ro a) st.mem (sys.runSchedule st sched).mem
  | [], st, _ => ⟨rfl, fun _ _ => rfl⟩
  | j :: rest, st, hnot => by
      have hne : j ≠ i := fun h => hnot (h ▸ List.mem_cons_self ..)
      have hnot' : i ∉ rest := fun h => hnot (List.mem_cons_of_mem _ h)
      have hdji : (sys.regions j).disjoint (sys.regions i) := sys.disjoint j i hne
      have hloc1 : (sys.stepThread st j).locals i = st.locals i := by
        simp [stepThread, Ne.symm hne]
      have hmem1 : MemAgreeOn (fun a => (sys.regions i).contains a ∨ ro a)
          st.mem (sys.stepThread st j).mem := by
        intro a ha
        have hout : ¬ (sys.regions j).contains a := by
          rcases ha with hi | hro
          · exact fun hj => hdji a ⟨hj, hi⟩
          · exact sys.roDisjoint j a hro
        exact ((sys.threads j).stepOne_writeLocal (st.locals j) st.mem a hout).symm
      have ih := runSchedule_other_preserves sys i rest (sys.stepThread st j) hnot'
      exact ⟨ih.1.trans hloc1, hmem1.trans ih.2⟩

private theorem runSchedule_repeat_eq_runN (sys : ParSystem n ro σ) (i : Fin n) :
    ∀ (k : Nat) (st : ParState n σ),
      (sys.runSchedule st (repeatThread i k)).locals i =
        ((sys.threads i).runN k (st.locals i) st.mem).1 ∧
      (sys.runSchedule st (repeatThread i k)).mem =
        ((sys.threads i).runN k (st.locals i) st.mem).2
  | 0, _ => ⟨rfl, rfl⟩
  | k + 1, st => by
      simp only [repeatThread, List.replicate_succ, runSchedule, LocalThread.runN]
      have ih := runSchedule_repeat_eq_runN sys i k (sys.stepThread st i)
      simpa [stepThread, repeatThread] using ih

/-- Memory outside ALL worker regions (including all shared read-only memory `ro`) is
never modified by ANY schedule. -/
theorem runSchedule_outside_all (sys : ParSystem n ro σ) (st : ParState n σ)
    (sched : Schedule n) {a : Nat} (hout : ∀ j : Fin n, ¬ (sys.regions j).contains a) :
    (sys.runSchedule st sched).mem a = st.mem a := by
  induction sched generalizing st with
  | nil => rfl
  | cons j rest ih =>
      simp only [runSchedule]
      rw [ih (sys.stepThread st j)]
      exact (sys.threads j).stepOne_writeLocal (st.locals j) st.mem a (hout j)

/-- Read-only memory `ro` is preserved byte-for-byte under ANY parallel schedule. -/
theorem runSchedule_preserves_ro (sys : ParSystem n ro σ) (st : ParState n σ)
    (sched : Schedule n) {a : Nat} (hro : ro a) :
    (sys.runSchedule st sched).mem a = st.mem a :=
  sys.runSchedule_outside_all st sched (fun j => sys.roDisjoint j a hro)

/-- **Per-Thread Isolation Theorem (`runSchedule_local_eq_isolated`)**:
under ANY parallel interleaving schedule `sched`, thread `i`'s resulting local state AND
every memory byte inside `regions i` are IDENTICAL to running thread `i` ALONE in isolation
on `initMem` for `sched.count i` steps. -/
theorem runSchedule_local_eq_isolated (sys : ParSystem n ro σ) (initMem : Mem)
    (sched : Schedule n) (i : Fin n) :
    let final := sys.runSchedule (sys.initState initMem) sched
    let iso := sys.isolatedRun initMem i (sched.count i)
    final.locals i = iso.1 ∧
    ∀ a, (sys.regions i).contains a → final.mem a = iso.2 a := by
  let k := sched.count i
  let others := sched.filter (fun j => decide (j ≠ i))
  have hcnt : ∀ j : Fin n, sched.count j = (repeatThread i k ++ others).count j := by
    intro j
    rw [List.count_append]
    by_cases hji : j = i
    · subst hji
      have ho : others.count j = 0 :=
        List.count_eq_zero.2 (by simp [others])
      have hr : (repeatThread j k).count j = k := by
        simp [repeatThread]
      rw [hr, ho, Nat.add_zero]
    · have hr : (repeatThread i k).count j = 0 :=
        List.count_eq_zero.2 (by simp [repeatThread, hji])
      have ho : others.count j = sched.count j := by
        simp [others, List.count_filter, hji]
      rw [hr, ho, Nat.zero_add]
  have heq := sys.schedule_perm_eq (sys.initState initMem) hcnt
  have hnot : i ∉ others := by
    simp [others]
  dsimp only
  rw [heq, runSchedule_append]
  have hrep := runSchedule_repeat_eq_runN sys i k (sys.initState initMem)
  have hoth := runSchedule_other_preserves sys i others
    (sys.runSchedule (sys.initState initMem) (repeatThread i k)) hnot
  refine ⟨?_, ?_⟩
  · rw [hoth.1, hrep.1]
    rfl
  · intro a ha
    rw [← hoth.2 a (.inl ha), hrep.2]
    rfl

/-! ## Fork-Join Completion, Sequential Equivalence, and Soundness Lifting -/

/-- Each thread `i` halts within `steps i` isolated steps from `initMem`. -/
def TerminatesIn (sys : ParSystem n ro σ) (initMem : Mem) (steps : Fin n → Nat) : Prop :=
  ∀ i : Fin n,
    let p := sys.isolatedRun initMem i (steps i)
    (sys.threads i).step p.1 p.2 = none

/-- A schedule `sched` gives every thread `i` at least `steps i` steps. -/
def Completes (steps : Fin n → Nat) (sched : Schedule n) : Prop :=
  ∀ i : Fin n, steps i ≤ sched.count i

/-- Sequential fork-join baseline: run thread `0` for `steps 0` steps, then thread `1`
for `steps 1` steps, ..., up to thread `n - 1` for `steps (n - 1)` steps. -/
def runSeqCounts (sys : ParSystem n ro σ) (initMem : Mem) (steps : Fin n → Nat) : ParState n σ :=
  sys.runSchedule (sys.initState initMem) (canonicalSchedule steps)

theorem isolatedRun_ge_of_terminates (sys : ParSystem n ro σ) {initMem : Mem}
    {steps : Fin n → Nat} (hterm : sys.TerminatesIn initMem steps)
    (i : Fin n) {k : Nat} (hle : steps i ≤ k) :
    sys.isolatedRun initMem i k = sys.isolatedRun initMem i (steps i) := by
  have hk : k = steps i + (k - steps i) := by omega
  rw [hk]
  unfold isolatedRun
  rw [(sys.threads i).runN_add (steps i) (k - steps i)]
  exact (sys.threads i).runN_of_halted (hterm i) (k - steps i)

/-- **Fork-Join = Sequential Execution Theorem (`forkJoin_eq_seq`)**:
for ANY completing parallel interleaving schedule `sched`, the final global state
(every thread's local state AND every byte of memory) is IDENTICAL to sequential execution
`runSeqCounts`. -/
theorem forkJoin_eq_seq (sys : ParSystem n ro σ) {initMem : Mem}
    {steps : Fin n → Nat} (hterm : sys.TerminatesIn initMem steps)
    {sched : Schedule n} (hcomp : Completes steps sched) :
    sys.runSchedule (sys.initState initMem) sched = sys.runSeqCounts initMem steps := by
  have hcan_cnt : ∀ i : Fin n, (canonicalSchedule steps).count i = steps i := by
    intro i
    suffices h : ∀ (l : List (Fin n)), l.Nodup →
        (canonicalScheduleFrom steps l).count i = if i ∈ l then steps i else 0 by
      have hi := h (List.finRange n) (List.nodup_finRange n)
      simpa [canonicalSchedule, List.mem_finRange] using hi
    intro l
    induction l with
    | nil => intro _; rfl
    | cons j rest ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        obtain ⟨hnj, hnd'⟩ := hnd
        simp only [canonicalScheduleFrom, List.count_append, repeatThread, List.count_replicate]
        rw [ih hnd']
        by_cases hij : j = i
        · subst hij
          simp [hnj]
        · have hij' : i ≠ j := Ne.symm hij
          simp [hij, hij']
  have hst1 := sys.runSchedule_local_eq_isolated initMem sched
  have hst2 := sys.runSchedule_local_eq_isolated initMem (canonicalSchedule steps)
  cases h1 : sys.runSchedule (sys.initState initMem) sched with
  | mk loc1 mem1 =>
    cases h2 : sys.runSeqCounts initMem steps with
    | mk loc2 mem2 =>
      congr 1
      · funext i
        have hi1 := (hst1 i).1
        have hi2 := (hst2 i).1
        rw [h1] at hi1
        have h2' : sys.runSchedule (sys.initState initMem) (canonicalSchedule steps) = ⟨loc2, mem2⟩ := h2
        rw [h2', hcan_cnt i] at hi2
        dsimp only at hi1 hi2
        rw [hi1, hi2, sys.isolatedRun_ge_of_terminates hterm i (hcomp i)]
      · funext a
        by_cases hex : ∃ i : Fin n, (sys.regions i).contains a
        · obtain ⟨i, hi⟩ := hex
          have hm1 := (hst1 i).2 a hi
          have hm2 := (hst2 i).2 a hi
          rw [h1] at hm1
          have h2' : sys.runSchedule (sys.initState initMem) (canonicalSchedule steps) = ⟨loc2, mem2⟩ := h2
          rw [h2', hcan_cnt i] at hm2
          dsimp only at hm1 hm2
          rw [hm1, hm2, sys.isolatedRun_ge_of_terminates hterm i (hcomp i)]
        · have hout : ∀ j : Fin n, ¬ (sys.regions j).contains a := fun j hj => hex ⟨j, hj⟩
          have ho1 := sys.runSchedule_outside_all (sys.initState initMem) sched hout
          have ho2 := sys.runSchedule_outside_all (sys.initState initMem) (canonicalSchedule steps) hout
          rw [h1] at ho1
          have h2' : sys.runSchedule (sys.initState initMem) (canonicalSchedule steps) = ⟨loc2, mem2⟩ := h2
          rw [h2'] at ho2
          exact ho1.trans ho2.symm

/-- **Fork-Join Determinism (`forkJoin_deterministic`)**:
any two completing parallel schedules produce the exact same final state. -/
theorem forkJoin_deterministic (sys : ParSystem n ro σ) {initMem : Mem}
    {steps : Fin n → Nat} (hterm : sys.TerminatesIn initMem steps)
    {sched₁ sched₂ : Schedule n}
    (h1 : Completes steps sched₁) (h2 : Completes steps sched₂) :
    sys.runSchedule (sys.initState initMem) sched₁ =
      sys.runSchedule (sys.initState initMem) sched₂ :=
  (sys.forkJoin_eq_seq hterm h1).trans (sys.forkJoin_eq_seq hterm h2).symm

/-- **Fork-Join Reduction Soundness (`forkJoin_reduce_eq`)**:
for any local result extractor depending only on `regions i ∪ ro` and any reducer `reduce`,
ANY completing parallel schedule computes the exact reduction of isolated per-thread runs. -/
theorem forkJoin_reduce_eq {β γ : Type} (sys : ParSystem n ro σ) {initMem : Mem}
    {steps : Fin n → Nat} (hterm : sys.TerminatesIn initMem steps)
    {sched : Schedule n} (hcomp : Completes steps sched)
    (extract : Fin n → σ → Mem → β)
    (hExtLocal : ∀ i s m₁ m₂,
      MemAgreeOn (fun a => (sys.regions i).contains a ∨ ro a) m₁ m₂ →
      extract i s m₁ = extract i s m₂)
    (reduce : (Fin n → β) → γ) :
    let final := sys.runSchedule (sys.initState initMem) sched
    reduce (fun i => extract i (final.locals i) final.mem) =
      reduce (fun i =>
        let p := sys.isolatedRun initMem i (steps i)
        extract i p.1 p.2) := by
  dsimp only
  congr 1
  funext i
  have hiso := sys.runSchedule_local_eq_isolated initMem sched i
  dsimp only at hiso
  rw [hiso.1]
  have hge := sys.isolatedRun_ge_of_terminates hterm i (hcomp i)
  have hloc_eq : (sys.isolatedRun initMem i (sched.count i)).1 =
      (sys.isolatedRun initMem i (steps i)).1 := congrArg Prod.fst hge
  rw [hloc_eq]
  apply hExtLocal i
  intro a ha
  rcases ha with hin | hro
  · rw [hiso.2 a hin, hge]
  · rw [sys.runSchedule_preserves_ro (sys.initState initMem) sched hro]
    exact ((sys.threads i).runN_writeLocal (steps i) (sys.threads i).init initMem a
      (sys.roDisjoint i a hro)).symm

/-- **Sequential-to-Parallel Compiler Soundness Lift (`forkJoin_lift_soundness`)**:
given ANY per-thread sequential compiler soundness theorem (`extract i p.1 p.2 = spec i`
for each isolated thread run), ANY completing parallel execution under ANY OS thread
interleaving computes `reduce spec`. -/
theorem forkJoin_lift_soundness {β γ : Type} (sys : ParSystem n ro σ) {initMem : Mem}
    {steps : Fin n → Nat} (hterm : sys.TerminatesIn initMem steps)
    {sched : Schedule n} (hcomp : Completes steps sched)
    (extract : Fin n → σ → Mem → β)
    (hExtLocal : ∀ i s m₁ m₂,
      MemAgreeOn (fun a => (sys.regions i).contains a ∨ ro a) m₁ m₂ →
      extract i s m₁ = extract i s m₂)
    (reduce : (Fin n → β) → γ)
    (spec : Fin n → β)
    (hSeqSound : ∀ i : Fin n,
      let p := sys.isolatedRun initMem i (steps i)
      extract i p.1 p.2 = spec i) :
    let final := sys.runSchedule (sys.initState initMem) sched
    reduce (fun i => extract i (final.locals i) final.mem) = reduce spec := by
  dsimp only
  rw [sys.forkJoin_reduce_eq hterm hcomp extract hExtLocal reduce]
  congr 1
  funext i
  exact hSeqSound i

end ParSystem

/-! ## Canonical Deterministic `leftSplit` Binary Tree & Exact Integer Quire Reducers

Matches the fixed `K_TILE = 16`, `C = 256` chunk geometry shared by `IxNN` and `B2M16`:
1. **`leftSplitFold` / `LeftSplitTree`**: splits any list of length `n ≥ 2` at the largest
   power of 2 strictly less than `n` (`leftSplitMid n`). Even when `op` is non-associative
   and non-commutative (e.g. IEEE-754 rounded addition or `combineSoftmaxPair`), splitting
   aligned chunks across any number of workers and merging at parent nodes produces the
   **bit-identical** result of sequential canonical evaluation.
2. **`bottomUpLeftSplit`**: iterative power-of-two doubling (`stride = 1, 2, 4, ...`, matching
   `ThreadShell`'s in-place `TB.lsInit..TB.lsDone` reduction loop), proved equal to
   `leftSplitFold` for **every** `n : Nat` and **every** binary operation `op`.
3. **`QuireI32` / `QuireI64`**: exact signed integer superaccumulators in `ℤ` for `INT8`
   (`Int32`) and `FP8 E4M3FN` (`Int64`), proved associative, commutative, invariant under
   `leftSplit` vs `foldl`, and overflow-bounded.
-/

/-- Canonical SIMD tile width matching `IxNN` and `B2M16` (`K_TILE = 16`). -/
def kTile : Nat := 16

/-- Canonical chunk size matching `IxNN` and `B2M16` (`C = 256 = 16 * K_TILE`). -/
def chunkSize : Nat := 256

theorem chunkSize_eq_16_kTile : chunkSize = 16 * kTile := rfl

/-- Helper computing the largest power of 2 strictly less than `n` starting from `acc = 2^k`. -/
def largestPow2LtAux : Nat → Nat → Nat → Nat
  | 0, acc, _ => acc
  | fuel + 1, acc, n =>
      if 2 * acc < n then largestPow2LtAux fuel (2 * acc) n else acc

/-- Canonical `leftSplit` pivot: largest power of 2 strictly less than `n` (returns `1` for `n ≤ 2`). -/
def leftSplitMid (n : Nat) : Nat :=
  if n ≤ 2 then 1 else largestPow2LtAux n 1 n

/-- Exact specification of `leftSplitMid`: `m = leftSplitMid n` satisfies `m = 2^k`, `m < n`,
and `n ≤ 2 * m` for every `n ≥ 2`. -/
theorem leftSplitMid_spec_aux : ∀ (fuel acc n : Nat),
    0 < acc → acc < n → n ≤ acc * 2 ^ (fuel + 1) →
    (∃ k, largestPow2LtAux fuel acc n = acc * 2 ^ k) ∧
    largestPow2LtAux fuel acc n < n ∧
    n ≤ 2 * largestPow2LtAux fuel acc n
  | 0, acc, n, _, hlt, hle => by
      simp only [largestPow2LtAux]
      refine ⟨⟨0, by simp⟩, hlt, ?_⟩
      simpa [Nat.mul_comm] using hle
  | fuel + 1, acc, n, hpos, hlt, hle => by
      simp only [largestPow2LtAux]
      by_cases h2 : 2 * acc < n
      · simp only [h2, ↓reduceIte]
        have hle' : n ≤ (2 * acc) * 2 ^ (fuel + 1) := by
          have heq : acc * 2 ^ (fuel + 2) = (2 * acc) * 2 ^ (fuel + 1) := by
            rw [Nat.pow_succ (2 : Nat) (fuel + 1)]
            simp [Nat.mul_assoc, Nat.mul_comm]
          exact Nat.le_trans hle (Nat.le_of_eq heq)
        obtain ⟨⟨k, hk⟩, hlt', hle''⟩ :=
          leftSplitMid_spec_aux fuel (2 * acc) n (by omega) h2 hle'
        refine ⟨⟨k + 1, ?_⟩, hlt', hle''⟩
        rw [hk, Nat.pow_succ]
        simp [Nat.mul_assoc, Nat.mul_comm]
      · simp only [h2, ↓reduceIte]
        exact ⟨⟨0, by simp⟩, hlt, by omega⟩

theorem leftSplitMid_spec {n : Nat} (hn : 2 ≤ n) :
    (∃ k, leftSplitMid n = 2 ^ k) ∧ leftSplitMid n < n ∧ n ≤ 2 * leftSplitMid n := by
  unfold leftSplitMid
  by_cases h2 : n ≤ 2
  · simp only [h2, ↓reduceIte]
    exact ⟨⟨0, rfl⟩, Nat.lt_of_lt_of_le (by decide : 1 < 2) hn, trivial⟩
  · simp only [h2, ↓reduceIte]
    have hpow : n ≤ 1 * 2 ^ (n + 1) := by
      rw [Nat.one_mul]
      have hlt_pow : ∀ m, m < 2 ^ m := fun m => by
        induction m with
        | zero => decide
        | succ k ih => rw [Nat.pow_succ]; omega
      have h1 : n < 2 ^ n := hlt_pow n
      have h2' : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have h1lt : 1 < n := by omega
    obtain ⟨⟨k, hk⟩, hlt, hle⟩ := leftSplitMid_spec_aux n 1 n (by decide) h1lt hpow
    exact ⟨⟨k, by simpa using hk⟩, hlt, hle⟩

theorem leftSplitMid_pos (n : Nat) : 1 ≤ leftSplitMid n := by
  unfold leftSplitMid
  by_cases h2 : n ≤ 2
  · simp [h2]
  · simp only [h2, ↓reduceIte]
    have hpow : ∀ fuel acc, 1 ≤ acc → 1 ≤ largestPow2LtAux fuel acc n := by
      intro fuel
      induction fuel with
      | zero => intro acc ha; exact ha
      | succ f ih =>
          intro acc ha
          simp only [largestPow2LtAux]
          split
          · exact ih (2 * acc) (by omega)
          · exact ha
    exact hpow n 1 (by decide)

theorem leftSplitMid_unique {n m : Nat} (hn : 2 ≤ n)
    (hpow : ∃ k, m = 2 ^ k) (hlt : m < n) (hle : n ≤ 2 * m) :
    m = leftSplitMid n := by
  obtain ⟨⟨k₂, hm₂⟩, hlt₂, hle₂⟩ := leftSplitMid_spec hn
  obtain ⟨k₁, hm₁⟩ := hpow
  have hlt_pow : ∀ a b, 2 ^ a < 2 ^ b → 2 * 2 ^ a ≤ 2 ^ b := by
    intro a b h
    have hab : a < b := by
      match Nat.lt_or_ge a b with
      | .inl hlt' => exact hlt'
      | .inr hge =>
          have : 2 ^ b ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) hge
          omega
    have hstep : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hab
    rw [Nat.pow_succ] at hstep
    omega
  rw [hm₂] at hlt₂ hle₂
  rw [hm₁] at hlt hle ⊢
  rw [hm₂]
  by_cases h12 : 2 ^ k₁ < 2 ^ k₂
  · have := hlt_pow k₁ k₂ h12; omega
  · by_cases h21 : 2 ^ k₂ < 2 ^ k₁
    · have := hlt_pow k₂ k₁ h21; omega
    · omega

/-- Key halving identity enabling iterative bottom-up `leftSplit` reduction:
for every `n ≥ 3`, `leftSplitMid ((n + 1) / 2) = leftSplitMid n / 2`. -/
theorem leftSplitMid_half {n : Nat} (hn : 3 ≤ n) :
    leftSplitMid ((n + 1) / 2) = leftSplitMid n / 2 := by
  obtain ⟨⟨k, hk⟩, hlt, hle⟩ := leftSplitMid_spec (by omega : 2 ≤ n)
  have hk_pos : 1 ≤ k := by
    cases k with
    | zero => simp at hk; omega
    | succ k' => omega
  have heven : leftSplitMid n = 2 * 2 ^ (k - 1) := by
    rw [hk]
    cases k with
    | zero => omega
    | succ k' =>
        simp only [Nat.add_sub_cancel, Nat.pow_succ]
        omega
  have hdiv : leftSplitMid n / 2 = 2 ^ (k - 1) := by omega
  rw [hdiv]
  symm
  apply leftSplitMid_unique (by omega : 2 ≤ (n + 1) / 2)
  · exact ⟨k - 1, rfl⟩
  · omega
  · omega

/-- Fuel-indexed canonical `leftSplit` binary tree reduction. -/
def leftSplitReduce {α : Type} (op : α → α → α) (zero : α) : Nat → List α → α
  | _, [] => zero
  | _, [x] => x
  | 0, x :: _ => x
  | fuel + 1, xs =>
      let mid := leftSplitMid xs.length
      op (leftSplitReduce op zero fuel (xs.take mid))
         (leftSplitReduce op zero fuel (xs.drop mid))

/-- Canonical deterministic `leftSplit` binary tree reduction over `xs`. -/
def leftSplitFold {α : Type} (op : α → α → α) (zero : α) (xs : List α) : α :=
  leftSplitReduce op zero xs.length xs

theorem leftSplitReduce_fuel_indep {α : Type} (op : α → α → α) (zero : α) :
    ∀ (f₁ f₂ : Nat) (xs : List α),
      xs.length ≤ f₁ → xs.length ≤ f₂ →
      leftSplitReduce op zero f₁ xs = leftSplitReduce op zero f₂ xs
  | f₁, f₂, [], _, _ => by cases f₁ <;> cases f₂ <;> rfl
  | f₁, f₂, [_], _, _ => by cases f₁ <;> cases f₂ <;> rfl
  | 0, _, _ :: _ :: _, h1, _ => by simp at h1
  | _, 0, _ :: _ :: _, _, h2 => by simp at h2
  | f₁ + 1, f₂ + 1, a :: b :: rest, h1, h2 => by
      simp only [leftSplitReduce]
      have hlen : 2 ≤ (a :: b :: rest).length := by simp
      have ⟨_, hmidLt, _⟩ := leftSplitMid_spec hlen
      have hmidPos := leftSplitMid_pos (a :: b :: rest).length
      have htLen : ((a :: b :: rest).take (leftSplitMid (a :: b :: rest).length)).length =
          leftSplitMid (a :: b :: rest).length := List.length_take_of_le (by omega)
      have hdLen : ((a :: b :: rest).drop (leftSplitMid (a :: b :: rest).length)).length =
          (a :: b :: rest).length - leftSplitMid (a :: b :: rest).length := List.length_drop
      rw [leftSplitReduce_fuel_indep op zero f₁ f₂ _ (by omega) (by omega),
          leftSplitReduce_fuel_indep op zero f₁ f₂ _ (by omega) (by omega)]

@[simp] theorem leftSplitFold_nil {α : Type} (op : α → α → α) (zero : α) :
    leftSplitFold op zero [] = zero := rfl

@[simp] theorem leftSplitFold_singleton {α : Type} (op : α → α → α) (zero : α) (x : α) :
    leftSplitFold op zero [x] = x := rfl

theorem leftSplitFold_pair {α : Type} (op : α → α → α) (zero : α) (x y : α) :
    leftSplitFold op zero [x, y] = op x y := rfl

theorem leftSplitFold_split {α : Type} (op : α → α → α) (zero : α) (xs : List α)
    (hlen : 2 ≤ xs.length) :
    let mid := leftSplitMid xs.length
    leftSplitFold op zero xs =
      op (leftSplitFold op zero (xs.take mid)) (leftSplitFold op zero (xs.drop mid)) := by
  cases xs with
  | nil => simp at hlen
  | cons a rest =>
      cases rest with
      | nil => simp at hlen
      | cons b rest' =>
          have ⟨_, hmidLt, _⟩ := leftSplitMid_spec hlen
          have hmidPos := leftSplitMid_pos (a :: b :: rest').length
          unfold leftSplitFold
          simp only [List.length_cons, leftSplitReduce]
          have h1 := leftSplitReduce_fuel_indep op zero (rest'.length + 1)
            ((a :: b :: rest').take (leftSplitMid (a :: b :: rest').length)).length
            ((a :: b :: rest').take (leftSplitMid (a :: b :: rest').length))
            (by rw [List.length_take_of_le (by simp at hmidLt ⊢; omega)]; simp at hmidLt ⊢; omega)
            (Nat.le_refl _)
          have h2 := leftSplitReduce_fuel_indep op zero (rest'.length + 1)
            ((a :: b :: rest').drop (leftSplitMid (a :: b :: rest').length)).length
            ((a :: b :: rest').drop (leftSplitMid (a :: b :: rest').length))
            (by rw [List.length_drop]; simp at hmidPos ⊢; omega)
            (Nat.le_refl _)
          have hlen_eq : rest'.length + 1 + 1 = (a :: b :: rest').length := rfl
          rw [hlen_eq, h1, h2]

/-- Explicit binary tree representing the canonical `leftSplit` reduction schedule. -/
inductive LeftSplitTree (α : Type) where
  | empty
  | leaf (val : α)
  | node (left right : LeftSplitTree α)
  deriving Repr, DecidableEq, Inhabited

/-- Evaluate a `LeftSplitTree` bottom-up using any binary operation `op` (no associativity required). -/
def LeftSplitTree.eval {α : Type} (op : α → α → α) (zero : α) : LeftSplitTree α → α
  | .empty => zero
  | .leaf v => v
  | .node l r => op (l.eval op zero) (r.eval op zero)

def buildLeftSplitTreeAux {α : Type} : Nat → List α → LeftSplitTree α
  | _, [] => .empty
  | _, [x] => .leaf x
  | 0, x :: _ => .leaf x
  | fuel + 1, xs =>
      let mid := leftSplitMid xs.length
      .node (buildLeftSplitTreeAux fuel (xs.take mid))
            (buildLeftSplitTreeAux fuel (xs.drop mid))

/-- Build the canonical `LeftSplitTree` for `xs`. -/
def buildLeftSplitTree {α : Type} (xs : List α) : LeftSplitTree α :=
  buildLeftSplitTreeAux xs.length xs

theorem buildLeftSplitTreeAux_eval {α : Type} (op : α → α → α) (zero : α) :
    ∀ (fuel : Nat) (xs : List α),
      (buildLeftSplitTreeAux fuel xs).eval op zero = leftSplitReduce op zero fuel xs
  | f, [] => by cases f <;> rfl
  | f, [_] => by cases f <;> rfl
  | 0, _ :: _ :: _ => rfl
  | fuel + 1, _ :: _ :: _ => by
      simp only [buildLeftSplitTreeAux, LeftSplitTree.eval, leftSplitReduce]
      rw [buildLeftSplitTreeAux_eval, buildLeftSplitTreeAux_eval]

theorem buildLeftSplitTree_eval_eq_leftSplitFold {α : Type} (op : α → α → α) (zero : α)
    (xs : List α) :
    (buildLeftSplitTree xs).eval op zero = leftSplitFold op zero xs :=
  buildLeftSplitTreeAux_eval op zero xs.length xs

/-! ### Iterative Bottom-Up `leftSplit` Reduction (Matches `ThreadShell` `TB.lsInit..TB.lsDone`) -/

/-- One bottom-up pairing pass doubling the subtree span (`stride *= 2`). -/
def pairPass {α : Type} (op : α → α → α) : List α → List α
  | [] => []
  | [x] => [x]
  | x :: y :: rest => op x y :: pairPass op rest

theorem pairPass_length {α : Type} (op : α → α → α) :
    ∀ xs : List α, (pairPass op xs).length = (xs.length + 1) / 2
  | [] => by simp [pairPass]
  | [_] => by simp [pairPass]
  | _ :: _ :: rest => by
      simp only [pairPass, List.length_cons, pairPass_length op rest]
      omega

theorem pairPass_append_even {α : Type} (op : α → α → α) :
    ∀ (xs ys : List α), xs.length % 2 = 0 →
      pairPass op (xs ++ ys) = pairPass op xs ++ pairPass op ys
  | [], ys, _ => rfl
  | [_], _, h => by simp at h
  | x :: y :: rest, ys, h => by
      have hr : rest.length % 2 = 0 := by simp at h; omega
      simp only [List.cons_append, pairPass, pairPass_append_even op rest ys hr]

theorem pairPass_take_even {α : Type} (op : α → α → α) (xs : List α) {m : Nat}
    (heven : m % 2 = 0) :
    (pairPass op xs).take (m / 2) = pairPass op (xs.take m) := by
  by_cases hle : m ≤ xs.length
  · have hsp : xs = xs.take m ++ xs.drop m := (List.take_append_drop m xs).symm
    have htm : (xs.take m).length = m := List.length_take_of_le hle
    have hpm : (pairPass op (xs.take m)).length = m / 2 := by
      rw [pairPass_length, htm]; omega
    calc (pairPass op xs).take (m / 2)
        = (pairPass op (xs.take m ++ xs.drop m)).take (m / 2) := by rw [← hsp]
      _ = (pairPass op (xs.take m) ++ pairPass op (xs.drop m)).take (m / 2) := by
            rw [pairPass_append_even op (xs.take m) (xs.drop m) (by rw [htm]; exact heven)]
      _ = pairPass op (xs.take m) := by rw [← hpm, List.take_left]
  · have htm : xs.take m = xs := List.take_of_length_le (by omega)
    rw [htm, List.take_of_length_le]
    rw [pairPass_length]; omega

theorem pairPass_drop_even {α : Type} (op : α → α → α) (xs : List α) {m : Nat}
    (heven : m % 2 = 0) :
    (pairPass op xs).drop (m / 2) = pairPass op (xs.drop m) := by
  by_cases hle : m ≤ xs.length
  · have hsp : xs = xs.take m ++ xs.drop m := (List.take_append_drop m xs).symm
    have htm : (xs.take m).length = m := List.length_take_of_le hle
    have hpm : (pairPass op (xs.take m)).length = m / 2 := by
      rw [pairPass_length, htm]; omega
    calc (pairPass op xs).drop (m / 2)
        = (pairPass op (xs.take m ++ xs.drop m)).drop (m / 2) := by rw [← hsp]
      _ = (pairPass op (xs.take m) ++ pairPass op (xs.drop m)).drop (m / 2) := by
            rw [pairPass_append_even op (xs.take m) (xs.drop m) (by rw [htm]; exact heven)]
      _ = pairPass op (xs.drop m) := by rw [← hpm, List.drop_left]
  · have hdm : xs.drop m = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdm, pairPass, List.drop_eq_nil_of_le]
    rw [pairPass_length]; omega

def bottomUpAux {α : Type} (op : α → α → α) (zero : α) : Nat → List α → α
  | _, [] => zero
  | _, [x] => x
  | 0, x :: _ => x
  | fuel + 1, xs => bottomUpAux op zero fuel (pairPass op xs)

/-- Iterative bottom-up `leftSplit` reduction (exact match for `TB.lsInit..TB.lsDone`). -/
def bottomUpLeftSplit {α : Type} (op : α → α → α) (zero : α) (xs : List α) : α :=
  bottomUpAux op zero xs.length xs

theorem bottomUpAux_fuel_indep {α : Type} (op : α → α → α) (zero : α) :
    ∀ (f₁ f₂ : Nat) (xs : List α),
      xs.length ≤ f₁ → xs.length ≤ f₂ →
      bottomUpAux op zero f₁ xs = bottomUpAux op zero f₂ xs
  | f₁, f₂, [], _, _ => by cases f₁ <;> cases f₂ <;> rfl
  | f₁, f₂, [_], _, _ => by cases f₁ <;> cases f₂ <;> rfl
  | 0, _, _ :: _ :: _, h1, _ => by simp at h1
  | _, 0, _ :: _ :: _, _, h2 => by simp at h2
  | f₁ + 1, f₂ + 1, a :: b :: rest, h1, h2 => by
      simp only [bottomUpAux]
      have hp : (pairPass op (a :: b :: rest)).length = (rest.length + 3) / 2 := by
        rw [pairPass_length]; simp
      simp only [List.length_cons] at h1 h2
      exact bottomUpAux_fuel_indep op zero f₁ f₂ _ (by omega) (by omega)

theorem bottomUpLeftSplit_split {α : Type} (op : α → α → α) (zero : α) :
    ∀ (n : Nat) (xs : List α), xs.length = n → 2 ≤ n →
      let mid := leftSplitMid n
      bottomUpLeftSplit op zero xs =
        op (bottomUpLeftSplit op zero (xs.take mid)) (bottomUpLeftSplit op zero (xs.drop mid)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro xs hlen hn
    by_cases h2 : n = 2
    · subst h2
      cases xs with
      | nil => simp at hlen
      | cons a rest =>
        cases rest with
        | nil => simp at hlen
        | cons b rest' =>
          cases rest' with
          | nil => rfl
          | cons _ _ => simp at hlen
    · have hge3 : 3 ≤ n := by omega
      have ⟨⟨k, hk⟩, hmidLt, _⟩ := leftSplitMid_spec hn
      have hk_pos : 1 ≤ k := by
        cases k with
        | zero => simp at hk; omega
        | succ _ => omega
      have heven : leftSplitMid n % 2 = 0 := by
        rw [hk, show k = (k - 1) + 1 by omega, Nat.pow_succ]; omega
      have hpLen : (pairPass op xs).length = (n + 1) / 2 := by
        rw [pairPass_length, hlen]
      have hmidHalf : leftSplitMid ((n + 1) / 2) = leftSplitMid n / 2 := leftSplitMid_half hge3
      have hstep : bottomUpLeftSplit op zero xs = bottomUpLeftSplit op zero (pairPass op xs) := by
        unfold bottomUpLeftSplit
        cases hxs : xs with
        | nil => subst hxs; simp at hlen; omega
        | cons a rest =>
          cases rest with
          | nil => subst hxs; simp at hlen; omega
          | cons b rest' =>
            simp only [List.length_cons, bottomUpAux]
            exact bottomUpAux_fuel_indep op zero (rest'.length + 1)
              (pairPass op (a :: b :: rest')).length _
              (by rw [pairPass_length]; simp; omega) (Nat.le_refl _)
      have hih := ih ((n + 1) / 2) (by omega) (pairPass op xs) hpLen (by omega)
      dsimp only at hih ⊢
      rw [hstep, hih, hmidHalf, pairPass_take_even op xs heven, pairPass_drop_even op xs heven]
      have htakeStep : bottomUpLeftSplit op zero (xs.take (leftSplitMid n)) =
          bottomUpLeftSplit op zero (pairPass op (xs.take (leftSplitMid n))) := by
        have htLen : (xs.take (leftSplitMid n)).length = leftSplitMid n :=
          List.length_take_of_le (by omega)
        unfold bottomUpLeftSplit
        cases htx : xs.take (leftSplitMid n) with
        | nil => rw [htx] at htLen; simp at htLen; omega
        | cons a rest =>
          cases rest with
          | nil => rw [htx] at htLen; simp at htLen; omega
          | cons b rest' =>
            simp only [List.length_cons, bottomUpAux]
            exact bottomUpAux_fuel_indep op zero (rest'.length + 1)
              (pairPass op (a :: b :: rest')).length _
              (by rw [pairPass_length]; simp; omega) (Nat.le_refl _)
      rw [← htakeStep]
      congr 1
      have hdLen : (xs.drop (leftSplitMid n)).length = n - leftSplitMid n := by
        rw [List.length_drop, hlen]
      cases hdx : xs.drop (leftSplitMid n) with
      | nil => rw [hdx] at hdLen; simp at hdLen; omega
      | cons a rest =>
        cases rest with
        | nil => rfl
        | cons b rest' =>
          unfold bottomUpLeftSplit
          simp only [List.length_cons, bottomUpAux]
          exact (bottomUpAux_fuel_indep op zero (rest'.length + 1)
            (pairPass op (a :: b :: rest')).length _
            (by rw [pairPass_length]; simp; omega) (Nat.le_refl _)).symm

/-- **Exact Equivalence Theorem (`bottomUpLeftSplit_eq_leftSplitFold`)**:
for EVERY `xs : List α` and ANY binary operation `op` (no associativity or commutativity
required!), iterative power-of-two doubling (`TB.lsInit..TB.lsDone`) equals `leftSplitFold`. -/
theorem bottomUpLeftSplit_eq_leftSplitFold {α : Type} (op : α → α → α) (zero : α) :
    ∀ xs : List α, bottomUpLeftSplit op zero xs = leftSplitFold op zero xs := by
  intro xs
  have haux : ∀ n (ys : List α), ys.length = n →
      bottomUpLeftSplit op zero ys = leftSplitFold op zero ys := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro ys hlen
      cases ys with
      | nil => rfl
      | cons a rest =>
        cases rest with
        | nil => rfl
        | cons b rest' =>
          have hge2 : 2 ≤ n := by simp at hlen; omega
          have ⟨_, hmidLt, _⟩ := leftSplitMid_spec hge2
          have hmidPos := leftSplitMid_pos n
          have htLen : ((a :: b :: rest').take (leftSplitMid n)).length = leftSplitMid n :=
            List.length_take_of_le (by omega)
          have hdLen : ((a :: b :: rest').drop (leftSplitMid n)).length = n - leftSplitMid n := by
            rw [List.length_drop, hlen]
          rw [bottomUpLeftSplit_split op zero n (a :: b :: rest') hlen hge2]
          rw [leftSplitFold_split op zero (a :: b :: rest') (by omega)]
          rw [hlen]
          rw [ih (leftSplitMid n) hmidLt _ htLen,
              ih (n - leftSplitMid n) (by omega) _ hdLen]
  exact haux xs.length xs rfl

/-! ### Chunked `K_TILE = 16, C = 256` `leftSplit` Reduction & Parallel Fork-Join Theorem -/

/-- Partition a list into contiguous chunks of at most `sz` elements (last chunk may be shorter). -/
def chunkBySize {α : Type} (sz : Nat) : Nat → List α → List (List α)
  | _, [] => []
  | 0, xs => [xs]
  | fuel + 1, xs =>
      if xs.length ≤ sz then [xs]
      else xs.take sz :: chunkBySize sz fuel (xs.drop sz)

/-- Canonical `K_TILE = 16, C = 256` chunked `leftSplit` reduction: groups elements into
aligned chunks of `chunkSize = 256`, reduces each chunk via `leftSplitFold`, and reduces
the chunk partials via `leftSplitFold` (matching `IxNN` & `B2M16`). -/
def leftSplitChunked {α : Type} (op : α → α → α) (zero : α) (xs : List α) : α :=
  let chunks := chunkBySize chunkSize xs.length xs
  leftSplitFold op zero (chunks.map (leftSplitFold op zero))

/-- Evaluate an aligned chunk range `[lo, hi)` of `chunks` via `leftSplitFold` (what worker `tid`
computes over its disjoint slice of canonical `C = 256` chunk subtrees). -/
def leftSplitChunkRange {α : Type} (op : α → α → α) (zero : α)
    (chunks : List (List α)) (lo hi : Nat) : α :=
  leftSplitFold op zero (((chunks.drop lo).take (hi - lo)).map (leftSplitFold op zero))

/-- **Canonical `leftSplit` Tree Fork-Join Theorem (`leftSplit_forkJoin_eq_seq`)**:
given ANY `n`-thread `ParSystem` (`n ≥ 1`), ANY (even **non-associative, non-commutative**!)
binary operation `op`, ANY completing parallel interleaving schedule `sched`, and per-worker
isolated runs matching the canonical `leftSplit` subtree partition `subtrees i`, merging the
workers' outputs with `bottomUpLeftSplit` (as `ThreadShell` `TB.lsInit..TB.lsDone` does) yields
the **EXACT bit-identical** result of sequential `leftSplitFold` — regardless of `nThreads`
or OS thread scheduling! -/
theorem leftSplit_forkJoin_eq_seq {n : Nat} {ro : Nat → Prop} {σ α : Type}
    (sys : ParSystem n ro σ) (op : α → α → α) (zero : α)
    {initMem : Mem} {steps : Fin n → Nat}
    (hterm : sys.TerminatesIn initMem steps)
    {sched : Schedule n} (hcomp : ParSystem.Completes steps sched)
    (extract : Fin n → σ → Mem → α)
    (hExtLocal : ∀ i s m₁ m₂,
      MemAgreeOn (fun a => (sys.regions i).contains a ∨ ro a) m₁ m₂ →
      extract i s m₁ = extract i s m₂)
    (subtrees : Fin n → α)
    (hSeqSound : ∀ i : Fin n,
      let p := sys.isolatedRun initMem i (steps i)
      extract i p.1 p.2 = subtrees i) :
    let final := sys.runSchedule (sys.initState initMem) sched
    bottomUpLeftSplit op zero (List.ofFn fun i : Fin n => extract i (final.locals i) final.mem) =
      leftSplitFold op zero (List.ofFn subtrees) := by
  have h1 := sys.forkJoin_lift_soundness hterm hcomp extract hExtLocal
    (fun f => bottomUpLeftSplit op zero (List.ofFn f))
    subtrees hSeqSound
  dsimp only at h1 ⊢
  rw [h1, bottomUpLeftSplit_eq_leftSplitFold]

/-- **Split-K Aligned Subtree Invariance (`leftSplit_aligned_split_eq`)**:
splitting a canonical `leftSplit` evaluation at `mid = leftSplitMid chunks.length` into two
independent worker halves equals sequential `leftSplitChunked` evaluation (works for ANY
non-associative FP32 `op`!). -/
theorem leftSplit_aligned_split_eq {α : Type} (op : α → α → α) (zero : α)
    (xs : List α) (hlen : 2 ≤ (chunkBySize chunkSize xs.length xs).length) :
    let chunks := chunkBySize chunkSize xs.length xs
    let mid := leftSplitMid chunks.length
    op (leftSplitChunkRange op zero chunks 0 mid)
       (leftSplitChunkRange op zero chunks mid chunks.length) =
      leftSplitChunked op zero xs := by
  dsimp only [leftSplitChunked, leftSplitChunkRange]
  rw [leftSplitFold_split op zero ((chunkBySize chunkSize xs.length xs).map (leftSplitFold op zero))
    (by rw [List.length_map]; exact hlen)]
  rw [List.length_map, ← List.map_take, ← List.map_drop]
  simp only [Nat.sub_zero, List.drop_zero]
  congr 1
  congr 2
  rw [List.take_of_length_le (by rw [List.length_drop]; omega)]

/-! ### Exact Integer Quire Superaccumulators (`QuireI32` for `INT8`, `QuireI64` for `FP8 E4M3FN`) -/

private theorem int_mul_bound {M a b : Int}
    (ha : -M ≤ a ∧ a ≤ M) (hb : -M ≤ b ∧ b ≤ M) :
    -(M * M) ≤ a * b ∧ a * b ≤ M * M := by
  have h0a : 0 ≤ M - a := by omega
  have h0b : 0 ≤ M - b := by omega
  have hpa : 0 ≤ M + a := by omega
  have hpb : 0 ≤ M + b := by omega
  have h1 : 0 ≤ (M - a) * (M - b) := Int.mul_nonneg h0a h0b
  have h2 : 0 ≤ (M + a) * (M + b) := Int.mul_nonneg hpa hpb
  have h3 : 0 ≤ (M - a) * (M + b) := Int.mul_nonneg h0a hpb
  have h4 : 0 ≤ (M + a) * (M - b) := Int.mul_nonneg hpa h0b
  have e1 : (M - a) * (M - b) + (M + a) * (M + b) = 2 * (M * M) + 2 * (a * b) := by
    simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]; omega
  have e2 : (M - a) * (M + b) + (M + a) * (M - b) = 2 * (M * M) - 2 * (a * b) := by
    simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]; omega
  omega

/-- Exact signed integer quire superaccumulator for `INT8` dot products (`Int32` target range). -/
structure QuireI32 where
  acc : Int
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Exact signed integer quire superaccumulator for `FP8 E4M3FN` dot products (`Int64` target range). -/
structure QuireI64 where
  acc : Int
  deriving BEq, DecidableEq, Repr, Inhabited

namespace QuireI32

def zero : QuireI32 := ⟨0⟩
def add (a b : QuireI32) : QuireI32 := ⟨a.acc + b.acc⟩
def ofInt8Prod (a b : Int) : QuireI32 := ⟨a * b⟩
def inRange (q : QuireI32) : Bool := decide (-(2 ^ 31 : Int) ≤ q.acc ∧ q.acc < (2 ^ 31 : Int))
def toInt64Wrap (q : QuireI32) : UInt64 := UInt64.ofInt q.acc

theorem add_assoc (a b c : QuireI32) : add (add a b) c = add a (add b c) := by
  cases a; cases b; cases c; simp [add, Int.add_assoc]

theorem add_comm (a b : QuireI32) : add a b = add b a := by
  cases a; cases b; simp [add, Int.add_comm]

theorem zero_add (a : QuireI32) : add zero a = a := by
  cases a; simp [add, zero]

theorem add_zero (a : QuireI32) : add a zero = a := by
  cases a; simp [add, zero]

theorem int8_prod_bound {a b : Int}
    (ha : -128 ≤ a ∧ a ≤ 127) (hb : -128 ≤ b ∧ b ≤ 127) :
    -16384 ≤ a * b ∧ a * b ≤ 16384 := by
  have h := int_mul_bound (M := 128) ⟨ha.1, by omega⟩ ⟨hb.1, by omega⟩
  change -(16384 : Int) ≤ a * b ∧ a * b ≤ 16384 at h
  exact h

theorem int8_dot_fits_i32 {k : Nat} (hk : k ≤ 131071)
    (terms : List (Int × Int)) (hlen : terms.length = k)
    (hbounds : ∀ p ∈ terms, (-128 ≤ p.1 ∧ p.1 ≤ 127) ∧ (-128 ≤ p.2 ∧ p.2 ≤ 127)) :
    (terms.foldl (fun q p => add q (ofInt8Prod p.1 p.2)) zero).inRange = true := by
  have hsum : ∀ (ts : List (Int × Int)) (init : Int),
      (∀ p ∈ ts, (-128 ≤ p.1 ∧ p.1 ≤ 127) ∧ (-128 ≤ p.2 ∧ p.2 ≤ 127)) →
      init - 16384 * ts.length ≤ (ts.foldl (fun q p => add q (ofInt8Prod p.1 p.2)) ⟨init⟩).acc ∧
      (ts.foldl (fun q p => add q (ofInt8Prod p.1 p.2)) ⟨init⟩).acc ≤ init + 16384 * ts.length := by
    intro ts
    induction ts with
    | nil => intro init _; simp
    | cons p rest ih =>
        intro init hb
        have hp := int8_prod_bound (hb p List.mem_cons_self).1 (hb p List.mem_cons_self).2
        have hrest := ih (init + p.1 * p.2) (fun q hq => hb q (List.mem_cons_of_mem _ hq))
        simp only [List.foldl_cons, add, ofInt8Prod, List.length_cons] at hrest ⊢
        omega
  have hs := hsum terms 0 hbounds
  rw [hlen] at hs
  unfold inRange zero
  simp only [decide_eq_true_eq]
  omega

theorem leftSplitReduce_eq_foldl : ∀ (fuel : Nat) (xs : List QuireI32),
    xs.length ≤ fuel →
    leftSplitReduce add zero fuel xs = xs.foldl add zero
  | f, [], _ => by cases f <;> rfl
  | f, [x], _ => by cases f <;> simp [leftSplitReduce, zero_add]
  | 0, _ :: _ :: _, h => by simp at h
  | fuel + 1, a :: b :: rest, h => by
      have hlen : 2 ≤ (a :: b :: rest).length := by simp
      have ⟨_, hmidLt, _⟩ := leftSplitMid_spec hlen
      have hmidPos := leftSplitMid_pos (a :: b :: rest).length
      have hshift : ∀ (ys : List QuireI32) (init : QuireI32),
          ys.foldl add init = add init (ys.foldl add zero) := by
        intro ys
        induction ys with
        | nil => intro init; exact (add_zero init).symm
        | cons y ys' ih =>
            intro init
            simp only [List.foldl_cons, zero_add]
            rw [ih (add init y), ih y, add_assoc]
      simp only [leftSplitReduce]
      rw [leftSplitReduce_eq_foldl fuel _ (by rw [List.length_take_of_le (by omega)]; omega),
          leftSplitReduce_eq_foldl fuel _ (by rw [List.length_drop]; omega)]
      let xs := a :: b :: rest
      let m := leftSplitMid xs.length
      calc add ((xs.take m).foldl add zero) ((xs.drop m).foldl add zero)
          = (xs.drop m).foldl add ((xs.take m).foldl add zero) := (hshift _ _).symm
        _ = (xs.take m ++ xs.drop m).foldl add zero := (List.foldl_append).symm
        _ = xs.foldl add zero := by rw [List.take_append_drop]

theorem leftSplitFold_eq_foldl (xs : List QuireI32) :
    leftSplitFold add zero xs = xs.foldl add zero :=
  leftSplitReduce_eq_foldl xs.length xs (Nat.le_refl _)

theorem foldl_perm_eq {xs ys : List QuireI32} (hp : xs.Perm ys) (init : QuireI32) :
    xs.foldl add init = ys.foldl add init := by
  induction hp generalizing init with
  | nil => rfl
  | cons x _ ih => simp only [List.foldl_cons]; exact ih (add init x)
  | swap x y _ =>
      simp only [List.foldl_cons]
      rw [add_assoc, add_comm y x, ← add_assoc]
  | trans _ _ ih1 ih2 => exact (ih1 init).trans (ih2 init)

end QuireI32

namespace QuireI64

def zero : QuireI64 := ⟨0⟩
def add (a b : QuireI64) : QuireI64 := ⟨a.acc + b.acc⟩
/-- Exact integer product of two `FP8 E4M3FN` values scaled by `2^9` (`|scaled| ≤ 229376`). -/
def ofFp8ScaledProd (a b : Int) : QuireI64 := ⟨a * b⟩
def inRange (q : QuireI64) : Bool := decide (-(2 ^ 63 : Int) ≤ q.acc ∧ q.acc < (2 ^ 63 : Int))
def toInt64Wrap (q : QuireI64) : UInt64 := UInt64.ofInt q.acc

theorem add_assoc (a b c : QuireI64) : add (add a b) c = add a (add b c) := by
  cases a; cases b; cases c; simp [add, Int.add_assoc]

theorem add_comm (a b : QuireI64) : add a b = add b a := by
  cases a; cases b; simp [add, Int.add_comm]

theorem zero_add (a : QuireI64) : add zero a = a := by
  cases a; simp [add, zero]

theorem add_zero (a : QuireI64) : add a zero = a := by
  cases a; simp [add, zero]

/-- Maximum magnitude of a `2^9`-scaled `FP8 E4M3FN` value (`448 * 512 = 229376`). -/
def fp8MaxScaled : Int := 229376

theorem fp8_prod_bound {a b : Int}
    (ha : -fp8MaxScaled ≤ a ∧ a ≤ fp8MaxScaled)
    (hb : -fp8MaxScaled ≤ b ∧ b ≤ fp8MaxScaled) :
    -52613349376 ≤ a * b ∧ a * b ≤ 52613349376 := by
  have h := int_mul_bound (M := 229376) ha hb
  change -(52613349376 : Int) ≤ a * b ∧ a * b ≤ 52613349376 at h
  exact h

theorem fp8_dot_fits_i64 {k : Nat} (hk : k ≤ 175304785)
    (terms : List (Int × Int)) (hlen : terms.length = k)
    (hbounds : ∀ p ∈ terms,
      (-fp8MaxScaled ≤ p.1 ∧ p.1 ≤ fp8MaxScaled) ∧
      (-fp8MaxScaled ≤ p.2 ∧ p.2 ≤ fp8MaxScaled)) :
    (terms.foldl (fun q p => add q (ofFp8ScaledProd p.1 p.2)) zero).inRange = true := by
  have hsum : ∀ (ts : List (Int × Int)) (init : Int),
      (∀ p ∈ ts, (-fp8MaxScaled ≤ p.1 ∧ p.1 ≤ fp8MaxScaled) ∧
                 (-fp8MaxScaled ≤ p.2 ∧ p.2 ≤ fp8MaxScaled)) →
      init - 52613349376 * ts.length ≤ (ts.foldl (fun q p => add q (ofFp8ScaledProd p.1 p.2)) ⟨init⟩).acc ∧
      (ts.foldl (fun q p => add q (ofFp8ScaledProd p.1 p.2)) ⟨init⟩).acc ≤ init + 52613349376 * ts.length := by
    intro ts
    induction ts with
    | nil => intro init _; simp
    | cons p rest ih =>
        intro init hb
        have hp := fp8_prod_bound (hb p List.mem_cons_self).1 (hb p List.mem_cons_self).2
        have hrest := ih (init + p.1 * p.2) (fun q hq => hb q (List.mem_cons_of_mem _ hq))
        simp only [List.foldl_cons, add, ofFp8ScaledProd, List.length_cons] at hrest ⊢
        omega
  have hs := hsum terms 0 hbounds
  rw [hlen] at hs
  unfold inRange zero
  simp only [decide_eq_true_eq]
  omega

theorem leftSplitReduce_eq_foldl : ∀ (fuel : Nat) (xs : List QuireI64),
    xs.length ≤ fuel →
    leftSplitReduce add zero fuel xs = xs.foldl add zero
  | f, [], _ => by cases f <;> rfl
  | f, [x], _ => by cases f <;> simp [leftSplitReduce, zero_add]
  | 0, _ :: _ :: _, h => by simp at h
  | fuel + 1, a :: b :: rest, h => by
      have hlen : 2 ≤ (a :: b :: rest).length := by simp
      have ⟨_, hmidLt, _⟩ := leftSplitMid_spec hlen
      have hmidPos := leftSplitMid_pos (a :: b :: rest).length
      have hshift : ∀ (ys : List QuireI64) (init : QuireI64),
          ys.foldl add init = add init (ys.foldl add zero) := by
        intro ys
        induction ys with
        | nil => intro init; exact (add_zero init).symm
        | cons y ys' ih =>
            intro init
            simp only [List.foldl_cons, zero_add]
            rw [ih (add init y), ih y, add_assoc]
      simp only [leftSplitReduce]
      rw [leftSplitReduce_eq_foldl fuel _ (by rw [List.length_take_of_le (by omega)]; omega),
          leftSplitReduce_eq_foldl fuel _ (by rw [List.length_drop]; omega)]
      let xs := a :: b :: rest
      let m := leftSplitMid xs.length
      calc add ((xs.take m).foldl add zero) ((xs.drop m).foldl add zero)
          = (xs.drop m).foldl add ((xs.take m).foldl add zero) := (hshift _ _).symm
        _ = (xs.take m ++ xs.drop m).foldl add zero := (List.foldl_append).symm
        _ = xs.foldl add zero := by rw [List.take_append_drop]

theorem leftSplitFold_eq_foldl (xs : List QuireI64) :
    leftSplitFold add zero xs = xs.foldl add zero :=
  leftSplitReduce_eq_foldl xs.length xs (Nat.le_refl _)

theorem foldl_perm_eq {xs ys : List QuireI64} (hp : xs.Perm ys) (init : QuireI64) :
    xs.foldl add init = ys.foldl add init := by
  induction hp generalizing init with
  | nil => rfl
  | cons x _ ih => simp only [List.foldl_cons]; exact ih (add init x)
  | swap x y _ =>
      simp only [List.foldl_cons]
      rw [add_assoc, add_comm y x, ← add_assoc]
  | trans _ _ ih1 ih2 => exact (ih1 init).trans (ih2 init)

end QuireI64

/-- **Exact `QuireI32` Fork-Join = Sequential Canonical Evaluation (`quireI32_forkJoin_eq_seq`)**:
under ANY completing OS thread interleaving `sched`, parallel reduction over `QuireI32` partials
equals sequential `foldl` (and `leftSplitFold`) in `ℤ`. -/
theorem quireI32_forkJoin_eq_seq {n : Nat} {ro : Nat → Prop} {σ : Type}
    (sys : ParSystem n ro σ) {initMem : Mem} {steps : Fin n → Nat}
    (hterm : sys.TerminatesIn initMem steps)
    {sched : Schedule n} (hcomp : ParSystem.Completes steps sched)
    (extract : Fin n → σ → Mem → QuireI32)
    (hExtLocal : ∀ i s m₁ m₂,
      MemAgreeOn (fun a => (sys.regions i).contains a ∨ ro a) m₁ m₂ →
      extract i s m₁ = extract i s m₂)
    (spec : Fin n → QuireI32)
    (hSeqSound : ∀ i : Fin n,
      let p := sys.isolatedRun initMem i (steps i)
      extract i p.1 p.2 = spec i) :
    let final := sys.runSchedule (sys.initState initMem) sched
    bottomUpLeftSplit QuireI32.add QuireI32.zero
        (List.ofFn fun i : Fin n => extract i (final.locals i) final.mem) =
      (List.ofFn spec).foldl QuireI32.add QuireI32.zero := by
  have h := leftSplit_forkJoin_eq_seq sys QuireI32.add QuireI32.zero hterm hcomp extract
    hExtLocal spec hSeqSound
  dsimp only at h ⊢
  rw [h, QuireI32.leftSplitFold_eq_foldl]

/-- **Exact `QuireI64` Fork-Join = Sequential Canonical Evaluation (`quireI64_forkJoin_eq_seq`)**:
under ANY completing OS thread interleaving `sched`, parallel reduction over `QuireI64` partials
equals sequential `foldl` (and `leftSplitFold`) in `ℤ`. -/
theorem quireI64_forkJoin_eq_seq {n : Nat} {ro : Nat → Prop} {σ : Type}
    (sys : ParSystem n ro σ) {initMem : Mem} {steps : Fin n → Nat}
    (hterm : sys.TerminatesIn initMem steps)
    {sched : Schedule n} (hcomp : ParSystem.Completes steps sched)
    (extract : Fin n → σ → Mem → QuireI64)
    (hExtLocal : ∀ i s m₁ m₂,
      MemAgreeOn (fun a => (sys.regions i).contains a ∨ ro a) m₁ m₂ →
      extract i s m₁ = extract i s m₂)
    (spec : Fin n → QuireI64)
    (hSeqSound : ∀ i : Fin n,
      let p := sys.isolatedRun initMem i (steps i)
      extract i p.1 p.2 = spec i) :
    let final := sys.runSchedule (sys.initState initMem) sched
    bottomUpLeftSplit QuireI64.add QuireI64.zero
        (List.ofFn fun i : Fin n => extract i (final.locals i) final.mem) =
      (List.ofFn spec).foldl QuireI64.add QuireI64.zero := by
  have h := leftSplit_forkJoin_eq_seq sys QuireI64.add QuireI64.zero hterm hcomp extract
    hExtLocal spec hSeqSound
  dsimp only at h ⊢
  rw [h, QuireI64.leftSplitFold_eq_foldl]

end IxCC.Sys.Thread
