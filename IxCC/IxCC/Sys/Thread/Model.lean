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

end IxCC.Sys.Thread
