import IxCC.Sys.Thread.Model

/-!
# Minimal FIFO Store-Buffer x86-TSO Lift (`IxCC.X86.Spec.TsoReadOnly`)

Self-contained, kernel-pure x86-TSO store-buffer model (minimal FIFO
`Ex86IsTso` pattern — no full `Virt`/`Delivery`/`Interleave` machinery)
proving that for `ThreadShell`-style programs with:
- immutable `PF_R` shared read-only memory (`ro`), and
- pairwise disjoint per-worker writable arenas (`regions i`),

**every arbitrary TSO interleaving of per-core instruction steps and FIFO
store-buffer flushes refines sequentially consistent (SC) execution** in
`IxCC.Sys.Thread.ParSystem`!

### Main Theorems
1. `applyWrites_eq_lookupLatest`: store-buffer forwarding agrees exactly with
   applying the FIFO write list oldest-to-newest.
2. `bufsOwned_preserved`: every `coreStep` and `flush` preserves the invariant
   that every buffered write of core `i` lies inside `regions i`.
3. `tso_ro_unchanged`: immutable `PF_R` shared reads are never mutated by any
   TSO execution trace.
4. `drain_flush`: draining the head of core `i`'s FIFO buffer is a **stuttering
   step** (`drain (flush i st) = drain st`) because distinct buffers own
   disjoint addresses.
5. `drain_coreStep`: a TSO step of core `i` reading through its local FIFO
   store buffer matches the exact SC step `ParSystem.stepThread (drain st) i`.
6. `tso_readOnly_sc` & `tso_readOnly_eq_seq`: ANY finite TSO trace with drained
   final buffers yields the EXACT same global memory and local states as
   sequential execution `forkJoin_eq_seq`.
7. `tso_readOnly_lift_soundness`: lifts any per-thread sequential compiler
   soundness theorem directly to multi-core x86-TSO hardware executions!
-/

set_option autoImplicit false

namespace IxCC.X86.Spec.TsoReadOnly

open IxCC.Sys.Thread

/-- Update a single byte in flat memory. -/
def writeByte (m : Mem) (a : Nat) (v : UInt8) : Mem :=
  fun x => if x == a then v else m x

/-- Apply a FIFO list of `(address, byte)` writes from oldest (head) to newest (tail). -/
def applyWrites (m : Mem) : List (Nat × UInt8) → Mem
  | [] => m
  | (a, v) :: ws => applyWrites (writeByte m a v) ws

/-- Store-buffer forwarding lookup: newest buffered write (closest to tail) wins. -/
def lookupLatest : List (Nat × UInt8) → Nat → Option UInt8
  | [], _ => none
  | (x, v) :: ws, a =>
      match lookupLatest ws a with
      | some w => some w
      | none => if a == x then some v else none

@[simp] theorem applyWrites_nil (m : Mem) : applyWrites m [] = m := rfl

theorem applyWrites_append (m : Mem) (ws₁ ws₂ : List (Nat × UInt8)) :
    applyWrites m (ws₁ ++ ws₂) = applyWrites (applyWrites m ws₁) ws₂ := by
  induction ws₁ generalizing m with
  | nil => rfl
  | cons w ws₁ ih =>
      rcases w with ⟨a, v⟩
      exact ih (writeByte m a v)

/-- Store-buffer forwarding equals applying the FIFO write list oldest-to-newest. -/
theorem applyWrites_eq_lookupLatest (m : Mem) (ws : List (Nat × UInt8)) (a : Nat) :
    applyWrites m ws a = (lookupLatest ws a).getD (m a) := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih =>
      rcases w with ⟨x, v⟩
      simp only [applyWrites, lookupLatest, ih]
      cases lookupLatest ws a with
      | some w' => rfl
      | none =>
          simp only [Option.getD_none, writeByte]
          by_cases hax : (a == x) = true <;> simp [hax]

/-- A write list whose addresses all lie inside region `r`. -/
def WritesIn (r : Region) (ws : List (Nat × UInt8)) : Prop :=
  ∀ p ∈ ws, r.contains p.1

theorem WritesIn.nil (r : Region) : WritesIn r [] := by
  intro p hp
  cases hp

theorem WritesIn.append {r : Region} {ws₁ ws₂ : List (Nat × UInt8)}
    (h₁ : WritesIn r ws₁) (h₂ : WritesIn r ws₂) : WritesIn r (ws₁ ++ ws₂) := by
  intro p hp
  rcases List.mem_append.mp hp with hp₁ | hp₂
  · exact h₁ p hp₁
  · exact h₂ p hp₂

theorem applyWrites_outside {r : Region} {ws : List (Nat × UInt8)}
    (hw : WritesIn r ws) (m : Mem) {a : Nat} (ha : ¬ r.contains a) :
    applyWrites m ws a = m a := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih =>
      rcases w with ⟨x, v⟩
      have hx : r.contains x := hw (x, v) List.mem_cons_self
      have hne : (a == x) = false := beq_false_of_ne (fun he => ha (he ▸ hx))
      have hrest : WritesIn r ws := fun p hp => hw p (List.mem_cons_of_mem _ hp)
      rw [applyWrites, ih hrest (writeByte m x v)]
      simp [writeByte, hne]

/-- Writes to disjoint regions commute identically at every address. -/
theorem applyWrites_comm {r₁ r₂ : Region} {ws₁ ws₂ : List (Nat × UInt8)}
    (hd : r₁.disjoint r₂) (h₁ : WritesIn r₁ ws₁) (h₂ : WritesIn r₂ ws₂) (m : Mem) :
    applyWrites (applyWrites m ws₁) ws₂ = applyWrites (applyWrites m ws₂) ws₁ := by
  funext a
  by_cases ha₁ : r₁.contains a
  · have ha₂ : ¬ r₂.contains a := fun h => hd a ⟨ha₁, h⟩
    rw [applyWrites_outside h₂ (applyWrites m ws₁) ha₂]
    have hstep : ∀ (ws : List (Nat × UInt8)) (m1 m2 : Mem),
        WritesIn r₁ ws → m1 a = m2 a → applyWrites m1 ws a = applyWrites m2 ws a := by
      intro ws
      induction ws with
      | nil => intro m1 m2 _ heq; exact heq
      | cons w ws ih =>
          intro m1 m2 hws heq
          rcases w with ⟨x, v⟩
          have hrest : WritesIn r₁ ws := fun p hp => hws p (List.mem_cons_of_mem _ hp)
          exact ih (writeByte m1 x v) (writeByte m2 x v) hrest (by simp [writeByte, heq])
    exact hstep ws₁ m (applyWrites m ws₂) h₁ (applyWrites_outside h₂ m ha₂).symm
  · have ha_eq₁ := applyWrites_outside h₁ (applyWrites m ws₂) ha₁
    rw [ha_eq₁]
    by_cases ha₂ : r₂.contains a
    · have hstep : ∀ (ws : List (Nat × UInt8)) (m1 m2 : Mem),
          WritesIn r₂ ws → m1 a = m2 a → applyWrites m1 ws a = applyWrites m2 ws a := by
        intro ws
        induction ws with
        | nil => intro m1 m2 _ heq; exact heq
        | cons w ws ih =>
            intro m1 m2 hws heq
            rcases w with ⟨x, v⟩
            have hrest : WritesIn r₂ ws := fun p hp => hws p (List.mem_cons_of_mem _ hp)
            exact ih (writeByte m1 x v) (writeByte m2 x v) hrest (by simp [writeByte, heq])
      exact hstep ws₂ (applyWrites m ws₁) m h₂ (applyWrites_outside h₁ m ha₁)
    · rw [applyWrites_outside h₂ (applyWrites m ws₁) ha₂, applyWrites_outside h₁ m ha₁,
        applyWrites_outside h₂ m ha₂]

/-- Applying a list of write buffers indexed by a list of core IDs. -/
def applyBufs {n : Nat} (m : Mem) (buf : Fin n → List (Nat × UInt8)) : List (Fin n) → Mem
  | [] => m
  | i :: is => applyBufs (applyWrites m (buf i)) buf is

theorem applyBufs_outside {n : Nat} {regions : Fin n → Region}
    {buf : Fin n → List (Nat × UInt8)} (hown : ∀ i, WritesIn (regions i) (buf i))
    (m : Mem) (is : List (Fin n)) {a : Nat}
    (ha : ∀ i ∈ is, ¬ (regions i).contains a) :
    applyBufs m buf is a = m a := by
  induction is generalizing m with
  | nil => rfl
  | cons i is ih =>
      simp only [applyBufs]
      rw [ih (applyWrites m (buf i)) (fun j hj => ha j (List.mem_cons_of_mem _ hj))]
      exact applyWrites_outside (hown i) m (ha i List.mem_cons_self)

theorem applyBufs_comm_writes {n : Nat} {regions : Fin n → Region}
    (hdisj : ∀ i j : Fin n, i ≠ j → (regions i).disjoint (regions j))
    {buf : Fin n → List (Nat × UInt8)} (hown : ∀ i, WritesIn (regions i) (buf i))
    {k : Fin n} {ws : List (Nat × UInt8)} (hws : WritesIn (regions k) ws)
    (is : List (Fin n)) (hnot : k ∉ is) (m : Mem) :
    applyBufs (applyWrites m ws) buf is = applyWrites (applyBufs m buf is) ws := by
  induction is generalizing m with
  | nil => rfl
  | cons j is ih =>
      have hkj : k ≠ j := fun he => hnot (he ▸ List.mem_cons_self)
      have hnot' : k ∉ is := fun hm => hnot (List.mem_cons_of_mem _ hm)
      simp only [applyBufs]
      rw [applyWrites_comm (hdisj k j hkj) hws (hown j) m]
      exact ih hnot' (applyWrites m (buf j))

private theorem applyBufs_congr_not_mem {n : Nat}
    {b₁ b₂ : Fin n → List (Nat × UInt8)} {k : Fin n}
    (h : ∀ j, j ≠ k → b₁ j = b₂ j) :
    ∀ (is : List (Fin n)) (m : Mem), k ∉ is →
      applyBufs m b₁ is = applyBufs m b₂ is
  | [], _, _ => rfl
  | j :: js, m, hnot => by
      have hjk : j ≠ k := fun he => hnot (he ▸ List.mem_cons_self)
      have hnot' : k ∉ js := fun hm => hnot (List.mem_cons_of_mem _ hm)
      simp only [applyBufs, h j hjk]
      exact applyBufs_congr_not_mem h js (applyWrites m (b₂ j)) hnot'

theorem applyBufs_set_eq {n : Nat} {regions : Fin n → Region}
    (hdisj : ∀ i j : Fin n, i ≠ j → (regions i).disjoint (regions j))
    {buf : Fin n → List (Nat × UInt8)} (hown : ∀ i, WritesIn (regions i) (buf i))
    {k : Fin n} {newBuf : List (Nat × UInt8)} (hnew : WritesIn (regions k) newBuf)
    (is : List (Fin n)) (hnd : is.Nodup) (m : Mem) :
    applyBufs m (fun j => if j = k then newBuf else buf j) is =
      if k ∈ is then applyWrites (applyBufs m (fun j => if j = k then [] else buf j) is) newBuf
      else applyBufs m buf is := by
  induction is generalizing m with
  | nil => simp [applyBufs]
  | cons j is ih =>
      rw [List.nodup_cons] at hnd
      obtain ⟨hjn, hnd'⟩ := hnd
      by_cases hjk : j = k
      · subst hjk
        have hmem : j ∈ j :: is := List.mem_cons_self
        have hagree1 := applyBufs_congr_not_mem (k := j)
          (b₁ := fun x => if x = j then newBuf else buf x)
          (b₂ := fun x => if x = j then [] else buf x)
          (fun x hxj => by simp [hxj]) is (applyWrites m newBuf) hjn
        simp only [applyBufs, hmem, ↓reduceIte]
        rw [hagree1]
        have hown' : ∀ x, WritesIn (regions x) (if x = j then [] else buf x) := fun x => by
          by_cases hx : x = j
          · simp only [hx, ↓reduceIte]; exact WritesIn.nil _
          · simp only [hx, ↓reduceIte]; exact hown x
        have hcomm := applyBufs_comm_writes hdisj hown' hnew is hjn m
        simpa [applyBufs, applyWrites_nil] using hcomm
      · have hne_mem : (k ∈ j :: is) ↔ (k ∈ is) := by
          simp [Ne.symm hjk]
        have ih' := ih hnd' (applyWrites m (buf j))
        simp only [applyBufs, hjk, ↓reduceIte, hne_mem]
        exact ih'

/-- A `LocalThread` augmented with an explicit finite byte-write list per step,
so writes enter the core's FIFO store buffer on `coreStep`. -/
structure TsoLocalThread (ro : Nat → Prop) (own : Region) (σ : Type)
    extends LocalThread ro own σ where
  /-- Explicit FIFO list of byte writes produced by `step s m` (empty when halted). -/
  writes : σ → Mem → List (Nat × UInt8)
  /-- Every emitted write targets an address inside `own`. -/
  writesIn : ∀ s m, WritesIn own (writes s m)
  /-- Applying `writes s m` yields the exact post-step memory of `stepOne s m`. -/
  writesSound : ∀ s m, applyWrites m (writes s m) = (toLocalThread.stepOne s m).2
  /-- Emitted writes depend only on `own ∪ ro`. -/
  writesLocal : ∀ s m₁ m₂,
    MemAgreeOn (fun a => own.contains a ∨ ro a) m₁ m₂ →
    writes s m₁ = writes s m₂

/-- An `n`-core shared-nothing x86-TSO system with immutable `PF_R` memory `ro`
and pairwise disjoint writable worker arenas `regions i`. -/
structure TsoSystem (n : Nat) (ro : Nat → Prop) (σ : Type) where
  regions : Fin n → Region
  threads : (i : Fin n) → TsoLocalThread ro (regions i) σ
  disjoint : ∀ i j : Fin n, i ≠ j → (regions i).disjoint (regions j)
  roDisjoint : ∀ i : Fin n, RoDisjoint ro (regions i)

/-- Forget FIFO write lists to obtain the underlying SC `ParSystem`. -/
def TsoSystem.toParSystem {n : Nat} {ro : Nat → Prop} {σ : Type}
    (sys : TsoSystem n ro σ) : ParSystem n ro σ where
  regions := sys.regions
  threads := fun i => (sys.threads i).toLocalThread
  disjoint := sys.disjoint
  roDisjoint := sys.roDisjoint

/-- Machine state of an `n`-core x86-TSO system with per-core FIFO store buffers. -/
structure TsoState (n : Nat) (σ : Type) where
  locals : Fin n → σ
  mem : Mem
  buf : Fin n → List (Nat × UInt8)

/-- Initial TSO state: all FIFO store buffers empty. -/
def TsoSystem.initState {n : Nat} {ro : Nat → Prop} {σ : Type}
    (sys : TsoSystem n ro σ) (initMem : Mem) : TsoState n σ where
  locals := fun i => (sys.threads i).init
  mem := initMem
  buf := fun _ => []

/-- Ownership invariant: every buffered write in core `i`'s FIFO queue lies inside `regions i`. -/
def BufsOwned {n : Nat} {ro : Nat → Prop} {σ : Type}
    (sys : TsoSystem n ro σ) (st : TsoState n σ) : Prop :=
  ∀ i : Fin n, WritesIn (sys.regions i) (st.buf i)

/-- All store buffers are empty (e.g. initial fork or post-`mfence` / worker `exit`). -/
def AllDrained {n : Nat} {σ : Type} (st : TsoState n σ) : Prop :=
  ∀ i : Fin n, st.buf i = []

/-- Store-buffer-forwarded memory view seen by core `i`. -/
def forwardedMem {n : Nat} {σ : Type} (st : TsoState n σ) (i : Fin n) : Mem :=
  fun a => (lookupLatest (st.buf i) a).getD (st.mem a)

theorem forwardedMem_eq_applyWrites {n : Nat} {σ : Type} (st : TsoState n σ) (i : Fin n) :
    forwardedMem st i = applyWrites st.mem (st.buf i) := by
  funext a
  exact (applyWrites_eq_lookupLatest st.mem (st.buf i) a).symm

/-- Abstraction map draining all per-core FIFO store buffers to shared memory. -/
def drainMem {n : Nat} {σ : Type} (st : TsoState n σ) : Mem :=
  applyBufs st.mem st.buf (List.finRange n)

def drain {n : Nat} {σ : Type} (st : TsoState n σ) : ParState n σ :=
  { locals := st.locals, mem := drainMem st }

/-- Single core step in x86-TSO: reads through `forwardedMem st i` and appends
new writes to the tail of core `i`'s FIFO store buffer. -/
def coreStep {n : Nat} {ro : Nat → Prop} {σ : Type}
    (sys : TsoSystem n ro σ) (st : TsoState n σ) (i : Fin n) : TsoState n σ :=
  let view := forwardedMem st i
  let p := (sys.threads i).toLocalThread.stepOne (st.locals i) view
  let ws := (sys.threads i).writes (st.locals i) view
  { locals := fun j => if j = i then p.1 else st.locals j
    mem := st.mem
    buf := fun j => if j = i then st.buf i ++ ws else st.buf j }

/-- FIFO buffer flush step: commits the oldest buffered write of core `i` to `mem`
(no-op if `buf i` is empty). -/
def flushStep {n : Nat} {σ : Type} (st : TsoState n σ) (i : Fin n) : TsoState n σ :=
  match st.buf i with
  | [] => st
  | (a, v) :: rest =>
      { locals := st.locals
        mem := writeByte st.mem a v
        buf := fun j => if j = i then rest else st.buf j }

/-- A TSO execution event: either a core executes one instruction or flushes its oldest write. -/
inductive TsoEvent (n : Nat) where
  | core (i : Fin n)
  | flush (i : Fin n)

/-- Execute a finite interleaving of core steps and FIFO store-buffer flushes. -/
def runTso {n : Nat} {ro : Nat → Prop} {σ : Type}
    (sys : TsoSystem n ro σ) (st : TsoState n σ) : List (TsoEvent n) → TsoState n σ
  | [] => st
  | .core i :: rest => runTso sys (coreStep sys st i) rest
  | .flush i :: rest => runTso sys (flushStep st i) rest

/-- Extract the underlying SC schedule of core steps from a TSO event trace. -/
def extractSchedule {n : Nat} : List (TsoEvent n) → Schedule n
  | [] => []
  | .core i :: rest => i :: extractSchedule rest
  | .flush _ :: rest => extractSchedule rest

/-! ## Core Invariants & Commutation Lemmas -/

theorem bufsOwned_init {n : Nat} {ro : Nat → Prop} {σ : Type}
    (sys : TsoSystem n ro σ) (initMem : Mem) : BufsOwned sys (sys.initState initMem) :=
  fun _ => WritesIn.nil _

theorem bufsOwned_coreStep {n : Nat} {ro : Nat → Prop} {σ : Type}
    (sys : TsoSystem n ro σ) {st : TsoState n σ} (hown : BufsOwned sys st) (i : Fin n) :
    BufsOwned sys (coreStep sys st i) := by
  intro j
  simp only [coreStep]
  by_cases hji : j = i
  · subst hji; simp only [↓reduceIte]; exact (hown j).append ((sys.threads j).writesIn _ _)
  · simp only [hji, ↓reduceIte]; exact hown j

theorem bufsOwned_flushStep {n : Nat} {ro : Nat → Prop} {σ : Type}
    (sys : TsoSystem n ro σ) {st : TsoState n σ} (hown : BufsOwned sys st) (i : Fin n) :
    BufsOwned sys (flushStep st i) := by
  intro j
  unfold flushStep
  cases hb : st.buf i with
  | nil => exact hown j
  | cons w rest =>
      dsimp only
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte]
        intro p hp
        exact hown j p (by rw [hb]; exact List.mem_cons_of_mem _ hp)
      · simp only [hji, ↓reduceIte]; exact hown j

private theorem applyBufs_comm_singleton {n : Nat} {regions : Fin n → Region}
    (hdisj : ∀ i j : Fin n, i ≠ j → (regions i).disjoint (regions j))
    {buf : Fin n → List (Nat × UInt8)} (hown : ∀ i, WritesIn (regions i) (buf i))
    {i : Fin n} {x : Nat} {v : UInt8} (hx : (regions i).contains x) :
    ∀ (is : List (Fin n)) (m : Mem),
      writeByte (applyBufs m (fun j => if j = i then [] else buf j) is) x v =
        applyBufs (writeByte m x v) (fun j => if j = i then [] else buf j) is
  | [], _ => rfl
  | j :: js, m => by
      simp only [applyBufs]
      by_cases hji : j = i
      · simp only [hji, ↓reduceIte, applyWrites_nil]
        exact applyBufs_comm_singleton hdisj hown hx js m
      · simp only [hji, ↓reduceIte]
        have hcomm1 := applyWrites_comm (hdisj i j (Ne.symm hji))
          (ws₁ := [(x, v)]) (ws₂ := buf j)
          (by intro p hp; simp at hp; subst hp; exact hx) (hown j) m
        have hstep : applyWrites (writeByte m x v) (buf j) =
            writeByte (applyWrites m (buf j)) x v := hcomm1
        rw [hstep]
        exact applyBufs_comm_singleton hdisj hown hx js (applyWrites m (buf j))

private theorem applyBufs_agree_outside {n : Nat} {regions : Fin n → Region}
    (hdisj : ∀ i j : Fin n, i ≠ j → (regions i).disjoint (regions j))
    {ro : Nat → Prop} (hro : ∀ i, RoDisjoint ro (regions i))
    {buf : Fin n → List (Nat × UInt8)} (hown : ∀ i, WritesIn (regions i) (buf i))
    {i : Fin n} {a : Nat} (ha : (regions i).contains a ∨ ro a) :
    ∀ (is : List (Fin n)) (m : Mem),
      applyBufs m (fun j => if j = i then [] else buf j) is a = m a
  | [], _ => rfl
  | j :: js, m => by
      simp only [applyBufs]
      by_cases hji : j = i
      · simp only [hji, ↓reduceIte, applyWrites_nil]
        exact applyBufs_agree_outside hdisj hro hown ha js m
      · have hout : ¬ (regions j).contains a := by
          rcases ha with hin | hroa
          · exact fun hj => hdisj i j (Ne.symm hji) a ⟨hin, hj⟩
          · exact hro j a hroa
        simp only [hji, ↓reduceIte]
        rw [applyBufs_agree_outside hdisj hro hown ha js (applyWrites m (buf j))]
        exact applyWrites_outside (hown j) m hout

private theorem applyWrites_applyBufs_eq {n : Nat} {regions : Fin n → Region}
    (hdisj : ∀ i j : Fin n, i ≠ j → (regions i).disjoint (regions j))
    {ro : Nat → Prop} (hro : ∀ i, RoDisjoint ro (regions i))
    {buf : Fin n → List (Nat × UInt8)} (hown : ∀ i, WritesIn (regions i) (buf i))
    {i : Fin n} {a : Nat} (ha : (regions i).contains a ∨ ro a)
    (is : List (Fin n)) :
    ∀ (ws : List (Nat × UInt8)) (m : Mem),
      WritesIn (regions i) ws →
      applyWrites (applyBufs m (fun j => if j = i then [] else buf j) is) ws a =
        applyWrites m ws a
  | [], m, _ => applyBufs_agree_outside hdisj hro hown ha is m
  | (x, v) :: ws, m, hws => by
      have hx : (regions i).contains x := hws (x, v) List.mem_cons_self
      have hrest : WritesIn (regions i) ws := fun p hp => hws p (List.mem_cons_of_mem _ hp)
      simp only [applyWrites]
      rw [applyBufs_comm_singleton hdisj hown hx is m]
      exact applyWrites_applyBufs_eq hdisj hro hown ha is ws (writeByte m x v) hrest

/-- Core `i`'s forwarded memory agrees with the globally drained memory on `regions i ∪ ro`. -/
theorem forwardedMem_agree_drain {n : Nat} {ro : Nat → Prop} {σ : Type}
    (sys : TsoSystem n ro σ) {st : TsoState n σ} (hown : BufsOwned sys st) (i : Fin n) :
    MemAgreeOn (fun a => (sys.regions i).contains a ∨ ro a) (forwardedMem st i) (drainMem st) := by
  intro a ha
  rw [forwardedMem_eq_applyWrites, drainMem]
  have hsplit := applyBufs_set_eq sys.disjoint hown (hown i) (List.finRange n)
    (List.nodup_finRange n) st.mem
  have hid : (fun j => if j = i then st.buf i else st.buf j) = st.buf := by
    funext j; by_cases hji : j = i <;> simp [hji]
  rw [hid, ite_eq_left (List.mem_finRange i)] at hsplit
  rw [hsplit]
  exact (applyWrites_applyBufs_eq sys.disjoint sys.roDisjoint hown ha
    (List.finRange n) (st.buf i) st.mem (hown i)).symm

/-- **Stuttering Simulation (`drain_flushStep`)**: flushing the oldest buffered
write of core `i` leaves the globally drained state completely unchanged. -/
theorem drain_flushStep {n : Nat} {ro : Nat → Prop} {σ : Type}
    (sys : TsoSystem n ro σ) {st : TsoState n σ} (hown : BufsOwned sys st) (i : Fin n) :
    drain (flushStep st i) = drain st := by
  unfold flushStep
  cases hb : st.buf i with
  | nil => rfl
  | cons w rest =>
      rcases w with ⟨a, v⟩
      simp only [drain]
      congr 1
      change applyBufs (writeByte st.mem a v) (fun j => if j = i then rest else st.buf j) (List.finRange n) =
        applyBufs st.mem st.buf (List.finRange n)
      have ha : (sys.regions i).contains a := hown i (a, v) (by rw [hb]; exact List.mem_cons_self)
      have hrest : WritesIn (sys.regions i) rest := fun p hp =>
        hown i p (by rw [hb]; exact List.mem_cons_of_mem _ hp)
      have hL := applyBufs_set_eq sys.disjoint hown hrest (List.finRange n)
        (List.nodup_finRange n) (writeByte st.mem a v)
      have hR := applyBufs_set_eq sys.disjoint hown (hown i) (List.finRange n)
        (List.nodup_finRange n) st.mem
      have hid : (fun j => if j = i then st.buf i else st.buf j) = st.buf := by
        funext j; by_cases hji : j = i <;> simp [hji]
      rw [ite_eq_left (List.mem_finRange i)] at hL hR
      rw [hid] at hR
      rw [hL, hR, hb, applyWrites]
      rw [← applyBufs_comm_singleton sys.disjoint hown ha (List.finRange n) st.mem]

/-- **Forward Simulation (`drain_coreStep`)**: a TSO step of core `i` reading
through its FIFO store buffer simulates the exact SC step on `drain st`. -/
theorem drain_coreStep {n : Nat} {ro : Nat → Prop} {σ : Type}
    (sys : TsoSystem n ro σ) {st : TsoState n σ} (hown : BufsOwned sys st) (i : Fin n) :
    drain (coreStep sys st i) = sys.toParSystem.stepThread (drain st) i := by
  have hag := forwardedMem_agree_drain sys hown i
  have hrl := (sys.threads i).toLocalThread.stepOne_readLocal (st.locals i) hag
  have hwsEq := (sys.threads i).writesLocal (st.locals i) _ _ hag
  have hwsIn := (sys.threads i).writesIn (st.locals i) (drainMem st)
  have hwsSnd := (sys.threads i).writesSound (st.locals i) (drainMem st)
  have hnewIn : WritesIn (sys.regions i) (st.buf i ++ (sys.threads i).writes (st.locals i) (forwardedMem st i)) :=
    (hown i).append ((sys.threads i).writesIn _ _)
  simp only [drain, coreStep, ParSystem.stepThread, TsoSystem.toParSystem]
  congr 1
  · funext j
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, hrl]
    · simp [hji]
  · change applyBufs st.mem (fun j => if j = i then st.buf i ++ (sys.threads i).writes (st.locals i) (forwardedMem st i) else st.buf j) (List.finRange n) =
      ((sys.threads i).toLocalThread.stepOne (st.locals i) (drainMem st)).2
    have hL := applyBufs_set_eq sys.disjoint hown hnewIn (List.finRange n) (List.nodup_finRange n) st.mem
    have hR := applyBufs_set_eq sys.disjoint hown (hown i) (List.finRange n) (List.nodup_finRange n) st.mem
    have hid : (fun j => if j = i then st.buf i else st.buf j) = st.buf := by
      funext j; by_cases hji : j = i <;> simp [hji]
    rw [ite_eq_left (List.mem_finRange i)] at hL hR
    rw [hid] at hR
    rw [hL, applyWrites_append, ← hR, ← drainMem, hwsEq, hwsSnd]

/-- **Main TSO-to-SC Simulation Theorem (`tso_readOnly_sc`)**:
for ANY finite interleaving of core steps and FIFO store-buffer flushes,
the drained final state equals exact sequentially consistent execution of
the extracted core schedule on `sys.toParSystem`. -/
theorem tso_readOnly_sc {n : Nat} {ro : Nat → Prop} {σ : Type}
    (sys : TsoSystem n ro σ) {st : TsoState n σ} (hown : BufsOwned sys st)
    (trace : List (TsoEvent n)) :
    drain (runTso sys st trace) = sys.toParSystem.runSchedule (drain st) (extractSchedule trace) := by
  induction trace generalizing st with
  | nil => rfl
  | cons ev rest ih =>
      cases ev with
      | core i =>
          simp only [runTso, extractSchedule, ParSystem.runSchedule]
          rw [ih (bufsOwned_coreStep sys hown i), drain_coreStep sys hown i]
      | flush i =>
          simp only [runTso, extractSchedule]
          rw [ih (bufsOwned_flushStep sys hown i), drain_flushStep sys hown i]

theorem drain_of_allDrained {n : Nat} {σ : Type} {st : TsoState n σ}
    (hd : AllDrained st) : drain st = { locals := st.locals, mem := st.mem } := by
  simp only [drain, drainMem]
  congr 1
  suffices h : ∀ is : List (Fin n), applyBufs st.mem st.buf is = st.mem from h (List.finRange n)
  intro is
  induction is with
  | nil => rfl
  | cons i is ih =>
      simp only [applyBufs, hd i, applyWrites_nil, ih]

/-- **Immutable `PF_R` Shared Memory Preservation (`tso_ro_unchanged`)**:
no TSO trace ever mutates any byte in `ro` (in either backing `mem` or any buffer). -/
theorem tso_ro_unchanged {n : Nat} {ro : Nat → Prop} {σ : Type}
    (sys : TsoSystem n ro σ) (initMem : Mem) (trace : List (TsoEvent n))
    {a : Nat} (ha : ro a) :
    drainMem (runTso sys (sys.initState initMem) trace) a = initMem a := by
  have hsc := tso_readOnly_sc sys (bufsOwned_init sys initMem) trace
  have hd : drainMem (runTso sys (sys.initState initMem) trace) =
      (sys.toParSystem.runSchedule (drain (sys.initState initMem)) (extractSchedule trace)).mem :=
    congrArg ParState.mem hsc
  have hinit : drain (sys.initState initMem) = sys.toParSystem.initState initMem := by
    rw [drain_of_allDrained (fun _ => rfl)]
    rfl
  rw [hd, hinit]
  exact sys.toParSystem.runSchedule_preserves_ro (sys.toParSystem.initState initMem)
    (extractSchedule trace) ha

/-- **Headline Sequential Consistency Theorem (`tso_readOnly_eq_seq`)**:
for ANY completing TSO trace whose buffers are drained at completion (e.g.
at fork-join barrier / worker `exit` `mfence`), the real final TSO memory and
every core's local state are IDENTICAL to sequential execution `runSeqCounts`. -/
theorem tso_readOnly_eq_seq {n : Nat} {ro : Nat → Prop} {σ : Type}
    (sys : TsoSystem n ro σ) {initMem : Mem} {steps : Fin n → Nat}
    (hterm : sys.toParSystem.TerminatesIn initMem steps)
    {trace : List (TsoEvent n)} (hcomp : ParSystem.Completes steps (extractSchedule trace))
    (hdrained : AllDrained (runTso sys (sys.initState initMem) trace)) :
    let final := runTso sys (sys.initState initMem) trace
    ({ locals := final.locals, mem := final.mem } : ParState n σ) =
      sys.toParSystem.runSeqCounts initMem steps := by
  dsimp only
  rw [← drain_of_allDrained hdrained, tso_readOnly_sc sys (bufsOwned_init sys initMem) trace]
  rw [drain_of_allDrained (fun _ => rfl)]
  exact sys.toParSystem.forkJoin_eq_seq hterm hcomp

/-- **End-to-End TSO Soundness Lift (`tso_readOnly_lift_soundness`)**:
lifts any per-thread sequential compiler soundness theorem directly to any
completing, drained multi-core x86-TSO execution over immutable `PF_R` shared
input and disjoint per-worker arenas! -/
theorem tso_readOnly_lift_soundness {n : Nat} {ro : Nat → Prop} {σ β γ : Type}
    (sys : TsoSystem n ro σ) {initMem : Mem} {steps : Fin n → Nat}
    (hterm : sys.toParSystem.TerminatesIn initMem steps)
    {trace : List (TsoEvent n)} (hcomp : ParSystem.Completes steps (extractSchedule trace))
    (hdrained : AllDrained (runTso sys (sys.initState initMem) trace))
    (extract : Fin n → σ → Mem → β)
    (hExtLocal : ∀ i s m₁ m₂,
      MemAgreeOn (fun a => (sys.regions i).contains a ∨ ro a) m₁ m₂ →
      extract i s m₁ = extract i s m₂)
    (reduce : (Fin n → β) → γ)
    (spec : Fin n → β)
    (hSeqSound : ∀ i : Fin n,
      let p := sys.toParSystem.isolatedRun initMem i (steps i)
      extract i p.1 p.2 = spec i) :
    let final := runTso sys (sys.initState initMem) trace
    reduce (fun i => extract i (final.locals i) final.mem) = reduce spec := by
  dsimp only
  have hsc := tso_readOnly_sc sys (bufsOwned_init sys initMem) trace
  rw [drain_of_allDrained hdrained, drain_of_allDrained (fun _ => rfl)] at hsc
  have hlift := sys.toParSystem.forkJoin_lift_soundness hterm hcomp extract hExtLocal reduce spec hSeqSound
  have hloc : (runTso sys (sys.initState initMem) trace).locals =
      (sys.toParSystem.runSchedule (sys.toParSystem.initState initMem) (extractSchedule trace)).locals :=
    congrArg ParState.locals hsc
  have hmem : (runTso sys (sys.initState initMem) trace).mem =
      (sys.toParSystem.runSchedule (sys.toParSystem.initState initMem) (extractSchedule trace)).mem :=
    congrArg ParState.mem hsc
  rw [hloc, hmem]
  exact hlift

/-- **Immutable Read-Only Shared-Input Window Preservation (`tso_readOnly_sharedWindow_unchanged`)**:
when `[roBase, roBase + roSize)` lies in `ro` (e.g. `sharedInputBase = 0x0200_0000_0000`),
every byte is preserved verbatim across arbitrary drained or un-drained x86-TSO traces. -/
theorem tso_readOnly_sharedWindow_unchanged {n : Nat} {ro : Nat → Prop} {σ : Type}
    (sys : TsoSystem n ro σ) (initMem : Mem) (trace : List (TsoEvent n))
    {roBase roSize a : Nat}
    (hwin : ∀ x, roBase ≤ x ∧ x < roBase + roSize → ro x)
    (ha : roBase ≤ a ∧ a < roBase + roSize) :
    drainMem (runTso sys (sys.initState initMem) trace) a = initMem a :=
  tso_ro_unchanged sys initMem trace (hwin a ha)

/-- **TSO Lift for Canonical Deterministic `leftSplit` Tree Reducers (`tso_readOnly_leftSplit_lift_soundness`)**:
even when `op` is **non-associative and non-commutative** (e.g. IEEE-754 FP32 addition or
`combineSoftmaxPair`), any completing, drained x86-TSO execution over immutable `PF_R` shared
input and disjoint per-worker arenas reduces via `bottomUpLeftSplit` to the exact canonical
sequential `leftSplitFold`! -/
theorem tso_readOnly_leftSplit_lift_soundness {n : Nat} {ro : Nat → Prop} {σ α : Type}
    (sys : TsoSystem n ro σ) (op : α → α → α) (zero : α)
    {initMem : Mem} {steps : Fin n → Nat}
    (hterm : sys.toParSystem.TerminatesIn initMem steps)
    {trace : List (TsoEvent n)} (hcomp : ParSystem.Completes steps (extractSchedule trace))
    (hdrained : AllDrained (runTso sys (sys.initState initMem) trace))
    (extract : Fin n → σ → Mem → α)
    (hExtLocal : ∀ i s m₁ m₂,
      MemAgreeOn (fun a => (sys.regions i).contains a ∨ ro a) m₁ m₂ →
      extract i s m₁ = extract i s m₂)
    (subtrees : Fin n → α)
    (hSeqSound : ∀ i : Fin n,
      let p := sys.toParSystem.isolatedRun initMem i (steps i)
      extract i p.1 p.2 = subtrees i) :
    let final := runTso sys (sys.initState initMem) trace
    bottomUpLeftSplit op zero (List.ofFn fun i : Fin n => extract i (final.locals i) final.mem) =
      leftSplitFold op zero (List.ofFn subtrees) := by
  have h := tso_readOnly_lift_soundness sys hterm hcomp hdrained extract hExtLocal
    (fun f => bottomUpLeftSplit op zero (List.ofFn f)) subtrees hSeqSound
  dsimp only at h ⊢
  rw [h, bottomUpLeftSplit_eq_leftSplitFold]

/-- **TSO Lift for Exact Integer `QuireI32` Reducers (`tso_readOnly_quireI32_lift_soundness`)**:
any completing, drained x86-TSO execution reduces `QuireI32` partials to the exact sum in `ℤ`. -/
theorem tso_readOnly_quireI32_lift_soundness {n : Nat} {ro : Nat → Prop} {σ : Type}
    (sys : TsoSystem n ro σ) {initMem : Mem} {steps : Fin n → Nat}
    (hterm : sys.toParSystem.TerminatesIn initMem steps)
    {trace : List (TsoEvent n)} (hcomp : ParSystem.Completes steps (extractSchedule trace))
    (hdrained : AllDrained (runTso sys (sys.initState initMem) trace))
    (extract : Fin n → σ → Mem → QuireI32)
    (hExtLocal : ∀ i s m₁ m₂,
      MemAgreeOn (fun a => (sys.regions i).contains a ∨ ro a) m₁ m₂ →
      extract i s m₁ = extract i s m₂)
    (spec : Fin n → QuireI32)
    (hSeqSound : ∀ i : Fin n,
      let p := sys.toParSystem.isolatedRun initMem i (steps i)
      extract i p.1 p.2 = spec i) :
    let final := runTso sys (sys.initState initMem) trace
    bottomUpLeftSplit QuireI32.add QuireI32.zero
        (List.ofFn fun i : Fin n => extract i (final.locals i) final.mem) =
      (List.ofFn spec).foldl QuireI32.add QuireI32.zero := by
  have h := tso_readOnly_leftSplit_lift_soundness sys QuireI32.add QuireI32.zero
    hterm hcomp hdrained extract hExtLocal spec hSeqSound
  dsimp only at h ⊢
  rw [h, QuireI32.leftSplitFold_eq_foldl]

/-- **TSO Lift for Exact Integer `QuireI64` Reducers (`tso_readOnly_quireI64_lift_soundness`)**:
any completing, drained x86-TSO execution reduces `QuireI64` partials to the exact sum in `ℤ`. -/
theorem tso_readOnly_quireI64_lift_soundness {n : Nat} {ro : Nat → Prop} {σ : Type}
    (sys : TsoSystem n ro σ) {initMem : Mem} {steps : Fin n → Nat}
    (hterm : sys.toParSystem.TerminatesIn initMem steps)
    {trace : List (TsoEvent n)} (hcomp : ParSystem.Completes steps (extractSchedule trace))
    (hdrained : AllDrained (runTso sys (sys.initState initMem) trace))
    (extract : Fin n → σ → Mem → QuireI64)
    (hExtLocal : ∀ i s m₁ m₂,
      MemAgreeOn (fun a => (sys.regions i).contains a ∨ ro a) m₁ m₂ →
      extract i s m₁ = extract i s m₂)
    (spec : Fin n → QuireI64)
    (hSeqSound : ∀ i : Fin n,
      let p := sys.toParSystem.isolatedRun initMem i (steps i)
      extract i p.1 p.2 = spec i) :
    let final := runTso sys (sys.initState initMem) trace
    bottomUpLeftSplit QuireI64.add QuireI64.zero
        (List.ofFn fun i : Fin n => extract i (final.locals i) final.mem) =
      (List.ofFn spec).foldl QuireI64.add QuireI64.zero := by
  have h := tso_readOnly_leftSplit_lift_soundness sys QuireI64.add QuireI64.zero
    hterm hcomp hdrained extract hExtLocal spec hSeqSound
  dsimp only at h ⊢
  rw [h, QuireI64.leftSplitFold_eq_foldl]

/-! ## Axiom Fences -/

/-- info: 'IxCC.X86.Spec.TsoReadOnly.tso_readOnly_sc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Spec.TsoReadOnly.tso_readOnly_sc

/-- info: 'IxCC.X86.Spec.TsoReadOnly.tso_ro_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Spec.TsoReadOnly.tso_ro_unchanged

/-- info: 'IxCC.X86.Spec.TsoReadOnly.tso_readOnly_eq_seq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Spec.TsoReadOnly.tso_readOnly_eq_seq

/-- info: 'IxCC.X86.Spec.TsoReadOnly.tso_readOnly_lift_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Spec.TsoReadOnly.tso_readOnly_lift_soundness

/-- info: 'IxCC.X86.Spec.TsoReadOnly.tso_readOnly_leftSplit_lift_soundness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Spec.TsoReadOnly.tso_readOnly_leftSplit_lift_soundness

/-- info: 'IxCC.X86.Spec.TsoReadOnly.tso_readOnly_quireI32_lift_soundness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Spec.TsoReadOnly.tso_readOnly_quireI32_lift_soundness

/-- info: 'IxCC.X86.Spec.TsoReadOnly.tso_readOnly_quireI64_lift_soundness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Spec.TsoReadOnly.tso_readOnly_quireI64_lift_soundness

end IxCC.X86.Spec.TsoReadOnly
