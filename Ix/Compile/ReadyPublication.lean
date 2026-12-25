module

public import Ix.Compile.WorkerReplay
public import Ix.Cert.Compile
import all Ix.CompileDriver
import all Ix.Compile.WorkerReplay
import Std.Data.HashMap.Lemmas

/-! # Ordered publication of independently scheduled block candidates

An IO scheduler supplies candidates in any computation order. Each candidate
is checked against the original frozen snapshot before the original live
publication transition runs. The returned value carries equality to the pure
driver. Scheduler errors remain IO errors rather than compiler refusals.
-/

public section

namespace Ix.Compile.ReadyPublication

open Ix.CompileM Ix.Compile.WorkerReplay

abbrev Choose (input : FixedInput) := Ix.Name → IO (Option (Candidate input))

inductive Disposition where
  | reused | absent | sourceMismatch | workerFailed | addressMismatch | blobMismatch
  deriving Repr, BEq, Inhabited

/-- The frame predicates run once. The disposition reports why a prediction
was reused or why the reference worker had to run against the real snapshot. -/
def selectOutcome (input : FixedInput) (snapshot : CompileEnv) (key : Ix.Name)
    (members : Ix.Set Ix.Name) (candidate : Option (Candidate input)) :
    AuxBlockOutcome × Disposition :=
  letI : DecidableEq (Ix.Set Ix.Name) := memberSetPtrDec
  match candidate with
  | none => (auxBlockOutcome snapshot key members, .absent)
  | some candidate =>
    if candidate.key = key then
      if candidate.members = members then
        match candidate.compiled with
        | none => (auxBlockOutcome snapshot key members, .workerFailed)
        | some (result, cache) =>
          let addresses := Ix.Compile.WorkerSuccess.checkExtension candidate.addresses snapshot.nameToAddr
          let blobs := Ix.Compile.WorkerSuccess.checkCompatible snapshot.blobs cache.blockBlobs
          if addresses && blobs then (.compiled result cache, .reused)
          else if addresses then (auxBlockOutcome snapshot key members, .blobMismatch)
          else (auxBlockOutcome snapshot key members, .addressMismatch)
      else (auxBlockOutcome snapshot key members, .sourceMismatch)
    else (auxBlockOutcome snapshot key members, .sourceMismatch)

def outcome (input : FixedInput) (snapshot : CompileEnv) (key : Ix.Name)
    (members : Ix.Set Ix.Name) (candidate : Option (Candidate input)) : AuxBlockOutcome :=
  match candidate with
  | none => auxBlockOutcome snapshot key members
  | some candidate => checkedOutcome input snapshot key members candidate

theorem selectOutcome_fst (input : FixedInput) (snapshot : CompileEnv) (key : Ix.Name)
    (members : Ix.Set Ix.Name) (candidate : Option (Candidate input)) :
    (selectOutcome input snapshot key members candidate).1 =
      outcome input snapshot key members candidate := by
  cases candidate with
  | none => rfl
  | some candidate =>
    dsimp only [selectOutcome, outcome, checkedOutcome]
    split
    · split
      · cases compiled : candidate.compiled with
        | none => rfl
        | some pair =>
          obtain ⟨result, cache⟩ := pair
          dsimp only
          split
          · rfl
          · split <;> rfl
      · rfl
    · rfl

theorem outcome_eq (input : FixedInput) (snapshot : CompileEnv)
    (fixed : input.Matches snapshot) (key : Ix.Name) (members : Ix.Set Ix.Name)
    (candidate : Option (Candidate input)) :
    outcome input snapshot key members candidate = auxBlockOutcome snapshot key members := by
  cases candidate with
  | none => rfl
  | some candidate => exact checkedOutcome_eq input snapshot fixed key members candidate

def applyRows (snapshot : CompileEnv) : List (Ix.Name × Ix.Name × Ix.Set Ix.Name) →
    DriverAcc → DriverAcc
  | [], acc => acc
  | (key, _, members) :: rest, acc =>
    applyRows snapshot rest (applyAuxBlockOutcome acc key members
      (auxBlockOutcome snapshot key members)).1

theorem applyRows_eq (snapshot : CompileEnv) (rows : List (Ix.Name × Ix.Name × Ix.Set Ix.Name))
    (acc : DriverAcc) :
    applyRows snapshot rows acc = rows.foldl (fun acc (key, _, members) =>
      (applyAuxBlockOutcome acc key members (auxBlockOutcome snapshot key members)).1) acc := by
  induction rows generalizing acc with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨key, rep, members⟩ := row
    exact ih _

/-- Zero-allocation `checkExtension` specialized to `Address` values (`checkExtensionAddr_eq`). -/
@[inline] def checkExtensionAddr
    (before after : Std.HashMap Ix.Compile.ExactKey.ExactName Address) : Bool :=
  before.fold (init := true) fun acc key value =>
    if !acc then false
    else match after.get? key with
      | some v => ByteArray.beq v.hash value.hash
      | none => false

private theorem foldl_and_short_eq_all {α : Type} (p : α → Bool) (l : List α) :
    ∀ (init : Bool),
      l.foldl (fun acc x => if !acc then false else p x) init = (init && l.all p)
  | true => by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons, List.all_cons]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
      cases h : p x with
      | true => exact ih
      | false =>
        simp only [Bool.false_and]
        clear ih
        induction xs with
        | nil => rfl
        | cons y ys ihy =>
          rw [List.foldl_cons]
          exact ihy
  | false => by
    simp only [Bool.false_and]
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons]
      exact ih

private theorem checkExtensionAddr_eq
    (before after : Std.HashMap Ix.Compile.ExactKey.ExactName Address) :
    checkExtensionAddr before after = Ix.Compile.WorkerSuccess.checkExtension before after := by
  unfold checkExtensionAddr Ix.Compile.WorkerSuccess.checkExtension
  rw [Std.HashMap.fold_eq_foldl_toList,
    foldl_and_short_eq_all (fun p =>
      match after.get? p.1 with
      | some v => ByteArray.beq v.hash p.2.hash
      | none => false) before.toList true]
  simp only [Bool.true_and]
  congr 1
  funext p
  rcases p with ⟨key, value⟩
  cases h : after.get? key with
  | none => rfl
  | some v =>
    dsimp only
    cases hb : ByteArray.beq v.hash value.hash with
    | true =>
      have hheq : v.hash = value.hash := ByteArray.ext (eq_of_beq (show (v.hash.data == value.hash.data) = true from hb))
      have hveq : v = value := by cases v; cases value; cases hheq; rfl
      simp [hveq]
    | false =>
      symm
      apply decide_eq_false
      intro heq
      cases Option.some.inj heq
      have ht : ByteArray.beq value.hash value.hash = true := beq_self_eq_true value.hash.data
      rw [ht] at hb
      cases hb

/-- Allocation-free `checkCompatible` using `HashMap.fold` (`checkCompatibleFast_eq`). -/
@[inline] def checkCompatibleFast (ambient observed : Std.HashMap Address ByteArray) : Bool :=
  observed.fold (init := true) fun acc address bytes =>
    if !acc then false
    else contentMatches ambient address bytes

private theorem checkCompatibleFast_eq (ambient observed : Std.HashMap Address ByteArray) :
    checkCompatibleFast ambient observed = Ix.Compile.WorkerSuccess.checkCompatible ambient observed := by
  unfold checkCompatibleFast Ix.Compile.WorkerSuccess.checkCompatible
  rw [Std.HashMap.fold_eq_foldl_toList, foldl_and_short_eq_all]
  simp

/-- Fast `selectOutcome` avoiding `.toList` allocations (`selectOutcomeFast_eq`). -/
def selectOutcomeFast (input : FixedInput) (snapshot : CompileEnv) (key : Ix.Name)
    (members : Ix.Set Ix.Name) (candidate : Option (Candidate input)) :
    AuxBlockOutcome × Disposition :=
  letI : DecidableEq (Ix.Set Ix.Name) := memberSetPtrDec
  match candidate with
  | none => (auxBlockOutcome snapshot key members, .absent)
  | some candidate =>
    if candidate.key = key then
      if candidate.members = members then
        match candidate.compiled with
        | none => (auxBlockOutcome snapshot key members, .workerFailed)
        | some (result, cache) =>
          let addresses := checkExtensionAddr candidate.addresses snapshot.nameToAddr
          let blobs := checkCompatibleFast snapshot.blobs cache.blockBlobs
          if addresses && blobs then (.compiled result cache, .reused)
          else if addresses then (auxBlockOutcome snapshot key members, .blobMismatch)
          else (auxBlockOutcome snapshot key members, .addressMismatch)
      else (auxBlockOutcome snapshot key members, .sourceMismatch)
    else (auxBlockOutcome snapshot key members, .sourceMismatch)

private theorem selectOutcomeFast_eq (input : FixedInput) (snapshot : CompileEnv) (key : Ix.Name)
    (members : Ix.Set Ix.Name) (candidate : Option (Candidate input)) :
    selectOutcomeFast input snapshot key members candidate =
      selectOutcome input snapshot key members candidate := by
  unfold selectOutcomeFast selectOutcome
  cases candidate with
  | none => rfl
  | some candidate =>
    simp only [checkExtensionAddr_eq, checkCompatibleFast_eq]

/-- High-priority parallel map (`prio := .max`) so publication validation does not queue
behind speculative compile workers running at default priority. -/
private def mapMaxPrio {α β : Type} (width : Nat) (f : α → β) (xs : Array α) : Array β :=
  let width := max 1 width
  let n := xs.size
  let size := (n + width - 1) / width
  let chunks := if size == 0 then 0 else (n + size - 1) / size
  (((Array.range chunks).map fun c => Task.spawn (prio := .max) fun _ =>
    (xs.extract (c * size) ((c + 1) * size)).map f).map Task.get).flatten

private theorem task_get_spawn_rp {α : Type} (fn : Unit → α) (prio : Task.Priority) :
    (Task.spawn fn prio).get = fn () := rfl

private theorem mapMaxPrio_eq {α β : Type} (width : Nat) (f : α → β) (xs : Array α) :
    mapMaxPrio width f xs = xs.map f := by
  unfold mapMaxPrio
  simp only [Array.map_map, Function.comp_def, task_get_spawn_rp]
  exact Ix.Compile.Parallel.slices_map _ xs _ _ (Ix.Compile.Parallel.chunks_cover xs.size (max 1 width)
    (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 width)))

/-- Batch size for high-priority parallel `selectOutcome` validation in `applyWaveIO`. -/
def selectBatchSize : Nat := 256

/-- Minimum slice size to spawn high-priority validation tasks. -/
def selectParallelMin : Nat := 32

private theorem extract_cons {α : Type} (xs : Array α) (idx stop : Nat)
    (h : idx < stop) (hStop : stop ≤ xs.size) :
    xs.extract idx stop = #[xs[idx]'(Nat.lt_of_lt_of_le h hStop)] ++ xs.extract (idx + 1) stop := by
  apply Array.ext
  · simp; omega
  · intro k hk1 hk2
    rw [Array.getElem_extract]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · rw [Array.getElem_append_right (by simp; omega)]
      simp only [Array.getElem_extract, Array.size_singleton]
      congr 1; omega

private theorem foldl_singleton {α β : Type} (f : β → α → β) (init : β) (x : α) :
    (#[x] : Array α).foldl f init = f init x := by
  rw [← Array.foldl_toList]
  rfl

private def applyWaveSeqRange (input : FixedInput) (snapshot : CompileEnv)
    (fixed : input.Matches snapshot)
    (choose : Choose input) (published : Ix.Name → IO Unit) (observe : Disposition → IO Unit)
    (ready : WaveBlocks) (stop : Nat) (hStop : stop ≤ ready.size) :
    (idx : Nat) → (acc : DriverAcc) →
    IO { result : DriverAcc //
         result = applyOriginal snapshot (ready.extract idx stop) acc }
  | idx, acc =>
    if h : idx < stop then do
      have hi : idx < ready.size := Nat.lt_of_lt_of_le h hStop
      let cur := ready[idx]'hi
      let key := cur.1
      let rep := cur.2.1
      let members := cur.2.2
      let candidate ← choose rep
      let selected := selectOutcomeFast input snapshot key members candidate
      observe selected.2
      let next := (applyAuxBlockOutcome acc key members selected.1).1
      published rep
      let res ← applyWaveSeqRange input snapshot fixed choose published observe ready stop hStop
        (idx + 1) next
      return ⟨res.val, by
        rw [res.property, extract_cons ready idx stop h hStop]
        unfold applyOriginal
        rw [Array.foldl_append, foldl_singleton]
        dsimp only [next, selected, key, members, cur]
        rw [selectOutcomeFast_eq, selectOutcome_fst, outcome_eq input snapshot fixed]⟩
    else
      pure ⟨acc, by
        have hemp : ready.extract idx stop = #[] := Array.eq_empty_of_size_eq_zero (by simp; omega)
        rw [hemp]; rfl⟩
termination_by idx _ => stop - idx

private def chooseRangeAcc (choose : Choose input) (ready : WaveBlocks) (stop : Nat)
    (hStop : stop ≤ ready.size) :
    (idx : Nat) →
    (acc : Array (Ix.Name × Ix.Name × Ix.Set Ix.Name × Option (Candidate input))) →
    IO { bs : Array (Ix.Name × Ix.Name × Ix.Set Ix.Name × Option (Candidate input)) //
         bs.map (fun b => (b.1, b.2.1, b.2.2.1)) =
           acc.map (fun b => (b.1, b.2.1, b.2.2.1)) ++ ready.extract idx stop }
  | idx, acc =>
    if h : idx < stop then do
      have hi : idx < ready.size := Nat.lt_of_lt_of_le h hStop
      let cur := ready[idx]'hi
      let cand ← choose cur.2.1
      let res ← chooseRangeAcc choose ready stop hStop (idx + 1) (acc.push (cur.1, cur.2.1, cur.2.2, cand))
      return ⟨res.val, by
        rw [res.property, extract_cons ready idx stop h hStop, Array.map_push,
          Array.push_eq_append, Array.append_assoc]⟩
    else
      pure ⟨acc, by
        have hemp : ready.extract idx stop = #[] := Array.eq_empty_of_size_eq_zero (by simp; omega)
        rw [hemp, Array.append_empty]⟩
termination_by idx _ => stop - idx

private def applyEvalArray (snapshot : CompileEnv)
    (published : Ix.Name → IO Unit) (observe : Disposition → IO Unit)
    (eval : Array (Ix.Name × Ix.Name × Ix.Set Ix.Name × (AuxBlockOutcome × Disposition)))
    (hEval : ∀ (i : Nat) (hi : i < eval.size),
      (eval[i]'hi).2.2.2.1 = auxBlockOutcome snapshot (eval[i]'hi).1 (eval[i]'hi).2.2.1) :
    (idx : Nat) → (acc : DriverAcc) →
    IO { result : DriverAcc //
         result = applyOriginal snapshot
           ((eval.extract idx eval.size).map fun it => (it.1, it.2.1, it.2.2.1)) acc }
  | idx, acc =>
    if h : idx < eval.size then do
      let cur := eval[idx]'h
      let key := cur.1
      let rep := cur.2.1
      let members := cur.2.2.1
      let selected := cur.2.2.2
      observe selected.2
      let next := (applyAuxBlockOutcome acc key members selected.1).1
      published rep
      let res ← applyEvalArray snapshot published observe eval hEval (idx + 1) next
      return ⟨res.val, by
        rw [res.property, extract_cons eval idx eval.size h (Nat.le_refl _), Array.map_append]
        unfold applyOriginal
        rw [Array.foldl_append, Array.map_singleton, foldl_singleton]
        have hhead : selected.1 = auxBlockOutcome snapshot key members := hEval idx h
        simp only [next, hhead]
        rfl⟩
    else
      pure ⟨acc, by
        have hemp : eval.extract idx eval.size = #[] := Array.eq_empty_of_size_eq_zero (by simp; omega)
        rw [hemp]; simp [applyOriginal]⟩
termination_by idx _ => eval.size - idx

private def applyWaveBatchedIO (input : FixedInput) (snapshot : CompileEnv)
    (fixed : input.Matches snapshot)
    (choose : Choose input) (published : Ix.Name → IO Unit) (observe : Disposition → IO Unit)
    (ready : WaveBlocks) :
    (idx : Nat) → (acc : DriverAcc) →
    IO { result : DriverAcc //
         result = applyOriginal snapshot (ready.extract idx ready.size) acc }
  | idx, acc =>
    if h : idx < ready.size then
      let rem := ready.size - idx
      if rem < selectParallelMin then
        applyWaveSeqRange input snapshot fixed choose published observe ready ready.size (Nat.le_refl _) idx acc
      else do
        let stop := min (idx + selectBatchSize) ready.size
        have hStopLe : stop ≤ ready.size := Nat.min_le_right _ _
        have hIdxLtStop : idx < stop := by unfold stop selectBatchSize; omega
        let chosen ← chooseRangeAcc choose ready stop hStopLe idx (Array.mkEmpty (stop - idx))
        let eval := mapMaxPrio 8 (fun (k, r, m, c) =>
          (k, r, m, selectOutcomeFast input snapshot k m c)) chosen.val
        have hEvalEq : eval = chosen.val.map (fun (k, r, m, c) =>
            (k, r, m, selectOutcomeFast input snapshot k m c)) :=
          mapMaxPrio_eq 8 _ chosen.val
        have hEvalItems : ∀ (i : Nat) (hi : i < eval.size),
            (eval[i]'hi).2.2.2.1 = auxBlockOutcome snapshot (eval[i]'hi).1 (eval[i]'hi).2.2.1 := by
          intro i hi
          have hi' : i < chosen.val.size := by simpa [hEvalEq] using hi
          have hget : eval[i]'hi =
              ((chosen.val[i]'hi').1, (chosen.val[i]'hi').2.1, (chosen.val[i]'hi').2.2.1,
                selectOutcomeFast input snapshot (chosen.val[i]'hi').1 (chosen.val[i]'hi').2.2.1
                  (chosen.val[i]'hi').2.2.2) := by
            simp only [hEvalEq, Array.getElem_map]
          rw [hget]
          simp only [selectOutcomeFast_eq, selectOutcome_fst, outcome_eq input snapshot fixed]
        let mid ← applyEvalArray snapshot published observe eval hEvalItems 0 acc
        have hMapBack : (eval.extract 0 eval.size).map (fun it => (it.1, it.2.1, it.2.2.1)) =
            ready.extract idx stop := by
          rw [Array.extract_eq_self_of_le (Nat.le_refl _), hEvalEq, Array.map_map]
          simpa [Function.comp_def] using chosen.property
        have hMid : mid.val = applyOriginal snapshot (ready.extract idx stop) acc :=
          hMapBack ▸ mid.property
        let final ← applyWaveBatchedIO input snapshot fixed choose published observe ready stop mid.val
        return ⟨final.val, by
          rw [final.property, hMid]
          unfold applyOriginal
          rw [← Array.foldl_append, Array.extract_append_extract,
            Nat.min_eq_left (Nat.le_of_lt hIdxLtStop), Nat.max_eq_right hStopLe]⟩
    else
      pure ⟨acc, by
        have hemp : ready.extract idx ready.size = #[] := Array.eq_empty_of_size_eq_zero (by simp; omega)
        rw [hemp]; rfl⟩
termination_by idx _ => ready.size - idx

/-- Publication advances once per original row, independently of execution
readiness. The callback sees only the representative, never the live maps.
The final row consumes its snapshot before merging, so a singleton wave can
update the accumulator's maps without copying them. -/
def applyRowsIO (input : FixedInput) (snapshot : CompileEnv) (fixed : input.Matches snapshot)
    (choose : Choose input) (published : Ix.Name → IO Unit) (observe : Disposition → IO Unit) :
    (rows : List (Ix.Name × Ix.Name × Ix.Set Ix.Name)) → (acc : DriverAcc) →
    IO { result : DriverAcc // result = applyRows snapshot rows acc }
  | [], acc => pure ⟨acc, rfl⟩
  | (key, rep, members) :: rest, acc => do
    let candidate ← choose rep
    let selected := selectOutcomeFast input snapshot key members candidate
    observe selected.2
    let next := (applyAuxBlockOutcome acc key members selected.1).1
    published rep
    let res ← applyRowsIO input snapshot fixed choose published observe rest next
    return ⟨res.val, by
      simpa only [applyRows, next, selected, selectOutcomeFast_eq, selectOutcome_fst,
        outcome_eq input snapshot fixed] using res.property⟩

def applyReadyIO (input : FixedInput) (snapshot : CompileEnv) (fixed : input.Matches snapshot)
    (choose : Choose input) (published : Ix.Name → IO Unit) (observe : Disposition → IO Unit)
    (ready : WaveBlocks) (acc : DriverAcc) :
    IO { result : DriverAcc // result = applyOriginal snapshot ready acc } := do
  -- Only worker reads belong in the frozen snapshot. Output-only maps stay
  -- exclusively owned by the accumulator throughout publication.
  let result ← applyWaveBatchedIO input (Ix.Compile.WorkerContext.project snapshot)
    ⟨fixed.1, fixed.2⟩ choose published observe ready 0 acc
  return ⟨result.val, by
    have hEq : ready.extract 0 ready.size = ready := Array.extract_eq_self_of_le (Nat.le_refl _)
    exact result.property.trans (by
      rw [hEq]
      simp only [applyOriginal, WorkerSnapshot.outcome_projected])⟩

/-- Execute one wave via the IO candidate chooser, checking readiness and
sorting the wave once. -/
def foldWaveIO (input : FixedInput) (blocks : Ix.CondensedBlocks) (sched : FoldSchedule)
    (width : Nat) (dbg : Bool) (choose : Choose input) (published : Ix.Name → IO Unit)
    (observe : Disposition → IO Unit)
    (st : FoldState) (fixed : input.Matches st.acc.cenv) :
    IO { result : Except String FoldState // result = foldWave blocks sched width dbg st } := do
  let final := prepareWaveCandidates blocks sched st
  match h : final.1 with
  | some err =>
    return ⟨err, by
      simp only [final] at h
      rw [foldWave_eq_using, foldWaveUsing_eq_split]
      dsimp only
      rw [h]⟩
  | none =>
    if hEmpty : final.2.1.isEmpty then
      return ⟨.error s!"Circular dependency detected: {st.remaining} blocks remaining but none ready", by
        simp only [final] at h hEmpty
        rw [foldWave_eq_using, foldWaveUsing_eq_split]
        dsimp only
        rw [h]
        simp only [hEmpty, ↓reduceIte]⟩
    else
      let sorted := final.2.1.qsort fun a b => nameLtFast a.1 b.1
      have hSorted : sorted = final.2.1.qsort fun a b => Ix.nameCompare a.1 b.1 == .lt := by
        simp only [sorted, nameLtFast_eq]
      let acc := st.acc
      -- finishWave reads only the scheduling fields. Keeping the original
      -- accumulator here would alias every output map during the merge.
      let rest := { st with acc := { cenv := default } }
      let after ← applyReadyIO input acc.cenv fixed choose published observe sorted acc
      return ⟨.ok (finishWave sched rest sorted final.2.2 after.val), by
        change (Except.ok (finishWave sched st sorted final.2.2 after.val) : Except String FoldState) = _
        simp only [final] at h hEmpty
        rw [foldWave_eq_using, foldWaveUsing_eq_split]
        dsimp only
        rw [h]
        simp only [final, hEmpty, Bool.false_eq_true, ↓reduceIte, after.property, applyChunked_eq, acc, hSorted]⟩

def foldWavesIO (input : FixedInput) (blocks : Ix.CondensedBlocks) (sched : FoldSchedule)
    (width : Nat) (dbg : Bool) (choose : Choose input) (published : Ix.Name → IO Unit) :
    (observe : Disposition → IO Unit) →
    (fuel : Nat) → (st : FoldState) → input.Matches st.acc.cenv →
    IO { result : Except String FoldState // result = foldWaves blocks sched width dbg fuel st }
  | _, 0, st, _ => pure ⟨if st.remaining == 0 then .ok st else
      .error s!"Only compiled {blocks.blocks.size - st.remaining}/{blocks.blocks.size} \
blocks - circular dependency?", rfl⟩
  | observe, fuel + 1, st, fixed => do
    if done : st.remaining == 0 then
      return ⟨.ok st, by simp only [foldWaves, done, ↓reduceIte]⟩
    else
      let wave ← foldWaveIO input blocks sched width dbg choose published observe st fixed
      match ran : wave.val with
      | .error message =>
        return ⟨.error message, by
          simp only [foldWaves, done, ← wave.property, ran]
          rfl⟩
      | .ok after =>
        have success : foldWave blocks sched width dbg st = .ok after := wave.property.symm.trans ran
        let result ← foldWavesIO input blocks sched width dbg choose published observe fuel after
          (foldWave_fixed input blocks sched width dbg st after fixed success)
        return ⟨result.val, by
          simp only [foldWaves, done, success]
          exact result.property⟩

end Ix.Compile.ReadyPublication
