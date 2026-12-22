module

public import Ix.Compile.WorkerReplay
public import Ix.Cert.Compile
import all Ix.CompileDriver
import all Ix.Compile.WorkerReplay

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
  letI : DecidableEq (Ix.Set Ix.Name) := fun left right =>
    withPtrEqDecEq (fun _ _ k _ => k ()) (fun _ _ _ _ => rfl) left right (fun _ => memberSetDec left right)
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

/-- Publication advances once per original row, independently of execution
readiness. The callback sees only the representative, never the live maps.
The final row consumes its snapshot before merging, so a singleton wave can
update the accumulator's maps without copying them. -/
def applyRowsIO (input : FixedInput) (snapshot : CompileEnv) (fixed : input.Matches snapshot)
    (choose : Choose input) (published : Ix.Name → IO Unit) (observe : Disposition → IO Unit) :
    (rows : List (Ix.Name × Ix.Name × Ix.Set Ix.Name)) → (acc : DriverAcc) →
    IO { result : DriverAcc // result = applyRows snapshot rows acc }
  | [], acc => pure ⟨acc, rfl⟩
  | [(key, rep, members)], acc => do
    let candidate ← choose rep
    let selected := selectOutcome input snapshot key members candidate
    observe selected.2
    let next := (applyAuxBlockOutcome acc key members selected.1).1
    published rep
    return ⟨next, by
      simp only [applyRows, next, selected, selectOutcome_fst, outcome_eq input snapshot fixed]⟩
  | (key, rep, members) :: nextRow :: rest, acc => do
    let candidate ← choose rep
    let selected := selectOutcome input snapshot key members candidate
    observe selected.2
    let next := (applyAuxBlockOutcome acc key members selected.1).1
    published rep
    let result ← applyRowsIO input snapshot fixed choose published observe (nextRow :: rest) next
    return ⟨result.val, by
      simpa only [applyRows, next, selected, selectOutcome_fst, outcome_eq input snapshot fixed]
        using result.property⟩

def applyReadyIO (input : FixedInput) (snapshot : CompileEnv) (fixed : input.Matches snapshot)
    (choose : Choose input) (published : Ix.Name → IO Unit) (observe : Disposition → IO Unit)
    (ready : WaveBlocks) (acc : DriverAcc) :
    IO { result : DriverAcc // result = applyOriginal snapshot ready acc } := do
  -- Only worker reads belong in the frozen snapshot. Output-only maps stay
  -- exclusively owned by the accumulator throughout publication.
  let result ← applyRowsIO input (Ix.Compile.WorkerContext.project snapshot)
    ⟨fixed.1, fixed.2⟩ choose published observe ready.toList acc
  return ⟨result.val, by
    simpa only [applyRows_eq, applyOriginal, Array.foldl_toList, WorkerSnapshot.outcome_projected]
      using result.property⟩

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
      let sorted := final.2.1.qsort fun a b => Ix.nameCompare a.1 b.1 == .lt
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
        simp only [final, hEmpty, Bool.false_eq_true, ↓reduceIte, sorted, after.property, applyChunked_eq, acc]⟩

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
