import Aiur.Optimized.Program

/-! Parallel evaluation of the certified optimized compiler for exporters.
`Optimized.compile` lays out every function independently before
deduplicating the system. `compileParallel` evaluates those layouts on
separate tasks and is proven equal to `Optimized.compile`, so it yields the
same certified artifact. -/
namespace Aiur.Trace
open Optimized

/-- `List.mapM` in `Except`, with every element evaluated on its own task.
Results and the first error in list order are those of `List.mapM`. -/
def _root_.List.parMapM {α β ε : Type} (xs : List α) (f : α → Except ε β) : Except ε (List β) :=
  (xs.map fun x => Task.spawn fun _ => f x).mapM Task.get

theorem _root_.List.parMapM_eq {α β ε : Type} (xs : List α) (f : α → Except ε β) :
    xs.parMapM f = xs.mapM f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.parMapM, List.map_cons, List.mapM_cons] at ih ⊢
      rw [ih]
      rfl

variable {F : Type} [Field F] [DecidableEq F]

/-- `compileParallel` reusing an already-proved `typecheck program = .ok ()`,
avoiding redundant re-validation of large static tables. -/
@[nospecialize] def compileParallelChecked (program : Program F) (_htc : typecheck program = .ok ())
    (entries : List String) (config : Config := {}) : Except String (Artifact F) := do
  if config.maxDegree < 3 then throw "the optimized compiler requires a degree cap of at least three"
  for entry in entries do
    if (program.findFunction? entry).isNone then throw s!"unknown entrypoint {entry}"
    let _ ← (checkEntry program entry).mapError reprStr
  for declaration in program.enums do
    let _ ← (Circuit.checkEnumTags F declaration).mapError reprStr
  let layouts ← program.functions.parMapM fun fn => do
    layOut config (← Optimized.Compiler.function program config fn (entries.contains fn.name))
  let initial : Circuit.System F := ⟨layouts.map (·.chip), program.enums, program.tables, program.maps⟩
  let deduplicate : Except String (Dedup.CheckedResult initial entries) := if config.deduplicate then Dedup.run initial entries
    else Dedup.certify initial entries (Dedup.identity initial)
  let result ← deduplicate
  let _ ← (Circuit.checkChips [] result.system.chips).mapError reprStr
  if h : result.system.chips.all (fun chip => decide
      (chip.stats.maxConstraintDegree ≤ config.maxDegree ∧ chip.stats.maxLookupDegree ≤ 2 ∧ chip.maxLookupGuardDegree ≤ 1)) = true then
    return {
      config, entries, layouts, system := result.system, representatives := result.representatives
      unmerged := initial
      deduplication := result.certificate
      degreeBound := by
        intro chip member
        exact of_decide_eq_true (List.all_eq_true.mp h chip member)
    }
  else throw "optimized degree bound failed"

/-- `Optimized.compile` with the per-function layouts evaluated in parallel. -/
@[nospecialize] def compileParallel (program : Program F) (entries : List String)
    (config : Config := {}) : Except String (Artifact F) := do
  if config.maxDegree < 3 then throw "the optimized compiler requires a degree cap of at least three"
  match htc : typecheck program with
  | .error e => throw (reprStr e)
  | .ok () => compileParallelChecked program htc entries config

theorem compileParallelChecked_eq (program : Program F) (htc : typecheck program = .ok ())
    (entries : List String) (config : Config) :
    compileParallelChecked program htc entries config = compile program entries config := by
  unfold compileParallelChecked compile
  by_cases hdeg : config.maxDegree < 3
  · simp [hdeg, bind, Except.bind]
  · simp only [hdeg, ↓reduceIte, htc, Except.mapError, bind, Except.bind, pure, Except.pure,
      List.parMapM_eq, Optimized.parMapM_eq_mapM]

theorem compileParallel_eq (program : Program F) (entries : List String) (config : Config) :
    compileParallel program entries config = compile program entries config := by
  unfold compileParallel compile
  by_cases hdeg : config.maxDegree < 3
  · simp [hdeg, bind, Except.bind]
  · simp only [hdeg, ↓reduceIte, bind, Except.bind, pure, Except.pure]
    split
    · next e herr => simp [herr, Except.mapError, throw, throwThe, MonadExceptOf.throw]
    · next htc =>
        simpa [compile, hdeg, htc, Except.mapError, bind, Except.bind, pure, Except.pure] using
          compileParallelChecked_eq program htc entries config

end Aiur.Trace
