import Aiur.Optimized.Compile
import Aiur.Optimized.CheckedLayout
import Aiur.Optimized.Dedup
import Aiur.Modules.Correctness

namespace Aiur.Optimized

/-- Alternative compiler artifact with certified layout, degree bounds, and
deduplication. `Equivalence` and `NativeCorrectness` connect successful compilation
to both integer checkers and the original source evaluation predicate. -/
structure Artifact (F : Type) [Field F] [DecidableEq F] where
  config : Config
  entries : List String
  layouts : List (LaidOutChip F)
  system : Circuit.System F
  representatives : List (String × String)
  unmerged : Circuit.System F
  deduplication : Dedup.Certificate unmerged system representatives entries
  degreeBound : ∀ chip ∈ system.chips,
    chip.stats.maxConstraintDegree ≤ config.maxDegree ∧ chip.stats.maxLookupDegree ≤ 2 ∧ chip.maxLookupGuardDegree ≤ 1

/-- Parallel `List.mapM` for `Except`, backed by `Task.spawn` with deterministic
input-order result collection. Equal to `List.mapM` (`parMapM_eq_mapM`), so
switching `Optimized.compile` preserves every downstream theorem verbatim. -/
def parMapM (f : α → Except ε β) (xs : List α) : Except ε (List β) :=
  (xs.map fun x => Task.spawn (prio := .default) fun _ => f x).mapM (·.get)

theorem parMapM_eq_mapM (f : α → Except ε β) (xs : List α) :
    parMapM f xs = xs.mapM f := by
  unfold parMapM
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, List.mapM_cons, ih]
      rfl

@[nospecialize] def compile [Field F] [DecidableEq F] (program : Program F) (entries : List String)
    (config : Config := {}) : Except String (Artifact F) := do
  if config.maxDegree < 3 then throw "the optimized compiler requires a degree cap of at least three"
  let _ ← (typecheck program).mapError reprStr
  for entry in entries do
    if (program.findFunction? entry).isNone then throw s!"unknown entrypoint {entry}"
    let _ ← (checkEntry program entry).mapError reprStr
  for declaration in program.enums do
    let _ ← (Circuit.checkEnumTags F declaration).mapError reprStr
  let layouts ← parMapM (fun fn => do
    layOut config (← Compiler.function program config fn (entries.contains fn.name)))
    program.functions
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

/-- Per-function compilation validity witness: the function lowers via the certified
`Compiler.function` at some admissible configuration `cfg` (`3 ≤ cfg.maxDegree ≤ maxDegree`)
and is realized by a certified `CheckedLayout` whose `toLaidOutChip` equals `layout`. -/
def FunctionValid [Field F] [DecidableEq F] (program : Program F) (entries : List String)
    (maxDegree : Nat) (fn : Function F) (layout : LaidOutChip F) : Prop :=
  ∃ (cfg : Config) (logical : ScopedChip F) (cl : CheckedLayout logical),
    3 ≤ cfg.maxDegree ∧ cfg.maxDegree ≤ maxDegree ∧
    Compiler.function program cfg fn (entries.contains fn.name) = .ok logical ∧
    cl.toLaidOutChip = layout

/-- What the soundness and completeness proofs need of an optimized artifact:
`program` typechecks with valid enum tags, `entries` match `artifact.entries` and each
names a function of `program`, every function's layout realizes its certified lowering at
some admissible per-chip degree cap (`3 ≤ cfg.maxDegree ≤ artifact.config.maxDegree`), and
`artifact.unmerged` is the unmerged circuit system built from `artifact.layouts`. -/
structure ArtifactValid [Field F] [DecidableEq F] (program : Program F) (entries : List String)
    (artifact : Artifact F) : Prop where
  typechecked : typecheck program = .ok ()
  tags : program.enums.tagsValid F = true
  entries_eq : artifact.entries = entries
  entriesPresent : ∀ name ∈ entries, (program.findFunction? name).isSome = true
  layouts : List.Forall₂ (FunctionValid program entries artifact.config.maxDegree)
    program.functions artifact.layouts
  unmerged : artifact.unmerged = ⟨artifact.layouts.map (·.chip), program.enums, program.tables, program.maps⟩

private theorem forall₂_of_mapM_ok' {f : α → Except ε β} {xs : List α} {ys : List β}
    (mapped : xs.mapM f = .ok ys) : List.Forall₂ (fun x y => f x = .ok y) xs ys := by
  induction xs generalizing ys with
  | nil => simp only [List.mapM_nil] at mapped; cases mapped; exact .nil
  | cons x xs ih =>
      cases hx : f x with
      | error error => simp [hx] at mapped; cases mapped
      | ok y =>
          cases hxs : xs.mapM f with
          | error error => simp [hx, hxs] at mapped; cases mapped
          | ok rest =>
              simp [hx, hxs] at mapped
              cases mapped
              exact .cons hx (ih hxs)

private theorem forIn_yield_ok' {ε α : Type} {f : α → PUnit → Except ε (ForInStep PUnit)} :
    ∀ {items : List α}, forIn items PUnit.unit f = .ok PUnit.unit →
      (∀ x s, f x PUnit.unit = .ok s → s = .yield PUnit.unit) →
      ∀ x ∈ items, ∃ s, f x PUnit.unit = .ok s
  | [], _, _, x, hx => by simp at hx
  | y :: ys, h, yields, x, hx => by
      rw [List.forIn_cons] at h
      cases hy : f y PUnit.unit with
      | error e => simp [hy, bind, Except.bind] at h
      | ok s =>
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨s, hy⟩
          · obtain rfl := yields y s hy
            simp only [hy, bind, Except.bind] at h
            exact forIn_yield_ok' h yields x hx

theorem compile_valid [Field F] [DecidableEq F]
    {program : Program F} {entries : List String} {config : Config} {artifact : Artifact F}
    (compiled : compile program entries config = .ok artifact) :
    ArtifactValid program entries artifact := by
  unfold compile at compiled
  dsimp only at compiled
  split at compiled
  · simp [bind, Except.bind] at compiled
  · rename_i hdeg
    have hdeg3 : 3 ≤ config.maxDegree := by omega
    simp only [pure_bind] at compiled
    obtain ⟨⟨⟩, checked, rest₁⟩ := except_bind_ok.mp compiled
    have htc : typecheck program = .ok () := by
      cases found : typecheck program with
      | error error => simp [found, Except.mapError] at checked
      | ok unit => cases unit; rfl
    obtain ⟨⟨⟩, entryLoop, rest₂⟩ := except_bind_ok.mp rest₁
    have hentries : ∀ name ∈ entries, (program.findFunction? name).isSome = true := by
      intro name entry
      obtain ⟨_, step⟩ := forIn_yield_ok' entryLoop (by
        intro x s h
        split at h
        · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
        · cases e : Except.mapError reprStr (checkEntry program x) <;>
            simp [e, bind, Except.bind, pure, Except.pure] at h
          exact h.symm) name entry
      cases found : program.findFunction? name with
      | some _ => rfl
      | none => simp [found, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at step
    obtain ⟨⟨⟩, tagsLoop, rest₃⟩ := except_bind_ok.mp rest₂
    have htags : program.enums.tagsValid F = true := by
      apply (Declarations.tagsValid_spec program.enums).mpr
      have each := forIn_ok (items := program.enums)
        (action := fun declaration => (Circuit.checkEnumTags F declaration).mapError reprStr) (by
          have combined := congrArg (fun result : Except String PUnit => result >>= fun _ =>
            (pure () : Except String Unit)) tagsLoop
          simpa only [bind, Except.bind, pure, Except.pure] using combined)
      intro declaration member
      have accepted := each declaration member
      cases found : Circuit.checkEnumTags F declaration with
      | error error => simp [found, Except.mapError] at accepted
      | ok unit =>
          unfold Circuit.checkEnumTags at found
          split at found
          · assumption
          · cases found
    obtain ⟨layouts, mapped, rest₄⟩ := except_bind_ok.mp rest₃
    rw [parMapM_eq_mapM] at mapped
    obtain ⟨result, _, rest₅⟩ := except_bind_ok.mp rest₄
    obtain ⟨⟨⟩, _, finished⟩ := except_bind_ok.mp rest₅
    split at finished
    · obtain rfl := except_pure_ok.mp finished
      refine ⟨htc, htags, rfl, hentries, ?_, rfl⟩
      have hfor := forall₂_of_mapM_ok' mapped
      apply hfor.imp
      intro fn layout run
      obtain ⟨logical, lowered, laidOut⟩ := except_bind_ok.mp run
      obtain ⟨cl, hcl⟩ := layOut_checked laidOut
      exact ⟨config, logical, cl, hdeg3, Nat.le_refl _, lowered, hcl⟩
    · cases finished

def Artifact.check [Field F] [DecidableEq F] (compiled : Artifact F) (rom : WireROM F)
    (root : Circuit.Message F) (rows : List (Circuit.Row F)) : Except String Unit := do
  unless compiled.entries.contains root.channel do throw s!"unselected entrypoint {root.channel}"
  (compiled.system.check rom root rows).mapError reprStr

def Artifact.checkMemo [Field F] [DecidableEq F] (compiled : Artifact F) (rom : WireROM F)
    (root : Circuit.Message F) (rows : List (Circuit.WeightedRow F)) : Except String Unit := do
  unless compiled.entries.contains root.channel do throw s!"unselected entrypoint {root.channel}"
  (compiled.system.checkMemo rom root rows).mapError reprStr

variable {F : Type} [Field F] [DecidableEq F]
  {source : Generic.Source F} {entries : List String}

structure GenericArtifact (prepared : Generic.Specialized source entries) where
  inlined : Inlining.Prepared prepared.program prepared.inlineNames entries
  artifact : Artifact F
  config : Config
  valid : ArtifactValid inlined.program entries artifact

def GenericArtifact.system {prepared : Generic.Specialized source entries}
    (compiled : GenericArtifact prepared) : Circuit.System F := compiled.artifact.system

structure ModulesArtifact (prepared : Modules.Prepared (program : Modules.Program F)) where
  specialized : Generic.Specialized prepared.environment.source prepared.entries
  circuit : GenericArtifact specialized

def ModulesArtifact.check {program : Modules.Program F} {prepared : Modules.Prepared program}
    (compiled : ModulesArtifact prepared) (rom : WireROM F) (name : String)
    (args : List (WireValue F)) (result : WireValue F) (rows : List (Circuit.Row F)) : Except String Unit := do
  let some entry := prepared.find? name | throw s!"unselected entrypoint '{name}'"
  compiled.circuit.artifact.check rom ⟨entry.resolved.name, args, result⟩ rows

def ModulesArtifact.checkMemo {program : Modules.Program F} {prepared : Modules.Prepared program}
    (compiled : ModulesArtifact prepared) (rom : WireROM F) (name : String)
    (args : List (WireValue F)) (result : WireValue F) (rows : List (Circuit.WeightedRow F)) : Except String Unit := do
  let some entry := prepared.find? name | throw s!"unselected entrypoint '{name}'"
  compiled.circuit.artifact.checkMemo rom ⟨entry.resolved.name, args, result⟩ rows

end Aiur.Optimized

namespace Aiur.Generic

@[nospecialize] def Specialized.compileOptimized {F : Type} [Field F] [DecidableEq F]
    {source : Source F} {entries : List String}
    (prepared : Specialized source entries) (config : Optimized.Config := {}) :
    Except String (Optimized.GenericArtifact prepared) := do
  let inlined ← Inlining.prepare prepared.program prepared.inlineNames entries
  match compiled : Optimized.compile inlined.program entries config with
  | .error error => throw error
  | .ok artifact => return ⟨inlined, artifact, config, Optimized.compile_valid compiled⟩

end Aiur.Generic

namespace Aiur.Modules

@[nospecialize] def Prepared.compileOptimized {F : Type} [Field F] [DecidableEq F] {program : Program F}
    (prepared : Prepared program) (config : Optimized.Config := {}) :
    Except String (Optimized.ModulesArtifact prepared) := do
  let specialized ← Generic.specialize prepared.environment.source prepared.entries
  return ⟨specialized, ← specialized.compileOptimized config⟩

end Aiur.Modules
