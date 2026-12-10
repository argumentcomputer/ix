import Aiur.Optimized.Compile
import Aiur.Optimized.CheckedLayout
import Aiur.Optimized.Dedup
import Aiur.Modules.Correctness
import Aiur.Generic.Specialize
import Aiur.Generic.Circuit
import Aiur.Inlining.Program

namespace Aiur.Optimized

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
