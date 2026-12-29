import Aiur.Optimized.Depth.Structural
import Aiur.Optimized.Physical
import Aiur.Optimized.EndToEnd

/-!
# Depth certificate of compiled physical circuits

`Prepared.DepthCertified` is the certificate of the physical circuits of a compiled program,
`Prepared.checkDepthPlan` its executable exporter check, and `Prepared.checkDepthPlan_sound`
extracts the certificate from the executable check. The memo-graph soundness proofs
(`Prepared.structural_memo_sound`, `Prepared.depth_checkMemo_sound`) live in
`Aiur.Optimized.Depth.StructuralEndToEndProofs`.
-/

namespace Aiur.Optimized.Physical

open Circuit

variable {F : Type} [Field F] [DecidableEq F]

variable {source : Generic.Source F} {entries : List String}
  {specialized : Generic.Specialized source entries} {id : String → Except String Nat}

/-- The depth certificate of the physical circuits of a compiled program: the circuit half
(`Depth.Structural.certify`), and the source half (`Depth.Structural.check`) for some measures
of the functions compiled to circuits without a depth word. -/
def Prepared.DepthCertified (compiled : GenericArtifact specialized)
    (prepared : Prepared compiled.artifact) (cfg : Depth.Config) : Prop :=
  Depth.Structural.certify cfg prepared.system = true ∧
    ∃ measures, Depth.Structural.check cfg compiled.inlined.program prepared.representative
      measures = true

/-- Executable exporter certificate of a depth-grouped plan over the physical circuits compiled
from `program`: both halves of the depth certificate with the given measures, `cfg.bits ≤ 24`,
and `plan.WellFormedActivation`. -/
def Prepared.checkDepthPlan (program : Program F) {artifact : Artifact F}
    (prepared : Prepared artifact) (cfg : Depth.Config) (measures : Depth.Structural.Plan)
    (plan : Grouping.Plan (Depth.system cfg prepared.system) id) : Bool :=
  Depth.Structural.certify cfg prepared.system &&
    Depth.Structural.check cfg program prepared.representative measures &&
    decide (cfg.bits ≤ 24) && plan.checkWellFormedActivation

theorem Prepared.checkDepthPlan_iff (program : Program F) {artifact : Artifact F}
    (prepared : Prepared artifact) (cfg : Depth.Config) (measures : Depth.Structural.Plan)
    (plan : Grouping.Plan (Depth.system cfg prepared.system) id) :
    prepared.checkDepthPlan program cfg measures plan = true ↔
      (Depth.Structural.certify cfg prepared.system = true ∧
        Depth.Structural.check cfg program prepared.representative measures = true) ∧
      cfg.bits ≤ 24 ∧ plan.WellFormedActivation := by
  simp [Prepared.checkDepthPlan, Grouping.Plan.checkWellFormedActivation_iff, and_assoc]

/-- The exporter certificate over the program a `GenericArtifact` compiles gives its depth
certificate. -/
theorem Prepared.checkDepthPlan_sound {compiled : GenericArtifact specialized}
    {prepared : Prepared compiled.artifact} {cfg : Depth.Config}
    {measures : Depth.Structural.Plan}
    {plan : Grouping.Plan (Depth.system cfg prepared.system) id}
    (checked : prepared.checkDepthPlan compiled.inlined.program cfg measures plan = true) :
    Prepared.DepthCertified compiled prepared cfg ∧ cfg.bits ≤ 24 ∧ plan.WellFormedActivation := by
  obtain ⟨⟨certified, source⟩, bits, activated⟩ :=
    (prepared.checkDepthPlan_iff compiled.inlined.program cfg measures plan).mp checked
  exact ⟨⟨certified, measures, source⟩, bits, activated⟩


end Aiur.Optimized.Physical
