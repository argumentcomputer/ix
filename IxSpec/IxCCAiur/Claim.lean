import Aiur.Optimized.Depth.Grouped
import IxCCAiur.Lower
import IxCCAiur.World
import IxCCAiur.Compose
import IxCC.Recheck.RunFir

set_option autoImplicit false

namespace IxCC.AiurBackend.Claim

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower

/-- The field of the proof system (Goldilocks). -/
abbrev G := Aiur.Library.U32.Goldilocks.F

/-- **A claim the Aiur circuit checker accepts**: for the prepared program,
the call of the lowered entry `Prog::main<i>` on `args` with public result
`result`.

Bundles the hypotheses of
`Aiur.Modules.Prepared.depth_grouped_activated_heap_sound_goldilocks` with the
entry named as `Prog::main<i>`. -/
def Accepted {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (i : Nat) (args : List (SourceValue G)) (result : Aiur.Value G) : Prop :=
  ∃ (id : String → Except String Nat)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    (dcfg : Aiur.Optimized.Depth.Config)
    (plan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (external : String)
    (entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances)
    (rom : Aiur.WidthROM G)
    (wires : List (Aiur.WireValue G)) (output : Aiur.WireValue G)
    (root : Aiur.Circuit.Message G)
    (rows : List (Aiur.Circuit.WeightedRow G)),
    Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg ∧
    dcfg.bits ≤ 24 ∧
    plan.WellFormedActivation ∧
    prepared.find? external = some entry ∧
    entry.resolved.name = qualified (entryName i) ∧
    rom.Valid ∧
    Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ ∧
    Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system
        ⟨entry.resolved.name, wires, output⟩ ∧
    root.channel ∉ dcfg.names ∧
    rows.length ≤ 2 ^ 39 ∧
    plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok () ∧
    Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args) ∧
    output.decode compiled.specialized.program.enums = some result

end IxCC.AiurBackend.Claim
