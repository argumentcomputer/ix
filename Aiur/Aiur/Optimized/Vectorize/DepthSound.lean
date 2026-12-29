import Aiur.Optimized.Vectorize.Plan
import Aiur.Optimized.Depth.Grouped

/-!
# Depth + Grouped + Activated + Vectorized End-to-End Soundness

Composes `VectorizedPlan.checkMemo_sound` and `VectorizedPlan.liftWeightedRows_length_le`
from `Aiur.Optimized.Vectorize.Plan` with the depth-grouped headline theorems in
`Aiur.Optimized.Depth.Grouped` (`depth_grouped_activated_heap_sound_goldilocks`,
`depth_grouped_activated_heap_sound_bounded`,
`depth_grouped_activated_heap_sound_bounded_goldilocks`, and
`depth_grouped_activated_heap_sound_certified_bounded`).

Kept separate from `Aiur.Optimized.Vectorize.Plan` so executable trace exporters
(`Aiur.Trace.Export`, `IxCCAiur.Driver`, `IxVM_A`, `MultiStark`) do not depend on the
depth-pass soundness proof stack (`Depth.Grouped`, `Depth.StructuralEndToEndProofs`,
`Depth.StructuralGraph`, `Depth.StructuralMeasure`, `Depth.EndToEnd`).
-/

set_option autoImplicit false

namespace Aiur.Optimized.Vectorize

open Aiur Aiur.Circuit Aiur.Optimized

/-- **Headline End-to-End Depth + Grouped + Activated + Vectorized Goldilocks Soundness:**
any trace accepted by a certified `VectorizedPlan` built over a depth-certified `Grouping.Plan`
with weighted row count `vplan.weightedRowCount rows ≤ 2^39` yields independent Goldilocks
source evaluation `prepared.EvalFn external args value heap` with faithful ROM representation. -/
theorem depth_vectorized_grouped_activated_heap_sound_goldilocks
    {program : Modules.Program Library.U32.Goldilocks.F}
    (prepared : Modules.Prepared program) (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config} (certified : Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    {id : String → Except String Nat}
    (vplan : VectorizedPlan (Depth.system cfg physical.system) id)
    (hvalid : vplan.checkValid = true)
    (activated : vplan.base.WellFormedActivation)
    {external : String} {entry : Modules.Selection program prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {rom : WidthROM Library.U32.Goldilocks.F} (valid : rom.Valid)
    {args : List (SourceValue Library.U32.Goldilocks.F)}
    {result : Value Library.U32.Goldilocks.F}
    {wires : List (WireValue Library.U32.Goldilocks.F)}
    {output : WireValue Library.U32.Goldilocks.F}
    (signed : Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Message Library.U32.Goldilocks.F}
    (rooted : Depth.erase cfg root =
      Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (VecPlanRow Library.U32.Goldilocks.F)}
    (bound : vplan.weightedRowCount rows ≤ 2 ^ 39)
    (checked : vplan.checkMemo (Erasure.rawROM rom) root rows = .ok ())
    (arguments : DecodesValues compiled.specialized.program.enums wires (entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result) :
    ∃ value heap, prepared.EvalFn external args value heap ∧
      Represents ((Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result :=
  prepared.depth_grouped_activated_heap_sound_goldilocks compiled physical certified bits
    vplan.base activated selected valid signed rooted outside
    ((vplan.liftWeightedRows_length_le rows).trans bound)
    (vplan.checkMemo_sound hvalid checked)
    arguments decoded

/-- **Field-Generic Call-Depth-Bounded Vectorized Soundness (with exempt SCCs):**
bounded counterpart of `Modules.Prepared.depth_grouped_activated_heap_sound_bounded` for a
certified `VectorizedPlan`, returning `Generic.OpenSource.EvalFnBounded` with explicit call-depth
bound derived from `vplan.weightedRowCount rows`. -/
theorem depth_vectorized_grouped_activated_heap_sound_bounded
    {F : Type} [Field F] [DecidableEq F]
    {program : Modules.Program F}
    (prepared : Modules.Prepared program) (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config} (certified : Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    {id : String → Except String Nat}
    (vplan : VectorizedPlan (Depth.system cfg physical.system) id)
    (hvalid : vplan.checkValid = true)
    (activated : vplan.base.WellFormedActivation)
    {external : String} {entry : Modules.Selection program prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {rom : WidthROM F} (valid : rom.Valid)
    {args : List (SourceValue F)} {result : Value F}
    {wires : List (WireValue F)} {output : WireValue F}
    (signed : Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Message F}
    (rooted : Depth.erase cfg root =
      Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (VecPlanRow F)} {N : Nat}
    (bound : vplan.weightedRowCount rows ≤ N)
    (characteristic : ∀ n : Nat, 0 < n → n ≤ N * 2 ^ 24 → (n : F) ≠ 0)
    (checked : vplan.checkMemo (Erasure.rawROM rom) root rows = .ok ())
    (arguments : DecodesValues compiled.specialized.program.enums wires (entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result) :
    ∃ value heap,
      Generic.OpenSource.EvalFnBounded prepared.environment.source.world
        ((vplan.weightedRowCount rows * compiled.circuit.inlined.program.functions.length) *
            (compiled.circuit.inlined.maxExpandDepth + 1) +
          compiled.circuit.inlined.maxExpandDepth)
        entry.resolved.name args [] value heap ∧
      Represents ((Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result := by
  have hlen : (vplan.liftWeightedRows rows).length ≤ vplan.weightedRowCount rows :=
    vplan.liftWeightedRows_length_le rows
  obtain ⟨value, heap, ⟨entry', hfind', heval⟩, hrep⟩ :=
    prepared.depth_grouped_activated_heap_sound_bounded compiled physical certified bits
      vplan.base activated selected valid signed rooted outside
      (hlen.trans bound) characteristic
      (vplan.checkMemo_sound hvalid checked)
      arguments decoded
  have hentryEq : entry' = entry := Option.some.inj (hfind'.symm.trans selected)
  subst hentryEq
  have hdepthLe :
      ((vplan.liftWeightedRows rows).length * compiled.circuit.inlined.program.functions.length) *
          (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth ≤
      (vplan.weightedRowCount rows * compiled.circuit.inlined.program.functions.length) *
          (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth :=
    Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlen)) _
  exact ⟨value, heap, heval.mono hdepthLe, hrep⟩

/-- **Headline Call-Depth-Bounded End-to-End Depth + Grouped + Activated + Vectorized Goldilocks
Soundness:** bounded counterpart of `depth_vectorized_grouped_activated_heap_sound_goldilocks`
composing `prepared.depth_grouped_activated_heap_sound_bounded_goldilocks`,
`vplan.liftWeightedRows_length_le`, and `vplan.checkMemo_sound`, returning
`Generic.OpenSource.EvalFnBounded` with explicit call-depth bound derived from
`vplan.weightedRowCount rows`. -/
theorem depth_vectorized_grouped_activated_heap_sound_bounded_goldilocks
    {program : Modules.Program Library.U32.Goldilocks.F}
    (prepared : Modules.Prepared program) (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config} (certified : Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    {id : String → Except String Nat}
    (vplan : VectorizedPlan (Depth.system cfg physical.system) id)
    (hvalid : vplan.checkValid = true)
    (activated : vplan.base.WellFormedActivation)
    {external : String} {entry : Modules.Selection program prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {rom : WidthROM Library.U32.Goldilocks.F} (valid : rom.Valid)
    {args : List (SourceValue Library.U32.Goldilocks.F)}
    {result : Value Library.U32.Goldilocks.F}
    {wires : List (WireValue Library.U32.Goldilocks.F)}
    {output : WireValue Library.U32.Goldilocks.F}
    (signed : Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Message Library.U32.Goldilocks.F}
    (rooted : Depth.erase cfg root =
      Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (VecPlanRow Library.U32.Goldilocks.F)}
    (bound : vplan.weightedRowCount rows ≤ 2 ^ 39)
    (checked : vplan.checkMemo (Erasure.rawROM rom) root rows = .ok ())
    (arguments : DecodesValues compiled.specialized.program.enums wires (entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result) :
    ∃ value heap,
      Generic.OpenSource.EvalFnBounded prepared.environment.source.world
        ((vplan.weightedRowCount rows * compiled.circuit.inlined.program.functions.length) *
            (compiled.circuit.inlined.maxExpandDepth + 1) +
          compiled.circuit.inlined.maxExpandDepth)
        entry.resolved.name args [] value heap ∧
      Represents ((Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result := by
  have hlen : (vplan.liftWeightedRows rows).length ≤ vplan.weightedRowCount rows :=
    vplan.liftWeightedRows_length_le rows
  obtain ⟨value, heap, ⟨entry', hfind', heval⟩, hrep⟩ :=
    prepared.depth_grouped_activated_heap_sound_bounded_goldilocks compiled physical certified bits
      vplan.base activated selected valid signed rooted outside
      (hlen.trans bound)
      (vplan.checkMemo_sound hvalid checked)
      arguments decoded
  have hentryEq : entry' = entry := Option.some.inj (hfind'.symm.trans selected)
  subst hentryEq
  have hdepthLe :
      ((vplan.liftWeightedRows rows).length * compiled.circuit.inlined.program.functions.length) *
          (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth ≤
      (vplan.weightedRowCount rows * compiled.circuit.inlined.program.functions.length) *
          (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth :=
    Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlen)) _
  exact ⟨value, heap, heval.mono hdepthLe, hrep⟩

/-- **Field-Generic Call-Depth-Bounded Vectorized Soundness (no exempt SCCs, `Depth.Certified`):**
any trace accepted by a certified `VectorizedPlan` over a `Depth.Certified` grouped plan for any
field `F` yields `Generic.OpenSource.EvalFnBounded` with explicit call-depth bound
`vplan.weightedRowCount rows * (compiled.circuit.inlined.maxExpandDepth + 1) + compiled.circuit.inlined.maxExpandDepth`. -/
theorem depth_vectorized_grouped_activated_heap_sound_certified_bounded
    {F : Type} [Field F] [DecidableEq F]
    {program : Modules.Program F}
    (prepared : Modules.Prepared program) (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config} (certified : Depth.Certified cfg physical.system)
    {id : String → Except String Nat}
    (vplan : VectorizedPlan (Depth.system cfg physical.system) id)
    (hvalid : vplan.checkValid = true)
    (activated : vplan.base.WellFormedActivation)
    {external : String} {entry : Modules.Selection program prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {rom : WidthROM F} (valid : rom.Valid)
    {args : List (SourceValue F)} {result : Value F}
    {wires : List (WireValue F)} {output : WireValue F}
    (signed : Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Message F}
    (rooted : Depth.erase cfg root =
      Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (VecPlanRow F)} {N : Nat}
    (bound : vplan.weightedRowCount rows ≤ N)
    (characteristic : ∀ n : Nat, 0 < n → n ≤ N * 2 ^ cfg.bits → (n : F) ≠ 0)
    (checked : vplan.checkMemo (Erasure.rawROM rom) root rows = .ok ())
    (arguments : DecodesValues compiled.specialized.program.enums wires (entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result) :
    ∃ value heap,
      Generic.OpenSource.EvalFnBounded prepared.environment.source.world
        (vplan.weightedRowCount rows * (compiled.circuit.inlined.maxExpandDepth + 1) +
          compiled.circuit.inlined.maxExpandDepth)
        entry.resolved.name args [] value heap ∧
      Represents ((Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result := by
  have hlen : (vplan.liftWeightedRows rows).length ≤ vplan.weightedRowCount rows :=
    vplan.liftWeightedRows_length_le rows
  obtain ⟨value, heap, ⟨entry', hfind', heval⟩, hrep⟩ :=
    prepared.depth_grouped_activated_heap_sound_certified_bounded compiled physical certified
      vplan.base activated selected valid signed rooted outside
      (hlen.trans bound) characteristic
      (vplan.checkMemo_sound hvalid checked)
      arguments decoded
  have hentryEq : entry' = entry := Option.some.inj (hfind'.symm.trans selected)
  subst hentryEq
  have hdepthLe :
      (vplan.liftWeightedRows rows).length * (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth ≤
      vplan.weightedRowCount rows * (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) _
  exact ⟨value, heap, heval.mono hdepthLe, hrep⟩

/-- info: 'Aiur.Optimized.Vectorize.depth_vectorized_grouped_activated_heap_sound_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms depth_vectorized_grouped_activated_heap_sound_goldilocks

/-- info: 'Aiur.Optimized.Vectorize.depth_vectorized_grouped_activated_heap_sound_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms depth_vectorized_grouped_activated_heap_sound_bounded

/-- info: 'Aiur.Optimized.Vectorize.depth_vectorized_grouped_activated_heap_sound_bounded_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms depth_vectorized_grouped_activated_heap_sound_bounded_goldilocks

/-- info: 'Aiur.Optimized.Vectorize.depth_vectorized_grouped_activated_heap_sound_certified_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms depth_vectorized_grouped_activated_heap_sound_certified_bounded

end Aiur.Optimized.Vectorize
