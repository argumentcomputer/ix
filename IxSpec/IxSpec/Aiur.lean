import Aiur.Optimized.Depth.Grouped

/-!
# Aiur is sound

Aiur is the circuit language and compiler. A program (`Modules.Program F`,
prepared as `Modules.Prepared`) is specialized, inlined, compiled to physical
chips, extended with a certified depth pass (`DepthCertified`), and packed into
a grouped, activated plan (`Grouping.Plan`).

The theorems say that the deployed circuit checker (`plan.checkMemo`) is sound
with respect to the independent source semantics (`prepared.EvalFn` and its
call-depth-bounded counterpart `prepared.EvalFnBounded`): any trace of at most
`2^39` rows accepted by `plan.checkMemo` over a valid ROM yields a genuine
source evaluation whose result represents the decoded circuit output.

Proofs are omitted (`sorry`).
-/

namespace Aiur.Modules

open Circuit Optimized

variable {F : Type} [Field F] [DecidableEq F] {id : String → Except String Nat}

/-- **Headline Aiur soundness (arbitrary field `F`)**: rows accepted by the
grouped, activated memo checker over the certified depth pass of the physical
circuits, with at most `2^39` rows and sufficient field characteristic, give
`Modules.Prepared.EvalFn`. -/
theorem Prepared.depth_grouped_activated_heap_sound {program : Modules.Program F}
    (prepared : Modules.Prepared program) (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config} (certified : Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (plan : Grouping.Plan (Depth.system cfg physical.system) id)
    (activated : plan.WellFormedActivation)
    {external : String} {entry : Modules.Selection program prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {rom : WidthROM F} (valid : rom.Valid)
    {args : List (SourceValue F)} {result : Value F} {wires : List (WireValue F)} {output : WireValue F}
    (signed : Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Message F}
    (rooted : Depth.erase cfg root =
      Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (WeightedRow F)} (bound : rows.length ≤ 2 ^ 39)
    (characteristic : ∀ n : Nat, 0 < n → n ≤ 2 ^ 39 * 2 ^ 24 → (n : F) ≠ 0)
    (checked : plan.checkMemo (Erasure.rawROM rom) root rows = .ok ())
    (arguments : DecodesValues compiled.specialized.program.enums wires (entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result) :
    ∃ value heap, prepared.EvalFn external args value heap ∧
      Represents ((Erasure.typedROM compiled.circuit.system rom).decode compiled.specialized.program.enums)
        heap value result :=
  sorry

/-- **Headline Aiur soundness over Goldilocks**: with at most `k = 24` gap limb
bits (`cfg.bits ≤ 24`) and at most `2^39` rows, the characteristic side
condition is discharged unconditionally. -/
theorem Prepared.depth_grouped_activated_heap_sound_goldilocks
    {program : Modules.Program Library.U32.Goldilocks.F}
    (prepared : Modules.Prepared program) (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config} (certified : Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (plan : Grouping.Plan (Depth.system cfg physical.system) id)
    (activated : plan.WellFormedActivation)
    {external : String} {entry : Modules.Selection program prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {rom : WidthROM Library.U32.Goldilocks.F} (valid : rom.Valid)
    {args : List (SourceValue Library.U32.Goldilocks.F)} {result : Value Library.U32.Goldilocks.F}
    {wires : List (WireValue Library.U32.Goldilocks.F)} {output : WireValue Library.U32.Goldilocks.F}
    (signed : Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Message Library.U32.Goldilocks.F}
    (rooted : Depth.erase cfg root =
      Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (WeightedRow Library.U32.Goldilocks.F)} (bound : rows.length ≤ 2 ^ 39)
    (checked : plan.checkMemo (Erasure.rawROM rom) root rows = .ok ())
    (arguments : DecodesValues compiled.specialized.program.enums wires (entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result) :
    ∃ value heap, prepared.EvalFn external args value heap ∧
      Represents ((Erasure.typedROM compiled.circuit.system rom).decode compiled.specialized.program.enums)
        heap value result :=
  sorry

/-- **Call-depth-bounded Aiur soundness over Goldilocks**: yields an explicit
source evaluation call-depth bound in terms of `rows.length` and the inlining
expansion depth, which `IxCC → Aiur` uses to discharge fuel erasure. -/
theorem Prepared.depth_grouped_activated_heap_sound_bounded_goldilocks
    {program : Modules.Program Library.U32.Goldilocks.F}
    (prepared : Modules.Prepared program) (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config} (certified : Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (plan : Grouping.Plan (Depth.system cfg physical.system) id)
    (activated : plan.WellFormedActivation)
    {external : String} {entry : Modules.Selection program prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {rom : WidthROM Library.U32.Goldilocks.F} (valid : rom.Valid)
    {args : List (SourceValue Library.U32.Goldilocks.F)} {result : Value Library.U32.Goldilocks.F}
    {wires : List (WireValue Library.U32.Goldilocks.F)} {output : WireValue Library.U32.Goldilocks.F}
    (signed : Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Message Library.U32.Goldilocks.F}
    (rooted : Depth.erase cfg root =
      Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (WeightedRow Library.U32.Goldilocks.F)} (bound : rows.length ≤ 2 ^ 39)
    (checked : plan.checkMemo (Erasure.rawROM rom) root rows = .ok ())
    (arguments : DecodesValues compiled.specialized.program.enums wires (entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result) :
    ∃ value heap,
      prepared.EvalFnBounded
        ((rows.length * compiled.circuit.inlined.program.functions.length) *
            (compiled.circuit.inlined.maxExpandDepth + 1) +
          compiled.circuit.inlined.maxExpandDepth)
        external args value heap ∧
      Represents ((Erasure.typedROM compiled.circuit.system rom).decode compiled.specialized.program.enums)
        heap value result :=
  sorry

end Aiur.Modules
