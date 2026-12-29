import Aiur.Optimized.Depth.EndToEnd
import Aiur.Optimized.Depth.StructuralEndToEnd
import Aiur.Optimized.Depth.StructuralEndToEndProofs
import Aiur.Optimized.Grouping.Memo
import Aiur.Library.U32.Goldilocks

/-!
# Headline soundness from the grouped, activated memo checker

The deployed circuits are the grouped, activated plan over the depth pass of
the physical circuits: `Grouping.Plan (Depth.system cfg physical.system) id`.
Acceptance of `Plan.checkMemo` over that plan, the certified depth
configuration (`Physical.Prepared.DepthCertified`, at most 24 gap limb bits)
and the row bound `rows.length ≤ 2^39` give the independent source evaluation
predicate. These theorems replace the hypothesis
`derived : plan.ActivatedDerives …` of `Modules.Prepared.grouped_activated_heap_sound`;
no finite derivation and no acyclicity is assumed.

Chain: `Plan.checkMemo_graph` (transport through activation and grouping, one
row node per row) → `Physical.Prepared.structural_memo_sound` (row bound: the
calls between rows with store provenance are well-founded, by depth words or
by the checked measures of exempt SCCs) → `Physical.Prepared.native_heap_sound`
(dedup, erasure, compilation, inlining, specialization).

`Depth.plan_checkMemo_sound` is the same step for any system under the
certificate with no exempt SCC (`Depth.Certified`): `Depth.acyclic` →
`derives_of_acyclic` → `Depth.derives_erase`.
-/

namespace Aiur.Optimized.Depth

open Circuit

variable {F : Type} [Field F] [DecidableEq F] {cfg : Config} {source : System F} {rom : WireROM F}
variable {id : String → Except String Nat}

/-- The plan checker over the certified depth system and the row bound give a
finite derivation of the erased root in the source system. -/
theorem plan_checkMemo_sound (certified : Certified cfg source)
    (plan : Grouping.Plan (system cfg source) id) (activated : plan.WellFormedActivation)
    {root : Message F} {rows : List (WeightedRow F)} {N : Nat} (bound : rows.length ≤ N)
    (characteristic : ∀ n : Nat, 0 < n → n ≤ N * 2 ^ cfg.bits → (n : F) ≠ 0)
    (checked : plan.checkMemo rom root rows = .ok ()) (outside : root.channel ∉ cfg.names) :
    Derives source rom (erase cfg root) := by
  obtain ⟨graph, card⟩ := Grouping.Plan.checkMemo_graph activated checked
  exact derives_erase certified.facts
    (graph.derives_of_acyclic (acyclic certified.facts graph (card.trans bound) characteristic))
    outside

/-- Height-bounded counterpart of `plan_checkMemo_sound`: the erased derivation has
height at most `rows.length`. -/
theorem plan_checkMemo_sound_bounded (certified : Certified cfg source)
    (plan : Grouping.Plan (system cfg source) id) (activated : plan.WellFormedActivation)
    {root : Message F} {rows : List (WeightedRow F)} {N : Nat} (bound : rows.length ≤ N)
    (characteristic : ∀ n : Nat, 0 < n → n ≤ N * 2 ^ cfg.bits → (n : F) ≠ 0)
    (checked : plan.checkMemo rom root rows = .ok ()) (outside : root.channel ∉ cfg.names) :
    DerivesBounded source rom rows.length (erase cfg root) := by
  obtain ⟨graph, card⟩ := Grouping.Plan.checkMemo_graph activated checked
  exact derives_erase_bounded certified.facts
    ((graph.derives_bounded_of_acyclic
      (acyclic certified.facts graph (card.trans bound) characteristic)).mono card)
    outside

/-- The row bound with at most `k = 24` limb bits fits Goldilocks. -/
theorem goldilocks_bound (bits : cfg.bits ≤ 24) :
    ∀ n : Nat, 0 < n → n ≤ 2 ^ 39 * 2 ^ cfg.bits → (n : Library.U32.Goldilocks.F) ≠ 0 := by
  intro n positive small
  exact goldilocks_characteristic n positive
    (small.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) bits)))

/-- Combined executable exporter certificate for a Goldilocks depth-grouped plan:
verifies `Depth.Certified`, `cfg.bits ≤ 24`, and `plan.WellFormedActivation`. -/
def checkGoldilocksPlan (cfg : Config) (source : System F)
    (plan : Grouping.Plan (system cfg source) id) : Bool :=
  checkGoldilocks cfg source && plan.checkWellFormedActivation

theorem checkGoldilocksPlan_iff (cfg : Config) (source : System F)
    (plan : Grouping.Plan (system cfg source) id) :
    checkGoldilocksPlan cfg source plan = true ↔
      Certified cfg source ∧ cfg.bits ≤ 24 ∧ plan.WellFormedActivation := by
  simp [checkGoldilocksPlan, checkGoldilocks_iff, Grouping.Plan.checkWellFormedActivation_iff,
    and_assoc]

theorem checkGoldilocksPlan_sound {cfg : Config} {source : System F}
    {plan : Grouping.Plan (system cfg source) id}
    (checked : checkGoldilocksPlan cfg source plan = true) :
    Certified cfg source ∧ cfg.bits ≤ 24 ∧ plan.WellFormedActivation :=
  (checkGoldilocksPlan_iff cfg source plan).mp checked

end Aiur.Optimized.Depth

namespace Aiur.Optimized.Physical

open Circuit

variable {F : Type} [Field F] [DecidableEq F] {id : String → Except String Nat}

/-- Source evaluation from rows accepted by the grouped, activated memo checker
over the certified depth pass, with at most `2^39` rows. -/
theorem Prepared.depth_grouped_activated_heap_sound {source : Generic.Source F}
    {entries : List String} {specialized : Generic.Specialized source entries}
    (compiled : GenericArtifact specialized) (prepared : Prepared compiled.artifact)
    {cfg : Depth.Config} (certified : Prepared.DepthCertified compiled prepared cfg)
    (bits : cfg.bits ≤ 24)
    (plan : Grouping.Plan (Depth.system cfg prepared.system) id)
    (activated : plan.WellFormedActivation)
    {name : String} (entry : name ∈ entries) {rom : WidthROM F} (valid : rom.Valid)
    {args : List (SourceValue F)} {result : Value F} {wires : List (WireValue F)} {output : WireValue F}
    (signed : Erasure.Signed compiled.system ⟨name, wires, output⟩)
    {root : Message F}
    (rooted : Depth.erase cfg root = Erasure.message compiled.system ⟨name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (WeightedRow F)} (bound : rows.length ≤ 2 ^ 39)
    (characteristic : ∀ n : Nat, 0 < n → n ≤ 2 ^ 39 * 2 ^ 24 → (n : F) ≠ 0)
    (checked : plan.checkMemo (Erasure.rawROM rom) root rows = .ok ())
    (arguments : DecodesValues specialized.program.enums wires (entryValues args))
    (decoded : output.decode specialized.program.enums = some result) :
    ∃ value heap, Generic.SourceSemantics.EvalFn source.world name args [] value heap ∧
      Represents ((Erasure.typedROM compiled.system rom).decode specialized.program.enums)
        heap value result :=
  prepared.native_heap_sound compiled entry valid signed
    (prepared.depth_checkMemo_sound compiled certified bits plan activated entry valid signed rooted
      outside bound characteristic checked)
    arguments decoded

/-- Source evaluation from rows accepted by the grouped, activated memo checker
over the certified depth pass with no exempt SCC (`Depth.Certified`), with at
most `2^39` rows. -/
theorem Prepared.depth_grouped_activated_heap_sound_certified {source : Generic.Source F}
    {entries : List String} {specialized : Generic.Specialized source entries}
    (compiled : GenericArtifact specialized) (prepared : Prepared compiled.artifact)
    {cfg : Depth.Config} (certified : Depth.Certified cfg prepared.system)
    (plan : Grouping.Plan (Depth.system cfg prepared.system) id)
    (activated : plan.WellFormedActivation)
    {name : String} (entry : name ∈ entries) {rom : WidthROM F} (valid : rom.Valid)
    {args : List (SourceValue F)} {result : Value F} {wires : List (WireValue F)} {output : WireValue F}
    (signed : Erasure.Signed compiled.system ⟨name, wires, output⟩)
    {root : Message F}
    (rooted : Depth.erase cfg root = Erasure.message compiled.system ⟨name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (WeightedRow F)} (bound : rows.length ≤ 2 ^ 39)
    (characteristic : ∀ n : Nat, 0 < n → n ≤ 2 ^ 39 * 2 ^ cfg.bits → (n : F) ≠ 0)
    (checked : plan.checkMemo (Erasure.rawROM rom) root rows = .ok ())
    (arguments : DecodesValues specialized.program.enums wires (entryValues args))
    (decoded : output.decode specialized.program.enums = some result) :
    ∃ value heap, Generic.SourceSemantics.EvalFn source.world name args [] value heap ∧
      Represents ((Erasure.typedROM compiled.system rom).decode specialized.program.enums)
        heap value result :=
  prepared.native_heap_sound compiled entry valid signed
    (rooted ▸ Depth.plan_checkMemo_sound certified plan activated bound characteristic checked outside)
    arguments decoded

/-- Call-depth-bounded counterpart of `depth_grouped_activated_heap_sound_certified`:
an accepted memo run with `rows.length ≤ N` over a `Depth.Certified` grouped plan yields
a source evaluation of call depth at most
`rows.length * (compiled.inlined.maxExpandDepth + 1) + compiled.inlined.maxExpandDepth`
(equal to `rows.length` when no mandatory inlining occurred). -/
theorem Prepared.depth_grouped_activated_heap_sound_certified_bounded {source : Generic.Source F}
    {entries : List String} {specialized : Generic.Specialized source entries}
    (compiled : GenericArtifact specialized) (prepared : Prepared compiled.artifact)
    {cfg : Depth.Config} (certified : Depth.Certified cfg prepared.system)
    (plan : Grouping.Plan (Depth.system cfg prepared.system) id)
    (activated : plan.WellFormedActivation)
    {name : String} (entry : name ∈ entries) {rom : WidthROM F} (valid : rom.Valid)
    {args : List (SourceValue F)} {result : Value F} {wires : List (WireValue F)} {output : WireValue F}
    (signed : Erasure.Signed compiled.system ⟨name, wires, output⟩)
    {root : Message F}
    (rooted : Depth.erase cfg root = Erasure.message compiled.system ⟨name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (WeightedRow F)} {N : Nat} (bound : rows.length ≤ N)
    (characteristic : ∀ n : Nat, 0 < n → n ≤ N * 2 ^ cfg.bits → (n : F) ≠ 0)
    (checked : plan.checkMemo (Erasure.rawROM rom) root rows = .ok ())
    (arguments : DecodesValues specialized.program.enums wires (entryValues args))
    (decoded : output.decode specialized.program.enums = some result) :
    ∃ value heap,
      Generic.OpenSource.EvalFnBounded source.world
        (rows.length * (compiled.inlined.maxExpandDepth + 1) + compiled.inlined.maxExpandDepth)
        name args [] value heap ∧
      Represents ((Erasure.typedROM compiled.system rom).decode specialized.program.enums)
        heap value result :=
  prepared.native_heap_sound_bounded compiled entry valid signed
    (rooted ▸ Depth.plan_checkMemo_sound_bounded certified plan activated bound characteristic checked outside)
    arguments decoded

/-- Call-depth-bounded counterpart of `depth_grouped_activated_heap_sound` for the deployed
`Prepared.DepthCertified` certificate (with exempt SCCs): yields a source evaluation of call depth
at most `(rows.length * compiled.inlined.program.functions.length) * (compiled.inlined.maxExpandDepth + 1) + compiled.inlined.maxExpandDepth`. -/
theorem Prepared.depth_grouped_activated_heap_sound_bounded {source : Generic.Source F}
    {entries : List String} {specialized : Generic.Specialized source entries}
    (compiled : GenericArtifact specialized) (prepared : Prepared compiled.artifact)
    {cfg : Depth.Config} (certified : Prepared.DepthCertified compiled prepared cfg)
    (bits : cfg.bits ≤ 24)
    (plan : Grouping.Plan (Depth.system cfg prepared.system) id)
    (activated : plan.WellFormedActivation)
    {name : String} (entry : name ∈ entries) {rom : WidthROM F} (valid : rom.Valid)
    {args : List (SourceValue F)} {result : Value F} {wires : List (WireValue F)} {output : WireValue F}
    (signed : Erasure.Signed compiled.system ⟨name, wires, output⟩)
    {root : Message F}
    (rooted : Depth.erase cfg root = Erasure.message compiled.system ⟨name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (WeightedRow F)} {N : Nat} (bound : rows.length ≤ N)
    (characteristic : ∀ n : Nat, 0 < n → n ≤ N * 2 ^ 24 → (n : F) ≠ 0)
    (checked : plan.checkMemo (Erasure.rawROM rom) root rows = .ok ())
    (arguments : DecodesValues specialized.program.enums wires (entryValues args))
    (decoded : output.decode specialized.program.enums = some result) :
    ∃ value heap,
      Generic.OpenSource.EvalFnBounded source.world
        ((rows.length * compiled.inlined.program.functions.length) *
            (compiled.inlined.maxExpandDepth + 1) +
          compiled.inlined.maxExpandDepth)
        name args [] value heap ∧
      Represents ((Erasure.typedROM compiled.system rom).decode specialized.program.enums)
        heap value result :=
  compiled.heap_sound_of_romEvalCallN entry (rom.toWireROM_valid valid _ _)
    (prepared.depth_checkMemo_sound_bounded compiled certified bits plan activated entry valid
      signed rooted outside bound characteristic checked arguments decoded)

end Aiur.Optimized.Physical

namespace Aiur.Modules

open Circuit Optimized

variable {F : Type} [Field F] [DecidableEq F] {id : String → Except String Nat}

/-- The headline theorem without the derivation hypothesis: rows accepted by the
grouped, activated memo checker over the certified depth pass of the physical
circuits, with at most `2^39` rows, give `Modules.Prepared.EvalFn`. The STARK
side is trusted to deliver exactly such rows (see `Optimized.EndToEnd`). -/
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
  compiled.physical_heap_sound physical selected valid signed
    (physical.depth_checkMemo_sound compiled.circuit certified bits plan activated
      (Modules.Prepared.entry_mem selected) valid signed rooted outside bound characteristic checked)
    arguments decoded

/-- The same over Goldilocks with at most `k = 24` limb bits (`cfg.bits ≤ 24`: the exporter
uses `[16, 8]`, or no limbs when the plan has no gap slot): the characteristic side condition
is discharged. -/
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
  prepared.depth_grouped_activated_heap_sound compiled physical certified bits plan activated selected
    valid signed rooted outside bound Depth.goldilocks_characteristic checked arguments decoded

/-- Call-depth-bounded counterpart of `Modules.Prepared.EvalFn`. -/
def Prepared.EvalFnBounded {program : Modules.Program F} (p : Modules.Prepared program)
    (d : Nat) (name : String) (args : List (SourceValue F))
    (value : SourceValue F) (heap : Heap F) : Prop :=
  ∃ entry, p.find? name = some entry ∧
    Generic.OpenSource.EvalFnBounded p.environment.source.world d entry.resolved.name args [] value heap

/-- Call-depth-bounded module-level soundness for rows accepted by a `Depth.Certified`
grouped, activated plan: the source evaluation call depth is bounded explicitly by
`rows.length * (compiled.circuit.inlined.maxExpandDepth + 1) + compiled.circuit.inlined.maxExpandDepth`. -/
theorem Prepared.depth_grouped_activated_heap_sound_certified_bounded
    {program : Modules.Program F}
    (prepared : Modules.Prepared program) (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config} (certified : Depth.Certified cfg physical.system)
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
    {rows : List (WeightedRow F)} {N : Nat} (bound : rows.length ≤ N)
    (characteristic : ∀ n : Nat, 0 < n → n ≤ N * 2 ^ cfg.bits → (n : F) ≠ 0)
    (checked : plan.checkMemo (Erasure.rawROM rom) root rows = .ok ())
    (arguments : DecodesValues compiled.specialized.program.enums wires (entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result) :
    ∃ value heap,
      prepared.EvalFnBounded
        (rows.length * (compiled.circuit.inlined.maxExpandDepth + 1) +
          compiled.circuit.inlined.maxExpandDepth)
        external args value heap ∧
      Represents ((Erasure.typedROM compiled.circuit.system rom).decode compiled.specialized.program.enums)
        heap value result := by
  obtain ⟨value, heap, evaluated, related⟩ :=
    physical.depth_grouped_activated_heap_sound_certified_bounded compiled.circuit certified plan
      activated (Modules.Prepared.entry_mem selected) valid signed rooted outside bound
      characteristic checked arguments decoded
  exact ⟨value, heap, ⟨entry, selected, evaluated⟩, related⟩

/-- Goldilocks specialization of `depth_grouped_activated_heap_sound_certified_bounded`
with row bound `rows.length ≤ 2 ^ 39` and gap width `cfg.bits ≤ 24`. -/
theorem Prepared.depth_grouped_activated_heap_sound_certified_bounded_goldilocks
    {program : Modules.Program Library.U32.Goldilocks.F}
    (prepared : Modules.Prepared program) (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config} (certified : Depth.Certified cfg physical.system)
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
        (rows.length * (compiled.circuit.inlined.maxExpandDepth + 1) +
          compiled.circuit.inlined.maxExpandDepth)
        external args value heap ∧
      Represents ((Erasure.typedROM compiled.circuit.system rom).decode compiled.specialized.program.enums)
        heap value result :=
  prepared.depth_grouped_activated_heap_sound_certified_bounded compiled physical certified plan
    activated selected valid signed rooted outside bound (Depth.goldilocks_bound bits)
    checked arguments decoded

/-- Call-depth-bounded counterpart of `Modules.Prepared.depth_grouped_activated_heap_sound`
for the deployed `Physical.Prepared.DepthCertified` certificate (with exempt SCCs). -/
theorem Prepared.depth_grouped_activated_heap_sound_bounded
    {program : Modules.Program F}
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
    {rows : List (WeightedRow F)} {N : Nat} (bound : rows.length ≤ N)
    (characteristic : ∀ n : Nat, 0 < n → n ≤ N * 2 ^ 24 → (n : F) ≠ 0)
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
        heap value result := by
  obtain ⟨value, heap, evaluated, related⟩ :=
    physical.depth_grouped_activated_heap_sound_bounded compiled.circuit certified bits plan
      activated (Modules.Prepared.entry_mem selected) valid signed rooted outside bound
      characteristic checked arguments decoded
  exact ⟨value, heap, ⟨entry, selected, evaluated⟩, related⟩

/-- Goldilocks specialization of `Modules.Prepared.depth_grouped_activated_heap_sound_bounded`
with `rows.length ≤ 2 ^ 39` and `cfg.bits ≤ 24`. -/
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
  prepared.depth_grouped_activated_heap_sound_bounded compiled physical certified bits plan
    activated selected valid signed rooted outside bound Depth.goldilocks_characteristic
    checked arguments decoded

end Aiur.Modules
