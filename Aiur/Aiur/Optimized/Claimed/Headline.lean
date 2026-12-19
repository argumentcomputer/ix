import Aiur.Optimized.Observed
import Aiur.Optimized.Claimed.Realize
import Aiur.Optimized.Claimed.Inlining
import Aiur.Optimized.Claimed.Lowering

set_option autoImplicit false

/-!
# The observed headline with every retained call claimed by a row

`Physical.Prepared.depth_grouped_activated_native_heap_sound_observed` concludes an observed source
derivation of the entry whose calls the trace's memory carries. The memo checker accepts one row
per *distinct* claim, so it also bounds the distinct calls of that derivation.
`Physical.Prepared.depth_grouped_activated_native_heap_sound_claimed` concludes, in addition, that
every recorded call of a retained function (`GenericArtifact.Retained`: a function of the compiled
program, not inlined) has arguments the trace's memory represents, relative to the heap at the
call, by an argument list of a table with at most as many lists per function as there are rows
(`CallsClaimed`, `ClaimTable`). Consequently at most that many distinct field elements occur at
every argument position of every retained function (`FieldArgsBoundedOn`).

Chain, each step keeping the constraint on every call:
* the memo graph's evaluation calls only claims the graph reads, at most one argument list per
  row and function (`Prepared.structural_memo_claimed`, `Prepared.viewClaim_table`);
* realizing it over a heap represents every call's arguments by such a claim
  (`CallOk.realize`);
* mandatory inlining keeps retained calls (`Inlining.Prepared.entry_sound_ok`);
* source reflection records the same calls (`Specialized.native_entry_sound_obs`).
-/

namespace Aiur.Optimized

variable {F : Type} [Field F] [DecidableEq F] {source : Generic.Source F} {entries : List String}

/-- **A retained function**: a function of the compiled program that mandatory inlining keeps. -/
def GenericArtifact.Retained {specialized : Generic.Specialized source entries}
    (compiled : GenericArtifact specialized) (name : String) : Prop :=
  name ∉ specialized.inlineNames ∧ (compiled.inlined.program.findFunction? name).isSome

end Aiur.Optimized

namespace Aiur.Optimized.Physical

open Circuit Generic.SourceSemantics

variable {F : Type} [Field F] [DecidableEq F] {id : String → Except String Nat}

/-- **The observed headline with the calls claimed**: rows accepted by the grouped, activated memo
checker over the certified depth pass give an observed source derivation of the entry whose calls
the trace's memory carries, and whose every call of a retained function has arguments the trace's
memory represents by an argument list of a table with at most `rows.length` lists per function.
At most `rows.length` distinct field elements therefore occur at any argument position of any
retained function. -/
theorem Prepared.depth_grouped_activated_native_heap_sound_claimed {source : Generic.Source F}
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
    ∃ value heap calls, ∃ claimed : String → List (Value F) → Prop,
      ObsFn source.world name args [] value heap calls ∧
      Represents (compiled.traceROM rom) heap value result ∧
      CallsInROM (compiled.traceROM rom) calls ∧
      ClaimTable compiled.Retained claimed rows.length ∧
      CallsClaimed compiled.Retained (compiled.traceROM rom) claimed calls ∧
      FieldArgsBoundedOn compiled.Retained calls rows.length := by
  have romValid : (Erasure.typedROM compiled.system rom).Valid := rom.toWireROM_valid valid _ _
  have derived := prepared.depth_checkMemo_sound compiled certified bits plan activated entry valid
    signed rooted outside bound characteristic checked
  obtain ⟨-, -, -, -, -, free⟩ :=
    compiled.heap_sound_cells entry romValid
      ((prepared.derives_iff (by simpa only [compiled.valid.entries_eq] using entry) signed).mpr derived)
      arguments decoded
  obtain ⟨circuits, measures, functions⟩ := certified
  obtain ⟨graph, card⟩ := Grouping.Plan.checkMemo_graph activated checked
  obtain ⟨erasedGraph, _⟩ := Depth.Structural.erase_graph circuits graph outside
  have publicArgs := prepared.entry_publicArguments_valid compiled.valid (claim := ⟨name, wires, output⟩)
    entry (compiled.inlined.valid.2.2 name entry).2 signed rooted erasedGraph
  obtain ⟨erased, count, evaluated⟩ :=
    prepared.structural_memo_claimed compiled.valid circuits functions bits valid
      (claim := ⟨name, wires, output⟩) entry signed publicArgs rooted outside graph (card.trans bound)
      characteristic arguments decoded
  have related : RepresentsArgs (compiled.traceROM rom) [] args (entryValues args) := by
    apply List.forall₂_map_right_iff.mpr
    exact List.forall₂_same.mpr (fun value member => Represents.of_pointerFree value (free value member) _)
  obtain ⟨value, heap, realized, -, represented, cells⟩ :=
    evaluated.realize (WireROM.decode_valid romValid) [] args related
  have inlined := compiled.inlined.entry_sound_ok entry realized
  let ok : String → List (SourceValue F) → Heap F → Prop := fun n xs b =>
    n ∈ specialized.inlineNames ∨ ∃ targets output, prepared.ViewClaim compiled.inlined.program erased
      n targets output ∧ RepresentsArgs (compiled.traceROM rom) b xs targets
  obtain ⟨calls, observed, good⟩ :=
    specialized.native_entry_sound_obs (ok := ok) (fun _ _ _ _ _ h => h) entry inlined
  let claimed : String → List (Value F) → Prop := fun n targets =>
    ∃ output, prepared.ViewClaim compiled.inlined.program erased n targets output
  have table : ClaimTable compiled.Retained claimed rows.length := by
    intro f retained
    obtain ⟨rowsTable, length, listed⟩ :=
      prepared.viewClaim_table compiled.valid erased f retained.2
    exact ⟨rowsTable, length.trans (count.trans (card.trans le_rfl)),
      fun targets ⟨output, holds⟩ => listed targets output holds⟩
  have claims : CallsClaimed compiled.Retained (compiled.traceROM rom) claimed calls := by
    intro c member retained
    rcases good c member with inlinedName | ⟨targets, output, holds, related⟩
    · exact (retained.1 inlinedName).elim
    · exact ⟨targets, ⟨output, holds⟩, related⟩
  exact ⟨value, heap, calls, claimed, observed, represented,
    observed.callsInROM (Generic.Source.world_preparesFromArgs source) cells free, table, claims,
    claims.fieldArgsBoundedOn table⟩

/-- The same over Goldilocks with at most `k = 24` limb bits (`cfg.bits ≤ 24`), with the row bound
`2 ^ 39` in place of the row count. -/
theorem Prepared.depth_grouped_activated_native_heap_sound_goldilocks_claimed
    {source : Generic.Source Library.U32.Goldilocks.F} {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : GenericArtifact specialized) (prepared : Prepared compiled.artifact)
    {cfg : Depth.Config} (certified : Prepared.DepthCertified compiled prepared cfg)
    (bits : cfg.bits ≤ 24)
    (plan : Grouping.Plan (Depth.system cfg prepared.system) id)
    (activated : plan.WellFormedActivation)
    {name : String} (entry : name ∈ entries) {rom : WidthROM Library.U32.Goldilocks.F}
    (valid : rom.Valid)
    {args : List (SourceValue Library.U32.Goldilocks.F)} {result : Value Library.U32.Goldilocks.F}
    {wires : List (WireValue Library.U32.Goldilocks.F)} {output : WireValue Library.U32.Goldilocks.F}
    (signed : Erasure.Signed compiled.system ⟨name, wires, output⟩)
    {root : Message Library.U32.Goldilocks.F}
    (rooted : Depth.erase cfg root = Erasure.message compiled.system ⟨name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (WeightedRow Library.U32.Goldilocks.F)} (bound : rows.length ≤ 2 ^ 39)
    (checked : plan.checkMemo (Erasure.rawROM rom) root rows = .ok ())
    (arguments : DecodesValues specialized.program.enums wires (entryValues args))
    (decoded : output.decode specialized.program.enums = some result) :
    ∃ value heap calls, ∃ claimed : String → List (Value Library.U32.Goldilocks.F) → Prop,
      ObsFn source.world name args [] value heap calls ∧
      Represents (compiled.traceROM rom) heap value result ∧
      CallsInROM (compiled.traceROM rom) calls ∧
      ClaimTable compiled.Retained claimed (2 ^ 39) ∧
      CallsClaimed compiled.Retained (compiled.traceROM rom) claimed calls ∧
      FieldArgsBoundedOn compiled.Retained calls (2 ^ 39) := by
  obtain ⟨value, heap, calls, claimed, observed, represented, carried, table, claims, -⟩ :=
    prepared.depth_grouped_activated_native_heap_sound_claimed compiled certified bits plan
      activated entry valid signed rooted outside bound Depth.goldilocks_characteristic checked
      arguments decoded
  have wider : ClaimTable compiled.Retained claimed (2 ^ 39) := fun f retained =>
    let ⟨rowsTable, length, listed⟩ := table f retained
    ⟨rowsTable, length.trans bound, listed⟩
  exact ⟨value, heap, calls, claimed, observed, represented, carried, wider, claims,
    claims.fieldArgsBoundedOn wider⟩

/-- `Depth.Certified` (no exempt SCCs) implies `Depth.Structural.certify` after clearing the
ignored `structural` list. -/
private theorem structural_certify_of_depthCertified {source : Circuit.System F} {cfg : Depth.Config}
    (certified : Depth.Certified cfg source) :
    Depth.Structural.certify { cfg with structural := [] } source = true := by
  simp only [Depth.Certified, Depth.certify, Bool.and_eq_true, List.all_eq_true] at certified
  simp only [Depth.Structural.certify, Depth.Structural.chipOK, Bool.and_eq_true,
    List.all_eq_true, List.all_nil, and_true]
  refine ⟨certified.1, fun chip hc => ?_⟩
  have hchip := certified.2 chip hc
  simp only [Depth.chipOK, Bool.and_eq_true, List.all_eq_true] at hchip
  refine ⟨hchip.1, fun pair hp => ?_⟩
  simp only [Depth.Structural.slotOK, Bool.or_eq_true]
  exact Or.inl (hchip.2 pair hp)

/-- **`Depth.Certified` counterpart of `depth_grouped_activated_native_heap_sound_claimed`**:
rows accepted by the grouped, activated memo checker over a `Depth.Certified` depth pass (no
exempt SCCs) directly give an observed source derivation whose calls the trace's memory carries
and whose every retained call is claimed by a table of at most `rows.length` argument lists per
function (`FieldArgsBoundedOn compiled.Retained calls rows.length`), with zero extra restrictions
on `cfg.structural` or `program.functions.length`. -/
theorem Prepared.depth_grouped_activated_native_heap_sound_certified_claimed
    {source : Generic.Source F} {entries : List String}
    {specialized : Generic.Specialized source entries}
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
    ∃ value heap calls, ∃ claimed : String → List (Value F) → Prop,
      ObsFn source.world name args [] value heap calls ∧
      Represents (compiled.traceROM rom) heap value result ∧
      CallsInROM (compiled.traceROM rom) calls ∧
      ClaimTable compiled.Retained claimed rows.length ∧
      CallsClaimed compiled.Retained (compiled.traceROM rom) claimed calls ∧
      FieldArgsBoundedOn compiled.Retained calls rows.length := by
  have romValid : (Erasure.typedROM compiled.system rom).Valid := rom.toWireROM_valid valid _ _
  have derived : Derives prepared.system (Erasure.rawROM rom)
      (Erasure.message compiled.system ⟨name, wires, output⟩) :=
    rooted ▸ Depth.plan_checkMemo_sound certified plan activated bound characteristic checked outside
  obtain ⟨-, -, -, -, -, free⟩ :=
    compiled.heap_sound_cells entry romValid
      ((prepared.derives_iff (by simpa only [compiled.valid.entries_eq] using entry) signed).mpr derived)
      arguments decoded
  obtain ⟨graph, card⟩ := Grouping.Plan.checkMemo_graph activated checked
  have hAcyc : graph.Acyclic := Depth.acyclic certified.facts graph (card.trans bound) characteristic
  let cfg0 : Depth.Config := { cfg with structural := [] }
  have hCert0 : Depth.Structural.certify cfg0 prepared.system = true :=
    structural_certify_of_depthCertified certified
  obtain ⟨erased, origin, count, -, edges⟩ :=
    Depth.Structural.erase_graph (cfg := cfg0) hCert0 graph outside
  have founded : WellFounded fun callee caller => prepared.Calls compiled.inlined.program
      ((Erasure.typedROM compiled.artifact.system rom).decode compiled.inlined.program.enums)
      erased caller callee := by
    let R : Fin erased.size × String → Fin erased.size × String → Prop := fun callee caller =>
      prepared.Calls compiled.inlined.program
        ((Erasure.typedROM compiled.artifact.system rom).decode compiled.inlined.program.enums)
        erased caller callee
    have hTableAcc : ∀ v : Fin erased.size × String, (erased.node v.1).isNode = false → Acc R v := by
      intro v hfalse
      refine ⟨v, fun callee hcall => ?_⟩
      obtain ⟨_, _, _, _, _, _, _, ⟨j, _⟩, _, _, _, _, _, _, _, _, _⟩ := hcall
      have htrue := isNode_of_premise j
      rw [hfalse] at htrue
      cases htrue
    have hNodeAcc : ∀ o : Fin graph.size, ∀ v : Fin erased.size × String, origin v.1 = o → Acc R v := by
      intro o
      induction o using hAcyc.wellFounded.induction with
      | h o ih =>
        rintro v rfl
        cases hn : (erased.node v.1).isNode with
        | false => exact hTableAcc v hn
        | true =>
          refine ⟨v, fun callee hcall => ?_⟩
          cases hcn : (erased.node callee.1).isNode with
          | false => exact hTableAcc callee hcn
          | true =>
            obtain ⟨_, _, _, _, _, _, _, ⟨j, htarget⟩, _, _, _, _, _, _, _, _, _⟩ := hcall
            have ⟨k, hk⟩ := edges v.1 j (htarget ▸ hcn)
            rw [← htarget] at hk
            exact ih (origin callee.1) ⟨k, hk.symm⟩ callee rfl
    exact ⟨fun v => hNodeAcc (origin v.1) v rfl⟩
  have publicArgs := prepared.entry_publicArguments_valid compiled.valid (claim := ⟨name, wires, output⟩)
    entry (compiled.inlined.valid.2.2 name entry).2 signed rooted erased
  have selected : name ∈ compiled.artifact.entries := by simpa only [compiled.valid.entries_eq] using entry
  have reads := prepared.reads_entry selected signed rooted erased
  have trusted : ∀ value ∈ entryValues args,
      ((Erasure.typedROM compiled.artifact.system rom).decode compiled.inlined.program.enums).Provenance
        value := by
    intro value member
    have typeMember : value.type ∈ wires.map WireValue.type := by
      rw [← arguments.types]
      exact List.mem_map.mpr ⟨value, member, rfl⟩
    obtain ⟨wire, wireMember, same⟩ := List.mem_map.mp typeMember
    exact .of_pointerFree value
      (Value.pointerFree_of_type (same ▸ publicArgs wire wireMember) (arguments.wellFormed value member))
  obtain ⟨result', decoded', evaluated', _⟩ :=
    prepared.view_sound_claimed compiled.valid valid erased founded _ ⟨name, wires, output⟩ reads
      (entryValues args) arguments trusted
  have same : result' = result := Option.some.inj (decoded'.symm.trans decoded)
  have evaluated : CallOk compiled.inlined.program (Erasure.typedROM compiled.artifact.system rom)
      (prepared.ViewClaim compiled.inlined.program erased) name (entryValues args) result :=
    same ▸ evaluated'
  have related : RepresentsArgs (compiled.traceROM rom) [] args (entryValues args) := by
    apply List.forall₂_map_right_iff.mpr
    exact List.forall₂_same.mpr (fun value member => Represents.of_pointerFree value (free value member) _)
  obtain ⟨value, heap, realized, -, represented, cells⟩ :=
    evaluated.realize (WireROM.decode_valid romValid) [] args related
  have inlined := compiled.inlined.entry_sound_ok entry realized
  let ok : String → List (SourceValue F) → Heap F → Prop := fun n xs b =>
    n ∈ specialized.inlineNames ∨ ∃ targets output, prepared.ViewClaim compiled.inlined.program erased
      n targets output ∧ RepresentsArgs (compiled.traceROM rom) b xs targets
  obtain ⟨calls, observed, good⟩ :=
    specialized.native_entry_sound_obs (ok := ok) (fun _ _ _ _ _ h => h) entry inlined
  let claimed : String → List (Value F) → Prop := fun n targets =>
    ∃ output, prepared.ViewClaim compiled.inlined.program erased n targets output
  have table : ClaimTable compiled.Retained claimed rows.length := by
    intro f retained
    obtain ⟨rowsTable, length, listed⟩ :=
      prepared.viewClaim_table compiled.valid erased f retained.2
    exact ⟨rowsTable, length.trans (count.trans card),
      fun targets ⟨output, holds⟩ => listed targets output holds⟩
  have claims : CallsClaimed compiled.Retained (compiled.traceROM rom) claimed calls := by
    intro c member retained
    rcases good c member with inlinedName | ⟨targets, output, holds, related⟩
    · exact (retained.1 inlinedName).elim
    · exact ⟨targets, ⟨output, holds⟩, related⟩
  exact ⟨value, heap, calls, claimed, observed, represented,
    observed.callsInROM (Generic.Source.world_preparesFromArgs source) cells free, table, claims,
    claims.fieldArgsBoundedOn table⟩

/-- Widened `2 ^ 39` form of `depth_grouped_activated_native_heap_sound_certified_claimed`,
replacing `rows.length` with the uniform row bound `2 ^ 39` (so existential `rows` can be
eliminated cleanly by tiling consumers). -/
theorem Prepared.depth_grouped_activated_native_heap_sound_certified_claimed_2p39
    {source : Generic.Source F} {entries : List String}
    {specialized : Generic.Specialized source entries}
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
    ∃ value heap calls, ∃ claimed : String → List (Value F) → Prop,
      ObsFn source.world name args [] value heap calls ∧
      Represents (compiled.traceROM rom) heap value result ∧
      CallsInROM (compiled.traceROM rom) calls ∧
      ClaimTable compiled.Retained claimed (2 ^ 39) ∧
      CallsClaimed compiled.Retained (compiled.traceROM rom) claimed calls ∧
      FieldArgsBoundedOn compiled.Retained calls (2 ^ 39) := by
  obtain ⟨value, heap, calls, claimed, observed, represented, carried, table, claims, -⟩ :=
    prepared.depth_grouped_activated_native_heap_sound_certified_claimed compiled certified plan
      activated entry valid signed rooted outside bound characteristic checked arguments decoded
  have wider : ClaimTable compiled.Retained claimed (2 ^ 39) := fun f retained =>
    let ⟨rowsTable, length, listed⟩ := table f retained
    ⟨rowsTable, length.trans bound, listed⟩
  exact ⟨value, heap, calls, claimed, observed, represented, carried, wider, claims,
    claims.fieldArgsBoundedOn wider⟩

end Aiur.Optimized.Physical
