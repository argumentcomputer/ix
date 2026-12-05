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
  have stages := compile_stages compiled.compiled
  have romValid : (Erasure.typedROM compiled.system rom).Valid := rom.toWireROM_valid valid _ _
  have derived := prepared.depth_checkMemo_sound compiled certified bits plan activated entry valid
    signed rooted outside bound characteristic checked
  obtain ⟨-, -, -, -, -, free⟩ :=
    compiled.heap_sound_cells entry romValid
      ((prepared.derives_iff (by simpa only [stages.2.2.1] using entry) signed).mpr derived)
      arguments decoded
  obtain ⟨circuits, measures, functions⟩ := certified
  obtain ⟨graph, card⟩ := Grouping.Plan.checkMemo_graph activated checked
  obtain ⟨erasedGraph, _⟩ := Depth.Structural.erase_graph circuits graph outside
  have publicArgs := prepared.entry_publicArguments compiled.compiled (claim := ⟨name, wires, output⟩)
    entry (compiled.inlined.valid.2.2 name entry).2 signed rooted erasedGraph
  obtain ⟨erased, count, evaluated⟩ :=
    prepared.structural_memo_claimed compiled.compiled circuits functions bits valid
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
      prepared.viewClaim_table compiled.compiled erased f retained.2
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

end Aiur.Optimized.Physical
