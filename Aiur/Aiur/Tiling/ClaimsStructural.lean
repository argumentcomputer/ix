import Aiur.Tiling.SingleCircuit
import Aiur.Tiling.PeriodicEither

/-!
# The claimed tiling theorems from the structural depth certificate

`Claims.mixed_heap_sound_goldilocks_exported_claimed` and
`SingleCircuit.narrow_compact_single_circuit_sound_goldilocks_exported_claimed` take

* `Depth.Certified cfg prepared.system`: the depth certificate with no exempt SCC, and
* `checkEnables bound c = true` for every single chip of the plan.

A program with structurally recursive functions (`cfg.structural ≠ []`) fails the first, and
a chip whose enables only the fast checker certifies fails the second. The theorems here have
the same conclusions from

* `Physical.Prepared.DepthCertified compiled prepared cfg`: the depth certificate with exempt
  SCCs (`Depth.Structural.certify` and `Depth.Structural.check`), and
* `checkEnables bound c = true ∨ checkChipEnables c = true` for every single chip.

The strict certificate enters the strict theorems in three places, each of which has a
structural form:

| strict | structural |
|---|---|
| `Claims.ExportedIds.ids` | `Claims.ExportedIds.ids_structural` (below) |
| `Compiled.static_of_compiled` | `Grouped.shaped_of_compiled_on_structural`, `Grouped.context_of_compiled_structural` |
| `…_native_heap_sound_certified_claimed_2p39` | `…_native_heap_sound_goldilocks_claimed` |

The enables enter through the memo checker (`Periodic.mixed_checkMemo_either`,
`Periodic.narrow_checkMemo_compact_either`).

The strict certificate does not imply the structural one for the same configuration:
`Depth.certify` ignores `cfg.structural`, and `Depth.Structural.check` bounds the number of
functions by `2 ^ 16`. `Physical.Prepared.depthCertified_of_certified` is the implication that
holds: with the exempt list cleared, under that bound.
-/

namespace Aiur.Optimized.Physical

variable {F : Type} [Field F] [DecidableEq F]

/-- `Depth.Certified` implies the circuit half of the structural certificate once the exempt
list, which `Depth.certify` ignores, is cleared. -/
theorem structural_certify_of_certified {source : Circuit.System F} {cfg : Depth.Config}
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

/-- **The strict certificate gives the structural one with the exempt list cleared**, for a
program of at most `2 ^ 16` functions. Clearing the list changes none of `Depth.system`,
`Depth.erase`, `cfg.names`, `cfg.bits`, `cfg.recursive`. -/
theorem Prepared.depthCertified_of_certified {source : Generic.Source F} {entries : List String}
    {specialized : Generic.Specialized source entries} (compiled : GenericArtifact specialized)
    (prepared : Prepared compiled.artifact) {cfg : Depth.Config}
    (certified : Depth.Certified cfg prepared.system)
    (functions : compiled.inlined.program.functions.length ≤ 2 ^ 16) :
    Prepared.DepthCertified compiled prepared { cfg with structural := [] } := by
  refine ⟨structural_certify_of_certified certified, [], ?_⟩
  unfold Depth.Structural.check
  simp only [Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact decide_eq_true functions
  · exact List.all_eq_true.mpr fun _ _ => rfl
  · rfl

end Aiur.Optimized.Physical

namespace Aiur.Tiling.Claims

open Aiur.Circuit Aiur.Optimized Aiur.Ixon Aiur.Tiling.Ixa

variable {F : Type} [Field F] [DecidableEq F]

/-- The names the depth pass adds are new, from the circuit half of the structural certificate. -/
theorem fresh_of_structural {cfg : Depth.Config} {source : Circuit.System F}
    (certified : Depth.Structural.certify cfg source = true) :
    Compiled.Fresh cfg source := by
  simp only [Depth.Structural.certify, Depth.fresh, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at certified
  obtain ⟨⟨⟨⟨⟨nodup, chips⟩, maps⟩, tables⟩, _⟩, _⟩ := certified
  exact ⟨nodup, fun c hc => (chips c hc).1, fun c hc => (chips c hc).2,
    fun m hm => ⟨(maps m hm).1.1.1, (maps m hm).1.1.2, (maps m hm).1.2⟩, tables⟩

/-- `ExportedIds.ids` from the structural certificate: `chanIds` and `chanBound` for the
package's numbering on any chips of the depth system. -/
theorem ExportedIds.ids_structural {source : Generic.Source F} {entries : List String}
    {specialized : Generic.Specialized source entries} {compiled : GenericArtifact specialized}
    {prepared : Physical.Prepared compiled.artifact} {cfg : Depth.Config} {callables : List String}
    {bound : Nat} {root : Message F} (h : ExportedIds compiled prepared cfg callables bound root)
    (certified : Physical.Prepared.DepthCertified compiled prepared cfg) {chips : List (Chip F)}
    (sub : ∀ c ∈ chips, c ∈ (Depth.system cfg prepared.system).chips) :
    (∀ x ∈ Bridge.channels (Depth.system cfg prepared.system) chips root,
      ∀ y ∈ Bridge.channels (Depth.system cfg prepared.system) chips root,
        callables.idxOf x = callables.idxOf y → x = y) ∧
      ∀ x ∈ Bridge.channels (Depth.system cfg prepared.system) chips root, callables.idxOf x < bound := by
  obtain ⟨_, _, _, _, exported, _, _, _, _, _, pkg, hcast, hlt, hcfg, exportedOk, written, decoded, rfl,
    checked⟩ := h
  have hClaims : ∀ mc ∈ (Depth.system cfg prepared.system).mapClaims, mc.channel ∈ pkg.mapNames := by
    obtain ⟨cfg', measures', hcfg', bc, maps⟩ := exportPrepared_spec exportedOk
    rw [hcfg] at hcfg'
    cases hcfg'
    have program := program_of_decode hcast hlt written (decodePackage_of_checked decoded)
    have names : pkg.mapNames = (Trace.depthBytecode cfg exported.bytecode).maps.map (·.name) := by
      rw [Package.mapNames, program, bc]
    obtain ⟨kept, ranges⟩ := depthBytecode_maps cfg exported.bytecode
    intro mc hmc
    have fr := fresh_of_structural certified.1
    rcases Compiled.depth_claim fr hmc with ⟨_, member⟩ | ⟨inside, _⟩
    · have unmerged : compiled.artifact.system.mapClaims = compiled.artifact.unmerged.mapClaims :=
        compiled.artifact.deduplication.2.2.2.1
      rw [Compiled.prepared_mapClaims, unmerged] at member
      have hmem := Compiled.claim_channel member
      rw [compiled.valid.unmerged] at hmem
      obtain ⟨m, hm, e⟩ := List.mem_map.mp hmem
      obtain ⟨x, hx, ex⟩ := List.mem_map.mp (maps m hm)
      rw [← e, names, ← ex]
      exact kept x hx
    · have channel := Compiled.claim_channel hmc
      simp only [Depth.system, List.map_append, List.mem_append, List.map_map, List.mem_map,
        Function.comp_def] at channel
      rcases channel with ⟨map, hmap, e⟩ | ⟨w, hw, e⟩
      · exact absurd (e ▸ inside) (fr.maps map hmap).1
      · rw [← e, names]
        exact ranges w (List.mem_dedup.mp hw)
  exact ids_ofChip sub hClaims (checkIds_of_package hcast hlt hcfg exportedOk written decoded checked)

section GoldilocksExported

open Aiur.Library.U32.Goldilocks (modulus)
open Bridge Grouped

local notation "GF" => ZMod modulus

/-- **`narrow_heap_sound_compact_goldilocks_exported_claimed` from the structural certificate and
either enable checker.** Same conclusion; `certified` is `Physical.Prepared.DepthCertified` and
`enablesOk` is the per-chip disjunction. -/
theorem narrow_heap_sound_compact_goldilocks_exported_claimed_structural {source : Generic.Source GF}
    {entries : List String} {specialized : Generic.Specialized source entries}
    (compiled : GenericArtifact specialized) (prepared : Physical.Prepared compiled.artifact)
    {cfg : Depth.Config} (certified : Physical.Prepared.DepthCertified compiled prepared cfg)
    {id : String → Except String Nat}
    (plan : Grouping.Plan (Depth.system cfg prepared.system) id) (activated : plan.WellFormedActivation)
    {name : String} (entry : name ∈ entries)
    {args : List (SourceValue GF)} {result : Value GF} {wires : List (WireValue GF)}
    {output : WireValue GF}
    (signed : Erasure.Signed compiled.system ⟨name, wires, output⟩)
    {root : Circuit.Message GF}
    (rooted : Depth.erase cfg root = Erasure.message compiled.system ⟨name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    (entryPlain : cfg.recursive name = false)
    (arguments : DecodesValues specialized.program.enums wires (entryValues args))
    (decoded : output.decode specialized.program.enums = some result)
    (idOf : String → Nat) {S : Periodic.Sharded GF} (ok : S.check = true)
    {units : List (Chip GF × Option (Unroll GF))} (chipsIn : ∀ u ∈ units, u.1 ∈ plan.singles)
    (unrolled : ∀ u ∈ units, unitOk idOf u = true)
    {wide : List (Circuit GF)} {groups : List (List (List Nat))}
    (circuits : S.system.circuits = List.zipWith Circuit.mergeBy wide groups)
    (wideEq : wide = units.map (unitCircuit idOf))
    (lenG : groups.length = wide.length)
    (merged : ∀ j (hw : j < wide.length) (hg : j < groups.length), wide[j].checkMerge groups[j] = true)
    {ν : GF → Nat} {tables : List (Periodic.Compact GF)}
    (tablesOk : Periodic.checkTables S ν tables = true)
    (mapsIn : ∀ T ∈ tables, T.checkMap S = true → ∀ q ∈ T.parts,
      q.tag :: q.sub :: q.payload ∈ (Depth.system cfg prepared.system).mapClaims.map (encode idOf))
    (capacity : Bridge.capacityRowsU units S.system ≤ 2 ^ 39)
    {bound : Nat} (hbound : bound ≤ 2 ^ 63) (tags : 3 < bound)
    (codesBound : ∀ e ∈ S.buses, e.2.1 < bound) (labels : Periodic.copyKey S.labelTotal < bound)
    (shadowBound : ∀ k < S.shards.length, ((S.layout k).shadow S.width).bound ≤ bound)
    (lookups : Bridge.capacityLookupsU units S.system < bound) (ids : S.system.instances ≤ bound)
    (parts : (S.system.enumerate S.system.lookupCount).length + 1 +
      (tables.map (·.parts.length)).sum < bound)
    (hbits : cfg.bits ≤ 24)
    (req : (Part.request S.width (encode idOf root)).checkRequest S.system
      (encode idOf root) = true)
    (req2 : S.checkRequest2 (Part.request S.width (encode idOf root)) = true)
    (callables : List String) (hid : idOf = callables.idxOf)
    (ids : ExportedIds compiled prepared cfg callables bound root)
    (enablesOk : ∀ c ∈ plan.singles, checkEnables bound c = true ∨ checkChipEnables c = true)
    {H : Nat → Nat} {main : Nat → Nat → Nat → GF} {HT : Nat → Nat} {mainT : Nat → Nat → Nat → GF}
    (tall : ∀ k < S.shards.length, ((S.layout k).shadow S.width).places.length ≤ H k)
    (tallT : ∀ t T, tables[t]? = some T → T.rows ≤ HT t)
    (rows : ∀ k < S.shards.length, ∀ p < H k,
      Scalar.Circuit.Satisfies (S.circuit k).constraints (S.assign k (main k) p))
    (balanced : Finsupp.mapDomain trimZeros (S.ledger H main + Periodic.compactLedger S tables HT mainT +
      S.padded2 (Part.request S.width (encode idOf root))) = 0) :
    (Periodic.compactRom S tables mainT).Valid ∧
      ∃ value heap calls, ∃ claimed : String → List (Value GF) → Prop,
        Generic.SourceSemantics.ObsFn source.world name args [] value heap calls ∧
        Represents (compiled.traceROM (Periodic.compactRom S tables mainT)) heap value result ∧
        Generic.SourceSemantics.CallsInROM (compiled.traceROM (Periodic.compactRom S tables mainT)) calls ∧
        Generic.SourceSemantics.ClaimTable compiled.Retained claimed (2 ^ 39) ∧
        Generic.SourceSemantics.CallsClaimed compiled.Retained
          (compiled.traceROM (Periodic.compactRom S tables mainT)) claimed calls ∧
        Generic.SourceSemantics.FieldArgsBoundedOn compiled.Retained calls (2 ^ 39) := by
  subst hid
  obtain ⟨chanIds, chanBound⟩ := ids.ids_structural certified (singles_sub plan)
  have entry' : name ∈ compiled.artifact.entries := by
    rw [compiled.valid.entries_eq]; exact entry
  have entryChip := compiled.valid.entry_chip entry
  have shaped := Compiled.Shaped.check_of (shaped_of_compiled_on_structural prepared certified.1
    (singles_sub plan) entry' signed rooted outside entryPlain entryChip _ _ chanIds chanBound)
  have context := context_of_compiled_structural prepared certified.1 rooted entryPlain entryChip
  obtain ⟨valid, weighted, length, checked⟩ := Periodic.narrow_checkMemo_compact_either plan
    activated _ ok chipsIn unrolled circuits wideEq lenG merged tablesOk mapsIn capacity
    (Goldilocks.smallCast hbound) tags codesBound labels shadowBound lookups
    ‹S.system.instances ≤ bound› parts shaped context req req2 enablesOk tall tallT rows balanced
  exact ⟨valid, prepared.depth_grouped_activated_native_heap_sound_goldilocks_claimed compiled
    certified hbits plan activated entry valid signed rooted outside length checked arguments
    decoded⟩

/-- **`mixed_heap_sound_goldilocks_exported_claimed` from the structural certificate and either
enable checker.** Same conclusion; `certified` is `Physical.Prepared.DepthCertified` and
`enablesOk` is the per-chip disjunction. -/
theorem mixed_heap_sound_goldilocks_exported_claimed_structural {source : Generic.Source GF}
    {entries : List String} {specialized : Generic.Specialized source entries}
    (compiled : GenericArtifact specialized) (prepared : Physical.Prepared compiled.artifact)
    {cfg : Depth.Config} (certified : Physical.Prepared.DepthCertified compiled prepared cfg)
    {id : String → Except String Nat}
    (plan : Grouping.Plan (Depth.system cfg prepared.system) id) (activated : plan.WellFormedActivation)
    {name : String} (entry : name ∈ entries)
    {args : List (SourceValue GF)} {result : Value GF} {wires : List (WireValue GF)}
    {output : WireValue GF}
    (signed : Erasure.Signed compiled.system ⟨name, wires, output⟩)
    {root : Circuit.Message GF}
    (rooted : Depth.erase cfg root = Erasure.message compiled.system ⟨name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    (entryPlain : cfg.recursive name = false)
    (arguments : DecodesValues specialized.program.enums wires (entryValues args))
    (decoded : output.decode specialized.program.enums = some result)
    (idOf : String → Nat) {S : Periodic.Sharded GF} (ok : S.check = true)
    {units : List (Chip GF × Option (Unroll GF))} (chipsIn : ∀ u ∈ units, u.1 ∈ plan.singles)
    (unrolled : ∀ u ∈ units, unitOk idOf u = true)
    {wide : List (Circuit GF)} {groups : List (List (List Nat))}
    (circuits : S.system.circuits = List.zipWith Circuit.mergeBy wide groups)
    (wideEq : wide = units.map (unitCircuit idOf))
    (lenG : groups.length = wide.length)
    (merged : ∀ j (hw : j < wide.length) (hg : j < groups.length), wide[j].checkMerge groups[j] = true)
    {ν : GF → Nat} {tables : List (Periodic.Compact GF)}
    (tablesOk : Periodic.checkTables S ν tables = true)
    (mapsIn : ∀ T ∈ tables, T.checkMap S = true → ∀ q ∈ T.parts,
      q.tag :: q.sub :: q.payload ∈ (Depth.system cfg prepared.system).mapClaims.map (encode idOf))
    {wideUnits : List (Periodic.WideUnit GF)} (wideIn : ∀ u ∈ wideUnits, u.chip ∈ plan.singles)
    (wideOk : Periodic.checkMixed S idOf ν tables wideUnits = true)
    (capacity : Bridge.capacityRowsU units S.system + Periodic.mixedRows wideUnits ≤ 2 ^ 39)
    {bound : Nat} (hbound : bound ≤ 2 ^ 63) (tags : 3 < bound)
    (codesBound : ∀ e ∈ S.buses, e.2.1 < bound) (labels : Periodic.copyKey S.labelTotal < bound)
    (shadowBound : ∀ k < S.shards.length, ((S.layout k).shadow S.width).bound ≤ bound)
    (lookups : Bridge.capacityLookupsU units S.system + Periodic.mixedLookups wideUnits < bound)
    (ids : S.system.instances ≤ bound)
    (parts : (S.system.enumerate S.system.lookupCount).length + 1 +
      (tables.map (·.parts.length)).sum + Periodic.mixedPartCount wideUnits < bound)
    (hbits : cfg.bits ≤ 24)
    (req : (Part.request S.width (encode idOf root)).checkRequest S.system
      (encode idOf root) = true)
    (req2 : S.checkRequest2 (Part.request S.width (encode idOf root)) = true)
    (callables : List String) (hid : idOf = callables.idxOf)
    (ids : ExportedIds compiled prepared cfg callables bound root)
    (enablesOk : ∀ c ∈ plan.singles, checkEnables bound c = true ∨ checkChipEnables c = true)
    {H : Nat → Nat} {main : Nat → Nat → Nat → GF} {HT : Nat → Nat} {mainT : Nat → Nat → Nat → GF}
    {mainW : Nat → Nat → Nat → GF}
    (tall : ∀ k < S.shards.length, ((S.layout k).shadow S.width).places.length ≤ H k)
    (tallT : ∀ t T, tables[t]? = some T → T.rows ≤ HT t)
    (rows : ∀ k < S.shards.length, ∀ p < H k,
      Scalar.Circuit.Satisfies (S.circuit k).constraints (S.assign k (main k) p))
    (rowsW : ∀ (t : Nat) (u : Periodic.WideUnit GF), wideUnits[t]? = some u → ∀ r < u.rows,
      Scalar.Circuit.Satisfies (u.circuit idOf S.buses S.width).constraints (u.assign (mainW t) r))
    (balanced : Finsupp.mapDomain trimZeros (S.ledger H main + Periodic.compactLedger S tables HT mainT +
      Periodic.mixedLedger S idOf wideUnits mainW + S.padded2 (Part.request S.width (encode idOf root))) = 0) :
    (Periodic.compactRom S tables mainT).Valid ∧
      ∃ value heap calls, ∃ claimed : String → List (Value GF) → Prop,
        Generic.SourceSemantics.ObsFn source.world name args [] value heap calls ∧
        Represents (compiled.traceROM (Periodic.compactRom S tables mainT)) heap value result ∧
        Generic.SourceSemantics.CallsInROM (compiled.traceROM (Periodic.compactRom S tables mainT)) calls ∧
        Generic.SourceSemantics.ClaimTable compiled.Retained claimed (2 ^ 39) ∧
        Generic.SourceSemantics.CallsClaimed compiled.Retained
          (compiled.traceROM (Periodic.compactRom S tables mainT)) claimed calls ∧
        Generic.SourceSemantics.FieldArgsBoundedOn compiled.Retained calls (2 ^ 39) := by
  subst hid
  obtain ⟨chanIds, chanBound⟩ := ids.ids_structural certified (singles_sub plan)
  have entry' : name ∈ compiled.artifact.entries := by
    rw [compiled.valid.entries_eq]; exact entry
  have entryChip := compiled.valid.entry_chip entry
  have shaped := Compiled.Shaped.check_of (shaped_of_compiled_on_structural prepared certified.1
    (singles_sub plan) entry' signed rooted outside entryPlain entryChip _ _ chanIds chanBound)
  have context := context_of_compiled_structural prepared certified.1 rooted entryPlain entryChip
  obtain ⟨valid, weighted, length, checked⟩ := Periodic.mixed_checkMemo_either plan activated _ ok
    chipsIn unrolled circuits wideEq lenG merged tablesOk mapsIn wideIn wideOk capacity
    (Goldilocks.smallCast hbound) tags codesBound labels shadowBound lookups
    ‹S.system.instances ≤ bound› parts shaped context req req2 enablesOk tall tallT rows rowsW
    balanced
  exact ⟨valid, prepared.depth_grouped_activated_native_heap_sound_goldilocks_claimed compiled
    certified hbits plan activated entry valid signed rooted outside length checked arguments
    decoded⟩

end GoldilocksExported

/-- info: 'Aiur.Optimized.Physical.Prepared.depthCertified_of_certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.Physical.Prepared.depthCertified_of_certified

/-- info: 'Aiur.Tiling.Claims.ExportedIds.ids_structural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ExportedIds.ids_structural

/-- info: 'Aiur.Tiling.Claims.narrow_heap_sound_compact_goldilocks_exported_claimed_structural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms narrow_heap_sound_compact_goldilocks_exported_claimed_structural

/-- info: 'Aiur.Tiling.Claims.mixed_heap_sound_goldilocks_exported_claimed_structural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixed_heap_sound_goldilocks_exported_claimed_structural

end Aiur.Tiling.Claims

namespace Aiur.Tiling.SingleCircuit

open Aiur.Tiling
open Aiur.Tiling.WideStage
open Aiur.Scalar.Circuit (ArithExpr Constraint)

section GoldilocksCorollaries

open Aiur.Circuit
open Aiur.Optimized
open Bridge
open Aiur.Library.U32.Goldilocks (modulus)

local notation "GF" => ZMod modulus

/-- **`narrow_compact_single_circuit_sound_goldilocks_exported_claimed` from the structural
certificate and either enable checker.** Same conclusion; `certified` is
`Physical.Prepared.DepthCertified` and `enablesOk` is the per-chip disjunction. -/
theorem narrow_compact_single_circuit_sound_goldilocks_exported_claimed_structural {source : Generic.Source GF}
    {entries : List String} {specialized : Generic.Specialized source entries}
    (compiled : GenericArtifact specialized) (prepared : Physical.Prepared compiled.artifact)
    {cfg : Depth.Config} (certified : Physical.Prepared.DepthCertified compiled prepared cfg)
    {id : String → Except String Nat}
    (plan : Grouping.Plan (Depth.system cfg prepared.system) id) (activated : plan.WellFormedActivation)
    {name : String} (entry : name ∈ entries)
    {args : List (SourceValue GF)} {result : Value GF} {wires : List (WireValue GF)}
    {output : WireValue GF}
    (signed : Erasure.Signed compiled.system ⟨name, wires, output⟩)
    {root : Circuit.Message GF}
    (rooted : Depth.erase cfg root = Erasure.message compiled.system ⟨name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    (entryPlain : cfg.recursive name = false)
    (arguments : DecodesValues specialized.program.enums wires (entryValues args))
    (decoded : output.decode specialized.program.enums = some result)
    (idOf : String → Nat) {S : Periodic.Sharded GF} (ok : S.check = true)
    {units : List (Chip GF × Option (Unroll GF))} (chipsIn : ∀ u ∈ units, u.1 ∈ plan.singles)
    (unrolled : ∀ u ∈ units, unitOk idOf u = true)
    {wide : List (Circuit GF)} {groups : List (List (List Nat))}
    (circuits : S.system.circuits = List.zipWith Circuit.mergeBy wide groups)
    (wideEq : wide = units.map (unitCircuit idOf))
    (lenG : groups.length = wide.length)
    (merged : ∀ j (hw : j < wide.length) (hg : j < groups.length), wide[j].checkMerge groups[j] = true)
    {ν : GF → Nat} {tables : List (Periodic.Compact GF)}
    (tablesOk : Periodic.checkTables S ν tables = true)
    (mapsIn : ∀ T ∈ tables, T.checkMap S = true → ∀ q ∈ T.parts,
      q.tag :: q.sub :: q.payload ∈ (Depth.system cfg prepared.system).mapClaims.map (encode idOf))
    (capacity : Bridge.capacityRowsU units S.system ≤ 2 ^ 39)
    {bound : Nat} (hbound : bound ≤ 2 ^ 63) (tags : 3 < bound)
    (codesBound : ∀ e ∈ S.buses, e.2.1 < bound) (labels : Periodic.copyKey S.labelTotal < bound)
    (shadowBound : ∀ k < S.shards.length, ((S.layout k).shadow S.width).bound ≤ bound)
    (lookups : Bridge.capacityLookupsU units S.system < bound) (ids : S.system.instances ≤ bound)
    (parts : (S.system.enumerate S.system.lookupCount).length + 1 +
      (tables.map (·.parts.length)).sum < bound)
    (hbits : cfg.bits ≤ 24)
    (req : (Part.request S.width (encode idOf root)).checkRequest S.system
      (encode idOf root) = true)
    (req2 : S.checkRequest2 (Part.request S.width (encode idOf root)) = true)
    (callables : List String) (hid : idOf = callables.idxOf)
    (eids : Claims.ExportedIds compiled prepared cfg callables bound root)
    (enablesOk : ∀ c ∈ plan.singles, checkEnables bound c = true ∨ checkChipEnables c = true)
    {H : Nat → Nat} {HT : Nat → Nat} {rows : Nat}
    (tall : ∀ k < S.shards.length, ((S.layout k).shadow S.width).places.length ≤ H k)
    (tallT : ∀ t T, tables[t]? = some T → T.rows ≤ HT t)
    (shardsFit : ∀ k < S.shards.length, H k ≤ rows)
    (tablesFit : ∀ t < tables.length, HT t ≤ rows)
    {main : Nat → Nat → GF}
    (holds : (pack (compactSystemAirs S H tables HT) rows).Holds main)
    (balanced : Finsupp.mapDomain trimZeros
      ((pack (compactSystemAirs S H tables HT) rows).ledger main +
        S.padded2 (Part.request S.width (encode idOf root))) = 0) :
    let airs := compactSystemAirs S H tables HT
    let mainT := fun t => sliceMain airs main (S.shards.length + t)
    (Periodic.compactRom S tables mainT).Valid ∧
      ∃ value heap calls, ∃ claimed : String → List (Value GF) → Prop,
        Generic.SourceSemantics.ObsFn source.world name args [] value heap calls ∧
        Represents (compiled.traceROM (Periodic.compactRom S tables mainT)) heap value result ∧
        Generic.SourceSemantics.CallsInROM (compiled.traceROM (Periodic.compactRom S tables mainT)) calls ∧
        Generic.SourceSemantics.ClaimTable compiled.Retained claimed (2 ^ 39) ∧
        Generic.SourceSemantics.CallsClaimed compiled.Retained
          (compiled.traceROM (Periodic.compactRom S tables mainT)) claimed calls ∧
        Generic.SourceSemantics.FieldArgsBoundedOn compiled.Retained calls (2 ^ 39) := by
  set airs := compactSystemAirs S H tables HT
  set mainS := sliceMain airs main
  set mainT := fun t => sliceMain airs main (S.shards.length + t)
  have hW4 : 4 ≤ S.width := by
    have keyed := (Periodic.Sharded.check_parts ok).1
    have valid' := S.system.valid_of_checkKeyed keyed
    simpa [Periodic.Sharded.system] using valid'.width.1
  have hIn : ∀ a ∈ airs, Circuit.inBounds a.circuit = true :=
    compactSystemAirs_inBounds hW4 H tables HT
  have hRows : ∀ a ∈ airs, a.rows ≤ rows :=
    compactSystemAirs_rows_le shardsFit tablesFit
  have hStage : StageHolds airs (sliceMain airs main) := pack_holds_sound hIn hRows holds
  have hShardRows : ∀ k < S.shards.length, ∀ p < H k,
      Scalar.Circuit.Satisfies (S.circuit k).constraints (S.assign k (mainS k) p) :=
    (shardAirs_holds_iff S H mainS).mp ((stageHolds_append _ _ _).mp hStage).1
  have hLedger : (pack airs rows).ledger main =
      S.ledger H mainS + Periodic.compactLedger S tables HT mainT := by
    rw [pack_ledger_eq main hIn hRows]
    simp only [airs, compactSystemAirs, stageLedger_append]
    have hLen : (shardAirs S H).length = S.shards.length := by simp [shardAirs]
    rw [hLen, shardAirs_ledger, compactAirs_ledger]
    rfl
  rw [hLedger] at balanced
  exact Claims.narrow_heap_sound_compact_goldilocks_exported_claimed_structural compiled prepared
    certified plan activated entry signed rooted outside entryPlain arguments decoded idOf ok chipsIn
    unrolled circuits wideEq lenG merged tablesOk mapsIn capacity hbound tags codesBound labels
    shadowBound lookups ids parts hbits req req2 callables hid eids enablesOk tall tallT hShardRows
    balanced

end GoldilocksCorollaries

/-- info: 'Aiur.Tiling.SingleCircuit.narrow_compact_single_circuit_sound_goldilocks_exported_claimed_structural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms narrow_compact_single_circuit_sound_goldilocks_exported_claimed_structural

end Aiur.Tiling.SingleCircuit
