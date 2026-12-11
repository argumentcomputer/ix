import Aiur.Optimized.LocalCorrectness
import Aiur.Optimized.LocalWitness
import Aiur.Optimized.MapFacts
import Aiur.Circuit.ProvenanceModel

namespace Aiur.Optimized

variable {F : Type} [Field F] [DecidableEq F]

/-- Internal expressions preserve canonicality and store provenance. Only entry
arguments and fresh hints require validation. Physical layout preserves this
conditional local semantics (including per-chip degree budgets via `ArtifactValid`). -/
theorem ArtifactValid.semanticModel {program : Program F} {entries : List String} {artifact : Artifact F}
    (hvalid : ArtifactValid program entries artifact) : artifact.unmerged.ProvenanceModel program := by
  have declarations := typecheck_declarations hvalid.typechecked
  refine ⟨declarations, ?_, ?_, ?_, ?_⟩
  · intro rom rule signature found
    cases rule with
    | node chip row lookup _ =>
        obtain ⟨function, functionFound, lowered⟩ := hvalid.find_chip lookup
        have names : chip.name = row.chip := by simpa using List.find?_some lookup
        have sourceSignature : program.findSignature? chip.name = some ⟨function.params, function.result⟩ := by
          rw [names]
          exact Program.signature_of_function functionFound
        change program.findSignature? chip.name = some signature at found
        obtain rfl := Option.some.inj (found.symm.trans sourceSignature)
        simpa only [Circuit.RuleInstance.conclusion, Circuit.Chip.receive, List.map_map,
          Function.comp_def, WireValue.type_map] using lowered.interface.2.1
    | table message member =>
        obtain ⟨args, constant, arguments, decoded, absent, looked⟩ := hvalid.map_spec member
        obtain ⟨map, _, mapFound, types, _, _, _, _⟩ := lookupMap_spec looked
        have signatureFound := Program.signature_of_map absent mapFound
        obtain rfl := Option.some.inj (found.symm.trans signatureFound)
        exact arguments.types.symm.trans types.symm
  · intro rom rule signature found
    cases rule with
    | node chip row lookup _ =>
        obtain ⟨function, functionFound, lowered⟩ := hvalid.find_chip lookup
        have names : chip.name = row.chip := by simpa using List.find?_some lookup
        have sourceSignature : program.findSignature? chip.name = some ⟨function.params, function.result⟩ := by
          rw [names]
          exact Program.signature_of_function functionFound
        change program.findSignature? chip.name = some signature at found
        obtain rfl := Option.some.inj (found.symm.trans sourceSignature)
        exact lowered.interface.2.2
    | table message member =>
        obtain ⟨args, constant, arguments, decoded, absent, looked⟩ := hvalid.map_spec member
        obtain ⟨map, _, mapFound, _, _, _, _, typed⟩ := lookupMap_spec looked
        have signatureFound := Program.signature_of_map absent mapFound
        obtain rfl := Option.some.inj (found.symm.trans signatureFound)
        have resultType := (WireValue.decode_spec decoded).1
        simp only [Value.hasType, Bool.and_eq_true, decide_eq_true_eq] at typed
        exact resultType.symm.trans (by simpa using typed.1)
  · intro rom romValid rule calls premises callProvenance args arguments trusted
    cases rule with
    | node chip row lookup rowValid =>
        obtain ⟨function, found, lowered⟩ := hvalid.find_chip lookup
        have interface := lowered.interface
        obtain ⟨_, logical, cl, _, _, lowered, rfl⟩ := lowered
        obtain ⟨p', hperm, assignment, logicalValid, conclusion, requires⟩ :=
          (cl.equivalent rom (cl.chip.receive row) (cl.chip.premises row)).mpr
            ⟨cl.chip.premises row, List.Perm.refl _, {row with chip := cl.chip.name}, rfl, rowValid, rfl, rfl⟩
        have logicalArguments : DecodesValues program.enums (logical.conclusion assignment).args args := by
          simpa only [conclusion, Circuit.RuleInstance.conclusion] using arguments
        obtain ⟨result, decoded, evaluated, resultTrusted⟩ :=
          Compiler.function_sound declarations hvalid.tags lowered
            (typecheck_function hvalid.typechecked (List.mem_of_find?_eq_some found))
            romValid (sourceCalls := calls)
            (CallGuard.all _ _ _) logicalValid (by
            intro premise member values argumentDecode trusted _
            have hmem : premise ∈ cl.chip.premises row := hperm.subset (requires ▸ member)
            exact premises premise hmem values argumentDecode trusted)
            callProvenance logicalArguments trusted trivial
        rw [conclusion] at decoded
        refine ⟨result, decoded, ⟨_, _, ?_, evaluated⟩, resultTrusted⟩
        have types : function.params.map Prod.snd = args.map Value.type := by
          rw [arguments.types]
          simpa only [Circuit.RuleInstance.conclusion, Circuit.Chip.receive, List.map_map, Function.comp_def, WireValue.type_map]
            using interface.2.1.symm
        apply prepareCall_of_types (fn := function) ?_ types arguments.wellFormed
        change program.findFunction? cl.chip.name = some function
        rw [interface.1, Circuit.findFunction_name found]
        exact found
    | table message member =>
        obtain ⟨mapArgs, constant, mapArguments, decoded, absent, looked⟩ := hvalid.map_spec member
        have same := arguments.unique mapArguments
        subst mapArgs
        exact ⟨constant.toValue, decoded,
          ⟨_, _, prepareCall_map absent looked, (ROMEvalExprWith.constant_iff constant).mpr rfl⟩,
          .of_pointerFree constant.toValue (Constant.toValue_pointerFree constant)⟩
  · intro rom calls sourceCalls typed callComplete name args result step
    obtain ⟨locals, body, prepared, evaluated⟩ := step
    rcases prepareCall_spec prepared with function | table
    · obtain ⟨function, found, types, formed, rfl, rfl⟩ := function
      obtain ⟨chip, lookup, lowered⟩ := hvalid.find_function found
      have interface := lowered.interface
      obtain ⟨_, logical, cl, _, _, lowered, rfl⟩ := lowered
      have checked := typecheck_function hvalid.typechecked (List.mem_of_find?_eq_some found)
      obtain ⟨assignment, logicalValid, arguments, decoded, premises⟩ :=
        Compiler.function_complete declarations hvalid.tags lowered typed callComplete checked types formed evaluated
      obtain ⟨p', hperm, row, rowName, rowValid, conclusion, requires⟩ :=
        (cl.equivalent rom (logical.conclusion assignment) (logical.premises assignment)).mp
          ⟨logical.premises assignment, List.Perm.refl _, assignment, logicalValid, rfl, rfl⟩
      have functionName := Circuit.findFunction_name found
      have rowLookup : artifact.unmerged.findChip? row.chip = some cl.chip := by
        rw [rowName, interface.1, functionName]
        exact lookup
      refine ⟨.node cl.chip row rowLookup rowValid, interface.1.trans functionName, ?_, ?_, ?_⟩
      · simpa only [Circuit.RuleInstance.conclusion, conclusion] using arguments
      · simpa only [Circuit.RuleInstance.conclusion, conclusion] using decoded
      · intro premise member
        have hmem : premise ∈ logical.premises assignment :=
          hperm.subset (requires ▸ member)
        exact premises premise hmem
    · obtain ⟨constant, _, looked, rfl, rfl⟩ := table
      obtain rfl := (ROMEvalExprWith.constant_iff constant).mp evaluated
      obtain ⟨wires, output, arguments, decoded, member⟩ := hvalid.map_lookup looked
      exact ⟨.table ⟨name, wires, output⟩ member, rfl, arguments, decoded,
        by simp [Circuit.RuleInstance.premises]⟩

/-- Selected entry chips validate every argument, including unused ones.
Internal chips rely on the caller's canonical-value invariant instead. -/
theorem ArtifactValid.entry_arguments {program : Program F} {entries : List String}
    {artifact : Artifact F} (hvalid : ArtifactValid program entries artifact)
    {rom : WireROM F} (rule : Circuit.RuleInstance artifact.unmerged rom)
    (entry : rule.conclusion.channel ∈ entries) :
    ∃ args, DecodesValues program.enums rule.conclusion.args args := by
  cases rule with
  | node chip row lookup rowValid =>
      obtain ⟨function, _, lowered⟩ := hvalid.find_chip lookup
      have interface := lowered.interface
      obtain ⟨_, logical, cl, _, _, lowered, rfl⟩ := lowered
      have selected : entries.contains function.name = true := by
        apply List.contains_iff_mem.mpr
        simpa only [Circuit.RuleInstance.conclusion, Circuit.Chip.receive, interface.1] using entry
      rw [selected] at lowered
      obtain ⟨_, _, assignment, logicalValid, conclusion, _⟩ :=
        (cl.equivalent rom (cl.chip.receive row) (cl.chip.premises row)).mpr
          ⟨cl.chip.premises row, List.Perm.refl _, {row with chip := cl.chip.name}, rfl, rowValid, rfl, rfl⟩
      obtain ⟨args, decoded⟩ := Compiler.function_arguments_sound
        (typecheck_declarations hvalid.typechecked) hvalid.tags lowered logicalValid
      exact ⟨args, by simpa only [conclusion, Circuit.RuleInstance.conclusion] using decoded⟩
  | table message member =>
      obtain ⟨args, _, arguments, _⟩ := hvalid.map_spec member
      exact ⟨args, arguments⟩

/-- Internal expressions preserve canonicality and store provenance. Only entry
arguments and fresh hints require validation. Physical layout preserves this
conditional local semantics. -/
theorem compile_semanticModel {program : Program F} {entries : List String} {config : Config} {artifact : Artifact F}
    (compiled : compile program entries config = .ok artifact) : artifact.unmerged.ProvenanceModel program :=
  (compile_valid compiled).semanticModel

/-- Selected entry chips validate every argument, including unused ones.
Internal chips rely on the caller's canonical-value invariant instead. -/
theorem compile_entry_arguments {program : Program F} {entries : List String} {config : Config}
    {artifact : Artifact F} (compiled : compile program entries config = .ok artifact)
    {rom : WireROM F} (rule : Circuit.RuleInstance artifact.unmerged rom)
    (entry : rule.conclusion.channel ∈ entries) :
    ∃ args, DecodesValues program.enums rule.conclusion.args args :=
  (compile_valid compiled).entry_arguments rule entry

end Aiur.Optimized
