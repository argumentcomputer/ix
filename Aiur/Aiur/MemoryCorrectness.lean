import Aiur.Memory.Soundness
import Aiur.Memory.Completeness
import Aiur.Memory.WireEncoding
import Aiur.Completeness
import Aiur.MemoSoundness
import Aiur.Circuit.Entry
import Aiur.EvalCorrectness
import Aiur.InputTypes

namespace Aiur

/-- Canonical entry values: the address map is immaterial because arguments contain no pointers. -/
def entryValues [Zero F] (args : List (SourceValue F)) : List (Value F) :=
  args.map (Value.mapAddress (fun _ => 0))

theorem entryValues_eq [Zero F] {args : List (SourceValue F)}
    (free : ∀ value ∈ args, value.pointerFree = true) (encode : Nat → F) :
    args.map (Value.mapAddress encode) = entryValues args :=
  List.map_congr_left (fun value member => value.mapAddress_free (free value member) _ _)

/-- Public acceptance of the canonical flat encodings of semantic entry values. -/
def Circuit.EncodedEntryDerives [Field F] [DecidableEq F] (system : Circuit.System F)
    (name : String) (args : List (Value F)) (result : Value F) : Prop :=
  ∃ wires output, DecodesValues system.enums wires args ∧ output.decode system.enums = some result ∧
    Circuit.EntryDerives system ⟨name, wires, output⟩

/-- The same public claim with a finite memoized graph. Cycles remain permitted. -/
def Circuit.EncodedMemoEntryDerives [Field F] [DecidableEq F] (system : Circuit.System F)
    (name : String) (args : List (Value F)) (result : Value F) : Prop :=
  ∃ wires output, DecodesValues system.enums wires args ∧ output.decode system.enums = some result ∧
    Circuit.MemoEntryDerives system ⟨name, wires, output⟩

theorem Circuit.EncodedEntryDerives.memo [Field F] [DecidableEq F]
    {system : Circuit.System F} {name : String} {args : List (Value F)} {result : Value F}
    (accepted : Circuit.EncodedEntryDerives system name args result) :
    Circuit.EncodedMemoEntryDerives system name args result := by
  obtain ⟨wires, output, arguments, decoded, tree⟩ := accepted
  exact ⟨wires, output, arguments, decoded, tree.memo⟩

private theorem public_arguments [Field F] [DecidableEq F] {decls : Declarations}
    {wires : List (WireValue F)} {values : List (Value F)}
    (arguments : DecodesValues decls wires values)
    (free : ∀ value ∈ values, value.type.pointerFree decls = true) :
    ∀ wire ∈ wires, wire.type.pointerFree decls = true := by
  induction arguments with
  | nil => simp
  | @cons wire value wires values head tail ih =>
      have headFree := free value (by simp)
      rw [(WireValue.decode_spec head).1] at headFree
      simpa using And.intro headFree (ih (fun v h => free v (by simp [h])))

private theorem decoded_public_arguments [Field F] [DecidableEq F] {decls : Declarations}
    {wires : List (WireValue F)} {values : List (Value F)}
    (arguments : DecodesValues decls wires values)
    (free : ∀ wire ∈ wires, wire.type.pointerFree decls = true) :
    ∀ value ∈ values, value.type.pointerFree decls = true := by
  induction arguments with
  | nil => simp
  | @cons wire value wires values head tail ih =>
      have spec := WireValue.decode_spec head
      have valid : value.type.pointerFree decls = true := by
        rw [spec.1]; exact free wire (by simp)
      simpa only [List.mem_cons, forall_eq_or_imp] using
        And.intro valid (ih (fun w h => free w (by simp [h])))

/-- Completeness uses an injection only on allocated locations; enums need no extra execution premise. -/
theorem compiler_heap_complete [Field F] [DecidableEq F]
    {program : Program F} {system : Circuit.System F}
    (compiled : Circuit.compile program = .ok system)
    {name : String} {args : List (SourceValue F)} {value : SourceValue F} {heap : Heap F}
    (entry : checkEntry program name = .ok ()) (evaluated : ExactEvalFn program name args [] value heap)
    (encode : Nat → F)
    (distinct : ∀ i j, i < heap.length → j < heap.length → encode i = encode j → i = j) :
    Circuit.EncodedEntryDerives system name (entryValues args) (value.mapAddress encode) := by
  have stages := Circuit.compile_stages compiled
  have declarations := typecheck_declarations stages.1
  have baseEval := evaluated.toEvalFn
  have free := baseEval.public_pointerFree entry
  have heapGood := (baseEval.heap_good stages.1 (by simp [Heap.Good])
    (fun arg member => Value.pointerNames_of_free (free arg member))).2
  let table := ROM.ofHeap heap encode
  have good := ROM.ofHeap_good heapGood encode
  have decodeTable := ROM.decode_encode declarations stages.2.1 good
  have body := evaluated.toROM (ROM.ofHeap_cells heap encode) distinct
  have encodedBody : ROMEvalCall ((table.encode program.enums).decode program.enums) program name
      (args.map (Value.mapAddress encode)) (value.mapAddress encode) := by
    rw [decodeTable]; exact body
  obtain ⟨wires, output, arguments, decoded, derives⟩ := evaluation_complete compiled encodedBody
  rw [entryValues_eq free encode] at arguments
  have argsFree : ∀ arg ∈ entryValues args, arg.type.pointerFree program.enums = true := by
    intro arg member
    obtain ⟨source, sourceMember, rfl⟩ := List.mem_map.mp member
    simpa using (baseEval.publicArguments entry source sourceMember).1
  have tableValid := ROM.encode_valid declarations good (ROM.ofHeap_valid heap encode distinct)
  refine ⟨wires, output, ?_, ?_, ?_⟩
  · simpa only [stages.2.2.2.1] using arguments
  · simpa only [stages.2.2.2.1] using decoded
  · refine ⟨?_, ?_, table.encode program.enums, tableValid, derives⟩
    · exact ⟨by simpa only [stages.2.2.2.1] using arguments.each,
        by simpa only [stages.2.2.2.1] using
          (show ∃ value, output.decode program.enums = some value from ⟨_, decoded⟩)⟩
    · simpa only [stages.2.2.2.1, Circuit.Message.PublicArguments] using public_arguments arguments argsFree

/-- Allocation capacity and tag injectivity are separate: compilation already checks the latter. -/
theorem compiler_heap_complete_finite [Field F] [DecidableEq F] [Fintype F]
    {program : Program F} {system : Circuit.System F}
    (compiled : Circuit.compile program = .ok system)
    {name : String} {args : List (SourceValue F)} {value : SourceValue F} {heap : Heap F}
    (entry : checkEntry program name = .ok ()) (evaluated : ExactEvalFn program name args [] value heap)
    (capacity : heap.length ≤ Fintype.card F) :
    ∃ encode : Nat → F, Circuit.EncodedEntryDerives system name (entryValues args) (value.mapAddress encode) := by
  obtain ⟨encode, distinct⟩ := heap_address_embedding heap capacity
  exact ⟨encode, compiler_heap_complete compiled entry evaluated encode distinct⟩

/-- A successful executable run supplies a witness when its allocations fit the field. -/
theorem compiler_run_complete [Field F] [DecidableEq F] [Fintype F]
    {program : Program F} {system : Circuit.System F}
    (compiled : Circuit.compile program = .ok system)
    {name : String} {args : List (SourceValue F)} {fuel : Nat}
    {value : SourceValue F} {heap : Heap F} {hints : HintProvider F program.enums}
    (executed : run program name args fuel hints = .ok (value, heap)) (capacity : heap.length ≤ Fintype.card F) :
    ∃ encode : Nat → F, Circuit.EncodedEntryDerives system name (entryValues args) (value.mapAddress encode) := by
  obtain ⟨_, entry, locals, expr, prepared, body⟩ := run_eq_ok_iff.mp executed
  exact compiler_heap_complete_finite compiled entry (.intro prepared (evalExpr_spec_exact body)) capacity

/-- Memoized completeness reuses the same tree witness and allocation bound. -/
theorem memo_run_complete [Field F] [DecidableEq F] [Fintype F]
    {program : Program F} {system : Circuit.System F}
    (compiled : Circuit.compile program = .ok system)
    {name : String} {args : List (SourceValue F)} {fuel : Nat}
    {value : SourceValue F} {heap : Heap F} {hints : HintProvider F program.enums}
    (executed : run program name args fuel hints = .ok (value, heap)) (capacity : heap.length ≤ Fintype.card F) :
    ∃ encode : Nat → F, Circuit.EncodedMemoEntryDerives system name (entryValues args) (value.mapAddress encode) := by
  obtain ⟨encode, tree⟩ := compiler_run_complete compiled executed capacity
  exact ⟨encode, tree.memo⟩

/-- Soundness realizes decoded circuit values by fresh source allocations, allowing address sharing. -/
theorem compiler_heap_sound [Field F] [DecidableEq F]
    {program : Program F} {system : Circuit.System F}
    (compiled : Circuit.compile program = .ok system) {rom : WireROM F} (valid : rom.Valid)
    {name : String} {args : List (SourceValue F)} {result : Value F}
    (entry : checkEntry program name = .ok ())
    {wires : List (WireValue F)} {output : WireValue F}
    (derived : Circuit.CircuitEvaluates system rom name wires output)
    (arguments : DecodesValues program.enums wires (entryValues args))
    (decoded : output.decode program.enums = some result) :
    ∃ source heap, EvalFn program name args [] source heap ∧
      Represents (rom.decode program.enums) heap source result := by
  have evaluated := compiler_sound compiled derived arguments decoded
  have free : ∀ value ∈ args, value.pointerFree = true := by
    intro value member
    have valid := evaluated.publicArguments entry (value.mapAddress (fun _ => 0))
      (List.mem_map.mpr ⟨value, member, rfl⟩)
    exact Value.pointerFree_of_type (by simpa using valid.1) (by simpa using valid.2)
  have relatedArgs : RepresentsArgs (rom.decode program.enums) [] args (entryValues args) := by
    apply List.forall₂_map_right_iff.mpr
    exact List.forall₂_same.mpr (fun value member =>
      Represents.of_pointerFree value (free value member) _)
  obtain ⟨source, heap, evaluated, _, related⟩ := evaluated.realize (WireROM.decode_valid valid) relatedArgs
  exact ⟨source, heap, evaluated, related⟩

/-- Pointer-free decoded results agree exactly with source evaluation. -/
theorem compiler_entry_sound [Field F] [DecidableEq F]
    {program : Program F} {system : Circuit.System F}
    (compiled : Circuit.compile program = .ok system)
    {name : String} {args : List (SourceValue F)} {result : Value F}
    (accepted : Circuit.EncodedEntryDerives system name (entryValues args) result)
    (free : result.pointerFree = true) :
    EvalCall program name args (result.mapAddress (fun _ => 0)) := by
  obtain ⟨wires, output, arguments, decoded, _, argumentsFree, rom, valid, derived⟩ := accepted
  have enums := (Circuit.compile_stages compiled).2.2.2.1
  rw [enums] at arguments decoded argumentsFree
  have sourceFree := decoded_public_arguments arguments argumentsFree
  have entry : checkEntry program name = .ok () :=
    (compiler_sound compiled derived arguments decoded).entry_of_publicArguments sourceFree
  obtain ⟨source, heap, evaluated, related⟩ := compiler_heap_sound compiled valid entry derived arguments decoded
  rw [related.pointerFree_eq free] at evaluated
  exact ⟨entry, heap, evaluated⟩

/-- Acyclic memoized call graphs have heap soundness without a totality hypothesis. -/
theorem memo_acyclic_heap_sound [Field F] [DecidableEq F]
    {program : Program F} {system : Circuit.System F}
    (compiled : Circuit.compile program = .ok system) {rom : WireROM F} (valid : rom.Valid)
    {name : String} {args : List (SourceValue F)} {result : Value F}
    (entry : checkEntry program name = .ok ())
    {wires : List (WireValue F)} {output : WireValue F}
    (graph : Circuit.MemoDerivation system rom ⟨name, wires, output⟩) (acyclic : graph.Acyclic)
    (arguments : DecodesValues program.enums wires (entryValues args))
    (decoded : output.decode program.enums = some result) :
    ∃ source heap, EvalFn program name args [] source heap ∧
      Represents (rom.decode program.enums) heap source result :=
  compiler_heap_sound compiled valid entry (graph.derives_of_acyclic acyclic) arguments decoded

end Aiur

namespace Aiur

mutual
  private theorem Pattern.bindings_represents_mapAddress [DecidableEq F]
      {rom : ROM F} {heap : Heap F} {encode : Nat → F}
      {pattern : Pattern F} {value : SourceValue F} {locals : Environment F Nat}
      (rep : Represents rom heap value (value.mapAddress encode))
      (matched : pattern.bindings value = some locals) :
      ∀ binding ∈ locals, Represents rom heap binding.2 (binding.2.mapAddress encode) := by
    cases pattern with
    | wildcard =>
        simp only [Pattern.bindings, Option.some.injEq] at matched
        subst locals
        simp
    | bind name =>
        simp only [Pattern.bindings, Option.some.injEq] at matched
        subst locals
        simpa using rep
    | literal literal =>
        cases value with
        | tuple | ptr | construct => simp [Pattern.bindings] at matched
        | field x =>
            simp only [Pattern.bindings] at matched
            split at matched <;> cases matched
            simp
    | tuple patterns =>
        cases value with
        | field | ptr | construct => simp [Pattern.bindings] at matched
        | tuple values =>
            simp only [Pattern.bindings] at matched
            simp only [Value.mapAddress] at rep
            cases rep with
            | tuple items =>
                exact Pattern.bindingsList_represents_mapAddress
                  (List.forall₂_same.mp (List.forall₂_map_right_iff.mp items)) matched
    | construct name ctor patterns =>
        cases value with
        | field | ptr | tuple => simp [Pattern.bindings] at matched
        | construct actual constructor values =>
            simp only [Pattern.bindings] at matched
            split at matched
            · simp only [Value.mapAddress] at rep
              cases rep with
              | construct items =>
                  exact Pattern.bindingsList_represents_mapAddress
                    (List.forall₂_same.mp (List.forall₂_map_right_iff.mp items)) matched
            · cases matched
  termination_by sizeOf pattern

  private theorem Pattern.bindingsList_represents_mapAddress [DecidableEq F]
      {rom : ROM F} {heap : Heap F} {encode : Nat → F}
      {patterns : List (Pattern F)} {values : List (SourceValue F)} {locals : Environment F Nat}
      (reps : ∀ value ∈ values, Represents rom heap value (value.mapAddress encode))
      (matched : Pattern.bindingsList patterns values = some locals) :
      ∀ binding ∈ locals, Represents rom heap binding.2 (binding.2.mapAddress encode) := by
    cases patterns with
    | nil => cases values <;> simp_all [Pattern.bindingsList]
    | cons pattern patterns =>
        cases values with
        | nil => simp [Pattern.bindingsList] at matched
        | cons value values =>
            simp only [Pattern.bindingsList] at matched
            obtain ⟨head, headRun, rest⟩ := Option.bind_eq_some_iff.mp matched
            obtain ⟨tail, tailRun, finished⟩ := Option.bind_eq_some_iff.mp rest
            simp only [Option.pure_def, Option.some.injEq] at finished
            subst locals
            have h := Pattern.bindings_represents_mapAddress (reps _ (by simp)) headRun
            have t := Pattern.bindingsList_represents_mapAddress (fun v hv => reps v (by simp [hv])) tailRun
            simpa only [List.mem_append, or_imp, forall_and] using And.intro h t
  termination_by sizeOf patterns
end

private theorem selectArm_represents_mapAddress [DecidableEq F]
    {rom : ROM F} {heap : Heap F} {encode : Nat → F}
    {value : SourceValue F} {arms : List (Pattern F × Expr F)}
    {locals : Environment F Nat} {body : Expr F}
    (rep : Represents rom heap value (value.mapAddress encode))
    (selected : selectArm value arms = some (locals, body)) :
    ∀ binding ∈ locals, Represents rom heap binding.2 (binding.2.mapAddress encode) := by
  induction arms with
  | nil => simp [selectArm] at selected
  | cons arm arms ih =>
      rcases arm with ⟨pattern, branch⟩
      cases matched : pattern.bindings value with
      | none => exact ih (by simpa [selectArm, matched] using selected)
      | some bindings =>
          simp [selectArm, matched] at selected
          rcases selected with ⟨rfl, rfl⟩
          exact Pattern.bindings_represents_mapAddress rep matched

/-- Source expression evaluation preserves `Represents` relative to any ROM
containing all final encoded heap cells. -/
theorem EvalExpr.represents_mapAddress [Field F] [DecidableEq F] {program : Program F}
    {rom : ROM F} {encode : Nat → F}
    {locals : Environment F Nat} {expr : Expr F} {before after : Heap F} {value : SourceValue F}
    (evaluated : EvalExpr program locals expr before value after) :
    HeapCells rom encode after →
    (∀ (i : Nat) stored, before[i]? = some stored → Represents rom before stored (stored.mapAddress encode)) →
    (∀ binding ∈ locals, Represents rom before binding.2 (binding.2.mapAddress encode)) →
      Represents rom after value (value.mapAddress encode) ∧
        ∀ (i : Nat) stored, after[i]? = some stored → Represents rom after stored (stored.mapAddress encode) := by
  induction evaluated using EvalExpr.rec
    (motive_2 := fun locals exprs before values after _ =>
      HeapCells rom encode after →
      (∀ (i : Nat) stored, before[i]? = some stored → Represents rom before stored (stored.mapAddress encode)) →
      (∀ binding ∈ locals, Represents rom before binding.2 (binding.2.mapAddress encode)) →
        (∀ value ∈ values, Represents rom after value (value.mapAddress encode)) ∧
          ∀ (i : Nat) stored, after[i]? = some stored → Represents rom after stored (stored.mapAddress encode))
    (motive_3 := fun name args before value after _ =>
      HeapCells rom encode after →
      (∀ (i : Nat) stored, before[i]? = some stored → Represents rom before stored (stored.mapAddress encode)) →
      (∀ arg ∈ args, Represents rom before arg (arg.mapAddress encode)) →
        Represents rom after value (value.mapAddress encode) ∧
          ∀ (i : Nat) stored, after[i]? = some stored → Represents rom after stored (stored.mapAddress encode)) with
  | literal =>
      intro _ heapRep _
      exact ⟨by simpa only [Value.mapAddress] using Represents.field, heapRep⟩
  | var lookup =>
      intro _ heapRep envRep
      exact ⟨envRep _ (List.mem_of_find?_eq_some lookup), heapRep⟩
  | tuple _ ih =>
      intro cells heapRep envRep
      obtain ⟨valuesRep, heapRepAfter⟩ := ih cells heapRep envRep
      exact ⟨by simpa only [Value.mapAddress] using
        Represents.tuple (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr valuesRep)),
        heapRepAfter⟩
  | construct _ ih =>
      intro cells heapRep envRep
      obtain ⟨valuesRep, heapRepAfter⟩ := ih cells heapRep envRep
      exact ⟨by simpa only [Value.mapAddress] using
        Represents.construct (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr valuesRep)),
        heapRepAfter⟩
  | @project locals expr before input after index result _ projected ih =>
      intro cells heapRep envRep
      obtain ⟨inputRep, heapRepAfter⟩ := ih cells heapRep envRep
      cases input with
      | field | ptr | construct => cases projected
      | tuple items =>
          cases found : items[index]? with
          | none => simp [projectValue, found] at projected
          | some item =>
              simp [projectValue, found, pure, Except.pure] at projected
              subst result
              simp only [Value.mapAddress] at inputRep
              cases inputRep with
              | tuple itemsRep =>
                  exact ⟨List.forall₂_same.mp (List.forall₂_map_right_iff.mp itemsRep) item
                    (List.mem_of_getElem? found), heapRepAfter⟩
  | letValue valueEval matched bodyEval valueIH bodyIH =>
      intro cells heapRep envRep
      have hg := bodyEval.grows
      obtain ⟨inputRep, heapRepMid⟩ := valueIH (cells.of_prefix hg) heapRep envRep
      have bindingsRep := Pattern.bindings_represents_mapAddress inputRep matched
      refine bodyIH cells heapRepMid ?_
      intro binding member
      rcases List.mem_append.mp member with member | member
      · exact bindingsRep binding member
      · exact (envRep binding member).mono valueEval.grows
  | @store locals expr before input middle _ ih =>
      intro cells heapRep envRep
      have grow : middle <+: middle ++ [input] := ⟨[input], rfl⟩
      obtain ⟨inputRep, heapRepMid⟩ := ih (cells.of_prefix grow) heapRep envRep
      have inputRepAfter := inputRep.mono grow
      have source : (middle ++ [input])[middle.length]? = some input := by simp
      have cell := cells middle.length input source
      refine ⟨by simpa only [Value.mapAddress, Value.type_mapAddress] using
        Represents.ptr source cell inputRepAfter, ?_⟩
      intro i stored found
      by_cases hlt : i < middle.length
      · rw [List.getElem?_append_left hlt] at found
        exact (heapRepMid i stored found).mono grow
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at found
        cases hidx : i - middle.length with
        | zero =>
            simp [hidx] at found
            subst stored
            exact inputRepAfter
        | succ k => simp [hidx] at found
  | @load locals expr before input after result _ loaded ih =>
      intro cells heapRep envRep
      obtain ⟨_, heapRepAfter⟩ := ih cells heapRep envRep
      cases input with
      | field | tuple | construct => cases loaded
      | ptr target address =>
          cases found : after[address]? with
          | none => simp [loadValue, found] at loaded
          | some stored =>
              by_cases typed : stored.type = target
              · simp [loadValue, found, typed, pure, Except.pure, bind, Except.bind] at loaded
                subst result
                exact ⟨heapRepAfter address stored found, heapRepAfter⟩
              · simp [loadValue, found, typed] at loaded
  | hint _ _ ih =>
      intro cells heapRep envRep
      obtain ⟨_, heapRepAfter⟩ := ih cells heapRep envRep
      exact ⟨Represents.of_pointerFree _ (Constant.toValue_pointerFree _) encode, heapRepAfter⟩
  | @neg locals expr before input after result _ operation ih =>
      intro cells heapRep envRep
      obtain ⟨_, heapRepAfter⟩ := ih cells heapRep envRep
      cases input with
      | field x =>
          cases operation
          exact ⟨by simpa only [Value.mapAddress] using Represents.field, heapRepAfter⟩
      | tuple | ptr | construct => cases operation
  | @assertEq locals lhs before x middle rhs y after op result leftEval rightEval operation leftIH rightIH =>
      intro cells heapRep envRep
      have hg := rightEval.grows
      obtain ⟨_, heapRepMid⟩ := leftIH (cells.of_prefix hg) heapRep envRep
      obtain ⟨_, heapRepAfter⟩ := rightIH cells heapRepMid (fun b m => (envRep b m).mono leftEval.grows)
      have hunit := (evalAssertEq_ok.mp operation).2.2
      subst result
      exact ⟨by simpa only [Value.mapAddress, List.map_nil] using Represents.tuple .nil, heapRepAfter⟩
  | ptrEq leftEval rightEval _ _ _ leftIH rightIH =>
      intro cells heapRep envRep
      have hg := rightEval.grows
      obtain ⟨_, heapRepMid⟩ := leftIH (cells.of_prefix hg) heapRep envRep
      obtain ⟨_, heapRepAfter⟩ := rightIH cells heapRepMid (fun b m => (envRep b m).mono leftEval.grows)
      exact ⟨by simpa only [Value.mapAddress] using Represents.field, heapRepAfter⟩
  | @binary locals lhs before x middle rhs y after op result leftEval rightEval operation leftIH rightIH =>
      intro cells heapRep envRep
      have hg := rightEval.grows
      obtain ⟨_, heapRepMid⟩ := leftIH (cells.of_prefix hg) heapRep envRep
      obtain ⟨_, heapRepAfter⟩ := rightIH cells heapRepMid (fun b m => (envRep b m).mono leftEval.grows)
      cases x with
      | tuple | ptr | construct => cases operation
      | field x =>
          cases y with
          | tuple | ptr | construct => cases operation
          | field y =>
              cases op <;> simp only [evalBinOp] at operation
              all_goals first
                | (split at operation <;> cases operation
                   exact ⟨by simpa only [Value.mapAddress] using Represents.field, heapRepAfter⟩)
                | (cases operation
                   exact ⟨by simpa only [Value.mapAddress] using Represents.field, heapRepAfter⟩)
  | call _ calleeEval argsIH callIH =>
      intro cells heapRep envRep
      have hg := calleeEval.grows
      obtain ⟨argsRep, heapRepMid⟩ := argsIH (cells.of_prefix hg) heapRep envRep
      exact callIH cells heapRepMid argsRep
  | matchValue valueEval selected branchEval valueIH bodyIH =>
      intro cells heapRep envRep
      have hg := branchEval.grows
      obtain ⟨inputRep, heapRepMid⟩ := valueIH (cells.of_prefix hg) heapRep envRep
      have bindingsRep := selectArm_represents_mapAddress inputRep selected
      refine bodyIH cells heapRepMid ?_
      intro binding member
      rcases List.mem_append.mp member with member | member
      · exact bindingsRep binding member
      · exact (envRep binding member).mono valueEval.grows
  | nil =>
      rename_i cells heapRep envRep
      exact ⟨by simp, heapRep⟩
  | cons headEval tailEval headIH tailIH =>
      rename_i cells heapRep envRep
      have hg := tailEval.grows
      obtain ⟨headRep, heapRepMid⟩ := headIH (cells.of_prefix hg) heapRep envRep
      obtain ⟨tailRep, heapRepAfter⟩ := tailIH cells heapRepMid (fun b m => (envRep b m).mono headEval.grows)
      refine ⟨?_, heapRepAfter⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact headRep.mono hg
      · exact tailRep v hv
  | intro prepared _ bodyIH =>
      rename_i cells heapRep argsRep
      rcases prepareCall_spec prepared with function | table
      · obtain ⟨fn, _, _, _, rfl, rfl⟩ := function
        exact bodyIH cells heapRep (fun binding member => argsRep binding.2 (List.of_mem_zip member).2)
      · obtain ⟨_, _, _, rfl, rfl⟩ := table
        exact bodyIH cells heapRep (by simp)

/-- Function-level form of `EvalExpr.represents_mapAddress`. -/
theorem EvalFn.represents_mapAddress [Field F] [DecidableEq F] {program : Program F}
    {rom : ROM F} {encode : Nat → F}
    {name : String} {args : List (SourceValue F)} {before after : Heap F} {value : SourceValue F}
    (evaluated : EvalFn program name args before value after)
    (cells : HeapCells rom encode after)
    (heapRep : ∀ (i : Nat) stored, before[i]? = some stored → Represents rom before stored (stored.mapAddress encode))
    (argsRep : ∀ arg ∈ args, Represents rom before arg (arg.mapAddress encode)) :
    Represents rom after value (value.mapAddress encode) ∧
      ∀ (i : Nat) stored, after[i]? = some stored → Represents rom after stored (stored.mapAddress encode) := by
  cases evaluated with
  | intro prepared body =>
      rcases prepareCall_spec prepared with function | table
      · obtain ⟨fn, _, _, _, rfl, rfl⟩ := function
        exact body.represents_mapAddress cells heapRep
          (fun binding member => argsRep binding.2 (List.of_mem_zip member).2)
      · obtain ⟨_, _, _, rfl, rfl⟩ := table
        exact body.represents_mapAddress cells heapRep (by simp)

/-- Reusable bridge for forward completeness: encoding `ROM.ofHeap heap encode`
under `program.enums` and decoding back preserves every allocated heap cell
(`HeapCells`) and realizes the returned value (`Represents`). -/
theorem represents_of_ofHeap_encode [Field F] [DecidableEq F]
    {program : Program F} (checked : typecheck program = .ok ())
    (tags : program.enums.tagsValid F = true)
    {name : String} {args : List (SourceValue F)} {value : SourceValue F} {heap : Heap F}
    (entry : checkEntry program name = .ok ())
    (evaluated : EvalFn program name args [] value heap)
    (encode : Nat → F) :
    let rom := (ROM.ofHeap heap encode).encode program.enums
    HeapCells (rom.decode program.enums) encode heap ∧
      Represents (rom.decode program.enums) heap value (value.mapAddress encode) := by
  have declarations := typecheck_declarations checked
  have free := evaluated.public_pointerFree entry
  have heapGood := (evaluated.heap_good checked (by simp [Heap.Good])
    (fun arg member => Value.pointerNames_of_free (free arg member))).2
  have decodeTable := ROM.decode_encode declarations tags (ROM.ofHeap_good heapGood encode)
  have cells : HeapCells (((ROM.ofHeap heap encode).encode program.enums).decode program.enums)
      encode heap := by
    rw [decodeTable]
    exact ROM.ofHeap_cells heap encode
  exact ⟨cells, (evaluated.represents_mapAddress cells (by simp) (fun arg member =>
    Represents.of_pointerFree arg (free arg member) encode)).1⟩

/-- Heap completeness exposing the concrete encoded ROM together with both
`HeapCells` and `Represents` on pointer-bearing return values. -/
theorem compiler_heap_complete_represents [Field F] [DecidableEq F]
    {program : Program F} {system : Circuit.System F}
    (compiled : Circuit.compile program = .ok system)
    {name : String} {args : List (SourceValue F)} {value : SourceValue F} {heap : Heap F}
    (entry : checkEntry program name = .ok ())
    (evaluated : ExactEvalFn program name args [] value heap)
    (encode : Nat → F)
    (distinct : ∀ i j, i < heap.length → j < heap.length → encode i = encode j → i = j) :
    let rom := (ROM.ofHeap heap encode).encode program.enums
    ∃ wires output,
      DecodesValues system.enums wires (entryValues args) ∧
      output.decode system.enums = some (value.mapAddress encode) ∧
      Circuit.Message.WellFormed system.enums ⟨name, wires, output⟩ ∧
      Circuit.Message.PublicArguments system.enums ⟨name, wires, output⟩ ∧
      rom.Valid ∧
      Circuit.Derives system rom ⟨name, wires, output⟩ ∧
      HeapCells (rom.decode program.enums) encode heap ∧
      Represents (rom.decode program.enums) heap value (value.mapAddress encode) := by
  have stages := Circuit.compile_stages compiled
  have declarations := typecheck_declarations stages.1
  have baseEval := evaluated.toEvalFn
  have free := baseEval.public_pointerFree entry
  have heapGood := (baseEval.heap_good stages.1 (by simp [Heap.Good])
    (fun arg member => Value.pointerNames_of_free (free arg member))).2
  let table := ROM.ofHeap heap encode
  have good := ROM.ofHeap_good heapGood encode
  have decodeTable := ROM.decode_encode declarations stages.2.1 good
  have body := evaluated.toROM (ROM.ofHeap_cells heap encode) distinct
  have encodedBody : ROMEvalCall ((table.encode program.enums).decode program.enums) program name
      (args.map (Value.mapAddress encode)) (value.mapAddress encode) := by
    rw [decodeTable]; exact body
  obtain ⟨wires, output, arguments, decoded, derives⟩ := evaluation_complete compiled encodedBody
  rw [entryValues_eq free encode] at arguments
  have argsFree : ∀ arg ∈ entryValues args, arg.type.pointerFree program.enums = true := by
    intro arg member
    obtain ⟨source, sourceMember, rfl⟩ := List.mem_map.mp member
    simpa using (baseEval.publicArguments entry source sourceMember).1
  have tableValid := ROM.encode_valid declarations good (ROM.ofHeap_valid heap encode distinct)
  obtain ⟨cells, represents⟩ := represents_of_ofHeap_encode stages.1 stages.2.1 entry baseEval encode
  refine ⟨wires, output, ?_, ?_, ?_, ?_, tableValid, derives, cells, represents⟩
  · simpa only [stages.2.2.2.1] using arguments
  · simpa only [stages.2.2.2.1] using decoded
  · exact ⟨by simpa only [stages.2.2.2.1] using arguments.each,
      by simpa only [stages.2.2.2.1] using
        (show ∃ value, output.decode program.enums = some value from ⟨_, decoded⟩)⟩
  · simpa only [stages.2.2.2.1, Circuit.Message.PublicArguments] using public_arguments arguments argsFree

/-- Finite-field counterpart of `compiler_heap_complete_represents`. -/
theorem compiler_heap_complete_represents_finite [Field F] [DecidableEq F] [Fintype F]
    {program : Program F} {system : Circuit.System F}
    (compiled : Circuit.compile program = .ok system)
    {name : String} {args : List (SourceValue F)} {value : SourceValue F} {heap : Heap F}
    (entry : checkEntry program name = .ok ())
    (evaluated : ExactEvalFn program name args [] value heap)
    (capacity : heap.length ≤ Fintype.card F) :
    ∃ encode : Nat → F,
      let rom := (ROM.ofHeap heap encode).encode program.enums
      ∃ wires output,
        DecodesValues system.enums wires (entryValues args) ∧
        output.decode system.enums = some (value.mapAddress encode) ∧
        Circuit.Message.WellFormed system.enums ⟨name, wires, output⟩ ∧
        Circuit.Message.PublicArguments system.enums ⟨name, wires, output⟩ ∧
        rom.Valid ∧
        Circuit.Derives system rom ⟨name, wires, output⟩ ∧
        HeapCells (rom.decode program.enums) encode heap ∧
        Represents (rom.decode program.enums) heap value (value.mapAddress encode) := by
  obtain ⟨encode, distinct⟩ := heap_address_embedding heap capacity
  exact ⟨encode, compiler_heap_complete_represents compiled entry evaluated encode distinct⟩

/-- Executable-run counterpart of `compiler_heap_complete_represents_finite`. -/
theorem compiler_run_complete_represents [Field F] [DecidableEq F] [Fintype F]
    {program : Program F} {system : Circuit.System F}
    (compiled : Circuit.compile program = .ok system)
    {name : String} {args : List (SourceValue F)} {fuel : Nat}
    {value : SourceValue F} {heap : Heap F} {hints : HintProvider F program.enums}
    (executed : run program name args fuel hints = .ok (value, heap))
    (capacity : heap.length ≤ Fintype.card F) :
    ∃ encode : Nat → F,
      let rom := (ROM.ofHeap heap encode).encode program.enums
      ∃ wires output,
        DecodesValues system.enums wires (entryValues args) ∧
        output.decode system.enums = some (value.mapAddress encode) ∧
        Circuit.Message.WellFormed system.enums ⟨name, wires, output⟩ ∧
        Circuit.Message.PublicArguments system.enums ⟨name, wires, output⟩ ∧
        rom.Valid ∧
        Circuit.Derives system rom ⟨name, wires, output⟩ ∧
        HeapCells (rom.decode program.enums) encode heap ∧
        Represents (rom.decode program.enums) heap value (value.mapAddress encode) := by
  obtain ⟨_, entry, locals, expr, prepared, body⟩ := run_eq_ok_iff.mp executed
  exact compiler_heap_complete_represents_finite compiled entry
    (.intro prepared (evalExpr_spec_exact body)) capacity

/-- Memoized counterpart of `compiler_run_complete_represents`. -/
theorem memo_run_complete_represents [Field F] [DecidableEq F] [Fintype F]
    {program : Program F} {system : Circuit.System F}
    (compiled : Circuit.compile program = .ok system)
    {name : String} {args : List (SourceValue F)} {fuel : Nat}
    {value : SourceValue F} {heap : Heap F} {hints : HintProvider F program.enums}
    (executed : run program name args fuel hints = .ok (value, heap))
    (capacity : heap.length ≤ Fintype.card F) :
    ∃ encode : Nat → F,
      let rom := (ROM.ofHeap heap encode).encode program.enums
      ∃ wires output,
        DecodesValues system.enums wires (entryValues args) ∧
        output.decode system.enums = some (value.mapAddress encode) ∧
        Circuit.Message.WellFormed system.enums ⟨name, wires, output⟩ ∧
        Circuit.Message.PublicArguments system.enums ⟨name, wires, output⟩ ∧
        rom.Valid ∧
        Circuit.MemoDerives system rom ⟨name, wires, output⟩ ∧
        HeapCells (rom.decode program.enums) encode heap ∧
        Represents (rom.decode program.enums) heap value (value.mapAddress encode) := by
  obtain ⟨encode, wires, output, arguments, decoded, formed, free, valid, derives, cells, represents⟩ :=
    compiler_run_complete_represents compiled executed capacity
  exact ⟨encode, wires, output, arguments, decoded, formed, free, valid, derives.memo, cells, represents⟩

/-- info: 'Aiur.EvalExpr.represents_mapAddress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EvalExpr.represents_mapAddress

/-- info: 'Aiur.EvalFn.represents_mapAddress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EvalFn.represents_mapAddress

/-- info: 'Aiur.represents_of_ofHeap_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms represents_of_ofHeap_encode

/-- info: 'Aiur.compiler_heap_complete_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiler_heap_complete_represents

/-- info: 'Aiur.compiler_heap_complete_represents_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiler_heap_complete_represents_finite

/-- info: 'Aiur.compiler_run_complete_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiler_run_complete_represents

/-- info: 'Aiur.memo_run_complete_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms memo_run_complete_represents

end Aiur
