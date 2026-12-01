import Aiur.Optimized.Equivalence

namespace Aiur.Optimized

variable {F : Type} [Field F] [DecidableEq F]
  {source : Generic.Source F} {entries : List String}

theorem GenericArtifact.native_entry_iff {prepared : Generic.Specialized source entries}
    (compiled : GenericArtifact prepared) {name : String} (selected : name ∈ entries) :
    Generic.SourceSemantics.EvalFn source.world name args [] value heap ↔
      Aiur.EvalFn compiled.inlined.program name args [] value heap :=
  (prepared.native_entry_iff selected).trans (compiled.inlined.entry_iff selected)

/-- Completeness begins at the independent predicate on the original source.
Specialization, mandatory inlining, scoped compilation, physical layout, and
deduplication are all included. -/
theorem GenericArtifact.heap_complete {prepared : Generic.Specialized source entries}
    (compiled : GenericArtifact prepared) (hfree : prepared.program.ptrEqFree = true)
    {name : String} (selected : name ∈ entries)
    {args : List (SourceValue F)} {value : SourceValue F} {heap : Heap F}
    (evaluated : Generic.SourceSemantics.EvalFn source.world name args [] value heap)
    (encode : Nat → F) (distinct : ∀ i j, i < heap.length → j < heap.length → encode i = encode j → i = j) :
    Circuit.EncodedEntryDerives compiled.system name (entryValues args) (value.mapAddress encode) := by
  have stages := compile_stages compiled.compiled
  have model := compile_semanticModel compiled.compiled
  have originalEnums : compiled.artifact.unmerged.enums = compiled.inlined.program.enums := by
    rw [stages.2.2.2.2.2]
  have coreEval := (compiled.native_entry_iff selected).mp evaluated
  obtain ⟨wires, output, arguments, decoded, formed, free, rom, valid, derived⟩ :=
    model.heap_complete stages.1 stages.2.1 originalEnums (compiled.inlined.valid.2.2 name selected).2
      (coreEval.toExact_of_ptrEqFree (compiled.inlined.program_ptrEqFree hfree))
      encode distinct
  have sameEnums : compiled.system.enums = compiled.artifact.unmerged.enums :=
    compiled.artifact.deduplication.2.2.2.2.2.1
  refine ⟨wires, output, ?_, ?_, ?_, ?_, rom, valid, ?_⟩
  · simpa only [sameEnums] using arguments
  · simpa only [sameEnums] using decoded
  · simpa only [sameEnums] using formed
  · simpa only [sameEnums] using free
  · exact (compiled.artifact.dedup_derives_iff (by simpa only [stages.2.2.1] using selected)).mp derived

theorem GenericArtifact.heap_sound {prepared : Generic.Specialized source entries}
    (compiled : GenericArtifact prepared) {name : String} (selected : name ∈ entries)
    {rom : WireROM F} (valid : rom.Valid)
    {args : List (SourceValue F)} {result : Value F} {wires : List (WireValue F)} {output : WireValue F}
    (derived : Circuit.CircuitEvaluates compiled.system rom name wires output)
    (arguments : DecodesValues prepared.program.enums wires (entryValues args))
    (decoded : output.decode prepared.program.enums = some result) :
    ∃ value heap, Generic.SourceSemantics.EvalFn source.world name args [] value heap ∧
      Represents (rom.decode prepared.program.enums) heap value result := by
  have stages := compile_stages compiled.compiled
  have original := (compiled.artifact.dedup_derives_iff (by simpa only [stages.2.2.1] using selected)).mpr derived
  obtain ⟨value, heap, evaluated, related⟩ :=
    (compile_semanticModel compiled.compiled).heap_sound valid (compiled.inlined.valid.2.2 name selected).2
      original arguments decoded
  exact ⟨value, heap, (compiled.native_entry_iff selected).mpr evaluated, related⟩

private theorem option_rel_some {R : α → β → Prop} {source : Option α} {target : β}
    (related : Option.Rel R source (some target)) : ∃ value, source = some value ∧ R value target := by
  cases related with
  | some relation => exact ⟨_, rfl, relation⟩

private theorem romEvalExprWith_realize {rom : ROM F} (valid : rom.Valid)
    {program : Program F} {calls : Aiur.CallRelation F} {sourceCalls : Generic.CallRelation F}
    (realizeCall : ∀ name targets result, calls name targets result →
      ∀ heap sources, RepresentsArgs rom heap sources targets →
        ∃ source after, sourceCalls name sources heap source after ∧ heap <+: after ∧
          Represents rom after source result)
    {locals : Environment F} {expr : Expr F} {target : Value F}
    (evaluated : ROMEvalExprWith program.enums rom calls locals expr target) :
    ∀ heap sourceLocals, RepresentsEnv rom heap sourceLocals locals →
      ∃ source after,
        Generic.OpenCore.EvalExpr (.ofProgram program) sourceCalls sourceLocals expr heap source after ∧
        heap <+: after ∧ Represents rom after source target := by
  induction evaluated using ROMEvalExprWith.rec
    (motive_2 := fun locals exprs targets _ => ∀ heap sourceLocals,
      RepresentsEnv rom heap sourceLocals locals →
      ∃ sources after,
        Generic.OpenCore.EvalArgs (.ofProgram program) sourceCalls sourceLocals exprs heap sources after ∧
        heap <+: after ∧ RepresentsArgs rom after sources targets) with
  | literal => intro heap locals _; exact ⟨_, heap, .literal, List.prefix_refl _, .field⟩
  | var found =>
      intro heap locals related
      obtain ⟨source, lookup, related⟩ := related.lookup found
      exact ⟨source, heap, .var lookup, List.prefix_refl _, related⟩
  | tuple _ ih =>
      intro heap locals related
      obtain ⟨sources, after, evaluated, grows, results⟩ := ih heap locals related
      exact ⟨.tuple sources, after, .tuple evaluated, grows, .tuple results⟩
  | construct _ ih =>
      intro heap locals related
      obtain ⟨sources, after, evaluated, grows, results⟩ := ih heap locals related
      exact ⟨_, after, .construct evaluated, grows, .construct results⟩
  | project _ projected ih =>
      intro heap locals related
      obtain ⟨source, after, evaluated, grows, result⟩ := ih heap locals related
      obtain ⟨value, projected, result⟩ := result.project projected
      exact ⟨value, after, .project evaluated projected, grows, result⟩
  | letValue _ matched _ valueIH bodyIH =>
      intro heap locals related
      obtain ⟨source, middle, valueEval, first, input⟩ := valueIH heap locals related
      obtain ⟨bindings, matchSource, bindingRep⟩ := option_rel_some
        (by rw [← matched]; exact Pattern.represents _ input)
      obtain ⟨result, after, bodyEval, second, output⟩ :=
        bodyIH middle (bindings ++ locals) (List.rel_append bindingRep (related.mono first))
      exact ⟨result, after, .letValue valueEval matchSource bodyEval, first.trans second, output⟩
  | store _ cell ih =>
      intro heap locals related
      obtain ⟨source, middle, evaluated, grows, result⟩ := ih heap locals related
      have appends : middle <+: middle ++ [source] := ⟨[source], rfl⟩
      exact ⟨.ptr source.type middle.length, middle ++ [source], .store evaluated,
        grows.trans appends, .ptr (by simp) cell (result.mono appends)⟩
  | load _ cell shape ih =>
      intro heap locals related
      obtain ⟨pointer, after, evaluated, grows, pointerRep⟩ := ih heap locals related
      cases pointerRep with
      | ptr source stored content =>
          have same := ROM.functional valid stored cell shape.symm
          subst_vars
          exact ⟨_, after, .load evaluated
            (by simp [loadValue, source, pure, Except.pure, bind, Except.bind]), grows, content⟩
  | neg _ operation ih =>
      intro heap locals related
      obtain ⟨source, after, evaluated, grows, result⟩ := ih heap locals related
      obtain ⟨value, operation, result⟩ := result.neg operation
      exact ⟨value, after, .neg evaluated operation, grows, result⟩
  | @hint _ _ _ _ _ _ constant typed ih =>
      intro heap sourceLocals related
      obtain ⟨_, after, keyEval, grows, _⟩ := ih heap sourceLocals related
      refine ⟨constant.toValue, after, .hint keyEval typed, grows, ?_⟩
      simpa only [Constant.toValue_mapAddress] using
        (Represents.of_pointerFree (rom := rom) (heap := after) constant.toValue
          (Constant.toValue_pointerFree constant) (fun _ => (0 : F)))
  | assertEq _ _ operation leftIH rightIH =>
      intro heap locals related
      obtain ⟨left, middle, leftEval, first, leftRep⟩ := leftIH heap locals related
      obtain ⟨right, after, rightEval, second, rightRep⟩ := rightIH middle locals (related.mono first)
      obtain ⟨value, operation, result⟩ := (leftRep.mono second).assertEq rightRep operation
      exact ⟨value, after, .assertEq leftEval rightEval operation, first.trans second, result⟩
  | @ptrEq _ _ target a₁ _ a₂ _ _ leftIH rightIH =>
      intro heap locals related
      obtain ⟨left, middle, leftEval, first, leftRep⟩ := leftIH heap locals related
      obtain ⟨right, after, rightEval, second, rightRep⟩ := rightIH middle locals (related.mono first)
      have leftRepAfter := leftRep.mono second
      generalize hw₁ : Value.ptr target a₁ = w₁ at leftRepAfter
      cases leftRepAfter with
      | field => cases hw₁
      | tuple => cases hw₁
      | construct => cases hw₁
      | @ptr l₁ s₁ _ _ h₁ cell₁ c₁ =>
          obtain ⟨hty₁, rfl⟩ := Value.ptr.inj hw₁
          generalize hw₂ : Value.ptr target a₂ = w₂ at rightRep
          cases rightRep with
          | field => cases hw₂
          | tuple => cases hw₂
          | construct => cases hw₂
          | @ptr l₂ s₂ _ _ h₂ cell₂ c₂ =>
              obtain ⟨hty₂, rfl⟩ := Value.ptr.inj hw₂
              have hts₁ : s₁.type = target := c₁.type.trans hty₁.symm
              have hts₂ : s₂.type = target := c₂.type.trans hty₂.symm
              have h1 : l₁ < after.length := (List.getElem?_eq_some_iff.mp h₁).1
              have h2 : l₂ < after.length := (List.getElem?_eq_some_iff.mp h₂).1
              have hsound : decide (a₁ = a₂) = true → HeapValueEq after (.ptr target l₁) (.ptr target l₂) := by
                intro hdec
                have haeq : a₁ = a₂ := of_decide_eq_true hdec
                subst haeq
                have hsame := ROM.functional valid cell₁ cell₂ (hty₁.symm.trans hty₂)
                subst hsame
                exact .ptr h₁ h₂ hts₁ hts₂ (Represents.heapValueEq valid c₁ c₂)
              have hres : (if decide (a₁ = a₂) then (1 : F) else 0) = (if a₁ = a₂ then 1 else 0) := by
                by_cases h : a₁ = a₂ <;> simp [h]
              refine ⟨.field (if decide (a₁ = a₂) then 1 else 0), after,
                .ptrEq (hts₁ ▸ leftEval) (hts₂ ▸ rightEval) h1 h2 hsound,
                first.trans second, ?_⟩
              rw [hres]
              exact .field
  | binary _ _ operation leftIH rightIH =>
      intro heap locals related
      obtain ⟨left, middle, leftEval, first, leftRep⟩ := leftIH heap locals related
      obtain ⟨right, after, rightEval, second, rightRep⟩ := rightIH middle locals (related.mono first)
      obtain ⟨value, operation, result⟩ := (leftRep.mono second).binary rightRep operation
      exact ⟨value, after, .binary leftEval rightEval operation, first.trans second, result⟩
  | call _ callee argsIH =>
      intro heap locals related
      obtain ⟨args, middle, argsEval, first, argsRep⟩ := argsIH heap locals related
      obtain ⟨value, after, callEval, second, result⟩ := realizeCall _ _ _ callee middle args argsRep
      exact ⟨value, after, .call argsEval callEval, first.trans second, result⟩
  | matchValue _ selected _ valueIH bodyIH =>
      intro heap locals related
      obtain ⟨source, middle, valueEval, first, input⟩ := valueIH heap locals related
      obtain ⟨⟨bindings, body⟩, selectedSource, bindingRep, same⟩ := option_rel_some
        (by rw [← selected]; exact selectArm_represents input _)
      dsimp at same
      subst body
      obtain ⟨result, after, bodyEval, second, output⟩ :=
        bodyIH middle (bindings ++ locals) (List.rel_append bindingRep (related.mono first))
      exact ⟨result, after, .matchValue valueEval selectedSource bodyEval, first.trans second, output⟩
  | nil => rename_i heap _ _; exact ⟨[], heap, .nil, List.prefix_refl _, .nil⟩
  | cons _ _ headIH tailIH =>
      rename_i heap locals related
      obtain ⟨head, middle, headEval, first, headRep⟩ := headIH heap locals related
      obtain ⟨tail, after, tailEval, second, tailRep⟩ := tailIH middle locals (related.mono first)
      exact ⟨head :: tail, after, .cons headEval tailEval, first.trans second,
        .cons (headRep.mono second) tailRep⟩

private theorem romEvalCallN_realize {rom : ROM F} (valid : rom.Valid) {program : Program F} :
    ∀ {d name args result}, ROMEvalCallN rom program d name args result →
      ∀ {heap sources}, RepresentsArgs rom heap sources args →
        ∃ source after, Generic.OpenCore.CoreEvalFnN program d name sources heap source after ∧
          heap <+: after ∧ Represents rom after source result
  | 0, _, _, _, ⟨_, _, prepared, body⟩, heap, _, related => by
      obtain ⟨locals, prepareSource, environment⟩ := prepareCall_represents related prepared
      obtain ⟨source, after, evaluated, grows, output⟩ :=
        romEvalExprWith_realize valid (fun _ _ _ h => False.elim h) body heap locals environment
      exact ⟨source, after, ⟨locals, _, prepareSource, evaluated⟩, grows, output⟩
  | d + 1, _, _, _, ⟨_, _, prepared, body⟩, heap, _, related => by
      obtain ⟨locals, prepareSource, environment⟩ := prepareCall_represents related prepared
      obtain ⟨source, after, evaluated, grows, output⟩ :=
        romEvalExprWith_realize (calls := ROMEvalCallN rom program d)
          (sourceCalls := Generic.OpenCore.CoreEvalFnN program d) valid
          (fun _ _ _ h _ _ hr => romEvalCallN_realize valid h hr)
          body heap locals environment
      exact ⟨source, after, ⟨locals, _, prepareSource, evaluated⟩, grows, output⟩

/-- Height-bounded heap soundness for a provenance model: a derivation tree of height
at most `bound` yields a core evaluation of call depth at most `bound`. -/
theorem provenance_heap_sound_bounded {program : Program F} {system : Circuit.System F}
    (model : system.ProvenanceModel program) {rom : WireROM F} (valid : rom.Valid)
    {bound : Nat} {name : String} {args : List (SourceValue F)} {result : Value F}
    (entry : checkEntry program name = .ok ()) {wires : List (WireValue F)} {output : WireValue F}
    (derived : Circuit.DerivesBounded system rom bound ⟨name, wires, output⟩)
    (arguments : DecodesValues program.enums wires (entryValues args))
    (decoded : output.decode program.enums = some result) :
    ∃ source heap, Generic.OpenCore.CoreEvalFnN program bound name args [] source heap ∧
      Represents (rom.decode program.enums) heap source result := by
  have publicArgs := model.publicArguments entry derived.toDerives
  have encodedFree : ∀ value ∈ entryValues args, value.pointerFree = true := by
    intro value member
    have typeMember : value.type ∈ wires.map WireValue.type := by
      rw [← arguments.types]
      exact List.mem_map.mpr ⟨value, member, rfl⟩
    obtain ⟨wire, wireMember, same⟩ := List.mem_map.mp typeMember
    exact Value.pointerFree_of_type (same ▸ publicArgs wire wireMember) (arguments.wellFormed value member)
  have trusted : ∀ value ∈ entryValues args, (rom.decode program.enums).Provenance value :=
    fun value member => .of_pointerFree value (encodedFree value member)
  have evaluated := model.sound_encoded_bounded valid derived arguments decoded trusted
  have free : ∀ value ∈ args, value.pointerFree = true := by
    intro value member
    have formed := evaluated.toROMEvalCall.publicArguments entry (value.mapAddress (fun _ => 0))
      (List.mem_map.mpr ⟨value, member, rfl⟩)
    exact Value.pointerFree_of_type (by simpa using formed.1) (by simpa using formed.2)
  have relatedArgs : RepresentsArgs (rom.decode program.enums) [] args (entryValues args) := by
    apply List.forall₂_map_right_iff.mpr
    exact List.forall₂_same.mpr (fun value member => Represents.of_pointerFree value (free value member) _)
  obtain ⟨source, heap, coreEval, _, related⟩ :=
    romEvalCallN_realize (WireROM.decode_valid valid) evaluated relatedArgs
  exact ⟨source, heap, coreEval, related⟩

/-- Height-bounded heap soundness for a compiled `GenericArtifact`: a circuit derivation
of height at most `bound` yields a source evaluation of call depth at most
`bound * (compiled.inlined.maxExpandDepth + 1) + compiled.inlined.maxExpandDepth`. -/
theorem GenericArtifact.heap_sound_bounded {prepared : Generic.Specialized source entries}
    (compiled : GenericArtifact prepared) {name : String} (selected : name ∈ entries)
    {rom : WireROM F} (valid : rom.Valid) {bound : Nat}
    {args : List (SourceValue F)} {result : Value F} {wires : List (WireValue F)} {output : WireValue F}
    (derived : Circuit.DerivesBounded compiled.system rom bound ⟨name, wires, output⟩)
    (arguments : DecodesValues prepared.program.enums wires (entryValues args))
    (decoded : output.decode prepared.program.enums = some result) :
    ∃ value heap,
      Generic.OpenSource.EvalFnBounded source.world
        (bound * (compiled.inlined.maxExpandDepth + 1) + compiled.inlined.maxExpandDepth)
        name args [] value heap ∧
      Represents (rom.decode prepared.program.enums) heap value result := by
  have stages := compile_stages compiled.compiled
  have original := compiled.artifact.dedup_derives_bounded_backward
    (by simpa only [stages.2.2.1] using selected) derived
  obtain ⟨value, heap, evaluated, related⟩ :=
    provenance_heap_sound_bounded (compile_semanticModel compiled.compiled) valid
      (compiled.inlined.valid.2.2 name selected).2 original arguments decoded
  exact ⟨value, heap,
    prepared.native_entry_sound_bounded selected (compiled.inlined.entry_sound_bounded selected evaluated),
    related⟩

/-- Call-depth-bounded heap soundness for a `GenericArtifact` directly from an inlined
`ROMEvalCallN` derivation: maps depth `bound` to
`bound * (compiled.inlined.maxExpandDepth + 1) + compiled.inlined.maxExpandDepth`. -/
theorem GenericArtifact.heap_sound_of_romEvalCallN {prepared : Generic.Specialized source entries}
    (compiled : GenericArtifact prepared) {name : String} (selected : name ∈ entries)
    {rom : WireROM F} (valid : rom.Valid) {bound : Nat}
    {args : List (SourceValue F)} {result : Value F}
    (evaluated : ROMEvalCallN (rom.decode prepared.program.enums) compiled.inlined.program
      bound name (entryValues args) result) :
    ∃ value heap,
      Generic.OpenSource.EvalFnBounded source.world
        (bound * (compiled.inlined.maxExpandDepth + 1) + compiled.inlined.maxExpandDepth)
        name args [] value heap ∧
      Represents (rom.decode prepared.program.enums) heap value result := by
  have entry := (compiled.inlined.valid.2.2 name selected).2
  have free : ∀ value ∈ args, value.pointerFree = true := by
    intro value member
    have formed := evaluated.toROMEvalCall.publicArguments entry (value.mapAddress (fun _ => 0))
      (List.mem_map.mpr ⟨value, member, rfl⟩)
    exact Value.pointerFree_of_type (by simpa using formed.1) (by simpa using formed.2)
  have relatedArgs : RepresentsArgs (rom.decode prepared.program.enums) [] args (entryValues args) := by
    apply List.forall₂_map_right_iff.mpr
    exact List.forall₂_same.mpr (fun value member => Represents.of_pointerFree value (free value member) _)
  obtain ⟨value, heap, coreEval, _, related⟩ :=
    romEvalCallN_realize (WireROM.decode_valid valid) evaluated relatedArgs
  exact ⟨value, heap,
    prepared.native_entry_sound_bounded selected (compiled.inlined.entry_sound_bounded selected coreEval),
    related⟩

theorem GenericArtifact.checker_heap_complete [Fintype F] {prepared : Generic.Specialized source entries}
    (compiled : GenericArtifact prepared) (hfree : prepared.program.ptrEqFree = true)
    {name : String} (selected : name ∈ entries)
    {args : List (SourceValue F)} {value : SourceValue F} {heap : Heap F}
    (evaluated : Generic.SourceSemantics.EvalFn source.world name args [] value heap)
    (capacity : heap.length ≤ Fintype.card F) :
    ∃ (encode : Nat → F), ∃ wires output rom rows,
      DecodesValues compiled.system.enums wires (entryValues args) ∧
      output.decode compiled.system.enums = some (value.mapAddress encode) ∧
      compiled.system.check rom ⟨name, wires, output⟩ rows = .ok () := by
  obtain ⟨encode, distinct⟩ := heap_address_embedding heap capacity
  obtain ⟨wires, output, arguments, decoded, derived⟩ := compiled.heap_complete hfree selected evaluated encode distinct
  obtain ⟨rom, rows, checked⟩ := (compiled.system.check_entry_iff compiled.artifact.wellFormed).mpr derived
  exact ⟨encode, wires, output, rom, rows, arguments, decoded, checked⟩

theorem GenericArtifact.checkerMemo_heap_complete [Fintype F] {prepared : Generic.Specialized source entries}
    (compiled : GenericArtifact prepared) (hfree : prepared.program.ptrEqFree = true)
    {name : String} (selected : name ∈ entries)
    {args : List (SourceValue F)} {value : SourceValue F} {heap : Heap F}
    (evaluated : Generic.SourceSemantics.EvalFn source.world name args [] value heap)
    (capacity : heap.length ≤ Fintype.card F) :
    ∃ (encode : Nat → F), ∃ wires output rom rows,
      DecodesValues compiled.system.enums wires (entryValues args) ∧
      output.decode compiled.system.enums = some (value.mapAddress encode) ∧
      compiled.system.checkMemo rom ⟨name, wires, output⟩ rows = .ok () := by
  obtain ⟨encode, distinct⟩ := heap_address_embedding heap capacity
  obtain ⟨wires, output, arguments, decoded, derived⟩ :=
    (compiled.heap_complete hfree selected evaluated encode distinct).memo
  obtain ⟨rom, rows, checked⟩ := (compiled.system.checkMemo_entry_iff compiled.artifact.wellFormed).mpr derived
  exact ⟨encode, wires, output, rom, rows, arguments, decoded, checked⟩

theorem GenericArtifact.checker_heap_sound {prepared : Generic.Specialized source entries}
    (compiled : GenericArtifact prepared) {name : String} (selected : name ∈ entries)
    {rom : WireROM F} {args : List (SourceValue F)} {result : Value F}
    {wires : List (WireValue F)} {output : WireValue F} {rows : List (Circuit.Row F)}
    (checked : compiled.system.check rom ⟨name, wires, output⟩ rows = .ok ())
    (arguments : DecodesValues prepared.program.enums wires (entryValues args))
    (decoded : output.decode prepared.program.enums = some result) :
    ∃ value heap, Generic.SourceSemantics.EvalFn source.world name args [] value heap ∧
      Represents (rom.decode prepared.program.enums) heap value result :=
  compiled.heap_sound selected
    (Circuit.System.checkContext_iff.mp (Circuit.System.check_iff.mp checked).1).2.2.1
    (compiled.system.check_sound checked) arguments decoded

theorem GenericArtifact.checkerMemo_acyclic_heap_sound {prepared : Generic.Specialized source entries}
    (compiled : GenericArtifact prepared) {name : String} (selected : name ∈ entries)
    {rom : WireROM F} {args : List (SourceValue F)} {result : Value F}
    {wires : List (WireValue F)} {output : WireValue F} {rows : List (Circuit.WeightedRow F)}
    (checked : compiled.system.checkMemo rom ⟨name, wires, output⟩ rows = .ok ())
    (acyclic : (Classical.choice (compiled.system.checkMemo_sound checked)).Acyclic)
    (arguments : DecodesValues prepared.program.enums wires (entryValues args))
    (decoded : output.decode prepared.program.enums = some result) :
    ∃ value heap, Generic.SourceSemantics.EvalFn source.world name args [] value heap ∧
      Represents (rom.decode prepared.program.enums) heap value result :=
  compiled.heap_sound selected
    (Circuit.System.checkContext_iff.mp (Circuit.System.checkMemo_iff.mp checked).1).2.2.1
    ((Classical.choice (compiled.system.checkMemo_sound checked)).derives_of_acyclic acyclic) arguments decoded

theorem GenericArtifact.check_sound {prepared : Generic.Specialized source entries}
    (compiled : GenericArtifact prepared) {name : String}
    {rom : WireROM F} {args : List (SourceValue F)} {result : Value F}
    {wires : List (WireValue F)} {output : WireValue F} {rows : List (Circuit.Row F)}
    (checked : compiled.artifact.check rom ⟨name, wires, output⟩ rows = .ok ())
    (arguments : DecodesValues prepared.program.enums wires (entryValues args))
    (decoded : output.decode prepared.program.enums = some result) :
    ∃ value heap, source.EvalCall name args value ∧
      Represents (rom.decode prepared.program.enums) heap value result := by
  obtain ⟨selected, checked⟩ := Artifact.check_iff.mp checked
  have selected : name ∈ entries := by simpa only [(compile_stages compiled.compiled).2.2.1] using selected
  obtain ⟨value, heap, evaluated, related⟩ := compiled.checker_heap_sound selected checked arguments decoded
  exact ⟨value, heap, ⟨(prepared.valid.2.2.2.2.2.2.2 name selected).2.1, heap, evaluated⟩, related⟩

/-- The public module API connects the original source predicate to the final
integer checker. No reference-compiler run is required. -/
theorem ModulesArtifact.check_complete [Fintype F] {program : Modules.Program F}
    {prepared : Modules.Prepared program} (compiled : ModulesArtifact prepared)
    (hfree : compiled.specialized.program.ptrEqFree = true)
    (evaluated : prepared.EvalFn name args value heap) (capacity : heap.length ≤ Fintype.card F) :
    ∃ (encode : Nat → F), ∃ wires output rom rows,
      DecodesValues compiled.circuit.system.enums wires (entryValues args) ∧
      output.decode compiled.circuit.system.enums = some (value.mapAddress encode) ∧
      compiled.check rom name wires output rows = .ok () := by
  obtain ⟨entry, selected, evaluated⟩ := evaluated
  obtain ⟨encode, wires, output, rom, rows, arguments, decoded, checked⟩ :=
    compiled.circuit.checker_heap_complete hfree (Modules.Prepared.entry_mem selected) evaluated capacity
  refine ⟨encode, wires, output, rom, rows, arguments, decoded, ?_⟩
  simp only [ModulesArtifact.check, selected]
  exact Artifact.check_iff.mpr ⟨by
    simpa only [(compile_stages compiled.circuit.compiled).2.2.1] using Modules.Prepared.entry_mem selected, checked⟩

theorem ModulesArtifact.checkMemo_complete [Fintype F] {program : Modules.Program F}
    {prepared : Modules.Prepared program} (compiled : ModulesArtifact prepared)
    (hfree : compiled.specialized.program.ptrEqFree = true)
    (evaluated : prepared.EvalFn name args value heap) (capacity : heap.length ≤ Fintype.card F) :
    ∃ (encode : Nat → F), ∃ wires output rom rows,
      DecodesValues compiled.circuit.system.enums wires (entryValues args) ∧
      output.decode compiled.circuit.system.enums = some (value.mapAddress encode) ∧
      compiled.checkMemo rom name wires output rows = .ok () := by
  obtain ⟨entry, selected, evaluated⟩ := evaluated
  obtain ⟨encode, wires, output, rom, rows, arguments, decoded, checked⟩ :=
    compiled.circuit.checkerMemo_heap_complete hfree (Modules.Prepared.entry_mem selected) evaluated capacity
  refine ⟨encode, wires, output, rom, rows, arguments, decoded, ?_⟩
  simp only [ModulesArtifact.checkMemo, selected]
  exact Artifact.checkMemo_iff.mpr ⟨by
    simpa only [(compile_stages compiled.circuit.compiled).2.2.1] using Modules.Prepared.entry_mem selected, checked⟩

theorem ModulesArtifact.run_complete [Fintype F] {program : Modules.Program F}
    {prepared : Modules.Prepared program} (compiled : ModulesArtifact prepared)
    (hfree : compiled.specialized.program.ptrEqFree = true)
    {hints : prepared.environment.source.HintProvider}
    (executed : prepared.run name args fuel hints = .ok (value, heap)) (capacity : heap.length ≤ Fintype.card F) :
    ∃ (encode : Nat → F), ∃ wires output rom rows,
      DecodesValues compiled.circuit.system.enums wires (entryValues args) ∧
      output.decode compiled.circuit.system.enums = some (value.mapAddress encode) ∧
      compiled.check rom name wires output rows = .ok () :=
  compiled.check_complete hfree (Modules.Prepared.run_heap_spec executed) capacity

theorem ModulesArtifact.runMemo_complete [Fintype F] {program : Modules.Program F}
    {prepared : Modules.Prepared program} (compiled : ModulesArtifact prepared)
    (hfree : compiled.specialized.program.ptrEqFree = true)
    {hints : prepared.environment.source.HintProvider}
    (executed : prepared.run name args fuel hints = .ok (value, heap)) (capacity : heap.length ≤ Fintype.card F) :
    ∃ (encode : Nat → F), ∃ wires output rom rows,
      DecodesValues compiled.circuit.system.enums wires (entryValues args) ∧
      output.decode compiled.circuit.system.enums = some (value.mapAddress encode) ∧
      compiled.checkMemo rom name wires output rows = .ok () :=
  compiled.checkMemo_complete hfree (Modules.Prepared.run_heap_spec executed) capacity

theorem ModulesArtifact.check_sound {program : Modules.Program F} {prepared : Modules.Prepared program}
    (compiled : ModulesArtifact prepared)
    {rom : WireROM F} {args : List (SourceValue F)} {result : Value F}
    {wires : List (WireValue F)} {output : WireValue F} {rows : List (Circuit.Row F)}
    (checked : compiled.check rom name wires output rows = .ok ())
    (arguments : DecodesValues compiled.specialized.program.enums wires (entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result) :
    ∃ value heap, prepared.EvalCall name args value ∧
      Represents (rom.decode compiled.specialized.program.enums) heap value result := by
  cases selected : prepared.find? name with
  | none => simp [ModulesArtifact.check, selected] at checked
  | some entry =>
      simp only [ModulesArtifact.check, selected] at checked
      obtain ⟨value, heap, evaluated, related⟩ := compiled.circuit.check_sound checked arguments decoded
      exact ⟨value, heap, ⟨entry, selected, evaluated⟩, related⟩

theorem ModulesArtifact.checkMemo_rows {program : Modules.Program F} {prepared : Modules.Prepared program}
    (compiled : ModulesArtifact prepared) {entry : Modules.Selection program prepared.environment.assembly.instances}
    (selected : prepared.find? name = some entry)
    (checked : compiled.checkMemo rom name wires output rows = .ok ()) :
    compiled.circuit.system.checkMemo rom ⟨entry.resolved.name, wires, output⟩ rows = .ok () := by
  simp only [ModulesArtifact.checkMemo, selected] at checked
  exact (Artifact.checkMemo_iff.mp checked).2

/-- Memoized soundness uses acyclicity of the support graph chosen through
`checkMemo_sound`. It does not assume that the source functions are total. -/
theorem ModulesArtifact.checkMemo_acyclic_sound {program : Modules.Program F}
    {prepared : Modules.Prepared program} (compiled : ModulesArtifact prepared)
    {entry : Modules.Selection program prepared.environment.assembly.instances}
    (selected : prepared.find? name = some entry)
    {rom : WireROM F} {args : List (SourceValue F)} {result : Value F}
    {wires : List (WireValue F)} {output : WireValue F} {rows : List (Circuit.WeightedRow F)}
    (checked : compiled.checkMemo rom name wires output rows = .ok ())
    (acyclic : (Classical.choice (compiled.circuit.system.checkMemo_sound
      (compiled.checkMemo_rows selected checked))).Acyclic)
    (arguments : DecodesValues compiled.specialized.program.enums wires (entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result) :
    ∃ value heap, prepared.EvalCall name args value ∧
      Represents (rom.decode compiled.specialized.program.enums) heap value result := by
  obtain ⟨value, heap, evaluated, related⟩ :=
    compiled.circuit.checkerMemo_acyclic_heap_sound (Modules.Prepared.entry_mem selected)
      (compiled.checkMemo_rows selected checked) acyclic arguments decoded
  have checkedEntry :=
    (compiled.specialized.valid.2.2.2.2.2.2.2 _ (Modules.Prepared.entry_mem selected)).2.1
  exact ⟨value, heap, ⟨entry, selected, checkedEntry, heap, evaluated⟩, related⟩

end Aiur.Optimized
