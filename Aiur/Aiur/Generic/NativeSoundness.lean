import Aiur.Generic.LoweringSoundness
import Aiur.Generic.NativeCompleteness
import Aiur.Generic.NativeConstantFacts
import Aiur.Generic.CoreCallInduction
import Aiur.InputTypes

namespace Aiur.Generic

theorem Specialized.prepare_sound [Field F] [DecidableEq F] {s : Source F}
    (q : Specialized s entries) {calls : CallRelation F}
    (closed : ∀ n args b v a, calls n args b v a → Aiur.EvalFn q.program n args b v a)
    (reflect : ∀ n args b v a, calls n args b v a → b.Good q.program.enums →
      (∀ arg ∈ args, arg.Good q.program.enums) → SourceSemantics.EvalFn s.world n args b v a)
    (reachable : name ∈ callableNames q.program)
    (prepared : (Engine.World.ofProgram q.program).prepare name args = .ok (locals, expr))
    (evaluated : OpenCore.EvalExpr (.ofProgram q.program) calls locals expr before result after)
    (heapGood : before.Good q.program.enums)
    (argsGood : ∀ arg ∈ args, arg.Good q.program.enums) :
    SourceSemantics.EvalFn s.world name args before result after := by
  have prepared := (q.coreAgreement.prepare name reachable args locals expr).mpr prepared
  cases compiled : s.compilerFunction? name with
  | none =>
      have sourceAbsent : s.program.sourceFunction? name = none := by
        have ready := q.loweringReady name reachable
        cases found : s.program.sourceFunction? name with
        | none => rfl
        | some _ => simp [found, compiled] at ready
      simp only [Source.coreWorld, compiled, except_bind_ok, except_pure_ok, Prod.mk.injEq] at prepared
      obtain ⟨value, found, rfl, rfl⟩ := prepared
      obtain ⟨rfl, rfl⟩ := Aiur.EvalExpr.constant_result value (evaluated.toProgram closed)
      exact .intro (types := []) (locals := []) (expr := constantExpr value)
        (by simp [Source.world, sourceWorld, sourceAbsent, found, bind, Except.bind, pure, Except.pure])
        (SourceSemantics.constant_evaluates s.world value [] [] after)
  | some core =>
      obtain ⟨source, preparedBody, body, found, expanded, control, safe, params, bodyEq⟩ := Source.compilerFunction_spec compiled
      have check := q.typedLowering name reachable
      simp only [found, Option.all_some, expanded, control] at check
      cases bodyChecked : body.checkLowerTypes q.program [] source.params with
      | none => simp [bodyChecked] at check
      | some _ =>
          simp only [Source.coreWorld, compiled, prepareFunction, params] at prepared
          split at prepared
          · rename_i valid
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj prepared)
            rw [bodyEq] at evaluated
            have localsGood : Environment.Good q.program.enums ((source.params.map Prod.fst).zip args) :=
              fun binding member => argsGood binding.2 (List.of_mem_zip member).2
            have native := lowering_sound (source := s.world) q.valid.1 closed reflect
              (fun t ht v hv => (q.coreAgreement.hint t ht v).mpr hv)
              body [] _ _ _ _ safe
              (by rw [parameterTypes source.params args valid.1]; exact bodyChecked)
              evaluated heapGood localsGood
            rcases (ControlLower.function_correct control).mp native with normal | abrupt
            · have original := (SourceSemantics.expression_preparation_open_iff s.program s.world
                (fun _ _ => rfl) rfl _ _ _ expanded _ _ _ _).mpr normal
              exact .intro (by simp only [Source.world, sourceWorld, found, SourceFunction.prepare, if_pos valid])
                original.close
            · have original := (SourceSemantics.exit_preparation_open_iff s.program s.world
                (fun _ _ => rfl) rfl _ _ _ expanded _ _ _ _ _).mpr abrupt
              exact .returned (by simp only [Source.world, sourceWorld, found, SourceFunction.prepare, if_pos valid])
                original.close
          · cases prepared

/-- Reflection at any reachable instance, with the ordinary well-formed heap
and argument invariants. The proof inducts on the finite core evaluation;
recursive source functions need not be total. -/
theorem Specialized.native_sound [Field F] [DecidableEq F] {s : Source F}
    (q : Specialized s entries) (reachable : name ∈ callableNames q.program)
    (evaluated : Aiur.EvalFn q.program name args before result after)
    (heapGood : before.Good q.program.enums) (argsGood : ∀ arg ∈ args, arg.Good q.program.enums) :
    SourceSemantics.EvalFn s.world name args before result after := by
  let calls : CallRelation F := fun n args b v a =>
    Aiur.EvalFn q.program n args b v a ∧
      (b.Good q.program.enums → (∀ arg ∈ args, arg.Good q.program.enums) →
        SourceSemantics.EvalFn s.world n args b v a)
  have closed : ∀ n args b v a, calls n args b v a → Aiur.EvalFn q.program n args b v a :=
    fun _ _ _ _ _ h => h.1
  have reflect : ∀ n args b v a, calls n args b v a → b.Good q.program.enums →
      (∀ arg ∈ args, arg.Good q.program.enums) → SourceSemantics.EvalFn s.world n args b v a :=
    fun _ _ _ _ _ h => h.2
  have lifted : Engine.EvalFn (.ofProgram q.program) name args before result after := Engine.core_iff.mpr evaluated
  have conclusion : calls name args before result after := lifted.openCalls q.coreAgreement.symm.closed
    (fun n hn args ls e b v a prepared body ev =>
      ⟨.intro prepared body.toCore, fun hg ag => q.prepare_sound closed reflect hn prepared ev hg ag⟩) reachable
  exact conclusion.2 heapGood argsGood

theorem Specialized.native_entry_sound [Field F] [DecidableEq F] {s : Source F}
    (q : Specialized s entries) (selected : name ∈ entries)
    (evaluated : Aiur.EvalFn q.program name args [] result heap) :
    SourceSemantics.EvalFn s.world name args [] result heap := by
  have root := q.valid.2.2.2.2.2.2.2 name selected
  exact q.native_sound root.1 evaluated (by simp [Heap.Good]) (fun arg member =>
    ⟨(evaluated.publicArguments root.2.2 arg member).2,
      Value.pointerNames_of_free (evaluated.public_pointerFree root.2.2 arg member)⟩)

/-- Selected entrypoint claims have identical finite source and compiled
evaluations, with the exact same result and allocation heap. -/
theorem Specialized.native_entry_iff [Field F] [DecidableEq F] {s : Source F}
    (q : Specialized s entries) (selected : name ∈ entries) :
    SourceSemantics.EvalFn s.world name args [] result heap ↔
      Aiur.EvalFn q.program name args [] result heap :=
  ⟨q.native_core_complete (q.valid.2.2.2.2.2.2.2 name selected).1, q.native_entry_sound selected⟩

/-- The public claim predicates agree before and after compiler preparation.
The selected interface is external to the original source program. -/
theorem Specialized.native_evalCall_iff [Field F] [DecidableEq F] {s : Source F}
    (q : Specialized s entries) (selected : name ∈ entries) :
    s.EvalCall name args result ↔ Aiur.EvalCall q.program name args result := by
  have entry := q.valid.2.2.2.2.2.2.2 name selected
  constructor
  · rintro ⟨_, heap, evaluated⟩
    exact ⟨entry.2.2, heap, (q.native_entry_iff selected).mp evaluated⟩
  · rintro ⟨_, heap, evaluated⟩
    exact ⟨entry.2.1, heap, (q.native_entry_iff selected).mpr evaluated⟩

private theorem openSource_constant_evaluates [Field F] [DecidableEq F]
    {world : SourceSemantics.World F} {calls : CallRelation F}
    (value : Constant F) (types : SourceSemantics.Types) (locals : Environment F Nat) (heap : Heap F) :
    OpenSource.EvalExpr world calls types locals (constantExpr value) heap value.toValue heap := by
  have children (values : List (Constant F))
      (smaller : ∀ v ∈ values, sizeOf v < sizeOf value) :
      OpenSource.EvalArgs world calls types locals (values.map constantExpr) heap
        (values.map (Value.mapAddress Empty.elim)) heap := by
    induction values with
    | nil => exact .nil
    | cons v vs ih =>
        exact .cons (openSource_constant_evaluates v types locals heap)
          (ih (fun x hx => smaller x (by simp [hx])))
  cases value with
  | field => simp only [constantExpr, Constant.toValue, Value.mapAddress]; exact .literal
  | ptr _ address => exact Empty.elim address
  | tuple values =>
      simpa only [constantExpr, Constant.toValue, Value.mapAddress] using
        OpenSource.EvalExpr.tuple (children values (by intros; simp_wf; have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega))
  | construct name ctor values =>
      simpa only [constantExpr, Constant.toValue, Value.mapAddress, SourceSemantics.instanceName,
        Option.getD_some, List.map_nil, Instance.symbol, List.isEmpty_nil, ↓reduceIte] using
        OpenSource.EvalExpr.construct (name := name) (args := some []) (ctor := ctor)
          (children values (by intros; simp_wf; have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega))
termination_by sizeOf value
decreasing_by exact smaller _ (by simp)

private theorem openCore_inScope_calls [Field F] [DecidableEq F]
    {world : Engine.World F} {calls : CallRelation F} {names : List String} {hintType : Aiur.Ty → Bool}
    (ev : OpenCore.EvalExpr world calls locals expr before result after) :
    Engine.inScope names hintType expr = true →
    OpenCore.EvalExpr world (fun n args b v a => n ∈ names ∧ calls n args b v a)
      locals expr before result after := by
  induction ev using OpenCore.EvalExpr.rec
    (motive_2 := fun ls es b vs h _ =>
      (∀ e ∈ es, Engine.inScope names hintType e = true) →
      OpenCore.EvalArgs world (fun n args b v a => n ∈ names ∧ calls n args b v a) ls es b vs h) with
  | literal => intro _; exact .literal
  | var h => intro _; exact .var h
  | tuple _ ih =>
      intro h
      simp only [Engine.inScope, List.all_map, List.all_eq_true, Function.comp_def, id_eq] at h
      exact .tuple (ih h)
  | construct _ ih =>
      intro h
      simp only [Engine.inScope, List.all_map, List.all_eq_true, Function.comp_def, id_eq] at h
      exact .construct (ih h)
  | project _ op ih => intro h; exact .project (ih (by simpa [Engine.inScope] using h)) op
  | letValue _ matched _ ih1 ih2 =>
      intro h
      simp only [Engine.inScope, Bool.and_eq_true] at h
      exact .letValue (ih1 h.1) matched (ih2 h.2)
  | store _ ih => intro h; exact .store (ih (by simpa [Engine.inScope] using h))
  | load _ op ih => intro h; exact .load (ih (by simpa [Engine.inScope] using h)) op
  | hint _ typed ih =>
      intro h
      simp only [Engine.inScope, Bool.and_eq_true] at h
      exact .hint (ih h.2) typed
  | neg _ op ih => intro h; exact .neg (ih (by simpa [Engine.inScope] using h)) op
  | assertEq _ _ op ih1 ih2 =>
      intro h
      simp only [Engine.inScope, Bool.and_eq_true] at h
      exact .assertEq (ih1 h.1) (ih2 h.2) op
  | ptrEq _ _ h1 h2 s ih1 ih2 =>
      intro h
      simp only [Engine.inScope, Bool.and_eq_true] at h
      exact .ptrEq (ih1 h.1) (ih2 h.2) h1 h2 s
  | binary _ _ op ih1 ih2 =>
      intro h
      simp only [Engine.inScope, Bool.and_eq_true] at h
      exact .binary (ih1 h.1) (ih2 h.2) op
  | call _ callee ih =>
      intro h
      simp only [Engine.inScope, Bool.and_eq_true, List.contains_iff_mem, List.all_map,
        List.all_eq_true, Function.comp_def, id_eq] at h
      exact .call (ih h.2) ⟨h.1, callee⟩
  | matchValue _ selected _ ih1 ih2 =>
      intro h
      simp only [Engine.inScope, Bool.and_eq_true, List.all_map, List.all_eq_true,
        Function.comp_def, id_eq] at h
      exact .matchValue (ih1 h.1) selected (ih2 (Engine.selected_inScope selected h.2))
  | nil => exact .nil
  | cons _ _ ih1 ih2 =>
      rename_i h
      exact .cons (ih1 (h _ (by simp))) (ih2 (fun e he => h e (by simp [he])))

theorem Specialized.prepare_sound_open [Field F] [DecidableEq F] {s : Source F}
    (q : Specialized s entries) {calls sourceCalls : CallRelation F}
    (closed : ∀ n args b v a, calls n args b v a → Aiur.EvalFn q.program n args b v a)
    (reflect : ∀ n args b v a, calls n args b v a → b.Good q.program.enums →
      (∀ arg ∈ args, arg.Good q.program.enums) → sourceCalls n args b v a)
    (reachable : name ∈ callableNames q.program)
    (prepared : (Engine.World.ofProgram q.program).prepare name args = .ok (locals, expr))
    (evaluated : OpenCore.EvalExpr (.ofProgram q.program) calls locals expr before result after)
    (heapGood : before.Good q.program.enums)
    (argsGood : ∀ arg ∈ args, arg.Good q.program.enums) :
    ∃ types locals' expr', s.world.prepare name args = .ok (types, locals', expr') ∧
      (OpenSource.EvalExpr s.world sourceCalls types locals' expr' before result after ∨
       OpenSource.EvalExit s.world sourceCalls types locals' expr' before .function result after) := by
  have prepared := (q.coreAgreement.prepare name reachable args locals expr).mpr prepared
  cases compiled : s.compilerFunction? name with
  | none =>
      have sourceAbsent : s.program.sourceFunction? name = none := by
        have ready := q.loweringReady name reachable
        cases found : s.program.sourceFunction? name with
        | none => rfl
        | some _ => simp [found, compiled] at ready
      simp only [Source.coreWorld, compiled, except_bind_ok, except_pure_ok, Prod.mk.injEq] at prepared
      obtain ⟨value, found, rfl, rfl⟩ := prepared
      obtain ⟨rfl, rfl⟩ := Aiur.EvalExpr.constant_result value (evaluated.toProgram closed)
      exact ⟨[], [], constantExpr value,
        by simp [Source.world, sourceWorld, sourceAbsent, found, bind, Except.bind, pure, Except.pure],
        Or.inl (openSource_constant_evaluates value [] [] after)⟩
  | some core =>
      obtain ⟨source, preparedBody, body, found, expanded, control, safe, params, bodyEq⟩ := Source.compilerFunction_spec compiled
      have check := q.typedLowering name reachable
      simp only [found, Option.all_some, expanded, control] at check
      cases bodyChecked : body.checkLowerTypes q.program [] source.params with
      | none => simp [bodyChecked] at check
      | some _ =>
          simp only [Source.coreWorld, compiled, prepareFunction, params] at prepared
          split at prepared
          · rename_i valid
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj prepared)
            rw [bodyEq] at evaluated
            have localsGood : Environment.Good q.program.enums ((source.params.map Prod.fst).zip args) :=
              fun binding member => argsGood binding.2 (List.of_mem_zip member).2
            have native := lowering_sound (source := s.world) q.valid.1 closed reflect
              (fun t ht v hv => (q.coreAgreement.hint t ht v).mpr hv)
              body [] _ _ _ _ safe
              (by rw [parameterTypes source.params args valid.1]; exact bodyChecked)
              evaluated heapGood localsGood
            rcases (ControlLower.function_correct control).mp native with normal | abrupt
            · have original := (SourceSemantics.expression_preparation_open_iff s.program s.world
                (fun _ _ => rfl) rfl _ _ _ expanded _ _ _ _).mpr normal
              exact ⟨_, _, _,
                by simp only [Source.world, sourceWorld, found, SourceFunction.prepare, if_pos valid],
                Or.inl original⟩
            · have original := (SourceSemantics.exit_preparation_open_iff s.program s.world
                (fun _ _ => rfl) rfl _ _ _ expanded _ _ _ _ _).mpr abrupt
              exact ⟨_, _, _,
                by simp only [Source.world, sourceWorld, found, SourceFunction.prepare, if_pos valid],
                Or.inr original⟩
          · cases prepared

/-- Call-depth-preserving reflection from specialized core evaluation to source evaluation. -/
theorem Specialized.native_sound_bounded [Field F] [DecidableEq F] {s : Source F}
    (q : Specialized s entries) :
    ∀ {d name args before result after},
      name ∈ callableNames q.program →
      OpenCore.CoreEvalFnN q.program d name args before result after →
      before.Good q.program.enums → (∀ arg ∈ args, arg.Good q.program.enums) →
      OpenSource.EvalFnBounded s.world d name args before result after
  | 0, _, _, _, _, _, reachable, ⟨_, _, prep, body⟩, hg, ag =>
      q.prepare_sound_open
        (fun _ _ _ _ _ h => False.elim h)
        (fun _ _ _ _ _ h _ _ => False.elim h)
        reachable prep body hg ag
  | _ + 1, _, _, _, _, _, reachable, ⟨_, _, prep, body⟩, hg, ag =>
      let scopedBody := openCore_inScope_calls body (q.coreAgreement.symm.closed _ reachable _ _ _ prep)
      q.prepare_sound_open
        (fun _ _ _ _ _ h => Engine.core_iff.mp h.2.toEngineEvalFn)
        (fun _ _ _ _ _ h hb ha => q.native_sound_bounded h.1 h.2 hb ha)
        reachable prep scopedBody hg ag

theorem Specialized.native_entry_sound_bounded [Field F] [DecidableEq F] {s : Source F}
    (q : Specialized s entries) (selected : name ∈ entries) {d : Nat}
    (evaluated : OpenCore.CoreEvalFnN q.program d name args [] result heap) :
    OpenSource.EvalFnBounded s.world d name args [] result heap := by
  have root := q.valid.2.2.2.2.2.2.2 name selected
  have full := Engine.core_iff.mp evaluated.toEngineEvalFn
  exact q.native_sound_bounded root.1 evaluated (by simp [Heap.Good]) (fun arg member =>
    ⟨(full.publicArguments root.2.2 arg member).2,
      Value.pointerNames_of_free (full.public_pointerFree root.2.2 arg member)⟩)

end Aiur.Generic
