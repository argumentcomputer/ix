import Aiur.Optimized.ValidationCorrectness
import Aiur.Optimized.CompileFacts
import Aiur.Circuit.ExpressionCorrectness
import Aiur.Memory.WireProvenance
import Aiur.Semantics.Guard

namespace Aiur.Optimized.Compiler

open Circuit.Compiler (ExpressionMeaning localsEnvironment localsEnvironment_append)

variable {F : Type} [Field F] [DecidableEq F]
/-- Call premises are needed only for arguments whose pointers originate in
stores, and only for the calls `guard` allows. The first is the invariant
supplied by finite entrypoint derivations; the second lets a caller answer
only the calls a static analysis of the body describes. -/
def CallsSound (program : Program F) (rom : WireROM F)
    (calls : Circuit.CallRelation F) (sourceCalls : Aiur.CallRelation F)
    (guard : CallGuard program.enums (rom.decode program.enums) sourceCalls) : Prop :=
  ∀ name args result, calls name args result →
    (∀ sig, program.findSignature? name = some sig → result.type = sig.result) →
    ∀ values,
    DecodesValues program.enums args values →
    (∀ v ∈ values, (rom.decode program.enums).Provenance v) →
    guard.allowed name values →
    ∃ value, result.decode program.enums = some value ∧ sourceCalls name values value

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem lift_eq_ok {computation : Except String α} {value : α} {before after : State F}
    (compiled : (liftM computation : Build F α) before = .ok (value, after)) :
    computation = .ok value ∧ before = after := by
  cases computation with
  | error error => simp [lift_error] at compiled
  | ok result =>
      simp only [lift_ok, Except.ok.injEq, Prod.mk.injEq] at compiled
      obtain ⟨rfl, rfl⟩ := compiled
      exact ⟨rfl, rfl⟩

theorem equalValue_extends {scope : ScopeId} {left right : Symbolic F} {before after : State F}
    (compiled : equalValue scope left right before = .ok ((), after)) : before.Extends after := by
  simp only [equalValue] at compiled
  split at compiled
  · simp [StateT.bind, bind, Except.bind] at compiled
  · obtain ⟨⟨⟩, middle, unchanged, rest⟩ := bind_ok.mp compiled
    obtain ⟨_, stateEq⟩ := pure_ok.mp unchanged
    subst middle
    apply equations_extends (conditions := (left.words.zip right.words).map (fun (a, b) => Polynomial.sub a b))
    simpa only [List.forIn_map] using rest

private theorem failure_terms_extends {scope : ScopeId} {conditions terms : List (Polynomial F)}
    {before after : State F}
    (compiled : (conditions.mapM fun difference => do
      return Polynomial.mul difference (.var (← fresh (.auxiliary scope))) : Build F (List (Polynomial F)))
        before = .ok (terms, after)) : before.Extends after := by
  induction conditions generalizing terms before with
  | nil =>
      obtain ⟨rfl, rfl⟩ := pure_ok.mp (by simpa only [List.mapM_nil] using compiled)
      exact .refl _
  | cons difference conditions ih =>
      simp only [List.mapM_cons] at compiled
      obtain ⟨term, s₁, headRun, tailBind⟩ := bind_ok.mp compiled
      obtain ⟨tail, s₂, tailRun, finished⟩ := bind_ok.mp tailBind
      obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
      obtain ⟨id, s₃, freshRun, finished⟩ := bind_ok.mp headRun
      obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
      exact (fresh_extends freshRun).trans (ih tailRun)

theorem failure_extends {scope : ScopeId} {conditions : List (Polynomial F)} {before after : State F}
    (compiled : failure scope conditions before = .ok ((), after)) : before.Extends after := by
  simp only [failure] at compiled
  obtain ⟨terms, middle, termsRun, equationRun⟩ := bind_ok.mp compiled
  exact (failure_terms_extends termsRun).trans (equation_extends equationRun)

theorem failures_sound {scope : ScopeId} {previous : List (List (Polynomial F))} {before after : State F}
    (compiled : (do for earlier in previous do failure scope earlier : Build F Unit)
      before = .ok ((), after)) :
    before.Extends after ∧ ∀ {rom : WireROM F} {calls : Circuit.CallRelation F} {assignment : Witness → F},
      after.Valid rom calls assignment → before.Valid rom calls assignment ∧
      ((before.activation scope).denote assignment = 1 → ∀ earlier ∈ previous, ¬AllZero earlier assignment) := by
  induction previous generalizing before with
  | nil =>
      have same : before = after := by
        simpa [List.forIn_nil, pure, StateT.pure, StateT.bind, bind, Except.bind, Except.pure] using compiled
      subst after
      exact ⟨.refl _, fun valid => ⟨valid, by simp⟩⟩
  | cons earlier previous ih =>
      simp only [List.forIn_cons, bind_assoc, pure_bind] at compiled
      obtain ⟨⟨⟩, middle, headRun, tailRun⟩ := bind_ok.mp compiled
      have extension := failure_extends headRun
      obtain ⟨tailExtension, tailMeaning⟩ := ih tailRun
      refine ⟨extension.trans tailExtension, fun valid => ?_⟩
      obtain ⟨middleValid, tail⟩ := tailMeaning valid
      obtain ⟨beforeValid, head⟩ := failure_sound headRun middleValid
      exact ⟨beforeValid, fun active => by
        simpa using And.intro (head active) (tail (extension.active active))⟩

theorem compileFailures_sound {scope : ScopeId} {previous : List (List (Polynomial F))}
    {before after : State F} (compiled : compileFailures scope previous before = .ok ((), after)) :
    before.Extends after ∧ ∀ {rom : WireROM F} {calls : Circuit.CallRelation F} {assignment : Witness → F},
      after.Valid rom calls assignment → before.Valid rom calls assignment ∧
      ((before.activation scope).denote assignment = 1 → ∀ earlier ∈ previous, ¬AllZero earlier assignment) := by
  have prove : ∀ n (previous : List (List (Polynomial F))), previous.length ≤ n →
      ∀ {before after : State F}, compileFailures scope previous before = .ok ((), after) →
      before.Extends after ∧ ∀ {rom : WireROM F} {calls : Circuit.CallRelation F} {assignment : Witness → F},
        after.Valid rom calls assignment → before.Valid rom calls assignment ∧
        ((before.activation scope).denote assignment = 1 → ∀ earlier ∈ previous, ¬AllZero earlier assignment) := by
    intro n
    induction n with
    | zero =>
        intro previous hlen before after hcomp
        cases previous with
        | nil =>
            obtain ⟨_, rfl⟩ := pure_ok.mp (by simpa only [compileFailures] using hcomp)
            exact ⟨.refl _, fun valid => ⟨valid, by simp⟩⟩
        | cons => simp at hlen
    | succ n ih =>
        intro previous hlen before after hcomp
        have hstep (earlier : List (Polynomial F)) (rest : List (List (Polynomial F)))
            (hrestLen : rest.length ≤ n)
            (hrun : (do failure scope earlier; compileFailures scope rest) before = .ok ((), after)) :
            before.Extends after ∧ ∀ {rom : WireROM F} {calls : Circuit.CallRelation F} {assignment : Witness → F},
              after.Valid rom calls assignment → before.Valid rom calls assignment ∧
              ((before.activation scope).denote assignment = 1 →
                ∀ e ∈ earlier :: rest, ¬AllZero e assignment) := by
          obtain ⟨⟨⟩, middle, headRun, tailRun⟩ := bind_ok.mp hrun
          have hext := failure_extends headRun
          obtain ⟨text, tmean⟩ := ih rest hrestLen tailRun
          refine ⟨hext.trans text, fun valid => ?_⟩
          obtain ⟨mvalid, tail⟩ := tmean valid
          obtain ⟨bvalid, head⟩ := failure_sound headRun mvalid
          exact ⟨bvalid, fun active => by
            simpa using And.intro (head active) (tail (hext.active active))⟩
        cases previous with
        | nil =>
            obtain ⟨_, rfl⟩ := pure_ok.mp (by simpa only [compileFailures] using hcomp)
            exact ⟨.refl _, fun valid => ⟨valid, by simp⟩⟩
        | cons earlier rest =>
            cases earlier with
            | nil =>
                exact hstep [] rest (by simp at hlen; omega) (by simpa only [compileFailures] using hcomp)
            | cons d₁ ds₁ =>
                cases ds₁ with
                | cons d1b ds1b =>
                    rw [compileFailures.eq_def] at hcomp
                    exact hstep (d₁ :: d1b :: ds1b) rest (by simp at hlen; omega) hcomp
                | nil =>
                    cases rest with
                    | nil =>
                        rw [compileFailures.eq_def] at hcomp
                        exact hstep [d₁] [] (by simp) hcomp
                    | cons r₁ rs =>
                        cases r₁ with
                        | nil =>
                            rw [compileFailures.eq_def] at hcomp
                            exact hstep [d₁] ([] :: rs) (by simp at hlen; omega) hcomp
                        | cons d₂ ds₂ =>
                            cases ds₂ with
                            | cons d2b ds2b =>
                                rw [compileFailures.eq_def] at hcomp
                                exact hstep [d₁] ((d₂ :: d2b :: ds2b) :: rs) (by simp at hlen; omega) hcomp
                            | nil =>
                                rw [compileFailures.eq_def] at hcomp
                                dsimp only at hcomp
                                split at hcomp
                                · obtain ⟨⟨⟩, middle, headRun, tailRun⟩ := bind_ok.mp hcomp
                                  have hext := failure_extends headRun
                                  obtain ⟨text, tmean⟩ := ih rs (by simp at hlen; omega) tailRun
                                  refine ⟨hext.trans text, fun valid => ?_⟩
                                  obtain ⟨mvalid, tail⟩ := tmean valid
                                  obtain ⟨bvalid, head⟩ := failure_sound headRun mvalid
                                  refine ⟨bvalid, fun active e he => ?_⟩
                                  rcases List.mem_cons.mp he with rfl | he
                                  · intro hzero
                                    have h0 : d₁.denote _ = 0 := hzero d₁ List.mem_cons_self
                                    apply head active
                                    intro p hp; rw [List.mem_singleton] at hp; subst hp
                                    simp [Scalar.Circuit.ArithExpr.denote, h0]
                                  · rcases List.mem_cons.mp he with rfl | he
                                    · intro hzero
                                      have h0 : d₂.denote _ = 0 := hzero d₂ List.mem_cons_self
                                      apply head active
                                      intro p hp; rw [List.mem_singleton] at hp; subst hp
                                      simp [Scalar.Circuit.ArithExpr.denote, h0]
                                    · exact tail (hext.active active) e he
                                · exact hstep [d₁] ([d₂] :: rs) (by simp at hlen ⊢; omega) hcomp
  exact prove previous.length previous le_rfl compiled

theorem compileArmFailures_sound {decls : Declarations} (tags : decls.tagsValid F = true)
    {scrutinee : Symbolic F} {scope : ScopeId} {previous : List (List (Polynomial F))}
    {before after : State F}
    (compiled : compileArmFailures decls scrutinee scope previous before = .ok ((), after)) :
    before.Extends after ∧ ∀ {rom : WireROM F} {calls : Circuit.CallRelation F} {assignment : Witness → F},
      after.Valid rom calls assignment → before.Valid rom calls assignment ∧
      ((before.activation scope).denote assignment = 1 →
        ∀ input, (scrutinee.map (Circuit.ArithExpr.denote assignment)).decode decls = some input →
        ∀ earlier ∈ previous, ¬AllZero earlier assignment) := by
  unfold compileArmFailures at compiled
  cases hcomp : enumComplement? decls scrutinee previous with
  | none =>
      simp only [hcomp] at compiled
      obtain ⟨ext, mean⟩ := compileFailures_sound compiled
      exact ⟨ext, fun valid => ⟨(mean valid).1, fun active _ _ => (mean valid).2 active⟩⟩
  | some poly =>
      simp only [hcomp] at compiled
      have hExt := equation_extends compiled
      obtain rfl := equation_eq compiled
      refine ⟨hExt, fun {_ _ assignment} valid => ?_⟩
      refine ⟨valid.of_extends hExt, fun active input decoded => ?_⟩
      have heq : (before.activation scope).denote assignment * poly.denote assignment = 0 :=
        valid.1 ⟨scope, poly⟩ (by simp)
      have hpolyZero : poly.denote assignment = 0 := by simpa only [active, one_mul] using heq
      exact (enumComplement_iff tags hcomp decoded).mp hpolyZero

theorem finish_sound {scope : ScopeId} {target : Option (WireValue Witness)} {value output : Symbolic F}
    {before after : State F}
    (compiled : (do
      if let some result := target then
        equalValue scope (result.map Polynomial.var) value
        return result.map Polynomial.var
      return value : Build F (Symbolic F)) before = .ok (output, after)) :
    before.Extends after ∧ ∀ {rom : WireROM F} {calls : Circuit.CallRelation F} {assignment : Witness → F},
      after.Valid rom calls assignment → before.Valid rom calls assignment ∧
      ((before.activation scope).denote assignment = 1 →
        output.map (Circuit.ArithExpr.denote assignment) = value.map (Circuit.ArithExpr.denote assignment)) := by
  cases target with
  | none =>
      obtain ⟨rfl, rfl⟩ := pure_ok.mp compiled
      exact ⟨.refl _, fun valid => ⟨valid, fun _ => rfl⟩⟩
  | some result =>
      obtain ⟨⟨⟩, middle, equated, finished⟩ := bind_ok.mp compiled
      obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
      exact ⟨equalValue_extends equated, fun valid => equalValue_sound equated valid⟩

theorem cell_sound {cell : Cell F} {before after : State F}
    (compiled : (modify (fun state => {state with cells := state.cells.push cell}) : Build F Unit)
      before = .ok ((), after)) :
    before.Extends after ∧ ∀ {rom : WireROM F} {calls : Circuit.CallRelation F} {assignment : Witness → F},
      after.Valid rom calls assignment → before.Valid rom calls assignment ∧
      ((before.activation cell.scope).denote assignment = 1 →
        (cell.address.denote assignment, cell.value.map (Circuit.ArithExpr.denote assignment)) ∈ rom.entries) := by
  change Except.ok ((), {before with cells := before.cells.push cell}) = Except.ok ((), after) at compiled
  have stateEq := congrArg Prod.snd (Except.ok.inj compiled)
  dsimp only at stateEq
  subst after
  have extension : before.Extends {before with cells := before.cells.push cell} :=
    ⟨fun _ _ => id, fun _ => id, fun _ => id, by simp⟩
  exact ⟨extension, fun valid => ⟨valid.of_extends extension, valid.2.2 cell (by simp)⟩⟩

theorem call_sound {call : Call F} {before after : State F}
    (compiled : (modify (fun state => {state with calls := state.calls.push call}) : Build F Unit)
      before = .ok ((), after)) :
    before.Extends after ∧ ∀ {rom : WireROM F} {calls : Circuit.CallRelation F} {assignment : Witness → F},
      after.Valid rom calls assignment → before.Valid rom calls assignment ∧
      ((before.activation call.scope).denote assignment = 1 →
        calls call.channel (call.message assignment).args (call.message assignment).result) := by
  change Except.ok ((), {before with calls := before.calls.push call}) = Except.ok ((), after) at compiled
  have stateEq := congrArg Prod.snd (Except.ok.inj compiled)
  dsimp only at stateEq
  subst after
  have extension : before.Extends {before with calls := before.calls.push call} :=
    ⟨fun _ _ => id, fun _ => id, by simp, fun _ => id⟩
  exact ⟨extension, fun valid => ⟨valid.of_extends extension, valid.2.1 call (by simp)⟩⟩

mutual
  theorem lower_sound {program : Program F} (checked : checkDeclarations program.enums = .ok ())
      (tags : program.enums.tagsValid F = true)
      {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
      {rom : WireROM F} (romValid : rom.Valid)
      {guard : CallGuard program.enums (rom.decode program.enums) sourceCalls}
      (callSound : CallsSound program rom calls sourceCalls guard)
      (callProvenance : ∀ name args result, sourceCalls name args result →
        (∀ v ∈ args, (rom.decode program.enums).Provenance v) →
        (rom.decode program.enums).Provenance result)
      {function : String} {locals : Locals F} {scope : ScopeId} {expr : Expr F}
      {target : Option (WireValue Witness)} {output : Symbolic F} {before after : State F}
      (compiled : lower program function locals scope expr target before = .ok (output, after)) :
      before.Extends after ∧ ∀ (assignment : Witness → F),
        (before.activation 0).denote assignment = 1 → after.Valid rom calls assignment →
        before.Valid rom calls assignment ∧ ((before.activation scope).denote assignment = 1 → ∀ environment,
          DecodesEnvironment program.enums (localsEnvironment locals assignment) environment →
          environment.Provenance (rom.decode program.enums) →
          guard.holds environment expr →
          ExpressionMeaning program.enums rom sourceCalls environment expr
            (output.map (Circuit.ArithExpr.denote assignment))) := by
    rw [lower.eq_def] at compiled
    obtain ⟨value, middle, valueRun, finishRun⟩ := bind_ok.mp compiled
    obtain ⟨finishExtension, finishMeaning⟩ := finish_sound finishRun
    have body : before.Extends middle ∧ ∀ (assignment : Witness → F),
        (before.activation 0).denote assignment = 1 → middle.Valid rom calls assignment →
        before.Valid rom calls assignment ∧ ((before.activation scope).denote assignment = 1 → ∀ environment,
          DecodesEnvironment program.enums (localsEnvironment locals assignment) environment →
          environment.Provenance (rom.decode program.enums) →
          guard.holds environment expr →
          ExpressionMeaning program.enums rom sourceCalls environment expr
            (value.map (Circuit.ArithExpr.denote assignment))) := by
      cases expr with
      | literal literal =>
          obtain ⟨rfl, rfl⟩ := pure_ok.mp valueRun
          exact ⟨.refl _, fun _ _ valid => ⟨valid, fun _ _ _ _ _ =>
            ⟨.field literal, by simp [Scalar.Circuit.ArithExpr.denote], .literal⟩⟩⟩
      | var name =>
          cases found : locals.find? (·.1 == name) with
          | none => simp [found] at valueRun
          | some binding =>
              rcases binding with ⟨bindingName, wire⟩
              have same : bindingName = name := by simpa using List.find?_some found
              subst bindingName
              obtain ⟨rfl, rfl⟩ := pure_ok.mp (by simpa only [found] using valueRun)
              refine ⟨.refl _, fun assignment _ valid => ⟨valid, fun _ environment decoded _ _ => ?_⟩⟩
              obtain ⟨value, lookup, valueDecode⟩ := decoded.find name
                (wire := (name, wire.map (Circuit.ArithExpr.denote assignment)))
                (by simp [localsEnvironment, List.find?_map, Function.comp_def, found])
              exact ⟨value, valueDecode, .var lookup⟩
      | tuple items =>
          obtain ⟨wires, last, argsRun, finished⟩ := bind_ok.mp valueRun
          obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
          obtain ⟨extension, meaning⟩ := lowerArgs_sound checked tags romValid callSound callProvenance argsRun
          refine ⟨extension, fun assignment root valid => ?_⟩
          obtain ⟨previous, evaluated⟩ := meaning assignment root valid
          refine ⟨previous, fun active environment decoded trusted guarded => ?_⟩
          obtain ⟨values, decodedValues, evaluations⟩ := evaluated active environment decoded trusted
            (fun item member => guard.sub guarded (.tuple member))
          exact ⟨.tuple values, by
            simpa only [WireValue.map_tuple] using WireValue.decode_tuple checked tags decodedValues,
            .tuple evaluations⟩
      | construct name ctor args =>
          cases found : program.enums.findEnum? name with
          | none => simp [found] at valueRun
          | some definition =>
              cases atIndex : definition.constructors[definition.constructors.findIdx (·.name == ctor)]? with
              | none => simp [found, atIndex] at valueRun
              | some constructor =>
                  simp only [found, atIndex] at valueRun
                  obtain ⟨wires, s₁, argsRun, rest⟩ := bind_ok.mp valueRun
                  split at rest
                  · simp [StateT.bind, bind, Except.bind] at rest
                  · rename_i types
                    obtain ⟨⟨⟩, unchangedState, unchanged, layoutBind⟩ := bind_ok.mp rest
                    obtain ⟨_, stateEq⟩ := pure_ok.mp unchanged
                    subst unchangedState
                    obtain ⟨layout, layoutState, layoutRun, shapeBind⟩ := bind_ok.mp layoutBind
                    obtain ⟨expansion, stateEq⟩ := getLayout_eq layoutRun
                    subst layoutState
                    split at shapeBind
                    · simp [StateT.bind, bind, Except.bind] at shapeBind
                    · obtain ⟨⟨⟩, unchangedState, unchanged, finished⟩ := bind_ok.mp shapeBind
                      obtain ⟨_, stateEq⟩ := pure_ok.mp unchanged
                      subst unchangedState
                      obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
                      obtain ⟨extension, meaning⟩ := lowerArgs_sound checked tags romValid callSound callProvenance argsRun
                      refine ⟨extension, fun assignment root valid => ?_⟩
                      obtain ⟨previous, evaluated⟩ := meaning assignment root valid
                      refine ⟨previous, fun active environment decoded trusted guarded => ?_⟩
                      obtain ⟨values, argsDecode, argsEval⟩ := evaluated active environment decoded trusted
                        (fun item member => guard.sub guarded (.construct member))
                      have ctorName : constructor.name = ctor := by
                        simpa using List.findIdx_of_getElem?_eq_some atIndex
                      refine ⟨.construct name ctor values, ?_, .construct argsEval⟩
                      have constructed := WireValue.decode_construct checked tags found atIndex argsDecode
                        (by simpa [Function.comp_def, WireValue.map] using (not_ne_iff.mp types)) expansion
                      simpa [ctorName, WireValue.map, List.map_flatMap, List.flatMap_map,
                        List.map_map, Function.comp_def, Scalar.Circuit.ArithExpr.denote] using constructed
      | project operand index =>
          obtain ⟨input, s₁, inputRun, rest⟩ := bind_ok.mp valueRun
          rcases input with ⟨type, words⟩
          cases type with
          | field | ptr | enum => simp at rest
          | tuple types =>
              dsimp only at rest
              obtain ⟨wires, s₂, splitRun, resultBind⟩ := bind_ok.mp rest
              obtain ⟨stateEq, reference⟩ := splitValues_reference splitRun
              subst s₂
              cases projected : wires[index]? with
              | none => simp [projected] at resultBind
              | some result =>
                  obtain ⟨rfl, rfl⟩ := pure_ok.mp (by simpa only [projected] using resultBind)
                  obtain ⟨extension, meaning⟩ := lower_sound checked tags romValid callSound callProvenance inputRun
                  refine ⟨extension, fun assignment root valid => ?_⟩
                  obtain ⟨previous, evaluated⟩ := meaning assignment root valid
                  refine ⟨previous, fun active environment decoded trusted guarded => ?_⟩
                  obtain ⟨value, inputDecode, inputEval⟩ := evaluated active environment decoded trusted (guard.sub guarded (by constructor))
                  obtain ⟨values, rfl, decodedValues⟩ := Circuit.Compiler.splitValues_decode checked (reference {}) inputDecode
                  obtain ⟨value, valueAt, valueDecode⟩ := decodedValues.getElem (index := index)
                    (wire := result.map (Circuit.ArithExpr.denote assignment))
                    (by simp [List.getElem?_map, projected])
                  exact ⟨value, valueDecode, .project inputEval (by simp [projectValue, valueAt, pure, Except.pure])⟩
      | letValue pat operand body =>
          obtain ⟨input, s₁, inputRun, patternBind⟩ := bind_ok.mp valueRun
          obtain ⟨⟨conditions, bindings⟩, s₂, patternRun, guardBind⟩ := bind_ok.mp patternBind
          obtain ⟨stateEq, matched⟩ := pattern_correct checked tags patternRun
          subst s₂
          obtain ⟨⟨⟩, s₃, guardRun, bodyRun⟩ := bind_ok.mp guardBind
          have guardRun' : (do for condition in conditions do equation scope condition : Build F Unit)
              s₁ = .ok ((), s₃) := bind_ok.mpr ⟨(), s₃, guardRun, rfl⟩
          obtain ⟨inputExtension, inputMeaning⟩ := lower_sound checked tags romValid callSound callProvenance inputRun
          have guardExtension := equations_extends guardRun'
          obtain ⟨bodyExtension, bodyMeaning⟩ := lower_sound checked tags romValid callSound callProvenance bodyRun
          have beforeBody := inputExtension.trans guardExtension
          refine ⟨beforeBody.trans bodyExtension, fun assignment root valid => ?_⟩
          obtain ⟨s₃valid, bodyEval⟩ := bodyMeaning assignment (beforeBody.active root) valid
          obtain ⟨s₁valid, equations⟩ := equations_sound guardRun' s₃valid
          obtain ⟨previous, inputEval⟩ := inputMeaning assignment root s₁valid
          refine ⟨previous, fun active environment decoded trusted guarded => ?_⟩
          obtain ⟨inputValue, inputDecode, inputEval⟩ := inputEval active environment decoded trusted
            (guard.sub guarded .letValue)
          have zeros : AllZero conditions assignment := fun condition member => by
            simpa only [inputExtension.active active, one_mul] using equations condition member
          rcases matched assignment inputValue inputDecode with
            ⟨values, matched, _, decodedBindings⟩ | ⟨_, failed⟩
          · obtain ⟨value, resultDecode, evaluated⟩ := bodyEval (beforeBody.active active) (values ++ environment)
              (by simpa only [localsEnvironment_append] using decodedBindings.append decoded)
              (by
                intro binding member
                rcases List.mem_append.mp member with member | member
                · exact Pattern.bindings_provenance
                    (inputEval.provenance (WireROM.decode_valid romValid) callProvenance trusted) matched binding member
                · exact trusted binding member)
              (guard.sub guarded (.letBody inputEval matched))
            exact ⟨value, resultDecode, .letValue inputEval matched evaluated⟩
          · exact (failed zeros).elim
      | store operand =>
          obtain ⟨input, s₁, inputRun, destBind⟩ := bind_ok.mp valueRun
          obtain ⟨result, s₂, destRun, shapeBind⟩ := bind_ok.mp destBind
          have resultType := (destination_spec destRun).2.2
          rcases result with ⟨resultType', resultWords⟩
          dsimp only at resultType
          subst resultType'
          cases resultWords with
          | nil => simp at shapeBind
          | cons address words =>
              cases words with
              | cons => simp at shapeBind
              | nil =>
                  dsimp only at shapeBind
                  obtain ⟨⟨⟩, s₃, cellRun, finished⟩ := bind_ok.mp shapeBind
                  obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
                  obtain ⟨inputExtension, inputMeaning⟩ := lower_sound checked tags romValid callSound callProvenance inputRun
                  have beforeCell := inputExtension.trans (destination_extends destRun)
                  obtain ⟨cellExtension, cellMeaning⟩ := cell_sound cellRun
                  refine ⟨beforeCell.trans cellExtension, fun assignment root valid => ?_⟩
                  obtain ⟨s₂valid, cell⟩ := cellMeaning valid
                  obtain ⟨previous, evaluated⟩ := inputMeaning assignment root (destination_valid destRun s₂valid)
                  refine ⟨previous, fun active environment decoded trusted guarded => ?_⟩
                  obtain ⟨value, valueDecode, valueEval⟩ := evaluated active environment decoded trusted (guard.sub guarded (by constructor))
                  obtain ⟨type, _, layout, expansion, _⟩ := WireValue.decode_spec valueDecode
                  have names := (Declarations.layout_parts expansion).1
                  refine ⟨.ptr value.type (assignment address), ?_, .store valueEval ?_⟩
                  · simpa only [WireValue.map_ptr, Scalar.Circuit.ArithExpr.denote, type, WireValue.map, WireValue.ptr, List.map_cons, List.map_nil] using
                      WireValue.decode_ptr names (assignment address)
                  · exact WireROM.mem_decode.mpr ⟨_, cell (beforeCell.active active), valueDecode⟩
      | load operand =>
          obtain ⟨input, s₁, inputRun, shapeBind⟩ := bind_ok.mp valueRun
          rcases input with ⟨type, words⟩
          cases type with
          | field | tuple | enum => simp at shapeBind
          | ptr pointerType =>
              cases words with
              | nil => simp at shapeBind
              | cons address words =>
                  cases words with
                  | cons => simp at shapeBind
                  | nil =>
                      dsimp only at shapeBind
                      obtain ⟨result, s₂, destRun, cellBind⟩ := bind_ok.mp shapeBind
                      obtain ⟨⟨⟩, s₃, cellRun, finished⟩ := bind_ok.mp cellBind
                      obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
                      obtain ⟨inputExtension, inputMeaning⟩ :=
                        lower_sound checked tags romValid callSound callProvenance inputRun
                      have beforeCell := inputExtension.trans (destination_extends destRun)
                      obtain ⟨cellExtension, cellMeaning⟩ := cell_sound cellRun
                      refine ⟨beforeCell.trans cellExtension, fun assignment root valid => ?_⟩
                      obtain ⟨s₂valid, cell⟩ := cellMeaning valid
                      obtain ⟨previous, evaluated⟩ := inputMeaning assignment root (destination_valid destRun s₂valid)
                      refine ⟨previous, fun active environment decoded trusted guarded => ?_⟩
                      obtain ⟨value, valueDecode, valueEval⟩ := evaluated active environment decoded trusted (guard.sub guarded (by constructor))
                      have same := WireValue.ptr_decoded_eq valueDecode
                      subst value
                      have pointerTrusted := valueEval.provenance (WireROM.decode_valid romValid) callProvenance trusted
                      obtain ⟨value, resultDecode, resultType, _⟩ :=
                        WireROM.load_of_provenance romValid pointerTrusted (cell (beforeCell.active active))
                          (by simpa only [WireValue.map] using (destination_spec destRun).2.2)
                      exact ⟨value, resultDecode, .load valueEval
                        (WireROM.mem_decode.mpr ⟨_, cell (beforeCell.active active), resultDecode⟩) resultType⟩
      | neg operand =>
          obtain ⟨input, s₁, inputRun, rest⟩ := bind_ok.mp valueRun
          obtain ⟨polynomial, s₂, fieldRun, finished⟩ := bind_ok.mp rest
          obtain ⟨rfl, rfl⟩ := asField_eq fieldRun
          obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
          obtain ⟨extension, meaning⟩ := lower_sound checked tags romValid callSound callProvenance inputRun
          refine ⟨extension, fun assignment root valid => ?_⟩
          obtain ⟨previous, evaluated⟩ := meaning assignment root valid
          refine ⟨previous, fun active environment decoded trusted guarded => ?_⟩
          obtain ⟨value, valueDecode, valueEval⟩ := evaluated active environment decoded trusted (guard.sub guarded (by constructor))
          simp only [WireValue.map_field, WireValue.decode_field, Option.some.injEq] at valueDecode
          subst value
          exact ⟨.field (0 - polynomial.denote assignment), by simp [Scalar.Circuit.ArithExpr.denote],
            .neg valueEval (by simp [evalNeg])⟩
      | hint type key channel =>
          obtain ⟨input, s₁, keyRun, rest⟩ := bind_ok.mp valueRun
          split at rest
          · simp [StateT.bind, bind, Except.bind] at rest
          · rename_i free
            have free : type.pointerFree program.enums = true := by simpa using free
            obtain ⟨⟨⟩, unchangedState, unchanged, destBind⟩ := bind_ok.mp rest
            obtain ⟨_, stateEq⟩ := pure_ok.mp unchanged
            subst unchangedState
            obtain ⟨result, s₂, destRun, validationBind⟩ := bind_ok.mp destBind
            obtain ⟨⟨⟩, s₃, validationRun, finished⟩ := bind_ok.mp validationBind
            obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
            obtain ⟨keyExtension, keyMeaning⟩ := lower_sound checked tags romValid callSound callProvenance keyRun
            have destExtension := destination_extends destRun
            obtain ⟨validationExtension, validationMeaning⟩ := validateValue_sound checked tags validationRun
            have beforeValidation := keyExtension.trans destExtension
            refine ⟨beforeValidation.trans validationExtension, fun assignment root valid => ?_⟩
            obtain ⟨s₂valid, resultDecoded⟩ := validationMeaning rom calls assignment (beforeValidation.active root) valid
            obtain ⟨previous, keyEval⟩ := keyMeaning assignment root (destination_valid destRun s₂valid)
            refine ⟨previous, fun active environment decoded trusted guarded => ?_⟩
            obtain ⟨keyValue, _, keyEval⟩ := keyEval active environment decoded trusted
              (guard.sub guarded .hint)
            obtain ⟨value, resultDecode⟩ := resultDecoded (beforeValidation.active active)
            have spec := WireValue.decode_spec resultDecode
            have shape : value.type = type := spec.1.trans (destination_spec destRun).2.2
            have valueFree := Value.pointerFree_of_type (shape ▸ free) spec.2.1
            obtain ⟨constant, same⟩ := value.exists_constant valueFree
            subst value
            exact ⟨_, resultDecode, .hint keyEval (by
              simpa [Value.WellTyped, Value.hasType] using And.intro shape spec.2.1)⟩
      | assertEq message left right =>
          obtain ⟨leftWire, s₁, leftRun, rest⟩ := bind_ok.mp valueRun
          obtain ⟨rightWire, s₂, rightRun, rest⟩ := bind_ok.mp rest
          split at rest
          · simp [StateT.bind, bind, Except.bind] at rest
          · rename_i free
            obtain ⟨⟨⟩, unchangedState, unchanged, eqBind⟩ := bind_ok.mp rest
            obtain ⟨_, stateEq⟩ := pure_ok.mp unchanged
            subst unchangedState
            obtain ⟨⟨⟩, last, equated, finished⟩ := bind_ok.mp eqBind
            obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
            obtain ⟨leftExtension, leftMeaning⟩ := lower_sound checked tags romValid callSound callProvenance leftRun
            obtain ⟨rightExtension, rightMeaning⟩ := lower_sound checked tags romValid callSound callProvenance rightRun
            have beforeEq := leftExtension.trans rightExtension
            refine ⟨beforeEq.trans (equalValue_extends equated), fun assignment root valid => ?_⟩
            obtain ⟨valid₂, equal⟩ := equalValue_sound equated valid
            obtain ⟨valid₁, rightEval⟩ := rightMeaning assignment (leftExtension.active root) valid₂
            obtain ⟨previous, leftEval⟩ := leftMeaning assignment root valid₁
            refine ⟨previous, fun active environment decoded trusted guarded => ?_⟩
            obtain ⟨x, xDecode, xEval⟩ := leftEval active environment decoded trusted (guard.sub guarded (by constructor))
            obtain ⟨y, yDecode, yEval⟩ := rightEval (leftExtension.active active) environment decoded trusted (guard.sub guarded (by constructor))
            have same : x = y := Option.some.inj (xDecode.symm.trans ((equal (beforeEq.active active)) ▸ yDecode))
            have data := WireValue.decode_spec xDecode
            have pointerFree : x.pointerFree = true := Value.pointerFree_of_type
              (by simpa [data.1, WireValue.type_map] using free) data.2.1
            exact ⟨.tuple [], by simpa only [WireValue.map_tuple, List.map_nil] using
              WireValue.decode_tuple checked tags (.nil : DecodesValues program.enums [] []),
              .assertEq xEval yEval (evalAssertEq_ok.mpr ⟨pointerFree, same, rfl⟩)⟩
      | ptrEq left right =>
          obtain ⟨leftWire, s₁, leftRun, rightBind⟩ := bind_ok.mp valueRun
          rcases leftWire with ⟨lt, lw⟩
          cases lt with
          | field | tuple | enum => simp at rightBind
          | ptr t₁ =>
              cases lw with
              | nil => simp at rightBind
              | cons a₁ lrest =>
                  cases lrest with
                  | cons => simp at rightBind
                  | nil =>
                      dsimp only at rightBind
                      obtain ⟨rightWire, s₂, rightRun, typeCheck⟩ := bind_ok.mp rightBind
                      rcases rightWire with ⟨rt, rw'⟩
                      cases rt with
                      | field | tuple | enum => simp at typeCheck
                      | ptr t₂ =>
                          cases rw' with
                          | nil => simp at typeCheck
                          | cons a₂ rrest =>
                              cases rrest with
                              | cons => simp at typeCheck
                              | nil =>
                                  dsimp only at typeCheck
                                  split at typeCheck
                                  · simp [StateT.bind, bind, Except.bind] at typeCheck
                                  · rename_i sameType
                                    have sameType : t₁ = t₂ := not_ne_iff.mp sameType
                                    subst sameType
                                    obtain ⟨⟨⟩, s₂', unchanged, choiceBind⟩ := bind_ok.mp typeCheck
                                    obtain ⟨_, stateEq⟩ := pure_ok.mp unchanged
                                    subst s₂'
                                    obtain ⟨branches, s₃, choiceRun, branchBind⟩ := bind_ok.mp choiceBind
                                    cases branches with
                                    | nil => simp at branchBind
                                    | cons eqBranch brest =>
                                        cases brest with
                                        | nil => simp at branchBind
                                        | cons neqBranch brest₂ =>
                                            cases brest₂ with
                                            | cons => simp at branchBind
                                            | nil =>
                                                dsimp only at branchBind
                                                obtain ⟨⟨⟩, s₄, eqRun, failBind⟩ := bind_ok.mp branchBind
                                                obtain ⟨⟨⟩, s₅, failRun, scopeBind⟩ := bind_ok.mp failBind
                                                obtain ⟨eqScope, s₆, scopeRun, pureRun⟩ := bind_ok.mp scopeBind
                                                obtain ⟨eqScopeFound, stateEq⟩ := getScope_eq scopeRun
                                                subst s₆
                                                obtain ⟨rfl, rfl⟩ := pure_ok.mp pureRun
                                                obtain ⟨leftExt, leftMeaning⟩ :=
                                                  lower_sound checked tags romValid callSound callProvenance leftRun
                                                obtain ⟨rightExt, rightMeaning⟩ :=
                                                  lower_sound checked tags romValid callSound callProvenance rightRun
                                                have beforeChoice := leftExt.trans rightExt
                                                have choiceExt := choice_extends choiceRun
                                                have eqExt := equation_extends eqRun
                                                have failExt := failure_extends failRun
                                                have afterChoiceExt := eqExt.trans failExt
                                                refine ⟨((beforeChoice.trans choiceExt).trans eqExt).trans failExt,
                                                  fun assignment root valid => ?_⟩
                                                obtain ⟨s₄valid, failMeaning⟩ := failure_sound failRun valid
                                                obtain ⟨s₃valid, eqEquation⟩ := equation_valid eqRun s₄valid
                                                obtain ⟨s₂valid, cs⟩ := choice_sound choiceRun s₃valid (beforeChoice.active root)
                                                obtain ⟨s₁valid, rightEval⟩ := rightMeaning assignment (leftExt.active root) s₂valid
                                                obtain ⟨previous, leftEval⟩ := leftMeaning assignment root s₁valid
                                                refine ⟨previous, fun active environment decoded trusted guarded => ?_⟩
                                                obtain ⟨x, xDecode, xEval⟩ := leftEval active environment decoded trusted (guard.sub guarded (by constructor))
                                                obtain ⟨y, yDecode, yEval⟩ := rightEval (leftExt.active active) environment decoded trusted
                                                  (guard.sub guarded (by constructor))
                                                have hx := WireValue.ptr_decoded_eq xDecode
                                                have hy := WireValue.ptr_decoded_eq yDecode
                                                subst x; subst y
                                                have eqBranchValid : eqBranch < s₃.scopes.size :=
                                                  choice_child_bound choiceRun eqBranch (by simp)
                                                have eqActEq : eqScope.activation = s₃.activation eqBranch := by
                                                  have h5 := afterChoiceExt.activation_eq eqBranchValid
                                                  simpa [State.activation, eqScopeFound] using h5
                                                obtain ⟨⟨idx, hidx⟩, hi, _⟩ := cs.active (beforeChoice.active active)
                                                match idx with
                                                | 0 =>
                                                  have hEqOne : (s₃.activation eqBranch).denote assignment = 1 := by
                                                    simpa using hi
                                                  have hDiffZero : a₁.denote assignment - a₂.denote assignment = 0 := by
                                                    simpa [hEqOne, Scalar.Circuit.ArithExpr.denote] using eqEquation
                                                  have hAddrEq : a₁.denote assignment = a₂.denote assignment :=
                                                    sub_eq_zero.mp hDiffZero
                                                  refine ⟨.field (if a₁.denote assignment = a₂.denote assignment then 1 else 0),
                                                    ?_, .ptrEq xEval yEval⟩
                                                  simp [WireValue.map_field, WireValue.decode_field, eqActEq, hEqOne, hAddrEq]
                                                | 1 =>
                                                  have hNeqOne : (s₃.activation neqBranch).denote assignment = 1 := by
                                                    simpa using hi
                                                  have hEqZero : (s₃.activation eqBranch).denote assignment = 0 := by
                                                    have hexcl := cs.exclusive ⟨0, by simp⟩ ⟨1, by simp⟩ (by intro h; cases h)
                                                    simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ] at hexcl
                                                    rw [hNeqOne, mul_one] at hexcl
                                                    exact hexcl
                                                  have hNotZero := failMeaning (by rw [eqExt.active hNeqOne])
                                                  have hAddrNe : a₁.denote assignment ≠ a₂.denote assignment := by
                                                    intro hEq
                                                    apply hNotZero
                                                    intro c hc
                                                    simp only [List.mem_singleton] at hc
                                                    subst hc
                                                    simp [Scalar.Circuit.ArithExpr.denote, hEq]
                                                  refine ⟨.field (if a₁.denote assignment = a₂.denote assignment then 1 else 0),
                                                    ?_, .ptrEq xEval yEval⟩
                                                  simp [WireValue.map_field, WireValue.decode_field, eqActEq, hEqZero, hAddrNe]
                                                | _ + 2 => simp at hidx
      | binary op left right =>
          obtain ⟨leftWire, s₁, leftRun, leftBind⟩ := bind_ok.mp valueRun
          obtain ⟨leftPoly, s₂, leftField, rightBind⟩ := bind_ok.mp leftBind
          obtain ⟨rfl, rfl⟩ := asField_eq leftField
          obtain ⟨rightWire, s₃, rightRun, rightFieldBind⟩ := bind_ok.mp rightBind
          obtain ⟨rightPoly, s₄, rightField, rest⟩ := bind_ok.mp rightFieldBind
          obtain ⟨rfl, rfl⟩ := asField_eq rightField
          obtain ⟨leftExtension, leftMeaning⟩ := lower_sound checked tags romValid callSound callProvenance leftRun
          obtain ⟨rightExtension, rightMeaning⟩ := lower_sound checked tags romValid callSound callProvenance rightRun
          have beforeOperation := leftExtension.trans rightExtension
          cases op with
          | add | sub | mul =>
              obtain ⟨rfl, rfl⟩ := pure_ok.mp rest
              refine ⟨beforeOperation, fun assignment root valid => ?_⟩
              obtain ⟨s₁valid, rightEval⟩ := rightMeaning assignment (leftExtension.active root) valid
              obtain ⟨previous, leftEval⟩ := leftMeaning assignment root s₁valid
              refine ⟨previous, fun active environment decoded trusted guarded => ?_⟩
              obtain ⟨x, xDecode, xEval⟩ := leftEval active environment decoded trusted (guard.sub guarded (by constructor))
              obtain ⟨y, yDecode, yEval⟩ := rightEval (leftExtension.active active) environment decoded trusted (guard.sub guarded (by constructor))
              simp only [WireValue.map_field, WireValue.decode_field, Option.some.injEq] at xDecode yDecode
              subst x; subst y
              exact ⟨_, WireValue.decode_field _ _, .binary xEval yEval (by
                simp [evalBinOp, Scalar.Circuit.ArithExpr.denote])⟩
          | div =>
              cases folded : rightPoly.constantInverse? with
              | some inverse =>
                  simp only [folded] at rest
                  obtain ⟨rfl, rfl⟩ := pure_ok.mp rest
                  refine ⟨beforeOperation, fun assignment root valid => ?_⟩
                  obtain ⟨s₁valid, rightEval⟩ := rightMeaning assignment (leftExtension.active root) valid
                  obtain ⟨previous, leftEval⟩ := leftMeaning assignment root s₁valid
                  refine ⟨previous, fun active environment decoded trusted guarded => ?_⟩
                  obtain ⟨x, xDecode, xEval⟩ := leftEval active environment decoded trusted (guard.sub guarded (by constructor))
                  obtain ⟨y, yDecode, yEval⟩ := rightEval (leftExtension.active active) environment decoded trusted (guard.sub guarded (by constructor))
                  simp only [WireValue.map_field, WireValue.decode_field, Option.some.injEq] at xDecode yDecode
                  subst x; subst y
                  have known := Polynomial.constantInverse?_sound folded assignment
                  exact ⟨_, WireValue.decode_field _ _, .binary xEval yEval (by
                    simp [evalBinOp, Scalar.Circuit.ArithExpr.denote, known.1, known.2, div_eq_mul_inv])⟩
              | none =>
                  simp only [folded] at rest
                  obtain ⟨inverse, s₅, inverseRun, inverseBind⟩ := bind_ok.mp rest
                  obtain ⟨⟨⟩, s₆, equationRun, finished⟩ := bind_ok.mp inverseBind
                  obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
                  have beforeEquation := beforeOperation.trans (fresh_extends inverseRun)
                  refine ⟨beforeEquation.trans (equation_extends equationRun), fun assignment root valid => ?_⟩
                  obtain ⟨s₅valid, equation⟩ := equation_valid equationRun valid
                  have s₃valid := fresh_valid inverseRun s₅valid
                  obtain ⟨s₁valid, rightEval⟩ := rightMeaning assignment (leftExtension.active root) s₃valid
                  obtain ⟨previous, leftEval⟩ := leftMeaning assignment root s₁valid
                  refine ⟨previous, fun active environment decoded trusted guarded => ?_⟩
                  obtain ⟨x, xDecode, xEval⟩ := leftEval active environment decoded trusted (guard.sub guarded (by constructor))
                  obtain ⟨y, yDecode, yEval⟩ := rightEval (leftExtension.active active) environment decoded trusted (guard.sub guarded (by constructor))
                  simp only [WireValue.map_field, WireValue.decode_field, Option.some.injEq] at xDecode yDecode
                  subst x; subst y
                  change (s₅.activation scope).denote assignment *
                    (rightPoly.denote assignment * assignment inverse - 1) = 0 at equation
                  rw [beforeEquation.active active, one_mul] at equation
                  exact ⟨_, WireValue.decode_field _ _, .binary xEval yEval (by
                    simp [evalBinOp, Scalar.Circuit.ArithExpr.denote, Scalar.Circuit.inverse_nonzero equation,
                      Scalar.Circuit.inverse_eq equation, div_eq_mul_inv])⟩
      | call name args =>
          cases found : program.findSignature? name with
          | none => simp [found] at valueRun
          | some callee =>
              simp only [found] at valueRun
              obtain ⟨arguments, s₁, argsRun, guardBind⟩ := bind_ok.mp valueRun
              split at guardBind
              · simp [StateT.bind, bind, Except.bind] at guardBind
              · obtain ⟨⟨⟩, unchangedState, unchanged, destBind⟩ := bind_ok.mp guardBind
                obtain ⟨_, stateEq⟩ := pure_ok.mp unchanged
                subst unchangedState
                obtain ⟨result, s₂, destRun, callBind⟩ := bind_ok.mp destBind
                obtain ⟨⟨⟩, s₃, callRun, finished⟩ := bind_ok.mp callBind
                obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
                obtain ⟨argsExtension, argsMeaning⟩ := lowerArgs_sound checked tags romValid callSound callProvenance argsRun
                have beforeCall := argsExtension.trans (destination_extends destRun)
                obtain ⟨callExtension, callMeaning⟩ := call_sound callRun
                refine ⟨beforeCall.trans callExtension, fun assignment root valid => ?_⟩
                obtain ⟨s₂valid, callValid⟩ := callMeaning valid
                obtain ⟨previous, argsEval⟩ := argsMeaning assignment root (destination_valid destRun s₂valid)
                refine ⟨previous, fun active environment decoded trusted guarded => ?_⟩
                obtain ⟨values, argsDecode, argsEval⟩ := argsEval active environment decoded trusted
                  (fun arg member => guard.sub guarded (.callArg member))
                obtain ⟨value, resultDecode, calleeEval⟩ :=
                  callSound name _ _ (callValid (beforeCall.active active))
                  (by
                    intro sig hsig
                    obtain rfl := Option.some.inj (found.symm.trans hsig)
                    simpa only [Call.message, WireValue.type_map] using (destination_spec destRun).2.2)
                  values argsDecode
                  (argsEval.provenance (WireROM.decode_valid romValid) callProvenance trusted)
                  (guard.call guarded argsEval)
                exact ⟨value, by simpa only [WireValue.map_map, Function.comp_def, Scalar.Circuit.ArithExpr.denote, Call.message] using resultDecode, .call argsEval calleeEval⟩
      | matchValue scrutinee arms =>
          obtain ⟨⟨⟩, checkState, checkRun, typeBind⟩ := bind_ok.mp valueRun
          obtain ⟨_, stateEq⟩ := lift_eq_ok checkRun
          subst checkState
          obtain ⟨type, typeState, typeRun, scrutineeBind⟩ := bind_ok.mp typeBind
          obtain ⟨_, stateEq⟩ := lift_eq_ok typeRun
          subst typeState
          obtain ⟨input, s₁, scrutineeRun, destBind⟩ := bind_ok.mp scrutineeBind
          obtain ⟨result, s₂, destRun, choiceBind⟩ := bind_ok.mp destBind
          obtain ⟨branches, s₄, choiceRun, armsBind⟩ := bind_ok.mp choiceBind
          obtain ⟨⟨⟩, s₅, armsRun, finished⟩ := bind_ok.mp armsBind
          obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
          obtain ⟨inputExtension, inputMeaning⟩ := lower_sound checked tags romValid callSound callProvenance scrutineeRun
          have beforeChoice := inputExtension.trans (destination_extends destRun)
          have choiceExtension := choice_extends choiceRun
          have beforeArms := beforeChoice.trans choiceExtension
          obtain ⟨armsExtension, armsMeaning⟩ := lowerArms_sound checked tags romValid callSound callProvenance
            (choice_length choiceRun) armsRun
          refine ⟨beforeArms.trans armsExtension, fun assignment root valid => ?_⟩
          obtain ⟨s₄valid, armsEval⟩ := armsMeaning assignment (beforeArms.active root) valid
          have s₂valid := s₄valid.of_extends choiceExtension
          obtain ⟨previous, inputEval⟩ := inputMeaning assignment root (destination_valid destRun s₂valid)
          refine ⟨previous, fun active environment decoded trusted guarded => ?_⟩
          obtain ⟨inputValue, inputDecode, evaluated⟩ := inputEval active environment decoded trusted
            (guard.sub guarded .matchScrutinee)
          obtain ⟨branch, member, enabled⟩ := choice_active choiceRun s₄valid (beforeChoice.active root)
            (beforeChoice.active active)
          obtain ⟨_, bindings, body, selected, value, valueDecode, bodyEval⟩ :=
            armsEval environment decoded trusted inputValue inputDecode
              (evaluated.provenance (WireROM.decode_valid romValid) callProvenance trusted)
              (fun _ bindings body selected =>
                guard.sub guarded (.matchArm evaluated selected)) branch member enabled
          exact ⟨value, by simpa only [WireValue.map_map, Function.comp_def, Scalar.Circuit.ArithExpr.denote, Call.message] using valueDecode,
            .matchValue evaluated selected bodyEval⟩
    refine ⟨body.1.trans finishExtension, fun assignment root valid => ?_⟩
    obtain ⟨middleValid, equal⟩ := finishMeaning valid
    obtain ⟨beforeValid, evaluated⟩ := body.2 assignment root middleValid
    refine ⟨beforeValid, fun active environment decoded trusted guarded => ?_⟩
    rw [equal (body.1.active active)]
    exact evaluated active environment decoded trusted guarded
  termination_by sizeOf expr

  theorem lowerArgs_sound {program : Program F} (checked : checkDeclarations program.enums = .ok ())
      (tags : program.enums.tagsValid F = true)
      {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
      {rom : WireROM F} (romValid : rom.Valid)
      {guard : CallGuard program.enums (rom.decode program.enums) sourceCalls}
      (callSound : CallsSound program rom calls sourceCalls guard)
      (callProvenance : ∀ name args result, sourceCalls name args result →
        (∀ v ∈ args, (rom.decode program.enums).Provenance v) →
        (rom.decode program.enums).Provenance result)
      {function : String} {locals : Locals F} {scope : ScopeId} {args : List (Expr F)}
      {outputs : List (Symbolic F)} {before after : State F}
      (compiled : lowerArgs program function locals scope args before = .ok (outputs, after)) :
      before.Extends after ∧ ∀ (assignment : Witness → F),
        (before.activation 0).denote assignment = 1 → after.Valid rom calls assignment →
        before.Valid rom calls assignment ∧ ((before.activation scope).denote assignment = 1 → ∀ environment,
          DecodesEnvironment program.enums (localsEnvironment locals assignment) environment →
          environment.Provenance (rom.decode program.enums) →
          (∀ arg ∈ args, guard.holds environment arg) → ∃ values,
          DecodesValues program.enums (outputs.map (WireValue.map (Circuit.ArithExpr.denote assignment))) values ∧
          ROMEvalArgsWith program.enums (rom.decode program.enums) sourceCalls environment args values) := by
    cases args with
    | nil =>
        obtain ⟨rfl, rfl⟩ := pure_ok.mp (by simpa only [lowerArgs] using compiled)
        exact ⟨.refl _, fun _ _ valid => ⟨valid, fun _ _ _ _ _ => ⟨[], .nil, .nil⟩⟩⟩
    | cons arg args =>
        simp only [lowerArgs] at compiled
        obtain ⟨head, middle, headRun, rest⟩ := bind_ok.mp compiled
        obtain ⟨tail, last, tailRun, finished⟩ := bind_ok.mp rest
        obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
        obtain ⟨headExtension, headMeaning⟩ := lower_sound checked tags romValid callSound callProvenance headRun
        obtain ⟨tailExtension, tailMeaning⟩ := lowerArgs_sound checked tags romValid callSound callProvenance tailRun
        refine ⟨headExtension.trans tailExtension, fun assignment root valid => ?_⟩
        obtain ⟨middleValid, tailEval⟩ := tailMeaning assignment (headExtension.active root) valid
        obtain ⟨previous, headEval⟩ := headMeaning assignment root middleValid
        refine ⟨previous, fun active environment decoded trusted guarded => ?_⟩
        obtain ⟨head, headDecode, headEval⟩ := headEval active environment decoded trusted
          (guarded arg List.mem_cons_self)
        obtain ⟨tail, tailDecode, tailEval⟩ := tailEval (headExtension.active active) environment decoded trusted
          (fun other member => guarded other (List.mem_cons_of_mem _ member))
        exact ⟨head :: tail, .cons headDecode tailDecode, .cons headEval tailEval⟩
  termination_by sizeOf args

  theorem lowerArms_sound {program : Program F} (checked : checkDeclarations program.enums = .ok ())
      (tags : program.enums.tagsValid F = true)
      {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
      {rom : WireROM F} (romValid : rom.Valid)
      {guard : CallGuard program.enums (rom.decode program.enums) sourceCalls}
      (callSound : CallsSound program rom calls sourceCalls guard)
      (callProvenance : ∀ name args result, sourceCalls name args result →
        (∀ v ∈ args, (rom.decode program.enums).Provenance v) →
        (rom.decode program.enums).Provenance result)
      {function : String} {locals : Locals F} {scrutinee : Symbolic F} {result : WireValue Witness}
      {scopes : List ScopeId} {arms : List (Pattern F × Expr F)} {previous : List (List (Polynomial F))}
      (length : scopes.length = (retainArms program.enums arms).length) {before after : State F}
      (compiled : lowerArms program function locals scrutinee result scopes arms previous before = .ok ((), after)) :
      before.Extends after ∧ ∀ (assignment : Witness → F),
        (before.activation 0).denote assignment = 1 → after.Valid rom calls assignment →
        before.Valid rom calls assignment ∧ ∀ environment,
          DecodesEnvironment program.enums (localsEnvironment locals assignment) environment →
          environment.Provenance (rom.decode program.enums) → ∀ input,
          (scrutinee.map (Circuit.ArithExpr.denote assignment)).decode program.enums = some input →
          (rom.decode program.enums).Provenance input →
          ((∀ earlier ∈ previous, ¬AllZero earlier assignment) →
            ∀ bindings body, selectArm input arms = some (bindings, body) →
              guard.holds (bindings ++ environment) body) →
          ∀ scope ∈ scopes, (before.activation scope).denote assignment = 1 →
            (∀ earlier ∈ previous, ¬AllZero earlier assignment) ∧ ∃ bindings body,
              selectArm input arms = some (bindings, body) ∧
              ExpressionMeaning program.enums rom sourceCalls (bindings ++ environment) body
                (result.map assignment) := by
    cases arms with
    | nil =>
        cases scopes with
        | nil =>
            obtain ⟨_, rfl⟩ := pure_ok.mp (by simpa only [lowerArms] using compiled)
            exact ⟨.refl _, fun _ _ valid => ⟨valid, by simp⟩⟩
        | cons => simp [lowerArms] at compiled
    | cons arm arms =>
        rcases hArm : arm with ⟨pat, body⟩
        rw [hArm] at compiled length
        cases scopes with
        | nil => simp [lowerArms] at compiled
        | cons scope scopes =>
            simp only [lowerArms] at compiled
            obtain ⟨⟨conditions, bindings⟩, patternState, patternRun, guardBind⟩ := bind_ok.mp compiled
            obtain ⟨stateEq, patternMeaning⟩ := pattern_correct checked tags patternRun
            subst patternState
            obtain ⟨⟨⟩, s₁, guardRun, failuresBind⟩ := bind_ok.mp guardBind
            obtain ⟨⟨⟩, s₂, failuresRun, bodyBind⟩ := bind_ok.mp failuresBind
            obtain ⟨bodyWire, s₃, bodyRun, rest⟩ := bind_ok.mp bodyBind
            have guardRun' : (do for condition in conditions do equation scope condition : Build F Unit)
                before = .ok ((), s₁) := bind_ok.mpr ⟨(), s₁, guardRun, rfl⟩
            have guardExtension := equations_extends guardRun'
            obtain ⟨failuresExtension, failuresMeaning⟩ := compileArmFailures_sound tags failuresRun
            have beforeBody := guardExtension.trans failuresExtension
            obtain ⟨bodyExtension, bodyMeaning⟩ := lower_sound checked tags romValid callSound callProvenance bodyRun
            have headExtension := beforeBody.trans bodyExtension
            have headFacts (assignment : Witness → F)
                (root : (before.activation 0).denote assignment = 1)
                (valid : s₃.Valid rom calls assignment) :
                before.Valid rom calls assignment ∧ ∀ environment,
                  DecodesEnvironment program.enums (localsEnvironment locals assignment) environment →
                  environment.Provenance (rom.decode program.enums) → ∀ input,
                  (scrutinee.map (Circuit.ArithExpr.denote assignment)).decode program.enums = some input →
                  (rom.decode program.enums).Provenance input →
                  ((∀ earlier ∈ previous, ¬AllZero earlier assignment) →
                    ∀ values, pat.bindings input = some values →
                      guard.holds (values ++ environment) body) →
                  (before.activation scope).denote assignment = 1 →
                  (∀ earlier ∈ previous, ¬AllZero earlier assignment) ∧ ∃ values,
                    pat.bindings input = some values ∧
                    ExpressionMeaning program.enums rom sourceCalls (values ++ environment) body
                      (result.map assignment) := by
              obtain ⟨s₂valid, evaluated⟩ := bodyMeaning assignment (beforeBody.active root) valid
              obtain ⟨s₁valid, failed⟩ := failuresMeaning s₂valid
              obtain ⟨beforeValid, equations⟩ := equations_sound guardRun' s₁valid
              refine ⟨beforeValid, fun environment decoded trusted input inputDecoded inputTrusted guarded active => ?_⟩
              have allZero : AllZero conditions assignment := fun condition member => by
                simpa only [active, one_mul] using equations condition member
              have hprev : ∀ earlier ∈ previous, ¬AllZero earlier assignment :=
                failed (guardExtension.active active) input inputDecoded
              refine ⟨hprev, ?_⟩
              rcases patternMeaning assignment input inputDecoded with
                ⟨values, matched, _, bindingsDecoded⟩ | ⟨_, unmatched⟩
              · refine ⟨values, matched, ?_⟩
                have resultMeaning := evaluated (beforeBody.active active) (values ++ environment)
                  (by simpa only [localsEnvironment_append] using bindingsDecoded.append decoded)
                  (by
                    intro binding member
                    rcases List.mem_append.mp member with member | member
                    · exact Pattern.bindings_provenance inputTrusted matched binding member
                    · exact trusted binding member)
                  (guarded hprev values matched)
                simpa only [lower_target bodyRun, WireValue.map_map, Function.comp_def, Scalar.Circuit.ArithExpr.denote] using resultMeaning
              · exact (unmatched allZero).elim
            split at rest
            · rename_i irrefutable
              obtain ⟨_, rfl⟩ := pure_ok.mp rest
              have empty : scopes = [] := by
                have zero : scopes.length = 0 := by simpa [retainArms, irrefutable] using length
                exact List.length_eq_zero_iff.mp zero
              subst scopes
              refine ⟨headExtension, fun assignment root valid => ?_⟩
              obtain ⟨beforeValid, selected⟩ := headFacts assignment root valid
              refine ⟨beforeValid, fun environment decoded trusted input inputDecoded inputTrusted guarded selectedScope member active => ?_⟩
              obtain rfl := List.mem_singleton.mp member
              obtain ⟨failed, values, matched, evaluated⟩ := selected environment decoded trusted input inputDecoded inputTrusted
                (fun hprev values matched => guarded hprev values body (by simp [selectArm, matched])) active
              exact ⟨failed, values, body, by simp [selectArm, matched], evaluated⟩
            · rename_i refutable
              simp only [pure_bind] at rest
              have tailLength : scopes.length = (retainArms program.enums arms).length := by
                simpa [retainArms, refutable] using length
              obtain ⟨tailExtension, tailMeaning⟩ := lowerArms_sound checked tags romValid callSound callProvenance tailLength rest
              refine ⟨headExtension.trans tailExtension, fun assignment root valid => ?_⟩
              obtain ⟨s₃valid, tails⟩ := tailMeaning assignment (headExtension.active root) valid
              obtain ⟨beforeValid, head⟩ := headFacts assignment root s₃valid
              refine ⟨beforeValid, fun environment decoded trusted input inputDecoded inputTrusted guarded selected member active => ?_⟩
              rcases List.mem_cons.mp member with rfl | member
              · obtain ⟨failed, values, matched, evaluated⟩ := head environment decoded trusted input inputDecoded inputTrusted
                  (fun hprev values matched => guarded hprev values body (by simp [selectArm, matched])) active
                exact ⟨failed, values, body, by simp [selectArm, matched], evaluated⟩
              · obtain ⟨failed, values, selectedBody, matched, evaluated⟩ :=
                  tails environment decoded trusted input inputDecoded inputTrusted
                    (fun hprev' values selectedBody selectedTail => by
                      have hprev : ∀ earlier ∈ previous, ¬AllZero earlier assignment :=
                        fun e he => hprev' e (List.mem_append_left _ he)
                      have hcond : ¬AllZero conditions assignment := hprev' conditions (by simp)
                      have hnoMatch : pat.bindings input = none := by
                        rcases patternMeaning assignment input inputDecoded with
                          ⟨_, _, conditionsZero, _⟩ | ⟨noMatch, _⟩
                        · exact (hcond conditionsZero).elim
                        · exact noMatch
                      exact guarded hprev values selectedBody (by simpa [selectArm, hnoMatch] using selectedTail))
                    selected member (headExtension.active active)
                have conditionFailed : ¬AllZero conditions assignment := failed conditions (by simp)
                have noMatch : pat.bindings input = none := by
                  rcases patternMeaning assignment input inputDecoded with
                    ⟨_, _, conditionsZero, _⟩ | ⟨noMatch, _⟩
                  · exact (conditionFailed conditionsZero).elim
                  · exact noMatch
                exact ⟨fun earlier member => failed earlier (List.mem_append_left _ member),
                  values, selectedBody, by simpa [selectArm, noMatch] using matched, evaluated⟩
  termination_by sizeOf arms
  decreasing_by
    all_goals simp only [*, Prod.mk.sizeOf_spec, List.cons.sizeOf_spec]
    all_goals omega
end

end Aiur.Optimized.Compiler
