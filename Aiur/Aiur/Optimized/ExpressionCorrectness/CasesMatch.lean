import Aiur.Optimized.ExpressionCorrectness.Context

namespace Aiur.Optimized.Compiler

open Circuit.Compiler (ExpressionMeaning localsEnvironment localsEnvironment_append)

variable {F : Type} [Field F] [DecidableEq F]

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem lowerArms_sound_of {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    (tags : program.enums.tagsValid F = true)
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F} {rom : WireROM F}
    {guard : CallGuard program.enums (rom.decode program.enums) sourceCalls}
    {function : String} {locals : Locals F} {scrutinee : Symbolic F} {result : WireValue Witness}
    {scopes : List ScopeId} {arms : List (Pattern F × Expr F)} {previous : List (List (Polynomial F))}
    (hArms : ∀ arm ∈ arms, ExprSound program rom calls sourceCalls guard function arm.2)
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
  induction arms generalizing scopes previous before with
  | nil =>
      cases scopes with
      | nil =>
          obtain ⟨_, rfl⟩ := pure_ok.mp (by simpa only [lowerArms] using compiled)
          exact ⟨.refl _, fun _ _ valid => ⟨valid, by simp⟩⟩
      | cons => simp [lowerArms] at compiled
  | cons arm arms ih =>
      rcases arm with ⟨pat, body⟩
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
          obtain ⟨bodyExtension, bodyMeaning⟩ := hArms (pat, body) List.mem_cons_self bodyRun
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
            obtain ⟨tailExtension, tailMeaning⟩ := ih (fun a' h => hArms a' (List.mem_cons_of_mem _ h)) tailLength rest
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

theorem lower_matchValue_sound {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    (tags : program.enums.tagsValid F = true)
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {rom : WireROM F} (romValid : rom.Valid)
    {guard : CallGuard program.enums (rom.decode program.enums) sourceCalls}
    (callProvenance : ∀ name args result, sourceCalls name args result →
      (∀ v ∈ args, (rom.decode program.enums).Provenance v) →
      (rom.decode program.enums).Provenance result)
    {function : String} {locals : Locals F} {scope : ScopeId}
    {scrutinee : Expr F} {arms : List (Pattern F × Expr F)}
    {target : Option (WireValue Witness)} {output : Symbolic F} {before after : State F}
    (hScrutinee : ExprSound program rom calls sourceCalls guard function scrutinee)
    (hArms : ∀ arm ∈ arms, ExprSound program rom calls sourceCalls guard function arm.2)
    (compiled : lower program function locals scope (.matchValue scrutinee arms) target before = .ok (output, after)) :
    before.Extends after ∧ ∀ (assignment : Witness → F),
      (before.activation 0).denote assignment = 1 → after.Valid rom calls assignment →
      before.Valid rom calls assignment ∧ ((before.activation scope).denote assignment = 1 → ∀ environment,
        DecodesEnvironment program.enums (localsEnvironment locals assignment) environment →
        environment.Provenance (rom.decode program.enums) →
        guard.holds environment (.matchValue scrutinee arms) →
        ExpressionMeaning program.enums rom sourceCalls environment (.matchValue scrutinee arms)
          (output.map (Circuit.ArithExpr.denote assignment))) := by
  rw [lower.eq_def] at compiled
  obtain ⟨value, middle, valueRun, finishRun⟩ := bind_ok.mp compiled
  refine lower_finish_sound ?_ finishRun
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
  obtain ⟨inputExtension, inputMeaning⟩ := hScrutinee scrutineeRun
  have beforeChoice := inputExtension.trans (destination_extends destRun)
  have choiceExtension := choice_extends choiceRun
  have beforeArms := beforeChoice.trans choiceExtension
  obtain ⟨armsExtension, armsMeaning⟩ := lowerArms_sound_of checked tags hArms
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

end Aiur.Optimized.Compiler
