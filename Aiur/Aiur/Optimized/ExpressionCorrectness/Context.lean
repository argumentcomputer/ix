import Aiur.Optimized.ValidationCorrectness
import Aiur.Optimized.CompileFacts
import Aiur.Circuit.ExpressionCorrectness.Context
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

/-- Induction hypothesis consumed by the modular `lower_sound` case lemmas. -/
def ExprSound (program : Program F) (rom : WireROM F)
    (calls : Circuit.CallRelation F) (sourceCalls : Aiur.CallRelation F)
    (guard : CallGuard program.enums (rom.decode program.enums) sourceCalls)
    (function : String) (expr : Expr F) : Prop :=
  ∀ {locals : Locals F} {scope : ScopeId} {target : Option (WireValue Witness)}
    {output : Symbolic F} {before after : State F},
    lower program function locals scope expr target before = .ok (output, after) →
    before.Extends after ∧ ∀ (assignment : Witness → F),
      (before.activation 0).denote assignment = 1 → after.Valid rom calls assignment →
      before.Valid rom calls assignment ∧ ((before.activation scope).denote assignment = 1 → ∀ environment,
        DecodesEnvironment program.enums (localsEnvironment locals assignment) environment →
        environment.Provenance (rom.decode program.enums) →
        guard.holds environment expr →
        ExpressionMeaning program.enums rom sourceCalls environment expr
          (output.map (Circuit.ArithExpr.denote assignment)))

theorem lower_finish_sound {program : Program F} {calls : Circuit.CallRelation F}
    {sourceCalls : Aiur.CallRelation F} {rom : WireROM F}
    {guard : CallGuard program.enums (rom.decode program.enums) sourceCalls}
    {locals : Locals F} {scope : ScopeId} {expr : Expr F}
    {target : Option (WireValue Witness)} {value output : Symbolic F} {before middle after : State F}
    (body : before.Extends middle ∧ ∀ (assignment : Witness → F),
      (before.activation 0).denote assignment = 1 → middle.Valid rom calls assignment →
      before.Valid rom calls assignment ∧ ((before.activation scope).denote assignment = 1 → ∀ environment,
        DecodesEnvironment program.enums (localsEnvironment locals assignment) environment →
        environment.Provenance (rom.decode program.enums) →
        guard.holds environment expr →
        ExpressionMeaning program.enums rom sourceCalls environment expr
          (value.map (Circuit.ArithExpr.denote assignment))))
    (finishRun : (do
      if let some result := target then
        equalValue scope (result.map Polynomial.var) value
        return result.map Polynomial.var
      return value : Build F (Symbolic F)) middle = .ok (output, after)) :
    before.Extends after ∧ ∀ (assignment : Witness → F),
      (before.activation 0).denote assignment = 1 → after.Valid rom calls assignment →
      before.Valid rom calls assignment ∧ ((before.activation scope).denote assignment = 1 → ∀ environment,
        DecodesEnvironment program.enums (localsEnvironment locals assignment) environment →
        environment.Provenance (rom.decode program.enums) →
        guard.holds environment expr →
        ExpressionMeaning program.enums rom sourceCalls environment expr
          (output.map (Circuit.ArithExpr.denote assignment))) := by
  obtain ⟨finishExtension, finishMeaning⟩ := finish_sound finishRun
  refine ⟨body.1.trans finishExtension, fun assignment root valid => ?_⟩
  obtain ⟨middleValid, equal⟩ := finishMeaning valid
  obtain ⟨beforeValid, evaluated⟩ := body.2 assignment root middleValid
  refine ⟨beforeValid, fun active environment decoded trusted guarded => ?_⟩
  rw [equal (body.1.active active)]
  exact evaluated active environment decoded trusted guarded

theorem lowerArgs_sound_of {program : Program F} {calls : Circuit.CallRelation F}
    {sourceCalls : Aiur.CallRelation F} {rom : WireROM F}
    {guard : CallGuard program.enums (rom.decode program.enums) sourceCalls}
    {function : String} {locals : Locals F} {scope : ScopeId} {args : List (Expr F)}
    {outputs : List (Symbolic F)} {before after : State F}
    (hArgs : ∀ arg ∈ args, ExprSound program rom calls sourceCalls guard function arg)
    (compiled : lowerArgs program function locals scope args before = .ok (outputs, after)) :
    before.Extends after ∧ ∀ (assignment : Witness → F),
      (before.activation 0).denote assignment = 1 → after.Valid rom calls assignment →
      before.Valid rom calls assignment ∧ ((before.activation scope).denote assignment = 1 → ∀ environment,
        DecodesEnvironment program.enums (localsEnvironment locals assignment) environment →
        environment.Provenance (rom.decode program.enums) →
        (∀ arg ∈ args, guard.holds environment arg) → ∃ values,
        DecodesValues program.enums (outputs.map (WireValue.map (Circuit.ArithExpr.denote assignment))) values ∧
        ROMEvalArgsWith program.enums (rom.decode program.enums) sourceCalls environment args values) := by
  induction args generalizing outputs before with
  | nil =>
      obtain ⟨rfl, rfl⟩ := pure_ok.mp (by simpa only [lowerArgs] using compiled)
      exact ⟨.refl _, fun _ _ valid => ⟨valid, fun _ _ _ _ _ => ⟨[], .nil, .nil⟩⟩⟩
  | cons arg args ih =>
      simp only [lowerArgs] at compiled
      obtain ⟨head, middle, headRun, rest⟩ := bind_ok.mp compiled
      obtain ⟨tail, last, tailRun, finished⟩ := bind_ok.mp rest
      obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
      obtain ⟨headExtension, headMeaning⟩ := hArgs arg List.mem_cons_self headRun
      obtain ⟨tailExtension, tailMeaning⟩ := ih (fun a' h => hArgs a' (List.mem_cons_of_mem _ h)) tailRun
      refine ⟨headExtension.trans tailExtension, fun assignment root valid => ?_⟩
      obtain ⟨middleValid, tailEval⟩ := tailMeaning assignment (headExtension.active root) valid
      obtain ⟨previous, headEval⟩ := headMeaning assignment root middleValid
      refine ⟨previous, fun active environment decoded trusted guarded => ?_⟩
      obtain ⟨head, headDecode, headEval⟩ := headEval active environment decoded trusted
        (guarded arg List.mem_cons_self)
      obtain ⟨tail, tailDecode, tailEval⟩ := tailEval (headExtension.active active) environment decoded trusted
        (fun other member => guarded other (List.mem_cons_of_mem _ member))
      exact ⟨head :: tail, .cons headDecode tailDecode, .cons headEval tailEval⟩

end Aiur.Optimized.Compiler
