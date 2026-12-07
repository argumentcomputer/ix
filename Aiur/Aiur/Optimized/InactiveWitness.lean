import Aiur.Optimized.InactiveBasics

namespace Aiur.Optimized.Compiler

variable {F : Type} [Field F] [DecidableEq F]
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private abbrev LowerInactiveAt (program : Program F) (function : String)
    (rom : WireROM F) (calls : Circuit.CallRelation F) (n : Nat) : Prop :=
  ∀ {locals : Locals F} {scope : ScopeId} {expr : Expr F} {target : Option (WireValue Witness)}
    {output : Symbolic F} {before after : State F},
    sizeOf expr ≤ n →
    lower program function locals scope expr target before = .ok (output, after) →
    ∀ {initial : Witness → F},
    before.toReference.WellFormed → before.Scoped → before.Valid rom calls initial →
    scope < before.scopes.size → Circuit.Compiler.LocalsBounded before.roles.size locals →
    (∀ candidate, target = some candidate →
      Circuit.Compiler.Bounded (F := F) before.roles.size (candidate.map Polynomial.var)) →
    (before.activation scope).denote initial = 0 →
    ∃ assignment, Extension rom calls before after initial assignment ∧
      Circuit.Compiler.Bounded after.roles.size output

private abbrev LowerArgsInactiveAt (program : Program F) (function : String)
    (rom : WireROM F) (calls : Circuit.CallRelation F) (n : Nat) : Prop :=
  ∀ {locals : Locals F} {scope : ScopeId} {args : List (Expr F)} {output : List (Symbolic F)}
    {before after : State F},
    sizeOf args ≤ n →
    lowerArgs program function locals scope args before = .ok (output, after) →
    ∀ {initial : Witness → F},
    before.toReference.WellFormed → before.Scoped → before.Valid rom calls initial →
    scope < before.scopes.size → Circuit.Compiler.LocalsBounded before.roles.size locals →
    (before.activation scope).denote initial = 0 →
    ∃ assignment, Extension rom calls before after initial assignment ∧
      ∀ value ∈ output, Circuit.Compiler.Bounded after.roles.size value

private abbrev LowerArmsInactiveAt (program : Program F) (function : String)
    (rom : WireROM F) (calls : Circuit.CallRelation F) (n : Nat) : Prop :=
  ∀ {locals : Locals F} {scrutinee : Symbolic F} {result : WireValue Witness}
    {branches : List ScopeId} {arms : List (Pattern F × Expr F)}
    {previous : List (List (Polynomial F))} {before after : State F},
    sizeOf arms ≤ n →
    lowerArms program function locals scrutinee result branches arms previous before = .ok ((), after) →
    ∀ {initial : Witness → F},
    before.toReference.WellFormed → before.Scoped → before.Valid rom calls initial →
    (∀ branch ∈ branches, branch < before.scopes.size) →
    Circuit.Compiler.LocalsBounded before.roles.size locals →
    Circuit.Compiler.Bounded before.roles.size scrutinee →
    Circuit.Compiler.Bounded (F := F) before.roles.size (result.map Polynomial.var) →
    (∀ conditions ∈ previous, ∀ condition ∈ conditions, condition.inBounds before.roles.size = true) →
    (∀ branch ∈ branches, (before.activation branch).denote initial = 0) →
    ∃ assignment, Extension rom calls before after initial assignment

private theorem lower_inactive_step {program : Program F} {function : String}
    {rom : WireROM F} {calls : Circuit.CallRelation F} {n : Nat}
    (ih : ∀ m < n, LowerInactiveAt program function rom calls m ∧
      LowerArgsInactiveAt program function rom calls m ∧
      LowerArmsInactiveAt program function rom calls m) :
    LowerInactiveAt program function rom calls n := by
  intro locals scope expr target output before after hsz compiled initial
    layout scopeLayout valid scopeValid localsBound targetBound inactive
  let start : InactiveContext rom calls scope before initial := ⟨layout, scopeLayout, valid, scopeValid, inactive⟩
  rw [lower.eq_def] at compiled
  obtain ⟨value, middle, stepRun, finished⟩ := bind_ok.mp compiled
  clear compiled
  have step : ∃ assignment, Extension rom calls before middle initial assignment ∧
      InactiveContext rom calls scope middle assignment ∧ Circuit.Compiler.Bounded middle.roles.size value := by
    cases expr with
    | literal literal =>
        obtain ⟨rfl, stateEq⟩ := pure_ok.mp stepRun
        subst middle
        exact ⟨initial, start.refl, start, Circuit.Compiler.bounded_field.mpr rfl⟩
    | var name =>
        cases found : locals.find? (·.1 == name) with
        | none => simp only [found] at stepRun; exact nomatch stepRun
        | some binding =>
            rcases binding with ⟨key, wire⟩
            simp only [found] at stepRun
            obtain ⟨rfl, stateEq⟩ := pure_ok.mp stepRun
            subst middle
            exact ⟨initial, start.refl, start, localsBound _ (List.mem_of_find?_eq_some found)⟩
    | tuple items =>
        have hitems : sizeOf items < n := by simp only [Expr.tuple.sizeOf_spec] at hsz; omega
        obtain ⟨values, s₁, argsRun, pureRun⟩ := bind_ok.mp stepRun
        obtain ⟨rfl, stateEq⟩ := pure_ok.mp pureRun
        subst middle
        obtain ⟨a, extension, bounded⟩ := (ih _ hitems).2.1 (Nat.le_refl _) argsRun layout scopeLayout valid scopeValid localsBound inactive
        exact ⟨a, extension, start.afterArgs argsRun extension, Circuit.Compiler.bounded_tuple.mpr bounded⟩
    | construct name ctor args =>
        have hargs : sizeOf args < n := by simp only [Expr.construct.sizeOf_spec] at hsz; omega
        cases found : program.enums.findEnum? name with
        | none => simp only [found] at stepRun; exact nomatch stepRun
        | some definition =>
            simp only [found] at stepRun
            cases atIndex : definition.constructors[definition.constructors.findIdx (·.name == ctor)]? with
            | none => simp only [atIndex] at stepRun; exact nomatch stepRun
            | some constructor =>
                simp only [atIndex] at stepRun
                obtain ⟨values, s₁, argsRun, checkBind⟩ := bind_ok.mp stepRun
                split at checkBind
                · exact nomatch checkBind
                · obtain ⟨⟨⟩, s₂, unchanged, layoutBind⟩ := bind_ok.mp checkBind
                  obtain ⟨_, stateEq⟩ := pure_ok.mp unchanged
                  subst s₂
                  obtain ⟨typeLayout, s₃, layoutRun, widthBind⟩ := bind_ok.mp layoutBind
                  obtain ⟨_, stateEq⟩ := getLayout_eq layoutRun
                  subst s₃
                  split at widthBind
                  · exact nomatch widthBind
                  · obtain ⟨⟨⟩, s₄, unchanged, pureRun⟩ := bind_ok.mp widthBind
                    obtain ⟨_, stateEq⟩ := pure_ok.mp unchanged
                    subst s₄
                    obtain ⟨rfl, stateEq⟩ := pure_ok.mp pureRun
                    subst middle
                    obtain ⟨a, extension, bounded⟩ := (ih _ hargs).2.1 (Nat.le_refl _) argsRun layout scopeLayout valid scopeValid localsBound inactive
                    refine ⟨a, extension, start.afterArgs argsRun extension, ?_⟩
                    unfold Circuit.Compiler.Bounded
                    refine Layout.enumWords_all _ _ _ ?_ ?_
                    · rfl
                    · intro polynomial member
                      simp only [List.mem_append] at member
                      rcases member with member | member
                      · obtain ⟨wire, member, leaf⟩ := List.mem_flatMap.mp member
                        exact bounded wire member polynomial leaf
                      · have same : polynomial = .const 0 := List.eq_of_mem_replicate member
                        subst polynomial
                        rfl
    | project operand index =>
        have hop : sizeOf operand < n := by simp only [Expr.project.sizeOf_spec] at hsz; omega
        obtain ⟨wire, s₁, operandRun, projectBind⟩ := bind_ok.mp stepRun
        cases typeEq : wire.type with
        | field | ptr | enum => simp only [typeEq] at projectBind; exact nomatch projectBind
        | tuple types =>
            simp only [typeEq] at projectBind
            obtain ⟨items, s₂, splitRun, resultRun⟩ := bind_ok.mp projectBind
            obtain ⟨stateEq, _⟩ := splitValues_reference splitRun
            subst s₂
            cases found : items[index]? with
            | none => simp only [found] at resultRun; exact nomatch resultRun
            | some result =>
                simp only [found] at resultRun
                obtain ⟨rfl, stateEq⟩ := pure_ok.mp resultRun
                subst middle
                obtain ⟨a, extension, bounded⟩ := (ih _ hop).1 (Nat.le_refl _) operandRun layout scopeLayout valid scopeValid localsBound
                  (fun _ h => nomatch h) inactive
                exact ⟨a, extension, start.afterLower operandRun extension,
                  splitValues_bounded splitRun bounded result (List.mem_of_getElem? found)⟩
    | letValue pat operand body =>
        have hop : sizeOf operand < n := by simp only [Expr.letValue.sizeOf_spec] at hsz; omega
        have hbody : sizeOf body < n := by simp only [Expr.letValue.sizeOf_spec] at hsz; omega
        obtain ⟨wire, s₁, operandRun, patternBind⟩ := bind_ok.mp stepRun
        obtain ⟨⟨conditions, bindings⟩, s₂, patternRun, equationsBind⟩ := bind_ok.mp patternBind
        obtain ⟨⟨⟩, s₃, equationRun, bodyRun⟩ := bind_ok.mp equationsBind
        have stateEq := pattern_unchanged patternRun
        subst s₂
        have equationRun' : (do for condition in conditions do equation scope condition : Build F Unit)
            s₁ = .ok ((), s₃) := bind_ok.mpr ⟨PUnit.unit, s₃, equationRun, rfl⟩
        obtain ⟨a, e₁, wireBound⟩ := (ih _ hop).1 (Nat.le_refl _) operandRun layout scopeLayout valid scopeValid localsBound (fun _ h => nomatch h) inactive
        have c₁ := start.afterLower operandRun e₁
        obtain ⟨_, conditionsBound, bindingsBound⟩ := pattern_bounded patternRun wireBound
        obtain ⟨e₂, c₂⟩ := c₁.equations equationRun' conditionsBound
        have chain := e₁.trans e₂
        obtain ⟨b, e₃, bodyBound⟩ := (ih _ hbody).1 (Nat.le_refl _) bodyRun c₂.layout c₂.scopeLayout c₂.valid c₂.scopeValid
          (Circuit.Compiler.localsBounded_append.mpr ⟨bindingsBound.mono e₂.increase, localsBound.mono chain.increase⟩)
          (fun candidate equal => (targetBound candidate equal).mono chain.increase) c₂.inactive
        exact ⟨b, chain.trans e₃, c₂.afterLower bodyRun e₃, bodyBound⟩
    | store operand =>
        have hop : sizeOf operand < n := by simp only [Expr.store.sizeOf_spec] at hsz; omega
        obtain ⟨wire, s₁, operandRun, destinationBind⟩ := bind_ok.mp stepRun
        obtain ⟨result, s₂, destinationRun, pointerBind⟩ := bind_ok.mp destinationBind
        cases wordsEq : result.words with
        | nil => simp only [wordsEq] at pointerBind; exact nomatch pointerBind
        | cons address rest =>
            cases rest with
            | cons => simp only [wordsEq] at pointerBind; exact nomatch pointerBind
            | nil =>
                simp only [wordsEq] at pointerBind
                obtain ⟨⟨⟩, s₃, storeRun, pureRun⟩ := bind_ok.mp pointerBind
                obtain ⟨rfl, stateEq⟩ := pure_ok.mp pureRun
                subst middle
                obtain ⟨a, e₁, wireBound⟩ := (ih _ hop).1 (Nat.le_refl _) operandRun layout scopeLayout valid scopeValid localsBound (fun _ h => nomatch h) inactive
                have c₁ := start.afterLower operandRun e₁
                obtain ⟨b, e₂, c₂, resultBound⟩ := c₁.destination destinationRun
                  (fun candidate equal => (targetBound candidate equal).mono e₁.increase)
                have addressBound := resultBound (.var address) (by simp only [WireValue.words_map, wordsEq, List.map_cons, List.mem_cons, true_or])
                obtain ⟨e₃, c₃⟩ := c₂.cell storeRun addressBound (wireBound.mono e₂.increase)
                exact ⟨b, (e₁.trans e₂).trans e₃, c₃, resultBound.mono e₃.increase⟩
    | load operand =>
        have hop : sizeOf operand < n := by simp only [Expr.load.sizeOf_spec] at hsz; omega
        obtain ⟨pointer, s₁, operandRun, pointerBind⟩ := bind_ok.mp stepRun
        rcases pointer with ⟨type, words⟩
        cases type with
        | field | tuple | enum => exact nomatch pointerBind
        | ptr type =>
            cases words with
            | nil => exact nomatch pointerBind
            | cons address rest =>
                cases rest with
                | cons => exact nomatch pointerBind
                | nil =>
                    dsimp only at pointerBind
                    obtain ⟨result, s₂, destinationRun, loadBind⟩ := bind_ok.mp pointerBind
                    obtain ⟨⟨⟩, s₃, loadRun, pureRun⟩ := bind_ok.mp loadBind
                    obtain ⟨rfl, stateEq⟩ := pure_ok.mp pureRun
                    subst middle
                    obtain ⟨a, e₁, pointerBound⟩ := (ih _ hop).1 (Nat.le_refl _) operandRun layout scopeLayout valid scopeValid localsBound (fun _ h => nomatch h) inactive
                    have c₁ := start.afterLower operandRun e₁
                    obtain ⟨b, e₂, c₂, resultBound⟩ := c₁.destination destinationRun
                      (fun candidate equal => (targetBound candidate equal).mono e₁.increase)
                    have addressBound := pointerBound address List.mem_cons_self
                    obtain ⟨e₃, c₃⟩ := c₂.cell loadRun (e₂.bound addressBound) resultBound
                    exact ⟨b, (e₁.trans e₂).trans e₃, c₃, resultBound.mono e₃.increase⟩
    | neg operand =>
        have hop : sizeOf operand < n := by simp only [Expr.neg.sizeOf_spec] at hsz; omega
        obtain ⟨wire, s₁, operandRun, fieldBind⟩ := bind_ok.mp stepRun
        obtain ⟨polynomial, s₂, fieldRun, pureRun⟩ := bind_ok.mp fieldBind
        obtain ⟨shape, stateEq⟩ := asField_eq fieldRun
        subst s₂
        obtain ⟨rfl, stateEq⟩ := pure_ok.mp pureRun
        subst middle
        obtain ⟨a, extension, bounded⟩ := (ih _ hop).1 (Nat.le_refl _) operandRun layout scopeLayout valid scopeValid localsBound (fun _ h => nomatch h) inactive
        have scalarBound : polynomial.inBounds s₁.roles.size = true := by
          simpa only [shape, Circuit.Compiler.bounded_field] using bounded
        exact ⟨a, extension, start.afterLower operandRun extension,
          Circuit.Compiler.bounded_field.mpr (by simp only [Scalar.Circuit.ArithExpr.inBounds, scalarBound, Bool.true_and])⟩
    | hint type key channel =>
        have hkey : sizeOf key < n := by simp only [Expr.hint.sizeOf_spec] at hsz; omega
        obtain ⟨keyWire, s₁, keyRun, pointerCheck⟩ := bind_ok.mp stepRun
        split at pointerCheck
        · exact nomatch pointerCheck
        · obtain ⟨⟨⟩, s₂, unchanged, destinationBind⟩ := bind_ok.mp pointerCheck
          obtain ⟨_, stateEq⟩ := pure_ok.mp unchanged
          subst s₂
          obtain ⟨result, s₃, destinationRun, validationBind⟩ := bind_ok.mp destinationBind
          obtain ⟨⟨⟩, s₄, validationRun, pureRun⟩ := bind_ok.mp validationBind
          obtain ⟨rfl, stateEq⟩ := pure_ok.mp pureRun
          subst middle
          obtain ⟨a, e₁, _⟩ := (ih _ hkey).1 (Nat.le_refl _) keyRun layout scopeLayout valid scopeValid localsBound (fun _ h => nomatch h) inactive
          have c₁ := start.afterLower keyRun e₁
          obtain ⟨b, e₂, c₂, resultBound⟩ := c₁.destination destinationRun
            (fun candidate equal => (targetBound candidate equal).mono e₁.increase)
          obtain ⟨c, e₃, c₃⟩ := c₂.validate validationRun resultBound
          exact ⟨c, (e₁.trans e₂).trans e₃, c₃, resultBound.mono e₃.increase⟩
    | assertEq message left right =>
        have hleft : sizeOf left < n := by simp only [Expr.assertEq.sizeOf_spec] at hsz; omega
        have hright : sizeOf right < n := by simp only [Expr.assertEq.sizeOf_spec] at hsz; omega
        obtain ⟨leftWire, s₁, leftRun, rightBind⟩ := bind_ok.mp stepRun
        obtain ⟨rightWire, s₂, rightRun, pointerCheck⟩ := bind_ok.mp rightBind
        split at pointerCheck
        · exact nomatch pointerCheck
        · obtain ⟨⟨⟩, s₃, unchanged, equalityBind⟩ := bind_ok.mp pointerCheck
          obtain ⟨_, stateEq⟩ := pure_ok.mp unchanged
          subst s₃
          obtain ⟨⟨⟩, s₄, equalityRun, pureRun⟩ := bind_ok.mp equalityBind
          obtain ⟨rfl, stateEq⟩ := pure_ok.mp pureRun
          subst middle
          obtain ⟨a, e₁, leftBound⟩ := (ih _ hleft).1 (Nat.le_refl _) leftRun layout scopeLayout valid scopeValid localsBound (fun _ h => nomatch h) inactive
          have c₁ := start.afterLower leftRun e₁
          obtain ⟨b, e₂, rightBound⟩ := (ih _ hright).1 (Nat.le_refl _) rightRun c₁.layout c₁.scopeLayout c₁.valid c₁.scopeValid
            (localsBound.mono e₁.increase) (fun _ h => nomatch h) c₁.inactive
          have c₂ := c₁.afterLower rightRun e₂
          obtain ⟨e₃, c₃⟩ := c₂.equal equalityRun (leftBound.mono e₂.increase) rightBound
          exact ⟨b, (e₁.trans e₂).trans e₃, c₃, Circuit.Compiler.bounded_tuple.mpr (fun _ h => nomatch h)⟩
    | ptrEq left right =>
        have hleft : sizeOf left < n := by simp only [Expr.ptrEq.sizeOf_spec] at hsz; omega
        have hright : sizeOf right < n := by simp only [Expr.ptrEq.sizeOf_spec] at hsz; omega
        obtain ⟨leftWire, s₁, leftRun, rightBind⟩ := bind_ok.mp stepRun
        rcases leftWire with ⟨lt, lw⟩
        cases lt with
        | field | tuple | enum => exact nomatch rightBind
        | ptr t₁ =>
            cases lw with
            | nil => exact nomatch rightBind
            | cons a₁ lrest =>
                cases lrest with
                | cons => exact nomatch rightBind
                | nil =>
                    dsimp only at rightBind
                    obtain ⟨rightWire, s₂, rightRun, typeCheck⟩ := bind_ok.mp rightBind
                    rcases rightWire with ⟨rt, rw'⟩
                    cases rt with
                    | field | tuple | enum => exact nomatch typeCheck
                    | ptr t₂ =>
                        cases rw' with
                        | nil => exact nomatch typeCheck
                        | cons a₂ rrest =>
                            cases rrest with
                            | cons => exact nomatch typeCheck
                            | nil =>
                                dsimp only at typeCheck
                                split at typeCheck
                                · exact nomatch typeCheck
                                · obtain ⟨⟨⟩, s₂', unchanged, choiceBind⟩ := bind_ok.mp typeCheck
                                  obtain ⟨_, stateEq⟩ := pure_ok.mp unchanged
                                  subst s₂'
                                  obtain ⟨branches, s₃, choiceRun, branchBind⟩ := bind_ok.mp choiceBind
                                  cases branches with
                                  | nil => exact nomatch branchBind
                                  | cons eqBranch brest =>
                                      cases brest with
                                      | nil => exact nomatch branchBind
                                      | cons neqBranch brest₂ =>
                                          cases brest₂ with
                                          | cons => exact nomatch branchBind
                                          | nil =>
                                              dsimp only at branchBind
                                              obtain ⟨⟨⟩, s₄, eqRun, failBind⟩ := bind_ok.mp branchBind
                                              obtain ⟨⟨⟩, s₅, failRun, scopeBind⟩ := bind_ok.mp failBind
                                              obtain ⟨eqScope, s₆, scopeRun, pureRun⟩ := bind_ok.mp scopeBind
                                              obtain ⟨eqScopeFound, stateEq⟩ := getScope_eq scopeRun
                                              subst s₆
                                              obtain ⟨rfl, stateEq⟩ := pure_ok.mp pureRun
                                              subst middle
                                              obtain ⟨a, e₁, leftBound⟩ := (ih _ hleft).1 (Nat.le_refl _) leftRun layout scopeLayout valid scopeValid localsBound (fun _ h => nomatch h) inactive
                                              have c₁ := start.afterLower leftRun e₁
                                              obtain ⟨b, e₂, rightBound⟩ := (ih _ hright).1 (Nat.le_refl _) rightRun c₁.layout c₁.scopeLayout c₁.valid c₁.scopeValid
                                                (localsBound.mono e₁.increase) (fun _ h => nomatch h) c₁.inactive
                                              have c₂ := c₁.afterLower rightRun e₂
                                              obtain ⟨c, e₃, selected⟩ := choice_complete choiceRun c₂.layout c₂.scopeLayout c₂.valid none
                                                c₂.inactive
                                              have c₃ := c₂.advance ⟨choice_extends choiceRun, choice_scoped choiceRun c₂.scopeLayout⟩ e₃
                                              have eqBranchValid : eqBranch < s₃.scopes.size :=
                                                choice_child_bound choiceRun eqBranch List.mem_cons_self
                                              have neqBranchValid : neqBranch < s₃.scopes.size :=
                                                choice_child_bound choiceRun neqBranch (List.mem_cons_of_mem _ List.mem_cons_self)
                                              have hEqInactive : (s₃.activation eqBranch).denote c = 0 := by
                                                simpa [choiceSelected] using selected ⟨0, Nat.zero_lt_succ _⟩
                                              have hNeqInactive : (s₃.activation neqBranch).denote c = 0 := by
                                                simpa [choiceSelected] using selected ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩
                                              have hDiffBound₃ : (Polynomial.sub a₁ a₂).inBounds s₃.roles.size = true := by
                                                simpa only [Scalar.Circuit.ArithExpr.inBounds, Bool.and_eq_true, State.toReference] using
                                                  And.intro ((e₂.trans e₃).bound (leftBound a₁ List.mem_cons_self))
                                                    (e₃.bound (rightBound a₂ List.mem_cons_self))
                                              have e₄ := equation_complete eqRun c₃.layout c₃.valid (by
                                                change ((s₃.activation eqBranch).inBounds s₃.roles.size &&
                                                  (Polynomial.sub a₁ a₂).inBounds s₃.roles.size) = true
                                                rw [Bool.and_eq_true]
                                                exact ⟨c₃.scopeLayout.activation_bound eqBranch, hDiffBound₃⟩)
                                                (by simp only [Scalar.Circuit.ArithExpr.denote, hEqInactive, zero_mul])
                                              have eqStruct := equation_grow eqRun
                                              have eqScoped := equation_scoped eqRun c₃.scopeLayout eqBranchValid
                                              have c₄ := c₃.advance ⟨eqStruct, eqScoped⟩ e₄
                                              obtain ⟨d, e₅⟩ := failure_complete failRun c₄.layout c₄.valid
                                                (c₄.scopeLayout.activation_bound neqBranch)
                                                (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact e₄.bound hDiffBound₃)
                                                (Or.inl (by rw [eqStruct.activation_eq neqBranchValid]; exact hNeqInactive))
                                              have c₅ := c₄.advance (failure_scoped failRun c₄.scopeLayout (eqStruct.scopeValid neqBranchValid)) e₅
                                              have hEqScopeBound : eqScope.activation.inBounds s₅.roles.size = true :=
                                                c₅.scopeLayout.activations eqScope (by simpa using Array.mem_of_getElem? eqScopeFound)
                                              exact ⟨d, (((e₁.trans e₂).trans e₃).trans e₄).trans e₅, c₅,
                                                Circuit.Compiler.bounded_field.mpr hEqScopeBound⟩
    | binary op left right =>
        have hleft : sizeOf left < n := by simp only [Expr.binary.sizeOf_spec] at hsz; omega
        have hright : sizeOf right < n := by simp only [Expr.binary.sizeOf_spec] at hsz; omega
        obtain ⟨leftWire, s₁, leftRun, leftFieldBind⟩ := bind_ok.mp stepRun
        obtain ⟨leftWord, s₂, leftFieldRun, rightBind⟩ := bind_ok.mp leftFieldBind
        obtain ⟨leftShape, stateEq⟩ := asField_eq leftFieldRun
        subst s₂
        obtain ⟨rightWire, s₃, rightRun, rightFieldBind⟩ := bind_ok.mp rightBind
        obtain ⟨rightWord, s₄, rightFieldRun, operatorRun⟩ := bind_ok.mp rightFieldBind
        obtain ⟨rightShape, stateEq⟩ := asField_eq rightFieldRun
        subst s₄
        obtain ⟨a, e₁, leftBound⟩ := (ih _ hleft).1 (Nat.le_refl _) leftRun layout scopeLayout valid scopeValid localsBound (fun _ h => nomatch h) inactive
        have c₁ := start.afterLower leftRun e₁
        obtain ⟨b, e₂, rightBound⟩ := (ih _ hright).1 (Nat.le_refl _) rightRun c₁.layout c₁.scopeLayout c₁.valid c₁.scopeValid
          (localsBound.mono e₁.increase) (fun _ h => nomatch h) c₁.inactive
        have c₂ := c₁.afterLower rightRun e₂
        have leftWordBound : leftWord.inBounds s₃.roles.size = true := by
          simpa only [leftShape, Circuit.Compiler.bounded_field, State.toReference] using leftBound.mono e₂.increase
        have rightWordBound : rightWord.inBounds s₃.roles.size = true := by
          simpa only [rightShape, Circuit.Compiler.bounded_field] using rightBound
        cases op with
        | add | sub | mul =>
            obtain ⟨rfl, stateEq⟩ := pure_ok.mp operatorRun
            subst middle
            refine ⟨b, e₁.trans e₂, c₂, Circuit.Compiler.bounded_field.mpr ?_⟩
            simp only [Scalar.Circuit.ArithExpr.inBounds, Bool.and_eq_true, leftWordBound, rightWordBound, and_self]
        | div =>
            cases folded : rightWord.constantInverse? with
            | some inverse =>
                simp only [folded] at operatorRun
                obtain ⟨rfl, stateEq⟩ := pure_ok.mp operatorRun
                subst middle
                refine ⟨b, e₁.trans e₂, c₂, Circuit.Compiler.bounded_field.mpr ?_⟩
                simpa only [Scalar.Circuit.ArithExpr.inBounds, Bool.and_true] using leftWordBound
            | none =>
                simp only [folded] at operatorRun
                obtain ⟨inverse, s₅, inverseRun, equationBind⟩ := bind_ok.mp operatorRun
                obtain ⟨⟨⟩, s₆, equationRun, pureRun⟩ := bind_ok.mp equationBind
                obtain ⟨rfl, stateEq⟩ := pure_ok.mp pureRun
                subst middle
                obtain ⟨c, e₃, c₃, inverseBound⟩ := c₂.fresh inverseRun
                have inversePolyBound : (Polynomial.var inverse : Polynomial F).inBounds s₅.roles.size = true := by
                  simpa only [Scalar.Circuit.ArithExpr.inBounds, decide_eq_true_eq] using inverseBound
                obtain ⟨e₄, c₄⟩ := c₃.equation equationRun (by
                  simp only [Scalar.Circuit.ArithExpr.inBounds, Bool.and_eq_true, and_true]
                  exact ⟨e₃.bound rightWordBound, inversePolyBound⟩)
                refine ⟨c, ((e₁.trans e₂).trans e₃).trans e₄, c₄, Circuit.Compiler.bounded_field.mpr ?_⟩
                simpa only [Scalar.Circuit.ArithExpr.inBounds, Bool.and_eq_true, State.toReference] using
                  And.intro ((e₃.trans e₄).bound leftWordBound) (e₄.bound inversePolyBound)
    | call name args =>
        have hargs : sizeOf args < n := by simp only [Expr.call.sizeOf_spec] at hsz; omega
        cases found : program.findSignature? name with
        | none => simp only [found] at stepRun; exact nomatch stepRun
        | some callee =>
            simp only [found] at stepRun
            obtain ⟨argValues, s₁, argsRun, checkBind⟩ := bind_ok.mp stepRun
            split at checkBind
            · exact nomatch checkBind
            · obtain ⟨⟨⟩, s₂, unchanged, destinationBind⟩ := bind_ok.mp checkBind
              obtain ⟨_, stateEq⟩ := pure_ok.mp unchanged
              subst s₂
              obtain ⟨result, s₃, destinationRun, callBind⟩ := bind_ok.mp destinationBind
              obtain ⟨⟨⟩, s₆, callRun, pureRun⟩ := bind_ok.mp callBind
              obtain ⟨rfl, stateEq⟩ := pure_ok.mp pureRun
              subst middle
              obtain ⟨a, e₁, argsBound⟩ := (ih _ hargs).2.1 (Nat.le_refl _) argsRun layout scopeLayout valid scopeValid localsBound inactive
              have c₁ := start.afterArgs argsRun e₁
              obtain ⟨b, e₂, c₂, resultBound⟩ := c₁.destination destinationRun
                (fun candidate equal => (targetBound candidate equal).mono e₁.increase)
              obtain ⟨e₃, c₃⟩ := c₂.call callRun
                (fun arg member => (argsBound arg member).mono e₂.increase) resultBound
              exact ⟨b, (e₁.trans e₂).trans e₃, c₃, resultBound.mono e₃.increase⟩
    | matchValue scrutinee arms =>
        have hscrut : sizeOf scrutinee < n := by simp only [Expr.matchValue.sizeOf_spec] at hsz; omega
        have harms : sizeOf arms < n := by simp only [Expr.matchValue.sizeOf_spec] at hsz; omega
        obtain ⟨checked, s₁, checkRun, typeBind⟩ := bind_ok.mp stepRun
        have stateEq := lift_unchanged checkRun
        subst s₁
        obtain ⟨type, s₂, typeRun, scrutineeBind⟩ := bind_ok.mp typeBind
        have stateEq := lift_unchanged typeRun
        subst s₂
        obtain ⟨scrutineeWire, s₃, scrutineeRun, destinationBind⟩ := bind_ok.mp scrutineeBind
        obtain ⟨result, s₄, destinationRun, choiceBind⟩ := bind_ok.mp destinationBind
        obtain ⟨branches, s₆, choiceRun, armsBind⟩ := bind_ok.mp choiceBind
        obtain ⟨⟨⟩, s₇, armsRun, pureRun⟩ := bind_ok.mp armsBind
        obtain ⟨rfl, stateEq⟩ := pure_ok.mp pureRun
        subst middle
        obtain ⟨a, e₁, scrutineeBound⟩ := (ih _ hscrut).1 (Nat.le_refl _) scrutineeRun layout scopeLayout valid scopeValid localsBound (fun _ h => nomatch h) inactive
        have c₁ := start.afterLower scrutineeRun e₁
        obtain ⟨b, e₂, c₂, resultBound⟩ := c₁.destination destinationRun
          (fun candidate equal => (targetBound candidate equal).mono e₁.increase)
        obtain ⟨d, e₄, selected⟩ := choice_complete choiceRun c₂.layout c₂.scopeLayout c₂.valid none c₂.inactive
        have c₄ := c₂.advance ⟨choice_extends choiceRun, choice_scoped choiceRun c₂.scopeLayout⟩ e₄
        have branchesInactive : ∀ branch ∈ branches, (s₆.activation branch).denote d = 0 := by
          intro branch member
          obtain ⟨i, bounded, equal⟩ := List.getElem_of_mem member
          simpa [choiceSelected, equal] using selected ⟨i, bounded⟩
        have chain := (e₁.trans e₂).trans e₄
        obtain ⟨e, e₅⟩ := (ih _ harms).2.2 (Nat.le_refl _) armsRun c₄.layout c₄.scopeLayout c₄.valid
          (choice_child_bound choiceRun) (localsBound.mono chain.increase)
          (scrutineeBound.mono (e₂.trans e₄).increase)
          (resultBound.mono e₄.increase) (fun _ h => nomatch h) branchesInactive
        have c₅ := c₄.advance (lowerArms_scoped armsRun c₄.scopeLayout (choice_child_bound choiceRun)) e₅
        exact ⟨e, chain.trans e₅, c₅, resultBound.mono (e₄.trans e₅).increase⟩
  obtain ⟨a, extension, context, bounded⟩ := step
  cases target with
  | none =>
      obtain ⟨rfl, stateEq⟩ := pure_ok.mp finished
      subst after
      exact ⟨a, extension, bounded⟩
  | some target =>
      obtain ⟨⟨⟩, last, equalRun, pureRun⟩ := bind_ok.mp finished
      obtain ⟨rfl, stateEq⟩ := pure_ok.mp pureRun
      subst after
      obtain ⟨equalExt, _⟩ := context.equal equalRun ((targetBound target rfl).mono extension.increase) bounded
      exact ⟨a, extension.trans equalExt, (targetBound target rfl).mono (extension.trans equalExt).increase⟩

private theorem lowerArgs_inactive_step {program : Program F} {function : String}
    {rom : WireROM F} {calls : Circuit.CallRelation F} {n : Nat}
    (ih : ∀ m < n, LowerInactiveAt program function rom calls m ∧
      LowerArgsInactiveAt program function rom calls m ∧
      LowerArmsInactiveAt program function rom calls m) :
    LowerArgsInactiveAt program function rom calls n := by
  intro locals scope args output before after hsz compiled initial
    layout scopeLayout valid scopeValid localsBound inactive
  cases args with
  | nil =>
      obtain ⟨rfl, stateEq⟩ := pure_ok.mp (by simpa only [lowerArgs] using compiled)
      subst after
      exact ⟨initial, .refl layout ((before.valid_iff_reference rom calls initial).mp valid), fun _ h => nomatch h⟩
  | cons arg rest =>
      have harg : sizeOf arg < n := by simp only [List.cons.sizeOf_spec] at hsz; omega
      have hrest : sizeOf rest < n := by simp only [List.cons.sizeOf_spec] at hsz; omega
      simp only [lowerArgs] at compiled
      obtain ⟨head, s₁, headRun, tailBind⟩ := bind_ok.mp compiled
      obtain ⟨tail, s₂, tailRun, pureRun⟩ := bind_ok.mp tailBind
      obtain ⟨rfl, stateEq⟩ := pure_ok.mp pureRun
      subst after
      obtain ⟨a, e₁, headBound⟩ := (ih _ harg).1 (Nat.le_refl _) headRun layout scopeLayout valid scopeValid localsBound (fun _ h => nomatch h) inactive
      have start : InactiveContext rom calls scope before initial := ⟨layout, scopeLayout, valid, scopeValid, inactive⟩
      have context := start.afterLower headRun e₁
      obtain ⟨b, e₂, tailBound⟩ := (ih _ hrest).2.1 (Nat.le_refl _) tailRun context.layout context.scopeLayout context.valid
        context.scopeValid (localsBound.mono e₁.increase) context.inactive
      refine ⟨b, e₁.trans e₂, ?_⟩
      intro value member
      rcases List.mem_cons.mp member with rfl | member
      · exact headBound.mono e₂.increase
      · exact tailBound value member

private theorem lowerArms_inactive_step {program : Program F} {function : String}
    {rom : WireROM F} {calls : Circuit.CallRelation F} {n : Nat}
    (ih : ∀ m < n, LowerInactiveAt program function rom calls m ∧
      LowerArgsInactiveAt program function rom calls m ∧
      LowerArmsInactiveAt program function rom calls m) :
    LowerArmsInactiveAt program function rom calls n := by
  intro locals scrutinee result branches arms previous before after hsz compiled initial
    layout scopeLayout valid branchesValid localsBound scrutineeBound resultBound previousBound inactive
  cases branches with
  | nil =>
      cases arms with
      | nil =>
          obtain ⟨_, stateEq⟩ := pure_ok.mp (by simpa only [lowerArms] using compiled)
          subst after
          exact ⟨initial, .refl layout ((before.valid_iff_reference rom calls initial).mp valid)⟩
      | cons => simp only [lowerArms] at compiled; exact nomatch compiled
  | cons branch branches =>
      cases arms with
      | nil => simp only [lowerArms] at compiled; exact nomatch compiled
      | cons arm rest =>
          rcases arm with ⟨pat, body⟩
          have hbody : sizeOf body < n := by simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec] at hsz; omega
          have hrest : sizeOf rest < n := by simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec] at hsz; omega
          simp only [lowerArms] at compiled
          obtain ⟨⟨conditions, bindings⟩, s₁, patternRun, equationsBind⟩ := bind_ok.mp compiled
          have stateEq := pattern_unchanged patternRun
          subst s₁
          obtain ⟨⟨⟩, s₂, equationsRun, failuresBind⟩ := bind_ok.mp equationsBind
          obtain ⟨⟨⟩, s₃, failuresRun, bodyBind⟩ := bind_ok.mp failuresBind
          obtain ⟨value, s₄, bodyRun, tailRun⟩ := bind_ok.mp bodyBind
          let start : InactiveContext rom calls branch before initial :=
            ⟨layout, scopeLayout, valid, branchesValid branch List.mem_cons_self, inactive branch List.mem_cons_self⟩
          obtain ⟨_, conditionsBound, bindingsBound⟩ := pattern_bounded patternRun scrutineeBound
          have equationsRun' : (do for condition in conditions do equation branch condition : Build F Unit)
              before = .ok ((), s₂) := bind_ok.mpr ⟨PUnit.unit, s₂, equationsRun, rfl⟩
          obtain ⟨e₁, c₁⟩ := start.equations equationsRun' conditionsBound
          obtain ⟨a, e₂, c₂⟩ := c₁.failures failuresRun
            (fun conditions member condition inside => e₁.bound (previousBound conditions member condition inside))
          have chain := e₁.trans e₂
          obtain ⟨b, e₃, _⟩ := (ih _ hbody).1 (Nat.le_refl _) bodyRun c₂.layout c₂.scopeLayout c₂.valid c₂.scopeValid
            (Circuit.Compiler.localsBounded_append.mpr
              ⟨bindingsBound.mono chain.increase, localsBound.mono chain.increase⟩)
            (fun candidate equal => by cases equal; exact resultBound.mono chain.increase) c₂.inactive
          have c₃ := c₂.afterLower bodyRun e₃
          have full := chain.trans e₃
          split at tailRun
          · obtain ⟨_, stateEq⟩ := pure_ok.mp tailRun
            subst after
            exact ⟨b, full⟩
          · have failureStructure := forIn_scoped failuresRun c₁.scopeLayout c₁.scopeValid
              (fun _ _ {_ _} run stateShape bound => failure_scoped run stateShape bound)
            have structurePreserved := ((equations_grow equationsRun').trans failureStructure.1).trans
              (lower_scoped bodyRun c₂.scopeLayout c₂.scopeValid).1
            obtain ⟨c, tailExt⟩ := (ih _ hrest).2.2 (Nat.le_refl _) tailRun c₃.layout c₃.scopeLayout c₃.valid
              (fun child member => structurePreserved.scopeValid (branchesValid child (List.mem_cons_of_mem _ member)))
              (localsBound.mono full.increase) (scrutineeBound.mono full.increase) (resultBound.mono full.increase)
              (by
                intro earlier member condition inside
                rcases List.mem_append.mp member with old | last
                · exact full.bound (previousBound earlier old condition inside)
                · obtain rfl := List.mem_singleton.mp last
                  exact full.bound (conditionsBound condition inside))
              (by
                intro child member
                rw [Extension.activation full structurePreserved scopeLayout (branchesValid child (List.mem_cons_of_mem _ member))]
                exact inactive child (List.mem_cons_of_mem _ member))
            exact ⟨c, full.trans tailExt⟩

private theorem inactive_induction (program : Program F) (function : String)
    (rom : WireROM F) (calls : Circuit.CallRelation F) (n : Nat) :
    LowerInactiveAt program function rom calls n ∧
    LowerArgsInactiveAt program function rom calls n ∧
    LowerArmsInactiveAt program function rom calls n :=
  Nat.strongRecOn (motive := fun n =>
    LowerInactiveAt program function rom calls n ∧
    LowerArgsInactiveAt program function rom calls n ∧
    LowerArmsInactiveAt program function rom calls n) n fun _ ih =>
      ⟨lower_inactive_step ih, lowerArgs_inactive_step ih, lowerArms_inactive_step ih⟩

/-- Every disabled expression admits all fresh witnesses, including the
unconditional Boolean/coverage equations introduced by nested choices. -/
theorem lower_inactive {program : Program F} {function : String} {locals : Locals F}
    {scope : ScopeId} {expr : Expr F} {target : Option (WireValue Witness)} {output : Symbolic F}
    {before after : State F}
    (compiled : lower program function locals scope expr target before = .ok (output, after))
    {rom : WireROM F} {calls : Circuit.CallRelation F} {initial : Witness → F}
    (layout : before.toReference.WellFormed) (scopeLayout : before.Scoped)
    (valid : before.Valid rom calls initial) (scopeValid : scope < before.scopes.size)
    (localsBound : Circuit.Compiler.LocalsBounded before.roles.size locals)
    (targetBound : ∀ candidate, target = some candidate →
      Circuit.Compiler.Bounded (F := F) before.roles.size (candidate.map Polynomial.var))
    (inactive : (before.activation scope).denote initial = 0) :
    ∃ assignment, Extension rom calls before after initial assignment ∧
      Circuit.Compiler.Bounded after.roles.size output :=
  (inactive_induction program function rom calls (sizeOf expr)).1 (Nat.le_refl _)
    compiled layout scopeLayout valid scopeValid localsBound targetBound inactive

theorem lowerArgs_inactive {program : Program F} {function : String} {locals : Locals F}
    {scope : ScopeId} {args : List (Expr F)} {output : List (Symbolic F)} {before after : State F}
    (compiled : lowerArgs program function locals scope args before = .ok (output, after))
    {rom : WireROM F} {calls : Circuit.CallRelation F} {initial : Witness → F}
    (layout : before.toReference.WellFormed) (scopeLayout : before.Scoped)
    (valid : before.Valid rom calls initial) (scopeValid : scope < before.scopes.size)
    (localsBound : Circuit.Compiler.LocalsBounded before.roles.size locals)
    (inactive : (before.activation scope).denote initial = 0) :
    ∃ assignment, Extension rom calls before after initial assignment ∧
      ∀ value ∈ output, Circuit.Compiler.Bounded after.roles.size value :=
  (inactive_induction program function rom calls (sizeOf args)).2.1 (Nat.le_refl _)
    compiled layout scopeLayout valid scopeValid localsBound inactive

theorem lowerArms_inactive {program : Program F} {function : String} {locals : Locals F}
    {scrutinee : Symbolic F} {result : WireValue Witness} {branches : List ScopeId}
    {arms : List (Pattern F × Expr F)} {previous : List (List (Polynomial F))} {before after : State F}
    (compiled : lowerArms program function locals scrutinee result branches arms previous before = .ok ((), after))
    {rom : WireROM F} {calls : Circuit.CallRelation F} {initial : Witness → F}
    (layout : before.toReference.WellFormed) (scopeLayout : before.Scoped)
    (valid : before.Valid rom calls initial) (branchesValid : ∀ branch ∈ branches, branch < before.scopes.size)
    (localsBound : Circuit.Compiler.LocalsBounded before.roles.size locals)
    (scrutineeBound : Circuit.Compiler.Bounded before.roles.size scrutinee)
    (resultBound : Circuit.Compiler.Bounded (F := F) before.roles.size (result.map Polynomial.var))
    (previousBound : ∀ conditions ∈ previous, ∀ condition ∈ conditions, condition.inBounds before.roles.size = true)
    (inactive : ∀ branch ∈ branches, (before.activation branch).denote initial = 0) :
    ∃ assignment, Extension rom calls before after initial assignment :=
  (inactive_induction program function rom calls (sizeOf arms)).2.2 (Nat.le_refl _)
    compiled layout scopeLayout valid branchesValid localsBound scrutineeBound resultBound previousBound inactive

end Aiur.Optimized.Compiler
