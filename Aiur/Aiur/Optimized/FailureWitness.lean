import Aiur.Optimized.ScopedInvariant

namespace Aiur.Optimized.Compiler

variable {F : Type} [Field F] [DecidableEq F]
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

theorem failures_complete {scope : ScopeId} {previous : List (List (Polynomial F))} {before after : State F}
    (compiled : (do for earlier in previous do failure scope earlier : Build F Unit)
      before = .ok ((), after))
    {rom : WireROM F} {calls : Circuit.CallRelation F} {initial : Witness → F}
    (layout : before.toReference.WellFormed) (scopeLayout : before.Scoped)
    (valid : before.Valid rom calls initial) (scopeValid : scope < before.scopes.size)
    (bounded : ∀ earlier ∈ previous, ∀ condition ∈ earlier, condition.inBounds before.roles.size = true)
    (failed : (before.activation scope).denote initial = 0 ∨
      ∀ earlier ∈ previous, ¬AllZero earlier initial) :
    ∃ assignment, Extension rom calls before after initial assignment := by
  induction previous generalizing before initial with
  | nil =>
      have same : before = after := by
        simpa [List.forIn_nil, pure, StateT.pure, StateT.bind, bind, Except.bind, Except.pure] using compiled
      subst after
      exact ⟨initial, .refl layout ((before.valid_iff_reference rom calls initial).mp valid)⟩
  | cons earlier previous ih =>
      simp only [List.forIn_cons, bind_assoc, pure_bind] at compiled
      obtain ⟨⟨⟩, middle, headRun, tailRun⟩ := bind_ok.mp compiled
      obtain ⟨a, headExt⟩ := failure_complete headRun layout valid (scopeLayout.activation_bound scope)
        (bounded earlier (by simp)) (failed.imp_right (fun failures => failures earlier (by simp)))
      obtain ⟨headStructure, headScoped⟩ := failure_scoped headRun scopeLayout scopeValid
      obtain ⟨b, tailExt⟩ := ih tailRun headExt.layout headScoped headExt.validAssignment
        (headStructure.scopeValid scopeValid)
        (fun earlier member p leaf => headExt.bound (bounded earlier (by simp [member]) p leaf)) (by
          rw [headExt.activation headStructure scopeLayout scopeValid]
          rcases failed with inactive | failures
          · exact Or.inl inactive
          · right
            intro earlier member zero
            apply failures earlier (by simp [member])
            intro p leaf
            rw [← headExt.polynomial (bounded earlier (by simp [member]) p leaf)]
            exact zero p leaf)
      exact ⟨b, headExt.trans tailExt⟩

theorem compileFailures_complete {scope : ScopeId} {previous : List (List (Polynomial F))}
    {before after : State F} (compiled : compileFailures scope previous before = .ok ((), after))
    {rom : WireROM F} {calls : Circuit.CallRelation F} {initial : Witness → F}
    (layout : before.toReference.WellFormed) (scopeLayout : before.Scoped)
    (valid : before.Valid rom calls initial) (scopeValid : scope < before.scopes.size)
    (bounded : ∀ earlier ∈ previous, ∀ condition ∈ earlier, condition.inBounds before.roles.size = true)
    (failed : (before.activation scope).denote initial = 0 ∨
      ∀ earlier ∈ previous, ¬AllZero earlier initial) :
    ∃ assignment, Extension rom calls before after initial assignment := by
  have prove : ∀ n (previous : List (List (Polynomial F))), previous.length ≤ n →
      ∀ {before after : State F} {initial : Witness → F},
      compileFailures scope previous before = .ok ((), after) →
      before.toReference.WellFormed → before.Scoped → before.Valid rom calls initial →
      scope < before.scopes.size →
      (∀ earlier ∈ previous, ∀ condition ∈ earlier, condition.inBounds before.roles.size = true) →
      ((before.activation scope).denote initial = 0 ∨ ∀ earlier ∈ previous, ¬AllZero earlier initial) →
      ∃ assignment, Extension rom calls before after initial assignment := by
    intro n
    induction n with
    | zero =>
        intro previous hlen before after initial hcomp hlay _ hval _ _ _
        cases previous with
        | nil =>
            obtain ⟨_, rfl⟩ := pure_ok.mp (by simpa only [compileFailures] using hcomp)
            exact ⟨initial, .refl hlay ((before.valid_iff_reference rom calls initial).mp hval)⟩
        | cons => simp at hlen
    | succ n ih =>
        intro previous hlen before after initial hcomp hlay hsc hval hsv hbound hfail
        have hstep (earlier : List (Polynomial F)) (rest : List (List (Polynomial F)))
            (hrestLen : rest.length ≤ n)
            (hrun : (do failure scope earlier; compileFailures scope rest) before = .ok ((), after))
            (hheadBound : ∀ c ∈ earlier, c.inBounds before.roles.size = true)
            (hrestBound : ∀ cs ∈ rest, ∀ c ∈ cs, c.inBounds before.roles.size = true)
            (hheadFail : (before.activation scope).denote initial = 0 ∨ ¬AllZero earlier initial)
            (hrestFail : (before.activation scope).denote initial = 0 ∨ ∀ cs ∈ rest, ¬AllZero cs initial) :
            ∃ assignment, Extension rom calls before after initial assignment := by
          obtain ⟨⟨⟩, middle, headRun, tailRun⟩ := bind_ok.mp hrun
          obtain ⟨a, headExt⟩ := failure_complete headRun hlay hval (hsc.activation_bound scope)
            hheadBound hheadFail
          obtain ⟨headStructure, headScoped⟩ := failure_scoped headRun hsc hsv
          obtain ⟨b, tailExt⟩ := ih rest hrestLen tailRun headExt.layout headScoped
            headExt.validAssignment (headStructure.scopeValid hsv)
            (fun cs hcs c hc => headExt.bound (hrestBound cs hcs c hc)) (by
              rw [headExt.activation headStructure hsc hsv]
              rcases hrestFail with inactive | failures
              · exact Or.inl inactive
              · right
                intro cs hcs zero
                apply failures cs hcs
                intro c hc
                rw [← headExt.polynomial (hrestBound cs hcs c hc)]
                exact zero c hc)
          exact ⟨b, headExt.trans tailExt⟩
        cases previous with
        | nil =>
            obtain ⟨_, rfl⟩ := pure_ok.mp (by simpa only [compileFailures] using hcomp)
            exact ⟨initial, .refl hlay ((before.valid_iff_reference rom calls initial).mp hval)⟩
        | cons earlier rest =>
            cases earlier with
            | nil =>
                exact hstep [] rest (by simp at hlen; omega)
                  (by simpa only [compileFailures] using hcomp)
                  (hbound [] (by simp)) (fun cs hcs => hbound cs (by simp [hcs]))
                  (hfail.imp_right fun f => f [] (by simp))
                  (hfail.imp_right fun f cs hcs => f cs (by simp [hcs]))
            | cons d₁ ds₁ =>
                cases ds₁ with
                | cons d1b ds1b =>
                    rw [compileFailures.eq_def] at hcomp
                    exact hstep (d₁ :: d1b :: ds1b) rest (by simp at hlen; omega) hcomp
                      (hbound _ (by simp)) (fun cs hcs => hbound cs (by simp [hcs]))
                      (hfail.imp_right fun f => f _ (by simp))
                      (hfail.imp_right fun f cs hcs => f cs (by simp [hcs]))
                | nil =>
                    cases rest with
                    | nil =>
                        rw [compileFailures.eq_def] at hcomp
                        exact hstep [d₁] [] (by simp) hcomp
                          (hbound [d₁] (by simp)) (by simp)
                          (hfail.imp_right fun f => f [d₁] (by simp))
                          (Or.inr (by simp))
                    | cons r₁ rs =>
                        cases r₁ with
                        | nil =>
                            rw [compileFailures.eq_def] at hcomp
                            exact hstep [d₁] ([] :: rs) (by simp at hlen; omega) hcomp
                              (hbound [d₁] (by simp)) (fun cs hcs => hbound cs (by simp [hcs]))
                              (hfail.imp_right fun f => f [d₁] (by simp))
                              (hfail.imp_right fun f cs hcs => f cs (by simp [hcs]))
                        | cons d₂ ds₂ =>
                            cases ds₂ with
                            | cons d2b ds2b =>
                                rw [compileFailures.eq_def] at hcomp
                                exact hstep [d₁] ((d₂ :: d2b :: ds2b) :: rs) (by simp at hlen; omega) hcomp
                                  (hbound [d₁] (by simp)) (fun cs hcs => hbound cs (by simp [hcs]))
                                  (hfail.imp_right fun f => f [d₁] (by simp))
                                  (hfail.imp_right fun f cs hcs => f cs (by simp [hcs]))
                            | nil =>
                                rw [compileFailures.eq_def] at hcomp
                                dsimp only at hcomp
                                split at hcomp
                                · obtain ⟨⟨⟩, middle, headRun, tailRun⟩ := bind_ok.mp hcomp
                                  have hmulBound : ∀ c ∈ [Polynomial.mul d₁ d₂], c.inBounds before.roles.size = true := by
                                    intro c hc
                                    rw [List.mem_singleton] at hc; subst hc
                                    simp only [Circuit.ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, Bool.and_eq_true]
                                    exact ⟨hbound [d₁] (by simp) d₁ (by simp), hbound [d₂] (by simp) d₂ (by simp)⟩
                                  have hmulFail : (before.activation scope).denote initial = 0 ∨
                                      ¬AllZero [Polynomial.mul d₁ d₂] initial := by
                                    rcases hfail with inactive | failures
                                    · exact Or.inl inactive
                                    · right
                                      intro hzero
                                      have h1 : d₁.denote initial ≠ 0 := by
                                        intro h0
                                        apply failures [d₁] (by simp)
                                        intro p hp; rw [List.mem_singleton] at hp; subst hp; exact h0
                                      have h2 : d₂.denote initial ≠ 0 := by
                                        intro h0
                                        apply failures [d₂] (by simp)
                                        intro p hp; rw [List.mem_singleton] at hp; subst hp; exact h0
                                      have hp := hzero (.mul d₁ d₂) List.mem_cons_self
                                      exact mul_ne_zero h1 h2 hp
                                  obtain ⟨a, headExt⟩ := failure_complete headRun hlay hval (hsc.activation_bound scope)
                                    hmulBound hmulFail
                                  obtain ⟨headStructure, headScoped⟩ := failure_scoped headRun hsc hsv
                                  obtain ⟨b, tailExt⟩ := ih rs (by simp at hlen; omega) tailRun
                                    headExt.layout headScoped headExt.validAssignment (headStructure.scopeValid hsv)
                                    (fun cs hcs c hc => headExt.bound (hbound cs (by simp [hcs]) c hc)) (by
                                      rw [headExt.activation headStructure hsc hsv]
                                      rcases hfail with inactive | failures
                                      · exact Or.inl inactive
                                      · right
                                        intro cs hcs zero
                                        apply failures cs (by simp [hcs])
                                        intro c hc
                                        rw [← headExt.polynomial (hbound cs (by simp [hcs]) c hc)]
                                        exact zero c hc)
                                  exact ⟨b, headExt.trans tailExt⟩
                                · exact hstep [d₁] ([d₂] :: rs) (by simp at hlen ⊢; omega) hcomp
                                    (hbound [d₁] (by simp)) (fun cs hcs => hbound cs (by simp [hcs]))
                                    (hfail.imp_right fun f => f [d₁] (by simp))
                                    (hfail.imp_right fun f cs hcs => f cs (by simp [hcs]))
  exact prove previous.length previous le_rfl compiled layout scopeLayout valid scopeValid bounded failed

theorem compileArmFailures_complete {decls : Declarations} (tags : decls.tagsValid F = true)
    {scrutinee : Symbolic F} {scope : ScopeId} {previous : List (List (Polynomial F))}
    {before after : State F}
    (compiled : compileArmFailures decls scrutinee scope previous before = .ok ((), after))
    {rom : WireROM F} {calls : Circuit.CallRelation F} {initial : Witness → F}
    (layout : before.toReference.WellFormed) (scopeLayout : before.Scoped)
    (valid : before.Valid rom calls initial) (scopeValid : scope < before.scopes.size)
    (scrutineeBound : Circuit.Compiler.Bounded before.roles.size scrutinee)
    (bounded : ∀ earlier ∈ previous, ∀ condition ∈ earlier, condition.inBounds before.roles.size = true)
    {input : Value F}
    (decoded : (scrutinee.map (Circuit.ArithExpr.denote initial)).decode decls = some input)
    (failed : (before.activation scope).denote initial = 0 ∨
      ∀ earlier ∈ previous, ¬AllZero earlier initial) :
    ∃ assignment, Extension rom calls before after initial assignment := by
  unfold compileArmFailures at compiled
  cases hcomp : enumComplement? decls scrutinee previous with
  | none =>
      simp only [hcomp] at compiled
      exact compileFailures_complete compiled layout scopeLayout valid scopeValid bounded failed
  | some poly =>
      simp only [hcomp] at compiled
      have hpolyBound : poly.inBounds before.roles.size = true :=
        enumComplement_inBounds hcomp scrutineeBound
      have hzero : (before.activation scope).denote initial * poly.denote initial = 0 := by
        rcases failed with inactive | failures
        · simp [inactive]
        · rw [(enumComplement_iff tags hcomp decoded).mpr failures, mul_zero]
      have ext := equation_complete compiled layout valid (by
        simp only [Scalar.Circuit.ArithExpr.inBounds, Bool.and_eq_true]
        exact ⟨scopeLayout.activation_bound scope, hpolyBound⟩) hzero
      exact ⟨initial, ext⟩

end Aiur.Optimized.Compiler
