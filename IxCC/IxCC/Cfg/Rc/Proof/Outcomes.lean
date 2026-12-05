import IxCC.Cfg.Rc.Proof.Step
import IxCC.Cfg.Proof.Sim
import IxCC.Own.Plain.Proof.Arrays

/-! Concrete abstract-heap operations are successful or stuck, and an array primitive may trap
(an index out of range); the resource branch of the source trace interface is not discharged by
assumption. -/
set_option autoImplicit false
namespace IxCC.Cfg.Rc

theorem action_outcome (ρ : Own.Env) (H : Own.Heap) (a : Action) :
    Own.Plain.evalAction ρ H a = .stuck ∨ ∃ H', Own.Plain.evalAction ρ H a = .ok H' := by
  cases a with
  | inc x n =>
    cases hx : ρ.get? x with
    | none => exact Or.inl (by simp [Own.Plain.evalAction, hx])
    | some v =>
      cases he : Own.Rc.inc H v n with
      | none => exact Or.inl (by simp [Own.Plain.evalAction, hx, he, Sem.Result.ofOption])
      | some H' => exact Or.inr ⟨H', by simp [Own.Plain.evalAction, hx, he, Sem.Result.ofOption]⟩
  | dec x =>
    cases hx : ρ.get? x with
    | none => exact Or.inl (by simp [Own.Plain.evalAction, hx])
    | some v =>
      cases he : Own.Rc.dropAll H [v] with
      | none => exact Or.inl (by simp [Own.Plain.evalAction, hx, he, Sem.Result.ofOption])
      | some H' => exact Or.inr ⟨H', by simp [Own.Plain.evalAction, hx, he, Sem.Result.ofOption]⟩

/-- A right-hand side other than an array primitive returns a value or is stuck. -/
theorem rhs_outcome_scalar (T : Own.Tables) (ρ : Own.Env) (H : Own.Heap) {r : Fir.Rhs}
    (hr : r.isArrPrim = false) :
    Own.Plain.evalRhs T ρ H r = .stuck ∨ ∃ p, Own.Plain.evalRhs T ρ H r = .ok p := by
  have outcomes := Cfg.Proof.evalRhs_cases .rc T ρ H (Own.immRhs r)
  rw [Own.Plain.evalRhs_of_not_arr T ρ H hr]
  cases r <;> simpa only [Own.immRhs] using outcomes

/-- A right-hand side returns a value, is stuck, or traps: an array primitive's index out of
range (`Own.Plain.evalArr`). -/
theorem rhs_outcome (T : Own.Tables) (ρ : Own.Env) (H : Own.Heap) (r : Fir.Rhs) :
    Own.Plain.evalRhs T ρ H r = .stuck ∨ Own.Plain.evalRhs T ρ H r = .trap ∨
      ∃ p, Own.Plain.evalRhs T ρ H r = .ok p := by
  cases hr : r.isArrPrim with
  | false =>
    rcases rhs_outcome_scalar T ρ H hr with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  | true =>
    obtain ⟨op, args, rfl⟩ := Fir.Rhs.isArrPrim_eq_true hr
    rw [Own.Plain.evalRhs_arr]
    cases Own.evalArgs ρ args with
    | none => exact Or.inl rfl
    | some vs =>
      simpa only [Sem.Result.ofOption, Sem.Result.bind_ok] using
        Own.Plain.evalArr_outcome H op vs (Fir.listCtors T.ctors T.known)

theorem resetMask_outcome (ρ : Own.Env) (H : Own.Heap) (x : Fir.Var) (ctor : Fir.CtorInfo)
    (mask : Nat) (uniq : Bool) :
    Own.Plain.evalResetMask ρ H x ctor mask uniq = .stuck ∨
      ∃ p, Own.Plain.evalResetMask ρ H x ctor mask uniq = .ok p := by
  unfold Own.Plain.evalResetMask
  split
  · exact Or.inl rfl
  · cases hx : ρ.get? x with
    | none => exact Or.inl rfl
    | some v =>
      cases v with
      | loc l =>
        simp only
        cases hc : H.cell? l with
        | none => exact Or.inl rfl
        | some cell =>
          cases cell with
          | dead => exact Or.inl rfl
          | live rc st b =>
            split
            · cases hr : Own.Rc.reuseCell H l (Own.Plain.resetShell ctor) with
              | none => exact Or.inl rfl
              | some p =>
                simp only
                cases hd : Own.Rc.dropAll p.2 _ with
                | none => exact Or.inl rfl
                | some H₂ => exact Or.inr ⟨(p.1, H₂), by simp [Sem.Result.ofOption]⟩
            · split
              · exact Or.inl rfl
              · cases hi : Own.Plain.incList H _ with
                | none => exact Or.inl rfl
                | some H₁ =>
                  simp only
                  cases hd : Own.Rc.dropAll H₁ [.loc l] with
                  | none => exact Or.inl rfl
                  | some H₂ => exact Or.inr ⟨(.erased, H₂), by simp [Sem.Result.ofOption]⟩
            · exact Or.inl rfl
      | lit _ | ctor0 _ | erased =>
        simp only
        split
        · exact Or.inl rfl
        · exact Or.inr ⟨(.erased, H), rfl⟩

theorem reuseVal_outcome (ρ : Own.Env) (H : Own.Heap) (sv : Own.RVal) (ctor : Fir.CtorInfo)
    (args : List Fir.Arg) (uniq : Bool) :
    Own.Plain.evalReuseVal ρ H sv ctor args uniq = .stuck ∨
      ∃ p, Own.Plain.evalReuseVal ρ H sv ctor args uniq = .ok p := by
  unfold Own.Plain.evalReuseVal
  cases ha : Own.evalArgs ρ args with
  | none => exact Or.inl rfl
  | some vs =>
    simp only
    split
    · cases sv with
      | loc l =>
        cases hr : Own.Rc.reuseCell H l { ctor, fields := vs } with
        | none => exact Or.inl (by simp [Sem.Result.ofOption, hr])
        | some p => exact Or.inr ⟨p, by simp [Sem.Result.ofOption, hr]⟩
      | erased =>
        cases uniq with
        | true => exact Or.inl rfl
        | false => exact Or.inr ⟨Own.Heap.alloc .rc H { ctor, fields := vs }, rfl⟩
      | lit _ | ctor0 _ => exact Or.inl rfl
    · exact Or.inl rfl

theorem dropVal_outcome (H : Own.Heap) (sv : Own.RVal) :
    Own.Plain.evalDropVal H sv = .stuck ∨ ∃ H', Own.Plain.evalDropVal H sv = .ok H' := by
  unfold Own.Plain.evalDropVal
  cases Own.Rc.dropAll H [sv] with
  | none => exact Or.inl (by simp [Sem.Result.ofOption])
  | some H' => exact Or.inr ⟨H', by simp [Sem.Result.ofOption]⟩

theorem ensureUnique_outcome (ρ : Own.Env) (H : Own.Heap) (src : Fir.Var) :
    Own.Plain.evalEnsureUnique ρ H src = .stuck ∨
      ∃ p, Own.Plain.evalEnsureUnique ρ H src = .ok p := by
  unfold Own.Plain.evalEnsureUnique
  cases hx : ρ.get? src with
  | none => exact Or.inl rfl
  | some v =>
    cases v with
    | loc l =>
      simp only
      cases hc : H.cell? l with
      | none => exact Or.inl rfl
      | some cell =>
        cases cell with
        | dead => exact Or.inl rfl
        | live rc st b =>
          -- a shared or static cell: the clone, by the cases of `incList` and `dropAll`
          cases rc with
          | zero =>
            simp only
            cases hi : Own.Plain.incList H b.fields with
            | none => exact Or.inl rfl
            | some H₁ =>
              simp only
              cases hd : Own.Rc.dropAll (H₁.alloc .rc b).2 [.loc l] with
              | none => exact Or.inl (by simp [Sem.Result.ofOption])
              | some H₂ => exact Or.inr ⟨((H₁.alloc .rc b).1, H₂), by simp [Sem.Result.ofOption]⟩
          | succ n =>
            cases n with
            | zero =>
              cases st with
              | dyn => exact Or.inr ⟨(.loc l, H), rfl⟩
              | static =>
                simp only
                cases hi : Own.Plain.incList H b.fields with
                | none => exact Or.inl rfl
                | some H₁ =>
                  simp only
                  cases hd : Own.Rc.dropAll (H₁.alloc .rc b).2 [.loc l] with
                  | none => exact Or.inl (by simp [Sem.Result.ofOption])
                  | some H₂ => exact Or.inr ⟨((H₁.alloc .rc b).1, H₂), by simp [Sem.Result.ofOption]⟩
            | succ m =>
              simp only
              cases hi : Own.Plain.incList H b.fields with
              | none => exact Or.inl rfl
              | some H₁ =>
                simp only
                cases hd : Own.Rc.dropAll (H₁.alloc .rc b).2 [.loc l] with
                | none => exact Or.inl (by simp [Sem.Result.ofOption])
                | some H₂ => exact Or.inr ⟨((H₁.alloc .rc b).1, H₂), by simp [Sem.Result.ofOption]⟩
    | lit _ | ctor0 _ | erased => exact Or.inr ⟨(_, H), rfl⟩



end IxCC.Cfg.Rc
