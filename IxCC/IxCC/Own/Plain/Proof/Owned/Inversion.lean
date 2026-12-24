import IxCC.Own.Plain.Proof.Owned.PrimStep

/-! # What the checker's acceptance of each construct says

One lemma per construct of `checkCode`: the facts its `do` block established. A binding is
inverted twice: `checkCode_bindStep` gives the step the checker ran (`bindStep`: a primitive
under its signature), `checkCode_bind` the same fact through `bindCtx`, which it equals
(`bindStep_eq_bindCtx`). `primStep_ok` is what an accepted primitive step established. -/

set_option autoImplicit false

namespace IxCC.Own.Plain

variable {nc : Bool}

variable {nc : Bool}

open IxCC.Fir (Var Arg)

theorem except_bind_ok' {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {b : β}
    (h : (m >>= f) = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem checkCode_inc {Δ : JCtx} {Γ : Ctx} {x : Var} {n : Nat} {k : Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {retUniq : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {allowUniqReset natCells : Bool} {duns : DunSigs} {retDun : Bool} {jDuns : JDun}
    (h : checkCode Δ Γ (.act (.inc x n) k) borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns = .ok ()) :
    ∃ Γ', Γ.inc x n = .ok Γ' ∧ checkCode Δ Γ' k borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns = .ok () := by
  simp only [checkCode] at h
  exact except_bind_ok' h

theorem checkCode_dec {Δ : JCtx} {Γ : Ctx} {x : Var} {k : Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {retUniq : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {allowUniqReset natCells : Bool} {duns : DunSigs} {retDun : Bool} {jDuns : JDun}
    (h : checkCode Δ Γ (.act (.dec x) k) borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns = .ok ()) :
    ∃ Γ', Γ.dec x = .ok Γ' ∧ checkCode Δ Γ' k borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns = .ok () := by
  simp only [checkCode] at h
  exact except_bind_ok' h

/-- The step the checker ran at a binding. -/
theorem checkCode_bindStep {Δ : JCtx} {Γ : Ctx} {x : Var} {r : Fir.Rhs} {k : Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {retUniq : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {allowUniqReset natCells : Bool} {duns : DunSigs} {retDun : Bool} {jDuns : JDun}
    (h : checkCode Δ Γ (.bind x r k) borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns = .ok ()) :
    ∃ Γ', bindStepN Γ x r borrows uniqs ctors natCells duns known.natSucc = .ok Γ' ∧
      checkCode Δ Γ' k borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns = .ok () := by
  rw [checkCode] at h
  cases hk : Γ.known x
  · rw [hk] at h
    cases hd : Γ.callDunOk r borrows duns
    · rw [hd] at h
      cases h
    rw [hd] at h
    cases hb : bindStepN Γ x r borrows uniqs ctors natCells duns known.natSucc with
    | error e => rw [hb] at h; cases h
    | ok Γ' => rw [hb] at h; exact ⟨Γ', rfl, h⟩
  · rw [hk] at h
    cases h

/-- Every right-hand side but a projection is not the field of a `Nat.succ`. -/
theorem succProj_of_not_proj {natCells : Bool} {succ : Option Key.CtorKey} {r : Fir.Rhs}
    (hp : ∀ y c i, r ≠ .proj y c i) : succProj natCells succ r = none := by
  cases natCells with
  | false => rfl
  | true =>
    cases r with
    | proj y c i => exact absurd rfl (hp y c i)
    | _ => rfl

/-- The step the checker ran at a binding other than the field of a `Nat.succ` in the big-`Nat`
mode (every binding in the default mode, `succProj_false`; every binding but a projection,
`succProj_of_not_proj`). -/
theorem checkCode_bindStep_of_none {Δ : JCtx} {Γ : Ctx} {x : Var} {r : Fir.Rhs} {k : Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {retUniq : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {allowUniqReset natCells : Bool}
    {duns : DunSigs} {retDun : Bool} {jDuns : JDun}
    (h : checkCode Δ Γ (.bind x r k) borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells
      duns retDun jDuns = .ok ())
    (hv : succProj natCells known.natSucc r = none) :
    ∃ Γ', bindStep Γ x r borrows uniqs ctors natCells duns = .ok Γ' ∧
      checkCode Δ Γ' k borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun
        jDuns = .ok () := by
  obtain ⟨Γ', hb, hk⟩ := checkCode_bindStep h
  rw [bindStepN_of_none hv] at hb
  exact ⟨Γ', hb, hk⟩

/-- The deep-uniqueness signatures change only a call's step. -/
theorem bindStep_duns_of_not_call {Γ : Ctx} {x : Var} {r : Fir.Rhs} {borrows : BorrowSigs}
    {uniqs : UniqSigs} {ctors : List Lam.CtorInfo} {natCells : Bool} {duns : DunSigs}
    (hn : ∀ f args, r ≠ .call f args) :
    bindStep Γ x r borrows uniqs ctors natCells duns = bindStep Γ x r borrows uniqs ctors natCells := by
  cases r with
  | call f args => exact absurd rfl (hn f args)
  | arg a => cases a <;> rfl
  | _ => rfl

/-- `bindStep_duns_of_not_call` for `bindStepN`. -/
theorem bindStepN_duns_of_not_call {Γ : Ctx} {x : Var} {r : Fir.Rhs} {borrows : BorrowSigs}
    {uniqs : UniqSigs} {ctors : List Lam.CtorInfo} {natCells : Bool} {duns : DunSigs}
    {succ : Option Key.CtorKey} (hn : ∀ f args, r ≠ .call f args) :
    bindStepN Γ x r borrows uniqs ctors natCells duns succ =
      bindStepN Γ x r borrows uniqs ctors natCells .leaf succ := by
  unfold bindStepN
  cases succProj natCells succ r with
  | some _ => rfl
  | none => exact bindStep_duns_of_not_call hn

/-- With no deep-uniqueness signatures every binding passes the call-argument rule. -/
theorem Ctx.callDunOk_leaf (Γ : Ctx) (r : Fir.Rhs) (borrows : BorrowSigs) :
    Γ.callDunOk r borrows .leaf = true := by
  cases r <;> rfl

/-- A binding's call passes deeply unique arguments to the callee's deep-unique parameters. -/
theorem checkCode_bind_dunArgs {Δ : JCtx} {Γ : Ctx} {x : Var} {r : Fir.Rhs} {k : Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {retUniq : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {allowUniqReset natCells : Bool} {duns : DunSigs} {retDun : Bool} {jDuns : JDun}
    (h : checkCode Δ Γ (.bind x r k) borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns = .ok ()) :
    Γ.callDunOk r borrows duns = true := by
  simp only [checkCode] at h
  cases hk : Γ.known x
  · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
    cases hd : Γ.callDunOk r borrows duns
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
      cases h
    · rfl
  · simp only [hk, ↓reduceIte] at h
    cases h

/-- The same through `bindCtx`, the rule `bindStep` equals on every right-hand side but an array
primitive. -/
theorem checkCode_bind {Δ : JCtx} {Γ : Ctx} {x : Var} {r : Fir.Rhs} {k : Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {retUniq : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {allowUniqReset : Bool}
    (h : checkCode Δ Γ (.bind x r k) borrows uniqs retUniq ctors known jUniqs allowUniqReset = .ok ())
    (hr : r.isArrPrim = false := by rfl) :
    ∃ Γ', bindCtx Γ x r borrows uniqs ctors = .ok Γ' ∧
      checkCode Δ Γ' k borrows uniqs retUniq ctors known jUniqs allowUniqReset = .ok () := by
  obtain ⟨Γ', hb, hk⟩ := checkCode_bindStep h
  exact ⟨Γ', by rw [← bindStep_eq_bindCtx _ _ _ _ _ _ hr]; exact hb, hk⟩

/-- **What an accepted primitive step established**: every argument available; the consumed
ones taken (`Γ₁`); the others still held in `Γ₁`; and the context is `Γ₁` with the marked
arguments immediates, a release if the signature has one, and the result bound. -/
theorem primStep_ok {Γ Γ' : Ctx} {sig : PrimSig} {x : Var} {args : List Arg}
    (h : primStep Γ sig x args = .ok Γ') :
    ∃ Γ₁, Γ.needArgs args = .ok () ∧ takeConsumed Γ sig.args args = .ok Γ₁ ∧
      checkRead Γ₁ sig.args args = .ok () ∧
      Γ' = (bindResult
        ((if sig.release then (markImm Γ₁ sig.args args).release else markImm Γ₁ sig.args args).cutDunIf
          sig.shareRead)
        x sig.result).markDun x (Γ.resultDun sig args) := by
  rw [primStep_eq] at h
  obtain ⟨⟨⟩, h1, h⟩ := except_bind_ok' h
  obtain ⟨Γ₁, h2, h⟩ := except_bind_ok' h
  obtain ⟨⟨⟩, h3, h⟩ := except_bind_ok' h
  exact ⟨Γ₁, h1, h2, h3, (Except.ok.inj h).symm⟩

theorem checkCode_reset_full {Δ : JCtx} {Γ : Ctx} {s : Nat} {x : Var} {ctor : Fir.CtorInfo}
    {fields : List (Option Var)} {uniq : Bool} {k : Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {retUniq : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {allowUniqReset natCells : Bool} {duns : DunSigs} {retDun : Bool} {jDuns : JDun}
    (h : checkCode Δ Γ (.reset s x ctor fields uniq k) borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns = .ok ()) :
    (uniq = true → allowUniqReset = true) ∧
    ∃ Γ', Γ.reset ctors s x ctor fields uniq known = .ok Γ' ∧
      checkCode Δ Γ' k borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns = .ok () := by
  simp only [checkCode] at h
  cases hu : (uniq && !allowUniqReset) with
  | true =>
    simp [hu, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | false =>
    simp only [hu, Bool.false_eq_true, ↓reduceIte] at h
    refine ⟨?_, except_bind_ok' h⟩
    intro h1
    rw [h1, Bool.true_and, Bool.not_eq_false'] at hu
    exact hu

theorem checkCode_reset {Δ : JCtx} {Γ : Ctx} {s : Nat} {x : Var} {ctor : Fir.CtorInfo}
    {fields : List (Option Var)} {uniq : Bool} {k : Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {retUniq : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {allowUniqReset natCells : Bool} {duns : DunSigs} {retDun : Bool} {jDuns : JDun}
    (h : checkCode Δ Γ (.reset s x ctor fields uniq k) borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns = .ok ()) :
    ∃ Γ', Γ.reset ctors s x ctor fields uniq known = .ok Γ' ∧
      checkCode Δ Γ' k borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns = .ok () :=
  (checkCode_reset_full h).2

theorem checkCode_reuse {Δ : JCtx} {Γ : Ctx} {x : Var} {s : Nat} {ctor : Fir.CtorInfo}
    {args : List Arg} {uniq : Bool} {k : Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {retUniq : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {allowUniqReset natCells : Bool} {duns : DunSigs} {retDun : Bool} {jDuns : JDun}
    (h : checkCode Δ Γ (.reuse x s ctor args uniq k) borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns = .ok ()) :
    ∃ Γ', Γ.reuse ctors x s ctor args uniq known = .ok Γ' ∧
      checkCode Δ Γ' k borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns = .ok () := by
  simp only [checkCode] at h
  exact except_bind_ok' h

theorem checkCode_dropSlot {Δ : JCtx} {Γ : Ctx} {s : Nat} {k : Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {retUniq : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {allowUniqReset natCells : Bool} {duns : DunSigs} {retDun : Bool} {jDuns : JDun}
    (h : checkCode Δ Γ (.dropSlot s k) borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns = .ok ()) :
    ∃ Γ', Γ.dropSlot s = .ok Γ' ∧ checkCode Δ Γ' k borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns = .ok () := by
  simp only [checkCode] at h
  exact except_bind_ok' h

theorem checkCode_ensureUnique {Δ : JCtx} {Γ : Ctx} {dst src : Var} {k : Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {retUniq : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {allowUniqReset natCells : Bool} {duns : DunSigs} {retDun : Bool} {jDuns : JDun}
    (h : checkCode Δ Γ (.ensureUnique dst src k) borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns = .ok ()) :
    allowUniqReset = false ∧
    ∃ Γ', Γ.ensureUnique dst src = .ok Γ' ∧
      checkCode Δ Γ' k borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns = .ok () := by
  simp only [checkCode] at h
  cases ha : allowUniqReset with
  | true =>
    simp [ha, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | false =>
    simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
    exact ⟨rfl, except_bind_ok' h⟩

theorem checkCode_jp_with {Δ : JCtx} {Γ : Ctx} {j : Fir.JoinId} {ps captured : List Var} {rec : Bool}
    {body k : Code} {borrows : BorrowSigs} {uniqs : UniqSigs} {retUniq : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {allowUniqReset natCells : Bool} {duns : DunSigs} {retDun : Bool} {jDuns : JDun}
    (h : checkCode Δ Γ (.jp j ps captured rec body k) borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns = .ok ()) :
    nodupVars captured = true ∧ Γ.needCaptured j captured = .ok () ∧
      checkCode (if rec then Δ.insert j captured else Δ)
        (Γ.enterWith captured ps (jUniqs.getD j []) (jDuns.getD j [])) body
        borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns = .ok () ∧
      checkCode (Δ.insert j captured) Γ k borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns = .ok () := by
  simp only [checkCode] at h
  cases hn : nodupVars captured
  · simp only [hn, Bool.false_eq_true, ↓reduceIte] at h
    cases h
  · simp only [hn, ↓reduceIte] at h
    obtain ⟨⟨⟩, h1, h⟩ := except_bind_ok' h
    obtain ⟨⟨⟩, h2, h⟩ := except_bind_ok' h
    exact ⟨rfl, h1, h2, h⟩

theorem checkCode_jp {Δ : JCtx} {Γ : Ctx} {j : Fir.JoinId} {ps captured : List Var} {rec : Bool}
    {body k : Code} {borrows : BorrowSigs} {uniqs : UniqSigs} {retUniq : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {allowUniqReset natCells : Bool} {duns : DunSigs} {retDun : Bool} {jDuns : JDun}
    (h : checkCode Δ Γ (.jp j ps captured rec body k) borrows uniqs retUniq ctors known .leaf allowUniqReset natCells duns retDun jDuns = .ok ()) :
    nodupVars captured = true ∧ Γ.needCaptured j captured = .ok () ∧
      checkCode (if rec then Δ.insert j captured else Δ) (Γ.enter captured ps) body
        borrows uniqs retUniq ctors known .leaf allowUniqReset natCells duns retDun jDuns = .ok () ∧
      checkCode (Δ.insert j captured) Γ k borrows uniqs retUniq ctors known .leaf allowUniqReset natCells duns retDun jDuns = .ok () :=
  checkCode_jp_with (jUniqs := .leaf) h

/-- What an accepted jump established, with the deep-uniqueness argument check. -/
theorem checkCode_jmp_full {Δ : JCtx} {Γ : Ctx} {j : Fir.JoinId} {args : List Arg}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {retUniq : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {allowUniqReset natCells : Bool} {duns : DunSigs} {retDun : Bool} {jDuns : JDun}
    (h : checkCode Δ Γ (.jmp j args) borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns = .ok ()) :
    Γ.dunArgs (zipAnd (jUniqs.getD j []) (jDuns.getD j [])) [] args = true ∧
    ∃ captured Γ₁ Γ₂, Δ.get? j = some captured ∧
      (if (jUniqs.getD j []).isEmpty then Γ.takeArgs args
       else Γ.takeOwnedUniqueArgs [] (jUniqs.getD j []) args) = .ok Γ₁ ∧
      Γ₁.takeVars captured = .ok Γ₂ ∧ Γ₂.closed s!"jump to j{j}" = .ok () := by
  simp only [checkCode] at h
  cases hd : Δ.get? j with
  | none => rw [hd] at h; cases h
  | some captured =>
    rw [hd] at h
    dsimp only at h
    cases ha : Γ.dunArgs (zipAnd (jUniqs.getD j []) (jDuns.getD j [])) [] args with
    | false =>
      simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
      cases h
    | true =>
      simp only [ha, ↓reduceIte] at h
      refine ⟨rfl, ?_⟩
      split at h
      · next he =>
        obtain ⟨Γ₁, h1, h⟩ := except_bind_ok' h
        obtain ⟨Γ₂, h2, h⟩ := except_bind_ok' h
        exact ⟨captured, Γ₁, Γ₂, rfl, by simp [he, h1], h2, h⟩
      · next he =>
        obtain ⟨Γ₁, h1, h⟩ := except_bind_ok' h
        obtain ⟨Γ₂, h2, h⟩ := except_bind_ok' h
        exact ⟨captured, Γ₁, Γ₂, rfl, by simp [he, h1], h2, h⟩

theorem checkCode_jmp_with {Δ : JCtx} {Γ : Ctx} {j : Fir.JoinId} {args : List Arg}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {retUniq : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {allowUniqReset natCells : Bool} {duns : DunSigs} {retDun : Bool} {jDuns : JDun}
    (h : checkCode Δ Γ (.jmp j args) borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns = .ok ()) :
    ∃ captured Γ₁ Γ₂, Δ.get? j = some captured ∧
      (if (jUniqs.getD j []).isEmpty then Γ.takeArgs args
       else Γ.takeOwnedUniqueArgs [] (jUniqs.getD j []) args) = .ok Γ₁ ∧
      Γ₁.takeVars captured = .ok Γ₂ ∧ Γ₂.closed s!"jump to j{j}" = .ok () :=
  (checkCode_jmp_full h).2

/-- An accepted jump passes deeply unique arguments to the join's deep-unique parameters. -/
theorem checkCode_jmp_dun {Δ : JCtx} {Γ : Ctx} {j : Fir.JoinId} {args : List Arg}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {retUniq : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {allowUniqReset natCells : Bool} {duns : DunSigs} {retDun : Bool} {jDuns : JDun}
    (h : checkCode Δ Γ (.jmp j args) borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns = .ok ()) :
    Γ.dunArgs (zipAnd (jUniqs.getD j []) (jDuns.getD j [])) [] args = true :=
  (checkCode_jmp_full h).1

theorem checkCode_jmp {Δ : JCtx} {Γ : Ctx} {j : Fir.JoinId} {args : List Arg}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {retUniq : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {allowUniqReset natCells : Bool} {duns : DunSigs} {retDun : Bool} {jDuns : JDun}
    (h : checkCode Δ Γ (.jmp j args) borrows uniqs retUniq ctors known .leaf allowUniqReset natCells duns retDun jDuns = .ok ()) :
    ∃ captured Γ₁ Γ₂, Δ.get? j = some captured ∧ Γ.takeArgs args = .ok Γ₁ ∧
      Γ₁.takeVars captured = .ok Γ₂ ∧ Γ₂.closed s!"jump to j{j}" = .ok () :=
  checkCode_jmp_with (jUniqs := .leaf) h

theorem checkCode_case {Δ : JCtx} {Γ : Ctx} {x : Var} {alts : List Alt} {d : Option Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {retUniq : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {allowUniqReset natCells : Bool} {duns : DunSigs} {retDun : Bool} {jDuns : JDun}
    (h : checkCode Δ Γ (.case x alts d) borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns = .ok ()) :
    Γ.need x "scrutinised" = .ok () ∧
      checkAlts Δ Γ x alts borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns = .ok () ∧
      checkOpt Δ Γ d borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns = .ok () := by
  simp only [checkCode] at h
  obtain ⟨⟨⟩, h1, h⟩ := except_bind_ok' h
  obtain ⟨⟨⟩, h2, h3⟩ := except_bind_ok' h
  exact ⟨h1, h2, h3⟩

/-- What an accepted return established, with the deep-uniqueness return check. -/
theorem checkCode_ret_full {Δ : JCtx} {Γ : Ctx} {a : Arg}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {retUniq : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {allowUniqReset natCells : Bool} {duns : DunSigs} {retDun : Bool} {jDuns : JDun}
    (h : checkCode Δ Γ (.ret a) borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns = .ok ()) :
    (retUniq = true → ∀ y, a = .var y → Γ.isUniq y = true) ∧
      (retDun = true → ∀ y, a = .var y → Γ.isDun y = true) ∧
      ∃ Γ', Γ.takeArg a = .ok Γ' ∧ Γ'.closed "return" = .ok () := by
  simp only [checkCode] at h
  cases a with
  | lit _ | erased =>
    refine ⟨fun _ _ he => (nomatch he), fun _ _ he => (nomatch he), ?_⟩
    first
      | exact except_bind_ok' h
      | (obtain ⟨⟨⟩, -, h⟩ := except_bind_ok' h; exact except_bind_ok' h)
  | var y =>
    cases hu : (retUniq && !Γ.isUniq y) with
    | true => simp [hu, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    | false =>
      simp only [hu, Bool.false_eq_true, ↓reduceIte] at h
      cases hd : (retDun && !Γ.isDun y) with
      | true => simp [hd, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      | false =>
        simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
        refine ⟨fun hr y' he => ?_, fun hr y' he => ?_, except_bind_ok' h⟩
        · cases he; subst hr; simpa using hu
        · cases he; subst hr; simpa using hd

theorem checkCode_ret {Δ : JCtx} {Γ : Ctx} {a : Arg}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {retUniq : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {allowUniqReset natCells : Bool} {duns : DunSigs} {retDun : Bool} {jDuns : JDun}
    (h : checkCode Δ Γ (.ret a) borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns = .ok ()) :
    (retUniq = true → ∀ y, a = .var y → Γ.isUniq y = true) ∧
      ∃ Γ', Γ.takeArg a = .ok Γ' ∧ Γ'.closed "return" = .ok () :=
  ⟨(checkCode_ret_full h).1, (checkCode_ret_full h).2.2⟩

/-- An accepted return of a deep-unique function returns a deeply unique variable. -/
theorem checkCode_ret_dun {Δ : JCtx} {Γ : Ctx} {a : Arg}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {retUniq : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {allowUniqReset natCells : Bool} {duns : DunSigs} {retDun : Bool} {jDuns : JDun}
    (h : checkCode Δ Γ (.ret a) borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns = .ok ()) :
    retDun = true → ∀ y, a = .var y → Γ.isDun y = true :=
  (checkCode_ret_full h).2.1

/-- What an accepted tail call established, with the deep-uniqueness checks. -/
theorem checkCode_tcall_full {Δ : JCtx} {Γ : Ctx} {f : Fir.FunId} {args : List Arg}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {retUniq : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {allowUniqReset natCells : Bool} {duns : DunSigs} {retDun : Bool} {jDuns : JDun}
    (h : checkCode Δ Γ (.tcall f args) borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns = .ok ()) :
    (retUniq = true → (uniqs.getD f ([], false)).2 = true) ∧
      (retDun = true → (duns.getD f ([], false)).2 = true) ∧
      Γ.dunArgs (duns.getD f ([], false)).1 (borrows.getD f []) args = true ∧
      ∃ Γ', Γ.takeOwnedUniqueArgs (borrows.getD f []) (uniqs.getD f ([], false)).1 args = .ok Γ' ∧
        Γ'.checkTailBorrowed (borrows.getD f []) args = .ok () ∧
        Γ'.closed s!"tail call of f{f}" = .ok () := by
  simp only [checkCode] at h
  cases hu : (retUniq && !(uniqs.getD f ([], false)).2) with
  | true => simp [hu, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | false =>
    simp only [hu, Bool.false_eq_true, ↓reduceIte] at h
    cases hd : (retDun && !(duns.getD f ([], false)).2) with
    | true => simp [hd, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    | false =>
      simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : Γ.dunArgs (duns.getD f ([], false)).1 (borrows.getD f []) args with
      | false =>
        simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
        cases h
      | true =>
        simp only [ha, ↓reduceIte] at h
        obtain ⟨Γ', h1, h⟩ := except_bind_ok' h
        obtain ⟨⟨⟩, h2, h3⟩ := except_bind_ok' h
        refine ⟨fun hr => ?_, fun hr => ?_, rfl, Γ', h1, h2, h3⟩
        · subst hr; simpa using hu
        · subst hr; simpa using hd

theorem checkCode_tcall {Δ : JCtx} {Γ : Ctx} {f : Fir.FunId} {args : List Arg}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {retUniq : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {allowUniqReset natCells : Bool} {duns : DunSigs} {retDun : Bool} {jDuns : JDun}
    (h : checkCode Δ Γ (.tcall f args) borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns = .ok ()) :
    (retUniq = true → (uniqs.getD f ([], false)).2 = true) ∧
      ∃ Γ', Γ.takeOwnedUniqueArgs (borrows.getD f []) (uniqs.getD f ([], false)).1 args = .ok Γ' ∧
        Γ'.checkTailBorrowed (borrows.getD f []) args = .ok () ∧
        Γ'.closed s!"tail call of f{f}" = .ok () :=
  ⟨(checkCode_tcall_full h).1, (checkCode_tcall_full h).2.2.2⟩

/-- An accepted tail call keeps the deep-uniqueness return guarantee and passes deeply unique
arguments to the callee's deep-unique parameters. -/
theorem checkCode_tcall_dun {Δ : JCtx} {Γ : Ctx} {f : Fir.FunId} {args : List Arg}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {retUniq : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {allowUniqReset natCells : Bool} {duns : DunSigs} {retDun : Bool} {jDuns : JDun}
    (h : checkCode Δ Γ (.tcall f args) borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns = .ok ()) :
    (retDun = true → (duns.getD f ([], false)).2 = true) ∧
      Γ.dunArgs (duns.getD f ([], false)).1 (borrows.getD f []) args = true :=
  ⟨(checkCode_tcall_full h).2.1, (checkCode_tcall_full h).2.2.1⟩

theorem checkAlts_cons {Δ : JCtx} {Γ : Ctx} {x : Var} {key : Key.CtorKey} {body : Code}
    {rest : List Alt} {borrows : BorrowSigs} {uniqs : UniqSigs} {retUniq : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {allowUniqReset natCells : Bool} {duns : DunSigs} {retDun : Bool} {jDuns : JDun}
    (h : checkAlts Δ Γ x (.mk key body :: rest) borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns = .ok ()) :
    checkCode Δ (Γ.setCtor x key) body borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns = .ok () ∧
      checkAlts Δ Γ x rest borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns = .ok () := by
  simp only [checkAlts] at h
  obtain ⟨⟨⟩, h1, h2⟩ := except_bind_ok' h
  exact ⟨h1, h2⟩

end IxCC.Own.Plain
