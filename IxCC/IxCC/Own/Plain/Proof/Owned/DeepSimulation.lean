import IxCC.Own.Plain.Proof.Owned.DeepArr

/-! # End-to-End Soundness of `checkDeepOwned` and `checkDeepOwnedHonoured` (O2)

Proves full operational refinement and heap reclamation for programs accepted by the
deep-uniqueness ownership checker (`checkDeepOwned` and `checkDeepOwnedHonoured`):
* `deep_eval` / `deep_evalAlts`: mutual induction over accepted `Code` bodies under
  `DeepOwnedState`, threading `IsoClosed` / `IsoPreserved`, `DeepUniqVal`, and `UniqVal` across
  every step, call, tail call, join declaration/jump, reset/reuse, dropSlot, and array primitive.
* `checkDeepOwned_export_refines` & `checkDeepOwned_export_reclaims`: unconditional refinement
  and 100% heap reclamation at every exported entry point.
* `checkDeepOwnedHonoured_export_refines` & `checkDeepOwnedHonoured_export_reclaims`: the same
  combined with written mode contract enforcement (`writtenHonoured_spec`). -/

set_option autoImplicit false

namespace IxCC.Own.Plain

variable {nc : Bool}

open Rc
open IxCC.Sem (Result)
open IxCC.Fir (Var Arg)

/-! ## Section 1: Inversion lemmas for `checkDeepCode` / `checkDeepAlts` -/

theorem checkDeepCode_inc {Δ : JCtx} {Γ : DeepCtx} {x : Var} {n : Nat} {k : Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs} {retUniq retDun : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {jDuns : JDun}
    {allowUniqReset : Bool}
    (h : checkDeepCode Δ Γ (.act (.inc x n) k) borrows uniqs duns retUniq retDun ctors known
      jUniqs jDuns allowUniqReset nc = .ok ()) :
    ∃ Γ', Γ.inc x n = .ok Γ' ∧
      checkDeepCode Δ Γ' k borrows uniqs duns retUniq retDun ctors known
        jUniqs jDuns allowUniqReset nc = .ok () := by
  unfold checkDeepCode at h
  cases hi : Γ.inc x n with
  | error _ => simp [hi, bind, Except.bind] at h
  | ok Γ' => simp only [hi, bind, Except.bind] at h; exact ⟨Γ', rfl, h⟩

theorem checkDeepCode_dec {Δ : JCtx} {Γ : DeepCtx} {x : Var} {k : Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs} {retUniq retDun : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {jDuns : JDun}
    {allowUniqReset : Bool}
    (h : checkDeepCode Δ Γ (.act (.dec x) k) borrows uniqs duns retUniq retDun ctors known
      jUniqs jDuns allowUniqReset nc = .ok ()) :
    ∃ Γ', Γ.dec x = .ok Γ' ∧
      checkDeepCode Δ Γ' k borrows uniqs duns retUniq retDun ctors known
        jUniqs jDuns allowUniqReset nc = .ok () := by
  unfold checkDeepCode at h
  cases hd : Γ.dec x with
  | error _ => simp [hd, bind, Except.bind] at h
  | ok Γ' => simp only [hd, bind, Except.bind] at h; exact ⟨Γ', rfl, h⟩

theorem checkDeepCode_reset {Δ : JCtx} {Γ : DeepCtx} {s : Nat} {x : Var}
    {ctor : Fir.CtorInfo} {fields : List (Option Var)} {uniq : Bool} {k : Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs} {retUniq retDun : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {jDuns : JDun}
    {allowUniqReset : Bool}
    (h : checkDeepCode Δ Γ (.reset s x ctor fields uniq k) borrows uniqs duns retUniq retDun
      ctors known jUniqs jDuns allowUniqReset nc = .ok ()) :
    (uniq = true → allowUniqReset = true) ∧
    ∃ Γ', Γ.reset ctors s x ctor fields uniq known = .ok Γ' ∧
      checkDeepCode Δ Γ' k borrows uniqs duns retUniq retDun ctors known
        jUniqs jDuns allowUniqReset nc = .ok () := by
  unfold checkDeepCode at h
  cases ha : (uniq && !allowUniqReset) with
  | true => simp [ha, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | false =>
    simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
    cases hr : Γ.reset ctors s x ctor fields uniq known with
    | error _ => simp [hr, bind, Except.bind] at h
    | ok Γ' =>
      simp only [hr, bind, Except.bind] at h
      refine ⟨fun hu => ?_, Γ', rfl, h⟩
      cases allowUniqReset with
      | true => rfl
      | false => simp [hu] at ha

theorem checkDeepCode_reuse {Δ : JCtx} {Γ : DeepCtx} {x : Var} {s : Nat}
    {ctor : Fir.CtorInfo} {args : List Arg} {uniq : Bool} {k : Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs} {retUniq retDun : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {jDuns : JDun}
    {allowUniqReset : Bool}
    (h : checkDeepCode Δ Γ (.reuse x s ctor args uniq k) borrows uniqs duns retUniq retDun
      ctors known jUniqs jDuns allowUniqReset nc = .ok ()) :
    ∃ Γ', Γ.reuse ctors x s ctor args uniq known = .ok Γ' ∧
      checkDeepCode Δ Γ' k borrows uniqs duns retUniq retDun ctors known
        jUniqs jDuns allowUniqReset nc = .ok () := by
  unfold checkDeepCode at h
  cases hr : Γ.reuse ctors x s ctor args uniq known with
  | error _ => simp [hr, bind, Except.bind] at h
  | ok Γ' => simp only [hr, bind, Except.bind] at h; exact ⟨Γ', rfl, h⟩

theorem checkDeepCode_dropSlot {Δ : JCtx} {Γ : DeepCtx} {s : Nat} {k : Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs} {retUniq retDun : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {jDuns : JDun}
    {allowUniqReset : Bool}
    (h : checkDeepCode Δ Γ (.dropSlot s k) borrows uniqs duns retUniq retDun ctors known
      jUniqs jDuns allowUniqReset nc = .ok ()) :
    ∃ Γ', Γ.dropSlot s = .ok Γ' ∧
      checkDeepCode Δ Γ' k borrows uniqs duns retUniq retDun ctors known
        jUniqs jDuns allowUniqReset nc = .ok () := by
  unfold checkDeepCode at h
  cases hd : Γ.dropSlot s with
  | error _ => simp [hd, bind, Except.bind] at h
  | ok Γ' => simp only [hd, bind, Except.bind] at h; exact ⟨Γ', rfl, h⟩

theorem checkDeepCode_ensureUnique {Δ : JCtx} {Γ : DeepCtx} {dst src : Var} {k : Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs} {retUniq retDun : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {jDuns : JDun}
    {allowUniqReset : Bool}
    (h : checkDeepCode Δ Γ (.ensureUnique dst src k) borrows uniqs duns retUniq retDun
      ctors known jUniqs jDuns allowUniqReset nc = .ok ()) :
    allowUniqReset = false ∧
    ∃ Γ', Γ.ensureUnique dst src = .ok Γ' ∧
      checkDeepCode Δ Γ' k borrows uniqs duns retUniq retDun ctors known
        jUniqs jDuns allowUniqReset nc = .ok () := by
  unfold checkDeepCode at h
  cases allowUniqReset with
  | true => simp [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases he : Γ.ensureUnique dst src with
    | error _ => simp [he, bind, Except.bind] at h
    | ok Γ' => simp only [he, bind, Except.bind] at h; exact ⟨rfl, Γ', rfl, h⟩

theorem checkDeepCode_bindStep {Δ : JCtx} {Γ : DeepCtx} {x : Var} {r : Fir.Rhs} {k : Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs} {retUniq retDun : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {jDuns : JDun}
    {allowUniqReset : Bool}
    (h : checkDeepCode Δ Γ (.bind x r k) borrows uniqs duns retUniq retDun ctors known
      jUniqs jDuns allowUniqReset nc = .ok ()) :
    ∃ Γ', Γ.bindStepDeep x r borrows uniqs duns ctors nc = .ok Γ' ∧
      checkDeepCode Δ Γ' k borrows uniqs duns retUniq retDun ctors known
        jUniqs jDuns allowUniqReset nc = .ok () := by
  unfold checkDeepCode at h
  cases hk : Γ.ctx.known x with
  | true => simp [hk, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | false =>
    simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
    cases hb : Γ.bindStepDeep x r borrows uniqs duns ctors nc with
    | error _ => simp [hb, bind, Except.bind] at h
    | ok Γ' => simp only [hb, bind, Except.bind] at h; exact ⟨Γ', rfl, h⟩

theorem checkDeepCode_jp {Δ : JCtx} {Γ : DeepCtx} {j : Fir.JoinId} {ps captured : List Var}
    {rec : Bool} {body k : Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs} {retUniq retDun : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {jDuns : JDun}
    {allowUniqReset : Bool}
    (h : checkDeepCode Δ Γ (.jp j ps captured rec body k) borrows uniqs duns retUniq retDun
      ctors known jUniqs jDuns allowUniqReset nc = .ok ()) :
    nodupVars captured = true ∧ Γ.ctx.needCaptured j captured = .ok () ∧
    checkDeepCode (if rec then Δ.insert j captured else Δ)
      (Γ.enterWith captured ps (jUniqs.getD j []) (jDuns.getD j [])) body
      borrows uniqs duns retUniq retDun ctors known jUniqs jDuns allowUniqReset nc = .ok () ∧
    checkDeepCode (Δ.insert j captured) Γ k
      borrows uniqs duns retUniq retDun ctors known jUniqs jDuns allowUniqReset nc = .ok () := by
  unfold checkDeepCode at h
  cases hnd : nodupVars captured with
  | false => simp [hnd, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | true =>
    simp only [hnd, ↓reduceIte, bind, Except.bind] at h
    cases hn : Γ.ctx.needCaptured j captured with
    | error _ => simp [hn] at h
    | ok u =>
      cases u
      simp only [hn] at h
      cases hb : checkDeepCode (if rec then Δ.insert j captured else Δ)
          (Γ.enterWith captured ps (jUniqs.getD j []) (jDuns.getD j [])) body
          borrows uniqs duns retUniq retDun ctors known jUniqs jDuns allowUniqReset nc with
      | error _ => simp [hb] at h
      | ok u2 =>
        cases u2
        simp only [hb] at h
        exact ⟨rfl, rfl, rfl, h⟩

theorem checkDeepCode_jmp {Δ : JCtx} {Γ : DeepCtx} {j : Fir.JoinId} {args : List Arg}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs} {retUniq retDun : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {jDuns : JDun}
    {allowUniqReset : Bool}
    (h : checkDeepCode Δ Γ (.jmp j args) borrows uniqs duns retUniq retDun ctors known
      jUniqs jDuns allowUniqReset nc = .ok ()) :
    ∃ captured Γ₁ Γ₂, Δ.get? j = some captured ∧
      Γ.takeOwnedUniqDunArgs [] (jUniqs.getD j [])
        (zipAnd (jUniqs.getD j []) (jDuns.getD j [])) args = .ok Γ₁ ∧
      Γ₁.takeVars captured = .ok Γ₂ ∧
      Γ₂.ctx.closed s!"jump to j{j}" = .ok () := by
  unfold checkDeepCode at h
  cases hΔ : Δ.get? j with
  | none => simp [hΔ, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
  | some captured =>
    simp only [hΔ, bind, Except.bind] at h
    cases h1 : Γ.takeOwnedUniqDunArgs [] (jUniqs.getD j [])
        (zipAnd (jUniqs.getD j []) (jDuns.getD j [])) args with
    | error _ => simp [h1] at h
    | ok Γ₁ =>
      simp only [h1] at h
      cases h2 : Γ₁.takeVars captured with
      | error _ => simp [h2] at h
      | ok Γ₂ =>
        simp only [h2] at h
        exact ⟨captured, Γ₁, Γ₂, rfl, rfl, h2, h⟩

theorem checkDeepCode_case {Δ : JCtx} {Γ : DeepCtx} {x : Var} {alts : List Alt} {d : Option Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs} {retUniq retDun : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {jDuns : JDun}
    {allowUniqReset : Bool}
    (h : checkDeepCode Δ Γ (.case x alts d) borrows uniqs duns retUniq retDun ctors known
      jUniqs jDuns allowUniqReset nc = .ok ()) :
    Γ.ctx.need x "scrutinised" = .ok () ∧
    checkDeepAlts Δ Γ x alts borrows uniqs duns retUniq retDun ctors known
      jUniqs jDuns allowUniqReset nc = .ok () ∧
    checkDeepOpt Δ Γ d borrows uniqs duns retUniq retDun ctors known
      jUniqs jDuns allowUniqReset nc = .ok () := by
  unfold checkDeepCode at h
  cases hn : Γ.ctx.need x "scrutinised" with
  | error _ => simp [hn, bind, Except.bind] at h
  | ok u =>
    cases u; simp only [hn, bind, Except.bind] at h
    cases ha : checkDeepAlts Δ Γ x alts borrows uniqs duns retUniq retDun ctors known
        jUniqs jDuns allowUniqReset nc with
    | error _ => simp [ha] at h
    | ok u2 =>
      cases u2; simp only [ha] at h
      exact ⟨rfl, rfl, h⟩

theorem checkDeepAlts_cons {Δ : JCtx} {Γ : DeepCtx} {x : Var} {key : Key.CtorKey} {body : Code}
    {rest : List Alt} {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {known : Lam.Known}
    {jUniqs : JUniq} {jDuns : JDun} {allowUniqReset : Bool}
    (h : checkDeepAlts Δ Γ x (.mk key body :: rest) borrows uniqs duns retUniq retDun ctors known
      jUniqs jDuns allowUniqReset nc = .ok ()) :
    checkDeepCode Δ (Γ.setCtor x key) body borrows uniqs duns retUniq retDun ctors known
      jUniqs jDuns allowUniqReset nc = .ok () ∧
    checkDeepAlts Δ Γ x rest borrows uniqs duns retUniq retDun ctors known
      jUniqs jDuns allowUniqReset nc = .ok () := by
  unfold checkDeepAlts at h
  cases hb : checkDeepCode Δ (Γ.setCtor x key) body borrows uniqs duns retUniq retDun ctors known
      jUniqs jDuns allowUniqReset nc with
  | error _ => simp [hb, bind, Except.bind] at h
  | ok u => cases u; simp only [hb, bind, Except.bind] at h; exact ⟨rfl, h⟩

theorem checkDeepCode_ret {Δ : JCtx} {Γ : DeepCtx} {a : Arg}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs} {retUniq retDun : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {jDuns : JDun}
    {allowUniqReset : Bool}
    (h : checkDeepCode Δ Γ (.ret a) borrows uniqs duns retUniq retDun ctors known
      jUniqs jDuns allowUniqReset nc = .ok ()) :
    (retUniq = true → ∀ y, a = .var y → Γ.ctx.isUniq y = true) ∧
    (retDun = true → ∀ y, a = .var y → Γ.isDun y = true) ∧
    ∃ Γ', Γ.takeArg a = .ok Γ' ∧ Γ'.ctx.closed "return" = .ok () := by
  unfold checkDeepCode at h
  cases a with
  | lit _ | erased =>
    simp only [bind, Except.bind] at h
    cases ht : Γ.takeArg _ with
    | error _ => simp [ht] at h
    | ok Γ' =>
      simp only [ht] at h
      exact ⟨(fun _ _ hc => by cases hc), (fun _ _ hc => by cases hc), Γ', rfl, h⟩
  | var y =>
    cases hu : (retUniq && !Γ.ctx.isUniq y) with
    | true => simp [hu, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    | false =>
      simp only [hu, Bool.false_eq_true, ↓reduceIte] at h
      cases hd : (retDun && !Γ.isDun y) with
      | true => simp [hd, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      | false =>
        simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
        cases ht : Γ.takeArg (.var y) with
        | error _ => simp [ht, bind, Except.bind] at h
        | ok Γ' =>
          simp only [ht, bind, Except.bind] at h
          refine ⟨fun hru z hz => ?_, fun hrd z hz => ?_, Γ', rfl, h⟩
          · cases hz
            cases hq : Γ.ctx.isUniq y with
            | true => rfl
            | false => simp [hru, hq] at hu
          · cases hz
            cases hq : Γ.isDun y with
            | true => rfl
            | false => simp [hrd, hq] at hd

theorem checkDeepCode_tcall {Δ : JCtx} {Γ : DeepCtx} {f : Fir.FunId} {args : List Arg}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs} {retUniq retDun : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {jDuns : JDun}
    {allowUniqReset : Bool}
    (h : checkDeepCode Δ Γ (.tcall f args) borrows uniqs duns retUniq retDun ctors known
      jUniqs jDuns allowUniqReset nc = .ok ()) :
    (retUniq = true → (uniqs.getD f ([], false)).2 = true) ∧
    (retDun = true → (duns.getD f ([], false)).2 = true) ∧
    ∃ Γ₁, Γ.takeOwnedUniqDunArgs (borrows.getD f []) (uniqs.getD f ([], false)).1
        (duns.getD f ([], false)).1 args = .ok Γ₁ ∧
      Γ₁.ctx.checkTailBorrowed (borrows.getD f []) args = .ok () ∧
      Γ₁.ctx.closed s!"tail call of f{f}" = .ok () := by
  unfold checkDeepCode at h
  cases hu : (retUniq && !(uniqs.getD f ([], false)).2) with
  | true => simp [hu, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | false =>
    simp only [hu, Bool.false_eq_true, ↓reduceIte] at h
    cases hd : (retDun && !(duns.getD f ([], false)).2) with
    | true => simp [hd, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    | false =>
      simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
      cases ht : Γ.takeOwnedUniqDunArgs (borrows.getD f []) (uniqs.getD f ([], false)).1
          (duns.getD f ([], false)).1 args with
      | error _ => simp [ht, bind, Except.bind] at h
      | ok Γ₁ =>
        simp only [ht, bind, Except.bind] at h
        cases hcb : Γ₁.ctx.checkTailBorrowed (borrows.getD f []) args with
        | error _ => simp [hcb] at h
        | ok u =>
          cases u; simp only [hcb] at h
          refine ⟨fun hru => ?_, fun hrd => ?_, Γ₁, rfl, hcb, h⟩
          · cases hq : (uniqs.getD f ([], false)).2 with
            | true => rfl
            | false => simp [hru, hq] at hu
          · cases hq : (duns.getD f ([], false)).2 with
            | true => rfl
            | false => simp [hrd, hq] at hd

/-! ## Section 2: Function entry and call helpers -/

private theorem entryUnique_nil_us :
    ∀ (ps : List Var) (bs : List Bool), Ctx.entryUnique ps bs [] = []
  | [], _ => rfl
  | _ :: _, [] => rfl
  | _ :: ps, true :: bs => entryUnique_nil_us ps bs
  | _ :: ps, false :: bs => entryUnique_nil_us ps bs

private theorem entryUnique_zipAnd_sub :
    ∀ (ps : List Var) (bs us ds : List Bool) (y : Var),
      y ∈ Ctx.entryUnique ps bs (zipAnd us ds) → y ∈ Ctx.entryUnique ps bs us
  | [], _, _, _, _, h => by simp [Ctx.entryUnique] at h
  | _ :: _, true :: bs, [], _, y, h => by
    simp [zipAnd, entryUnique_nil_us] at h
  | _ :: _, true :: bs, _ :: _, [], y, h => by
    simp [zipAnd, entryUnique_nil_us] at h
  | _ :: _, true :: bs, _ :: us, _ :: ds, y, h => by
    simp only [zipAnd, Ctx.entryUnique] at h ⊢
    exact entryUnique_zipAnd_sub _ bs us ds y h
  | _ :: _, false :: _, [], _, _, h => by simp [zipAnd, entryUnique_nil_us] at h
  | _ :: _, false :: _, _ :: _, [], _, h => by simp [zipAnd, entryUnique_nil_us] at h
  | p :: ps, false :: bs, u :: us, d :: ds, y, h => by
    cases u with
    | false =>
      simp only [zipAnd, Bool.false_and, Ctx.entryUnique] at h ⊢
      exact entryUnique_zipAnd_sub ps bs us ds y h
    | true =>
      cases d with
      | false =>
        simp only [zipAnd, Bool.and_false, Ctx.entryUnique] at h ⊢
        exact List.mem_cons_of_mem _ (entryUnique_zipAnd_sub ps bs us ds y h)
      | true =>
        simp only [zipAnd, Bool.and_true, Ctx.entryUnique, List.mem_cons] at h ⊢
        rcases h with rfl | h'
        · exact Or.inl rfl
        · exact Or.inr (entryUnique_zipAnd_sub ps bs us ds y h')
  | _ :: _, [], [], _, _, h => by simp [zipAnd, Ctx.entryUnique] at h
  | _ :: _, [], _ :: _, [], _, h => by simp [zipAnd, Ctx.entryUnique] at h
  | p :: ps, [], u :: us, d :: ds, y, h => by
    cases u with
    | false =>
      simp only [zipAnd, Bool.false_and, Ctx.entryUnique] at h ⊢
      exact entryUnique_zipAnd_sub ps [] us ds y h
    | true =>
      cases d with
      | false =>
        simp only [zipAnd, Bool.and_false, Ctx.entryUnique] at h ⊢
        exact List.mem_cons_of_mem _ (entryUnique_zipAnd_sub ps [] us ds y h)
      | true =>
        simp only [zipAnd, Bool.and_true, Ctx.entryUnique, List.mem_cons] at h ⊢
        rcases h with rfl | h'
        · exact Or.inl rfl
        · exact Or.inr (entryUnique_zipAnd_sub ps [] us ds y h')

private theorem selectUniqueVals_nil_us :
    ∀ (bs : List Bool) (vs : List RVal), selectUniqueVals bs [] vs = []
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | true :: bs, _ :: vs => selectUniqueVals_nil_us bs vs
  | false :: bs, _ :: vs => selectUniqueVals_nil_us bs vs

private theorem selectUniqueVals_zipAnd :
    ∀ (bs us ds : List Bool) (vs : List RVal) (v : RVal),
      v ∈ selectUniqueVals bs (zipAnd us ds) vs →
      v ∈ selectUniqueVals bs us vs ∧ v ∈ selectUniqueVals bs ds vs
  | bs, us, ds, [], _, h => by cases bs <;> cases us <;> cases ds <;> simp [selectUniqueVals] at h
  | true :: bs, [], _, _ :: vs, _, h => by
    simp [zipAnd, selectUniqueVals, selectUniqueVals_nil_us] at h
  | true :: bs, _ :: _, [], _ :: vs, _, h => by
    simp [zipAnd, selectUniqueVals, selectUniqueVals_nil_us] at h
  | true :: bs, _ :: us, _ :: ds, _ :: vs, v, h => by
    simp only [zipAnd, selectUniqueVals] at h ⊢
    exact selectUniqueVals_zipAnd bs us ds vs v h
  | false :: _, [], _, _ :: _, _, h => by simp [zipAnd, selectUniqueVals, selectUniqueVals_nil_us] at h
  | false :: _, _ :: _, [], _ :: _, _, h => by simp [zipAnd, selectUniqueVals, selectUniqueVals_nil_us] at h
  | false :: bs, u :: us, d :: ds, w :: vs, v, h => by
    cases u <;> cases d <;> simp only [zipAnd, Bool.and_false, Bool.and_true,
      selectUniqueVals, List.mem_cons] at h ⊢
    · exact selectUniqueVals_zipAnd bs us ds vs v h
    · exact ⟨(selectUniqueVals_zipAnd bs us ds vs v h).1, Or.inr (selectUniqueVals_zipAnd bs us ds vs v h).2⟩
    · exact ⟨Or.inr (selectUniqueVals_zipAnd bs us ds vs v h).1, (selectUniqueVals_zipAnd bs us ds vs v h).2⟩
    · rcases h with rfl | h'
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
      · exact ⟨Or.inr (selectUniqueVals_zipAnd bs us ds vs v h').1,
               Or.inr (selectUniqueVals_zipAnd bs us ds vs v h').2⟩
  | [], [], _, _ :: _, _, h => by simp [zipAnd, selectUniqueVals] at h
  | [], _ :: _, [], _ :: _, _, h => by simp [zipAnd, selectUniqueVals] at h
  | [], u :: us, d :: ds, w :: vs, v, h => by
    cases u <;> cases d <;> simp only [zipAnd, Bool.and_false, Bool.and_true,
      selectUniqueVals, List.mem_cons] at h ⊢
    · exact selectUniqueVals_zipAnd [] us ds vs v h
    · exact ⟨(selectUniqueVals_zipAnd [] us ds vs v h).1, Or.inr (selectUniqueVals_zipAnd [] us ds vs v h).2⟩
    · exact ⟨Or.inr (selectUniqueVals_zipAnd [] us ds vs v h).1, (selectUniqueVals_zipAnd [] us ds vs v h).2⟩
    · rcases h with rfl | h'
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
      · exact ⟨Or.inr (selectUniqueVals_zipAnd [] us ds vs v h').1,
               Or.inr (selectUniqueVals_zipAnd [] us ds vs v h').2⟩

private theorem bindAll_entryUnique_mem_deep {ρ : Own.Env} :
    ∀ (ps : List Fir.Var) (vs : List RVal) (bs us : List Bool),
      vs.length = ps.length → ps.Nodup →
      ∀ y, y ∈ Ctx.entryUnique ps bs us →
        ∃ v, (Own.bindAll ρ ps vs).get? y = some v ∧ v ∈ selectUniqueVals bs us vs
  | [], [], _, _, _, _, _, hy => by cases hy
  | [], _ :: _, _, _, hl, _, _, _ => by simp at hl
  | _ :: _, [], _, _, hl, _, _, _ => by simp at hl
  | p :: ps, v :: vs, true :: bs, _ :: us, hl, hn, y, hy =>
    bindAll_entryUnique_mem_deep (ρ := ρ.insert p v) ps vs bs us (by simpa using hl) (List.nodup_cons.mp hn).2 y hy
  | p :: ps, v :: vs, true :: bs, [], hl, hn, y, hy =>
    bindAll_entryUnique_mem_deep (ρ := ρ.insert p v) ps vs bs [] (by simpa using hl) (List.nodup_cons.mp hn).2 y hy
  | p :: ps, v :: vs, false :: bs, true :: us, hl, hn, y, hy => by
    have hnd := List.nodup_cons.mp hn
    simp only [Ctx.entryUnique, List.mem_cons] at hy
    rcases hy with rfl | hy
    · refine ⟨v, ?_, List.mem_cons_self⟩
      simp only [Own.bindAll]
      rw [get_bindAll_untouched _ _ _ _ hnd.1, Src.NatMap.get?_insert_self]
    · obtain ⟨u, hu, hm⟩ :=
        bindAll_entryUnique_mem_deep (ρ := ρ.insert p v) ps vs bs us (by simpa using hl) hnd.2 y hy
      exact ⟨u, hu, List.mem_cons_of_mem _ hm⟩
  | p :: ps, v :: vs, false :: bs, false :: us, hl, hn, y, hy =>
    bindAll_entryUnique_mem_deep (ρ := ρ.insert p v) ps vs bs us (by simpa using hl) (List.nodup_cons.mp hn).2 y hy
  | p :: ps, v :: vs, false :: bs, [], hl, hn, y, hy =>
    bindAll_entryUnique_mem_deep (ρ := ρ.insert p v) ps vs bs [] (by simpa using hl) (List.nodup_cons.mp hn).2 y hy
  | p :: ps, v :: vs, [], true :: us, hl, hn, y, hy => by
    have hnd := List.nodup_cons.mp hn
    simp only [Ctx.entryUnique, List.mem_cons] at hy
    rcases hy with rfl | hy
    · refine ⟨v, ?_, List.mem_cons_self⟩
      simp only [Own.bindAll]
      rw [get_bindAll_untouched _ _ _ _ hnd.1, Src.NatMap.get?_insert_self]
    · obtain ⟨u, hu, hm⟩ :=
        bindAll_entryUnique_mem_deep (ρ := ρ.insert p v) ps vs [] us (by simpa using hl) hnd.2 y hy
      exact ⟨u, hu, List.mem_cons_of_mem _ hm⟩
  | p :: ps, v :: vs, [], false :: us, hl, hn, y, hy =>
    bindAll_entryUnique_mem_deep (ρ := ρ.insert p v) ps vs [] us (by simpa using hl) (List.nodup_cons.mp hn).2 y hy
  | _ :: _, _ :: _, [], [], _, _, _, hy => by cases hy

private theorem bindAll_leaf_mem_deep :
    ∀ (ρ : Own.Env) (ps : List Fir.Var) (vs : List RVal),
      vs.length = ps.length →
      ∀ y v, y ∈ ps → (Own.bindAll ρ ps vs).get? y = some v → v ∈ vs
  | _, [], _, _, _, _, hy, _ => by cases hy
  | ρ, p :: ps, v :: vs, hl, y, u, hy, hu => by
    by_cases htail : y ∈ ps
    · exact List.mem_cons_of_mem _ (bindAll_leaf_mem_deep (ρ.insert p v) ps vs (by simpa using hl) y u htail hu)
    · rcases List.mem_cons.mp hy with rfl | hy'
      · simp only [Own.bindAll] at hu
        rw [get_bindAll_untouched _ _ _ _ htail, Src.NatMap.get?_insert_self] at hu
        cases hu; exact List.mem_cons_self
      · exact absurd hy' htail
  | _, _ :: _, [], hl, _, _, _, _ => by simp at hl

/-- Function entry with full `@borrowed`, `@unique`, `dun`, and `IsoClosed` invariants. -/
theorem deepOwnedState_entry_exact (functions : Signatures) (H : Heap nc) (external : Nat → Nat)
    (params : List Fir.Var) (bs us ds : List Bool) (vs : List RVal) (ws : List Fir.Val)
    (hd : Sem.Forall2 (Proof.Den H) vs ws) (hl : vs.length = params.length)
    (hf : fresh [] params = true) (hb : Balance H external (selectOwnedVals bs vs))
    (hbrw : ∀ v, v ∈ selectBorrowedVals bs vs → ReachableFrom H external v)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (duns : DunSigs := .leaf)
    (retUniq retDun : Bool := false)
    (ctors : List Lam.CtorInfo := []) (K : Lam.Known := {})
    (iso : Nat → Prop := fun _ => False) (strictCtor0 : Bool := true)
    (huniq : ∀ v, v ∈ selectUniqueVals bs us vs →
      UniqVal ctors H external (selectOwnedVals bs vs) v strictCtor0)
    (hdun : ∀ v, v ∈ selectUniqueVals bs (zipAnd us ds) vs →
      DeepUniqVal ctors H external (selectOwnedVals bs vs) v strictCtor0)
    (hisoC : IsoClosed H iso)
    (hisoArgs : ∀ k, iso k → ∀ v, v ∈ vs → v ≠ .loc k)
    (jUniqs : JUniq := .leaf) (jDuns : JDun := .leaf) :
    DeepOwnedState functions H external params (DeepCtx.entryWith params bs us ds)
      (Fir.bindAll .leaf params ws) (Own.bindAll .leaf params vs) (selectOwnedVals bs vs)
      [] .leaf [] [] borrows uniqs duns retUniq retDun ctors K iso .leaf [] jUniqs jDuns strictCtor0 := by
  have hn : params.Nodup := by simpa using fresh_nodup_append List.nodup_nil hf
  have hflat := ownedState_entryFull_exact functions H external params bs us vs ws hd hl hf hb hbrw
    borrows uniqs retUniq ctors K (fun _ => False) strictCtor0 huniq
    (IsoClosed.empty H) (fun _ h => False.elim h) jUniqs
  have hownSub := Ctx.entryOwned_sublist params bs
  have hbrwSub := Ctx.entryBorrowed_sublist params bs
  have htok := Ctx.Tokens.entryWith params bs us hn
  have hdunNodup : (Ctx.entryUnique params bs (zipAnd us ds)).Nodup :=
    hn.sublist (Ctx.entryUnique_sublist params bs (zipAnd us ds))
  have hdunMem : ∀ y, (DeepCtx.entryWith params bs us ds).isDun y = true →
      y ∈ Ctx.entryUnique params bs (zipAnd us ds) := by
    intro y hy
    by_cases hm : y ∈ Ctx.entryUnique params bs (zipAnd us ds)
    · exact hm
    · have hk : (((Ctx.entryUnique params bs (zipAnd us ds)).map (·, ())).map (·.1)).Nodup := by
        simpa [List.map_map, Function.comp_def] using hdunNodup
      have hnone := Src.NatMap.get?_ofList_none hk (k := y) (by simpa [List.map_map, Function.comp_def] using hm)
      simp [DeepCtx.isDun, DeepCtx.entryWith, Src.NatMap.contains, hnone] at hy
  refine ⟨hflat, hisoC, fun k hk y hy hEq => ?_,
    fun _ _ _ hs => by simp [DeepCtx.entryWith, Ctx.entryWith, Src.NatMap.contains, Src.NatMap.get?] at hs,
    fun y hy => ?_, fun y hy => ?_, .nil _ _ _ _, .nil _⟩
  · have hmemP : y ∈ params := by
      simp only [DeepCtx.entryWith, Ctx.avail_eq, Ctx.isImm, Ctx.borrowed_eq, Ctx.entryWith,
        Src.NatMap.contains, Src.NatMap.get?, Option.isSome_none, Bool.false_or, Bool.or_eq_true,
        decide_eq_true_eq] at hy
      rcases hy with (hp | hb') | hpb
      · exact hownSub.subset (htok.mem hp)
      · simp at hb'
      · have hpb' : (Ctx.entryWith params bs us).isPbrw y = true := hpb
        rw [Ctx.pbrw_entryWith us hn] at hpb'
        exact hbrwSub.subset (of_decide_eq_true hpb')
    exact hisoArgs k hk (.loc k) (bindAll_leaf_mem_deep .leaf params vs hl y (.loc k) hmemP hEq) rfl
  · have hm := entryUnique_zipAnd_sub params bs us ds y (hdunMem y hy)
    show (Ctx.entryWith params bs us).isUniq y = true
    rw [Ctx.uniq_entryWith hn]
    exact decide_eq_true hm
  · have hm := hdunMem y hy
    obtain ⟨v, hv, hmv⟩ := bindAll_entryUnique_mem_deep (ρ := .leaf) params vs bs (zipAnd us ds) hl hn y hm
    have hdv := hdun v hmv
    exact ⟨v, hv, ⟨hdv.1.sameRefs (fun k => by simp), hdv.2⟩⟩

/-! ## Section 3: Mutual induction (`deep_eval` / `deep_evalAlts`) -/

/-- Deep-uniqueness induction hypothesis at a fixed clock `k`. -/
def AtClockDeep (F : Fir.Program) (candidate : Src.NatMap Code) (k : Nat)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (duns : DunSigs := .leaf)
    (allowUniqReset : Bool := true) (natCells : Bool := false) : Prop :=
  ∀ {H : Heap natCells} {external : Nat → Nat} {iso : Nat → Prop} {retUniq retDun : Bool}
    {live : List Var} {Γ : DeepCtx} {Δ : JCtx} {jUniqs : JUniq} {jDuns : JDun}
    {ρf : Fir.Env} {ρo : Own.Env} {owned : List RVal} {slots : Src.NatMap RVal} {slotVals : List RVal}
    {lex : Joins} {Jf : List Fir.JEntry} {Jo : List JEntry} (c : Code),
    DeepOwnedState (signatures F) H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs duns retUniq retDun F.ctors F.known iso slots slotVals jUniqs jDuns allowUniqReset →
    scopeOk (signatures F) live (stackArities Jf) (eraseCode c) = true →
    checkDeepCode Δ Γ c borrows uniqs duns retUniq retDun F.ctors F.known jUniqs jDuns
      allowUniqReset natCells = .ok () →
    ResultRelDeep H external iso F.ctors retUniq retDun allowUniqReset
      (Fir.eval F k ρf Jf (eraseCode c))
      (eval { source := F, bodies := candidate, borrows, uniqs } k ρo Jo H c slots)

/-- Accepted bodies under `checkDeepCode` with per-function join masks. -/
def BodiesDeepChecked (F : Fir.Program) (candidate : Src.NatMap Code)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (duns : DunSigs := .leaf)
    (allowUniqReset : Bool := !mapHasEnsureUnique candidate) (natCells : Bool := false) : Prop :=
  ∀ f fd, f < F.size → F.fun? f = some fd → ∃ body jUniqs jDuns, candidate.get? f = some body ∧
    eraseCode body = fd.body ∧
    checkDeepCode .leaf
      (DeepCtx.entryWith (fd.params.map (·.1)) (borrows.getD f [])
        (uniqs.getD f ([], false)).1 (duns.getD f ([], false)).1)
      body borrows uniqs duns (uniqs.getD f ([], false)).2 (duns.getD f ([], false)).2
      F.ctors F.known jUniqs jDuns allowUniqReset natCells = .ok ()

theorem deep_call_of_smaller {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs} {allowUniqReset : Bool} {k : Nat}
    (domain : contractProgramDomain F = true)
    (bodies : BodiesDeepChecked F candidate borrows uniqs duns allowUniqReset nc)
    (ih : ∀ j, j < k → AtClockDeep F candidate j borrows uniqs duns allowUniqReset nc)
    {f : Fir.FunId} (hf : f < F.size) {H : Heap nc} {external : Nat → Nat} {iso : Nat → Prop}
    {vs : List RVal} {ws : List Fir.Val} (hd : Sem.Forall2 (Proof.Den H) vs ws)
    (hb : Balance H external (selectOwnedVals (borrows.getD f []) vs))
    (hbrw : ∀ v, v ∈ selectBorrowedVals (borrows.getD f []) vs → ReachableFrom H external v)
    (huniq : ∀ v, v ∈ selectUniqueVals (borrows.getD f []) (uniqs.getD f ([], false)).1 vs →
      UniqVal F.ctors H external (selectOwnedVals (borrows.getD f []) vs) v allowUniqReset)
    (hdun : ∀ v, v ∈ selectUniqueVals (borrows.getD f [])
        (zipAnd (uniqs.getD f ([], false)).1 (duns.getD f ([], false)).1) vs →
      DeepUniqVal F.ctors H external (selectOwnedVals (borrows.getD f []) vs) v allowUniqReset)
    (hisoC : IsoClosed H iso)
    (hisoArgs : ∀ l, iso l → ∀ v, v ∈ vs → v ≠ .loc l) :
    ResultRelDeep H external iso F.ctors (uniqs.getD f ([], false)).2
      (duns.getD f ([], false)).2 allowUniqReset
      (Fir.evalCall F k f ws)
      (evalCall { source := F, bodies := candidate, borrows, uniqs } k f vs H) := by
  cases hfd : F.fun? f with
  | none =>
    rw [Fir.evalCall_eq, hfd]
    exact .stuck
  | some fd =>
    obtain ⟨body, jUniqs, jDuns, hbody, herase, htyped⟩ := bodies f fd hf hfd
    rw [Fir.evalCall_eq, hfd, evalCall_of _ _ _ hfd hbody]
    simp only [Result.ofOption, Result.bind_ok, Fir.callFun, callFun]
    obtain ⟨_, freshParams, scopeBody⟩ := contractProgramDomain_function domain hf hfd
    by_cases hl : ws.length = fd.params.length
    · have hl' : vs.length = fd.params.length := hd.length.trans hl
      simp only [hl, hl', ↓reduceIte, Sem.later]
      cases k with
      | zero => exact .timeout
      | succ j =>
        have st := deepOwnedState_entry_exact (signatures F) H external (fd.params.map (·.1))
          (borrows.getD f []) (uniqs.getD f ([], false)).1 (duns.getD f ([], false)).1
          vs ws hd (by simpa using hl') freshParams hb hbrw
          borrows uniqs duns (uniqs.getD f ([], false)).2 (duns.getD f ([], false)).2
          F.ctors F.known iso allowUniqReset huniq hdun hisoC hisoArgs jUniqs jDuns
        have := ih j (Nat.lt_succ_self j) body st (by rw [herase]; exact scopeBody) htyped
        rwa [herase] at this
    · have hl' : ¬vs.length = fd.params.length := by rw [hd.length]; exact hl
      simp only [hl, hl', ↓reduceIte]
      exact .stuck

private theorem evalArgs_mem_arg_sim {ρo : Own.Env} :
    ∀ {args : List Arg} {vs : List RVal}, Own.evalArgs ρo args = some vs →
      ∀ v, v ∈ vs → ∃ a, a ∈ args ∧ Own.evalArg ρo a = some v
  | [], _, hev, _, hm => by simp [Own.evalArgs] at hev; subst hev; cases hm
  | a :: as, vs, hev, v, hm => by
    cases ha : Own.evalArg ρo a with
    | none => simp [Own.evalArgs, ha] at hev
    | some v0 =>
      cases has : Own.evalArgs ρo as with
      | none => simp [Own.evalArgs, ha, has] at hev
      | some vs' =>
        have : v0 :: vs' = vs := by simpa [Own.evalArgs, ha, has] using hev
        subst this
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨a, List.mem_cons_self, ha⟩
        · obtain ⟨a', hm'', ha'⟩ := evalArgs_mem_arg_sim has v hm'
          exact ⟨a', List.mem_cons_of_mem _ hm'', ha'⟩

private theorem evalArgs_mem_idx {ρo : Own.Env} :
    ∀ {args : List Arg} {vs : List RVal}, Own.evalArgs ρo args = some vs →
      ∀ v, v ∈ vs → ∃ (i : Nat) (a : Arg), args[i]? = some a ∧ Own.evalArg ρo a = some v
  | [], _, hev, _, hm => by simp [Own.evalArgs] at hev; subst hev; cases hm
  | a :: as, vs, hev, v, hm => by
    cases ha : Own.evalArg ρo a with
    | none => simp [Own.evalArgs, ha] at hev
    | some v0 =>
      cases has : Own.evalArgs ρo as with
      | none => simp [Own.evalArgs, ha, has] at hev
      | some vs' =>
        have : v0 :: vs' = vs := by simpa [Own.evalArgs, ha, has] using hev
        subst this
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨0, a, rfl, ha⟩
        · obtain ⟨i, a', hi, ha'⟩ := evalArgs_mem_idx has v hm'
          exact ⟨i + 1, a', by simpa using hi, ha'⟩

private theorem evalArgs_mem_split_sim {ρo : Own.Env} :
    ∀ (bs : List Bool) (args : List Arg) (vs : List RVal),
      Own.evalArgs ρo args = some vs →
      ∀ v, v ∈ vs →
        v ∈ selectOwnedVals bs vs ∨
        ∃ a, a ∈ (bs.zip args).filterMap (fun p => if p.1 then some p.2 else none) ∧
          Own.evalArg ρo a = some v
  | _, [], _, hev, _, hm => by simp [Own.evalArgs] at hev; subst hev; cases hm
  | [], _ :: _, _, _, _, hm => Or.inl (by rw [selectOwnedVals_nil_left]; exact hm)
  | b :: bs, a :: as, vs, hev, v, hm => by
    cases ha : Own.evalArg ρo a with
    | none => simp [Own.evalArgs, ha] at hev
    | some v0 =>
      cases has : Own.evalArgs ρo as with
      | none => simp [Own.evalArgs, ha, has] at hev
      | some vs' =>
        have : v0 :: vs' = vs := by simpa [Own.evalArgs, ha, has] using hev
        subst this
        cases b with
        | false =>
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact Or.inl List.mem_cons_self
          · rcases evalArgs_mem_split_sim bs as vs' has v hm' with h1 | ⟨a', h2, h3⟩
            · exact Or.inl (List.mem_cons_of_mem _ h1)
            · exact Or.inr ⟨a', by simp [List.zip_cons_cons, h2], h3⟩
        | true =>
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact Or.inr ⟨a, by simp [List.zip_cons_cons], ha⟩
          · rcases evalArgs_mem_split_sim bs as vs' has v hm' with h1 | ⟨a', h2, h3⟩
            · exact Or.inl h1
            · exact Or.inr ⟨a', by simp [List.zip_cons_cons, h2], h3⟩

private theorem checkCallBorrowed_zip_sim {Γ : Ctx} :
    ∀ {bs : List Bool} {args : List Arg},
      Γ.checkCallBorrowed bs args = .ok () →
      ∀ x, Arg.var x ∈ (bs.zip args).filterMap (fun p => if p.1 then some p.2 else none) →
        Γ.borrowable x = true
  | [], _, _, _, hm => by simp at hm
  | _ :: _, [], _, _, hm => by simp at hm
  | false :: bs, _ :: as, h, x, hm => by
    simp only [Ctx.checkCallBorrowed] at h
    simp only [List.zip_cons_cons, List.filterMap_cons, Bool.false_eq_true, ↓reduceIte] at hm
    exact checkCallBorrowed_zip_sim h x hm
  | true :: bs, a :: as, h, x, hm => by
    simp only [List.zip_cons_cons, List.filterMap_cons, ↓reduceIte, List.mem_cons] at hm
    cases a with
    | var y =>
      simp only [Ctx.checkCallBorrowed] at h
      cases hb : Γ.borrowable y with
      | false => simp [hb, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      | true =>
        simp only [hb, ↓reduceIte] at h
        rcases hm with hEq | hm'
        · cases hEq; exact hb
        · exact checkCallBorrowed_zip_sim h x hm'
    | lit _ | erased =>
      simp only [Ctx.checkCallBorrowed] at h
      rcases hm with hEq | hm'
      · cases hEq
      · exact checkCallBorrowed_zip_sim h x hm'

private theorem takeOwnedUniqDunArgs_dunSubUniq :
    ∀ {Γa Γb : DeepCtx} {bs us ds : List Bool} {as : List Arg},
      (∀ z, Γa.isDun z = true → Γa.ctx.isUniq z = true) →
      Γa.takeOwnedUniqDunArgs bs us ds as = .ok Γb →
      ∀ z, Γb.isDun z = true → Γb.ctx.isUniq z = true
  | _, _, _, _, _, [], hsub, h, z, hz => by
    simp only [DeepCtx.takeOwnedUniqDunArgs, Except.ok.injEq] at h; subst h; exact hsub z hz
  | _, _, true :: _, _, _, _ :: _, hsub, h, z, hz => by
    simp only [DeepCtx.takeOwnedUniqDunArgs] at h
    exact takeOwnedUniqDunArgs_dunSubUniq hsub h z hz
  | Γa, Γb, false :: bs, us, ds, a :: as, hsub, h, z, hz => by
    cases a with
    | lit _ | erased =>
      simp only [DeepCtx.takeOwnedUniqDunArgs] at h
      exact takeOwnedUniqDunArgs_dunSubUniq hsub h z hz
    | var z0 =>
      simp only [DeepCtx.takeOwnedUniqDunArgs] at h
      split at h
      · simp [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      · split at h
        · simp [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        · cases htz : Γa.take z0 with
          | error _ => simp [htz, bind, Except.bind] at h
          | ok Γm =>
            simp only [htz, bind, Except.bind] at h
            obtain ⟨htzc, hiz, hniz⟩ := DeepCtx.take_ctx htz
            apply takeOwnedUniqDunArgs_dunSubUniq _ h z hz
            intro y hy
            rcases Ctx.take_ok htzc with ⟨hiz0, hEqM⟩ | ⟨hiz0, _, _, hEqM⟩
            · rw [DeepCtx.isDun, hiz hiz0] at hy; rw [hEqM]; exact hsub y hy
            · rw [DeepCtx.isDun, hniz hiz0] at hy
              obtain ⟨hyne, hyd⟩ := natSet_contains_erase.mp hy
              rw [hEqM]; simp only [Ctx.isUniq, Src.NatMap.contains, Src.NatMap.get?_erase, hyne, ↓reduceIte]
              exact hsub y hyd
  | Γa, Γb, [], us, ds, a :: as, hsub, h, z, hz => by
    cases a with
    | lit _ | erased =>
      simp only [DeepCtx.takeOwnedUniqDunArgs] at h
      exact takeOwnedUniqDunArgs_dunSubUniq hsub h z hz
    | var z0 =>
      simp only [DeepCtx.takeOwnedUniqDunArgs] at h
      split at h
      · simp [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      · split at h
        · simp [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        · cases htz : Γa.take z0 with
          | error _ => simp [htz, bind, Except.bind] at h
          | ok Γm =>
            simp only [htz, bind, Except.bind] at h
            obtain ⟨htzc, hiz, hniz⟩ := DeepCtx.take_ctx htz
            apply takeOwnedUniqDunArgs_dunSubUniq _ h z hz
            intro y hy
            rcases Ctx.take_ok htzc with ⟨hiz0, hEqM⟩ | ⟨hiz0, _, _, hEqM⟩
            · rw [DeepCtx.isDun, hiz hiz0] at hy; rw [hEqM]; exact hsub y hy
            · rw [DeepCtx.isDun, hniz hiz0] at hy
              obtain ⟨hyne, hyd⟩ := natSet_contains_erase.mp hy
              rw [hEqM]; simp only [Ctx.isUniq, Src.NatMap.contains, Src.NatMap.get?_erase, hyne, ↓reduceIte]
              exact hsub y hyd

private theorem clearBorrowedUniqDun_dunSubUniq :
    ∀ (Γ : DeepCtx) (bs : List Bool) (args : List Arg),
      (∀ z, Γ.isDun z = true → Γ.ctx.isUniq z = true) →
      ∀ z, (Γ.clearBorrowedUniqDun bs args).isDun z = true →
        (Γ.clearBorrowedUniqDun bs args).ctx.isUniq z = true
  | Γ, bs, [], hsub, z, hz => by cases bs <;> exact hsub z hz
  | Γ, [], a :: _, hsub, z, hz => by cases a <;> exact hsub z hz
  | Γ, false :: bs, a :: as, hsub, z, hz => by
    have h1 : Γ.clearBorrowedUniqDun (false :: bs) (a :: as) = Γ.clearBorrowedUniqDun bs as := by
      cases a <;> rfl
    rw [h1] at hz ⊢
    exact clearBorrowedUniqDun_dunSubUniq Γ bs as hsub z hz
  | Γ, true :: bs, a :: as, hsub, z, hz => by
    cases a with
    | lit _ | erased => exact clearBorrowedUniqDun_dunSubUniq Γ bs as hsub z hz
    | var x =>
      cases hix : Γ.ctx.isImm x with
      | true =>
        simp only [DeepCtx.clearBorrowedUniqDun, hix, ↓reduceIte] at hz ⊢
        exact clearBorrowedUniqDun_dunSubUniq Γ bs as hsub z hz
      | false =>
        simp only [DeepCtx.clearBorrowedUniqDun, hix, Bool.false_eq_true, ↓reduceIte] at hz ⊢
        apply clearBorrowedUniqDun_dunSubUniq _ bs as _ z hz
        intro y hy
        have h1 := ((DeepCtx.clearNonImmDun_ctx (Γ.clearUniqDun x)).2 y).mp hy
        obtain ⟨hyne, hyd⟩ := natSet_contains_erase.mp h1.2
        simp only [DeepCtx.clearNonImmDun, DeepCtx.clearUniqDun, Ctx.isUniq, Ctx.clearUniq,
          Src.NatMap.contains, Src.NatMap.get?_erase, hyne, ↓reduceIte]
        exact hsub y hyd

private theorem takeOwnedUniqDunArgs_owned_idx :
    ∀ {Γa Γb : DeepCtx} {bs us ds : List Bool} {as : List Arg} {i : Nat} {z : Var},
      Γa.takeOwnedUniqDunArgs bs us ds as = .ok Γb →
      as[i]? = some (.var z) → bs[i]? ≠ some true → Γa.ctx.isImm z = false →
      0 < Γa.ctx.tokens z ∧ Γb.isDun z = false
  | _, _, _, _, _, [], _, _, _, ha, _, _ => by simp at ha
  | Γa, Γb, true :: bs, us, ds, a :: as, i, z, h, ha, hb, hni => by
    cases i with
    | zero => simp at hb
    | succ i' =>
      simp only [DeepCtx.takeOwnedUniqDunArgs] at h
      exact takeOwnedUniqDunArgs_owned_idx h (by simpa using ha) (by simpa using hb) hni
  | Γa, Γb, false :: bs, us, ds, a :: as, i, z, h, ha, hb, hni => by
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha; subst a
      simp only [DeepCtx.takeOwnedUniqDunArgs] at h
      split at h
      · simp [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      · split at h
        · simp [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        · cases htz : Γa.take z with
          | error _ => simp [htz, bind, Except.bind] at h
          | ok Γm =>
            simp only [htz, bind, Except.bind] at h
            obtain ⟨htzc, _, hniz⟩ := DeepCtx.take_ctx htz
            obtain ⟨_, hsubR⟩ := DeepCtx.takeOwnedUniqDunArgs_ctx h
            rcases Ctx.take_ok htzc with ⟨hi, _⟩ | ⟨_, n, hn, _⟩
            · rw [hi] at hni; cases hni
            · refine ⟨by simp [Ctx.tokens_eq, hn], ?_⟩
              cases hbd : Γb.isDun z with
              | false => rfl
              | true =>
                have hm := hsubR z hbd
                rw [DeepCtx.isDun, hniz hni] at hm
                exact absurd (natSet_contains_erase.mp hm).1 (by simp)
    | succ i' =>
      cases a with
      | lit _ | erased =>
        simp only [DeepCtx.takeOwnedUniqDunArgs] at h
        exact takeOwnedUniqDunArgs_owned_idx h (by simpa using ha) (by simpa using hb) hni
      | var z0 =>
        simp only [DeepCtx.takeOwnedUniqDunArgs] at h
        split at h
        · simp [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        · split at h
          · simp [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
          · cases htz : Γa.take z0 with
            | error _ => simp [htz, bind, Except.bind] at h
            | ok Γm =>
              simp only [htz, bind, Except.bind] at h
              obtain ⟨htzc, _, _⟩ := DeepCtx.take_ctx htz
              have hwk := Ctx.take_weaker htzc
              have hniM : Γm.ctx.isImm z = false := by rw [hwk.isImm z]; exact hni
              obtain ⟨htokM, hbd⟩ :=
                takeOwnedUniqDunArgs_owned_idx h (by simpa using ha) (by simpa using hb) hniM
              have hle := hwk.tokens z
              exact ⟨by omega, hbd⟩
  | Γa, Γb, [], us, ds, a :: as, i, z, h, ha, _, hni => by
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha; subst a
      simp only [DeepCtx.takeOwnedUniqDunArgs] at h
      split at h
      · simp [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      · split at h
        · simp [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        · cases htz : Γa.take z with
          | error _ => simp [htz, bind, Except.bind] at h
          | ok Γm =>
            simp only [htz, bind, Except.bind] at h
            obtain ⟨htzc, _, hniz⟩ := DeepCtx.take_ctx htz
            obtain ⟨_, hsubR⟩ := DeepCtx.takeOwnedUniqDunArgs_ctx h
            rcases Ctx.take_ok htzc with ⟨hi, _⟩ | ⟨_, n, hn, _⟩
            · rw [hi] at hni; cases hni
            · refine ⟨by simp [Ctx.tokens_eq, hn], ?_⟩
              cases hbd : Γb.isDun z with
              | false => rfl
              | true =>
                have hm := hsubR z hbd
                rw [DeepCtx.isDun, hniz hni] at hm
                exact absurd (natSet_contains_erase.mp hm).1 (by simp)
    | succ i' =>
      cases a with
      | lit _ | erased =>
        simp only [DeepCtx.takeOwnedUniqDunArgs] at h
        exact takeOwnedUniqDunArgs_owned_idx h (by simpa using ha) (by simp) hni
      | var z0 =>
        simp only [DeepCtx.takeOwnedUniqDunArgs] at h
        split at h
        · simp [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        · split at h
          · simp [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
          · cases htz : Γa.take z0 with
            | error _ => simp [htz, bind, Except.bind] at h
            | ok Γm =>
              simp only [htz, bind, Except.bind] at h
              obtain ⟨htzc, _, _⟩ := DeepCtx.take_ctx htz
              have hwk := Ctx.take_weaker htzc
              have hniM : Γm.ctx.isImm z = false := by rw [hwk.isImm z]; exact hni
              obtain ⟨htokM, hbd⟩ :=
                takeOwnedUniqDunArgs_owned_idx h (by simpa using ha) (by simp) hniM
              have hle := hwk.tokens z
              exact ⟨by omega, hbd⟩

section
set_option linter.unusedSectionVars false
variable {F : Fir.Program} {candidate : Src.NatMap Code}
  {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs} {allowUniqReset : Bool}
  (domain : contractProgramDomain F = true) (pins : BoolPinsOk F)
  (bodies : BodiesDeepChecked F candidate borrows uniqs duns allowUniqReset nc)
variable {k : Nat} (smaller : ∀ j, j < k → AtClockDeep F candidate j borrows uniqs duns allowUniqReset nc)
include domain pins bodies smaller

mutual
theorem deep_eval {H : Heap nc} {external : Nat → Nat} {iso : Nat → Prop} {retUniq retDun : Bool}
    {live : List Var} {Γ : DeepCtx} {Δ : JCtx} {jUniqs : JUniq} {jDuns : JDun}
    {ρf : Fir.Env} {ρo : Own.Env} {owned : List RVal} {slots : Src.NatMap RVal} {slotVals : List RVal}
    {lex : Joins} {Jf : List Fir.JEntry} {Jo : List JEntry} (c : Code)
    (st : DeepOwnedState (signatures F) H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs duns retUniq retDun F.ctors F.known iso slots slotVals jUniqs jDuns allowUniqReset)
    (scope : scopeOk (signatures F) live (stackArities Jf) (eraseCode c) = true)
    (typed : checkDeepCode Δ Γ c borrows uniqs duns retUniq retDun F.ctors F.known
      jUniqs jDuns allowUniqReset nc = .ok ()) :
    ResultRelDeep H external iso F.ctors retUniq retDun allowUniqReset
      (Fir.eval F k ρf Jf (eraseCode c))
      (eval { source := F, bodies := candidate, borrows, uniqs } k ρo Jo H c slots) := by
  match c with
  | .act (.inc x n) c' =>
    obtain ⟨Γ', hc, typed'⟩ := checkDeepCode_inc typed
    obtain ⟨H', owned', hact, st', hreach, hiso⟩ := deep_inc_step st hc
    rw [eval_act, hact, Result.bind_ok]
    exact (deep_eval c' st' scope typed').preheap hreach hiso
  | .act (.dec x) c' =>
    obtain ⟨Γ', hc, typed'⟩ := checkDeepCode_dec typed
    obtain ⟨H', owned', hact, st', hreach, hiso⟩ := deep_dec_step st hc
    rw [eval_act, hact, Result.bind_ok]
    exact (deep_eval c' st' scope typed').preheap hreach hiso
  | .reset s x ctor fields uniq c' =>
    obtain ⟨hallow, Γ', hreset, typed'⟩ := checkDeepCode_reset typed
    obtain ⟨sv, H', owned', slotVals', hev, st', hreach, hiso⟩ := deep_reset_step st hreset hallow
    rw [eval_reset, hev, Result.bind_ok]
    exact (deep_eval c' st' scope typed').preheap hreach hiso
  | .reuse x s ctor args uniq c' =>
    have parts : x ∉ live ∧ rhsIn (signatures F) live (.ctor ctor args) = true ∧
        scopeOk (signatures F) (live ++ [x]) (stackArities Jf) (eraseCode c') = true := by
      simpa [eraseCode, scopeOk, Bool.and_eq_true, and_assoc] using scope
    obtain ⟨hx, _, hc'⟩ := parts
    obtain ⟨Γ', hreuse, typed'⟩ := checkDeepCode_reuse typed
    show ResultRelDeep H external iso F.ctors retUniq retDun allowUniqReset
      (Fir.eval F k ρf Jf (.bind x (.ctor ctor args) (eraseCode c'))) _
    rw [Fir.eval_bindRhs F k ρf Jf x (.ctor ctor args) (eraseCode c') (fun _ _ h => by cases h)]
    rcases fir_rhs_pure F ρf (.ctor ctor args) with hstuck | ⟨w, hw⟩
    · rw [hstuck]; exact .stuck
    · obtain ⟨sv, v, H', owned', slotVals', hsv, hev, st', hreach, hiso⟩ :=
        deep_reuse_step st hx hreuse hw
      rw [hw, Result.bind_ok, eval_reuse, hsv, Result.ofOption, Result.bind_ok, hev, Result.bind_ok]
      exact (deep_eval c' st' hc' typed').preheap hreach hiso
  | .dropSlot s c' =>
    obtain ⟨Γ', hdrop, typed'⟩ := checkDeepCode_dropSlot typed
    obtain ⟨sv, H', slotVals', hsv, hev, st', hreach, hiso⟩ := deep_dropSlot_step st hdrop
    rw [eval_dropSlot, hsv, Result.ofOption, Result.bind_ok, hev, Result.bind_ok]
    exact (deep_eval c' st' scope typed').preheap hreach hiso
  | .ensureUnique dst src c' =>
    have parts : dst ∉ live ∧ rhsIn (signatures F) live (.arg (.var src)) = true ∧
        scopeOk (signatures F) (live ++ [dst]) (stackArities Jf) (eraseCode c') = true := by
      simpa [eraseCode, scopeOk, Bool.and_eq_true, and_assoc] using scope
    obtain ⟨hdst, _, hc'⟩ := parts
    obtain ⟨hallow, Γ', heu, typed'⟩ := checkDeepCode_ensureUnique typed
    obtain ⟨w, v, H', owned', hfir, hev, st', hreach, hiso⟩ := deep_ensureUnique_step st hdst heu hallow
    show ResultRelDeep H external iso F.ctors retUniq retDun allowUniqReset
      (Fir.eval F k ρf Jf (.bind dst (.arg (.var src)) (eraseCode c'))) _
    rw [Fir.eval_bindRhs F k ρf Jf dst (.arg (.var src)) (eraseCode c') (fun _ _ h => by cases h),
      hfir, Result.bind_ok, eval_ensureUnique, hev, Result.bind_ok]
    exact (deep_eval c' st' hc' typed').preheap hreach hiso
  | .bind x r c' =>
    have parts : x ∉ live ∧ rhsIn (signatures F) live r = true ∧
        scopeOk (signatures F) (live ++ [x]) (stackArities Jf) (eraseCode c') = true := by
      simpa [eraseCode, scopeOk, Bool.and_eq_true, and_assoc] using scope
    obtain ⟨hx, hr, hc'⟩ := parts
    obtain ⟨Γ', hbs, typed'⟩ := checkDeepCode_bindStep typed
    by_cases call : ∃ f args, r = .call f args
    · obtain ⟨f, args, rfl⟩ := call
      have hs : (signatures F).lookup f = some args.length ∧ args.all (argIn live) = true := by
        simpa [rhsIn, Bool.and_eq_true] using hr
      obtain ⟨fd, hf, _, _⟩ := signatures_lookup hs.1
      let bs := borrows.getD f []
      let us := (uniqs.getD f ([], false)).1
      let retU := (uniqs.getD f ([], false)).2
      let ds := (duns.getD f ([], false)).1
      let retD := (duns.getD f ([], false)).2
      have hbc : Γ.bindStepDeep x (.call f args) borrows uniqs duns F.ctors nc = .ok Γ' := hbs
      simp only [DeepCtx.bindStepDeep] at hbc
      obtain ⟨Γ₁, ht, hbc'⟩ := except_bind_ok hbc
      obtain ⟨⟨⟩, hchk, hΓ⟩ := except_bind_ok hbc'
      have hΓ := except_pure_ok hΓ
      subst hΓ
      obtain ⟨htC, hsub1D⟩ := DeepCtx.takeOwnedUniqDunArgs_ctx ht
      obtain ⟨hclrCtx, hclrSubD, hclrBrw⟩ := DeepCtx.clearBorrowedUniqDun_ctx Γ₁ bs args
      let Γ₂ : DeepCtx := (Γ₁.clearBorrowedUniqDun bs args).release
      have hΓ₂ctx : Γ₂.ctx = (Γ₁.ctx.clearBorrowedUniq bs args).release := by
        simp only [Γ₂, DeepCtx.release, hclrCtx]
      obtain ⟨vs, ws, owned₁, hvs, hws, hds, inv₁, hs₁, hw₁, hbrw, huniq, havArgs⟩ :=
        takeOwnedUniqueArgs_call_sem st.flat htC hchk
      have hle₁ : ∀ l, refsIn l owned₁ ≤ refsIn l owned := fun l => by
        have := hs₁ l; rw [refsIn_append] at this; omega
      have hwkClr := Ctx.clearBorrowedUniq_weaker Γ₁.ctx bs args
      have hownClr := Ctx.clearBorrowedUniq_own Γ₁.ctx bs args
      obtain ⟨toks₁, htok₁, hroots₁⟩ := inv₁.roots
      have hrootsClr : ∃ toks, Ctx.Tokens (Γ₁.ctx.clearBorrowedUniq bs args) toks ∧ EnvRoots ρo toks owned₁ :=
        ⟨toks₁, htok₁.same hownClr.1 hownClr.2, hroots₁⟩
      have pre₁ := st.flat.pre.weaker (hwkClr.trans hw₁) hrootsClr hle₁
      have pre₂ := pre₁.release
      have hbal_call : Balance H (holdRoots external (owned₁ ++ slotVals)) (selectOwnedVals bs vs) := by
        apply balance_hold.mp
        refine SameRefs.balance ?_ st.flat.counts
        intro l; simp only [refsIn_append, hs₁ l]; dsimp only [bs]; omega
      -- Deep-unique preconditions for the callee's `(zipAnd us ds)` parameters.
      have hdunCall : ∀ v, v ∈ selectUniqueVals bs (zipAnd us ds) vs →
          DeepUniqVal F.ctors H (holdRoots external (owned₁ ++ slotVals))
            (selectOwnedVals bs vs) v allowUniqReset := by
        intro v hv
        obtain ⟨hvU, hvD⟩ := selectUniqueVals_zipAnd bs us ds vs v hv
        have huCall := huniq v hvU
        have hd0 := takeOwnedUniqDunArgs_deepUniq st.dunOk hvs ht v hvD
        refine ⟨huCall, fun q hrq => ?_⟩
        obtain ⟨bq, hcq, hextq, hleaf⟩ := hd0.2 q hrq
        refine ⟨bq, hcq, ?_, hleaf⟩
        simp only [holdRoots]
        cases hrq with
        | root hvEq =>
          subst hvEq
          obtain ⟨_, _, hextCall, _, _⟩ := huCall
          exact hextCall
        | @step p rc' m' bp' _ _ hcp' hmq' =>
          have hbalQ := st.flat.counts q
          have hdynQ : dynCount H q = 1 := by simp [dynCount, hcq]
          have hposE : 0 < edgeCount H q := by
            have h1 := refsIn_fields_le hcp' q
            have h2 := refsIn_pos hmq'
            omega
          have hleQ := hle₁ q
          rw [refsIn_append] at hbalQ ⊢
          omega
      -- Callee isolation set: `st.localIso (fun y => Γ₂.isDun y = true) ∪ pre₂.localPriv`.
      let keepDun : Var → Prop := fun y => Γ₂.isDun y = true
      let isoC : Nat → Prop := fun l => st.localIso keepDun l ∨ pre₂.localPriv l
      have hisoC_closed : IsoClosed H isoC :=
        IsoClosed.union (st.localIso_closed keepDun)
          pre₂.localPriv_closed
      -- Every argument `v ∈ vs` avoids `isoC`.
      have hprivArgs : ∀ l, pre₂.localPriv l → ∀ v, v ∈ vs → v ≠ .loc l := by
        intro l hl v hv hEq; subst hEq
        rcases hl with hp | ⟨s, cls, u, hrs, hsl⟩ | ⟨z, huz, hiz, hvz⟩ | ⟨z, vz, _, hzd, hzi, hvz, hrz⟩
        · exact False.elim hp
        · rcases evalArgs_mem_split_sim bs args vs hvs (.loc l) hv with hownV | ⟨a, hma, ha⟩
          · obtain ⟨skeys, hsk, hsroots⟩ := st.flat.slotRoots
            have hrs0 : Γ.ctx.rset.get? s = some (cls, u) := by
              rw [← (hwkClr.trans hw₁).rset]; exact hrs
            obtain ⟨sv, hsv, hcase⟩ := st.flat.rsetOk s cls u hrs0
            have : sv = .loc l := Option.some.inj (hsv.symm.trans hsl); subst this
            rcases hcase with ⟨hc0, _⟩ | ⟨_, _, hEq', _, _, _, _, _, hrefsL⟩
            · cases hc0
            · cases hEq'
              have hmS : RVal.loc l ∈ slotVals :=
                hsroots.member ((hsk.mem s).mpr (by simp [Src.NatMap.contains, hrs0])) hsv
              have hp1 := refsIn_pos hmS
              have hp2 := refsIn_pos hownV
              rw [refsIn_append, hs₁ l, refsIn_append] at hrefsL; dsimp only [bs] at hp2; omega
          · cases a with
            | lit _ | erased => simp [Own.evalArg] at ha
            | var y =>
              have hbrwY := checkCallBorrowed_zip_sim hchk y hma
              obtain ⟨skeys, hsk, hsroots⟩ := st.flat.slotRoots
              have hrs0 : Γ.ctx.rset.get? s = some (cls, u) := by
                rw [← (hwkClr.trans hw₁).rset]; exact hrs
              obtain ⟨sv, hsv, hcase⟩ := st.flat.rsetOk s cls u hrs0
              have : sv = .loc l := Option.some.inj (hsv.symm.trans hsl); subst this
              rcases hcase with ⟨hc0, _⟩ | ⟨_, _, hEq', _, _, _, hextL, hedgeL, hrefsL⟩
              · cases hc0
              · cases hEq'
                have hmS : RVal.loc l ∈ slotVals :=
                  hsroots.member ((hsk.mem s).mpr (by simp [Src.NatMap.contains, hrs0])) hsv
                have hpS := refsIn_pos hmS
                simp only [Ctx.borrowable_eq, Bool.or_eq_true, decide_eq_true_eq] at hbrwY
                rcases hbrwY with (hi | hpb) | htk
                · obtain ⟨u', hu', himm⟩ := st.flat.immOk y (by rw [← hw₁.isImm y]; exact hi)
                  have : u' = .loc l := Option.some.inj (hu'.symm.trans ha); subst this
                  exact himm l rfl
                · obtain ⟨u', hu', hreach⟩ := st.flat.pbrwOk y (by rw [← hw₁.isPbrw y]; exact hpb)
                  have : u' = .loc l := Option.some.inj (hu'.symm.trans ha); subst this
                  exact ReachableFrom.not_of_zero hextL hedgeL hreach
                · have hpO := refsIn_pos (hroots₁.member (htok₁.mem htk) ha)
                  rw [refsIn_append, hs₁ l, refsIn_append] at hrefsL; omega
        · rcases evalArgs_mem_split_sim bs args vs hvs (.loc l) hv with hownV | ⟨a, hma, ha⟩
          · obtain ⟨hmeta, v', hv', hvu⟩ := pre₂.uniqOk z huz
            have : v' = .loc l := Option.some.inj (hv'.symm.trans hvz); subst this
            obtain ⟨_, _, _, _, hrefsL⟩ := hvu
            have hrefs0 : refsIn l (owned ++ slotVals) = 1 := by
              obtain ⟨_, v0, hv0, hvu0⟩ := st.flat.uniqOk z ((hwkClr.trans hw₁).isUniq z huz)
              have : v0 = .loc l := Option.some.inj (hv0.symm.trans hvz); subst this
              obtain ⟨_, _, _, _, hr0⟩ := hvu0; exact hr0
            have hp1 := refsIn_pos hownV
            rw [refsIn_append, hs₁ l, refsIn_append] at hrefs0
            rw [refsIn_append] at hrefsL; dsimp only [bs] at hp1; omega
          · cases a with
            | lit _ | erased => simp [Own.evalArg] at ha
            | var y =>
              have hneYZ : y ≠ z := fun hEq => by
                subst hEq
                exact Ctx.clearBorrowedUniq_avoids Γ₁.ctx bs args huz hiz (.var y) hma rfl
              have hbrwY := checkCallBorrowed_zip_sim hchk y hma
              obtain ⟨hmeta, v', hv', hvu⟩ := pre₂.uniqOk z huz
              have : v' = .loc l := Option.some.inj (hv'.symm.trans hvz); subst this
              obtain ⟨_, _, hextL, hedgeL, hrefsL⟩ := hvu
              simp only [Ctx.borrowable_eq, Bool.or_eq_true, decide_eq_true_eq] at hbrwY
              rcases hbrwY with (hi | hpb) | htk
              · obtain ⟨u', hu', himm⟩ := st.flat.immOk y (by rw [← hw₁.isImm y]; exact hi)
                have : u' = .loc l := Option.some.inj (hu'.symm.trans ha); subst this
                exact himm l rfl
              · obtain ⟨u', hu', hreach⟩ := st.flat.pbrwOk y (by rw [← hw₁.isPbrw y]; exact hpb)
                have : u' = .loc l := Option.some.inj (hu'.symm.trans ha); subst this
                exact ReachableFrom.not_of_zero hextL hedgeL hreach
              · have hyMem : y ∈ toks₁ := htok₁.mem htk
                have hzTok : Γ₁.ctx.tokens z = 1 := by
                  have h1 := (hmeta hiz).1
                  change (Γ₁.ctx.clearBorrowedUniq bs args).tokens z = 1 at h1
                  rw [Ctx.tokens_eq, hownClr.1] at h1; exact h1
                have hzMem : z ∈ toks₁ := htok₁.mem (by omega)
                have h2 := envRoots_distinct_ne hroots₁ hneYZ hyMem hzMem ha hvz
                rw [refsIn_append] at hrefsL; omega
        · have hzd₁ : (Γ₁.ctx.clearBorrowedUniq bs args).isDun z = true := hzd
          have hzi₁ : (Γ₁.ctx.clearBorrowedUniq bs args).isImm z = false := hzi
          rcases evalArgs_mem_split_sim bs args vs hvs (.loc l) hv with hownV | ⟨a, hma, ha⟩
          · exact st.flat.callArg_avoid_dun (hwkClr.trans hw₁) (htok₁.same hownClr.1 hownClr.2)
              hroots₁ (fun k => by have := hs₁ k; rw [refsIn_append] at this; exact this)
              hzd₁ hzi₁ hvz hrz hownV
          · cases a with
            | lit _ | erased => simp [Own.evalArg] at ha
            | var y =>
              have hiy := Ctx.clearBorrowedUniq_dun_imm Γ₁.ctx bs args hzd₁ hzi₁ y hma
              obtain ⟨u', hu', himm⟩ := st.flat.immOk y (by rw [← hw₁.isImm y]; exact hiy)
              have : u' = .loc l := Option.some.inj (hu'.symm.trans ha); subst this
              exact himm l rfl
      have hisoC_args : ∀ l, isoC l → ∀ v, v ∈ vs → v ≠ .loc l := by
        intro l hl v hv hEq; subst hEq
        rcases hl with hloc | hpriv
        · rcases hloc with hp | ⟨s, cls, u, hrs, hsl⟩ | ⟨y, vy, hky, hyd, hni, hvy, hrl⟩
          · obtain ⟨a, hma, ha⟩ := evalArgs_mem_arg_sim hvs (.loc l) hv
            cases a with
            | lit _ | erased => simp [Own.evalArg] at ha
            | var z => exact st.isoNoVar l hp z (havArgs z hma) ha
          · obtain ⟨a, hma, ha⟩ := evalArgs_mem_arg_sim hvs (.loc l) hv
            cases a with
            | lit _ | erased => simp [Own.evalArg] at ha
            | var z => exact st.avail_avoid_slot hrs hsl z (havArgs z hma) ha
          · obtain ⟨i, a, hiA, ha⟩ := evalArgs_mem_idx hvs (.loc l) hv
            cases a with
            | lit _ | erased => simp [Own.evalArg] at ha
            | var z =>
              cases hbsi : bs[i]? with
              | some b =>
                cases b with
                | true =>
                  have hex : ∃ y', (Γ₁.clearBorrowedUniqDun bs args).isDun y' = true ∧
                      (Γ₁.clearBorrowedUniqDun bs args).ctx.isImm y' = false := by
                    refine ⟨y, hky, ?_⟩
                    rw [hclrCtx, hwkClr.isImm y, hw₁.isImm y]; exact hni
                  have hiz1 : Γ₁.ctx.isImm z = true := hclrBrw hex i (.var z) hbsi hiA
                  have hiz0 : Γ.ctx.isImm z = true := by rw [← hw₁.isImm z]; exact hiz1
                  obtain ⟨vz, hvz, himmZ⟩ := st.flat.immOk z hiz0
                  have : vz = .loc l := Option.some.inj (hvz.symm.trans ha); subst vz
                  exact himmZ l rfl
                | false =>
                  cases hiz0 : Γ.ctx.isImm z with
                  | true =>
                    obtain ⟨vz, hvz, himmZ⟩ := st.flat.immOk z hiz0
                    have : vz = .loc l := Option.some.inj (hvz.symm.trans ha); subst vz
                    exact himmZ l rfl
                  | false =>
                    obtain ⟨htokZ, hbdF⟩ := takeOwnedUniqDunArgs_owned_idx ht hiA (by dsimp only [bs] at hbsi; simp [hbsi]) hiz0
                    have hy1 : Γ₁.isDun y = true := hclrSubD y hky
                    have hneYZ : y ≠ z := fun he => by subst he; rw [hy1] at hbdF; cases hbdF
                    exact st.tok_avoid_dun hneYZ htokZ ha hyd hni hvy l hrl rfl
              | none =>
                cases hiz0 : Γ.ctx.isImm z with
                | true =>
                  obtain ⟨vz, hvz, himmZ⟩ := st.flat.immOk z hiz0
                  have : vz = .loc l := Option.some.inj (hvz.symm.trans ha); subst vz
                  exact himmZ l rfl
                | false =>
                  obtain ⟨htokZ, hbdF⟩ := takeOwnedUniqDunArgs_owned_idx ht hiA (by dsimp only [bs] at hbsi; simp [hbsi]) hiz0
                  have hy1 : Γ₁.isDun y = true := hclrSubD y hky
                  have hneYZ : y ≠ z := fun he => by subst he; rw [hy1] at hbdF; cases hbdF
                  exact st.tok_avoid_dun hneYZ htokZ ha hyd hni hvy l hrl rfl
        · exact hprivArgs l hpriv (.loc l) hv rfl
      have hcall := deep_call_of_smaller domain bodies smaller hf hds hbal_call hbrw huniq
        hdunCall hisoC_closed hisoC_args
      show ResultRelDeep H external iso F.ctors retUniq retDun allowUniqReset
        (Fir.eval F k ρf Jf (.bind x (.call f args) (eraseCode c'))) _
      rw [Fir.eval_bindCall, hws, eval_bindCall, hvs]
      simp only [Result.ofOption, Result.bind_ok]
      apply ResultRelDeep.bind_frame (fun _ h => Or.inl (Or.inl h)) hcall
      intro w v H' hd' hb' _ hreach' hisoP' hisoC' hretNoIso' hretU' hretD'
      have hpriv' : PrivPreserved H H' pre₂.localPriv := fun l hl =>
        ⟨(hisoP' l (Or.inr hl)).1, (hisoP' l (Or.inr hl)).2⟩
      have pre₃ := pre₂.call (release_borrowed pre₁.epochs) hreach' hpriv'
      have hbal_after : Balance H' external ((v :: owned₁) ++ slotVals) := by
        have hr' := balance_resume hb'
        refine SameRefs.balance ?_ hr'
        intro l; simp only [List.cons_append, refsIn_append, refsIn]; omega
      have hretNoPriv' : ∀ l, pre₂.localPriv l → v ≠ .loc l := fun l hl => hretNoIso' l (Or.inr hl)
      have hsub1U := takeOwnedUniqDunArgs_dunSubUniq st.dunSubUniq ht
      have hsub2U : ∀ y, Γ₂.isDun y = true → Γ₂.ctx.isUniq y = true :=
        clearBorrowedUniqDun_dunSubUniq Γ₁ bs args hsub1U
      -- Helper to build `DeepOwnedState` from `flat'`, `hsub'`, and `hvDun`
      have buildState : ∀ (flat' : OwnedState (signatures F) H' external (live ++ [x])
          (if retU && retD then Γ₂.addDunOwn x else if retU then Γ₂.addUniqOwn x else Γ₂.addOwn x 1).ctx
          (ρf.insert x w) (ρo.insert x v) (v :: owned₁) [] .leaf [] []
          borrows uniqs retUniq F.ctors F.known (fun _ => False) slots slotVals jUniqs allowUniqReset),
          (retU = true → retD = true →
            DeepUniqVal F.ctors H' external ((v :: owned₁) ++ slotVals) v allowUniqReset) →
          DeepOwnedState (signatures F) H' external (live ++ [x])
            (if retU && retD then Γ₂.addDunOwn x else if retU then Γ₂.addUniqOwn x else Γ₂.addOwn x 1)
            (ρf.insert x w) (ρo.insert x v) (v :: owned₁) lex Δ Jf Jo
            borrows uniqs duns retUniq retDun F.ctors F.known iso slots slotVals
            jUniqs jDuns allowUniqReset := by
        intro flat' hvDun'
        let Γres := if retU && retD then Γ₂.addDunOwn x else if retU then Γ₂.addUniqOwn x else Γ₂.addOwn x 1
        have hsub' : ∀ y, Γres.isDun y = true → Γres.ctx.isUniq y = true := by
          intro y hy
          cases hru : retU <;> cases hrd : retD <;>
            simp only [Γres, hru, hrd, Bool.and_true, Bool.and_false, ↓reduceIte,
              Bool.false_eq_true] at hy ⊢
          · exact hsub2U y hy
          · exact hsub2U y hy
          · by_cases hyx : y = x
            · subst y; simp [DeepCtx.addUniqOwn, Ctx.isUniq, Ctx.addUniqOwn, Src.NatSet.insert,
                Src.NatMap.contains, Src.NatMap.get?_insert]
            · simp only [DeepCtx.addUniqOwn, Ctx.isUniq, Ctx.addUniqOwn, Src.NatSet.insert,
                Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hyx]
              exact hsub2U y hy
          · by_cases hyx : y = x
            · subst y; simp [DeepCtx.addDunOwn, Ctx.isUniq, Ctx.addUniqOwn, Src.NatSet.insert,
                Src.NatMap.contains, Src.NatMap.get?_insert]
            · simp only [DeepCtx.isDun, DeepCtx.addDunOwn, Src.NatSet.insert, Src.NatMap.contains,
                Src.NatMap.get?_insert_ne _ _ hyx] at hy
              simp only [DeepCtx.addDunOwn, Ctx.isUniq, Ctx.addUniqOwn, Src.NatSet.insert,
                Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hyx]
              exact hsub2U y hy
        have hdun' : ∀ y, Γres.isDun y = true →
            ∃ u, (ρo.insert x v).get? y = some u ∧
              DeepUniqVal F.ctors H' external ((v :: owned₁) ++ slotVals) u allowUniqReset := by
          apply st.transportDun keepDun flat' (hisoP'.mono (fun _ h => Or.inl h)) hsub'
          intro y hyd hnim
          by_cases hyx : y = x
          · subst y; right
            refine ⟨v, Src.NatMap.get?_insert_self .., ?_⟩
            cases hru : retU with
            | false =>
              simp only [hru, Bool.false_and, Bool.false_eq_true, ↓reduceIte, DeepCtx.addOwn] at hyd
              have hx0 := hsub1D x (hclrSubD x hyd)
              rw [st.not_isDun_of_fresh hx] at hx0; cases hx0
            | true =>
              cases hrd : retD with
              | true => exact hvDun' hru hrd
              | false =>
                simp only [hru, hrd, Bool.and_false, Bool.false_eq_true, ↓reduceIte, DeepCtx.addUniqOwn] at hyd
                have hx0 := hsub1D x (hclrSubD x hyd)
                rw [st.not_isDun_of_fresh hx] at hx0; cases hx0
          · left
            have hy2 : Γ₂.isDun y = true := by
              cases hru : retU <;> cases hrd : retD <;>
                simp only [hru, hrd, Bool.and_true, Bool.and_false,
                  Bool.false_eq_true, ↓reduceIte, DeepCtx.addOwn, DeepCtx.addUniqOwn] at hyd
              · exact hyd
              · exact hyd
              · exact hyd
              · simpa [DeepCtx.isDun, DeepCtx.addDunOwn, Src.NatSet.insert, Src.NatMap.contains,
                  Src.NatMap.get?_insert_ne _ _ hyx] using hyd
            have hnim2 : Γ₂.ctx.isImm y = false := by
              cases hru : retU <;> cases hrd : retD <;>
                simp only [hru, hrd, Bool.and_true, Bool.and_false,
                  Bool.false_eq_true, ↓reduceIte] at hnim <;> exact hnim
            have hnim0 : Γ.ctx.isImm y = false := by
              rw [hΓ₂ctx] at hnim2
              exact (hw₁.isImm y).symm.trans ((hwkClr.isImm y).symm.trans hnim2)
            exact ⟨hy2, hsub1D y (hclrSubD y hy2), hnim0, Src.NatMap.get?_insert_ne _ _ hyx⟩
        have hiso0' : IsoClosed H' iso := by
          refine ⟨fun l hl => ?_, fun p rc' m' bp' hnp hcp l hl => ?_⟩
          · have := hisoC'.1 l (Or.inl (Or.inl hl)); exact this
          · have hpresL := hisoP' l (Or.inl (Or.inl hl))
            by_cases hpC : isoC p
            · have hcp0 := (hisoP' p hpC).1.symm.trans hcp
              exact st.isoClosed.2 p rc' m' bp' hnp hcp0 l hl
            · exact hisoC'.2 p rc' m' bp' hpC hcp l (Or.inl (Or.inl hl))
        have hrsetEq : Γres.ctx.rset = Γ.ctx.rset := by
          have h2 : Γ₂.ctx.rset = Γ.ctx.rset := by rw [hΓ₂ctx]; exact (hwkClr.trans hw₁).rset
          cases hru : retU <;> cases hrd : retD <;>
            simp only [Γres, hru, hrd, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
              DeepCtx.addDunOwn, DeepCtx.addUniqOwn, DeepCtx.addOwn, Ctx.addUniqOwn, Ctx.addOwn] <;> exact h2
        have hpbrwEq : Γres.ctx.pbrw = Γ.ctx.pbrw := by
          have h2 : Γ₂.ctx.pbrw = Γ.ctx.pbrw := by rw [hΓ₂ctx]; exact (hwkClr.trans hw₁).pbrw
          cases hru : retU <;> cases hrd : retD <;>
            simp only [Γres, hru, hrd, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
              DeepCtx.addDunOwn, DeepCtx.addUniqOwn, DeepCtx.addOwn, Ctx.addUniqOwn, Ctx.addOwn] <;> exact h2
        refine ⟨flat', hiso0', fun l hl y hy => ?_,
          fun l hl s hs => st.isoNoSlot l hl s (by rw [← hrsetEq]; exact hs),
          hsub', hdun', by rw [hpbrwEq]; exact st.stack.bind x v w hx, st.scope.bind x⟩
        by_cases hyx : y = x
        · subst y; rw [Src.NatMap.get?_insert_self]
          intro h; exact hretNoIso' l (Or.inl (Or.inl hl)) (Option.some.inj h)
        · rw [Src.NatMap.get?_insert_ne _ _ hyx]
          apply st.isoNoVar l hl y
          apply (hwkClr.trans hw₁).avail
          have hav2 : Γ₂.ctx.avail y = true := by
            cases hru : retU <;> cases hrd : retD <;>
              simp only [hru, hrd, Bool.and_true, Bool.and_false,
                Bool.false_eq_true, ↓reduceIte, DeepCtx.addDunOwn, DeepCtx.addUniqOwn, DeepCtx.addOwn,
                Ctx.avail_eq, Ctx.isImm, Ctx.tokens_eq, Ctx.borrowed_eq, Ctx.isPbrw,
                Ctx.addUniqOwn, Ctx.addOwn, Src.NatMap.get?_insert_ne _ _ hyx] at hy ⊢ <;> exact hy
          rw [hΓ₂ctx] at hav2
          have he1 : ∀ z e, (Γ₁.ctx.clearBorrowedUniq bs args).brw.get? z = some e →
              e ≤ (Γ₁.ctx.clearBorrowedUniq bs args).epoch := fun z e hz => by
            rw [(hwkClr.trans hw₁).epoch]
            exact st.flat.epochs z e (by rw [← (hwkClr.trans hw₁).brw]; exact hz)
          simp only [Ctx.avail_eq, Ctx.isImm, Ctx.tokens_eq, Ctx.borrowed_eq, Ctx.isPbrw,
            Ctx.release, Bool.or_eq_true] at hav2 ⊢
          rcases hav2 with ((hi | htk) | hb) | hpb
          · exact Or.inl (Or.inl (Or.inl hi))
          · exact Or.inl (Or.inl (Or.inr htk))
          · have := he1 y ((Γ₁.ctx.clearBorrowedUniq bs args).epoch + 1) (eq_of_beq hb); omega
          · exact Or.inr hpb
      cases hru : retU with
      | true =>
        have hvU : UniqVal F.ctors H' external ((v :: owned₁) ++ slotVals) v allowUniqReset := by
          have hvU0 := hretU' hru
          cases v with
          | lit _ | erased => trivial
          | ctor0 c => exact hvU0
          | loc l =>
            obtain ⟨b, hc, hextH, hedge, _⟩ := hvU0
            simp only [holdRoots, refsIn_append] at hextH
            exact ⟨b, hc, by omega, hedge,
              by simp only [List.cons_append, refsIn_append, refsIn, ↓reduceIte]; omega⟩
        have hflat0 := pre₃.bindUniqOwned hx hd' hbal_after hvU
          (fun l hl => hretNoPriv' l (pre₂.localPrivK_of_privPreserved pre₃ hpriv' hl))
        have hctxMatch : (if retU && retD then Γ₂.addDunOwn x else if retU then Γ₂.addUniqOwn x else Γ₂.addOwn x 1).ctx =
            (Γ₁.ctx.clearBorrowedUniq bs args).release.addUniqOwn x := by
          rw [hru]; cases retD <;> simp [DeepCtx.addDunOwn, DeepCtx.addUniqOwn, hΓ₂ctx]
        have hflat' : OwnedState (signatures F) H' external (live ++ [x])
            (if retU && retD then Γ₂.addDunOwn x else if retU then Γ₂.addUniqOwn x else Γ₂.addOwn x 1).ctx
            (ρf.insert x w) (ρo.insert x v) (v :: owned₁) [] .leaf [] []
            borrows uniqs retUniq F.ctors F.known (fun _ => False) slots slotVals jUniqs allowUniqReset := by
          rw [hctxMatch]; exact hflat0
        have st' := buildState hflat' (fun _ hrd => by
          have hdR := hretD' hrd
          refine ⟨hvU, fun q hrq => ?_⟩
          obtain ⟨bq, hcq, hextH, hleaf⟩ := hdR.2 q hrq
          simp only [holdRoots] at hextH
          exact ⟨bq, hcq, by omega, hleaf⟩)
        exact deep_eval c' st' hc' typed'
      | false =>
        have hflat0 := pre₃.bindOwned hx hd' hbal_after
          (fun l hl => hretNoPriv' l (pre₂.localPrivK_of_privPreserved pre₃ hpriv' hl))
        have hctxMatch : (if retU && retD then Γ₂.addDunOwn x else if retU then Γ₂.addUniqOwn x else Γ₂.addOwn x 1).ctx =
            (Γ₁.ctx.clearBorrowedUniq bs args).release.addOwn x 1 := by
          rw [hru]; simp [DeepCtx.addOwn, hΓ₂ctx]
        have hflat' : OwnedState (signatures F) H' external (live ++ [x])
            (if retU && retD then Γ₂.addDunOwn x else if retU then Γ₂.addUniqOwn x else Γ₂.addOwn x 1).ctx
            (ρf.insert x w) (ρo.insert x v) (v :: owned₁) [] .leaf [] []
            borrows uniqs retUniq F.ctors F.known (fun _ => False) slots slotVals jUniqs allowUniqReset := by
          rw [hctxMatch]; exact hflat0
        have st' := buildState hflat' (fun h => by rw [hru] at h; cases h)
        exact deep_eval c' st' hc' typed'
    · have hn : ∀ f args, r ≠ .call f args := fun f args h => call ⟨f, args, h⟩
      show ResultRelDeep H external iso F.ctors retUniq retDun allowUniqReset
        (Fir.eval F k ρf Jf (.bind x r (eraseCode c'))) _
      rw [Fir.eval_bindRhs F k ρf Jf x r (eraseCode c') hn,
        eval_bindRhs _ k ρo Jo H x r c' hn]
      cases ha : r.isArrPrim with
      | false =>
        rcases fir_rhs_pure F ρf r ha with hstuck | ⟨w, hw⟩
        · rw [hstuck]; exact .stuck
        · have hns : ∀ c args, r = .ctor c args → nc = true → c.nscalar = 0 := by
            intro c args he _
            subst he
            simp only [rhsIn, Bool.and_eq_true, decide_eq_true_eq] at hr
            exact hr.1.1.2
          obtain ⟨v, H', owned', hev, st', hreach, hiso⟩ :=
            deep_rhs_step pins st hx hn ha hns hbs hw
          rw [hw, Result.bind_ok]
          change ResultRelDeep H external iso F.ctors retUniq retDun allowUniqReset _
            ((evalRhs { ctors := F.ctors, known := F.known } ρo H r).bind _)
          rw [hev, Result.bind_ok]
          exact (deep_eval c' st' hc' typed').preheap hreach hiso
      | true =>
        obtain ⟨op, args, rfl⟩ := Fir.Rhs.isArrPrim_eq_true ha
        rcases deep_arr_step st hx hbs with hstuck | ⟨hft, hot⟩ |
            ⟨w, v, H', owned', hw, hev, st', hreach, hiso⟩
        · rw [hstuck]; exact .stuck
        · rw [hft]
          change ResultRelDeep H external iso F.ctors retUniq retDun allowUniqReset _
            ((evalRhs { ctors := F.ctors, known := F.known } ρo H (.prim (.arr op) args)).bind _)
          rw [hot]
          exact .trap
        · rw [hw, Result.bind_ok]
          change ResultRelDeep H external iso F.ctors retUniq retDun allowUniqReset _
            ((evalRhs { ctors := F.ctors, known := F.known } ρo H (.prim (.arr op) args)).bind _)
          rw [hev, Result.bind_ok]
          exact (deep_eval c' st' hc' typed').preheap hreach hiso
  | .jp j ps captured rec body c' =>
    obtain ⟨hnd, hneed, htb, htk⟩ := checkDeepCode_jp typed
    have parts : (stackArities Jf).lookup j = none ∧ fresh live ps = true ∧
        scopeOk (signatures F) (live ++ ps)
          (if rec then (j, ps.length) :: stackArities Jf else stackArities Jf) (eraseCode body) = true ∧
        scopeOk (signatures F) live ((j, ps.length) :: stackArities Jf) (eraseCode c') = true := by
      simpa [eraseCode, scopeOk, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using scope
    obtain ⟨hnone, hf, hb, hc'⟩ := parts
    have st' := st.declare hnd hneed htb hnone hf hb
    show ResultRelDeep H external iso F.ctors retUniq retDun allowUniqReset
      (Fir.eval F k ρf Jf (.jp j ps rec (eraseCode body) (eraseCode c'))) _
    rw [Fir.eval_jp, eval_jp]
    exact deep_eval c' st' (by simpa [stackArities] using hc') htk
  | .jmp j args =>
    obtain ⟨captured, Γ₁, Γ₂, hΔ, h1, h2, h3⟩ := checkDeepCode_jmp typed
    have hs : (stackArities Jf).lookup j = some args.length := by
      have : decide ((stackArities Jf).lookup j = some args.length) = true ∧
          args.all (argIn live) = true := by
        simpa only [eraseCode, scopeOk, Bool.and_eq_true] using scope
      simpa using this.1
    obtain ⟨ef, restf, hl, _⟩ := Fir.lookupJ_of_arity hs
    obtain ⟨vs, ws, eo, resto, hvs, hws, hlen', hlo, hpar, hch, hbody⟩ :=
      deep_jump_body st hΔ h1 h2 h3 hl
    show ResultRelDeep H external iso F.ctors retUniq retDun allowUniqReset
      (Fir.eval F k ρf Jf (.jmp j args)) _
    rw [Fir.eval_jmp_of F k ρf Jf hl hws, eval_jmp, hlo, hvs]
    simp only [Result.ofOption, Result.bind_ok]
    unfold Fir.jumpTo jumpTo
    by_cases hlen : ws.length = ef.params.length
    · have hlo' : vs.length = eo.params.length := by rw [hpar, hlen', hlen]
      simp only [hlen, hlo', ↓reduceIte, hch]
      obtain ⟨Δb, Γb, lexd, lexb, owned', st', typed', herase, scope'⟩ := hbody hlen
      cases hc : ef.charged with
      | true =>
        simp only [↓reduceIte, Sem.later]
        cases k with
        | zero => exact .timeout
        | succ j' =>
          have := smaller j' (Nat.lt_succ_self j') eo.body st' (by rw [herase]; exact scope') typed'
          rwa [herase] at this
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hco : eo.charged = false := by rw [hch]; exact hc
        have := own_jump_measure hlo hco args
        have := deep_eval eo.body st' (by rw [herase]; exact scope') typed'
        rwa [herase] at this
    · simp only [hlen, ↓reduceIte]
      exact .stuck
  | .case x alts d =>
    obtain ⟨hneed, halts, hopt⟩ := checkDeepCode_case typed
    have parts : x ∈ live ∧ scopeAlts (signatures F) live (stackArities Jf) (eraseAlts alts) = true ∧
        scopeOpt (signatures F) live (stackArities Jf) (eraseOpt d) = true := by
      simpa [eraseCode, scopeOk, Bool.and_eq_true, and_assoc] using scope
    obtain ⟨v, w, hv, hw, hd⟩ := st.flat.den x (Ctx.need_avail hneed)
    show ResultRelDeep H external iso F.ctors retUniq retDun allowUniqReset
      (Fir.eval F k ρf Jf (.case x (eraseAlts alts) (eraseOpt d))) _
    rw [Fir.eval_case, hw, eval_case, hv]
    simp only [Result.ofOption, Result.bind_ok]
    cases hk : w.asCtor F.known with
    | none => exact .stuck
    | some p =>
      obtain ⟨key, fs⟩ := p
      obtain ⟨fields, hfields, _⟩ := (Values.asCtor_den F.known hd).1 key fs hk
      simp only [hfields]
      exact deep_evalAlts x v fields key alts d st parts.1 hv hfields parts.2.1 parts.2.2 halts hopt
  | .ret a =>
    obtain ⟨hretU, hretD, Γ', ht, hcl⟩ := checkDeepCode_ret typed
    obtain ⟨htC, _⟩ := DeepCtx.takeArg_ctx ht
    obtain ⟨v, w, owned₁, hev, hfa, hd, inv₁, hs, hwk⟩ := takeArg_sem st.takeInv htC
    obtain ⟨toks₁, htok₁, hr₁⟩ := inv₁.roots
    have hnil := closed_nil htok₁ hcl
    subst hnil
    have ho := EnvRoots.nil_inv hr₁
    subst ho
    obtain ⟨skeys, hsk, hsr⟩ := st.flat.slotRoots
    have hsnil := (hsk.same hwk.rset).closed_nil (closed_rset hcl)
    subst hsnil
    have hsv := EnvRoots.nil_inv hsr
    subst hsv
    show ResultRelDeep H external iso F.ctors retUniq retDun allowUniqReset (Fir.eval F k ρf Jf (.ret a)) _
    rw [Fir.eval_ret, hfa, eval_ret, hev]
    simp only [Result.ofOption, Result.bind_ok]
    refine .ok hd (hs.balance (by simpa using st.flat.counts))
      (fun _ _ _ h => h) (ReachablePreserved.refl H external)
      (IsoPreserved.refl H iso) st.isoClosed ?_ ?_ ?_
    · intro l hl hEq; subst hEq
      cases a with
      | lit _ | erased => simp [Own.evalArg] at hev
      | var y =>
        have havy : Γ.ctx.avail y = true := by
          rcases Ctx.take_ok htC with ⟨hi, _⟩ | ⟨_, n, hn, _⟩
          · simp [Ctx.avail_eq, hi]
          · simp [Ctx.avail_eq, Ctx.tokens_eq, hn]
        exact st.isoNoVar l hl y havy hev
    · intro hru
      cases a with
      | lit _ | erased => simp [Own.evalArg] at hev; subst hev; trivial
      | var y =>
        obtain ⟨_, u', hu', hvu⟩ := st.flat.uniqOk y (hretU hru y rfl)
        have : u' = v := Option.some.inj (hu'.symm.trans hev); subst this
        exact hvu.sameRefs (fun l => by simpa using hs l)
    · intro hrd
      cases a with
      | lit _ | erased =>
        simp only [Own.evalArg, Option.some.injEq] at hev; subst hev
        exact ⟨trivial, fun _ hr => False.elim (ReachFromVal.imm_false (fun _ h => by cases h) hr)⟩
      | var y =>
        obtain ⟨u', hu', hdu⟩ := st.dunOk y (hretD hrd y rfl)
        have : u' = v := Option.some.inj (hu'.symm.trans hev); subst this
        exact ⟨hdu.1.sameRefs (fun l => by simpa using hs l), hdu.2⟩
  | .tcall f args =>
    obtain ⟨hretU, hretD, Γ₁, ht, hchk, hcl⟩ := checkDeepCode_tcall typed
    obtain ⟨htC, _⟩ := DeepCtx.takeOwnedUniqDunArgs_ctx ht
    have hs : (signatures F).lookup f = some args.length := by
      have : decide ((signatures F).lookup f = some args.length) = true ∧
          args.all (argIn live) = true := by
        simpa only [eraseCode, scopeOk, Bool.and_eq_true] using scope
      simpa using this.1
    obtain ⟨fd, hf, _, _⟩ := signatures_lookup hs
    obtain ⟨vs, ws, owned₁, hvs, hws, hds, inv₁, hs₁, hw₁, hbrw, huniq, havArgs⟩ :=
      takeOwnedUniqueArgs_tail_sem st.flat htC hchk hcl
    obtain ⟨toks₁, htok₁, hr₁⟩ := inv₁.roots
    have hnil := closed_nil htok₁ hcl
    subst hnil
    have ho := EnvRoots.nil_inv hr₁
    subst ho
    obtain ⟨skeys, hsk, hsr⟩ := st.flat.slotRoots
    have hsnil := (hsk.same hw₁.rset).closed_nil (closed_rset hcl)
    subst hsnil
    have hsv := EnvRoots.nil_inv hsr
    subst hsv
    have hisoArgs : ∀ l, iso l → ∀ v, v ∈ vs → v ≠ .loc l := by
      intro l hl v hv hEq; subst hEq
      obtain ⟨a, hma, ha⟩ := evalArgs_mem_arg_sim hvs (.loc l) hv
      cases a with
      | lit _ | erased => simp [Own.evalArg] at ha
      | var y => exact st.isoNoVar l hl y (havArgs y hma) ha
    have hdunCall : ∀ v, v ∈ selectUniqueVals (borrows.getD f [])
        (zipAnd (uniqs.getD f ([], false)).1 (duns.getD f ([], false)).1) vs →
        DeepUniqVal F.ctors H external (selectOwnedVals (borrows.getD f []) vs) v allowUniqReset := by
      intro v hv
      have hdv0 := takeOwnedUniqDunArgs_deepUniq st.dunOk hvs ht v
        (selectUniqueVals_zipAnd _ _ _ _ v hv).2
      exact ⟨hdv0.1.sameRefs (fun l => by simpa using hs₁ l), hdv0.2⟩
    show ResultRelDeep H external iso F.ctors retUniq retDun allowUniqReset
      (Fir.eval F k ρf Jf (.tcall f args)) _
    rw [Fir.eval_tcall, hws, eval_tcall, hvs]
    simp only [Result.ofOption, Result.bind_ok]
    exact (deep_call_of_smaller domain bodies smaller hf hds
      ((by simpa using hs₁ : SameRefs owned (selectOwnedVals (borrows.getD f []) vs)).balance
        (by simpa using st.flat.counts))
      hbrw huniq hdunCall st.isoClosed hisoArgs).weakenRet hretU hretD
  | .trap =>
    show ResultRelDeep H external iso F.ctors retUniq retDun allowUniqReset (Fir.eval F k ρf Jf .trap) _
    rw [Fir.eval_trap, eval_trap]
    exact .trap
termination_by c.size + jweight Jo
decreasing_by
  all_goals simp_wf
  all_goals first
    | (simp only [Code.size]; omega)
    | (simp only [Code.size, jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte]; omega)
    | omega

theorem deep_evalAlts {H : Heap nc} {external : Nat → Nat} {iso : Nat → Prop} {retUniq retDun : Bool}
    {live : List Var} {Γ : DeepCtx} {Δ : JCtx} {jUniqs : JUniq} {jDuns : JDun}
    {ρf : Fir.Env} {ρo : Own.Env} {owned : List RVal} {slots : Src.NatMap RVal} {slotVals : List RVal}
    {lex : Joins} {Jf : List Fir.JEntry} {Jo : List JEntry}
    (x : Var) (vx : RVal) (fields : List RVal) (key : Key.CtorKey)
    (alts : List Alt) (d : Option Code)
    (st : DeepOwnedState (signatures F) H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs duns retUniq retDun F.ctors F.known iso slots slotVals jUniqs jDuns allowUniqReset)
    (hx : x ∈ live) (hvx : ρo.get? x = some vx) (hac : vx.asCtor F.known H = some (key, fields))
    (ha : scopeAlts (signatures F) live (stackArities Jf) (eraseAlts alts) = true)
    (hd : scopeOpt (signatures F) live (stackArities Jf) (eraseOpt d) = true)
    (typedAlts : checkDeepAlts Δ Γ x alts borrows uniqs duns retUniq retDun F.ctors F.known
      jUniqs jDuns allowUniqReset nc = .ok ())
    (typedOpt : checkDeepOpt Δ Γ d borrows uniqs duns retUniq retDun F.ctors F.known
      jUniqs jDuns allowUniqReset nc = .ok ()) :
    ResultRelDeep H external iso F.ctors retUniq retDun allowUniqReset
      (Fir.evalAlts F k ρf Jf key (eraseAlts alts) (eraseOpt d))
      (evalAlts { source := F, bodies := candidate, borrows, uniqs } k ρo Jo H key alts d slots) := by
  match alts, d with
  | [], some c =>
    simp only [eraseAlts, eraseOpt]
    rw [Fir.evalAlts_nil, evalAlts_nil]
    exact deep_eval c st (by simpa [eraseOpt, scopeOpt] using hd)
      (by simpa [checkDeepOpt] using typedOpt)
  | [], none =>
    simp only [eraseAlts, eraseOpt]
    rw [Fir.evalAlts_nil]
    exact .stuck
  | .mk key' body :: rest, d =>
    obtain ⟨tb, tr⟩ := checkDeepAlts_cons typedAlts
    have hs : scopeOk (signatures F) live (stackArities Jf) (eraseCode body) = true ∧
        scopeAlts (signatures F) live (stackArities Jf) (eraseAlts rest) = true := by
      simpa only [eraseAlts, scopeAlts, Bool.and_eq_true] using ha
    simp only [eraseAlts]
    rw [Fir.evalAlts_cons, evalAlts_cons]
    split
    · next hkey =>
      subst hkey
      exact deep_eval body (st.setCtor hx hvx hac) hs.1 tb
    · exact deep_evalAlts x vx fields key rest d st hx hvx hac hs.2 hd tr typedOpt
termination_by Code.altsSize alts + Code.optSize d + jweight Jo + 1
decreasing_by
  all_goals simp_wf
  all_goals simp only [Code.altsSize, Code.optSize]
  all_goals first
    | omega
    | (have := Code.size_pos body; omega)
end

end

theorem deep_refines_of {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs} {allowUniqReset : Bool}
    (domain : contractProgramDomain F = true) (pins : BoolPinsOk F)
    (bodies : BodiesDeepChecked F candidate borrows uniqs duns allowUniqReset nc) :
    ∀ k, AtClockDeep F candidate k borrows uniqs duns allowUniqReset nc := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro H external iso retUniq retDun live Γ Δ jUniqs jDuns ρf ρo owned slots slotVals lex Jf Jo c st scope typed
    exact deep_eval domain pins bodies ih c st scope typed

/-! ## Section 4: Top-level soundness & reclamation for `checkDeepOwned` & `checkDeepOwnedHonoured` -/

theorem checkDeepBodyE_ok {fd : Fir.Fun} {body : Code}
    {borrows : BorrowSigs} {selfBorrows : List Bool}
    {uniqs : UniqSigs} {selfUniq : List Bool × Bool}
    {duns : DunSigs} {selfDun : List Bool × Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known}
    {jUniqs : JUniq} {jDuns : JDun} {allowUniqReset : Bool}
    (h : checkDeepBodyE fd body borrows selfBorrows uniqs selfUniq duns selfDun
      ctors known jUniqs jDuns allowUniqReset nc = .ok ()) :
    eraseCode body = fd.body ∧
    checkDeepCode .leaf (DeepCtx.entryWith (fd.params.map (·.1)) selfBorrows selfUniq.1 selfDun.1)
      body borrows uniqs duns selfUniq.2 selfDun.2 ctors known jUniqs jDuns allowUniqReset nc = .ok () := by
  unfold checkDeepBodyE at h
  cases he : erases body fd.body with
  | false => simp [he, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | true =>
    simp only [he, ↓reduceIte] at h
    exact ⟨erases_sound _ _ he, h⟩

theorem checkDeepFuns_ok {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {jUniqsMap : Src.NatMap JUniq} {jDunsMap : Src.NatMap JDun} {allowUniqReset : Bool} :
    ∀ {fs : List Fir.FunId},
      checkDeepFuns F candidate fs borrows uniqs duns jUniqsMap jDunsMap allowUniqReset nc = .ok () →
      ∀ f, f ∈ fs → ∀ fd, F.fun? f = some fd →
        ∃ body jUniqs jDuns, candidate.get? f = some body ∧ eraseCode body = fd.body ∧
          checkDeepCode .leaf
            (DeepCtx.entryWith (fd.params.map (·.1)) (borrows.getD f [])
              (uniqs.getD f ([], false)).1 (duns.getD f ([], false)).1)
            body borrows uniqs duns (uniqs.getD f ([], false)).2 (duns.getD f ([], false)).2
            F.ctors F.known jUniqs jDuns allowUniqReset nc = .ok ()
  | [], _, _, hf, _, _ => by simp at hf
  | g :: gs, h, f, hf, fd, hfd => by
    unfold checkDeepFuns at h
    cases hg : F.fun? g with
    | none => simp [hg] at h
    | some gd =>
      cases hb : candidate.get? g with
      | none => simp [hg, hb] at h
      | some body =>
        simp only [hg, hb] at h
        cases hc : checkDeepBodyE gd body borrows (borrows.getD g []) uniqs (uniqs.getD g ([], false))
            duns (duns.getD g ([], false)) F.ctors F.known
            (jUniqsMap.getD g .leaf) (jDunsMap.getD g .leaf) allowUniqReset nc with
        | error _ => simp [hc] at h
        | ok u =>
          cases u; simp only [hc] at h
          rcases List.mem_cons.mp hf with rfl | hf'
          · have : gd = fd := Option.some.inj (hg.symm.trans hfd); subst this
            obtain ⟨he, ht⟩ := checkDeepBodyE_ok hc
            exact ⟨body, jUniqsMap.getD f .leaf, jDunsMap.getD f .leaf, hb, he, ht⟩
          · exact checkDeepFuns_ok h f hf' fd hfd

theorem checkDeepMapE_ok {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {jUniqsMap : Src.NatMap JUniq} {jDunsMap : Src.NatMap JDun}
    (h : checkDeepMapE F candidate borrows uniqs duns jUniqsMap jDunsMap nc = .ok ()) :
    BodiesDeepChecked F candidate borrows uniqs duns (!mapHasEnsureUnique candidate) nc := by
  unfold checkDeepMapE at h
  cases hs : sameShape F.funs candidate with
  | false => simp [hs, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | true =>
    simp only [hs, ↓reduceIte] at h
    intro f fd hf hfd
    exact checkDeepFuns_ok h f (List.mem_range.mpr hf) fd hfd

theorem dunsValid_export {F : Fir.Program} {borrows : BorrowSigs} {uniqs : UniqSigs}
    {duns : DunSigs} (h : dunsValid F borrows uniqs duns = true)
    {f : Fir.FunId} (hf : f ∈ F.exports) :
    ((duns.getD f ([], false)).1).all (!·) = true := by
  unfold dunsValid at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact List.all_eq_true.mpr (h.1 f hf)

private theorem zipAnd_all_not_left : ∀ (us ds : List Bool),
    us.all (!·) = true → (zipAnd us ds).all (!·) = true
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | u :: us, d :: ds, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases u with
    | true => simp at h
    | false =>
      simp only [zipAnd, Bool.false_and, List.all_cons, Bool.not_false, Bool.true_and]
      exact zipAnd_all_not_left us ds h.2

theorem checkDeepOwned_parts {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {jUniqsMap : Src.NatMap JUniq} {jDunsMap : Src.NatMap JDun}
    (h : checkDeepOwned F candidate borrows uniqs duns jUniqsMap jDunsMap nc = true) :
    contractProgramDomain F = true ∧ checkBoolPins F = true ∧ borrowsValid F borrows = true ∧
      uniqsValid F borrows uniqs = true ∧ dunsValid F borrows uniqs duns = true ∧
      BodiesDeepChecked F candidate borrows uniqs duns (!mapHasEnsureUnique candidate) nc := by
  simp only [checkDeepOwned, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, checkDeepMapE_ok (except_isOk h.2)⟩

/-- **End-to-end refinement for `checkDeepOwned`** at any exported entry point. -/
theorem checkDeepOwned_export_refines {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {jUniqsMap : Src.NatMap JUniq} {jDunsMap : Src.NatMap JDun}
    (checked : checkDeepOwned F candidate borrows uniqs duns jUniqsMap jDunsMap nc = true) (k : Nat)
    {f : Fir.FunId} (hf : f < F.size) (hexp : f ∈ F.exports) {H : Heap nc} {external : Nat → Nat}
    {vs : List RVal} {ws : List Fir.Val} (hd : Sem.Forall2 (Proof.Den H) vs ws)
    (hb : Balance H external vs) :
    ResultRel H external (Fir.evalCall F k f ws)
      (evalCall { source := F, bodies := candidate, borrows, uniqs } k f vs H) := by
  obtain ⟨domain, pins, hbv, huv, _, bodies⟩ := checkDeepOwned_parts checked
  have hallB := borrowsValid_export hbv hexp
  have hallU := uniqsValid_export huv hexp
  have hallD := zipAnd_all_not_left _ (duns.getD f ([], false)).1 hallU
  have hrel := deep_call_of_smaller (k := k) domain bodies
    (fun j _ => deep_refines_of domain (checkBoolPins_sound pins) bodies j) hf hd
    (by rw [selectOwnedVals_all_false _ _ hallB]; exact hb)
    (fun _ hm => by rw [selectBorrowedVals_all_false _ _ hallB] at hm; cases hm)
    (fun _ hm => by rw [selectUniqueVals_all_false _ _ _ hallU] at hm; cases hm)
    (fun _ hm => by rw [selectUniqueVals_all_false _ _ _ hallD] at hm; cases hm)
    (IsoClosed.empty H) (fun _ h => False.elim h)
  exact hrel.toResultRel

/-- **End-to-end heap reclamation for `checkDeepOwned`** at any exported entry point:
with no external owner and an ordered heap, releasing the returned value frees every cell. -/
theorem checkDeepOwned_export_reclaims {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {jUniqsMap : Src.NatMap JUniq} {jDunsMap : Src.NatMap JDun}
    (checked : checkDeepOwned F candidate borrows uniqs duns jUniqsMap jDunsMap nc = true) (k : Nat)
    {f : Fir.FunId} (hf : f < F.size) (hexp : f ∈ F.exports) {H : Heap nc}
    {vs : List RVal} {ws : List Fir.Val} (hd : Sem.Forall2 (Proof.Den H) vs ws)
    (hb : Balance H (fun _ => 0) vs) (hh : HeapOk H) {w : Fir.Val}
    (source : Fir.evalCall F k f ws = .ok w) :
    ∃ v after released,
      evalCall { source := F, bodies := candidate, borrows, uniqs } k f vs H = .ok (v, after) ∧
      Proof.Den after v w ∧ dropAll after [v] = some released ∧
      ∀ l, l < released.size → released.cell? l = some .dead := by
  have related := checkDeepOwned_export_refines checked k hf hexp hd hb
  rw [source] at related
  obtain ⟨v, after, success, den, balance, _⟩ := related.success
  have shape := call_heap_shape { source := F, bodies := candidate, borrows, uniqs } k f H vs hh (dens_bounded hd)
  obtain ⟨heapShape, _, _⟩ := shape v after success
  obtain ⟨released, dropped, dead⟩ := dropAll_reclaims heapShape balance
  exact ⟨v, after, released, success, den, dropped, dead⟩

/-- **End-to-end refinement for `checkDeepOwnedHonoured`** at any exported entry point (O1 + O2). -/
theorem checkDeepOwnedHonoured_export_refines {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {jUniqsMap : Src.NatMap JUniq} {jDunsMap : Src.NatMap JDun}
    (checked : checkDeepOwnedHonoured F candidate borrows uniqs duns jUniqsMap jDunsMap nc = true) (k : Nat)
    {f : Fir.FunId} (hf : f < F.size) (hexp : f ∈ F.exports) {H : Heap nc} {external : Nat → Nat}
    {vs : List RVal} {ws : List Fir.Val} (hd : Sem.Forall2 (Proof.Den H) vs ws)
    (hb : Balance H external vs) :
    ResultRel H external (Fir.evalCall F k f ws)
      (evalCall { source := F, bodies := candidate, borrows, uniqs } k f vs H) := by
  simp only [checkDeepOwnedHonoured, Bool.and_eq_true] at checked
  exact checkDeepOwned_export_refines checked.1 k hf hexp hd hb

/-- **End-to-end heap reclamation for `checkDeepOwnedHonoured`** at any exported entry point (O1 + O2). -/
theorem checkDeepOwnedHonoured_export_reclaims {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {jUniqsMap : Src.NatMap JUniq} {jDunsMap : Src.NatMap JDun}
    (checked : checkDeepOwnedHonoured F candidate borrows uniqs duns jUniqsMap jDunsMap nc = true) (k : Nat)
    {f : Fir.FunId} (hf : f < F.size) (hexp : f ∈ F.exports) {H : Heap nc}
    {vs : List RVal} {ws : List Fir.Val} (hd : Sem.Forall2 (Proof.Den H) vs ws)
    (hb : Balance H (fun _ => 0) vs) (hh : HeapOk H) {w : Fir.Val}
    (source : Fir.evalCall F k f ws = .ok w) :
    ∃ v after released,
      evalCall { source := F, bodies := candidate, borrows, uniqs } k f vs H = .ok (v, after) ∧
      Proof.Den after v w ∧ dropAll after [v] = some released ∧
      ∀ l, l < released.size → released.cell? l = some .dead := by
  simp only [checkDeepOwnedHonoured, Bool.and_eq_true] at checked
  exact checkDeepOwned_export_reclaims checked.1 k hf hexp hd hb hh source

end IxCC.Own.Plain
