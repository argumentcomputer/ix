module

public import IxCK.Kernel.Verify.Cached.DiscC4

public section

/-!
# Cached body walks, part 5: definitional equality

The simulation walks for the definitional-equality pieces
(`quickDefEqI`, `defeqOffsetI`, `tryUnfoldProjAppI`, `lazyDeltaStepI`,
the two lazy-delta loops, `defeqProjPairI`, `defeqStuckI`) and
`defeqBodyI` (`IxCK/Kernel/Cached/CoreC.lean`).  A decided `Expr` comparison on the
cached side is the spec's structural comparison (`beq_transferC`): the
two sides are the same terms, with no store in sight.
-/

set_option linter.unusedSimpArgs false

namespace Ix.Kernel.Cached

open Ix.Kernel.Expr

variable {mode : CheckMode}

section Walks

variable {env : Env md} {f : Nat}

/-- Decided `Expr` equality decides expression equality on the field
invariant. -/
private theorem beq_transferC {i j : Expr md} {a b : Expr md}
    (ha : RelC i a) (hb : RelC j b) : (i == j) = (a == b) := by
  obtain rfl := ha
  obtain rfl := hb
  rfl

/-- The one-sided-λ (right) stuck arm (the cached representation
stores `Key`s and `BinderMeta`s directly). -/
private theorem defeqC_etaR_arm (hμ : mode.verifiedChecks = true) (ih : SSimC mode env f) (henv : EnvWF env)
    {d : Nat} {a' b' t₂ b₂ : Expr md} {a'x ty₂x body₂x : Expr md}
    {bm₂ : BinderMeta} {s₀ : CState md} (hs : CSOK mode env s₀)
    (haS : RelC a' a'x)
    (hty₂ : RelC t₂ ty₂x)
    (hbody₂ : RelC b₂ body₂x)
    (hbS : RelC b' (.lam ty₂x body₂x bm₂))
    (hwa' : Expr.WScoped d a'x)
    (hwb' : Expr.WScoped d (Expr.lam ty₂x body₂x bm₂)) :
    SimC mode env s₀ RelVC
      (etaCertI mode (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d
          t₂ b₂ bm₂ a' >>= fun r =>
        if r then pure true
        else stuckIrrelI mode (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d a' b')
      (etaCert mode (fueledFns mode env) env d ty₂x body₂x bm₂
          a'x >>= fun r =>
        if r then pure true
        else stuckIrrel mode (fueledFns mode env) env d a'x
          (.lam ty₂x body₂x bm₂)) := by
  have h2 : Expr.WScoped d ty₂x ∧ Expr.WScoped d body₂x := by
    simpa only [Expr.WScoped] using hwb'
  refine SimC.bind (etaCertC_sim ih hs hty₂ hbody₂ haS h2.1 h2.2 hwa')
    (fun s₁ r r' hs₁ hP => ?_)
  obtain rfl : r = r' := hP
  cases r with
  | true =>
    simp only [↓reduceIte]
    exact SimC.pure hs₁ rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact stuckIrrelC_sim hμ ih henv hs₁ haS hbS hwa' hwb'

/-- The one-sided-λ (left) stuck arm. -/
private theorem defeqC_etaL_arm (hμ : mode.verifiedChecks = true) (ih : SSimC mode env f) (henv : EnvWF env)
    {d : Nat} {a' b' t₁ b₁ : Expr md} {b'x ty₁x body₁x : Expr md}
    {bm₁ : BinderMeta} {s₀ : CState md} (hs : CSOK mode env s₀)
    (haS : RelC a' (.lam ty₁x body₁x bm₁))
    (hty₁ : RelC t₁ ty₁x)
    (hbody₁ : RelC b₁ body₁x)
    (hbS : RelC b' b'x)
    (hwa' : Expr.WScoped d (Expr.lam ty₁x body₁x bm₁))
    (hwb' : Expr.WScoped d b'x) :
    SimC mode env s₀ RelVC
      (etaCertI mode (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d
          t₁ b₁ bm₁ b' >>= fun r =>
        if r then pure true
        else stuckIrrelI mode (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d a' b')
      (etaCert mode (fueledFns mode env) env d ty₁x body₁x bm₁
          b'x >>= fun r =>
        if r then pure true
        else stuckIrrel mode (fueledFns mode env) env d
          (.lam ty₁x body₁x bm₁) b'x) := by
  have h1 : Expr.WScoped d ty₁x ∧ Expr.WScoped d body₁x := by
    simpa only [Expr.WScoped] using hwa'
  refine SimC.bind (etaCertC_sim ih hs hty₁ hbody₁ hbS h1.1 h1.2 hwb')
    (fun s₁ r r' hs₁ hP => ?_)
  obtain rfl : r = r' := hP
  cases r with
  | true =>
    simp only [↓reduceIte]
    exact SimC.pure hs₁ rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact stuckIrrelC_sim hμ ih henv hs₁ haS hbS hwa' hwb'

/-- A lazy-delta step's outcome, related: equal, the handed-on pair in
scope. -/
@[expose] def RelDSC (d : Nat) (s s' : DeltaStep md) : Prop :=
  s = s' ∧ (∀ a b, s' = .cont a b → Expr.WScoped d a ∧ Expr.WScoped d b)

/-- The lazy-delta loop's outcome, related: equal, the stuck pair in
scope. -/
@[expose] def RelLSC (d : Nat) (r r' : LazyRes md) : Prop :=
  r = r' ∧ (∀ a b, r' = .unknown a b → Expr.WScoped d a ∧ Expr.WScoped d b)

/-- Constructor helper uniting `∀` and `λ` binders for `defeqBindersC_sim`. -/
private def mkBinder (lam : Bool) (ty body : Expr md) (m : BinderMeta) : Expr md :=
  if lam then .lam ty body m else .forallE ty body m

private theorem mkBinder_instList (lam : Bool) (ty body : Expr md) (m : BinderMeta)
    (ws : List (Expr md)) :
    (mkBinder lam ty body m).instantiateList ws =
      mkBinder lam (ty.instantiateList ws) (body.instantiateList ws 1) m := by
  cases lam <;> simp [mkBinder, instList_lam, instList_forallE]

private theorem mkBinder_WScoped {lam : Bool} {d : Nat} {ty body : Expr md} {m : BinderMeta} :
    Expr.WScoped d (mkBinder lam ty body m) ↔ Expr.WScoped d ty ∧ Expr.WScoped d body := by
  cases lam <;> simp [mkBinder, Expr.WScoped]

private theorem mkBinder_whnfCore (lam : Bool) (c : Bool) (F d : Nat)
    (ty body : Expr md) (m : BinderMeta) :
    whnfCore mode env (F + 1) d (mkBinder lam ty body m) c = .ok (mkBinder lam ty body m) := by
  cases lam <;> (rw [whnfCore_succ, whnfCoreBody.eq_def]; rfl)

private theorem isDefEqCore_self_one (d : Nat) (x : Expr md) :
    isDefEqCore mode env 1 d x x = .ok true := by
  rw [isDefEqCore_succ, defeqBody.eq_def]
  have heq : (x == x) = true := BEq.refl x
  simp [heq, pure, Except.pure]

private theorem isDefEqCore_self_ne_false {F d : Nat} {x : Expr md} :
    isDefEqCore mode env F d x x ≠ .ok false := by
  cases F with
  | zero => intro h; exact nomatch h
  | succ F =>
    rw [isDefEqCore_succ, defeqBody.eq_def]
    have heq : (x == x) = true := BEq.refl x
    simp [heq, pure, Except.pure]

private theorem binderPair?_some {lam : Bool} {a b : Expr md}
    {ty₁ b₁ ty₂ b₂ : Expr md} {m₁ m₂ : BinderMeta}
    (h : binderPair? lam a b = some (ty₁, b₁, m₁, ty₂, b₂, m₂)) :
    a = mkBinder lam ty₁ b₁ m₁ ∧ b = mkBinder lam ty₂ b₂ m₂ := by
  cases lam <;> cases a <;> cases b <;> simp only [binderPair?] at h <;>
    try contradiction
  all_goals cases h; exact ⟨rfl, rfl⟩

/-- Lifting one binder-step verdict (`dom` false, `body` false, or both true
with matching `pw`) to `isDefEqCore` at the enclosing binder pair. -/
private theorem isDefEqCore_mkBinder_step {lam : Bool} {d : Nat}
    {dom₁ b₁ dom₂ b₂ : Expr md} {m₁ m₂ : BinderMeta} :
    (∀ {F}, isDefEqCore mode env F d dom₁ dom₂ = .ok false →
      ∃ F', isDefEqCore mode env F' d (mkBinder lam dom₁ b₁ m₁) (mkBinder lam dom₂ b₂ m₂) = .ok false) ∧
    (∀ {F₁ F₂}, isDefEqCore mode env F₁ d dom₁ dom₂ = .ok true →
      isDefEqCore mode env F₂ (d + 1) (b₁.instantiate1 (.fvar d dom₂)) (b₂.instantiate1 (.fvar d dom₂)) = .ok false →
      ∃ F', isDefEqCore mode env F' d (mkBinder lam dom₁ b₁ m₁) (mkBinder lam dom₂ b₂ m₂) = .ok false) ∧
    (∀ {F₁ F₂}, isDefEqCore mode env F₁ d dom₁ dom₂ = .ok true →
      isDefEqCore mode env F₂ (d + 1) (b₁.instantiate1 (.fvar d dom₂)) (b₂.instantiate1 (.fvar d dom₂)) = .ok true →
      (mode.verifiedChecks = true → m₁.pw = m₂.pw) →
      ∃ F', isDefEqCore mode env F' d (mkBinder lam dom₁ b₁ m₁) (mkBinder lam dom₂ b₂ m₂) = .ok true) := by
  have hstep : ∀ (F : Nat) (hneq : (mkBinder lam dom₁ b₁ m₁ == mkBinder lam dom₂ b₂ m₂) = false),
      isDefEqCore mode env (F + 2) d (mkBinder lam dom₁ b₁ m₁) (mkBinder lam dom₂ b₂ m₂) =
        (quickDefEq mode (pureFns mode env (F + 1)) d (mkBinder lam dom₁ b₁ m₁) (mkBinder lam dom₂ b₂ m₂) >>= fun o =>
          match o with
          | some v => pure v
          | none =>
            (do
              if ← propIrrel (pureFns mode env (F + 1)) env d (mkBinder lam dom₁ b₁ m₁) (mkBinder lam dom₂ b₂ m₂) then
                pure true
              else
                match ← lazyDeltaReduction mode (pureFns mode env (F + 1)) env d defeqLoopFuel
                    (mkBinder lam dom₁ b₁ m₁) (mkBinder lam dom₂ b₂ m₂) with
                | .verdict v => pure v
                | .unknown a₁ b₁' =>
                  if ← defeqProjPair mode (pureFns mode env (F + 1)) env d a₁ b₁' then pure true
                  else if !a₁.headIsProj && !b₁'.headIsProj then
                    defeqStuck mode (pureFns mode env (F + 1)) env d a₁ b₁'
                  else do
                    let a₂ ← (pureFns mode env (F + 1)).whnfCore false d a₁
                    let b₂' ← (pureFns mode env (F + 1)).whnfCore false d b₁'
                    if a₂ == a₁ && b₂' == b₁' then defeqStuck mode (pureFns mode env (F + 1)) env d a₁ b₁'
                    else (pureFns mode env (F + 1)).defeq d a₂ b₂')) := by
    intro F hneq
    rw [isDefEqCore_succ, defeqBody.eq_def]
    have hbt : (mkBinder lam dom₂ b₂ m₂).isBoolTrue = false := by cases lam <;> rfl
    simp only [hneq, Bool.false_eq_true, ↓reduceIte, hbt, Bool.false_and,
      pure_bind, Bind.bind, Except.bind, pure, Except.pure]
    have hwc1 : (pureFns mode env (F + 1)).whnfCore true d (mkBinder lam dom₁ b₁ m₁) =
        .ok (mkBinder lam dom₁ b₁ m₁) := mkBinder_whnfCore lam true F d dom₁ b₁ m₁
    have hwc2 : (pureFns mode env (F + 1)).whnfCore true d (mkBinder lam dom₂ b₂ m₂) =
        .ok (mkBinder lam dom₂ b₂ m₂) := mkBinder_whnfCore lam true F d dom₂ b₂ m₂
    rw [hwc1, hwc2]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro F hdom
    by_cases heq : (mkBinder lam dom₁ b₁ m₁ == mkBinder lam dom₂ b₂ m₂) = true
    · have h1 := beq_sound heq
      have hd : dom₁ = dom₂ := by cases lam <;> simp [mkBinder] at h1 <;> exact h1.1
      rw [hd] at hdom
      exact absurd hdom isDefEqCore_self_ne_false
    · have hneq : (mkBinder lam dom₁ b₁ m₁ == mkBinder lam dom₂ b₂ m₂) = false :=
        Bool.eq_false_iff.mpr heq
      refine ⟨F + 2, ?_⟩
      rw [hstep F hneq]
      unfold quickDefEq
      rw [if_neg heq]
      have hdom' : (pureFns mode env (F + 1)).defeq d dom₁ dom₂ = .ok false :=
        isDefEqCore_mono (Nat.le_succ F) hdom
      cases lam <;>
        simp only [mkBinder, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind,
          pure, Except.pure, hdom']
  · intro F₁ F₂ hdom hbod
    by_cases heq : (mkBinder lam dom₁ b₁ m₁ == mkBinder lam dom₂ b₂ m₂) = true
    · have h1 := beq_sound heq
      have hb : b₁ = b₂ := by cases lam <;> simp [mkBinder] at h1 <;> exact h1.2.1
      rw [hb] at hbod
      exact absurd hbod isDefEqCore_self_ne_false
    · have hneq : (mkBinder lam dom₁ b₁ m₁ == mkBinder lam dom₂ b₂ m₂) = false :=
        Bool.eq_false_iff.mpr heq
      let M := max F₁ F₂
      refine ⟨M + 2, ?_⟩
      rw [hstep M hneq]
      unfold quickDefEq
      rw [if_neg heq]
      have hdom' : (pureFns mode env (M + 1)).defeq d dom₁ dom₂ = .ok true :=
        isDefEqCore_mono (Nat.le_trans (Nat.le_max_left F₁ F₂) (Nat.le_succ M)) hdom
      have hbod' : (pureFns mode env (M + 1)).defeq (d + 1)
          (b₁.instantiate1 (.fvar d dom₂)) (b₂.instantiate1 (.fvar d dom₂)) = .ok false :=
        isDefEqCore_mono (Nat.le_trans (Nat.le_max_right F₁ F₂) (Nat.le_succ M)) hbod
      cases lam <;>
        simp only [mkBinder, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind,
          pure, Except.pure, hdom', hbod']
  · intro F₁ F₂ hdom hbod hpw
    by_cases heq : (mkBinder lam dom₁ b₁ m₁ == mkBinder lam dom₂ b₂ m₂) = true
    · have h1 := beq_sound heq
      rw [h1]
      exact ⟨1, isDefEqCore_self_one d _⟩
    · have hneq : (mkBinder lam dom₁ b₁ m₁ == mkBinder lam dom₂ b₂ m₂) = false :=
        Bool.eq_false_iff.mpr heq
      let M := max F₁ F₂
      refine ⟨M + 2, ?_⟩
      rw [hstep M hneq]
      unfold quickDefEq
      rw [if_neg heq]
      have hdom' : (pureFns mode env (M + 1)).defeq d dom₁ dom₂ = .ok true :=
        isDefEqCore_mono (Nat.le_trans (Nat.le_max_left F₁ F₂) (Nat.le_succ M)) hdom
      have hbod' : (pureFns mode env (M + 1)).defeq (d + 1)
          (b₁.instantiate1 (.fvar d dom₂)) (b₂.instantiate1 (.fvar d dom₂)) = .ok true :=
        isDefEqCore_mono (Nat.le_trans (Nat.le_max_right F₁ F₂) (Nat.le_succ M)) hbod
      have hpwf : (mode.verifiedChecks && !(m₁.pw == m₂.pw)) = false := by
        cases hm : mode.verifiedChecks with
        | false => rfl
        | true => simp [hpw hm]
      cases lam <;>
        simp only [mkBinder, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind,
          pure, Except.pure, hdom', hbod', hpwf]

/-- Batched binder-telescope comparison (`defeqBindersI`, task #520) simulates
`isDefEqCore` on the opened binder pair, and any `true` verdict witnesses that
`pwOk` was preserved across every peeled binder. -/
private theorem defeqBindersC_sim (hμ : mode.verifiedChecks = true) (ih : SSimC mode env f)
    (lam : Bool) :
    ∀ (fuel depth : Nat) (fvs : Array (Expr md)) (pwOk : Bool)
      (ty₁ body₁ : Expr md) (m₁ : BinderMeta) (ty₂ body₂ : Expr md) (m₂ : BinderMeta)
      {s₀ : CState md}, CSOK mode env s₀ →
      Expr.WScoped depth ((mkBinder lam ty₁ body₁ m₁).instantiateList fvs.toList.reverse) →
      Expr.WScoped depth ((mkBinder lam ty₂ body₂ m₂).instantiateList fvs.toList.reverse) →
      SimC mode env s₀
        (fun r r' => r = r' ∧ (r = true → pwOk = true))
        (defeqBindersI mode (coreKnotI mode (mkFEnv env) f) lam fuel depth fvs pwOk
          ty₁ body₁ m₁ ty₂ body₂ m₂)
        ((fueledFns mode env).defeq depth
          ((mkBinder lam ty₁ body₁ m₁).instantiateList fvs.toList.reverse)
          ((mkBinder lam ty₂ body₂ m₂).instantiateList fvs.toList.reverse)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro depth fvs pwOk ty₁ body₁ m₁ ty₂ body₂ m₂ s₀ hs hw₁ hw₂
    unfold defeqBindersI
    dsimp only
    rw [mkBinder_instList, mkBinder_WScoped] at hw₁ hw₂
    rw [mkBinder_instList, mkBinder_instList]
    have hdom₁Eq : Expr.instantiateRev ty₁ fvs = ty₁.instantiateList fvs.toList.reverse :=
      Expr.instantiateRev_spec
    have hdom₂Eq : Expr.instantiateRev ty₂ fvs = ty₂.instantiateList fvs.toList.reverse :=
      Expr.instantiateRev_spec
    have hleaf : ∀ {s₁ : CState md} {F₁ : Nat}, CSOK mode env s₁ →
        isDefEqCore mode env F₁ depth (ty₁.instantiateList fvs.toList.reverse)
          (ty₂.instantiateList fvs.toList.reverse) = .ok true →
        ∀ v' s', (do
          let fvs' := fvs.push (Expr.fvar depth (Expr.instantiateRev ty₂ fvs))
          unless ← (coreKnotI mode (mkFEnv env) f).defeq (depth + 1)
              (Expr.instantiateRev body₁ fvs') (Expr.instantiateRev body₂ fvs') do
            return false
          if mode.verifiedChecks && !(pwOk && (m₁.pw == m₂.pw)) then
            throw (CheckError.notImplemented (if lam then "sort-annotation mismatch (defeq-lam)"
              else "sort-annotation mismatch (defeq-forall)"))
          pure true : (CheckCM md) Bool) s₁ = .ok (v', s') →
        CSOK mode env s' ∧ ∃ r', (v' = r' ∧ (v' = true → pwOk = true)) ∧
          ∃ F, isDefEqCore mode env F depth
            (mkBinder lam (ty₁.instantiateList fvs.toList.reverse) (body₁.instantiateList fvs.toList.reverse 1) m₁)
            (mkBinder lam (ty₂.instantiateList fvs.toList.reverse) (body₂.instantiateList fvs.toList.reverse 1) m₂) = .ok r' := by
      intro s₁ F₁ hs₁ hF₁ v' s' hr
      let fvs' := fvs.push (Expr.fvar depth (Expr.instantiateRev ty₂ fvs))
      have hob₁Eq : Expr.instantiateRev body₁ fvs' =
          (body₁.instantiateList fvs.toList.reverse 1).instantiate1
            (.fvar depth (ty₂.instantiateList fvs.toList.reverse)) := by
        rw [Expr.instantiateRev_spec, toListRev_push, hdom₂Eq, Expr.instantiateList_cons]
      have hob₂Eq : Expr.instantiateRev body₂ fvs' =
          (body₂.instantiateList fvs.toList.reverse 1).instantiate1
            (.fvar depth (ty₂.instantiateList fvs.toList.reverse)) := by
        rw [Expr.instantiateRev_spec, toListRev_push, hdom₂Eq, Expr.instantiateList_cons]
      have hwob₁ := Expr.WScoped.instantiate1 hw₂.1 0 hw₁.2
      have hwob₂ := Expr.WScoped.instantiate1 hw₂.1 0 hw₂.2
      simp only [Bind.bind, StateT.bind, Except.bind] at hr
      cases hbodRun : (coreKnotI mode (mkFEnv env) f).defeq (depth + 1)
          (Expr.instantiateRev body₁ fvs') (Expr.instantiateRev body₂ fvs') s₁ with
      | error e => rw [hbodRun] at hr; exact nomatch hr
      | ok pr₂ =>
        obtain ⟨bodOk, s₂⟩ := pr₂
        rw [hbodRun] at hr
        dsimp only at hr
        obtain ⟨hs₂, bodOk', rfl, F₂, hF₂⟩ := ih.defeq hs₁ hob₁Eq hob₂Eq hwob₁ hwob₂ bodOk s₂ hbodRun
        cases bodOk with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, pure, StateT.pure, Except.pure,
            Except.ok.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          obtain ⟨F', hF'⟩ := isDefEqCore_mkBinder_step.2.1 hF₁ hF₂
          exact ⟨hs₂, false, ⟨rfl, fun h => nomatch h⟩, F', hF'⟩
        | true =>
          simp only [↓reduceIte, hμ, Bool.true_and] at hr
          cases hpw' : (pwOk && (m₁.pw == m₂.pw)) with
          | false =>
            simp only [hpw', Bool.not_false, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
              StateT.lift, Except.bind, Except.pure] at hr
            exact nomatch hr
          | true =>
            simp only [hpw', Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
            obtain ⟨rfl, rfl⟩ := hr
            obtain ⟨hpw0, hm⟩ := Bool.and_eq_true _ _ |>.mp hpw'
            obtain ⟨F', hF'⟩ := isDefEqCore_mkBinder_step.2.2 hF₁ hF₂ (fun _ => eq_of_beq hm)
            exact ⟨hs₂, true, ⟨rfl, fun _ => hpw0⟩, F', hF'⟩
    intro v' s' hr
    by_cases hty : (ty₁ == ty₂) = true
    · rw [if_pos hty] at hr
      simp only [pure_bind, ↓reduceIte] at hr
      have hteq : ty₁ = ty₂ := beq_sound hty
      exact hleaf hs (by rw [hteq]; exact isDefEqCore_self_one depth _) v' s' hr
    · rw [if_neg hty] at hr
      simp only [Bind.bind, StateT.bind, Except.bind] at hr
      cases hdomRun : (coreKnotI mode (mkFEnv env) f).defeq depth
          (Expr.instantiateRev ty₁ fvs) (Expr.instantiateRev ty₂ fvs) s₀ with
      | error e => rw [hdomRun] at hr; exact nomatch hr
      | ok pr =>
        obtain ⟨domOk, s₁⟩ := pr
        rw [hdomRun] at hr
        dsimp only at hr
        obtain ⟨hs₁, domOk', rfl, F₁, hF₁⟩ := ih.defeq hs hdom₁Eq hdom₂Eq hw₁.1 hw₂.1 domOk s₁ hdomRun
        cases domOk with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, pure, StateT.pure, Except.pure,
            Except.ok.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          obtain ⟨F', hF'⟩ := isDefEqCore_mkBinder_step.1 hF₁
          exact ⟨hs₁, false, ⟨rfl, fun h => nomatch h⟩, F', hF'⟩
        | true =>
          simp only [↓reduceIte] at hr
          exact hleaf hs₁ hF₁ v' s' hr
  | succ fuel ihFuel =>
    intro depth fvs pwOk ty₁ body₁ m₁ ty₂ body₂ m₂ s₀ hs hw₁ hw₂
    unfold defeqBindersI
    dsimp only
    rw [mkBinder_instList, mkBinder_WScoped] at hw₁ hw₂
    rw [mkBinder_instList, mkBinder_instList]
    have hdom₁Eq : Expr.instantiateRev ty₁ fvs = ty₁.instantiateList fvs.toList.reverse :=
      Expr.instantiateRev_spec
    have hdom₂Eq : Expr.instantiateRev ty₂ fvs = ty₂.instantiateList fvs.toList.reverse :=
      Expr.instantiateRev_spec
    have hcont : ∀ {s₁ : CState md} {F₁ : Nat}, CSOK mode env s₁ →
        isDefEqCore mode env F₁ depth (ty₁.instantiateList fvs.toList.reverse)
          (ty₂.instantiateList fvs.toList.reverse) = .ok true →
        ∀ v' s', ((match fuel + 1, binderPair? lam body₁ body₂ with
          | fuel' + 1, some (ty₁', body₁', m₁', ty₂', body₂', m₂') =>
            defeqBindersI mode (coreKnotI mode (mkFEnv env) f) lam fuel' (depth + 1)
              (fvs.push (Expr.fvar depth (Expr.instantiateRev ty₂ fvs)))
              (pwOk && (m₁.pw == m₂.pw)) ty₁' body₁' m₁' ty₂' body₂' m₂'
          | _, _ =>
            (coreKnotI mode (mkFEnv env) f).defeq (depth + 1)
                (Expr.instantiateRev body₁ (fvs.push (Expr.fvar depth (Expr.instantiateRev ty₂ fvs))))
                (Expr.instantiateRev body₂ (fvs.push (Expr.fvar depth (Expr.instantiateRev ty₂ fvs)))) >>=
              fun b => if b = true then
                if (mode.verifiedChecks && !(pwOk && (m₁.pw == m₂.pw))) = true then
                  (throw (CheckError.notImplemented (if lam then "sort-annotation mismatch (defeq-lam)"
                    else "sort-annotation mismatch (defeq-forall)")) : (CheckCM md) Unit) >>= fun _ => pure true
                else pure true
              else pure false) : (CheckCM md) Bool) s₁ = .ok (v', s') →
        CSOK mode env s' ∧ ∃ r', (v' = r' ∧ (v' = true → pwOk = true)) ∧
          ∃ F, isDefEqCore mode env F depth
            (mkBinder lam (ty₁.instantiateList fvs.toList.reverse) (body₁.instantiateList fvs.toList.reverse 1) m₁)
            (mkBinder lam (ty₂.instantiateList fvs.toList.reverse) (body₂.instantiateList fvs.toList.reverse 1) m₂) = .ok r' := by
      intro s₁ F₁ hs₁ hF₁ v' s' hr
      let fvs' := fvs.push (Expr.fvar depth (Expr.instantiateRev ty₂ fvs))
      have hob₁Eq : body₁.instantiateList fvs'.toList.reverse =
          (body₁.instantiateList fvs.toList.reverse 1).instantiate1
            (.fvar depth (ty₂.instantiateList fvs.toList.reverse)) := by
        rw [toListRev_push, hdom₂Eq, Expr.instantiateList_cons]
      have hob₂Eq : body₂.instantiateList fvs'.toList.reverse =
          (body₂.instantiateList fvs.toList.reverse 1).instantiate1
            (.fvar depth (ty₂.instantiateList fvs.toList.reverse)) := by
        rw [toListRev_push, hdom₂Eq, Expr.instantiateList_cons]
      have hwob₁ := Expr.WScoped.instantiate1 hw₂.1 0 hw₁.2
      have hwob₂ := Expr.WScoped.instantiate1 hw₂.1 0 hw₂.2
      cases hbp : binderPair? lam body₁ body₂ with
      | some tup =>
        obtain ⟨ty₁', body₁', m₁', ty₂', body₂', m₂'⟩ := tup
        rw [hbp] at hr
        dsimp only at hr
        obtain ⟨hb₁, hb₂⟩ := binderPair?_some hbp
        have hstepSim := ihFuel (depth + 1) fvs' (pwOk && (m₁.pw == m₂.pw))
          ty₁' body₁' m₁' ty₂' body₂' m₂' hs₁
          (by rw [← hb₁, hob₁Eq]; exact hwob₁)
          (by rw [← hb₂, hob₂Eq]; exact hwob₂)
        obtain ⟨hs₂, r', ⟨rfl, hrpw⟩, F₂, hF₂⟩ := hstepSim v' s' hr
        rw [← hb₁, ← hb₂, hob₁Eq, hob₂Eq] at hF₂
        cases v' with
        | false =>
          obtain ⟨F', hF'⟩ := isDefEqCore_mkBinder_step.2.1 hF₁ hF₂
          exact ⟨hs₂, false, ⟨rfl, fun h => nomatch h⟩, F', hF'⟩
        | true =>
          have hpw' := hrpw rfl
          obtain ⟨hpw0, hm⟩ := Bool.and_eq_true _ _ |>.mp hpw'
          obtain ⟨F', hF'⟩ := isDefEqCore_mkBinder_step.2.2 hF₁ hF₂ (fun _ => eq_of_beq hm)
          exact ⟨hs₂, true, ⟨rfl, fun _ => hpw0⟩, F', hF'⟩
      | none =>
        rw [hbp] at hr
        dsimp only at hr
        have he₁ : Expr.instantiateRev body₁ fvs' =
            (body₁.instantiateList fvs.toList.reverse 1).instantiate1
              (.fvar depth (ty₂.instantiateList fvs.toList.reverse)) := by
          rw [Expr.instantiateRev_spec, hob₁Eq]
        have he₂ : Expr.instantiateRev body₂ fvs' =
            (body₂.instantiateList fvs.toList.reverse 1).instantiate1
              (.fvar depth (ty₂.instantiateList fvs.toList.reverse)) := by
          rw [Expr.instantiateRev_spec, hob₂Eq]
        simp only [Bind.bind, StateT.bind, Except.bind] at hr
        cases hbodRun : (coreKnotI mode (mkFEnv env) f).defeq (depth + 1)
            (Expr.instantiateRev body₁ fvs') (Expr.instantiateRev body₂ fvs') s₁ with
        | error e => rw [hbodRun] at hr; exact nomatch hr
        | ok pr₂ =>
          obtain ⟨bodOk, s₂⟩ := pr₂
          rw [hbodRun] at hr
          dsimp only at hr
          obtain ⟨hs₂, bodOk', rfl, F₂, hF₂⟩ := ih.defeq hs₁ he₁ he₂ hwob₁ hwob₂ bodOk s₂ hbodRun
          cases bodOk with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, pure, StateT.pure, Except.pure,
              Except.ok.injEq, Prod.mk.injEq] at hr
            obtain ⟨rfl, rfl⟩ := hr
            obtain ⟨F', hF'⟩ := isDefEqCore_mkBinder_step.2.1 hF₁ hF₂
            exact ⟨hs₂, false, ⟨rfl, fun h => nomatch h⟩, F', hF'⟩
          | true =>
            simp only [↓reduceIte, hμ, Bool.true_and] at hr
            cases hpw' : (pwOk && (m₁.pw == m₂.pw)) with
            | false =>
              simp only [hpw', Bool.not_false, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
                StateT.lift, Except.bind, Except.pure] at hr
              exact nomatch hr
            | true =>
              simp only [hpw', Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
              obtain ⟨rfl, rfl⟩ := hr
              obtain ⟨hpw0, hm⟩ := Bool.and_eq_true _ _ |>.mp hpw'
              obtain ⟨F', hF'⟩ := isDefEqCore_mkBinder_step.2.2 hF₁ hF₂ (fun _ => eq_of_beq hm)
              exact ⟨hs₂, true, ⟨rfl, fun _ => hpw0⟩, F', hF'⟩
    intro v' s' hr
    by_cases hty : (ty₁ == ty₂) = true
    · rw [if_pos hty] at hr
      simp only [pure_bind, ↓reduceIte] at hr
      have hteq : ty₁ = ty₂ := beq_sound hty
      exact hcont hs (by rw [hteq]; exact isDefEqCore_self_one depth _) v' s' hr
    · rw [if_neg hty] at hr
      simp only [Bind.bind, StateT.bind, Except.bind] at hr
      cases hdomRun : (coreKnotI mode (mkFEnv env) f).defeq depth
          (Expr.instantiateRev ty₁ fvs) (Expr.instantiateRev ty₂ fvs) s₀ with
      | error e => rw [hdomRun] at hr; exact nomatch hr
      | ok pr =>
        obtain ⟨domOk, s₁⟩ := pr
        rw [hdomRun] at hr
        dsimp only at hr
        obtain ⟨hs₁, domOk', rfl, F₁, hF₁⟩ := ih.defeq hs hdom₁Eq hdom₂Eq hw₁.1 hw₂.1 domOk s₁ hdomRun
        cases domOk with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, pure, StateT.pure, Except.pure,
            Except.ok.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          obtain ⟨F', hF'⟩ := isDefEqCore_mkBinder_step.1 hF₁
          exact ⟨hs₁, false, ⟨rfl, fun h => nomatch h⟩, F', hF'⟩
        | true =>
          simp only [↓reduceIte] at hr
          exact hcont hs₁ hF₁ v' s' hr

/-- Extract a `quickDefEq` verdict from an `isDefEqCore` verdict on two
distinct binders of the same kind. -/
private theorem quickDefEq_of_isDefEqCore_mkBinder {lam : Bool} {F d : Nat}
    {t₁ b₁ t₂ b₂ : Expr md} {m₁ m₂ : BinderMeta} {v : Bool}
    (hneq : (mkBinder lam t₁ b₁ m₁ == mkBinder lam t₂ b₂ m₂) = false)
    (h : isDefEqCore mode env F d (mkBinder lam t₁ b₁ m₁) (mkBinder lam t₂ b₂ m₂) = .ok v) :
    ∃ F', (quickDefEq mode (fueledFns mode env) d
      (mkBinder lam t₁ b₁ m₁) (mkBinder lam t₂ b₂ m₂)).val F' = .ok (some v) := by
  cases F with
  | zero => exact nomatch h
  | succ F =>
    cases F with
    | zero =>
      rw [isDefEqCore_succ, defeqBody.eq_def] at h
      have hbt : (mkBinder lam t₂ b₂ m₂).isBoolTrue = false := by cases lam <;> rfl
      simp only [hneq, Bool.false_eq_true, ↓reduceIte, hbt, Bool.false_and,
        pure_bind, Bind.bind, Except.bind, pure, Except.pure] at h
      have hwc0 : (pureFns mode env 0).whnfCore true d (mkBinder lam t₁ b₁ m₁) =
          .error (.internal "fuel exhausted: whnfCore") := rfl
      rw [hwc0] at h
      exact nomatch h
    | succ F =>
      rw [isDefEqCore_succ, defeqBody.eq_def] at h
      have hbt : (mkBinder lam t₂ b₂ m₂).isBoolTrue = false := by cases lam <;> rfl
      simp only [hneq, Bool.false_eq_true, ↓reduceIte, hbt, Bool.false_and,
        pure_bind, Bind.bind, Except.bind, pure, Except.pure] at h
      have hwc1 : (pureFns mode env (F + 1)).whnfCore true d (mkBinder lam t₁ b₁ m₁) =
          .ok (mkBinder lam t₁ b₁ m₁) := mkBinder_whnfCore lam true F d t₁ b₁ m₁
      have hwc2 : (pureFns mode env (F + 1)).whnfCore true d (mkBinder lam t₂ b₂ m₂) =
          .ok (mkBinder lam t₂ b₂ m₂) := mkBinder_whnfCore lam true F d t₂ b₂ m₂
      rw [hwc1, hwc2] at h
      dsimp only at h
      have hq_not_none : quickDefEq mode (pureFns mode env (F + 1)) d
          (mkBinder lam t₁ b₁ m₁) (mkBinder lam t₂ b₂ m₂) ≠ .ok none := by
        unfold quickDefEq
        rw [if_neg (by simp [hneq])]
        cases lam <;> simp only [mkBinder, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
        · cases (pureFns mode env (F + 1)).defeq d t₁ t₂ with
          | error _ => intro hc; exact nomatch hc
          | ok r₁ =>
            cases r₁ with
            | false => intro hc; exact nomatch hc
            | true =>
              cases (pureFns mode env (F + 1)).defeq (d + 1) (b₁.instantiate1 (.fvar d t₂))
                  (b₂.instantiate1 (.fvar d t₂)) with
              | error _ => intro hc; exact nomatch hc
              | ok r₂ =>
                cases r₂ with
                | false => intro hc; exact nomatch hc
                | true =>
                  by_cases hpw : (mode.verifiedChecks && !(m₁.pw == m₂.pw)) = true
                  · simp [hpw, throw, Except.bind]
                  · simp [hpw]
        · cases (pureFns mode env (F + 1)).defeq d t₁ t₂ with
          | error _ => intro hc; exact nomatch hc
          | ok r₁ =>
            cases r₁ with
            | false => intro hc; exact nomatch hc
            | true =>
              cases (pureFns mode env (F + 1)).defeq (d + 1) (b₁.instantiate1 (.fvar d t₂))
                  (b₂.instantiate1 (.fvar d t₂)) with
              | error _ => intro hc; exact nomatch hc
              | ok r₂ =>
                cases r₂ with
                | false => intro hc; exact nomatch hc
                | true =>
                  by_cases hpw : (mode.verifiedChecks && !(m₁.pw == m₂.pw)) = true
                  · simp [hpw, throw, Except.bind]
                  · simp [hpw]
      cases hq : quickDefEq mode (pureFns mode env (F + 1)) d
          (mkBinder lam t₁ b₁ m₁) (mkBinder lam t₂ b₂ m₂) with
      | error e => rw [hq] at h; exact nomatch h
      | ok o =>
        cases o with
        | none => exact absurd hq hq_not_none
        | some v' =>
          rw [hq] at h
          simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          refine ⟨F + 1, ?_⟩
          rw [quickDefEq_atF]
          exact hq

/-- The binder arms of `quickDefEq` (∀ and λ alike), backed by the batched
telescope loop `defeqBindersI` (task #520). -/
private theorem quickBinderC (hμ : mode.verifiedChecks = true) (ih : SSimC mode env f)
    (lam : Bool) {d : Nat} {t₁ b₁ t₂ b₂ : Expr md} {m₁ m₂ : BinderMeta}
    {s₀ : CState md} (hs : CSOK mode env s₀)
    (hneq : (mkBinder lam t₁ b₁ m₁ == mkBinder lam t₂ b₂ m₂) = false)
    (hw₁ : Expr.WScoped d (mkBinder lam t₁ b₁ m₁))
    (hw₂ : Expr.WScoped d (mkBinder lam t₂ b₂ m₂)) :
    SimC mode env s₀ RelVC
      (defeqBindersI mode (coreKnotI mode (mkFEnv env) f) lam defeqBindersFuel d #[] true
          t₁ b₁ m₁ t₂ b₂ m₂ >>= fun ok => pure (some ok))
      (quickDefEq mode (fueledFns mode env) d (mkBinder lam t₁ b₁ m₁) (mkBinder lam t₂ b₂ m₂)) := by
  have hsim := defeqBindersC_sim hμ ih lam defeqBindersFuel d #[] true t₁ b₁ m₁ t₂ b₂ m₂ hs
    (by rw [toListRev_empty, Expr.instantiateList_nil]; exact hw₁)
    (by rw [toListRev_empty, Expr.instantiateList_nil]; exact hw₂)
  rw [toListRev_empty, Expr.instantiateList_nil, Expr.instantiateList_nil] at hsim
  intro v' s' hr
  simp only [Bind.bind, StateT.bind, Except.bind] at hr
  cases hrun : defeqBindersI mode (coreKnotI mode (mkFEnv env) f) lam defeqBindersFuel d #[] true
      t₁ b₁ m₁ t₂ b₂ m₂ s₀ with
  | error e => rw [hrun] at hr; exact nomatch hr
  | ok pr =>
    obtain ⟨ok, s₁⟩ := pr
    rw [hrun] at hr
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨hs₁, ok', ⟨rfl, _⟩, F, hF⟩ := hsim ok s₁ hrun
    obtain ⟨F', hF'⟩ := quickDefEq_of_isDefEqCore_mkBinder hneq hF
    exact ⟨hs₁, some ok, rfl, F', hF'⟩

/-- The easy cases simulate their specification. -/
theorem quickDefEqC_sim (hμ : mode.verifiedChecks = true) (ih : SSimC mode env f)
    {d : Nat} {i j : Expr md} {a b : Expr md} {s₀ : CState md} (hs : CSOK mode env s₀)
    (hdena : RelC i a) (hdenb : RelC j b)
    (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b) :
    SimC mode env s₀ RelVC
      (quickDefEqI mode (coreKnotI mode (mkFEnv env) f) d i j)
      (quickDefEq mode (fueledFns mode env) d a b) := by
  obtain rfl := hdena
  obtain rfl := hdenb
  unfold quickDefEqI
  by_cases hab : (i == j) = true
  · rw [if_pos hab]
    unfold quickDefEq
    rw [if_pos hab]
    exact SimC.pure hs rfl
  have hneq : (i == j) = false := Bool.eq_false_iff.mpr hab
  rw [if_neg hab]
  cases i <;> cases j <;> (try (unfold quickDefEq; rw [if_neg hab]; exact SimC.pure hs rfl))
  case sort.sort u₁ u₂ =>
    unfold quickDefEq
    rw [if_neg hab]
    refine SimC.bind_left (isEquivLM_eff hs u₁ u₂)
      (fun sE o hsE ho => ?_)
    subst ho
    refine SimC.bind (SimC.liftFueled _ _ hsE)
      (fun s₁ ok ok' hs₁ hP => ?_)
    obtain rfl : ok = ok' := hP
    exact SimC.pure hs₁ rfl
  case forallE.forallE t₁ b₁ m₁ t₂ b₂ m₂ =>
    exact quickBinderC hμ ih false hs hneq hwa hwb
  case lam.lam t₁ b₁ m₁ t₂ b₂ m₂ =>
    exact quickBinderC hμ ih true hs hneq hwa hwb

/-- Offsets simulate their specification. -/
theorem defeqOffsetC_sim (ih : SSimC mode env f)
    {d : Nat} {i j : Expr md} {a b : Expr md} {s₀ : CState md} (hs : CSOK mode env s₀)
    (hdena : RelC i a) (hdenb : RelC j b)
    (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b) :
    SimC mode env s₀ RelVC
      (defeqOffsetI (coreKnotI mode (mkFEnv env) f) d i j)
      (defeqOffset (fueledFns mode env) d a b) := by
  obtain rfl := hdena
  obtain rfl := hdenb
  unfold defeqOffsetI defeqOffset
  by_cases hz : (i.isNatZero && j.isNatZero) = true
  · rw [if_pos hz, if_pos hz]
    exact SimC.pure hs rfl
  rw [if_neg hz, if_neg hz]
  by_cases hl : (i.isLit && j.isLit) = true
  · rw [if_pos hl, if_pos hl]
    exact SimC.pure hs rfl
  rw [if_neg hl, if_neg hl]
  cases hx : i.natPred? <;> cases hy : j.natPred? <;> (try exact SimC.pure hs rfl)
  rename_i x y
  dsimp only
  refine SimC.bind (ih.defeq hs rfl rfl (natPred?_WScoped hx hwa)
    (natPred?_WScoped hy hwb)) (fun s₁ v v' hs₁ hP => ?_)
  obtain rfl : v = v' := hP
  exact SimC.pure hs₁ rfl

/-- `try_unfold_proj_app` simulates its specification. -/
theorem tryUnfoldProjAppC_sim (ih : SSimC mode env f)
    {d : Nat} {i : Expr md} {e : Expr md} {s₀ : CState md} (hs : CSOK mode env s₀)
    (hden : RelC i e) (hw : Expr.WScoped d e) :
    SimC mode env s₀ (RelOC d)
      (tryUnfoldProjAppI (coreKnotI mode (mkFEnv env) f) d i)
      (tryUnfoldProjApp (fueledFns mode env) d e) := by
  obtain rfl := hden
  unfold tryUnfoldProjAppI tryUnfoldProjApp
  by_cases hp : i.headIsProj = true
  · rw [if_pos hp, if_pos hp]
    refine SimC.bind (ih.whnfCore hs rfl hw) (fun s₁ e' e'x hs₁ hP => ?_)
    obtain ⟨rfl, hwe'⟩ := hP
    by_cases he : (e' == i) = true
    · rw [if_pos he, if_pos he]
      exact SimC.pure hs₁ trivial
    · rw [if_neg he, if_neg he]
      exact SimC.pure hs₁ (show RelEC d e' e' from ⟨rfl, hwe'⟩)
  · rw [if_neg hp, if_neg hp]
    exact SimC.pure hs trivial

/-- The end of a step simulates its specification. -/
theorem deltaQuickC_sim (hμ : mode.verifiedChecks = true) (ih : SSimC mode env f)
    {d : Nat} {i j : Expr md} {a b : Expr md} {s₀ : CState md} (hs : CSOK mode env s₀)
    (hdena : RelC i a) (hdenb : RelC j b)
    (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b) :
    SimC mode env s₀ (RelDSC d)
      (deltaQuickI mode (coreKnotI mode (mkFEnv env) f) d i j)
      (deltaQuick mode (fueledFns mode env) d a b) := by
  obtain rfl := hdena
  obtain rfl := hdenb
  unfold deltaQuickI deltaQuick
  refine SimC.bind (quickDefEqC_sim hμ ih hs rfl rfl hwa hwb)
    (fun s₁ o o' hs₁ hP => ?_)
  obtain rfl : o = o' := hP
  match o with
  | none =>
    exact SimC.pure hs₁ ⟨rfl, fun x y h => by
      cases h
      exact ⟨hwa, hwb⟩⟩
  | some true => exact SimC.pure hs₁ ⟨rfl, fun _ _ h => nomatch h⟩
  | some false => exact SimC.pure hs₁ ⟨rfl, fun _ _ h => nomatch h⟩

/-- `unfoldInfoC` returns `none` iff `unfoldableHead` is `false`. -/
private theorem unfoldInfoC_none {e : Expr md}
    (h : unfoldInfoC (mkFEnv env) e = none) :
    unfoldableHead env e = false := by
  unfold unfoldInfoC at h
  unfold unfoldableHead
  cases hg : Expr.getAppFn e with
  | const n us =>
    rw [hg] at h; dsimp only at h ⊢
    rw [mkFEnv_find?] at h
    cases hf : env.find? n with
    | none => rfl
    | some ci =>
      rw [hf] at h
      cases ci with
      | defnInfo cv v hint =>
        dsimp only at h ⊢
        by_cases hlen : us.length = cv.levelParams.length
        · simp [sameLen_eq, hlen] at h
        · exact beq_false_of_ne hlen
      | _ => rfl
  | _ => rfl

/-- `unfoldInfoC` returns `some` iff the head is an unfoldable definition,
exposing its info, `unfoldableHead = true`, and `headHint`. -/
private theorem unfoldInfoC_some {e : Expr md}
    {n : Key md} {us : List Level} {cv : ConstantVal md} {v : Expr md} {h : ReducibilityHint}
    (hs : unfoldInfoC (mkFEnv env) e = some (n, us, cv, v, h)) :
    Expr.getAppFn e = .const n us ∧
    env.find? n = some (.defnInfo cv v h) ∧
    us.length = cv.levelParams.length ∧
    unfoldableHead env e = true ∧
    headHint env e = h := by
  unfold unfoldInfoC at hs
  cases hg : Expr.getAppFn e with
  | const n' us' =>
    rw [hg] at hs; dsimp only at hs
    rw [mkFEnv_find?] at hs
    cases hf : env.find? n' with
    | none => rw [hf] at hs; exact nomatch hs
    | some ci =>
      rw [hf] at hs
      cases ci with
      | defnInfo cv' v' h' =>
        dsimp only at hs
        rw [sameLen_eq] at hs
        by_cases hlen : (us'.length == cv'.levelParams.length) = true
        · rw [if_pos hlen] at hs
          cases hs
          have hl : us.length = cv.levelParams.length := eq_of_beq hlen
          refine ⟨rfl, hf, hl, ?_, ?_⟩
          · unfold unfoldableHead; rw [hg]; dsimp only; rw [hf]; simp [hl]
          · unfold headHint; rw [hg]; dsimp only; rw [hf]
        · rw [if_neg hlen] at hs; exact nomatch hs
      | _ => exact nomatch hs
  | _ => rw [hg] at hs; exact nomatch hs

private def isAppExpr : Expr md → Bool
  | .app _ _ => true
  | _ => false

private theorem sameConstHeads_of_getAppFn {a b : Expr md} {na nb : Key md} {usa usb : List Level}
    (ha : a.getAppFn = .const na usa) (hb : b.getAppFn = .const nb usb) :
    sameConstHeads a b = (isAppExpr a && isAppExpr b && (na == nb)) := by
  cases a <;> cases b <;> try rfl
  case app.app f₁ x₁ f₂ x₂ =>
    change (match f₁.getAppFn, f₂.getAppFn with | .const n₁ _, .const n₂ _ => n₁ == n₂ | _, _ => false) = _
    have h1 : f₁.getAppFn = .const na usa := ha
    have h2 : f₂.getAppFn = .const nb usb := hb
    rw [h1, h2]
    simp [isAppExpr]

/-- One-side unfold via `unfoldWithInfoI` + cheap `whnfCore` + `deltaQuick`. -/
private theorem unfoldWithInfoQuickLC (hμ : mode.verifiedChecks = true) (ih : SSimC mode env f)
    (henv : EnvWF env) {d : Nat} {a b : Expr md} {na : Key md} {usa : List Level}
    {cva : ConstantVal md} {va : Expr md} {ha : ReducibilityHint}
    {s₀ : CState md} (hs : CSOK mode env s₀)
    (hfn : a.getAppFn = .const na usa)
    (hfind : env.find? na = some (.defnInfo cva va ha))
    (hlen : usa.length = cva.levelParams.length)
    (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b) :
    SimC mode env s₀ (RelDSC d)
      (unfoldWithInfoI na usa cva va a >>= fun a₂ =>
        (coreKnotI mode (mkFEnv env) f).whnfCore true d a₂ >>= fun a₃ =>
        deltaQuickI mode (coreKnotI mode (mkFEnv env) f) d a₃ b)
      (match unfoldDefinition env a with
        | some a₂ => do
          let a₃ ← (fueledFns mode env).whnfCore true d a₂
          deltaQuick mode (fueledFns mode env) d a₃ b
        | none => pure .unknown) := by
  refine SimC.bind_left (unfoldWithInfoI_eff hs hfn hfind hlen)
    (fun s₁ a₂ hs₁ hua => ?_)
  rw [hua]
  dsimp only
  refine SimC.bind (ih.whnfCore hs₁ rfl (unfoldDefinition_WScoped henv hua hwa))
    (fun s₂ a₃ a₃x hs₂ hP => ?_)
  exact deltaQuickC_sim hμ ih hs₂ hP.1 rfl hP.2 hwb

private theorem unfoldWithInfoQuickRC (hμ : mode.verifiedChecks = true) (ih : SSimC mode env f)
    (henv : EnvWF env) {d : Nat} {a b : Expr md} {nb : Key md} {usb : List Level}
    {cvb : ConstantVal md} {vb : Expr md} {hb : ReducibilityHint}
    {s₀ : CState md} (hs : CSOK mode env s₀)
    (hfn : b.getAppFn = .const nb usb)
    (hfind : env.find? nb = some (.defnInfo cvb vb hb))
    (hlen : usb.length = cvb.levelParams.length)
    (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b) :
    SimC mode env s₀ (RelDSC d)
      (unfoldWithInfoI nb usb cvb vb b >>= fun b₂ =>
        (coreKnotI mode (mkFEnv env) f).whnfCore true d b₂ >>= fun b₃ =>
        deltaQuickI mode (coreKnotI mode (mkFEnv env) f) d a b₃)
      (match unfoldDefinition env b with
        | some b₂ => do
          let b₃ ← (fueledFns mode env).whnfCore true d b₂
          deltaQuick mode (fueledFns mode env) d a b₃
        | none => pure .unknown) := by
  refine SimC.bind_left (unfoldWithInfoI_eff hs hfn hfind hlen)
    (fun s₁ b₂ hs₁ hub => ?_)
  rw [hub]
  dsimp only
  refine SimC.bind (ih.whnfCore hs₁ rfl (unfoldDefinition_WScoped henv hub hwb))
    (fun s₂ b₃ b₃x hs₂ hP => ?_)
  exact deltaQuickC_sim hμ ih hs₂ rfl hP.1 hwa hP.2

/-- One lazy-delta step simulates its specification. -/
theorem lazyDeltaStepC_sim (hμ : mode.verifiedChecks = true) (ih : SSimC mode env f)
    (henv : EnvWF env)
    {d : Nat} {i j : Expr md} {a b : Expr md} {s₀ : CState md} (hs : CSOK mode env s₀)
    (hdena : RelC i a) (hdenb : RelC j b)
    (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b) :
    SimC mode env s₀ (RelDSC d)
      (lazyDeltaStepI mode (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d i j)
      (lazyDeltaStep mode (fueledFns mode env) env d a b) := by
  obtain rfl := hdena
  obtain rfl := hdenb
  unfold lazyDeltaStepI lazyDeltaStep
  cases hua : unfoldInfoC (mkFEnv env) i with
  | none =>
    cases hub : unfoldInfoC (mkFEnv env) j with
    | none =>
      rw [unfoldInfoC_none hua, unfoldInfoC_none hub]
      exact SimC.pure hs ⟨rfl, fun _ _ h => nomatch h⟩
    | some tupb =>
      obtain ⟨nb, usb, cvb, vb, hb⟩ := tupb
      obtain ⟨hfnb, hfindb, hlenb, hunfb, _⟩ := unfoldInfoC_some hub
      rw [unfoldInfoC_none hua, hunfb]
      dsimp only
      refine SimC.bind (tryUnfoldProjAppC_sim ih hs rfl hwa)
        (fun s₁ o ox hs₁ hPo => ?_)
      cases o with
      | some a₂ =>
        cases ox with
        | none => exact absurd hPo (by simp [RelOC])
        | some a₂x =>
          obtain ⟨ha₂d, hwa₂⟩ := hPo
          exact deltaQuickC_sim hμ ih hs₁ ha₂d rfl hwa₂ hwb
      | none =>
        cases ox with
        | some _ => exact absurd hPo (by simp [RelOC])
        | none => exact unfoldWithInfoQuickRC hμ ih henv hs₁ hfnb hfindb hlenb hwa hwb
  | some tupa =>
    obtain ⟨na, usa, cva, va, ha⟩ := tupa
    obtain ⟨hfna, hfinda, hlena, hunfa, hhinta⟩ := unfoldInfoC_some hua
    cases hub : unfoldInfoC (mkFEnv env) j with
    | none =>
      rw [hunfa, unfoldInfoC_none hub]
      dsimp only
      refine SimC.bind (tryUnfoldProjAppC_sim ih hs rfl hwb)
        (fun s₁ o ox hs₁ hPo => ?_)
      cases o with
      | some b₂ =>
        cases ox with
        | none => exact absurd hPo (by simp [RelOC])
        | some b₂x =>
          obtain ⟨hb₂d, hwb₂⟩ := hPo
          exact deltaQuickC_sim hμ ih hs₁ rfl hb₂d hwa hwb₂
      | none =>
        cases ox with
        | some _ => exact absurd hPo (by simp [RelOC])
        | none => exact unfoldWithInfoQuickLC hμ ih henv hs₁ hfna hfinda hlena hwa hwb
    | some tupb =>
      obtain ⟨nb, usb, cvb, vb, hb⟩ := tupb
      obtain ⟨hfnb, hfindb, hlenb, hunfb, hhintb⟩ := unfoldInfoC_some hub
      rw [hunfa, hunfb]
      dsimp only
      rw [hhinta, hhintb]
      by_cases hlt₁ : ReducibilityHint.lt hb ha = true
      · rw [if_pos hlt₁, if_pos hlt₁]
        exact unfoldWithInfoQuickLC hμ ih henv hs hfna hfinda hlena hwa hwb
      rw [if_neg hlt₁, if_neg hlt₁]
      by_cases hlt₂ : ReducibilityHint.lt ha hb = true
      · rw [if_pos hlt₂, if_pos hlt₂]
        exact unfoldWithInfoQuickRC hμ ih henv hs hfnb hfindb hlenb hwa hwb
      rw [if_neg hlt₂, if_neg hlt₂]
      have hboth : ∀ {s₀ : CState md}, CSOK mode env s₀ → SimC mode env s₀ (RelDSC d)
          (unfoldWithInfoI na usa cva va i >>= fun a₂ =>
            unfoldWithInfoI nb usb cvb vb j >>= fun b₂ =>
            (coreKnotI mode (mkFEnv env) f).whnfCore true d a₂ >>= fun a₃ =>
            (coreKnotI mode (mkFEnv env) f).whnfCore true d b₂ >>= fun b₃ =>
            deltaQuickI mode (coreKnotI mode (mkFEnv env) f) d a₃ b₃)
          (match unfoldDefinition env i, unfoldDefinition env j with
            | some a₂, some b₂ => do
              let a₃ ← (fueledFns mode env).whnfCore true d a₂
              let b₃ ← (fueledFns mode env).whnfCore true d b₂
              deltaQuick mode (fueledFns mode env) d a₃ b₃
            | _, _ => pure .unknown) := by
        intro s₀ hs
        refine SimC.bind_left (unfoldWithInfoI_eff hs hfna hfinda hlena)
          (fun s₁ a₂ hs₁ hua' => ?_)
        refine SimC.bind_left (unfoldWithInfoI_eff hs₁ hfnb hfindb hlenb)
          (fun s₂ b₂ hs₂ hub' => ?_)
        rw [hua', hub']
        dsimp only
        refine SimC.bind (ih.whnfCore hs₂ rfl (unfoldDefinition_WScoped henv hua' hwa))
          (fun s₃ a₃ a₃x hs₃ hPa => ?_)
        refine SimC.bind (ih.whnfCore hs₃ rfl (unfoldDefinition_WScoped henv hub' hwb))
          (fun s₄ b₃ b₃x hs₄ hPb => ?_)
        exact deltaQuickC_sim hμ ih hs₄ hPa.1 hPb.1 hPa.2 hPb.2
      rw [sameConstHeads_of_getAppFn hfna hfnb]
      refine SimC.bind (P := RelVC) ?_ (fun s₇ sp sp' hs₇ hPsp => ?_)
      · by_cases hi : isAppExpr i = true
        · cases i with
          | app f₁ a₁ =>
            by_cases hj : isAppExpr j = true
            · cases j with
              | app f₂ a₂ =>
                simp only [isAppExpr, Bool.and_true, Bool.true_and]
                by_cases hsr : (ReducibilityHint.sameRegular ha hb && (na == nb)) = true
                · rw [if_pos hsr, if_pos hsr]
                  have hnab : na = nb := eq_of_beq ((Bool.and_eq_true _ _).mp hsr).2
                  unfold defeqSpine
                  rw [hfna, hfnb]
                  dsimp only
                  rw [Expr.appSpineLen_zero, Expr.appSpineLen_zero]
                  by_cases hlen : (Expr.app f₁ a₁).getAppArgs.length =
                      (Expr.app f₂ a₂).getAppArgs.length
                  · rw [if_pos (beq_iff_eq.mpr hlen), if_pos ⟨hnab, hlen⟩]
                    refine SimC.bind_left (isEquivListLM_eff hs) (fun s₁ o hs₁ ho => ?_)
                    subst ho
                    cases Level.isEquivList usa usb with
                    | some b =>
                      cases b with
                      | true => exact defEqAppArgsC_sim ih hs₁ hlen hwa hwb
                      | false => exact SimC.pure hs₁ rfl
                    | none => exact SimC.pure hs₁ rfl
                  · have hneq : ((Expr.app f₁ a₁).getAppArgs.length ==
                        (Expr.app f₂ a₂).getAppArgs.length) ≠ true :=
                      fun h => hlen (eq_of_beq h)
                    rw [if_neg hneq, if_neg (fun h => hlen h.2)]
                    exact SimC.pure hs rfl
                · rw [if_neg hsr, if_neg hsr]
                  exact SimC.pure hs rfl
              | _ => exact absurd hj (by simp [isAppExpr])
            · cases j with
              | app _ _ => exact absurd rfl hj
              | _ =>
                simp only [isAppExpr, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                exact SimC.pure hs rfl
          | _ => exact absurd hi (by simp [isAppExpr])
        · cases i with
          | app _ _ => exact absurd rfl hi
          | _ =>
            simp only [isAppExpr, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            exact SimC.pure hs rfl
      · obtain rfl : sp = sp' := hPsp
        cases sp with
        | true =>
          simp only [↓reduceIte]
          exact SimC.pure hs₇ ⟨rfl, fun _ _ h => nomatch h⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact hboth hs₇

/-- The lazy-delta loop simulates its specification, by induction on
its step budget. -/
theorem lazyDeltaReductionC_sim (hμ : mode.verifiedChecks = true) (ih : SSimC mode env f)
    (henv : EnvWF env) {d : Nat} :
    ∀ (n : Nat) {i j : Expr md} {a b : Expr md} {s₀ : CState md}, CSOK mode env s₀ →
      RelC i a → RelC j b → Expr.WScoped d a → Expr.WScoped d b →
      SimC mode env s₀ (RelLSC d)
        (lazyDeltaReductionI mode (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d n i j)
        (lazyDeltaReduction mode (fueledFns mode env) env d n a b)
  | 0, _, _, _, _, _, _, _, _, _, _ => SimC.throw
  | n + 1, i, j, _, _, s₀, hs, hda, hdb, hwa, hwb => by
    obtain rfl := hda
    obtain rfl := hdb
    simp only [lazyDeltaReductionI, lazyDeltaReduction]
    refine SimC.bind (defeqOffsetC_sim ih hs rfl rfl hwa hwb)
      (fun s₁ o o' hs₁ hP => ?_)
    obtain rfl : o = o' := hP
    cases o with
    | some v => exact SimC.pure hs₁ ⟨rfl, fun _ _ h => nomatch h⟩
    | none =>
    dsimp only
    refine SimC.pureB ?_
    rw [hasFvar_spec' rfl, hasFvar_spec' rfl]
    refine SimC.bind (reduceNatIfC_sim ih hs₁ rfl hwa _)
      (fun s₂ oa oax hs₂ hPa => ?_)
    cases oa with
    | some a₂ =>
      cases oax with
      | none => exact absurd hPa (by simp [RelOC])
      | some a₂x =>
        obtain ⟨ha₂d, hwa₂⟩ := hPa
        dsimp only
        refine SimC.bind (ih.defeq hs₂ ha₂d rfl hwa₂ hwb)
          (fun s₃ v v' hs₃ hv => ?_)
        obtain rfl : v = v' := hv
        exact SimC.pure hs₃ ⟨rfl, fun _ _ h => nomatch h⟩
    | none =>
      cases oax with
      | some a₂x => exact absurd hPa (by simp [RelOC])
      | none =>
      dsimp only
      refine SimC.bind (reduceNatIfC_sim ih hs₂ rfl hwb _)
        (fun s₃ ob obx hs₃ hPb => ?_)
      cases ob with
      | some b₂ =>
        cases obx with
        | none => exact absurd hPb (by simp [RelOC])
        | some b₂x =>
          obtain ⟨hb₂d, hwb₂⟩ := hPb
          dsimp only
          refine SimC.bind (ih.defeq hs₃ rfl hb₂d hwa hwb₂)
            (fun s₄ v v' hs₄ hv => ?_)
          obtain rfl : v = v' := hv
          exact SimC.pure hs₄ ⟨rfl, fun _ _ h => nomatch h⟩
      | none =>
        cases obx with
        | some b₂x => exact absurd hPb (by simp [RelOC])
        | none =>
        dsimp only
        refine SimC.bind (lazyDeltaStepC_sim hμ ih henv hs₃ rfl rfl hwa hwb)
          (fun s₄ st st' hs₄ hPs => ?_)
        obtain ⟨rfl, hsc⟩ := hPs
        cases st with
        | cont a' b' =>
          obtain ⟨hwa', hwb'⟩ := hsc a' b' rfl
          exact lazyDeltaReductionC_sim hμ ih henv n hs₄ rfl rfl hwa' hwb'
        | eq => exact SimC.pure hs₄ ⟨rfl, fun _ _ h => nomatch h⟩
        | diff => exact SimC.pure hs₄ ⟨rfl, fun _ _ h => nomatch h⟩
        | unknown => exact SimC.pure hs₄ ⟨rfl, fun x y h => by
            cases h
            exact ⟨hwa, hwb⟩⟩

/-- `lazy_delta_proj_reduction` simulates its specification. -/
theorem lazyDeltaProjReductionC_sim (hμ : mode.verifiedChecks = true) (ih : SSimC mode env f)
    (henv : EnvWF env) {d : Nat} {sn : Key md} {ip : Nat} :
    ∀ (n : Nat) {i j : Expr md} {a b : Expr md} {s₀ : CState md}, CSOK mode env s₀ →
      RelC i a → RelC j b → Expr.WScoped d a → Expr.WScoped d b →
      SimC mode env s₀ RelVC
        (lazyDeltaProjReductionI mode (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d sn ip
          n i j)
        (lazyDeltaProjReduction mode (fueledFns mode env) env d sn ip n a b)
  | 0, _, _, _, _, _, _, _, _, _, _ => SimC.throw
  | n + 1, i, j, _, _, s₀, hs, hda, hdb, hwa, hwb => by
    obtain rfl := hda
    obtain rfl := hdb
    simp only [lazyDeltaProjReductionI, lazyDeltaProjReduction]
    refine SimC.bind (lazyDeltaStepC_sim hμ ih henv hs rfl rfl hwa hwb)
      (fun s₁ st st' hs₁ hPs => ?_)
    obtain ⟨rfl, hsc⟩ := hPs
    cases st
    case cont a' b' =>
      obtain ⟨hwa', hwb'⟩ := hsc a' b' rfl
      exact lazyDeltaProjReductionC_sim hμ ih henv n hs₁ rfl rfl hwa' hwb'
    case eq => exact SimC.pure hs₁ rfl
    all_goals
      dsimp only
      refine SimC.bind (reduceProjCoreC_sim ih henv hs₁ rfl hwa)
        (fun s₂ ox oxx hs₂ hPx => ?_)
      cases ox with
      | none =>
        cases oxx with
        | some _ => exact absurd hPx (by simp [RelOC])
        | none => exact ih.defeq hs₂ rfl rfl hwa hwb
      | some x =>
        cases oxx with
        | none => exact absurd hPx (by simp [RelOC])
        | some xx =>
        obtain ⟨hxd, hwx⟩ := hPx
        dsimp only
        refine SimC.bind (reduceProjCoreC_sim ih henv hs₂ rfl hwb)
          (fun s₃ oy oyx hs₃ hPy => ?_)
        cases oy with
        | none =>
          cases oyx with
          | some _ => exact absurd hPy (by simp [RelOC])
          | none => exact ih.defeq hs₃ rfl rfl hwa hwb
        | some y =>
          cases oyx with
          | none => exact absurd hPy (by simp [RelOC])
          | some yx =>
          obtain ⟨hyd, hwy⟩ := hPy
          exact ih.defeq hs₃ hxd hyd hwx hwy

/-- The proj/proj check simulates its specification. -/
theorem defeqProjPairC_sim (hμ : mode.verifiedChecks = true) (ih : SSimC mode env f)
    (henv : EnvWF env)
    {d : Nat} {i j : Expr md} {a b : Expr md} {s₀ : CState md} (hs : CSOK mode env s₀)
    (hdena : RelC i a) (hdenb : RelC j b)
    (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b) :
    SimC mode env s₀ RelVC
      (defeqProjPairI mode (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d i j)
      (defeqProjPair mode (fueledFns mode env) env d a b) := by
  obtain rfl := hdena
  obtain rfl := hdenb
  unfold defeqProjPairI defeqProjPair
  cases i <;> cases j <;> (try exact SimC.pure hs rfl)
  case proj.proj s₁ i₁ e₁ s₂ i₂ e₂ =>
    dsimp only
    by_cases hii : (s₁ == s₂ && i₁ == i₂) = true
    · rw [if_pos hii, if_pos hii]
      exact lazyDeltaProjReductionC_sim hμ ih henv _ hs rfl rfl
        (by simpa only [Expr.WScoped] using hwa) (by simpa only [Expr.WScoped] using hwb)
    · rw [if_neg hii, if_neg hii]
      exact SimC.pure hs rfl

set_option maxHeartbeats 3200000 in
/-- The stuck comparison simulates its specification. -/
theorem defeqStuckC_sim (hμ : mode.verifiedChecks = true) (ih : SSimC mode env f)
    (henv : EnvWF env)
    {d : Nat} {i j : Expr md} {a b : Expr md} {s₀ : CState md} (hs : CSOK mode env s₀)
    (hdena : RelC i a) (hdenb : RelC j b)
    (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b) :
    SimC mode env s₀ RelVC
      (defeqStuckI mode (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d i j)
      (defeqStuck mode (fueledFns mode env) env d a b) := by
  obtain rfl := hdena
  obtain rfl := hdenb
  have haS : RelC i i := rfl
  have hbS : RelC j j := rfl
  unfold defeqStuckI defeqStuck
  cases i <;> cases j <;> dsimp only <;>
    first
    | exact stuckIrrelC_sim hμ ih henv hs haS hbS hwa hwb
    | exact defeqC_etaL_arm hμ ih henv hs haS rfl rfl hbS hwa hwb
    | exact defeqC_etaR_arm hμ ih henv hs haS rfl rfl hbS hwa hwb
    | skip
  case lit.app l f x =>
    cases l <;> cases f <;> dsimp only <;>
      first
      | exact stuckIrrelC_sim hμ ih henv hs haS hbS hwa hwb
      | skip
    rename_i str cf usf
    rw [strLitSupportedF_eq]
    refine SimC.bind_left (pureEq_eff hs (cf == stringOfListName))
      (fun s₆b bq hs₆b hbq => ?_)
    subst bq
    simp only [beq_iff_eq]
    by_cases hsc : cf = stringOfListName ∧ usf = [] ∧ strLitSupported env = true
    · rw [if_pos hsc, if_pos hsc]
      refine SimC.bind_left (pureC_eff hs₆b (strLitToConstructor str))
        (fun s₇ sc hs₇ hQs => ?_)
      exact ih.defeq hs₇ hQs hbS (strLitToConstructor_WScoped str d) hwb
    · rw [if_neg hsc, if_neg hsc]
      exact stuckIrrelC_sim hμ ih henv hs₆b haS hbS hwa hwb
  case app.lit f x l =>
    cases l <;> cases f <;> dsimp only <;>
      first
      | exact stuckIrrelC_sim hμ ih henv hs haS hbS hwa hwb
      | skip
    rename_i str cf usf
    rw [strLitSupportedF_eq]
    refine SimC.bind_left (pureEq_eff hs (cf == stringOfListName))
      (fun s₆b bq hs₆b hbq => ?_)
    subst bq
    simp only [beq_iff_eq]
    by_cases hsc : cf = stringOfListName ∧ usf = [] ∧ strLitSupported env = true
    · rw [if_pos hsc, if_pos hsc]
      refine SimC.bind_left (pureC_eff hs₆b (strLitToConstructor str))
        (fun s₇ sc hs₇ hQs => ?_)
      exact ih.defeq hs₇ haS hQs hwa (strLitToConstructor_WScoped str d)
    · rw [if_neg hsc, if_neg hsc]
      exact stuckIrrelC_sim hμ ih henv hs₆b haS hbS hwa hwb
  case fvar.fvar i₁ t₁ i₂ t₂ =>
    by_cases hij : (i₁ == i₂) = true
    · rw [if_pos hij, if_pos hij]
      exact SimC.pure hs rfl
    · rw [if_neg hij, if_neg hij]
      exact stuckIrrelC_sim hμ ih henv hs haS hbS hwa hwb
  case const.const c₁ us₁ c₂ us₂ =>
    by_cases hcc : c₁ = c₂
    · rw [if_pos hcc, if_pos hcc]
      refine SimC.bind_left (isEquivListLM_eff hs)
        (fun sE o hsE ho => ?_)
      subst ho
      refine SimC.bind (SimC.liftFueled _ _ hsE)
        (fun s₇ ok ok' hs₇ hPok => ?_)
      obtain rfl : ok = ok' := hPok
      cases ok with
      | true =>
        simp only [↓reduceIte]
        exact SimC.pure hs₇ rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact stuckIrrelC_sim hμ ih henv hs₇ haS hbS hwa hwb
    · rw [if_neg hcc, if_neg hcc]
      exact stuckIrrelC_sim hμ ih henv hs haS hbS hwa hwb
  case app.app f₁ x₁ f₂ x₂ =>
    rw [Expr.appSpineLen_zero, Expr.appSpineLen_zero]
    by_cases hlen : (Expr.app f₁ x₁).getAppArgs.length = (Expr.app f₂ x₂).getAppArgs.length
    · rw [if_pos (beq_iff_eq.mpr hlen), if_pos hlen]
      refine SimC.bind (ih.defeq hs rfl rfl hwa.getAppFn hwb.getAppFn)
        (fun s₇ r₁ r₁' hs₇ hP₁ => ?_)
      obtain rfl : r₁ = r₁' := hP₁
      cases r₁ with
      | true =>
        simp only [↓reduceIte]
        refine SimC.bind (defEqAppArgsC_sim ih hs₇ hlen hwa hwb)
          (fun s₈ r₂ r₂' hs₈ hP₂ => ?_)
        obtain rfl : r₂ = r₂' := hP₂
        cases r₂ with
        | true =>
          simp only [↓reduceIte]
          exact SimC.pure hs₈ rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact stuckIrrelC_sim hμ ih henv hs₈ haS hbS hwa hwb
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact stuckIrrelC_sim hμ ih henv hs₇ haS hbS hwa hwb
    · have hneq : ((Expr.app f₁ x₁).getAppArgs.length == (Expr.app f₂ x₂).getAppArgs.length) ≠ true :=
        fun h => hlen (eq_of_beq h)
      rw [if_neg hneq, if_neg hlen]
      exact stuckIrrelC_sim hμ ih henv hs haS hbS hwa hwb

theorem defeqBodyC_sim (hμ : mode.verifiedChecks = true) (ih : SSimC mode env f) (henv : EnvWF env)
    {d : Nat} {i j : Expr md} {a b : Expr md} {s₀ : CState md} (hs : CSOK mode env s₀)
    (hdena : RelC i a) (hdenb : RelC j b)
    (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b) :
    SimC mode env s₀ RelVC
      (defeqBodyI mode (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d i j)
      (defeqBody mode (fueledFns mode env) env d a b) := by
  obtain rfl := hdena
  obtain rfl := hdenb
  unfold defeqBodyI defeqBody
  by_cases hab : (i == j) = true
  · simp only [if_pos hab]
    exact SimC.pure hs rfl
  simp only [if_neg hab]
  refine SimC.pureB ?_
  rw [isBoolTrue_spec' rfl]
  refine SimC.pureB ?_
  rw [hasFvar_spec' rfl]
  refine SimC.bind (boolTrueShortcutIfC_sim ih hs rfl hwa _)
    (fun s₀b rbt rbtx hs₀b hPbt => ?_)
  cases hPbt
  cases rbt with
  | true =>
    simp only [↓reduceIte]
    exact SimC.pure hs₀b rfl
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine SimC.bind (ih.whnfCore hs₀b rfl hwa)
    (fun s₁ a' a'x hs₁ hPa => ?_)
  obtain ⟨rfl, hwa'⟩ := hPa
  refine SimC.bind (ih.whnfCore hs₁ rfl hwb)
    (fun s₂ b' b'x hs₂ hPb => ?_)
  obtain ⟨rfl, hwb'⟩ := hPb
  refine SimC.bind (quickDefEqC_sim hμ ih hs₂ rfl rfl hwa' hwb')
    (fun s₃ o o' hs₃ hPo => ?_)
  obtain rfl : o = o' := hPo
  cases o with
  | some v => exact SimC.pure hs₃ rfl
  | none =>
  dsimp only
  refine SimC.bind (propIrrelC_sim ih hs₃ rfl rfl hwa' hwb')
    (fun s₄ rp rp' hs₄ hPp => ?_)
  obtain rfl : rp = rp' := hPp
  cases rp with
  | true =>
    simp only [↓reduceIte]
    exact SimC.pure hs₄ rfl
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine SimC.bind (lazyDeltaReductionC_sim hμ ih henv _ hs₄ rfl rfl hwa' hwb')
    (fun s₅ lr lr' hs₅ hPl => ?_)
  obtain ⟨rfl, hsc⟩ := hPl
  cases lr with
  | verdict v => exact SimC.pure hs₅ rfl
  | unknown a₁ b₁ =>
  obtain ⟨hwa₁, hwb₁⟩ := hsc a₁ b₁ rfl
  dsimp only
  refine SimC.bind (defeqProjPairC_sim hμ ih henv hs₅ rfl rfl hwa₁ hwb₁)
    (fun s₆ rq rq' hs₆ hPq => ?_)
  obtain rfl : rq = rq' := hPq
  cases rq with
  | true =>
    simp only [↓reduceIte]
    exact SimC.pure hs₆ rfl
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hhp : (!a₁.headIsProj && !b₁.headIsProj) = true
  · rw [if_pos hhp, if_pos hhp]
    exact defeqStuckC_sim hμ ih henv hs₆ rfl rfl hwa₁ hwb₁
  rw [if_neg hhp, if_neg hhp]
  refine SimC.bind (ih.whnfCore hs₆ rfl hwa₁)
    (fun s₇ a₂ a₂x hs₇ hPa₂ => ?_)
  obtain ⟨rfl, hwa₂⟩ := hPa₂
  refine SimC.bind (ih.whnfCore hs₇ rfl hwb₁)
    (fun s₈ b₂ b₂x hs₈ hPb₂ => ?_)
  obtain ⟨rfl, hwb₂⟩ := hPb₂
  by_cases hun : (a₂ == a₁ && b₂ == b₁) = true
  · rw [if_pos hun, if_pos hun]
    exact defeqStuckC_sim hμ ih henv hs₈ rfl rfl hwa₁ hwb₁
  · rw [if_neg hun, if_neg hun]
    exact ih.defeq hs₈ rfl rfl hwa₂ hwb₂

end Walks

end Ix.Kernel.Cached
