module

public import IxCK.Kernel.Verify.Cached.KnotExt.Defs

public section

/-!
# Closed-extension invariance of `defeqBodyI` and its helpers

Proves `ClosedExt fe₁ fe₂` agreement and `StateClosed fe₁` preservation for
`propIrrelI`, `boolTrueShortcutI`, `defeqBindersI`, `quickDefEqI`,
`defeqOffsetI`, `tryUnfoldProjAppI`, `deltaQuickI`, `lazyDeltaStepI`,
`lazyDeltaReductionI`, `lazyDeltaProjReductionI`, `defeqProjPairI`,
`defeqStuckI`, and `defeqBodyI`, parameterized by the induction hypothesis
`KnotExtAt mode fe₁ fe₂ F` and the five `WhnfCore` helper properties
(`reduceNatI`, `reduceProjCoreI`, `stuckIrrelI`, `etaCertI`, `defEqAppArgsI`).
-/

namespace Ix.Kernel.Cached

open Ix.Kernel

section Helpers

variable {fe fe₁ fe₂ : FEnv md}

private theorem pure_bind_cm {α β : Type} (v : α) (k : α → CheckCM md β) (s : CState md) :
    (pure v >>= k) s = k v s := rfl

private theorem throw_bind_cm {α β : Type} (err : CheckError md) (k : α → CheckCM md β)
    (s : CState md) :
    (throw err >>= k) s = (throw err : CheckCM md β) s := rfl

private theorem pure_ext {α : Type} {P : α → Prop} {a : α} {s : CState md}
    (ha : P a) (hs : StateClosed fe₁ s) :
    (pure a : CheckCM md α) s = (pure a : CheckCM md α) s ∧
    (∀ r s', (pure a : CheckCM md α) s = .ok (r, s') → P r ∧ StateClosed fe₁ s') :=
  ⟨rfl, fun _ _ h => by obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h); exact ⟨ha, hs⟩⟩

private theorem pure_ext_state {α : Type} {a : α} {s : CState md}
    (hs : StateClosed fe₁ s) :
    (pure a : CheckCM md α) s = (pure a : CheckCM md α) s ∧
    (∀ r s', (pure a : CheckCM md α) s = .ok (r, s') → StateClosed fe₁ s') :=
  ⟨rfl, fun _ _ h => by obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj h); exact hs⟩

private theorem throw_ext_state {α : Type} {err : CheckError md} {s : CState md} :
    (throw err : CheckCM md α) s = (throw err : CheckCM md α) s ∧
    (∀ r s', (throw err : CheckCM md α) s = .ok (r, s') → StateClosed fe₁ s') :=
  ⟨rfl, fun _ _ h => nomatch h⟩

private theorem ite_ext_state {α : Type} (c : Bool)
    {t₁ t₂ e₁ e₂ : CheckCM md α} {s : CState md}
    (ht : c = true → t₁ s = t₂ s ∧ ∀ r s', t₁ s = .ok (r, s') → StateClosed fe₁ s')
    (he : c = false → e₁ s = e₂ s ∧ ∀ r s', e₁ s = .ok (r, s') → StateClosed fe₁ s') :
    (if c = true then t₁ else e₁) s = (if c = true then t₂ else e₂) s ∧
    (∀ r s', (if c = true then t₁ else e₁) s = .ok (r, s') → StateClosed fe₁ s') := by
  cases c with
  | true => exact ht rfl
  | false => exact he rfl

private theorem bind_ext {α β : Type} {P : α → Prop} {Q : β → Prop}
    {x₁ x₂ : CheckCM md α} {k₁ k₂ : α → CheckCM md β} {s : CState md}
    (hx : x₁ s = x₂ s ∧ ∀ a s₁, x₁ s = .ok (a, s₁) → P a ∧ StateClosed fe₁ s₁)
    (hk : ∀ a s₁, P a → StateClosed fe₁ s₁ →
      k₁ a s₁ = k₂ a s₁ ∧ ∀ b s₂, k₁ a s₁ = .ok (b, s₂) → Q b ∧ StateClosed fe₁ s₂) :
    (x₁ >>= k₁) s = (x₂ >>= k₂) s ∧
    (∀ b s₂, (x₁ >>= k₁) s = .ok (b, s₂) → Q b ∧ StateClosed fe₁ s₂) := by
  dsimp only [bind, StateT.bind, Except.bind]
  rw [← hx.1]
  cases h : x₁ s with
  | error e => exact ⟨rfl, fun _ _ hrun => nomatch hrun⟩
  | ok p =>
    obtain ⟨a, s₁⟩ := p
    obtain ⟨ha, hs₁⟩ := hx.2 a s₁ h
    exact hk a s₁ ha hs₁

private theorem bind_ext_state {α β : Type} {P : α → Prop}
    {x₁ x₂ : CheckCM md α} {k₁ k₂ : α → CheckCM md β} {s : CState md}
    (hx : x₁ s = x₂ s ∧ ∀ a s₁, x₁ s = .ok (a, s₁) → P a ∧ StateClosed fe₁ s₁)
    (hk : ∀ a s₁, P a → StateClosed fe₁ s₁ →
      k₁ a s₁ = k₂ a s₁ ∧ ∀ b s₂, k₁ a s₁ = .ok (b, s₂) → StateClosed fe₁ s₂) :
    (x₁ >>= k₁) s = (x₂ >>= k₂) s ∧
    (∀ b s₂, (x₁ >>= k₁) s = .ok (b, s₂) → StateClosed fe₁ s₂) := by
  dsimp only [bind, StateT.bind, Except.bind]
  rw [← hx.1]
  cases h : x₁ s with
  | error e => exact ⟨rfl, fun _ _ hrun => nomatch hrun⟩
  | ok p =>
    obtain ⟨a, s₁⟩ := p
    obtain ⟨ha, hs₁⟩ := hx.2 a s₁ h
    exact hk a s₁ ha hs₁

private theorem bind_ext_state0 {α β : Type}
    {x₁ x₂ : CheckCM md α} {k₁ k₂ : α → CheckCM md β} {s : CState md}
    (hx : x₁ s = x₂ s ∧ ∀ a s₁, x₁ s = .ok (a, s₁) → StateClosed fe₁ s₁)
    (hk : ∀ a s₁, StateClosed fe₁ s₁ →
      k₁ a s₁ = k₂ a s₁ ∧ ∀ b s₂, k₁ a s₁ = .ok (b, s₂) → StateClosed fe₁ s₂) :
    (x₁ >>= k₁) s = (x₂ >>= k₂) s ∧
    (∀ b s₂, (x₁ >>= k₁) s = .ok (b, s₂) → StateClosed fe₁ s₂) := by
  dsimp only [bind, StateT.bind, Except.bind]
  rw [← hx.1]
  cases h : x₁ s with
  | error e => exact ⟨rfl, fun _ _ hrun => nomatch hrun⟩
  | ok p =>
    obtain ⟨a, s₁⟩ := p
    exact hk a s₁ (hx.2 a s₁ h)

private theorem bind_ext0 {α β : Type} {Q : β → Prop}
    {x₁ x₂ : CheckCM md α} {k₁ k₂ : α → CheckCM md β} {s : CState md}
    (hx : x₁ s = x₂ s ∧ ∀ a s₁, x₁ s = .ok (a, s₁) → StateClosed fe₁ s₁)
    (hk : ∀ a s₁, StateClosed fe₁ s₁ →
      k₁ a s₁ = k₂ a s₁ ∧ ∀ b s₂, k₁ a s₁ = .ok (b, s₂) → Q b ∧ StateClosed fe₁ s₂) :
    (x₁ >>= k₁) s = (x₂ >>= k₂) s ∧
    (∀ b s₂, (x₁ >>= k₁) s = .ok (b, s₂) → Q b ∧ StateClosed fe₁ s₂) := by
  dsimp only [bind, StateT.bind, Except.bind]
  rw [← hx.1]
  cases h : x₁ s with
  | error e => exact ⟨rfl, fun _ _ hrun => nomatch hrun⟩
  | ok p =>
    obtain ⟨a, s₁⟩ := p
    exact hk a s₁ (hx.2 a s₁ h)

private theorem bind_ext_opt {β : Type} {Q : β → Prop}
    {x₁ x₂ : CheckCM md (Option (Expr md))} {k₁ k₂ : Option (Expr md) → CheckCM md β}
    {s : CState md}
    (hx : x₁ s = x₂ s ∧ ∀ o s₁, x₁ s = .ok (o, s₁) →
      StateClosed fe₁ s₁ ∧ ∀ r, o = some r → constsResolveFP fe₁ r = true)
    (hk : ∀ o s₁, StateClosed fe₁ s₁ →
      (∀ r, o = some r → constsResolveFP fe₁ r = true) →
      k₁ o s₁ = k₂ o s₁ ∧ ∀ b s₂, k₁ o s₁ = .ok (b, s₂) → Q b ∧ StateClosed fe₁ s₂) :
    (x₁ >>= k₁) s = (x₂ >>= k₂) s ∧
    (∀ b s₂, (x₁ >>= k₁) s = .ok (b, s₂) → Q b ∧ StateClosed fe₁ s₂) := by
  dsimp only [bind, StateT.bind, Except.bind]
  rw [← hx.1]
  cases h : x₁ s with
  | error e => exact ⟨rfl, fun _ _ hrun => nomatch hrun⟩
  | ok p =>
    obtain ⟨o, s₁⟩ := p
    obtain ⟨hs₁, ho⟩ := hx.2 o s₁ h
    exact hk o s₁ hs₁ ho

private theorem bind_ext_opt_state {β : Type}
    {x₁ x₂ : CheckCM md (Option (Expr md))} {k₁ k₂ : Option (Expr md) → CheckCM md β}
    {s : CState md}
    (hx : x₁ s = x₂ s ∧ ∀ o s₁, x₁ s = .ok (o, s₁) →
      StateClosed fe₁ s₁ ∧ ∀ r, o = some r → constsResolveFP fe₁ r = true)
    (hk : ∀ o s₁, StateClosed fe₁ s₁ →
      (∀ r, o = some r → constsResolveFP fe₁ r = true) →
      k₁ o s₁ = k₂ o s₁ ∧ ∀ b s₂, k₁ o s₁ = .ok (b, s₂) → StateClosed fe₁ s₂) :
    (x₁ >>= k₁) s = (x₂ >>= k₂) s ∧
    (∀ b s₂, (x₁ >>= k₁) s = .ok (b, s₂) → StateClosed fe₁ s₂) := by
  dsimp only [bind, StateT.bind, Except.bind]
  rw [← hx.1]
  cases h : x₁ s with
  | error e => exact ⟨rfl, fun _ _ hrun => nomatch hrun⟩
  | ok p =>
    obtain ⟨o, s₁⟩ := p
    obtain ⟨hs₁, ho⟩ := hx.2 o s₁ h
    exact hk o s₁ hs₁ ho

private theorem liftFueled_ext_state {α : Type} (what : String) (o : Option α) {s : CState md}
    (hs : StateClosed fe₁ s) :
    (liftFueled (m := CheckCM md) what o) s = (liftFueled (m := CheckCM md) what o) s ∧
    (∀ a s', (liftFueled (m := CheckCM md) what o) s = .ok (a, s') → StateClosed fe₁ s') := by
  cases o with
  | none => exact ⟨rfl, fun _ _ h => nomatch h⟩
  | some a => exact pure_ext_state hs

private theorem isEquivLM_ext_state (l r : Level) {s : CState md} (hs : StateClosed fe₁ s) :
    isEquivLM l r s = isEquivLM l r s ∧
    (∀ o s', isEquivLM l r s = .ok (o, s') → StateClosed fe₁ s') :=
  ⟨rfl, fun _ _ h => isEquivLM_stateClosed hs h⟩

private theorem isEquivListLM_ext_state (ls rs : List Level) {s : CState md}
    (hs : StateClosed fe₁ s) :
    isEquivListLM ls rs s = isEquivListLM ls rs s ∧
    (∀ o s', isEquivListLM ls rs s = .ok (o, s') → StateClosed fe₁ s') :=
  ⟨rfl, fun _ _ h => isEquivListLM_stateClosed hs h⟩

private theorem binderPair?_closed {lam : Bool} {a b ty₁ b₁ ty₂ b₂ : Expr md}
    {m₁ m₂ : BinderMeta}
    (ha : constsResolveFP fe a = true) (hb : constsResolveFP fe b = true)
    (hp : binderPair? lam a b = some (ty₁, b₁, m₁, ty₂, b₂, m₂)) :
    constsResolveFP fe ty₁ = true ∧ constsResolveFP fe b₁ = true ∧
    constsResolveFP fe ty₂ = true ∧ constsResolveFP fe b₂ = true := by
  unfold binderPair? at hp
  split at hp
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp)
    simp only [constsResolveFP_forallE, Bool.and_eq_true] at ha hb
    exact ⟨ha.1, ha.2, hb.1, hb.2⟩
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp)
    simp only [constsResolveFP_lam, Bool.and_eq_true] at ha hb
    exact ⟨ha.1, ha.2, hb.1, hb.2⟩
  · exact nomatch hp

private theorem unfoldWithInfoI_closed_of_info (hExt : ClosedExt fe₁ fe₂)
    {e : Expr md} {n : Key md} {us : List Level} {cv : ConstantVal md}
    {v : Expr md} {hint : ReducibilityHint}
    (he : constsResolveFP fe₁ e = true)
    (hu : unfoldInfoC fe₁ e = some (n, us, cv, v, hint))
    {s : CState md} (hs : StateClosed fe₁ s) :
    unfoldWithInfoI n us cv v e s = unfoldWithInfoI n us cv v e s ∧
    (∀ r s', unfoldWithInfoI n us cv v e s = .ok (r, s') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s') := by
  refine ⟨rfl, fun r s' hrun => ?_⟩
  have hud : unfoldDefinitionI fe₁ e s = .ok (some r, s') := by
    unfold unfoldDefinitionI
    rw [hu]
    dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
    rw [hrun]
  obtain ⟨hs', hr⟩ := (unfoldDefinitionI_ext hExt he hs).2 (some r) s' hud
  exact ⟨hr r rfl, hs'⟩

end Helpers

/-! ## Level-1 defeq helpers -/

theorem propIrrelI_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md} {F : Nat}
    (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F)
    {d : Nat} {a b : Expr md} {s : CState md}
    (ha : constsResolveFP fe₁ a = true) (hb : constsResolveFP fe₁ b = true)
    (hs : StateClosed fe₁ s) :
    propIrrelI (coreKnotI mode fe₁ F) fe₁ d a b s =
      propIrrelI (coreKnotI mode fe₂ F) fe₂ d a b s ∧
    (∀ b' s', propIrrelI (coreKnotI mode fe₁ F) fe₁ d a b s = .ok (b', s') →
      StateClosed fe₁ s') := by
  unfold propIrrelI
  rw [hExt.notProofFast_eq ha, hExt.notProofFast_eq hb,
    hExt.isProofFast_eq ha, hExt.isProofFast_eq hb]
  split
  · exact pure_ext_state hs
  · split
    · exact pure_ext_state hs
    · refine bind_ext_state (ih.inferIO d a s ha hs) fun ta s₁ hta hs₁ => ?_
      refine bind_ext_state (ih.inferIO d ta s₁ hta hs₁) fun tta s₂ htta hs₂ => ?_
      refine bind_ext_state (ih.whnf d tta s₂ htta hs₂) fun wtta s₃ _ hs₃ => ?_
      cases wtta with
      | sort uT =>
        dsimp only
        rw [pure_bind_cm, pure_bind_cm]
        refine bind_ext_state0 (isEquivLM_ext_state uT .zero hs₃) fun oA s₄ hs₄ => ?_
        refine bind_ext_state0 (liftFueled_ext_state "level comparison" oA hs₄) fun okA s₅ hs₅ => ?_
        refine bind_ext_state (ih.inferIO d b s₅ hb hs₅) fun tb s₆ htb hs₆ => ?_
        refine bind_ext_state (ih.inferIO d tb s₆ htb hs₆) fun ttb s₇ httb hs₇ => ?_
        refine bind_ext_state (ih.whnf d ttb s₇ httb hs₇) fun wttb s₈ _ hs₈ => ?_
        cases wttb with
        | sort vT =>
          dsimp only
          rw [pure_bind_cm]
          refine bind_ext_state0 (isEquivLM_ext_state vT .zero hs₈) fun oB s₉ hs₉ => ?_
          refine bind_ext_state0 (liftFueled_ext_state "level comparison" oB hs₉) fun okB s₁₀ hs₁₀ => ?_
          exact pure_ext_state hs₁₀
        | _ => exact pure_ext_state hs₈
      | _ => exact pure_ext_state hs₃

theorem boolTrueShortcutI_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md} {F : Nat}
    (ih : KnotExtAt mode fe₁ fe₂ F) {d : Nat} {a : Expr md} {s : CState md}
    (ha : constsResolveFP fe₁ a = true) (hs : StateClosed fe₁ s) :
    boolTrueShortcutI (coreKnotI mode fe₁ F) d a s =
      boolTrueShortcutI (coreKnotI mode fe₂ F) d a s ∧
    (∀ b' s', boolTrueShortcutI (coreKnotI mode fe₁ F) d a s = .ok (b', s') →
      StateClosed fe₁ s') := by
  unfold boolTrueShortcutI
  exact bind_ext_state (ih.whnf d a s ha hs) fun _ _ _ hs₁ => pure_ext_state hs₁

private theorem defeqBindersI_leaf_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md} {F : Nat}
    (ih : KnotExtAt mode fe₁ fe₂ F) (lam : Bool) (depth : Nat)
    (b₁ b₂ : Expr md) (pwOk : Bool) (s : CState md)
    (hb₁ : constsResolveFP fe₁ b₁ = true) (hb₂ : constsResolveFP fe₁ b₂ = true)
    (hs : StateClosed fe₁ s) :
    (do
      let __do_lift ← (coreKnotI mode fe₁ F).defeq (depth + 1) b₁ b₂
      if __do_lift = true then
        if (mode.verifiedChecks && !pwOk) = true then do
          throw (CheckError.notImplemented (if lam then "sort-annotation mismatch (defeq-lam)"
            else "sort-annotation mismatch (defeq-forall)"))
          pure true
        else pure true
      else pure false) s =
    (do
      let __do_lift ← (coreKnotI mode fe₂ F).defeq (depth + 1) b₁ b₂
      if __do_lift = true then
        if (mode.verifiedChecks && !pwOk) = true then do
          throw (CheckError.notImplemented (if lam then "sort-annotation mismatch (defeq-lam)"
            else "sort-annotation mismatch (defeq-forall)"))
          pure true
        else pure true
      else pure false) s ∧
    (∀ b' s',
      (do
        let __do_lift ← (coreKnotI mode fe₁ F).defeq (depth + 1) b₁ b₂
        if __do_lift = true then
          if (mode.verifiedChecks && !pwOk) = true then do
            throw (CheckError.notImplemented (if lam then "sort-annotation mismatch (defeq-lam)"
              else "sort-annotation mismatch (defeq-forall)"))
            pure true
          else pure true
        else pure false) s = .ok (b', s') →
      StateClosed fe₁ s') := by
  refine bind_ext_state0 (ih.defeq (depth + 1) b₁ b₂ s hb₁ hb₂ hs) fun ok s₁ hs₁ => ?_
  refine ite_ext_state ok (fun _ => ?_) (fun _ => pure_ext_state hs₁)
  refine ite_ext_state (mode.verifiedChecks && !pwOk) (fun _ => ?_) (fun _ => pure_ext_state hs₁)
  rw [throw_bind_cm]
  exact throw_ext_state

theorem defeqBindersI_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md} {F : Nat}
    (ih : KnotExtAt mode fe₁ fe₂ F) (lam : Bool) :
    ∀ (fuel depth : Nat) (fvs : Array (Expr md)) (pwOk : Bool)
      (ty₁ body₁ : Expr md) (m₁ : BinderMeta) (ty₂ body₂ : Expr md) (m₂ : BinderMeta)
      (s : CState md),
      (∀ v ∈ fvs.toList, constsResolveFP fe₁ v = true) →
      constsResolveFP fe₁ ty₁ = true → constsResolveFP fe₁ body₁ = true →
      constsResolveFP fe₁ ty₂ = true → constsResolveFP fe₁ body₂ = true →
      StateClosed fe₁ s →
      defeqBindersI mode (coreKnotI mode fe₁ F) lam fuel depth fvs pwOk ty₁ body₁ m₁ ty₂ body₂ m₂ s =
        defeqBindersI mode (coreKnotI mode fe₂ F) lam fuel depth fvs pwOk ty₁ body₁ m₁ ty₂ body₂ m₂ s ∧
      (∀ b' s',
        defeqBindersI mode (coreKnotI mode fe₁ F) lam fuel depth fvs pwOk ty₁ body₁ m₁ ty₂ body₂ m₂ s =
          .ok (b', s') →
        StateClosed fe₁ s') := by
  intro fuel
  induction fuel with
  | zero =>
    intro depth fvs pwOk ty₁ body₁ m₁ ty₂ body₂ m₂ s hfvs hty₁ hbody₁ hty₂ hbody₂ hs
    rw [defeqBindersI.eq_def, defeqBindersI.eq_def]
    dsimp only
    have hdom₁ : constsResolveFP fe₁ (Expr.instantiateRev ty₁ fvs) = true :=
      constsResolveFP_instantiateRev hty₁ hfvs
    have hdom₂ : constsResolveFP fe₁ (Expr.instantiateRev ty₂ fvs) = true :=
      constsResolveFP_instantiateRev hty₂ hfvs
    have hfvs' : ∀ v ∈ (fvs.push (Expr.fvar depth (Expr.instantiateRev ty₂ fvs))).toList,
        constsResolveFP fe₁ v = true := by
      intro v hv
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hv
      rcases hv with hmem | rfl
      · exact hfvs v hmem
      · exact hdom₂
    have hb₁ : constsResolveFP fe₁
        (Expr.instantiateRev body₁ (fvs.push (Expr.fvar depth (Expr.instantiateRev ty₂ fvs)))) = true :=
      constsResolveFP_instantiateRev hbody₁ hfvs'
    have hb₂ : constsResolveFP fe₁
        (Expr.instantiateRev body₂ (fvs.push (Expr.fvar depth (Expr.instantiateRev ty₂ fvs)))) = true :=
      constsResolveFP_instantiateRev hbody₂ hfvs'
    refine ite_ext_state (ty₁ == ty₂) (fun _ => ?_) (fun _ => ?_)
    · rw [pure_bind_cm, pure_bind_cm]
      refine ite_ext_state true (fun _ => ?_) (fun _ => pure_ext_state hs)
      exact defeqBindersI_leaf_ext ih lam depth _ _ (pwOk && (m₁.pw == m₂.pw)) s hb₁ hb₂ hs
    · refine bind_ext_state0 (ih.defeq depth _ _ s hdom₁ hdom₂ hs) fun domOk s₁ hs₁ => ?_
      refine ite_ext_state domOk (fun _ => ?_) (fun _ => pure_ext_state hs₁)
      exact defeqBindersI_leaf_ext ih lam depth _ _ (pwOk && (m₁.pw == m₂.pw)) s₁ hb₁ hb₂ hs₁
  | succ fuel' ihFuel =>
    intro depth fvs pwOk ty₁ body₁ m₁ ty₂ body₂ m₂ s hfvs hty₁ hbody₁ hty₂ hbody₂ hs
    rw [defeqBindersI.eq_def, defeqBindersI.eq_def]
    dsimp only
    have hdom₁ : constsResolveFP fe₁ (Expr.instantiateRev ty₁ fvs) = true :=
      constsResolveFP_instantiateRev hty₁ hfvs
    have hdom₂ : constsResolveFP fe₁ (Expr.instantiateRev ty₂ fvs) = true :=
      constsResolveFP_instantiateRev hty₂ hfvs
    have hfvs' : ∀ v ∈ (fvs.push (Expr.fvar depth (Expr.instantiateRev ty₂ fvs))).toList,
        constsResolveFP fe₁ v = true := by
      intro v hv
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hv
      rcases hv with hmem | rfl
      · exact hfvs v hmem
      · exact hdom₂
    have hb₁ : constsResolveFP fe₁
        (Expr.instantiateRev body₁ (fvs.push (Expr.fvar depth (Expr.instantiateRev ty₂ fvs)))) = true :=
      constsResolveFP_instantiateRev hbody₁ hfvs'
    have hb₂ : constsResolveFP fe₁
        (Expr.instantiateRev body₂ (fvs.push (Expr.fvar depth (Expr.instantiateRev ty₂ fvs)))) = true :=
      constsResolveFP_instantiateRev hbody₂ hfvs'
    cases hbp : binderPair? lam body₁ body₂ with
    | none =>
      dsimp only
      refine ite_ext_state (ty₁ == ty₂) (fun _ => ?_) (fun _ => ?_)
      · rw [pure_bind_cm, pure_bind_cm]
        refine ite_ext_state true (fun _ => ?_) (fun _ => pure_ext_state hs)
        exact defeqBindersI_leaf_ext ih lam depth _ _ (pwOk && (m₁.pw == m₂.pw)) s hb₁ hb₂ hs
      · refine bind_ext_state0 (ih.defeq depth _ _ s hdom₁ hdom₂ hs) fun domOk s₁ hs₁ => ?_
        refine ite_ext_state domOk (fun _ => ?_) (fun _ => pure_ext_state hs₁)
        exact defeqBindersI_leaf_ext ih lam depth _ _ (pwOk && (m₁.pw == m₂.pw)) s₁ hb₁ hb₂ hs₁
    | some tuple =>
      obtain ⟨ty₁', body₁', m₁', ty₂', body₂', m₂'⟩ := tuple
      dsimp only
      obtain ⟨hty₁', hbody₁', hty₂', hbody₂'⟩ := binderPair?_closed hbody₁ hbody₂ hbp
      refine ite_ext_state (ty₁ == ty₂) (fun _ => ?_) (fun _ => ?_)
      · rw [pure_bind_cm, pure_bind_cm]
        refine ite_ext_state true (fun _ => ?_) (fun _ => pure_ext_state hs)
        exact ihFuel (depth + 1) _ _ ty₁' body₁' m₁' ty₂' body₂' m₂' s
          hfvs' hty₁' hbody₁' hty₂' hbody₂' hs
      · refine bind_ext_state0 (ih.defeq depth _ _ s hdom₁ hdom₂ hs) fun domOk s₁ hs₁ => ?_
        refine ite_ext_state domOk (fun _ => ?_) (fun _ => pure_ext_state hs₁)
        exact ihFuel (depth + 1) _ _ ty₁' body₁' m₁' ty₂' body₂' m₂' s₁
          hfvs' hty₁' hbody₁' hty₂' hbody₂' hs₁

theorem quickDefEqI_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md} {F : Nat}
    (ih : KnotExtAt mode fe₁ fe₂ F) {d : Nat} {a b : Expr md} {s : CState md}
    (ha : constsResolveFP fe₁ a = true) (hb : constsResolveFP fe₁ b = true)
    (hs : StateClosed fe₁ s) :
    quickDefEqI mode (coreKnotI mode fe₁ F) d a b s =
      quickDefEqI mode (coreKnotI mode fe₂ F) d a b s ∧
    (∀ o s', quickDefEqI mode (coreKnotI mode fe₁ F) d a b s = .ok (o, s') →
      StateClosed fe₁ s') := by
  unfold quickDefEqI
  split
  · exact pure_ext_state hs
  · split
    · refine bind_ext_state0 (isEquivLM_ext_state _ _ hs) fun o s₁ hs₁ => ?_
      refine bind_ext_state0 (liftFueled_ext_state "level comparison" o hs₁) fun _ s₂ hs₂ => ?_
      exact pure_ext_state hs₂
    · exact pure_ext_state hs
    · simp only [constsResolveFP_forallE, Bool.and_eq_true] at ha hb
      exact bind_ext_state0
        (defeqBindersI_ext ih false defeqBindersFuel d #[] true
          _ _ _ _ _ _ s (fun _ hm => nomatch hm) ha.1 ha.2 hb.1 hb.2 hs)
        fun _ s₁ hs₁ => pure_ext_state hs₁
    · simp only [constsResolveFP_lam, Bool.and_eq_true] at ha hb
      exact bind_ext_state0
        (defeqBindersI_ext ih true defeqBindersFuel d #[] true
          _ _ _ _ _ _ s (fun _ hm => nomatch hm) ha.1 ha.2 hb.1 hb.2 hs)
        fun _ s₁ hs₁ => pure_ext_state hs₁
    · exact pure_ext_state hs

theorem defeqOffsetI_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md} {F : Nat}
    (ih : KnotExtAt mode fe₁ fe₂ F) {d : Nat} {a b : Expr md} {s : CState md}
    (ha : constsResolveFP fe₁ a = true) (hb : constsResolveFP fe₁ b = true)
    (hs : StateClosed fe₁ s) :
    defeqOffsetI (coreKnotI mode fe₁ F) d a b s =
      defeqOffsetI (coreKnotI mode fe₂ F) d a b s ∧
    (∀ o s', defeqOffsetI (coreKnotI mode fe₁ F) d a b s = .ok (o, s') →
      StateClosed fe₁ s') := by
  unfold defeqOffsetI
  split
  · exact pure_ext_state hs
  · split
    · exact pure_ext_state hs
    · cases hpa : a.natPred? with
      | none => exact pure_ext_state hs
      | some x =>
        cases hpb : b.natPred? with
        | none => exact pure_ext_state hs
        | some y =>
          have hx := constsResolveFP_natPred? ha hpa
          have hy := constsResolveFP_natPred? hb hpb
          exact bind_ext_state0 (ih.defeq d x y s hx hy hs) fun _ s₁ hs₁ => pure_ext_state hs₁

theorem tryUnfoldProjAppI_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md} {F : Nat}
    (ih : KnotExtAt mode fe₁ fe₂ F) {d : Nat} {e : Expr md} {s : CState md}
    (he : constsResolveFP fe₁ e = true) (hs : StateClosed fe₁ s) :
    tryUnfoldProjAppI (coreKnotI mode fe₁ F) d e s =
      tryUnfoldProjAppI (coreKnotI mode fe₂ F) d e s ∧
    (∀ o s', tryUnfoldProjAppI (coreKnotI mode fe₁ F) d e s = .ok (o, s') →
      StateClosed fe₁ s' ∧ ∀ r, o = some r → constsResolveFP fe₁ r = true) := by
  suffices h :
      tryUnfoldProjAppI (coreKnotI mode fe₁ F) d e s =
        tryUnfoldProjAppI (coreKnotI mode fe₂ F) d e s ∧
      ∀ o s', tryUnfoldProjAppI (coreKnotI mode fe₁ F) d e s = .ok (o, s') →
        (∀ r, o = some r → constsResolveFP fe₁ r = true) ∧ StateClosed fe₁ s' by
    exact ⟨h.1, fun o s' hr => ⟨(h.2 o s' hr).2, (h.2 o s' hr).1⟩⟩
  unfold tryUnfoldProjAppI
  split
  · refine bind_ext (ih.whnfCore false d e s he hs) fun e' s₁ he' hs₁ => ?_
    by_cases hsame : (e' == e) = true
    · rw [if_pos hsame]
      exact pure_ext (fun _ hm => nomatch hm) hs₁
    · rw [if_neg hsame]
      exact pure_ext (fun _ hm => by obtain rfl := Option.some.inj hm; exact he') hs₁
  · exact pure_ext (fun _ hm => nomatch hm) hs

theorem deltaQuickI_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md} {F : Nat}
    (ih : KnotExtAt mode fe₁ fe₂ F) {d : Nat} {a b : Expr md} {s : CState md}
    (ha : constsResolveFP fe₁ a = true) (hb : constsResolveFP fe₁ b = true)
    (hs : StateClosed fe₁ s) :
    deltaQuickI mode (coreKnotI mode fe₁ F) d a b s =
      deltaQuickI mode (coreKnotI mode fe₂ F) d a b s ∧
    (∀ res s', deltaQuickI mode (coreKnotI mode fe₁ F) d a b s = .ok (res, s') →
      StateClosed fe₁ s' ∧
      ∀ a' b', res = .cont a' b' →
        constsResolveFP fe₁ a' = true ∧ constsResolveFP fe₁ b' = true) := by
  suffices h :
      deltaQuickI mode (coreKnotI mode fe₁ F) d a b s =
        deltaQuickI mode (coreKnotI mode fe₂ F) d a b s ∧
      ∀ res s', deltaQuickI mode (coreKnotI mode fe₁ F) d a b s = .ok (res, s') →
        (∀ a' b', res = .cont a' b' →
          constsResolveFP fe₁ a' = true ∧ constsResolveFP fe₁ b' = true) ∧ StateClosed fe₁ s' by
    exact ⟨h.1, fun res s' hr => ⟨(h.2 res s' hr).2, (h.2 res s' hr).1⟩⟩
  unfold deltaQuickI
  refine bind_ext0 (quickDefEqI_ext ih (d := d) ha hb hs) fun o s₁ hs₁ => ?_
  cases o with
  | none =>
    exact pure_ext (fun _ _ h => by cases h; exact ⟨ha, hb⟩) hs₁
  | some v =>
    cases v with
    | true => exact pure_ext (fun _ _ h => nomatch h) hs₁
    | false => exact pure_ext (fun _ _ h => nomatch h) hs₁

/-! ## Lazy-delta reduction and projection pairs -/

private theorem deltaStep_post_of {res : DeltaStep md} {s' : CState md}
    (h : (∀ a' b', res = .cont a' b' →
      constsResolveFP fe₁ a' = true ∧ constsResolveFP fe₁ b' = true) ∧ StateClosed fe₁ s') :
    StateClosed fe₁ s' ∧
      ∀ a' b', res = .cont a' b' →
        constsResolveFP fe₁ a' = true ∧ constsResolveFP fe₁ b' = true :=
  ⟨h.2, h.1⟩

private theorem deltaQuickI_ext' {mode : CheckMode} {fe₁ fe₂ : FEnv md} {F : Nat}
    (ih : KnotExtAt mode fe₁ fe₂ F) {d : Nat} {a b : Expr md} {s : CState md}
    (ha : constsResolveFP fe₁ a = true) (hb : constsResolveFP fe₁ b = true)
    (hs : StateClosed fe₁ s) :
    deltaQuickI mode (coreKnotI mode fe₁ F) d a b s =
      deltaQuickI mode (coreKnotI mode fe₂ F) d a b s ∧
    (∀ res s', deltaQuickI mode (coreKnotI mode fe₁ F) d a b s = .ok (res, s') →
      (∀ a' b', res = .cont a' b' →
        constsResolveFP fe₁ a' = true ∧ constsResolveFP fe₁ b' = true) ∧ StateClosed fe₁ s') := by
  have h := deltaQuickI_ext ih (d := d) ha hb hs
  exact ⟨h.1, fun res s' hr => ⟨(h.2 res s' hr).2, (h.2 res s' hr).1⟩⟩

private theorem unfold_whnf_deltaQuick_left {mode : CheckMode} {fe₁ fe₂ : FEnv md} {F : Nat}
    (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F) {d : Nat}
    {na : Key md} {usa : List Level} {cva : ConstantVal md} {va a b : Expr md}
    {hha : ReducibilityHint} {s : CState md}
    (hua : unfoldInfoC fe₁ a = some (na, usa, cva, va, hha))
    (ha : constsResolveFP fe₁ a = true) (hb : constsResolveFP fe₁ b = true)
    (hs : StateClosed fe₁ s) :
    (do
      let a₂ ← unfoldWithInfoI na usa cva va a
      let a₃ ← (coreKnotI mode fe₁ F).whnfCore true d a₂
      deltaQuickI mode (coreKnotI mode fe₁ F) d a₃ b) s =
    (do
      let a₂ ← unfoldWithInfoI na usa cva va a
      let a₃ ← (coreKnotI mode fe₂ F).whnfCore true d a₂
      deltaQuickI mode (coreKnotI mode fe₂ F) d a₃ b) s ∧
    (∀ res s',
      (do
        let a₂ ← unfoldWithInfoI na usa cva va a
        let a₃ ← (coreKnotI mode fe₁ F).whnfCore true d a₂
        deltaQuickI mode (coreKnotI mode fe₁ F) d a₃ b) s = .ok (res, s') →
      (∀ a' b', res = .cont a' b' →
        constsResolveFP fe₁ a' = true ∧ constsResolveFP fe₁ b' = true) ∧ StateClosed fe₁ s') := by
  refine bind_ext (unfoldWithInfoI_closed_of_info hExt ha hua hs) fun a₂ s₁ ha₂ hs₁ => ?_
  refine bind_ext (ih.whnfCore true d a₂ s₁ ha₂ hs₁) fun a₃ s₂ ha₃ hs₂ => ?_
  exact deltaQuickI_ext' ih ha₃ hb hs₂

private theorem unfold_whnf_deltaQuick_right {mode : CheckMode} {fe₁ fe₂ : FEnv md} {F : Nat}
    (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F) {d : Nat}
    {nb : Key md} {usb : List Level} {cvb : ConstantVal md} {vb a b : Expr md}
    {hhb : ReducibilityHint} {s : CState md}
    (hub : unfoldInfoC fe₁ b = some (nb, usb, cvb, vb, hhb))
    (ha : constsResolveFP fe₁ a = true) (hb : constsResolveFP fe₁ b = true)
    (hs : StateClosed fe₁ s) :
    (do
      let b₂ ← unfoldWithInfoI nb usb cvb vb b
      let b₃ ← (coreKnotI mode fe₁ F).whnfCore true d b₂
      deltaQuickI mode (coreKnotI mode fe₁ F) d a b₃) s =
    (do
      let b₂ ← unfoldWithInfoI nb usb cvb vb b
      let b₃ ← (coreKnotI mode fe₂ F).whnfCore true d b₂
      deltaQuickI mode (coreKnotI mode fe₂ F) d a b₃) s ∧
    (∀ res s',
      (do
        let b₂ ← unfoldWithInfoI nb usb cvb vb b
        let b₃ ← (coreKnotI mode fe₁ F).whnfCore true d b₂
        deltaQuickI mode (coreKnotI mode fe₁ F) d a b₃) s = .ok (res, s') →
      (∀ a' b', res = .cont a' b' →
        constsResolveFP fe₁ a' = true ∧ constsResolveFP fe₁ b' = true) ∧ StateClosed fe₁ s') := by
  refine bind_ext (unfoldWithInfoI_closed_of_info hExt hb hub hs) fun b₂ s₁ hb₂ hs₁ => ?_
  refine bind_ext (ih.whnfCore true d b₂ s₁ hb₂ hs₁) fun b₃ s₂ hb₃ hs₂ => ?_
  exact deltaQuickI_ext' ih ha hb₃ hs₂

theorem lazyDeltaStepI_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md} {F : Nat}
    (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F)
    (hDefEqAppArgs : ∀ (d : Nat) (a b : Expr md) (s : CState md),
      constsResolveFP fe₁ a = true → constsResolveFP fe₁ b = true → StateClosed fe₁ s →
      defEqAppArgsI (coreKnotI mode fe₁ F) d a b s =
        defEqAppArgsI (coreKnotI mode fe₂ F) d a b s ∧
      (∀ b' s', defEqAppArgsI (coreKnotI mode fe₁ F) d a b s = .ok (b', s') →
        StateClosed fe₁ s'))
    {d : Nat} {a b : Expr md} {s : CState md}
    (ha : constsResolveFP fe₁ a = true) (hb : constsResolveFP fe₁ b = true)
    (hs : StateClosed fe₁ s) :
    lazyDeltaStepI mode (coreKnotI mode fe₁ F) fe₁ d a b s =
      lazyDeltaStepI mode (coreKnotI mode fe₂ F) fe₂ d a b s ∧
    (∀ res s', lazyDeltaStepI mode (coreKnotI mode fe₁ F) fe₁ d a b s = .ok (res, s') →
      StateClosed fe₁ s' ∧
      ∀ a' b', res = .cont a' b' →
        constsResolveFP fe₁ a' = true ∧ constsResolveFP fe₁ b' = true) := by
  suffices h :
      lazyDeltaStepI mode (coreKnotI mode fe₁ F) fe₁ d a b s =
        lazyDeltaStepI mode (coreKnotI mode fe₂ F) fe₂ d a b s ∧
      (∀ res s', lazyDeltaStepI mode (coreKnotI mode fe₁ F) fe₁ d a b s = .ok (res, s') →
        (∀ a' b', res = .cont a' b' →
          constsResolveFP fe₁ a' = true ∧ constsResolveFP fe₁ b' = true) ∧ StateClosed fe₁ s') by
    exact ⟨h.1, fun res s' hr => deltaStep_post_of (h.2 res s' hr)⟩
  unfold lazyDeltaStepI
  rw [hExt.unfoldInfoC_eq ha, hExt.unfoldInfoC_eq hb]
  cases hua : unfoldInfoC fe₁ a with
  | none =>
    cases hub : unfoldInfoC fe₁ b with
    | none =>
      exact pure_ext (fun _ _ h => nomatch h) hs
    | some ib =>
      obtain ⟨nb, usb, cvb, vb, hhb⟩ := ib
      refine bind_ext_opt (tryUnfoldProjAppI_ext ih ha hs) fun o s₁ hs₁ ho => ?_
      cases o with
      | some a₂ => exact deltaQuickI_ext' ih (ho a₂ rfl) hb hs₁
      | none => exact unfold_whnf_deltaQuick_right hExt ih hub ha hb hs₁
  | some ia =>
    obtain ⟨na, usa, cva, va, hha⟩ := ia
    cases hub : unfoldInfoC fe₁ b with
    | none =>
      refine bind_ext_opt (tryUnfoldProjAppI_ext ih hb hs) fun o s₁ hs₁ ho => ?_
      cases o with
      | some b₂ => exact deltaQuickI_ext' ih ha (ho b₂ rfl) hs₁
      | none => exact unfold_whnf_deltaQuick_left hExt ih hua ha hb hs₁
    | some ib =>
      obtain ⟨nb, usb, cvb, vb, hhb⟩ := ib
      dsimp only
      by_cases hlt1 : ReducibilityHint.lt hhb hha = true
      · rw [if_pos hlt1, if_pos hlt1]
        exact unfold_whnf_deltaQuick_left hExt ih hua ha hb hs
      · rw [if_neg hlt1, if_neg hlt1]
        by_cases hlt2 : ReducibilityHint.lt hha hhb = true
        · rw [if_pos hlt2, if_pos hlt2]
          exact unfold_whnf_deltaQuick_right hExt ih hub ha hb hs
        · rw [if_neg hlt2, if_neg hlt2]
          refine bind_ext0 ?_ fun ok s₁ hs₁ => ?_
          · refine ite_ext_state _ (fun _ => ?_) (fun _ => pure_ext_state hs)
            refine ite_ext_state _ (fun _ => ?_) (fun _ => pure_ext_state hs)
            refine bind_ext_state0 (isEquivListLM_ext_state usa usb hs) fun o s₁ hs₁ => ?_
            cases o with
            | some v =>
              cases v with
              | true => exact hDefEqAppArgs d a b s₁ ha hb hs₁
              | false => exact pure_ext_state hs₁
            | none => exact pure_ext_state hs₁
          · cases ok with
            | true => exact pure_ext (fun _ _ h => nomatch h) hs₁
            | false =>
              refine bind_ext (unfoldWithInfoI_closed_of_info hExt ha hua hs₁) fun a₂ s₂ ha₂ hs₂ => ?_
              refine bind_ext (unfoldWithInfoI_closed_of_info hExt hb hub hs₂) fun b₂ s₃ hb₂ hs₃ => ?_
              refine bind_ext (ih.whnfCore true d a₂ s₃ ha₂ hs₃) fun a₃ s₄ ha₃ hs₄ => ?_
              refine bind_ext (ih.whnfCore true d b₂ s₄ hb₂ hs₄) fun b₃ s₅ hb₃ hs₅ => ?_
              exact deltaQuickI_ext' ih ha₃ hb₃ hs₅

theorem lazyDeltaReductionI_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md} {F : Nat}
    (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F)
    (hReduceNat : ∀ (d : Nat) (e : Expr md) (s : CState md),
      constsResolveFP fe₁ e = true → StateClosed fe₁ s →
      reduceNatI (coreKnotI mode fe₁ F) fe₁ d e s =
        reduceNatI (coreKnotI mode fe₂ F) fe₂ d e s ∧
      (∀ o s', reduceNatI (coreKnotI mode fe₁ F) fe₁ d e s = .ok (o, s') →
        StateClosed fe₁ s' ∧ ∀ r, o = some r → constsResolveFP fe₁ r = true))
    (hDefEqAppArgs : ∀ (d : Nat) (a b : Expr md) (s : CState md),
      constsResolveFP fe₁ a = true → constsResolveFP fe₁ b = true → StateClosed fe₁ s →
      defEqAppArgsI (coreKnotI mode fe₁ F) d a b s =
        defEqAppArgsI (coreKnotI mode fe₂ F) d a b s ∧
      (∀ b' s', defEqAppArgsI (coreKnotI mode fe₁ F) d a b s = .ok (b', s') →
        StateClosed fe₁ s'))
    {d : Nat} :
    ∀ (n : Nat) {a b : Expr md} {s : CState md},
      constsResolveFP fe₁ a = true → constsResolveFP fe₁ b = true → StateClosed fe₁ s →
      lazyDeltaReductionI mode (coreKnotI mode fe₁ F) fe₁ d n a b s =
        lazyDeltaReductionI mode (coreKnotI mode fe₂ F) fe₂ d n a b s ∧
      (∀ res s', lazyDeltaReductionI mode (coreKnotI mode fe₁ F) fe₁ d n a b s = .ok (res, s') →
        StateClosed fe₁ s' ∧
        ∀ a' b', res = .unknown a' b' →
          constsResolveFP fe₁ a' = true ∧ constsResolveFP fe₁ b' = true)
  | 0, _, _, _, _, _, _ => ⟨rfl, fun _ _ h => nomatch h⟩
  | n + 1, a, b, s, ha, hb, hs => by
    suffices h :
        lazyDeltaReductionI mode (coreKnotI mode fe₁ F) fe₁ d (n + 1) a b s =
          lazyDeltaReductionI mode (coreKnotI mode fe₂ F) fe₂ d (n + 1) a b s ∧
        (∀ res s', lazyDeltaReductionI mode (coreKnotI mode fe₁ F) fe₁ d (n + 1) a b s = .ok (res, s') →
          (∀ a' b', res = .unknown a' b' →
            constsResolveFP fe₁ a' = true ∧ constsResolveFP fe₁ b' = true) ∧ StateClosed fe₁ s') by
      exact ⟨h.1, fun res s' hr => ⟨(h.2 res s' hr).2, (h.2 res s' hr).1⟩⟩
    unfold lazyDeltaReductionI
    refine bind_ext0 (defeqOffsetI_ext ih ha hb hs) fun o s₁ hs₁ => ?_
    cases o with
    | some v => exact pure_ext (fun _ _ h => nomatch h) hs₁
    | none =>
      dsimp only
      rw [pure_bind_cm, pure_bind_cm]
      refine bind_ext_opt ?_ fun oa s₂ hs₂ hoa => ?_
      · by_cases hfold : (!Expr.hasFvar a && !Expr.hasFvar b) = true
        · rw [if_pos hfold, if_pos hfold]
          exact hReduceNat d a s₁ ha hs₁
        · rw [if_neg hfold, if_neg hfold]
          exact ⟨rfl, fun _ _ h => by
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
            exact ⟨hs₁, fun _ hm => nomatch hm⟩⟩
      · cases oa with
        | some a₂ =>
          refine bind_ext0 (ih.defeq d a₂ b s₂ (hoa a₂ rfl) hb hs₂) fun v s₃ hs₃ => ?_
          exact pure_ext (fun _ _ h => nomatch h) hs₃
        | none =>
          refine bind_ext_opt ?_ fun ob s₃ hs₃ hob => ?_
          · by_cases hfold : (!Expr.hasFvar a && !Expr.hasFvar b) = true
            · rw [if_pos hfold, if_pos hfold]
              exact hReduceNat d b s₂ hb hs₂
            · rw [if_neg hfold, if_neg hfold]
              exact ⟨rfl, fun _ _ h => by
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
                exact ⟨hs₂, fun _ hm => nomatch hm⟩⟩
          · cases ob with
            | some b₂ =>
              refine bind_ext0 (ih.defeq d a b₂ s₃ ha (hob b₂ rfl) hs₃) fun v s₄ hs₄ => ?_
              exact pure_ext (fun _ _ h => nomatch h) hs₄
            | none =>
              have hstep := lazyDeltaStepI_ext hExt ih hDefEqAppArgs (d := d) ha hb hs₃
              have hstep' :
                  lazyDeltaStepI mode (coreKnotI mode fe₁ F) fe₁ d a b s₃ =
                    lazyDeltaStepI mode (coreKnotI mode fe₂ F) fe₂ d a b s₃ ∧
                  ∀ res s₄, lazyDeltaStepI mode (coreKnotI mode fe₁ F) fe₁ d a b s₃ = .ok (res, s₄) →
                    (∀ a' b', res = .cont a' b' →
                      constsResolveFP fe₁ a' = true ∧ constsResolveFP fe₁ b' = true) ∧
                    StateClosed fe₁ s₄ :=
                ⟨hstep.1, fun res s₄ hr => ⟨(hstep.2 res s₄ hr).2, (hstep.2 res s₄ hr).1⟩⟩
              refine bind_ext hstep' fun st s₄ hst hs₄ => ?_
              cases st with
              | cont a' b' =>
                obtain ⟨ha', hb'⟩ := hst a' b' rfl
                have hrec := lazyDeltaReductionI_ext hExt ih hReduceNat hDefEqAppArgs
                  (d := d) n ha' hb' hs₄
                exact ⟨hrec.1, fun res s₅ hr => ⟨(hrec.2 res s₅ hr).2, (hrec.2 res s₅ hr).1⟩⟩
              | eq => exact pure_ext (fun _ _ h => nomatch h) hs₄
              | diff => exact pure_ext (fun _ _ h => nomatch h) hs₄
              | unknown =>
                exact pure_ext (fun _ _ h => by cases h; exact ⟨ha, hb⟩) hs₄

theorem lazyDeltaProjReductionI_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md} {F : Nat}
    (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F)
    (hReduceProjCore : ∀ (d : Nat) (sn : Key md) (i : Nat) (c : Expr md) (s : CState md),
      (fe₁.find? sn).isSome = true → constsResolveFP fe₁ c = true → StateClosed fe₁ s →
      reduceProjCoreI mode (coreKnotI mode fe₁ F) fe₁ d sn i c s =
        reduceProjCoreI mode (coreKnotI mode fe₂ F) fe₂ d sn i c s ∧
      (∀ o s', reduceProjCoreI mode (coreKnotI mode fe₁ F) fe₁ d sn i c s = .ok (o, s') →
        StateClosed fe₁ s' ∧ ∀ r, o = some r → constsResolveFP fe₁ r = true))
    (hDefEqAppArgs : ∀ (d : Nat) (a b : Expr md) (s : CState md),
      constsResolveFP fe₁ a = true → constsResolveFP fe₁ b = true → StateClosed fe₁ s →
      defEqAppArgsI (coreKnotI mode fe₁ F) d a b s =
        defEqAppArgsI (coreKnotI mode fe₂ F) d a b s ∧
      (∀ b' s', defEqAppArgsI (coreKnotI mode fe₁ F) d a b s = .ok (b', s') →
        StateClosed fe₁ s'))
    {d : Nat} {sn : Key md} {i : Nat} (hsn : (fe₁.find? sn).isSome = true) :
    ∀ (n : Nat) {a b : Expr md} {s : CState md},
      constsResolveFP fe₁ a = true → constsResolveFP fe₁ b = true → StateClosed fe₁ s →
      lazyDeltaProjReductionI mode (coreKnotI mode fe₁ F) fe₁ d sn i n a b s =
        lazyDeltaProjReductionI mode (coreKnotI mode fe₂ F) fe₂ d sn i n a b s ∧
      (∀ b' s', lazyDeltaProjReductionI mode (coreKnotI mode fe₁ F) fe₁ d sn i n a b s = .ok (b', s') →
        StateClosed fe₁ s')
  | 0, _, _, _, _, _, _ => ⟨rfl, fun _ _ h => nomatch h⟩
  | n + 1, a, b, s, ha, hb, hs => by
    unfold lazyDeltaProjReductionI
    have hstep := lazyDeltaStepI_ext hExt ih hDefEqAppArgs (d := d) ha hb hs
    have hstep' :
        lazyDeltaStepI mode (coreKnotI mode fe₁ F) fe₁ d a b s =
          lazyDeltaStepI mode (coreKnotI mode fe₂ F) fe₂ d a b s ∧
        ∀ res s₁, lazyDeltaStepI mode (coreKnotI mode fe₁ F) fe₁ d a b s = .ok (res, s₁) →
          (∀ a' b', res = .cont a' b' →
            constsResolveFP fe₁ a' = true ∧ constsResolveFP fe₁ b' = true) ∧
          StateClosed fe₁ s₁ :=
      ⟨hstep.1, fun res s₁ hr => ⟨(hstep.2 res s₁ hr).2, (hstep.2 res s₁ hr).1⟩⟩
    refine bind_ext_state hstep' fun st s₁ hst hs₁ => ?_
    cases st with
    | cont a' b' =>
      obtain ⟨ha', hb'⟩ := hst a' b' rfl
      exact lazyDeltaProjReductionI_ext hExt ih hReduceProjCore hDefEqAppArgs hsn n ha' hb' hs₁
    | eq => exact pure_ext_state hs₁
    | diff | unknown =>
      refine bind_ext_opt_state (hReduceProjCore d sn i a s₁ hsn ha hs₁) fun ox s₂ hs₂ hox => ?_
      cases ox with
      | none => exact ih.defeq d a b s₂ ha hb hs₂
      | some x =>
        refine bind_ext_opt_state (hReduceProjCore d sn i b s₂ hsn hb hs₂) fun oy s₃ hs₃ hoy => ?_
        cases oy with
        | none => exact ih.defeq d a b s₃ ha hb hs₃
        | some y => exact ih.defeq d x y s₃ (hox x rfl) (hoy y rfl) hs₃

theorem defeqProjPairI_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md} {F : Nat}
    (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F)
    (hReduceProjCore : ∀ (d : Nat) (sn : Key md) (i : Nat) (c : Expr md) (s : CState md),
      (fe₁.find? sn).isSome = true → constsResolveFP fe₁ c = true → StateClosed fe₁ s →
      reduceProjCoreI mode (coreKnotI mode fe₁ F) fe₁ d sn i c s =
        reduceProjCoreI mode (coreKnotI mode fe₂ F) fe₂ d sn i c s ∧
      (∀ o s', reduceProjCoreI mode (coreKnotI mode fe₁ F) fe₁ d sn i c s = .ok (o, s') →
        StateClosed fe₁ s' ∧ ∀ r, o = some r → constsResolveFP fe₁ r = true))
    (hDefEqAppArgs : ∀ (d : Nat) (a b : Expr md) (s : CState md),
      constsResolveFP fe₁ a = true → constsResolveFP fe₁ b = true → StateClosed fe₁ s →
      defEqAppArgsI (coreKnotI mode fe₁ F) d a b s =
        defEqAppArgsI (coreKnotI mode fe₂ F) d a b s ∧
      (∀ b' s', defEqAppArgsI (coreKnotI mode fe₁ F) d a b s = .ok (b', s') →
        StateClosed fe₁ s'))
    {d : Nat} {a b : Expr md} {s : CState md}
    (ha : constsResolveFP fe₁ a = true) (hb : constsResolveFP fe₁ b = true)
    (hs : StateClosed fe₁ s) :
    defeqProjPairI mode (coreKnotI mode fe₁ F) fe₁ d a b s =
      defeqProjPairI mode (coreKnotI mode fe₂ F) fe₂ d a b s ∧
    (∀ b' s', defeqProjPairI mode (coreKnotI mode fe₁ F) fe₁ d a b s = .ok (b', s') →
      StateClosed fe₁ s') := by
  unfold defeqProjPairI
  split
  · simp only [constsResolveFP_proj, Bool.and_eq_true] at ha hb
    split
    · exact lazyDeltaProjReductionI_ext hExt ih hReduceProjCore hDefEqAppArgs
        ha.1 defeqLoopFuel ha.2 hb.2 hs
    · exact pure_ext_state hs
  · exact pure_ext_state hs

/-! ## Stuck comparison and `defeqBodyI` -/

theorem defeqStuckI_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md} {F : Nat}
    (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F)
    (hStuckIrrel : ∀ (d : Nat) (a b : Expr md) (s : CState md),
      constsResolveFP fe₁ a = true → constsResolveFP fe₁ b = true → StateClosed fe₁ s →
      stuckIrrelI mode (coreKnotI mode fe₁ F) fe₁ d a b s =
        stuckIrrelI mode (coreKnotI mode fe₂ F) fe₂ d a b s ∧
      (∀ b' s', stuckIrrelI mode (coreKnotI mode fe₁ F) fe₁ d a b s = .ok (b', s') →
        StateClosed fe₁ s'))
    (hEtaCert : ∀ (d : Nat) (ty₁ body₁ : Expr md) (m₁ : BinderMeta) (b : Expr md) (s : CState md),
      constsResolveFP fe₁ ty₁ = true → constsResolveFP fe₁ body₁ = true →
      constsResolveFP fe₁ b = true → StateClosed fe₁ s →
      etaCertI mode (coreKnotI mode fe₁ F) fe₁ d ty₁ body₁ m₁ b s =
        etaCertI mode (coreKnotI mode fe₂ F) fe₂ d ty₁ body₁ m₁ b s ∧
      (∀ b' s', etaCertI mode (coreKnotI mode fe₁ F) fe₁ d ty₁ body₁ m₁ b s = .ok (b', s') →
        StateClosed fe₁ s'))
    (hDefEqAppArgs : ∀ (d : Nat) (a b : Expr md) (s : CState md),
      constsResolveFP fe₁ a = true → constsResolveFP fe₁ b = true → StateClosed fe₁ s →
      defEqAppArgsI (coreKnotI mode fe₁ F) d a b s =
        defEqAppArgsI (coreKnotI mode fe₂ F) d a b s ∧
      (∀ b' s', defEqAppArgsI (coreKnotI mode fe₁ F) d a b s = .ok (b', s') →
        StateClosed fe₁ s'))
    {d : Nat} {a b : Expr md} {s : CState md}
    (ha : constsResolveFP fe₁ a = true) (hb : constsResolveFP fe₁ b = true)
    (hs : StateClosed fe₁ s) :
    defeqStuckI mode (coreKnotI mode fe₁ F) fe₁ d a b s =
      defeqStuckI mode (coreKnotI mode fe₂ F) fe₂ d a b s ∧
    (∀ b' s', defeqStuckI mode (coreKnotI mode fe₁ F) fe₁ d a b s = .ok (b', s') →
      StateClosed fe₁ s') := by
  unfold defeqStuckI
  split
  · -- .lit l, .app fO _x
    split
    · rw [pure_bind_cm, pure_bind_cm, hExt.strLit]
      split
      · next hcond =>
        rw [pure_bind_cm, pure_bind_cm]
        exact ih.defeq d _ _ s (constsResolveFP_strLitToConstructor hcond.2.2 _) hb hs
      · exact hStuckIrrel d _ _ s ha hb hs
    · exact hStuckIrrel d _ _ s ha hb hs
  · -- .app fO _x, .lit l
    split
    · rw [pure_bind_cm, pure_bind_cm, hExt.strLit]
      split
      · next hcond =>
        rw [pure_bind_cm, pure_bind_cm]
        exact ih.defeq d _ _ s ha (constsResolveFP_strLitToConstructor hcond.2.2 _) hs
      · exact hStuckIrrel d _ _ s ha hb hs
    · exact hStuckIrrel d _ _ s ha hb hs
  · -- .fvar i _, .fvar j _
    split
    · exact pure_ext_state hs
    · exact hStuckIrrel d _ _ s ha hb hs
  · -- .const n us, .const n' us'
    split
    · refine bind_ext_state0 (isEquivListLM_ext_state _ _ hs) fun o s₁ hs₁ => ?_
      refine bind_ext_state0 (liftFueled_ext_state "level comparison" o hs₁) fun ok s₂ hs₂ => ?_
      cases ok with
      | true => exact pure_ext_state hs₂
      | false => exact hStuckIrrel d _ _ s₂ ha hb hs₂
    · exact hStuckIrrel d _ _ s ha hb hs
  · -- .app _f₁ _a₁, .app _f₂ _a₂
    split
    · refine bind_ext_state0
        (ih.defeq d (Expr.getAppFn _) (Expr.getAppFn _) s
          (constsResolveFP_getAppFn ha) (constsResolveFP_getAppFn hb) hs)
        fun okFn s₁ hs₁ => ?_
      cases okFn with
      | false => exact hStuckIrrel d _ _ s₁ ha hb hs₁
      | true =>
        refine bind_ext_state0 (hDefEqAppArgs d _ _ s₁ ha hb hs₁) fun okArgs s₂ hs₂ => ?_
        cases okArgs with
        | true => exact pure_ext_state hs₂
        | false => exact hStuckIrrel d _ _ s₂ ha hb hs₂
    · exact hStuckIrrel d _ _ s ha hb hs
  · -- .lam ty₁ body₁ m₁, _
    simp only [constsResolveFP_lam, Bool.and_eq_true] at ha
    refine bind_ext_state0 (hEtaCert d _ _ _ _ s ha.1 ha.2 hb hs) fun ok s₁ hs₁ => ?_
    cases ok with
    | true => exact pure_ext_state hs₁
    | false =>
      exact hStuckIrrel d _ _ s₁ (by simp only [constsResolveFP_lam, Bool.and_eq_true]; exact ha) hb hs₁
  · -- _, .lam ty₂ body₂ m₂
    simp only [constsResolveFP_lam, Bool.and_eq_true] at hb
    refine bind_ext_state0 (hEtaCert d _ _ _ _ s hb.1 hb.2 ha hs) fun ok s₁ hs₁ => ?_
    cases ok with
    | true => exact pure_ext_state hs₁
    | false =>
      exact hStuckIrrel d _ _ s₁ ha (by simp only [constsResolveFP_lam, Bool.and_eq_true]; exact hb) hs₁
  · -- _, _
    exact hStuckIrrel d _ _ s ha hb hs

theorem defeqBodyI_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md} {F : Nat}
    (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F)
    (hReduceNat : ∀ (d : Nat) (e : Expr md) (s : CState md),
      constsResolveFP fe₁ e = true → StateClosed fe₁ s →
      reduceNatI (coreKnotI mode fe₁ F) fe₁ d e s =
        reduceNatI (coreKnotI mode fe₂ F) fe₂ d e s ∧
      (∀ o s', reduceNatI (coreKnotI mode fe₁ F) fe₁ d e s = .ok (o, s') →
        StateClosed fe₁ s' ∧ ∀ r, o = some r → constsResolveFP fe₁ r = true))
    (hReduceProjCore : ∀ (d : Nat) (sn : Key md) (i : Nat) (c : Expr md) (s : CState md),
      (fe₁.find? sn).isSome = true → constsResolveFP fe₁ c = true → StateClosed fe₁ s →
      reduceProjCoreI mode (coreKnotI mode fe₁ F) fe₁ d sn i c s =
        reduceProjCoreI mode (coreKnotI mode fe₂ F) fe₂ d sn i c s ∧
      (∀ o s', reduceProjCoreI mode (coreKnotI mode fe₁ F) fe₁ d sn i c s = .ok (o, s') →
        StateClosed fe₁ s' ∧ ∀ r, o = some r → constsResolveFP fe₁ r = true))
    (hStuckIrrel : ∀ (d : Nat) (a b : Expr md) (s : CState md),
      constsResolveFP fe₁ a = true → constsResolveFP fe₁ b = true → StateClosed fe₁ s →
      stuckIrrelI mode (coreKnotI mode fe₁ F) fe₁ d a b s =
        stuckIrrelI mode (coreKnotI mode fe₂ F) fe₂ d a b s ∧
      (∀ b' s', stuckIrrelI mode (coreKnotI mode fe₁ F) fe₁ d a b s = .ok (b', s') →
        StateClosed fe₁ s'))
    (hEtaCert : ∀ (d : Nat) (ty₁ body₁ : Expr md) (m₁ : BinderMeta) (b : Expr md) (s : CState md),
      constsResolveFP fe₁ ty₁ = true → constsResolveFP fe₁ body₁ = true →
      constsResolveFP fe₁ b = true → StateClosed fe₁ s →
      etaCertI mode (coreKnotI mode fe₁ F) fe₁ d ty₁ body₁ m₁ b s =
        etaCertI mode (coreKnotI mode fe₂ F) fe₂ d ty₁ body₁ m₁ b s ∧
      (∀ b' s', etaCertI mode (coreKnotI mode fe₁ F) fe₁ d ty₁ body₁ m₁ b s = .ok (b', s') →
        StateClosed fe₁ s'))
    (hDefEqAppArgs : ∀ (d : Nat) (a b : Expr md) (s : CState md),
      constsResolveFP fe₁ a = true → constsResolveFP fe₁ b = true → StateClosed fe₁ s →
      defEqAppArgsI (coreKnotI mode fe₁ F) d a b s =
        defEqAppArgsI (coreKnotI mode fe₂ F) d a b s ∧
      (∀ b' s', defEqAppArgsI (coreKnotI mode fe₁ F) d a b s = .ok (b', s') →
        StateClosed fe₁ s'))
    {d : Nat} {a b : Expr md} {s : CState md}
    (ha : constsResolveFP fe₁ a = true) (hb : constsResolveFP fe₁ b = true)
    (hs : StateClosed fe₁ s) :
    defeqBodyI mode (coreKnotI mode fe₁ F) fe₁ d a b s =
      defeqBodyI mode (coreKnotI mode fe₂ F) fe₂ d a b s ∧
    (∀ b' s', defeqBodyI mode (coreKnotI mode fe₁ F) fe₁ d a b s = .ok (b', s') →
      StateClosed fe₁ s') := by
  unfold defeqBodyI
  split
  · exact pure_ext_state hs
  · rw [pure_bind_cm, pure_bind_cm, pure_bind_cm, pure_bind_cm]
    refine bind_ext_state0 ?_ fun okBt s₁ hs₁ => ?_
    · refine ite_ext_state _ (fun _ => boolTrueShortcutI_ext ih ha hs) (fun _ => pure_ext_state hs)
    · refine ite_ext_state okBt (fun _ => pure_ext_state hs₁) (fun _ => ?_)
      refine bind_ext_state (ih.whnfCore true d a s₁ ha hs₁) fun a' s₂ ha' hs₂ => ?_
      refine bind_ext_state (ih.whnfCore true d b s₂ hb hs₂) fun b' s₃ hb' hs₃ => ?_
      refine bind_ext_state0 (quickDefEqI_ext ih ha' hb' hs₃) fun oq s₄ hs₄ => ?_
      cases oq with
      | some v => exact pure_ext_state hs₄
      | none =>
        refine bind_ext_state0 (propIrrelI_ext hExt ih ha' hb' hs₄) fun okPi s₅ hs₅ => ?_
        refine ite_ext_state okPi (fun _ => pure_ext_state hs₅) (fun _ => ?_)
        have hldr := lazyDeltaReductionI_ext hExt ih hReduceNat hDefEqAppArgs
          (d := d) defeqLoopFuel ha' hb' hs₅
        have hldr' :
            lazyDeltaReductionI mode (coreKnotI mode fe₁ F) fe₁ d defeqLoopFuel a' b' s₅ =
              lazyDeltaReductionI mode (coreKnotI mode fe₂ F) fe₂ d defeqLoopFuel a' b' s₅ ∧
            ∀ res s₆,
              lazyDeltaReductionI mode (coreKnotI mode fe₁ F) fe₁ d defeqLoopFuel a' b' s₅ =
                .ok (res, s₆) →
              (∀ a₁ b₁, res = .unknown a₁ b₁ →
                constsResolveFP fe₁ a₁ = true ∧ constsResolveFP fe₁ b₁ = true) ∧
              StateClosed fe₁ s₆ :=
          ⟨hldr.1, fun res s₆ hr => ⟨(hldr.2 res s₆ hr).2, (hldr.2 res s₆ hr).1⟩⟩
        refine bind_ext_state hldr' fun lres s₆ hlres hs₆ => ?_
        cases lres with
        | verdict v => exact pure_ext_state hs₆
        | unknown a₁ b₁ =>
          obtain ⟨ha₁, hb₁⟩ := hlres a₁ b₁ rfl
          refine bind_ext_state0
            (defeqProjPairI_ext hExt ih hReduceProjCore hDefEqAppArgs ha₁ hb₁ hs₆)
            fun okProj s₇ hs₇ => ?_
          refine ite_ext_state okProj (fun _ => pure_ext_state hs₇) (fun _ => ?_)
          refine ite_ext_state (!Expr.headIsProj a₁ && !Expr.headIsProj b₁)
            (fun _ => defeqStuckI_ext hExt ih hStuckIrrel hEtaCert hDefEqAppArgs ha₁ hb₁ hs₇)
            (fun _ => ?_)
          refine bind_ext_state (ih.whnfCore false d a₁ s₇ ha₁ hs₇) fun a₂ s₈ ha₂ hs₈ => ?_
          refine bind_ext_state (ih.whnfCore false d b₁ s₈ hb₁ hs₈) fun b₂ s₉ hb₂ hs₉ => ?_
          refine ite_ext_state (a₂ == a₁ && b₂ == b₁)
            (fun _ => defeqStuckI_ext hExt ih hStuckIrrel hEtaCert hDefEqAppArgs ha₁ hb₁ hs₉)
            (fun _ => ih.defeq d a₂ b₂ s₉ ha₂ hb₂ hs₉)

end Ix.Kernel.Cached
