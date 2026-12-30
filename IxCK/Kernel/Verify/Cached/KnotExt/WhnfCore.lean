module

public import IxCK.Kernel.Verify.Cached.KnotExt.Defs
import all IxCK.Kernel.Verify.Cached.KnotExt.Defs

public section

/-!
# Closed-extension invariance of `whnfCoreBodyI`, `whnfBodyI`, and their helpers

Under `hExt : ClosedExt fe₁ fe₂` and the per-fuel induction hypothesis
`ih : KnotExtAt mode fe₁ fe₂ F`, proves both exact `(CheckCM md)` result+state
agreement and `constsResolveFP fe₁` / `StateClosed fe₁` closure preservation for:
* literal and `Nat` reductions (`litMajorToCtorI_ext`, `projLitToCtorI_ext`,
  `reduceNatI_ext`),
* spine and telescope checks (`iotaCertsIAux_ext`, `iotaCertsI_ext`,
  `defEqListI_ext`, `defEqAppArgsI_ext`, `iotaIndexOkI_ext`, `defeqSpineI_ext`),
* irrelevance and eta/unit certificates (`proofIrrelI_ext`,
  `structEtaProjCertsI_ext`, `structEtaCertWithI_ext`, `structEtaCertI_ext`,
  `structUnitCertI_ext`, `etaCertI_ext`, `stuckIrrelI_ext`),
* iota and projection reduction (`majorToCtorI_ext`, `prepareMajorI_ext`,
  `iotaRecArrI_ext`, `iotaRecI_ext`, `projCertI_ext`, `projCertAtI_ext`,
  `reduceProjCoreI_ext`),
* the `whnfCore` and `whnf` loops and bodies (`whnfAppI_ext`, `betaPeelI_ext`,
  `whnfStuckI_ext`, `whnfCoreStepI_ext`, `whnfCoreLoopI_ext`,
  `whnfCoreBodyI_ext`, `whnfStepI_ext`, `whnfLoopI_ext`, `whnfBodyI_ext`).
-/

namespace Ix.Kernel.Cached

open Ix.Kernel

/-! ## Local monadic agreement+closure combinators (`ExtAt`) -/

section ExtAtKit

private abbrev ExtAt (fe₁ : FEnv md) (P : α → Prop) (s : CState md)
    (m₁ m₂ : (CheckCM md) α) : Prop :=
  m₁ s = m₂ s ∧ ∀ v s', m₁ s = .ok (v, s') → P v ∧ StateClosed fe₁ s'

private abbrev ClosedOptE (fe₁ : FEnv md) : Option (Expr md) → Prop :=
  fun o => ∀ v, o = some v → constsResolveFP fe₁ v = true

private theorem ExtAt.pure {α : Type} {fe₁ : FEnv md} {P : α → Prop} {s : CState md} {a : α}
    (hs : StateClosed fe₁ s) (ha : P a) :
    ExtAt fe₁ P s (Pure.pure a) (Pure.pure a) :=
  ⟨rfl, fun _ _ h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨ha, hs⟩⟩

private theorem ExtAt.throw {α : Type} {fe₁ : FEnv md} {P : α → Prop} {s : CState md}
    {err : CheckError md} :
    ExtAt fe₁ P s (MonadExcept.throw err) (MonadExcept.throw err) :=
  ⟨rfl, fun _ _ h => nomatch h⟩

private theorem ExtAt.bind {α β : Type} {fe₁ : FEnv md} {P : α → Prop} {Q : β → Prop}
    {s : CState md} {m₁ m₂ : (CheckCM md) α} {f₁ f₂ : α → (CheckCM md) β}
    (h₁ : ExtAt fe₁ P s m₁ m₂)
    (h₂ : ∀ a s', P a → StateClosed fe₁ s' → ExtAt fe₁ Q s' (f₁ a) (f₂ a)) :
    ExtAt fe₁ Q s (m₁ >>= f₁) (m₂ >>= f₂) := by
  dsimp only [ExtAt, Bind.bind, StateT.bind, Except.bind]
  rw [h₁.1]
  cases hm : m₂ s with
  | error err => exact ⟨rfl, fun _ _ h => nomatch h⟩
  | ok p =>
    obtain ⟨a, s₁⟩ := p
    obtain ⟨ha, hs₁⟩ := h₁.2 a s₁ (h₁.1.trans hm)
    exact h₂ a s₁ ha hs₁

private theorem ExtAt.bind_pure {α β : Type} {fe₁ : FEnv md} {Q : β → Prop}
    {s : CState md} {a : α} {f₁ f₂ : α → (CheckCM md) β}
    (h : ExtAt fe₁ Q s (f₁ a) (f₂ a)) :
    ExtAt fe₁ Q s (Pure.pure a >>= f₁) (Pure.pure a >>= f₂) :=
  h

private theorem ExtAt.bind_same {α β : Type} {fe₁ : FEnv md} {P : α → Prop} {Q : β → Prop}
    {s : CState md} {m : (CheckCM md) α} {f₁ f₂ : α → (CheckCM md) β}
    (h₁ : ∀ a s', m s = .ok (a, s') → P a ∧ StateClosed fe₁ s')
    (h₂ : ∀ a s', P a → StateClosed fe₁ s' → ExtAt fe₁ Q s' (f₁ a) (f₂ a)) :
    ExtAt fe₁ Q s (m >>= f₁) (m >>= f₂) :=
  ExtAt.bind ⟨rfl, h₁⟩ h₂

private theorem ExtAt.liftFueled {α : Type} {fe₁ : FEnv md} {P : α → Prop} {s : CState md}
    {what : String} {o : Option α} (hs : StateClosed fe₁ s)
    (ho : ∀ a, o = some a → P a) :
    ExtAt fe₁ P s (liftFueled what o) (liftFueled what o) := by
  cases o with
  | none => exact ExtAt.throw
  | some a => exact ExtAt.pure hs (ho a rfl)

private theorem ExtAt.certAt {fe₁ : FEnv md} {mode : CheckMode} {s : CState md}
    {c₁ c₂ : (CheckCM md) Bool} (hs : StateClosed fe₁ s)
    (hc : ExtAt fe₁ (fun _ => True) s c₁ c₂) :
    ExtAt fe₁ (fun _ => True) s (Ix.Kernel.Cached.certAtI mode c₁)
      (Ix.Kernel.Cached.certAtI mode c₂) := by
  unfold Ix.Kernel.Cached.certAtI
  split
  · exact hc
  · exact ExtAt.pure hs trivial

private theorem ExtAt.certUnless {fe₁ : FEnv md} {mode : CheckMode} {keep : Bool}
    {s : CState md} {c₁ c₂ : (CheckCM md) Bool} (hs : StateClosed fe₁ s)
    (hc : ExtAt fe₁ (fun _ => True) s c₁ c₂) :
    ExtAt fe₁ (fun _ => True) s (Ix.Kernel.Cached.certUnlessI mode keep c₁)
      (Ix.Kernel.Cached.certUnlessI mode keep c₂) := by
  unfold Ix.Kernel.Cached.certUnlessI
  split
  · exact hc
  · exact ExtAt.pure hs trivial

private theorem ExtAt.ite {α : Type} {fe₁ : FEnv md} {P : α → Prop} {s : CState md}
    {c : Prop} [Decidable c] {a₁ a₂ b₁ b₂ : (CheckCM md) α}
    (ht : c → ExtAt fe₁ P s a₁ a₂) (hf : ¬c → ExtAt fe₁ P s b₁ b₂) :
    ExtAt fe₁ P s (if c then a₁ else b₁) (if c then a₂ else b₂) := by
  by_cases hc : c
  · rw [if_pos hc, if_pos hc]; exact ht hc
  · rw [if_neg hc, if_neg hc]; exact hf hc

private theorem ExtAt.of_bool {fe₁ : FEnv md} {s : CState md} {m₁ m₂ : (CheckCM md) Bool}
    (h : m₁ s = m₂ s ∧ ∀ b s', m₁ s = .ok (b, s') → StateClosed fe₁ s') :
    ExtAt fe₁ (fun _ => True) s m₁ m₂ :=
  ⟨h.1, fun b s' hr => ⟨trivial, h.2 b s' hr⟩⟩

private theorem ExtAt.to_bool {fe₁ : FEnv md} {s : CState md} {m₁ m₂ : (CheckCM md) Bool}
    (h : ExtAt fe₁ (fun _ => True) s m₁ m₂) :
    m₁ s = m₂ s ∧ ∀ b s', m₁ s = .ok (b, s') → StateClosed fe₁ s' :=
  ⟨h.1, fun b s' hr => (h.2 b s' hr).2⟩

private theorem ExtAt.to_opt {fe₁ : FEnv md} {s : CState md} {m₁ m₂ : (CheckCM md) (Option (Expr md))}
    (h : ExtAt fe₁ (ClosedOptE fe₁) s m₁ m₂) :
    m₁ s = m₂ s ∧
    ∀ o s', m₁ s = .ok (o, s') →
      StateClosed fe₁ s' ∧ ∀ v, o = some v → constsResolveFP fe₁ v = true :=
  ⟨h.1, fun o s' hr => let ⟨ho, hs'⟩ := h.2 o s' hr; ⟨hs', ho⟩⟩

private theorem constsResolveFP_list_getD {fe : FEnv md} {args : List (Expr md)}
    {d : Expr md} (hargs : ∀ a ∈ args, constsResolveFP fe a = true)
    (hd : constsResolveFP fe d = true) (idx : Nat) :
    constsResolveFP fe (args.getD idx d) = true := by
  simp only [List.getD]
  cases hget : args[idx]? with
  | none => exact hd
  | some a => exact hargs a (List.mem_of_getElem? hget)

end ExtAtKit

/-! ## Section 1: Literal and `Nat` reductions -/

section Stage1

variable {mode : CheckMode} {fe₁ fe₂ : FEnv md} {F : Nat}

theorem litMajorToCtorI_ext (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F)
    {d : Nat} {e : Expr md} {s : CState md}
    (he : constsResolveFP fe₁ e = true) (hs : StateClosed fe₁ s) :
    litMajorToCtorI (coreKnotI mode fe₁ F) fe₁ d e s =
      litMajorToCtorI (coreKnotI mode fe₂ F) fe₂ d e s ∧
    (∀ v s', litMajorToCtorI (coreKnotI mode fe₁ F) fe₁ d e s = .ok (v, s') →
      constsResolveFP fe₁ v = true ∧ StateClosed fe₁ s') := by
  cases e with
  | lit l =>
    cases l with
    | strVal str =>
      unfold litMajorToCtorI
      dsimp only
      rw [hExt.strLit]
      refine ExtAt.ite (fun hstr => ?_) (fun _ => ExtAt.pure hs he)
      refine ExtAt.bind_pure ?_
      exact ih.whnf d (strLitToConstructor str) s (constsResolveFP_strLitToConstructor hstr str) hs
    | natVal n =>
      unfold litMajorToCtorI
      dsimp only
      exact ⟨hExt.litToCtorIfNatI_eq _ s, fun v s' hr =>
        let ⟨hv, hs'⟩ := litToCtorIfNatI_closed he hr; ⟨hv, hs' ▸ hs⟩⟩
  | _ =>
    unfold litMajorToCtorI
    dsimp only
    exact ⟨hExt.litToCtorIfNatI_eq _ s, fun v s' hr =>
      let ⟨hv, hs'⟩ := litToCtorIfNatI_closed he hr; ⟨hv, hs' ▸ hs⟩⟩

theorem projLitToCtorI_ext (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F)
    {d : Nat} {e : Expr md} {s : CState md}
    (he : constsResolveFP fe₁ e = true) (hs : StateClosed fe₁ s) :
    projLitToCtorI (coreKnotI mode fe₁ F) fe₁ d e s =
      projLitToCtorI (coreKnotI mode fe₂ F) fe₂ d e s ∧
    (∀ v s', projLitToCtorI (coreKnotI mode fe₁ F) fe₁ d e s = .ok (v, s') →
      constsResolveFP fe₁ v = true ∧ StateClosed fe₁ s') := by
  cases e with
  | lit l =>
    cases l with
    | strVal str =>
      unfold projLitToCtorI
      dsimp only
      rw [hExt.strLit]
      refine ExtAt.ite (fun hstr => ?_) (fun _ => ExtAt.pure hs he)
      refine ExtAt.bind_pure ?_
      exact ih.whnf d (strLitToConstructor str) s (constsResolveFP_strLitToConstructor hstr str) hs
    | natVal _ => exact ExtAt.pure hs he
  | _ => exact ExtAt.pure hs he

theorem reduceNatI_ext (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F)
    {d : Nat} {e : Expr md} {s : CState md}
    (he : constsResolveFP fe₁ e = true) (hs : StateClosed fe₁ s) :
    reduceNatI (coreKnotI mode fe₁ F) fe₁ d e s =
      reduceNatI (coreKnotI mode fe₂ F) fe₂ d e s ∧
    (∀ o s', reduceNatI (coreKnotI mode fe₁ F) fe₁ d e s = .ok (o, s') →
      StateClosed fe₁ s' ∧ ∀ v, o = some v → constsResolveFP fe₁ v = true) := by
  apply ExtAt.to_opt
  cases e with
  | app f₁ b =>
    simp only [constsResolveFP_app, Bool.and_eq_true] at he
    obtain ⟨hf₁, hb⟩ := he
    cases f₁ with
    | const c us =>
      cases us with
      | cons _ _ => exact ExtAt.pure hs (fun _ h => nomatch h)
      | nil =>
        cases c with
        | role r =>
          cases r with
          | natSucc =>
            unfold reduceNatI
            dsimp only
            rw [hExt.natLit]
            refine ExtAt.ite (fun hnat => ?_) (fun _ => ExtAt.pure hs (fun _ h => nomatch h))
            refine ExtAt.bind (ih.whnf d b s hb hs) fun w s₁ _ hs₁ => ?_
            cases rawNatLitC? w with
            | none => exact ExtAt.pure hs₁ (fun _ h => nomatch h)
            | some n =>
              exact ExtAt.pure hs₁ fun v hv => by
                obtain rfl := Option.some.inj hv
                exact constsResolveFP_natLit hnat (n + 1)
          | _ => exact ExtAt.pure hs (fun _ h => nomatch h)
        | _ => exact ExtAt.pure hs (fun _ h => nomatch h)
    | app f₂ a =>
      simp only [constsResolveFP_app, Bool.and_eq_true] at hf₁
      obtain ⟨hf₂, ha⟩ := hf₁
      cases f₂ with
      | const c us =>
        cases us with
        | cons _ _ => exact ExtAt.pure hs (fun _ h => nomatch h)
        | nil =>
          unfold reduceNatI
          dsimp only
          cases hop : NatBinOp.ofKey? c with
          | none => exact ExtAt.pure hs (fun _ h => nomatch h)
          | some op =>
            have hc : (fe₁.find? c).isSome = true := hf₂
            rw [hExt.natOpStoredF_eq hc, hExt.natLit]
            refine ExtAt.ite (fun hst => ?_) (fun _ => ?_)
            · refine ExtAt.bind (ih.whnf d a s ha hs) fun w₁ s₁ _ hs₁ => ?_
              cases rawNatLitC? w₁ with
              | none => exact ExtAt.pure hs₁ (fun _ h => nomatch h)
              | some n₁ =>
                refine ExtAt.bind (ih.whnf d b s₁ hb hs₁) fun w₂ s₂ _ hs₂ => ?_
                cases rawNatLitC? w₂ with
                | none => exact ExtAt.pure hs₂ (fun _ h => nomatch h)
                | some n₂ =>
                  exact ExtAt.pure hs₂ fun v hv => by
                    have hkey := NatBinOp.ofKey?_key hop
                    rw [hkey] at hst
                    exact hExt.closed₁.natBinOp_resultExec hst hv
            · refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.pure hs (fun _ h => nomatch h))
              refine ExtAt.bind (ih.whnf d a s ha hs) fun w₁ s₁ _ hs₁ => ?_
              cases rawNatLitC? w₁ with
              | none => exact ExtAt.pure hs₁ (fun _ h => nomatch h)
              | some _ =>
                refine ExtAt.bind (ih.whnf d b s₁ hb hs₁) fun w₂ s₂ _ hs₂ => ?_
                cases rawNatLitC? w₂ with
                | none => exact ExtAt.pure hs₂ (fun _ h => nomatch h)
                | some _ => exact ExtAt.throw
      | _ => exact ExtAt.pure hs (fun _ h => nomatch h)
    | _ => exact ExtAt.pure hs (fun _ h => nomatch h)
  | _ => exact ExtAt.pure hs (fun _ h => nomatch h)

/-! ## Section 2: Spine and telescope checks -/

theorem iotaCertsIAux_ext (ih : KnotExtAt mode fe₁ fe₂ F) {d : Nat} {lic : Bool}
    (ty : Expr md) (acc args : List (Expr md)) (s : CState md)
    (hty : constsResolveFP fe₁ ty = true)
    (hacc : ∀ a ∈ acc, constsResolveFP fe₁ a = true)
    (hargs : ∀ a ∈ args, constsResolveFP fe₁ a = true)
    (hs : StateClosed fe₁ s) :
    iotaCertsIAux (coreKnotI mode fe₁ F) fe₁ d lic ty acc args s =
      iotaCertsIAux (coreKnotI mode fe₂ F) fe₂ d lic ty acc args s ∧
    (∀ b s', iotaCertsIAux (coreKnotI mode fe₁ F) fe₁ d lic ty acc args s = .ok (b, s') →
      StateClosed fe₁ s') := by
  apply ExtAt.to_bool
  rw [iotaCertsIAux.eq_def, iotaCertsIAux.eq_def]
  cases hArgs : args with
  | nil => exact ExtAt.pure hs trivial
  | cons arg rest =>
    have harg : constsResolveFP fe₁ arg = true := hargs arg (hArgs ▸ List.mem_cons_self)
    have hrest : ∀ a ∈ rest, constsResolveFP fe₁ a = true :=
      fun a ha => hargs a (hArgs ▸ List.mem_cons_of_mem arg ha)
    have hacc' : ∀ a ∈ arg :: acc, constsResolveFP fe₁ a = true := fun a ha => by
      rcases List.mem_cons.mp ha with rfl | hm
      · exact harg
      · exact hacc a hm
    cases ty with
    | forallE dom body mb =>
      simp only [constsResolveFP_forallE, Bool.and_eq_true] at hty
      refine ExtAt.ite (fun _ => ?_) (fun _ => ?_)
      · exact ExtAt.of_bool (iotaCertsIAux_ext ih body (arg :: acc) rest s hty.2 hacc' hrest hs)
      · refine ExtAt.bind_same (fun dom' s₁ hr => instListM_closed hs hty.1 hacc hr) ?_
        intro dom' s₁ hdom' hs₁
        refine ExtAt.bind (ih.inferIO d arg s₁ harg hs₁) fun ta s₂ hta hs₂ => ?_
        refine ExtAt.bind (ExtAt.of_bool (ih.defeq d ta dom' s₂ hta hdom' hs₂)) fun ok s₃ _ hs₃ => ?_
        refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.pure hs₃ trivial)
        exact ExtAt.of_bool (iotaCertsIAux_ext ih body (arg :: acc) rest s₃ hty.2 hacc' hrest hs₃)
    | bvar i =>
      cases hAcc : acc with
      | nil => exact ExtAt.pure hs trivial
      | cons a₀ acc₀ =>
        refine ExtAt.bind_same (fun ty' s₁ hr => instListM_closed hs hty (hAcc ▸ hacc) hr) ?_
        intro ty' s₁ hty' hs₁
        exact ExtAt.of_bool (iotaCertsIAux_ext ih ty' [] (arg :: rest) s₁ hty'
          (fun _ h => nomatch h) (hArgs ▸ hargs) hs₁)
    | _ => exact ExtAt.pure hs trivial
termination_by (args.length, acc.length)
decreasing_by
  all_goals first
    | (rw [hArgs]; apply Prod.Lex.left; simp; done)
    | (rw [hArgs, hAcc]; apply Prod.Lex.right; simp; done)

theorem iotaCertsI_ext (ih : KnotExtAt mode fe₁ fe₂ F) {d : Nat} {lic : Bool}
    {ty : Expr md} {args : List (Expr md)} {s : CState md}
    (hty : constsResolveFP fe₁ ty = true)
    (hargs : ∀ a ∈ args, constsResolveFP fe₁ a = true)
    (hs : StateClosed fe₁ s) :
    iotaCertsI (coreKnotI mode fe₁ F) fe₁ d lic ty args s =
      iotaCertsI (coreKnotI mode fe₂ F) fe₂ d lic ty args s ∧
    (∀ b s', iotaCertsI (coreKnotI mode fe₁ F) fe₁ d lic ty args s = .ok (b, s') →
      StateClosed fe₁ s') :=
  iotaCertsIAux_ext ih ty [] args s hty (fun _ h => nomatch h) hargs hs

theorem defEqListI_ext (ih : KnotExtAt mode fe₁ fe₂ F) {d : Nat} :
    ∀ {as bs : List (Expr md)} {s : CState md},
      (∀ a ∈ as, constsResolveFP fe₁ a = true) →
      (∀ b ∈ bs, constsResolveFP fe₁ b = true) →
      StateClosed fe₁ s →
      defEqListI (coreKnotI mode fe₁ F) fe₁ d as bs s =
        defEqListI (coreKnotI mode fe₂ F) fe₂ d as bs s ∧
      (∀ b s', defEqListI (coreKnotI mode fe₁ F) fe₁ d as bs s = .ok (b, s') →
        StateClosed fe₁ s')
  | [], [], s, _, _, hs => ExtAt.to_bool (ExtAt.pure hs trivial)
  | [], _ :: _, s, _, _, hs => ExtAt.to_bool (ExtAt.pure hs trivial)
  | _ :: _, [], s, _, _, hs => ExtAt.to_bool (ExtAt.pure hs trivial)
  | a :: as, b :: bs, s, has, hbs, hs => by
    apply ExtAt.to_bool
    unfold defEqListI
    refine ExtAt.bind
      (ExtAt.of_bool (ih.defeq d a b s (has a List.mem_cons_self)
        (hbs b List.mem_cons_self) hs))
      fun ok s₁ _ hs₁ => ?_
    refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.pure hs₁ trivial)
    exact ExtAt.of_bool (defEqListI_ext ih
      (fun x hx => has x (List.mem_cons_of_mem a hx))
      (fun y hy => hbs y (List.mem_cons_of_mem b hy)) hs₁)

theorem defEqAppArgsI_ext (ih : KnotExtAt mode fe₁ fe₂ F) {d : Nat} :
    ∀ {a b : Expr md} {s : CState md},
      constsResolveFP fe₁ a = true → constsResolveFP fe₁ b = true → StateClosed fe₁ s →
      defEqAppArgsI (coreKnotI mode fe₁ F) d a b s =
        defEqAppArgsI (coreKnotI mode fe₂ F) d a b s ∧
      (∀ v s', defEqAppArgsI (coreKnotI mode fe₁ F) d a b s = .ok (v, s') →
        StateClosed fe₁ s')
  | .app f₁ x₁, .app f₂ x₂, s, ha, hb, hs => by
    simp only [constsResolveFP_app, Bool.and_eq_true] at ha hb
    apply ExtAt.to_bool
    unfold defEqAppArgsI
    refine ExtAt.bind (ExtAt.of_bool (defEqAppArgsI_ext ih ha.1 hb.1 hs)) fun ok s₁ _ hs₁ => ?_
    refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.pure hs₁ trivial)
    exact ExtAt.of_bool (ih.defeq d x₁ x₂ s₁ ha.2 hb.2 hs₁)
  | .app _ _, .bvar _, s, _, _, hs | .app _ _, .fvar _ _, s, _, _, hs
  | .app _ _, .sort _, s, _, _, hs | .app _ _, .const _ _, s, _, _, hs
  | .app _ _, .lam _ _ _, s, _, _, hs | .app _ _, .forallE _ _ _, s, _, _, hs
  | .app _ _, .letE _ _ _ _, s, _, _, hs | .app _ _, .lit _, s, _, _, hs
  | .app _ _, .proj _ _ _, s, _, _, hs
  | .bvar _, _, s, _, _, hs | .fvar _ _, _, s, _, _, hs
  | .sort _, _, s, _, _, hs | .const _ _, _, s, _, _, hs
  | .lam _ _ _, _, s, _, _, hs | .forallE _ _ _, _, s, _, _, hs
  | .letE _ _ _ _, _, s, _, _, hs | .lit _, _, s, _, _, hs
  | .proj _ _ _, _, s, _, _, hs => ExtAt.to_bool (ExtAt.pure hs trivial)

theorem iotaIndexOkI_ext (ih : KnotExtAt mode fe₁ fe₂ F) {d mI rP cnP : Nat}
    {tyCtor : Expr md} {margs idx : List (Expr md)} {s : CState md}
    (hty : constsResolveFP fe₁ tyCtor = true)
    (hmargs : ∀ a ∈ margs, constsResolveFP fe₁ a = true)
    (hidx : ∀ a ∈ idx, constsResolveFP fe₁ a = true)
    (hs : StateClosed fe₁ s) :
    iotaIndexOkI (coreKnotI mode fe₁ F) fe₁ d mI rP cnP tyCtor margs idx s =
      iotaIndexOkI (coreKnotI mode fe₂ F) fe₂ d mI rP cnP tyCtor margs idx s ∧
    (∀ b s', iotaIndexOkI (coreKnotI mode fe₁ F) fe₁ d mI rP cnP tyCtor margs idx s = .ok (b, s') →
      StateClosed fe₁ s') := by
  apply ExtAt.to_bool
  unfold iotaIndexOkI
  refine ExtAt.ite (fun _ => ExtAt.pure hs trivial) (fun _ => ?_)
  refine ExtAt.bind_pure ?_
  cases hr : Expr.piResidual tyCtor margs with
  | none => exact ExtAt.pure hs trivial
  | some residual =>
    have hres := constsResolveFP_piResidual hty hmargs hr
    refine ExtAt.bind_pure ?_
    have hresArgs := constsResolveFP_getAppArgsC hres
    exact ExtAt.of_bool (defEqListI_ext ih
      (fun a ha => hresArgs a (List.mem_of_mem_drop ha)) hidx hs)

theorem defeqSpineI_ext (ih : KnotExtAt mode fe₁ fe₂ F) {d : Nat}
    {a b : Expr md} {s : CState md}
    (ha : constsResolveFP fe₁ a = true) (hb : constsResolveFP fe₁ b = true)
    (hs : StateClosed fe₁ s) :
    defeqSpineI (coreKnotI mode fe₁ F) fe₁ d a b s =
      defeqSpineI (coreKnotI mode fe₂ F) fe₂ d a b s ∧
    (∀ v s', defeqSpineI (coreKnotI mode fe₁ F) fe₁ d a b s = .ok (v, s') →
      StateClosed fe₁ s') := by
  apply ExtAt.to_bool
  unfold defeqSpineI
  cases Expr.getAppFn a with
  | const n us =>
    cases Expr.getAppFn b with
    | const n' us' =>
      refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.pure hs trivial)
      refine ExtAt.bind_same (fun o s₁ hr => ⟨trivial, isEquivListLM_stateClosed hs hr⟩) ?_
      intro o s₁ _ hs₁
      cases o with
      | none => exact ExtAt.pure hs₁ trivial
      | some ok =>
        cases ok with
        | false => exact ExtAt.pure hs₁ trivial
        | true => exact ExtAt.of_bool (defEqAppArgsI_ext ih ha hb hs₁)
    | _ => exact ExtAt.pure hs trivial
  | _ => exact ExtAt.pure hs trivial

/-! ## Section 3: Irrelevance and eta/unit certificates -/

theorem proofIrrelI_ext (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F)
    {d : Nat} {a b : Expr md} {s : CState md}
    (ha : constsResolveFP fe₁ a = true) (hb : constsResolveFP fe₁ b = true)
    (hs : StateClosed fe₁ s) :
    proofIrrelI (coreKnotI mode fe₁ F) fe₁ d a b s =
      proofIrrelI (coreKnotI mode fe₂ F) fe₂ d a b s ∧
    (∀ v s', proofIrrelI (coreKnotI mode fe₁ F) fe₁ d a b s = .ok (v, s') →
      StateClosed fe₁ s') := by
  apply ExtAt.to_bool
  unfold proofIrrelI
  refine ExtAt.bind (ih.inferIO d a s ha hs) fun ta s₁ hta hs₁ => ?_
  refine ExtAt.bind (ih.whnf d ta s₁ hta hs₁) fun wta s₂ hwta hs₂ => ?_
  rw [hExt.isUnitLikeTyC_eq hwta]
  refine ExtAt.bind_pure ?_
  refine ExtAt.ite (fun _ => ?_) (fun _ => ?_)
  · refine ExtAt.bind (ih.inferIO d b s₂ hb hs₂) fun tb s₃ htb hs₃ => ?_
    refine ExtAt.bind (ih.whnf d tb s₃ htb hs₃) fun wtb s₄ hwtb hs₄ => ?_
    rw [hExt.isUnitLikeTyC_eq hwtb]
    refine ExtAt.bind_pure ?_
    exact ExtAt.ite (fun _ => ExtAt.pure hs₄ trivial) (fun _ => ExtAt.pure hs₄ trivial)
  · refine ExtAt.bind (ih.inferIO d ta s₂ hta hs₂) fun tta s₃ htta hs₃ => ?_
    refine ExtAt.bind (ih.whnf d tta s₃ htta hs₃) fun wtta s₄ _ hs₄ => ?_
    cases wtta with
    | sort uT =>
      refine ExtAt.bind_pure ?_
      refine ExtAt.bind_same (fun o s₅ hr => ⟨trivial, isEquivLM_stateClosed hs₄ hr⟩) ?_
      intro o s₅ _ hs₅
      refine ExtAt.bind (ExtAt.liftFueled hs₅ fun _ _ => trivial) fun okA s₆ _ hs₆ => ?_
      refine ExtAt.bind (ih.inferIO d b s₆ hb hs₆) fun tb s₇ htb hs₇ => ?_
      refine ExtAt.bind (ih.inferIO d tb s₇ htb hs₇) fun ttb s₈ httb hs₈ => ?_
      refine ExtAt.bind (ih.whnf d ttb s₈ httb hs₈) fun wttb s₉ _ hs₉ => ?_
      cases wttb with
      | sort vT =>
        refine ExtAt.bind_pure ?_
        refine ExtAt.bind_same (fun o₂ s₁₀ hr => ⟨trivial, isEquivLM_stateClosed hs₉ hr⟩) ?_
        intro o₂ s₁₀ _ hs₁₀
        refine ExtAt.bind (ExtAt.liftFueled hs₁₀ fun _ _ => trivial) fun okB s₁₁ _ hs₁₁ => ?_
        exact ExtAt.pure hs₁₁ trivial
      | _ => exact ExtAt.pure hs₉ trivial
    | _ => exact ExtAt.pure hs₄ trivial

theorem structEtaProjCertsI_ext (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F)
    {d : Nat} {TI T : Key md} {us' : List Level} {targs : List (Expr md)}
    {b : Expr md} {lpsT : List LevelParam}
    (hT : (fe₁.find? T).isSome = true)
    (htargs : ∀ a ∈ targs, constsResolveFP fe₁ a = true)
    (hb : constsResolveFP fe₁ b = true) :
    ∀ (is : List Nat) (s : CState md), StateClosed fe₁ s →
      structEtaProjCertsI (coreKnotI mode fe₁ F) fe₁ d TI T us' targs b lpsT is s =
        structEtaProjCertsI (coreKnotI mode fe₂ F) fe₂ d TI T us' targs b lpsT is s ∧
      (∀ v s',
        structEtaProjCertsI (coreKnotI mode fe₁ F) fe₁ d TI T us' targs b lpsT is s = .ok (v, s') →
        StateClosed fe₁ s')
  | [], s, hs => ExtAt.to_bool (ExtAt.pure hs trivial)
  | i :: rest, s, hs => by
    apply ExtAt.to_bool
    unfold structEtaProjCertsI
    rw [hExt.projFn T i hT]
    cases hf : fe₁.find? (projFnName T i) with
    | none => exact ExtAt.pure hs trivial
    | some ci =>
      cases ci with
      | recInfo cvp mIp rPp rulesp =>
        refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.pure hs trivial)
        refine ExtAt.bind_pure ?_
        have hpf : (fe₁.find? (projFnName T i)).isSome = true := by rw [hf]; rfl
        refine ExtAt.bind (constTyAtM_ext hExt (projFnName TI i) hpf us' hs) fun pty s₁ hpty hs₁ => ?_
        have hargs : ∀ x ∈ targs ++ [b], constsResolveFP fe₁ x = true := fun x hx => by
          rcases List.mem_append.mp hx with h1 | h2
          · exact htargs x h1
          · rw [List.mem_singleton.mp h2]; exact hb
        refine ExtAt.bind (ExtAt.of_bool (iotaCertsI_ext ih hpty hargs hs₁)) fun ok s₂ _ hs₂ => ?_
        refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.pure hs₂ trivial)
        exact ExtAt.of_bool (structEtaProjCertsI_ext hExt ih hT htargs hb rest s₂ hs₂)
      | _ => exact ExtAt.pure hs trivial

theorem structEtaCertWithI_ext (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F)
    {d : Nat} {a b wtb : Expr md} {s : CState md}
    (ha : constsResolveFP fe₁ a = true) (hb : constsResolveFP fe₁ b = true)
    (hwtb : constsResolveFP fe₁ wtb = true) (hs : StateClosed fe₁ s) :
    structEtaCertWithI mode (coreKnotI mode fe₁ F) fe₁ d a b wtb s =
      structEtaCertWithI mode (coreKnotI mode fe₂ F) fe₂ d a b wtb s ∧
    (∀ v s', structEtaCertWithI mode (coreKnotI mode fe₁ F) fe₁ d a b wtb s = .ok (v, s') →
      StateClosed fe₁ s') := by
  apply ExtAt.to_bool
  unfold structEtaCertWithI
  have hafn := constsResolveFP_getAppFn ha
  cases hfnA : Expr.getAppFn a with
  | const c us =>
    rw [hfnA] at hafn
    have hc : (fe₁.find? c).isSome = true := hafn
    refine ExtAt.bind_pure ?_
    rw [hExt.find?_eq_of_isSome hc]
    cases hfc : fe₁.find? c with
    | none => exact ExtAt.pure hs trivial
    | some cic =>
      cases cic with
      | ctorInfo cvc cnP cnF =>
        refine ExtAt.bind_pure ?_
        have haargs := constsResolveFP_getAppArgsC ha
        refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.pure hs trivial)
        have hwfn := constsResolveFP_getAppFn hwtb
        cases hfnW : Expr.getAppFn wtb with
        | const T us' =>
          rw [hfnW] at hwfn
          have hT : (fe₁.find? T).isSome = true := hwfn
          refine ExtAt.bind_pure ?_
          rw [hExt.find?_eq_of_isSome hT]
          cases hfT : fe₁.find? T with
          | none => exact ExtAt.pure hs trivial
          | some ciT =>
            cases ciT with
            | indInfo cvT caps =>
              refine ExtAt.bind_pure ?_
              have htargs := constsResolveFP_getAppArgsC hwtb
              rw [hExt.towerSlotsAllF_eq hT caps.etaFields, hExt.recSlotsAllF_eq hT caps.etaFields]
              refine ExtAt.ite (fun hcond => ?_) (fun _ => ExtAt.pure hs trivial)
              have hslots : fe₁.towerSlotsAllF T caps.etaFields = true ∨
                  fe₁.recSlotsAllF T caps.etaFields = true :=
                Bool.or_eq_true _ _ |>.mp hcond.2.2.2.2.2.2.2
              refine ExtAt.bind_same (fun o s₁ hr => ⟨trivial, isEquivListLM_stateClosed hs hr⟩) ?_
              intro o s₁ _ hs₁
              refine ExtAt.bind (ExtAt.liftFueled hs₁ fun _ _ => trivial) fun lok s₂ _ hs₂ => ?_
              refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.pure hs₂ trivial)
              refine ExtAt.bind (constTyAtM_ext hExt T hT us' hs₂) fun tyT s₃ htyT hs₃ => ?_
              refine ExtAt.bind (ExtAt.certAt hs₃ (ExtAt.of_bool (iotaCertsI_ext ih htyT htargs hs₃))) ?_
              intro ok1 s₄ _ hs₄
              refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.pure hs₄ trivial)
              refine ExtAt.bind (ExtAt.certAt hs₄
                (ExtAt.ite (fun _ => ExtAt.pure hs₄ trivial) (fun _ =>
                  ExtAt.of_bool (structEtaProjCertsI_ext hExt ih hT htargs hb _ s₄ hs₄))))
                fun ok2 s₅ _ hs₅ => ?_
              refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.pure hs₅ trivial)
              refine ExtAt.bind (ExtAt.of_bool (defEqListI_ext ih
                (fun x hx => haargs x (List.mem_of_mem_take hx)) htargs hs₅)) fun ok3 s₆ _ hs₆ => ?_
              refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.pure hs₆ trivial)
              have hpa := projAppsI_ext hExt hT us' (Expr.getAppArgsC wtb) b caps.etaFields s₆ htargs hb hslots
              have hpaExt : ExtAt fe₁ (fun ps => ∀ p ∈ ps, constsResolveFP fe₁ p = true) s₆
                  (projAppsI fe₁ T T us' (Expr.getAppArgsC wtb) b caps.etaFields)
                  (projAppsI fe₂ T T us' (Expr.getAppArgsC wtb) b caps.etaFields) := by
                refine ⟨hpa.1, fun ps s' hr => ?_⟩
                obtain ⟨ps₀, hps₀, hpsRes⟩ := hpa.2
                rw [hps₀] at hr
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hr)
                exact ⟨hpsRes, hs₆⟩
              refine ExtAt.bind hpaExt fun projs s₇ hprojs hs₇ => ?_
              have htt : ExtAt fe₁ (fun _ => True) s₇
                  (if mode.ttChecks then do
                      let tyCtor ← constTyAtM fe₁ c c us
                      iotaCertsI (coreKnotI mode fe₁ F) fe₁ d false tyCtor (Expr.getAppArgsC wtb ++ projs)
                    else pure true)
                  (if mode.ttChecks then do
                      let tyCtor ← constTyAtM fe₂ c c us
                      iotaCertsI (coreKnotI mode fe₂ F) fe₂ d false tyCtor (Expr.getAppArgsC wtb ++ projs)
                    else pure true) := by
                refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.pure hs₇ trivial)
                refine ExtAt.bind (constTyAtM_ext hExt c hc us hs₇) fun tyCtor s₈ htyC hs₈ => ?_
                have htp : ∀ x ∈ Expr.getAppArgsC wtb ++ projs, constsResolveFP fe₁ x = true := fun x hx => by
                  rcases List.mem_append.mp hx with h1 | h2
                  · exact htargs x h1
                  · exact hprojs x h2
                exact ExtAt.of_bool (iotaCertsI_ext ih htyC htp hs₈)
              refine ExtAt.bind htt fun ok4 s₈ _ hs₈ => ?_
              refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.pure hs₈ trivial)
              exact ExtAt.of_bool (defEqListI_ext ih
                (fun x hx => haargs x (List.mem_of_mem_drop hx)) hprojs hs₈)
            | _ => exact ExtAt.pure hs trivial
        | _ => exact ExtAt.pure hs trivial
      | _ => exact ExtAt.pure hs trivial
  | _ => exact ExtAt.pure hs trivial

theorem structEtaCertI_ext (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F)
    {d : Nat} {a b : Expr md} {s : CState md}
    (ha : constsResolveFP fe₁ a = true) (hb : constsResolveFP fe₁ b = true)
    (hs : StateClosed fe₁ s) :
    structEtaCertI mode (coreKnotI mode fe₁ F) fe₁ d a b s =
      structEtaCertI mode (coreKnotI mode fe₂ F) fe₂ d a b s ∧
    (∀ v s', structEtaCertI mode (coreKnotI mode fe₁ F) fe₁ d a b s = .ok (v, s') →
      StateClosed fe₁ s') := by
  apply ExtAt.to_bool
  unfold structEtaCertI
  rw [hExt.etaCtorShapeC_eq ha]
  refine ExtAt.bind_pure ?_
  refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.pure hs trivial)
  refine ExtAt.bind (ih.inferIO d b s hb hs) fun tb s₁ htb hs₁ => ?_
  refine ExtAt.bind (ih.whnf d tb s₁ htb hs₁) fun wtb s₂ hwtb hs₂ => ?_
  exact ExtAt.of_bool (structEtaCertWithI_ext hExt ih ha hb hwtb hs₂)

theorem structUnitCertI_ext (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F)
    {d : Nat} {a b : Expr md} {s : CState md}
    (ha : constsResolveFP fe₁ a = true) (hb : constsResolveFP fe₁ b = true)
    (hs : StateClosed fe₁ s) :
    structUnitCertI mode (coreKnotI mode fe₁ F) fe₁ d a b s =
      structUnitCertI mode (coreKnotI mode fe₂ F) fe₂ d a b s ∧
    (∀ v s', structUnitCertI mode (coreKnotI mode fe₁ F) fe₁ d a b s = .ok (v, s') →
      StateClosed fe₁ s') := by
  apply ExtAt.to_bool
  unfold structUnitCertI
  refine ExtAt.bind (ih.inferIO d a s ha hs) fun ta s₁ hta hs₁ => ?_
  refine ExtAt.bind (ih.whnf d ta s₁ hta hs₁) fun wta s₂ hwta hs₂ => ?_
  have hwfn := constsResolveFP_getAppFn hwta
  cases hfn : Expr.getAppFn wta with
  | const T us' =>
    rw [hfn] at hwfn
    have hT : (fe₁.find? T).isSome = true := hwfn
    refine ExtAt.bind_pure ?_
    rw [hExt.find?_eq_of_isSome hT]
    cases hfT : fe₁.find? T with
    | none => exact ExtAt.pure hs₂ trivial
    | some ciT =>
      cases ciT with
      | indInfo cvT caps =>
        refine ExtAt.bind_pure ?_
        have htargs := constsResolveFP_getAppArgsC hwta
        refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.pure hs₂ trivial)
        refine ExtAt.bind (ih.inferIO d b s₂ hb hs₂) fun tb s₃ htb hs₃ => ?_
        refine ExtAt.bind (ih.whnf d tb s₃ htb hs₃) fun wtb s₄ hwtb hs₄ => ?_
        refine ExtAt.bind (ExtAt.of_bool (ih.defeq d wta wtb s₄ hwta hwtb hs₄)) fun ok s₅ _ hs₅ => ?_
        refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.pure hs₅ trivial)
        refine ExtAt.bind (constTyAtM_ext hExt T hT us' hs₅) fun tyT s₆ htyT hs₆ => ?_
        exact ExtAt.certAt hs₆ (ExtAt.of_bool (iotaCertsI_ext ih htyT htargs hs₆))
      | _ => exact ExtAt.pure hs₂ trivial
  | _ => exact ExtAt.pure hs₂ trivial

theorem etaCertI_ext (ih : KnotExtAt mode fe₁ fe₂ F) {d : Nat}
    {ty₁ body₁ : Expr md} {m₁ : BinderMeta} {b : Expr md} {s : CState md}
    (hty : constsResolveFP fe₁ ty₁ = true) (hbody : constsResolveFP fe₁ body₁ = true)
    (hb : constsResolveFP fe₁ b = true) (hs : StateClosed fe₁ s) :
    etaCertI mode (coreKnotI mode fe₁ F) fe₁ d ty₁ body₁ m₁ b s =
      etaCertI mode (coreKnotI mode fe₂ F) fe₂ d ty₁ body₁ m₁ b s ∧
    (∀ v s', etaCertI mode (coreKnotI mode fe₁ F) fe₁ d ty₁ body₁ m₁ b s = .ok (v, s') →
      StateClosed fe₁ s') := by
  apply ExtAt.to_bool
  unfold etaCertI
  refine ExtAt.bind (ih.inferIO d b s hb hs) fun tb s₁ htb hs₁ => ?_
  refine ExtAt.bind (ih.whnf d tb s₁ htb hs₁) fun wtb s₂ hwtb hs₂ => ?_
  cases wtb with
  | forallE ty₂ _ m₂ =>
    simp only [constsResolveFP_forallE, Bool.and_eq_true] at hwtb
    refine ExtAt.bind (ExtAt.of_bool (ih.defeq d ty₂ ty₁ s₂ hwtb.1 hty hs₂)) fun ok s₃ _ hs₃ => ?_
    refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.pure hs₃ trivial)
    refine ExtAt.bind_pure ?_
    refine ExtAt.bind_pure ?_
    refine ExtAt.bind_pure ?_
    have hfv : constsResolveFP fe₁ (Expr.fvar d ty₁) = true := hty
    have hb₁ : constsResolveFP fe₁ (Expr.instantiate1C body₁ (Expr.fvar d ty₁) 0) = true :=
      constsResolveFP_instantiate1C hbody hfv
    have hba : constsResolveFP fe₁ (Expr.app b (Expr.fvar d ty₁)) = true := by
      simp only [constsResolveFP_app, Bool.and_eq_true]; exact ⟨hb, hfv⟩
    refine ExtAt.bind (ExtAt.of_bool (ih.defeq (d + 1) _ _ s₃ hb₁ hba hs₃)) fun ok2 s₄ _ hs₄ => ?_
    cases ok2 with
    | false => exact ExtAt.pure hs₄ trivial
    | true =>
      dsimp only
      by_cases hp : (mode.verifiedChecks && !(m₁.pw == m₂.pw)) = true
      · rw [if_pos hp]; exact ⟨rfl, fun _ _ h => nomatch h⟩
      · rw [if_neg hp]; exact ExtAt.pure hs₄ trivial
  | _ => exact ExtAt.pure hs₂ trivial

theorem stuckIrrelI_ext (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F)
    {d : Nat} {a b : Expr md} {s : CState md}
    (ha : constsResolveFP fe₁ a = true) (hb : constsResolveFP fe₁ b = true)
    (hs : StateClosed fe₁ s) :
    stuckIrrelI mode (coreKnotI mode fe₁ F) fe₁ d a b s =
      stuckIrrelI mode (coreKnotI mode fe₂ F) fe₂ d a b s ∧
    (∀ v s', stuckIrrelI mode (coreKnotI mode fe₁ F) fe₁ d a b s = .ok (v, s') →
      StateClosed fe₁ s') := by
  apply ExtAt.to_bool
  unfold stuckIrrelI
  refine ExtAt.bind (ExtAt.of_bool (structEtaCertI_ext hExt ih ha hb hs)) fun ok1 s₁ _ hs₁ => ?_
  refine ExtAt.ite (fun _ => ExtAt.pure hs₁ trivial) (fun _ => ?_)
  refine ExtAt.bind (ExtAt.of_bool (structEtaCertI_ext hExt ih hb ha hs₁)) fun ok2 s₂ _ hs₂ => ?_
  refine ExtAt.ite (fun _ => ExtAt.pure hs₂ trivial) (fun _ => ?_)
  refine ExtAt.bind (ExtAt.of_bool (structUnitCertI_ext hExt ih ha hb hs₂)) fun ok3 s₃ _ hs₃ => ?_
  refine ExtAt.ite (fun _ => ExtAt.pure hs₃ trivial) (fun _ => ?_)
  exact ExtAt.of_bool (proofIrrelI_ext hExt ih ha hb hs₃)

/-! ## Section 4: Iota and projection reduction -/

theorem majorToCtorI_ext (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F)
    {d : Nat} {recName : Key md} {rules : List (RecRule md)} {major : Expr md} {s : CState md}
    (hrules : ∀ rl ∈ rules, (fe₁.find? rl.ctor).isSome = true)
    (heta : ∀ rl, rules = [rl] → rl.eta = true →
      ∀ cvj cnP cnF T us cvT caps,
        fe₁.find? rl.ctor = some (.ctorInfo cvj cnP cnF) →
        (cvj.type.piResult).getAppFn = .const T us →
        fe₁.find? T = some (.indInfo cvT caps) →
        fe₁.towerSlotsAllF T caps.etaFields = true ∨ fe₁.recSlotsAllF T caps.etaFields = true)
    (hmaj : constsResolveFP fe₁ major = true) (hs : StateClosed fe₁ s) :
    majorToCtorI mode (coreKnotI mode fe₁ F) fe₁ d recName rules major s =
      majorToCtorI mode (coreKnotI mode fe₂ F) fe₂ d recName rules major s ∧
    (∀ v s', majorToCtorI mode (coreKnotI mode fe₁ F) fe₁ d recName rules major s = .ok (v, s') →
      constsResolveFP fe₁ v = true ∧ StateClosed fe₁ s') := by
  unfold majorToCtorI
  rw [hExt.isCtorAppC_eq hmaj]
  refine ExtAt.bind_pure ?_
  refine ExtAt.ite (fun _ => ExtAt.pure hs hmaj) (fun _ => ?_)
  cases rules with
  | nil => exact ExtAt.pure hs hmaj
  | cons rl rest =>
    cases rest with
    | cons _ _ => exact ExtAt.pure hs hmaj
    | nil =>
      dsimp only
      have hctor : (fe₁.find? rl.ctor).isSome = true := hrules rl List.mem_cons_self
      rw [hExt.find?_eq_of_isSome hctor]
      cases hfc : fe₁.find? rl.ctor with
      | none => exact ExtAt.pure hs hmaj
      | some cic =>
        cases cic with
        | ctorInfo cvj cnP cnF =>
          dsimp only
          have hcvjRes : constsResolveFP fe₁ cvj.type = true := hExt.closed₁.find?_type hfc
          have hpiRes : constsResolveFP fe₁ (cvj.type.piResult).getAppFn = true :=
            constsResolveFP_getAppFn (constsResolveFP_piResult hcvjRes)
          cases hpi : (cvj.type.piResult).getAppFn with
          | const T usT =>
            dsimp only
            rw [hpi] at hpiRes
            have hT : (fe₁.find? T).isSome = true := hpiRes
            rw [hExt.find?_eq_of_isSome hT]
            cases hfT : fe₁.find? T with
            | none => exact ExtAt.pure hs hmaj
            | some ciT =>
              cases ciT with
              | indInfo cvT caps =>
                dsimp only
                refine ExtAt.ite (fun _ => ?_) (fun _ => ?_)
                · -- K rescue branch
                  refine ExtAt.bind (ih.inferIO d major s hmaj hs) fun tmaj₀ s₁ htm0 hs₁ => ?_
                  refine ExtAt.bind (ih.whnf d tmaj₀ s₁ htm0 hs₁) fun tmaj s₂ htm hs₂ => ?_
                  cases Expr.getAppFn tmaj with
                  | const T' ust =>
                    refine ExtAt.bind_pure ?_
                    refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.pure hs₂ hmaj)
                    refine ExtAt.bind_pure ?_
                    have hmargs := constsResolveFP_getAppArgsC htm
                    refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.pure hs₂ hmaj)
                    refine ExtAt.bind_pure ?_
                    refine ExtAt.bind_pure ?_
                    refine ExtAt.bind_pure ?_
                    have htake : ∀ x ∈ (Expr.getAppArgsC tmaj).take cnP, constsResolveFP fe₁ x = true :=
                      fun x hx => hmargs x (List.mem_of_mem_take hx)
                    have hfab : constsResolveFP fe₁
                        (Expr.mkAppN (.const rl.ctor ust) ((Expr.getAppArgsC tmaj).take cnP)) = true :=
                      constsResolveFP_mkAppN hctor htake
                    refine ExtAt.bind_pure ?_
                    refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.pure hs₂ hmaj)
                    refine ExtAt.bind (constTyAtM_ext hExt rl.ctor hctor ust hs₂)
                      fun tyCtor s₃ htyC hs₃ => ?_
                    refine ExtAt.bind (ExtAt.certAt hs₃
                      (ExtAt.of_bool (iotaCertsI_ext ih htyC htake hs₃))) fun ok1 s₄ _ hs₄ => ?_
                    refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.pure hs₄ hmaj)
                    refine ExtAt.bind (ih.inferIO d _ s₄ hfab hs₄) fun tfab s₅ htfab hs₅ => ?_
                    refine ExtAt.bind (ExtAt.of_bool (ih.defeq d tmaj tfab s₅ htm htfab hs₅))
                      fun ok2 s₆ _ hs₆ => ?_
                    refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.pure hs₆ hmaj)
                    refine ExtAt.bind (ExtAt.certAt hs₆
                      (ExtAt.of_bool (proofIrrelI_ext hExt ih hfab hmaj hs₆))) fun ok3 s₇ _ hs₇ => ?_
                    exact ExtAt.ite (fun _ => ExtAt.pure hs₇ hfab) (fun _ => ExtAt.pure hs₇ hmaj)
                  | _ => exact ExtAt.pure hs₂ hmaj
                · refine ExtAt.ite (fun hrlEta => ?_) (fun _ => ?_)
                  · -- η rescue branch
                    have hslots := heta rl rfl hrlEta cvj cnP cnF T usT cvT caps hfc hpi hfT
                    refine ExtAt.bind (ih.inferIO d major s hmaj hs) fun tmaj₀ s₁ htm0 hs₁ => ?_
                    refine ExtAt.bind (ih.whnf d tmaj₀ s₁ htm0 hs₁) fun tmaj s₂ htm hs₂ => ?_
                    cases Expr.getAppFn tmaj with
                    | const T' ust =>
                      refine ExtAt.bind_pure ?_
                      have hmargs := constsResolveFP_getAppArgsC htm
                      refine ExtAt.bind_pure ?_
                      refine ExtAt.bind_pure ?_
                      refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.pure hs₂ hmaj)
                      refine ExtAt.bind_pure ?_
                      have hpa := projAppsI_ext hExt hT ust (Expr.getAppArgsC tmaj) major caps.etaFields s₂ hmargs hmaj hslots
                      have hpaExt : ExtAt fe₁ (fun ps => ∀ p ∈ ps, constsResolveFP fe₁ p = true) s₂
                          (projAppsI fe₁ T T ust (Expr.getAppArgsC tmaj) major caps.etaFields)
                          (projAppsI fe₂ T T ust (Expr.getAppArgsC tmaj) major caps.etaFields) := by
                        refine ⟨hpa.1, fun ps s' hr => ?_⟩
                        obtain ⟨ps₀, hps₀, hpsRes⟩ := hpa.2
                        rw [hps₀] at hr
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hr)
                        exact ⟨hpsRes, hs₂⟩
                      refine ExtAt.bind hpaExt fun projs s₃ hprojs hs₃ => ?_
                      refine ExtAt.bind_pure ?_
                      refine ExtAt.bind_pure ?_
                      refine ExtAt.bind_pure ?_
                      have hmp : ∀ x ∈ Expr.getAppArgsC tmaj ++ projs, constsResolveFP fe₁ x = true := fun x hx => by
                        rcases List.mem_append.mp hx with h1 | h2
                        · exact hmargs x h1
                        · exact hprojs x h2
                      have hfab : constsResolveFP fe₁
                          (Expr.mkAppN (.const rl.ctor ust) (Expr.getAppArgsC tmaj ++ projs)) = true :=
                        constsResolveFP_mkAppN hctor hmp
                      refine ExtAt.bind_pure ?_
                      refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.pure hs₃ hmaj)
                      refine ExtAt.bind (constTyAtM_ext hExt rl.ctor hctor ust hs₃)
                        fun tyCtor s₄ htyC hs₄ => ?_
                      refine ExtAt.bind (ExtAt.certAt hs₄
                        (ExtAt.of_bool (iotaCertsI_ext ih htyC hmp hs₄))) fun ok1 s₅ _ hs₅ => ?_
                      refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.pure hs₅ hmaj)
                      refine ExtAt.bind
                        (ExtAt.of_bool (structEtaCertWithI_ext hExt ih hfab hmaj htm hs₅))
                        fun ok2 s₆ _ hs₆ => ?_
                      refine ExtAt.ite (fun _ => ExtAt.pure hs₆ hfab) (fun _ => ?_)
                      refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.pure hs₆ hmaj)
                      refine ExtAt.bind
                        (ExtAt.of_bool (proofIrrelI_ext hExt ih hfab hmaj hs₆))
                        fun ok3 s₇ _ hs₇ => ?_
                      exact ExtAt.ite (fun _ => ExtAt.pure hs₇ hfab) (fun _ => ExtAt.pure hs₇ hmaj)
                    | _ => exact ExtAt.pure hs₂ hmaj
                  · -- `And` rescue branch
                    refine ExtAt.ite (fun hTand => ?_) (fun _ => ExtAt.pure hs hmaj)
                    have hA : (fe₁.find? andName).isSome = true := hTand ▸ hT
                    refine ExtAt.bind (ih.inferIO d major s hmaj hs) fun tmaj₀ s₁ htm0 hs₁ => ?_
                    refine ExtAt.bind (ih.whnf d tmaj₀ s₁ htm0 hs₁) fun tmaj s₂ htm hs₂ => ?_
                    cases Expr.getAppFn tmaj with
                    | const T' ust =>
                      refine ExtAt.bind_pure ?_
                      have hmargs := constsResolveFP_getAppArgsC htm
                      rw [hExt.andRescueSlotsF_eq hA rl.ctor cnP ust]
                      refine ExtAt.bind_pure ?_
                      refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.pure hs₂ hmaj)
                      refine ExtAt.bind_pure ?_
                      have hpn := projNodesI_closed hT hmaj [0, 1] s₂
                      have hpnExt : ExtAt fe₁ (fun ps => ∀ p ∈ ps, constsResolveFP fe₁ p = true) s₂
                          (projNodesI T major [0, 1]) (projNodesI T major [0, 1]) := by
                        refine ⟨rfl, fun ps s' hr => ?_⟩
                        obtain ⟨ps₀, hps₀, hpsRes⟩ := hpn
                        rw [hps₀] at hr
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hr)
                        exact ⟨hpsRes, hs₂⟩
                      refine ExtAt.bind hpnExt fun projs s₃ hprojs hs₃ => ?_
                      refine ExtAt.bind_pure ?_
                      refine ExtAt.bind_pure ?_
                      refine ExtAt.bind_pure ?_
                      have hmp : ∀ x ∈ Expr.getAppArgsC tmaj ++ projs, constsResolveFP fe₁ x = true := fun x hx => by
                        rcases List.mem_append.mp hx with h1 | h2
                        · exact hmargs x h1
                        · exact hprojs x h2
                      have hfab : constsResolveFP fe₁
                          (Expr.mkAppN (.const rl.ctor ust) (Expr.getAppArgsC tmaj ++ projs)) = true :=
                        constsResolveFP_mkAppN hctor hmp
                      refine ExtAt.bind_pure ?_
                      refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.pure hs₃ hmaj)
                      refine ExtAt.bind (constTyAtM_ext hExt rl.ctor hctor ust hs₃)
                        fun tyCtor s₄ htyC hs₄ => ?_
                      refine ExtAt.bind (ExtAt.certAt hs₄
                        (ExtAt.of_bool (iotaCertsI_ext ih htyC hmp hs₄))) fun ok1 s₅ _ hs₅ => ?_
                      refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.pure hs₅ hmaj)
                      refine ExtAt.bind (ih.inferIO d _ s₅ hfab hs₅) fun tfab s₆ htfab hs₆ => ?_
                      refine ExtAt.bind (ExtAt.of_bool (ih.defeq d tmaj tfab s₆ htm htfab hs₆))
                        fun ok2 s₇ _ hs₇ => ?_
                      refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.pure hs₇ hmaj)
                      refine ExtAt.bind (ExtAt.certAt hs₇
                        (ExtAt.of_bool (proofIrrelI_ext hExt ih hfab hmaj hs₇))) fun ok3 s₈ _ hs₈ => ?_
                      exact ExtAt.ite (fun _ => ExtAt.pure hs₈ hfab) (fun _ => ExtAt.pure hs₈ hmaj)
                    | _ => exact ExtAt.pure hs₂ hmaj
              | _ => exact ExtAt.pure hs hmaj
          | _ => exact ExtAt.pure hs hmaj
        | _ => exact ExtAt.pure hs hmaj

theorem prepareMajorI_ext (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F)
    {d : Nat} {recName : Key md} {rules : List (RecRule md)} {major : Expr md} {s : CState md}
    (hrules : ∀ rl ∈ rules, (fe₁.find? rl.ctor).isSome = true)
    (heta : ∀ rl, rules = [rl] → rl.eta = true →
      ∀ cvj cnP cnF T us cvT caps,
        fe₁.find? rl.ctor = some (.ctorInfo cvj cnP cnF) →
        (cvj.type.piResult).getAppFn = .const T us →
        fe₁.find? T = some (.indInfo cvT caps) →
        fe₁.towerSlotsAllF T caps.etaFields = true ∨ fe₁.recSlotsAllF T caps.etaFields = true)
    (hmaj : constsResolveFP fe₁ major = true) (hs : StateClosed fe₁ s) :
    prepareMajorI mode (coreKnotI mode fe₁ F) fe₁ d recName rules major s =
      prepareMajorI mode (coreKnotI mode fe₂ F) fe₂ d recName rules major s ∧
    (∀ v s', prepareMajorI mode (coreKnotI mode fe₁ F) fe₁ d recName rules major s = .ok (v, s') →
      constsResolveFP fe₁ v = true ∧ StateClosed fe₁ s') := by
  unfold prepareMajorI
  refine ExtAt.ite (fun _ => ?_) (fun _ => ?_)
  · refine ExtAt.bind (majorToCtorI_ext hExt ih hrules heta hmaj hs) fun majorK s₁ hmK hs₁ => ?_
    refine ExtAt.bind (ih.whnf d majorK s₁ hmK hs₁) fun major₀ s₂ hm0 hs₂ => ?_
    exact litMajorToCtorI_ext hExt ih hm0 hs₂
  · refine ExtAt.bind (ih.whnf d major s hmaj hs) fun major₀ s₁ hm0 hs₁ => ?_
    refine ExtAt.bind (litMajorToCtorI_ext hExt ih hm0 hs₁) fun major₁ s₂ hm1 hs₂ => ?_
    exact majorToCtorI_ext hExt ih hrules heta hm1 hs₂

/-! ## Array-slice ι helpers (B12) -/

private theorem constsResolveFP_pushRange {fe : FEnv md}
    {a : Array (Expr md)} (ha : ∀ x ∈ a.toList, constsResolveFP fe x = true)
    (i j : Nat) (acc : Array (Expr md))
    (hacc : ∀ x ∈ acc.toList, constsResolveFP fe x = true) :
    ∀ x ∈ (pushRange acc a i j).toList, constsResolveFP fe x = true := by
  unfold pushRange
  split
  · next h =>
    apply constsResolveFP_pushRange ha (i + 1) j (acc.push a[i])
    intro x hx
    rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hacc x hx
    · exact ha a[i] (Array.mem_toList_iff.mpr (Array.getElem_mem h.2))
  · exact hacc
termination_by j - i

private theorem constsResolveFP_iotaVals {fe : FEnv md}
    {args margs : Array (Expr md)} {p q : Nat}
    (hargs : ∀ x ∈ args.toList, constsResolveFP fe x = true)
    (hmargs : ∀ x ∈ margs.toList, constsResolveFP fe x = true) :
    ∀ x ∈ (iotaVals args p margs q).toList, constsResolveFP fe x = true := by
  unfold iotaVals
  exact constsResolveFP_pushRange hmargs _ _ _
    (constsResolveFP_pushRange hargs _ _ _ (fun _ h => by simp at h))

private theorem constsResolveFP_iotaValsAt {fe : FEnv md}
    {pn : Expr md} {args margs : Array (Expr md)} {p q : Nat}
    (hpn : constsResolveFP fe pn = true)
    (hargs : ∀ x ∈ args.toList, constsResolveFP fe x = true)
    (hmargs : ∀ x ∈ margs.toList, constsResolveFP fe x = true) :
    ∀ x ∈ (iotaValsAt pn args p margs q).toList, constsResolveFP fe x = true := by
  unfold iotaValsAt
  refine constsResolveFP_pushRange hmargs _ _ _
    (constsResolveFP_pushRange hargs _ _ _ (fun x hx => ?_))
  have hmem : x = pn := by simpa using hx
  subst hmem
  exact hpn

theorem defEqArrSliceI_ext (ih : KnotExtAt mode fe₁ fe₂ F)
    {d : Nat} {a b : Array (Expr md)}
    (ha : ∀ x ∈ a.toList, constsResolveFP fe₁ x = true)
    (hb : ∀ x ∈ b.toList, constsResolveFP fe₁ x = true)
    (ia stopA ib stopB : Nat) {s : CState md} (hs : StateClosed fe₁ s) :
    defEqArrSliceI (coreKnotI mode fe₁ F) d a ia stopA b ib stopB s =
      defEqArrSliceI (coreKnotI mode fe₂ F) d a ia stopA b ib stopB s ∧
    (∀ ok s', defEqArrSliceI (coreKnotI mode fe₁ F) d a ia stopA b ib stopB s = .ok (ok, s') →
      StateClosed fe₁ s') := by
  apply ExtAt.to_bool
  unfold defEqArrSliceI
  by_cases hia : ia < stopA ∧ ia < a.size
  · rw [dif_pos hia, dif_pos hia]
    by_cases hib : ib < stopB ∧ ib < b.size
    · rw [dif_pos hib, dif_pos hib]
      have hax := ha _ (Array.mem_toList_iff.mpr (Array.getElem_mem hia.2))
      have hbx := hb _ (Array.mem_toList_iff.mpr (Array.getElem_mem hib.2))
      refine ExtAt.bind (ExtAt.of_bool (ih.defeq d a[ia] b[ib] s hax hbx hs)) fun ok s₁ _ hs₁ => ?_
      refine ExtAt.ite
        (fun _ => ExtAt.of_bool (defEqArrSliceI_ext ih ha hb (ia + 1) stopA (ib + 1) stopB hs₁))
        (fun _ => ExtAt.pure hs₁ trivial)
    · rw [dif_neg hib, dif_neg hib]; exact ExtAt.pure hs trivial
  · rw [dif_neg hia, dif_neg hia]; exact ExtAt.pure hs trivial
termination_by stopA - ia

theorem iotaCertsArrGo_ext (ih : KnotExtAt mode fe₁ fe₂ F)
    {d : Nat} {lic : Bool} {args : Array (Expr md)}
    (hargs : ∀ x ∈ args.toList, constsResolveFP fe₁ x = true)
    (ty : Expr md) (st i stop : Nat) {s : CState md}
    (hty : constsResolveFP fe₁ ty = true) (hs : StateClosed fe₁ s) :
    iotaCertsArrGo (coreKnotI mode fe₁ F) d lic ty args st i stop s =
      iotaCertsArrGo (coreKnotI mode fe₂ F) d lic ty args st i stop s ∧
    (∀ o s', iotaCertsArrGo (coreKnotI mode fe₁ F) d lic ty args st i stop s = .ok (o, s') →
      StateClosed fe₁ s' ∧ ∀ p, o = some p → constsResolveFP fe₁ p.1 = true) := by
  unfold iotaCertsArrGo
  by_cases hi : i < stop ∧ i < args.size
  · rw [dif_pos hi, dif_pos hi]
    dsimp only
    have harg := hargs _ (Array.mem_toList_iff.mpr (Array.getElem_mem hi.2))
    cases ty with
    | forallE dom body mb =>
      dsimp only
      simp only [constsResolveFP_forallE, Bool.and_eq_true] at hty
      by_cases hskip : (lic && mb.pw.isNever) = true
      · rw [if_pos hskip, if_pos hskip]
        exact iotaCertsArrGo_ext ih hargs body st (i + 1) stop hty.2 hs
      · rw [if_neg hskip, if_neg hskip]
        have hdom' : constsResolveFP fe₁ (Expr.instantiateRevRange dom args st i) = true :=
      constsResolveFP_instantiateRevRange hty.1 hargs
        have hres : ExtAt fe₁ (fun o => ∀ p, o = some p → constsResolveFP fe₁ p.1 = true) s
            (do
              let ta ← (coreKnotI mode fe₁ F).inferIO d args[i]
              if ← (coreKnotI mode fe₁ F).defeq d ta (Expr.instantiateRevRange dom args st i) then
                iotaCertsArrGo (coreKnotI mode fe₁ F) d lic body args st (i + 1) stop
              else pure none)
            (do
              let ta ← (coreKnotI mode fe₂ F).inferIO d args[i]
              if ← (coreKnotI mode fe₂ F).defeq d ta (Expr.instantiateRevRange dom args st i) then
                iotaCertsArrGo (coreKnotI mode fe₂ F) d lic body args st (i + 1) stop
              else pure none) := by
          refine ExtAt.bind (ih.inferIO d args[i] s harg hs) fun ta s₁ hta hs₁ => ?_
          refine ExtAt.bind (ExtAt.of_bool (ih.defeq d ta _ s₁ hta hdom' hs₁)) fun ok s₂ _ hs₂ => ?_
          refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.pure hs₂ (fun _ h => nomatch h))
          have hr := iotaCertsArrGo_ext ih (d := d) (lic := lic) hargs body st (i + 1) stop hty.2 hs₂
          exact ⟨hr.1, fun o s' h => let ⟨hs', ho⟩ := hr.2 o s' h; ⟨ho, hs'⟩⟩
        exact ⟨hres.1, fun o s' h => let ⟨ho, hs'⟩ := hres.2 o s' h; ⟨hs', ho⟩⟩
    | bvar idx =>
      dsimp only
      by_cases hsi : st < i
      · rw [if_pos hsi, if_pos hsi]
        have hty' : constsResolveFP fe₁ (Expr.instantiateRevRange (.bvar idx) args st i) = true :=
          constsResolveFP_instantiateRevRange (e := .bvar idx) hty hargs
        exact iotaCertsArrGo_ext ih hargs _ i i stop hty' hs
      · rw [if_neg hsi, if_neg hsi]
        refine ⟨rfl, fun o s' hr => ?_⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hr)
        exact ⟨hs, fun _ h => nomatch h⟩
    | _ =>
      dsimp only
      refine ⟨rfl, fun o s' hr => ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hr)
      exact ⟨hs, fun _ h => nomatch h⟩
  · rw [dif_neg hi, dif_neg hi]
    refine ⟨rfl, fun o s' hr => ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hr)
    exact ⟨hs, fun p hp => by obtain rfl := Option.some.inj hp; exact hty⟩
termination_by (stop - i, i - st)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; omega)

theorem iotaCertsArrI_ext (ih : KnotExtAt mode fe₁ fe₂ F)
    {d : Nat} {lic : Bool} {ty : Expr md} {args : Array (Expr md)} {stop : Nat} {s : CState md}
    (hty : constsResolveFP fe₁ ty = true)
    (hargs : ∀ x ∈ args.toList, constsResolveFP fe₁ x = true)
    (hs : StateClosed fe₁ s) :
    iotaCertsArrI (coreKnotI mode fe₁ F) d lic ty args stop s =
      iotaCertsArrI (coreKnotI mode fe₂ F) d lic ty args stop s ∧
    (∀ ok s', iotaCertsArrI (coreKnotI mode fe₁ F) d lic ty args stop s = .ok (ok, s') →
      StateClosed fe₁ s') := by
  apply ExtAt.to_bool
  unfold iotaCertsArrI
  have hgo := iotaCertsArrGo_ext ih (d := d) (lic := lic) hargs ty 0 0 stop hty hs
  refine ExtAt.bind ⟨hgo.1, fun o s' hr => let ⟨hs', ho⟩ := hgo.2 o s' hr; ⟨ho, hs'⟩⟩ ?_
  intro o s₁ _ hs₁
  cases o with
  | some _ => exact ExtAt.pure hs₁ trivial
  | none => exact ExtAt.pure hs₁ trivial

theorem iotaCertsArrLast_ext (ih : KnotExtAt mode fe₁ fe₂ F)
    {d : Nat} {lic : Bool} {ty : Expr md} {args : Array (Expr md)} {st stop : Nat}
    {last : Expr md} {s : CState md}
    (hty : constsResolveFP fe₁ ty = true)
    (hargs : ∀ x ∈ args.toList, constsResolveFP fe₁ x = true)
    (hlast : constsResolveFP fe₁ last = true)
    (hs : StateClosed fe₁ s) :
    iotaCertsArrLast (coreKnotI mode fe₁ F) d lic ty args st stop last s =
      iotaCertsArrLast (coreKnotI mode fe₂ F) d lic ty args st stop last s ∧
    (∀ ok s', iotaCertsArrLast (coreKnotI mode fe₁ F) d lic ty args st stop last s = .ok (ok, s') →
      StateClosed fe₁ s') := by
  apply ExtAt.to_bool
  unfold iotaCertsArrLast
  cases ty with
  | forallE dom body mb =>
    simp only [constsResolveFP_forallE, Bool.and_eq_true] at hty
    refine ExtAt.ite (fun _ => ExtAt.pure hs trivial) (fun _ => ?_)
    have hdom' : constsResolveFP fe₁ (Expr.instantiateRevRange dom args st stop) = true :=
      constsResolveFP_instantiateRevRange hty.1 hargs
    refine ExtAt.bind (ih.inferIO d last s hlast hs) fun ta s₁ hta hs₁ => ?_
    exact ExtAt.of_bool (ih.defeq d ta _ s₁ hta hdom' hs₁)
  | bvar idx =>
    refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.pure hs trivial)
    have hty' : constsResolveFP fe₁ (Expr.instantiateRevRange (.bvar idx) args st stop) = true :=
      constsResolveFP_instantiateRevRange (e := .bvar idx) hty hargs
    cases htyEq : Expr.instantiateRevRange (.bvar idx) args st stop with
    | forallE dom body mb =>
      rw [htyEq] at hty'
      simp only [constsResolveFP_forallE, Bool.and_eq_true] at hty'
      refine ExtAt.ite (fun _ => ExtAt.pure hs trivial) (fun _ => ?_)
      refine ExtAt.bind (ih.inferIO d last s hlast hs) fun ta s₁ hta hs₁ => ?_
      exact ExtAt.of_bool (ih.defeq d ta dom s₁ hta hty'.1 hs₁)
    | _ => exact ExtAt.pure hs trivial
  | _ => exact ExtAt.pure hs trivial

theorem iotaCertsArrPlusI_ext (ih : KnotExtAt mode fe₁ fe₂ F)
    {d : Nat} {lic : Bool} {ty : Expr md} {args : Array (Expr md)} {stop : Nat}
    {last : Expr md} {s : CState md}
    (hty : constsResolveFP fe₁ ty = true)
    (hargs : ∀ x ∈ args.toList, constsResolveFP fe₁ x = true)
    (hlast : constsResolveFP fe₁ last = true)
    (hs : StateClosed fe₁ s) :
    iotaCertsArrPlusI (coreKnotI mode fe₁ F) d lic ty args stop last s =
      iotaCertsArrPlusI (coreKnotI mode fe₂ F) d lic ty args stop last s ∧
    (∀ ok s', iotaCertsArrPlusI (coreKnotI mode fe₁ F) d lic ty args stop last s = .ok (ok, s') →
      StateClosed fe₁ s') := by
  apply ExtAt.to_bool
  unfold iotaCertsArrPlusI
  have hgo := iotaCertsArrGo_ext ih (d := d) (lic := lic) hargs ty 0 0 stop hty hs
  refine ExtAt.bind ⟨hgo.1, fun o s' hr => let ⟨hs', ho⟩ := hgo.2 o s' hr; ⟨ho, hs'⟩⟩ ?_
  intro o s₁ ho hs₁
  cases o with
  | none => exact ExtAt.pure hs₁ trivial
  | some p =>
    exact ExtAt.of_bool (iotaCertsArrLast_ext ih (ho p rfl) hargs hlast hs₁)

private theorem piResidualArrGo_closed {fe : FEnv md} {margs : Array (Expr md)}
    (hmargs : ∀ x ∈ margs.toList, constsResolveFP fe x = true)
    (ty : Expr md) (st i : Nat) (hty : constsResolveFP fe ty = true)
    {res : Expr md} (hres : piResidualArrGo ty margs st i = some res) :
    constsResolveFP fe res = true := by
  unfold piResidualArrGo at hres
  by_cases hi : i < margs.size
  · rw [if_pos hi] at hres
    cases ty with
    | forallE _ body _ =>
      simp only [constsResolveFP_forallE, Bool.and_eq_true] at hty
      exact piResidualArrGo_closed hmargs body st (i + 1) hty.2 hres
    | bvar idx =>
      by_cases hsi : st < i
      · rw [if_pos hsi] at hres
        exact piResidualArrGo_closed hmargs _ i i
          (constsResolveFP_instantiateRevRange (e := .bvar idx) hty hmargs) hres
      · rw [if_neg hsi] at hres; exact nomatch hres
    | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      exact nomatch hres
  · rw [if_neg hi] at hres
    obtain rfl := Option.some.inj hres
    exact constsResolveFP_instantiateRevRange hty hmargs
termination_by (margs.size - i, i - st)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; omega)

theorem iotaIndexOkArrI_ext (ih : KnotExtAt mode fe₁ fe₂ F)
    {d mI rP cnP : Nat} {tyCtor : Expr md} {margs args : Array (Expr md)} {s : CState md}
    (hty : constsResolveFP fe₁ tyCtor = true)
    (hmargs : ∀ x ∈ margs.toList, constsResolveFP fe₁ x = true)
    (hargs : ∀ x ∈ args.toList, constsResolveFP fe₁ x = true)
    (hs : StateClosed fe₁ s) :
    iotaIndexOkArrI (coreKnotI mode fe₁ F) d mI rP cnP tyCtor margs args s =
      iotaIndexOkArrI (coreKnotI mode fe₂ F) d mI rP cnP tyCtor margs args s ∧
    (∀ ok s', iotaIndexOkArrI (coreKnotI mode fe₁ F) d mI rP cnP tyCtor margs args s = .ok (ok, s') →
      StateClosed fe₁ s') := by
  apply ExtAt.to_bool
  unfold iotaIndexOkArrI
  refine ExtAt.ite (fun _ => ExtAt.pure hs trivial) (fun _ => ?_)
  cases hpr : piResidualArrGo tyCtor margs 0 0 with
  | none => exact ExtAt.pure hs trivial
  | some residual =>
    have hresCl := piResidualArrGo_closed hmargs tyCtor 0 0 hty hpr
    have hresArgs := constsResolveFP_getAppArgsArr_mem hresCl
    exact ExtAt.of_bool (defEqArrSliceI_ext ih hresArgs hargs cnP (Expr.getAppArgsArr residual).size rP mI hs)

theorem iotaCheckArrI_ext (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F)
    {d : Nat} {c : Key md} {us : List Level} {cv : ConstantVal md} {mI rP : Nat}
    {rules : List (RecRule md)} {args : Array (Expr md)} (hmI : mI < args.size)
    {s : CState md}
    (hrec : fe₁.find? c = some (.recInfo cv mI rP rules))
    (hargs : ∀ a ∈ args.toList, constsResolveFP fe₁ a = true)
    (hs : StateClosed fe₁ s) :
    iotaCheckArrI mode (coreKnotI mode fe₁ F) fe₁ d c us cv mI rP rules args hmI s =
      iotaCheckArrI mode (coreKnotI mode fe₂ F) fe₂ d c us cv mI rP rules args hmI s ∧
    (∀ o s',
      iotaCheckArrI mode (coreKnotI mode fe₁ F) fe₁ d c us cv mI rP rules args hmI s = .ok (o, s') →
      StateClosed fe₁ s' ∧
      ∀ rl margs, o = some (rl, margs) →
        rl ∈ rules ∧ constsResolveFP fe₁ rl.rhs = true ∧
        ∀ a ∈ margs.toList, constsResolveFP fe₁ a = true) := by
  have hrc := hExt.closed₁.consts c _ hrec
  simp only [ConstClosed] at hrc
  have hcvTy : constsResolveFP fe₁ cv.type = true := hrc.1
  have hrulesCtor : ∀ rl ∈ rules, (fe₁.find? rl.ctor).isSome = true :=
    fun rl hrl => (hrc.2 rl hrl).2.1
  have heta : ∀ rl, rules = [rl] → rl.eta = true →
      ∀ cvj cnP cnF T us cvT caps,
        fe₁.find? rl.ctor = some (.ctorInfo cvj cnP cnF) →
        (cvj.type.piResult).getAppFn = .const T us →
        fe₁.find? T = some (.indInfo cvT caps) →
        fe₁.towerSlotsAllF T caps.etaFields = true ∨ fe₁.recSlotsAllF T caps.etaFields = true :=
    fun rl hEq hE => hExt.closed₁.etaSlots c cv mI rP rl (hEq ▸ hrec) hE
  have hmajArg : constsResolveFP fe₁ args[mI] = true :=
    hargs _ (Array.mem_toList_iff.mpr (Array.getElem_mem hmI))
  let P : Option (RecRule md × Array (Expr md)) → Prop := fun o =>
    ∀ rl margs, o = some (rl, margs) →
      rl ∈ rules ∧ constsResolveFP fe₁ rl.rhs = true ∧
      ∀ a ∈ margs.toList, constsResolveFP fe₁ a = true
  suffices h : ExtAt fe₁ P s
      (iotaCheckArrI mode (coreKnotI mode fe₁ F) fe₁ d c us cv mI rP rules args hmI)
      (iotaCheckArrI mode (coreKnotI mode fe₂ F) fe₂ d c us cv mI rP rules args hmI) by
    exact ⟨h.1, fun o s' hr => let ⟨ho, hs'⟩ := h.2 o s' hr; ⟨hs', ho⟩⟩
  unfold iotaCheckArrI
  refine ExtAt.bind (prepareMajorI_ext hExt ih hrulesCtor heta hmajArg hs) fun major s₁ hmaj hs₁ => ?_
  have hmfn := constsResolveFP_getAppFn hmaj
  cases hfn : Expr.getAppFn major with
  | const cj usj =>
    rw [hfn] at hmfn
    have hcj : (fe₁.find? cj).isSome = true := hmfn
    dsimp only
    rw [hExt.find?_eq_of_isSome hcj]
    cases hfcj : fe₁.find? cj with
    | none => exact ExtAt.pure hs₁ (fun _ _ h => nomatch h)
    | some cic =>
      cases cic with
      | ctorInfo cvj cnP cnF =>
        have hcvjTy : constsResolveFP fe₁ cvj.type = true := hExt.closed₁.find?_type hfcj
        cases hrlFind : rules.find? (fun r' => r'.ctor == cj) with
        | none => exact ExtAt.pure hs₁ (fun _ _ h => nomatch h)
        | some rl =>
          have hrlMem : rl ∈ rules := List.mem_of_find?_eq_some hrlFind
          have hrlCl := hrc.2 rl hrlMem
          refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.pure hs₁ (fun _ _ h => nomatch h))
          refine ExtAt.ite (fun _ => ExtAt.throw) (fun hNotInert => ?_)
          have hmargs : ∀ a ∈ (Expr.getAppArgsArr major).toList, constsResolveFP fe₁ a = true :=
            constsResolveFP_getAppArgsArr_mem hmaj
          refine ExtAt.bind_same (fun o s₃ hr => ⟨trivial, isEquivListLM_stateClosed hs₁ hr⟩) ?_
          intro o s₃ _ hs₃
          refine ExtAt.bind (ExtAt.liftFueled hs₃ fun _ _ => trivial) fun lok s₄ _ hs₄ => ?_
          refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.pure hs₄ (fun _ _ h => nomatch h))
          have hafterParams : ∀ (okP : Bool) (s₅ : CState md), StateClosed fe₁ s₅ →
              ExtAt fe₁ P s₅
                (if okP = true then do
                  let certsOk ←
                    if mode.certs = true then do
                      let tyRec ← constTyAtWithM c cv us
                      if ← iotaCertsArrPlusI (coreKnotI mode fe₁ F) d mode.betaGate tyRec args mI major then do
                        let tyCtor ← constTyAtWithM cj cvj usj
                        if ← iotaCertsArrI (coreKnotI mode fe₁ F) d mode.betaGate tyCtor
                            (Expr.getAppArgsArr major) (Expr.getAppArgsArr major).size then
                          iotaIndexOkArrI (coreKnotI mode fe₁ F) d mI rP rl.ctorParams tyCtor
                            (Expr.getAppArgsArr major) args
                        else pure false
                      else pure false
                    else pure true
                  if certsOk = true then pure (some (rl, Expr.getAppArgsArr major))
                  else pure none
                else pure none)
                (if okP = true then do
                  let certsOk ←
                    if mode.certs = true then do
                      let tyRec ← constTyAtWithM c cv us
                      if ← iotaCertsArrPlusI (coreKnotI mode fe₂ F) d mode.betaGate tyRec args mI major then do
                        let tyCtor ← constTyAtWithM cj cvj usj
                        if ← iotaCertsArrI (coreKnotI mode fe₂ F) d mode.betaGate tyCtor
                            (Expr.getAppArgsArr major) (Expr.getAppArgsArr major).size then
                          iotaIndexOkArrI (coreKnotI mode fe₂ F) d mI rP rl.ctorParams tyCtor
                            (Expr.getAppArgsArr major) args
                        else pure false
                      else pure false
                    else pure true
                  if certsOk = true then pure (some (rl, Expr.getAppArgsArr major))
                  else pure none
                else pure none) := by
            intro okP s₅ hs₅
            refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.pure hs₅ (fun _ _ h => nomatch h))
            have hafterCerts : ∀ (okC : Bool) (s₆ : CState md), StateClosed fe₁ s₆ →
                ExtAt fe₁ P s₆
                  (if okC = true then pure (some (rl, Expr.getAppArgsArr major)) else pure none)
                  (if okC = true then pure (some (rl, Expr.getAppArgsArr major)) else pure none) := by
              intro okC s₆ hs₆
              refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.pure hs₆ (fun _ _ h => nomatch h))
              exact ExtAt.pure hs₆ fun rl' margs' hEq => by
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hEq)
                exact ⟨hrlMem, hrlCl.1, hmargs⟩
            refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.bind_pure (hafterCerts true s₅ hs₅))
            refine ExtAt.bind_same (fun tyRec s₆ hr => constTyAtWithM_closed hs₅ hcvTy hr) ?_
            intro tyRec s₆ htyRec hs₆
            refine ExtAt.bind (ExtAt.of_bool (iotaCertsArrPlusI_ext ih htyRec hargs hmaj hs₆))
              fun okR s₇ _ hs₇ => ?_
            refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.bind_pure (hafterCerts false s₇ hs₇))
            refine ExtAt.bind_same (fun tyCtor s₈ hr => constTyAtWithM_closed hs₇ hcvjTy hr) ?_
            intro tyCtor s₈ htyCtor hs₈
            refine ExtAt.bind (ExtAt.of_bool (iotaCertsArrI_ext ih htyCtor hmargs hs₈))
              fun okC s₉ _ hs₉ => ?_
            refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.bind_pure (hafterCerts false s₉ hs₉))
            refine ExtAt.bind (ExtAt.of_bool (iotaIndexOkArrI_ext ih htyCtor hmargs hargs hs₉))
              fun okI s₁₀ _ hs₁₀ => hafterCerts okI s₁₀ hs₁₀
          refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.bind_pure (hafterParams true s₄ hs₄))
          cases hfire : rl.fire with
          | inert => exact absurd hfire hNotInert
          | plain =>
            refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.bind_pure (hafterParams true s₄ hs₄))
            refine ExtAt.bind (ExtAt.of_bool (defEqArrSliceI_ext ih hmargs hargs 0 rl.ctorParams 0 (min rl.ctorParams (mI + 1)) hs₄))
              fun okP s₅ _ hs₅ => hafterParams okP s₅ hs₅
          | nested lvls pins =>
            have hpins := hrlCl.2.2 lvls pins hfire
            have hpin : ExtAt fe₁ (fun xs => ∀ x ∈ xs, constsResolveFP fe₁ x = true) s₄
                (pinArgsI cv.levelParams us (args.extract 0 (min rP (mI + 1))).toList (rP - 1) pins)
                (pinArgsI cv.levelParams us (args.extract 0 (min rP (mI + 1))).toList (rP - 1) pins) := by
              obtain ⟨rs, hrs, hrsRes⟩ :=
                pinArgsI_closed (lps := cv.levelParams) (us := us)
                  (t := rP - 1) (constsResolveFP_extract hargs 0 (min rP (mI + 1))) pins s₄ hpins
              refine ⟨rfl, fun xs s' hr => ?_⟩
              rw [hrs] at hr
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hr)
              exact ⟨hrsRes, hs₄⟩
            refine ExtAt.bind hpin fun cmpArgs s₅ hcmpA hs₅ => ?_
            refine ExtAt.bind (ExtAt.of_bool (defEqListI_ext ih
              (constsResolveFP_extract hmargs 0 rl.ctorParams) hcmpA hs₅))
              fun okP s₆ _ hs₆ => hafterParams okP s₆ hs₆
      | _ => exact ExtAt.pure hs₁ (fun _ _ h => nomatch h)
  | _ => exact ExtAt.pure hs₁ (fun _ _ h => nomatch h)

abbrev ClosedIotaRes (fe₁ : FEnv md) : IotaRes md → Prop
  | .none => True
  | .reduced e => constsResolveFP fe₁ e = true
  | .raw e => constsResolveFP fe₁ e = true
  | .app rhs vals =>
    constsResolveFP fe₁ rhs = true ∧ ∀ a ∈ vals.toList, constsResolveFP fe₁ a = true

theorem iotaRecStepArrI_ext (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F)
    {d : Nat} {c : Key md} {us : List Level} {cv : ConstantVal md} {mI rP : Nat}
    {rules : List (RecRule md)} {e : Expr md} {args : Array (Expr md)} (hmI : mI < args.size)
    {s : CState md}
    (hrec : fe₁.find? c = some (.recInfo cv mI rP rules))
    (he : constsResolveFP fe₁ e = true)
    (hargs : ∀ a ∈ args.toList, constsResolveFP fe₁ a = true)
    (hs : StateClosed fe₁ s) :
    iotaRecStepArrI mode (coreKnotI mode fe₁ F) fe₁ d c us cv mI rP rules e args hmI s =
      iotaRecStepArrI mode (coreKnotI mode fe₂ F) fe₂ d c us cv mI rP rules e args hmI s ∧
    (∀ o s',
      iotaRecStepArrI mode (coreKnotI mode fe₁ F) fe₁ d c us cv mI rP rules e args hmI s = .ok (o, s') →
      ClosedIotaRes fe₁ o ∧ StateClosed fe₁ s') := by
  unfold iotaRecStepArrI
  have hchk := iotaCheckArrI_ext hExt ih (d := d) (us := us) hmI hrec hargs hs
  refine ExtAt.bind ⟨hchk.1, fun o s' hr => let ⟨hs', ho⟩ := hchk.2 o s' hr; ⟨ho, hs'⟩⟩ ?_
  intro o s₁ ho hs₁
  cases o with
  | none => exact ExtAt.pure hs₁ trivial
  | some p =>
    obtain ⟨rl, margs⟩ := p
    obtain ⟨_, hrhsCl, hmargs⟩ := ho rl margs rfl
    refine ExtAt.ite (fun _ => ?_) (fun _ => ?_)
    · have hpnCl := constsResolveFP_dropArgsC (args.size - rP) he
      refine ExtAt.ite (fun _ => ?_) (fun _ => ?_)
      · refine ExtAt.bind_same (fun body s₂ hr => ruleBodyAtWithM_closed hs₁ hrhsCl hr) ?_
        intro body s₂ hbody hs₂
        exact ExtAt.pure hs₂ (constsResolveFP_instantiateRev hbody
          (constsResolveFP_iotaValsAt hpnCl hargs hmargs))
      · have hrawCl := constsResolveFP_lamBodyN (rP + rl.nfields) hrhsCl
        have hbodyCl : constsResolveFP fe₁
            (if (isIdLevelSubstS cv.levelParams us || !(lamBodyN (rP + rl.nfields) rl.rhs).hasLP) = true
             then lamBodyN (rP + rl.nfields) rl.rhs
             else Expr.instLevelParams cv.levelParams us (lamBodyN (rP + rl.nfields) rl.rhs)) = true := by
          split
          · exact hrawCl
          · rw [constsResolveFP_instLevelParams]; exact hrawCl
        exact ExtAt.pure hs₁ (constsResolveFP_instantiateRev hbodyCl
          (constsResolveFP_iotaVals hargs hmargs))
    · refine ExtAt.bind_same (fun rhs s₂ hr => ruleRhsAtWithM_closed hs₁ hrhsCl hr) ?_
      intro rhs s₂ hrhs hs₂
      cases rhs with
      | lam ty b mb =>
        refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.pure hs₂ hrhs)
        exact ExtAt.pure hs₂ ⟨hrhs, constsResolveFP_iotaVals hargs hmargs⟩
      | _ =>
        exact ExtAt.pure hs₂ (constsResolveFP_mkAppRange
          (constsResolveFP_mkAppRange hrhs hargs) hmargs)

theorem iotaRecArrI_ext (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F)
    {d : Nat} {c : Key md} {us : List Level} {cv : ConstantVal md} {mI rP : Nat}
    {rules : List (RecRule md)} {args : Array (Expr md)} (hmI : mI < args.size)
    {s : CState md}
    (hrec : fe₁.find? c = some (.recInfo cv mI rP rules))
    (hargs : ∀ a ∈ args.toList, constsResolveFP fe₁ a = true)
    (hs : StateClosed fe₁ s) :
    iotaRecArrI mode (coreKnotI mode fe₁ F) fe₁ d c us cv mI rP rules args hmI s =
      iotaRecArrI mode (coreKnotI mode fe₂ F) fe₂ d c us cv mI rP rules args hmI s ∧
    (∀ o s',
      iotaRecArrI mode (coreKnotI mode fe₁ F) fe₁ d c us cv mI rP rules args hmI s = .ok (o, s') →
      StateClosed fe₁ s' ∧ ∀ v, o = some v → constsResolveFP fe₁ v = true) := by
  apply ExtAt.to_opt
  unfold iotaRecArrI
  have hchk := iotaCheckArrI_ext hExt ih (d := d) (us := us) hmI hrec hargs hs
  refine ExtAt.bind ⟨hchk.1, fun o s' hr => let ⟨hs', ho⟩ := hchk.2 o s' hr; ⟨ho, hs'⟩⟩ ?_
  intro o s₁ ho hs₁
  cases o with
  | none => exact ExtAt.pure hs₁ (fun _ h => nomatch h)
  | some p =>
    obtain ⟨rl, margs⟩ := p
    obtain ⟨_, hrhsCl, hmargs⟩ := ho rl margs rfl
    refine ExtAt.bind_same (fun rhs s₂ hr => ruleRhsAtWithM_closed hs₁ hrhsCl hr) ?_
    intro rhs s₂ hrhs hs₂
    exact ExtAt.pure hs₂ fun v hv => by
      obtain rfl := Option.some.inj hv
      exact constsResolveFP_mkAppRange
        (constsResolveFP_mkAppRange hrhs hargs) hmargs

theorem iotaRecI_ext (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F)
    {d : Nat} {e : Expr md} {s : CState md}
    (he : constsResolveFP fe₁ e = true) (hs : StateClosed fe₁ s) :
    iotaRecI mode (coreKnotI mode fe₁ F) fe₁ d e s =
      iotaRecI mode (coreKnotI mode fe₂ F) fe₂ d e s ∧
    (∀ o s', iotaRecI mode (coreKnotI mode fe₁ F) fe₁ d e s = .ok (o, s') →
      StateClosed fe₁ s' ∧ ∀ v, o = some v → constsResolveFP fe₁ v = true) := by
  apply ExtAt.to_opt
  unfold iotaRecI
  have hfnRes := constsResolveFP_getAppFn he
  cases hfn : Expr.getAppFn e with
  | const c us =>
    rw [hfn] at hfnRes
    dsimp only
    rw [hExt.find?_eq_of_isSome hfnRes]
    cases hf : fe₁.find? c with
    | none => exact ExtAt.pure hs (fun _ h => nomatch h)
    | some ci =>
      cases ci with
      | recInfo cv mI rP rules =>
        refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.pure hs (fun _ h => nomatch h))
        by_cases hmI : mI < (Expr.getAppArgsArr e).size
        · rw [dif_pos hmI, dif_pos hmI]
          have h := iotaRecArrI_ext hExt ih (d := d) (us := us) hmI hf (constsResolveFP_getAppArgsArr_mem he) hs
          exact ⟨h.1, fun o s' hr => let ⟨hs', ho⟩ := h.2 o s' hr; ⟨ho, hs'⟩⟩
        · rw [dif_neg hmI, dif_neg hmI]
          exact ExtAt.pure hs (fun _ h => nomatch h)
      | _ => exact ExtAt.pure hs (fun _ h => nomatch h)
  | _ => exact ExtAt.pure hs (fun _ h => nomatch h)

theorem projCertI_ext (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F)
    {d : Nat} {lic : Bool} {c : Key md} {us : List Level} {args : List (Expr md)} {s : CState md}
    (hc : (fe₁.find? c).isSome = true)
    (hargs : ∀ a ∈ args, constsResolveFP fe₁ a = true)
    (hs : StateClosed fe₁ s) :
    projCertI (coreKnotI mode fe₁ F) fe₁ d lic c us args s =
      projCertI (coreKnotI mode fe₂ F) fe₂ d lic c us args s ∧
    (∀ b s', projCertI (coreKnotI mode fe₁ F) fe₁ d lic c us args s = .ok (b, s') →
      StateClosed fe₁ s') := by
  apply ExtAt.to_bool
  unfold projCertI
  refine ExtAt.bind_pure ?_
  rw [hExt.find?_eq_of_isSome hc]
  cases fe₁.find? c with
  | none => exact ExtAt.pure hs trivial
  | some ci =>
    cases ci with
    | ctorInfo _ _ _ =>
      refine ExtAt.bind (constTyAtM_ext hExt c hc us hs) fun tyC s₁ htyC hs₁ => ?_
      exact ExtAt.of_bool (iotaCertsI_ext ih htyC hargs hs₁)
    | _ => exact ExtAt.pure hs trivial

theorem projCertAtI_ext (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F)
    {d : Nat} {verified lic : Bool} {c : Key md} {us : List Level} {args : List (Expr md)}
    {s : CState md}
    (hc : (fe₁.find? c).isSome = true)
    (hargs : ∀ a ∈ args, constsResolveFP fe₁ a = true)
    (hs : StateClosed fe₁ s) :
    projCertAtI (coreKnotI mode fe₁ F) fe₁ d verified lic c us args s =
      projCertAtI (coreKnotI mode fe₂ F) fe₂ d verified lic c us args s ∧
    (∀ b s', projCertAtI (coreKnotI mode fe₁ F) fe₁ d verified lic c us args s = .ok (b, s') →
      StateClosed fe₁ s') := by
  apply ExtAt.to_bool
  unfold projCertAtI
  exact ExtAt.ite (fun _ => ExtAt.of_bool (projCertI_ext hExt ih hc hargs hs))
    (fun _ => ExtAt.pure hs trivial)

theorem reduceProjCoreI_ext (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F)
    {d : Nat} {sn : Key md} {i : Nat} {c : Expr md} {s : CState md}
    (hsn : (fe₁.find? sn).isSome = true) (hc : constsResolveFP fe₁ c = true)
    (hs : StateClosed fe₁ s) :
    reduceProjCoreI mode (coreKnotI mode fe₁ F) fe₁ d sn i c s =
      reduceProjCoreI mode (coreKnotI mode fe₂ F) fe₂ d sn i c s ∧
    (∀ o s', reduceProjCoreI mode (coreKnotI mode fe₁ F) fe₁ d sn i c s = .ok (o, s') →
      StateClosed fe₁ s' ∧ ∀ v, o = some v → constsResolveFP fe₁ v = true) := by
  apply ExtAt.to_opt
  unfold reduceProjCoreI
  refine ExtAt.bind (projLitToCtorI_ext hExt ih hc hs) fun e' s₁ he' hs₁ => ?_
  refine ExtAt.bind_pure ?_
  rw [hExt.findProj?_eq hsn i]
  cases fe₁.findProj? sn i with
  | none => exact ExtAt.pure hs₁ (fun _ h => nomatch h)
  | some entry =>
    have hfnRes := constsResolveFP_getAppFn he'
    cases hfn : Expr.getAppFn e' with
    | const k us =>
      rw [hfn] at hfnRes
      have hk : (fe₁.find? k).isSome = true := hfnRes
      refine ExtAt.bind_pure ?_
      have hargs := constsResolveFP_getAppArgsC he'
      refine ExtAt.bind_pure ?_
      refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.pure hs₁ (fun _ h => nomatch h))
      refine ExtAt.bind_pure ?_
      have hb0 : constsResolveFP fe₁ (Expr.mkBvar (md := md) 0) = true := by
        rw [Expr.mkBvar_eq]; rfl
      refine ExtAt.bind (ExtAt.of_bool (projCertAtI_ext hExt ih hk hargs hs₁)) fun ok s₂ _ hs₂ => ?_
      refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.pure hs₂ (fun _ h => nomatch h))
      exact ExtAt.pure hs₂ fun v hv => by
        obtain rfl := Option.some.inj hv
        exact constsResolveFP_list_getD hargs hb0 (entry.numParams + i)
    | _ => exact ExtAt.pure hs₁ (fun _ h => nomatch h)

/-! ## Section 5: `whnfAppI`, `betaPeelI`, `whnfStuckI`, `whnfCoreStepI`, `whnfCoreLoopI`, `whnfCoreBodyI` -/

mutual

theorem whnfAppI_ext (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F)
    {d : Nat} {k₁ k₂ : Expr md → (CheckCM md) (Expr md)}
    (hk : ∀ e s, constsResolveFP fe₁ e = true → StateClosed fe₁ s →
      k₁ e s = k₂ e s ∧ ∀ r s', k₁ e s = .ok (r, s') →
        constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s')
    (v : Expr md) (args : Array (Expr md)) (i : Nat) (s : CState md)
    (hv : constsResolveFP fe₁ v = true)
    (hargs : ∀ a ∈ args.toList, constsResolveFP fe₁ a = true)
    (hs : StateClosed fe₁ s) :
    whnfAppI mode (coreKnotI mode fe₁ F) fe₁ d k₁ v args i s =
      whnfAppI mode (coreKnotI mode fe₂ F) fe₂ d k₂ v args i s ∧
    (∀ r s', whnfAppI mode (coreKnotI mode fe₁ F) fe₁ d k₁ v args i s = .ok (r, s') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s') := by
  rw [whnfAppI, whnfAppI]
  by_cases hi : i < args.size
  · rw [dif_pos hi, dif_pos hi]
    dsimp only
    have ha : constsResolveFP fe₁ args[i] = true :=
      hargs _ (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
    have hNonLam : ∀ (w : Expr md), constsResolveFP fe₁ w = true →
        ExtAt fe₁ (fun r => constsResolveFP fe₁ r = true) s
          (do
            let fa := Expr.app w args[i]
            match ← (if iotaArityOk fe₁ fa then iotaRecI mode (coreKnotI mode fe₁ F) fe₁ d fa
                     else pure none) with
            | some e'' => do
              let v' ← k₁ e''
              whnfAppI mode (coreKnotI mode fe₁ F) fe₁ d k₁ v' args (i + 1)
            | none => whnfAppI mode (coreKnotI mode fe₁ F) fe₁ d k₁ fa args (i + 1))
          (do
            let fa := Expr.app w args[i]
            match ← (if iotaArityOk fe₂ fa then iotaRecI mode (coreKnotI mode fe₂ F) fe₂ d fa
                     else pure none) with
            | some e'' => do
              let v' ← k₂ e''
              whnfAppI mode (coreKnotI mode fe₂ F) fe₂ d k₂ v' args (i + 1)
            | none => whnfAppI mode (coreKnotI mode fe₂ F) fe₂ d k₂ fa args (i + 1)) := by
      intro w hw
      have hfa : constsResolveFP fe₁ (Expr.app w args[i]) = true := by
        simp only [constsResolveFP_app, Bool.and_eq_true]; exact ⟨hw, ha⟩
      have hiota : ExtAt fe₁ (ClosedOptE fe₁) s
          (if iotaArityOk fe₁ (Expr.app w args[i]) then
            iotaRecI mode (coreKnotI mode fe₁ F) fe₁ d (Expr.app w args[i]) else pure none)
          (if iotaArityOk fe₂ (Expr.app w args[i]) then
            iotaRecI mode (coreKnotI mode fe₂ F) fe₂ d (Expr.app w args[i]) else pure none) := by
        rw [hExt.iotaArityOk_eq hfa]
        refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.pure hs (fun _ h => nomatch h))
        have h := iotaRecI_ext hExt ih (d := d) hfa hs
        exact ⟨h.1, fun o s' hr => let ⟨hs', ho⟩ := h.2 o s' hr; ⟨ho, hs'⟩⟩
      refine ExtAt.bind hiota fun o s₁ ho hs₁ => ?_
      cases o with
      | some e'' =>
        refine ExtAt.bind (hk e'' s₁ (ho e'' rfl) hs₁) fun v' s₂ hv' hs₂ => ?_
        exact whnfAppI_ext hExt ih hk v' args (i + 1) s₂ hv' hargs hs₂
      | none =>
        exact whnfAppI_ext hExt ih hk (Expr.app w args[i]) args (i + 1) s₁ hfa hargs hs₁
    cases v with
    | lam ty body mb =>
      simp only [constsResolveFP_lam, Bool.and_eq_true] at hv
      refine ExtAt.ite (fun _ => ?_) (fun _ => ?_)
      · exact betaPeelI_ext hExt ih hk body i args (i + 1) s hv.2 hargs hs
      · refine ExtAt.bind (ih.inferIO d args[i] s ha hs) fun ta s₁ hta hs₁ => ?_
        refine ExtAt.bind (ExtAt.of_bool (ih.defeq d ta ty s₁ hta hv.1 hs₁)) fun ok s₂ _ hs₂ => ?_
        refine ExtAt.ite (fun _ => ?_) (fun _ => ?_)
        · exact betaPeelI_ext hExt ih hk body i args (i + 1) s₂ hv.2 hargs hs₂
        · exact ExtAt.pure hs₂ (constsResolveFP_mkAppRange
            (by simp only [constsResolveFP_app, constsResolveFP_lam, Bool.and_eq_true]; exact ⟨hv, ha⟩)
            hargs)
    | bvar _ => exact hNonLam _ hv
    | fvar _ _ => exact hNonLam _ hv
    | sort _ => exact hNonLam _ hv
    | const _ _ => exact hNonLam _ hv
    | app _ _ => exact hNonLam _ hv
    | forallE _ _ _ => exact hNonLam _ hv
    | letE _ _ _ _ => exact hNonLam _ hv
    | lit _ => exact hNonLam _ hv
    | proj _ _ _ => exact hNonLam _ hv
  · rw [dif_neg hi, dif_neg hi]
    exact ExtAt.pure hs hv
termination_by (args.size - i, 0)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; simp)

theorem betaPeelI_ext (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F)
    {d : Nat} {k₁ k₂ : Expr md → (CheckCM md) (Expr md)}
    (hk : ∀ e s, constsResolveFP fe₁ e = true → StateClosed fe₁ s →
      k₁ e s = k₂ e s ∧ ∀ r s', k₁ e s = .ok (r, s') →
        constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s')
    (t : Expr md) (st : Nat) (args : Array (Expr md)) (i : Nat) (s : CState md)
    (ht : constsResolveFP fe₁ t = true)
    (hargs : ∀ a ∈ args.toList, constsResolveFP fe₁ a = true)
    (hs : StateClosed fe₁ s) :
    betaPeelI mode (coreKnotI mode fe₁ F) fe₁ d k₁ t st args i s =
      betaPeelI mode (coreKnotI mode fe₂ F) fe₂ d k₂ t st args i s ∧
    (∀ r s', betaPeelI mode (coreKnotI mode fe₁ F) fe₁ d k₁ t st args i s = .ok (r, s') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s') := by
  rw [betaPeelI, betaPeelI]
  by_cases hi : i < args.size
  · rw [dif_pos hi, dif_pos hi]
    dsimp only
    have ha : constsResolveFP fe₁ args[i] = true :=
      hargs _ (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
    have hNonLam : ∀ (w : Expr md), constsResolveFP fe₁ w = true →
        ExtAt fe₁ (fun r => constsResolveFP fe₁ r = true) s
          (do
            let e' := Expr.instantiateRevRange w args st i
            let v ← k₁ e'
            whnfAppI mode (coreKnotI mode fe₁ F) fe₁ d k₁ v args i)
          (do
            let e' := Expr.instantiateRevRange w args st i
            let v ← k₂ e'
            whnfAppI mode (coreKnotI mode fe₂ F) fe₂ d k₂ v args i) := by
      intro w hw
      have he' : constsResolveFP fe₁ (Expr.instantiateRevRange w args st i) = true :=
        constsResolveFP_instantiateRevRange hw hargs
      refine ExtAt.bind (hk _ s he' hs) fun v s₁ hv hs₁ => ?_
      exact whnfAppI_ext hExt ih hk v args i s₁ hv hargs hs₁
    cases t with
    | lam ty body mb =>
      simp only [constsResolveFP_lam, Bool.and_eq_true] at ht
      refine ExtAt.ite (fun _ => ?_) (fun _ => ?_)
      · exact betaPeelI_ext hExt ih hk body st args (i + 1) s ht.2 hargs hs
      · have hty' : constsResolveFP fe₁ (Expr.instantiateRevRange ty args st i) = true :=
          constsResolveFP_instantiateRevRange ht.1 hargs
        refine ExtAt.bind (ih.inferIO d args[i] s ha hs) fun ta s₁ hta hs₁ => ?_
        refine ExtAt.bind (ExtAt.of_bool (ih.defeq d ta _ s₁ hta hty' hs₁)) fun ok s₂ _ hs₂ => ?_
        refine ExtAt.ite (fun _ => ?_) (fun _ => ?_)
        · exact betaPeelI_ext hExt ih hk body st args (i + 1) s₂ ht.2 hargs hs₂
        · have hf' : constsResolveFP fe₁ (Expr.instantiateRevRange (.lam ty body mb) args st i) = true :=
            constsResolveFP_instantiateRevRange
              (by simp only [constsResolveFP_lam, Bool.and_eq_true]; exact ht) hargs
          exact ExtAt.pure hs₂ (constsResolveFP_mkAppRange
            (by simp only [constsResolveFP_app, Bool.and_eq_true]; exact ⟨hf', ha⟩) hargs)
    | bvar _ => exact hNonLam _ ht
    | fvar _ _ => exact hNonLam _ ht
    | sort _ => exact hNonLam _ ht
    | const _ _ => exact hNonLam _ ht
    | app _ _ => exact hNonLam _ ht
    | forallE _ _ _ => exact hNonLam _ ht
    | letE _ _ _ _ => exact hNonLam _ ht
    | lit _ => exact hNonLam _ ht
    | proj _ _ _ => exact hNonLam _ ht
  · rw [dif_neg hi, dif_neg hi]
    exact hk _ s (constsResolveFP_instantiateRevRange ht hargs) hs
termination_by (args.size - i, 1)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; simp)

end

theorem whnfStuckI_ext (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F)
    {d : Nat} {k₁ k₂ : Expr md → (CheckCM md) (Expr md)}
    (hk : ∀ e s, constsResolveFP fe₁ e = true → StateClosed fe₁ s →
      k₁ e s = k₂ e s ∧ ∀ r s', k₁ e s = .ok (r, s') →
        constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s')
    {h e : Expr md} {s : CState md}
    (hh : constsResolveFP fe₁ h = true) (he : constsResolveFP fe₁ e = true)
    (hs : StateClosed fe₁ s) :
    whnfStuckI mode (coreKnotI mode fe₁ F) fe₁ d k₁ h e s =
      whnfStuckI mode (coreKnotI mode fe₂ F) fe₂ d k₂ h e s ∧
    (∀ r s', whnfStuckI mode (coreKnotI mode fe₁ F) fe₁ d k₁ h e s = .ok (r, s') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s') := by
  unfold whnfStuckI
  cases h with
  | const c us =>
    have hc : (fe₁.find? c).isSome = true := hh
    dsimp only
    rw [hExt.find?_eq_of_isSome hc]
    cases hf : fe₁.find? c with
    | none => exact ExtAt.pure hs he
    | some ci =>
      cases ci with
      | recInfo cv mI rP rules =>
        refine ExtAt.ite (fun _ => ?_) (fun _ => ExtAt.pure hs he)
        by_cases hmI : mI < (Expr.getAppArgsArr e).size
        · rw [dif_pos hmI, dif_pos hmI]
          have hargs := constsResolveFP_getAppArgsArr_mem he
          have hiota := iotaRecStepArrI_ext hExt ih (d := d) (us := us) hmI hf he hargs hs
          refine ExtAt.bind hiota fun o s₁ ho hs₁ => ?_
          cases o with
          | none => exact ExtAt.pure hs₁ he
          | reduced e'' =>
            refine ExtAt.ite (fun _ => hk e'' s₁ ho hs₁) (fun _ => ?_)
            refine ExtAt.bind (hk e'' s₁ ho hs₁) fun v' s₂ hv' hs₂ => ?_
            exact whnfAppI_ext hExt ih hk v' (Expr.getAppArgsArr e) (mI + 1) s₂ hv' hargs hs₂
          | raw e'' =>
            refine ExtAt.ite (fun _ => hk e'' s₁ ho hs₁) (fun _ => ?_)
            refine ExtAt.bind (hk e'' s₁ ho hs₁) fun v' s₂ hv' hs₂ => ?_
            exact whnfAppI_ext hExt ih hk v' (Expr.getAppArgsArr e) (mI + 1) s₂ hv' hargs hs₂
          | app rhs vals =>
            refine ExtAt.ite
              (fun _ => whnfAppI_ext hExt ih hk rhs vals 0 s₁ ho.1 ho.2 hs₁)
              (fun _ => ?_)
            refine ExtAt.bind (whnfAppI_ext hExt ih hk rhs vals 0 s₁ ho.1 ho.2 hs₁)
              fun v' s₂ hv' hs₂ => ?_
            exact whnfAppI_ext hExt ih hk v' (Expr.getAppArgsArr e) (mI + 1) s₂ hv' hargs hs₂
        · rw [dif_neg hmI, dif_neg hmI]
          exact ExtAt.pure hs he
      | _ => exact ExtAt.pure hs he
  | _ => exact ExtAt.pure hs he

theorem whnfCoreStepI_ext (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F)
    {cheap : Bool} {d : Nat} {k₁ k₂ : Expr md → (CheckCM md) (Expr md)}
    (hk : ∀ e s, constsResolveFP fe₁ e = true → StateClosed fe₁ s →
      k₁ e s = k₂ e s ∧ ∀ r s', k₁ e s = .ok (r, s') →
        constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s')
    {e : Expr md} {s : CState md}
    (he : constsResolveFP fe₁ e = true) (hs : StateClosed fe₁ s) :
    whnfCoreStepI mode (coreKnotI mode fe₁ F) fe₁ cheap d k₁ e s =
      whnfCoreStepI mode (coreKnotI mode fe₂ F) fe₂ cheap d k₂ e s ∧
    (∀ r s', whnfCoreStepI mode (coreKnotI mode fe₁ F) fe₁ cheap d k₁ e s = .ok (r, s') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s') := by
  unfold whnfCoreStepI
  cases e with
  | sort _ | fvar _ _ | forallE _ _ _ | lam _ _ _ | const _ _ | lit _ =>
    exact ExtAt.pure hs he
  | app f a =>
    have hh : constsResolveFP fe₁ (Expr.getAppFn (.app f a)) = true :=
      constsResolveFP_getAppFn he
    refine ExtAt.ite (fun _ => whnfStuckI_ext hExt ih hk hh he hs) (fun _ => ?_)
    have hargs := constsResolveFP_getAppArgsArr_mem he
    refine ExtAt.bind (ih.whnfCore cheap d (Expr.getAppFn (.app f a)) s hh hs) fun v s₁ hv hs₁ => ?_
    exact whnfAppI_ext hExt ih hk v (Expr.getAppArgsArr (.app f a)) 0 s₁ hv hargs hs₁
  | proj sn i pe =>
    dsimp only
    simp only [constsResolveFP_proj, Bool.and_eq_true] at he
    have hjp : ∀ c s₁, constsResolveFP fe₁ c = true → StateClosed fe₁ s₁ →
        ExtAt fe₁ (fun r => constsResolveFP fe₁ r = true) s₁
          (do
            match ← reduceProjCoreI mode (coreKnotI mode fe₁ F) fe₁ d sn i c with
            | some m' => k₁ m'
            | none => pure (Expr.proj sn i pe))
          (do
            match ← reduceProjCoreI mode (coreKnotI mode fe₂ F) fe₂ d sn i c with
            | some m' => k₂ m'
            | none => pure (Expr.proj sn i pe)) := by
      intro c s₁ hc hs₁
      have hrp := reduceProjCoreI_ext hExt ih (d := d) (i := i) he.1 hc hs₁
      refine ExtAt.bind ⟨hrp.1, fun o s' hr => let ⟨hs', ho⟩ := hrp.2 o s' hr; ⟨ho, hs'⟩⟩ ?_
      intro o s₂ ho hs₂
      cases o with
      | some m' => exact hk m' s₂ (ho m' rfl) hs₂
      | none =>
        exact ExtAt.pure hs₂ (by simp only [constsResolveFP_proj, Bool.and_eq_true]; exact he)
    exact ExtAt.ite
      (fun _ => ExtAt.bind (ih.whnfCore true d pe s he.2 hs) hjp)
      (fun _ => ExtAt.bind (ih.whnf d pe s he.2 hs) hjp)
  | letE _ _ _ _ => exact ExtAt.throw
  | bvar _ => exact ExtAt.throw

theorem whnfCoreLoopI_ext (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F)
    {cheap : Bool} {d : Nat} :
    ∀ (n : Nat) {e : Expr md} {s : CState md},
      constsResolveFP fe₁ e = true → StateClosed fe₁ s →
      whnfCoreLoopI mode (coreKnotI mode fe₁ F) fe₁ cheap d n e s =
        whnfCoreLoopI mode (coreKnotI mode fe₂ F) fe₂ cheap d n e s ∧
      (∀ r s', whnfCoreLoopI mode (coreKnotI mode fe₁ F) fe₁ cheap d n e s = .ok (r, s') →
        constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s')
  | 0, _, _, _, _ => ExtAt.throw
  | n + 1, e, s, he, hs => by
    unfold whnfCoreLoopI
    exact whnfCoreStepI_ext hExt ih
      (fun e' s' he' hs' => whnfCoreLoopI_ext hExt ih n he' hs') he hs

theorem whnfCoreBodyI_ext (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F)
    {cheap : Bool} {d : Nat} {e : Expr md} {s : CState md}
    (he : constsResolveFP fe₁ e = true) (hs : StateClosed fe₁ s) :
    whnfCoreBodyI mode (coreKnotI mode fe₁ F) fe₁ cheap d e s =
      whnfCoreBodyI mode (coreKnotI mode fe₂ F) fe₂ cheap d e s ∧
    (∀ r s', whnfCoreBodyI mode (coreKnotI mode fe₁ F) fe₁ cheap d e s = .ok (r, s') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s') :=
  whnfCoreLoopI_ext hExt ih whnfCoreLoopFuel he hs

/-! ## Section 6: `whnfStepI`, `whnfLoopI`, `whnfBodyI` -/

theorem whnfStepI_ext (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F)
    {d : Nat} {litDone : Bool} {k₁ k₂ : Expr md → (CheckCM md) (Expr md)}
    (hk : ∀ e s, constsResolveFP fe₁ e = true → StateClosed fe₁ s →
      k₁ e s = k₂ e s ∧ ∀ r s', k₁ e s = .ok (r, s') →
        constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s')
    {e : Expr md} {s : CState md}
    (he : constsResolveFP fe₁ e = true) (hs : StateClosed fe₁ s) :
    whnfStepI (coreKnotI mode fe₁ F) fe₁ d litDone k₁ e s =
      whnfStepI (coreKnotI mode fe₂ F) fe₂ d litDone k₂ e s ∧
    (∀ r s', whnfStepI (coreKnotI mode fe₁ F) fe₁ d litDone k₁ e s = .ok (r, s') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s') := by
  unfold whnfStepI
  refine ExtAt.bind (ih.whnfCore false d e s he hs) fun e₁ s₁ he₁ hs₁ => ?_
  have hrn := reduceNatI_ext hExt ih (d := d) he₁ hs₁
  refine ExtAt.bind ⟨hrn.1, fun o s' hr => let ⟨hs', ho⟩ := hrn.2 o s' hr; ⟨ho, hs'⟩⟩ ?_
  intro o s₂ ho hs₂
  cases o with
  | some e₂ =>
    have he₂ := ho e₂ rfl
    exact ExtAt.ite (fun _ => ExtAt.pure hs₂ he₂) (fun _ => hk e₂ s₂ he₂ hs₂)
  | none =>
    have hunf := unfoldDefinitionI_ext hExt he₁ hs₂
    refine ExtAt.bind ⟨hunf.1, fun o' s' hr => let ⟨hs', ho'⟩ := hunf.2 o' s' hr; ⟨ho', hs'⟩⟩ ?_
    intro o' s₃ ho' hs₃
    cases o' with
    | some e₂ => exact hk e₂ s₃ (ho' e₂ rfl) hs₃
    | none => exact ExtAt.pure hs₃ he₁

theorem whnfLoopI_ext (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F) {d : Nat} :
    ∀ (n : Nat) {e : Expr md} {s : CState md},
      constsResolveFP fe₁ e = true → StateClosed fe₁ s →
      whnfLoopI (coreKnotI mode fe₁ F) fe₁ d n e s =
        whnfLoopI (coreKnotI mode fe₂ F) fe₂ d n e s ∧
      (∀ r s', whnfLoopI (coreKnotI mode fe₁ F) fe₁ d n e s = .ok (r, s') →
        constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s')
  | 0, _, _, _, _ => ExtAt.throw
  | n + 1, e, s, he, hs => by
    unfold whnfLoopI
    exact whnfStepI_ext hExt ih
      (fun e' s' he' hs' => whnfLoopI_ext hExt ih n he' hs') he hs

theorem whnfBodyI_ext (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ F)
    {d : Nat} {e : Expr md} {s : CState md}
    (he : constsResolveFP fe₁ e = true) (hs : StateClosed fe₁ s) :
    whnfBodyI (coreKnotI mode fe₁ F) fe₁ d e s =
      whnfBodyI (coreKnotI mode fe₂ F) fe₂ d e s ∧
    (∀ r s', whnfBodyI (coreKnotI mode fe₁ F) fe₁ d e s = .ok (r, s') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s') :=
  whnfLoopI_ext hExt ih whnfLoopFuel he hs

end Stage1

end Ix.Kernel.Cached
