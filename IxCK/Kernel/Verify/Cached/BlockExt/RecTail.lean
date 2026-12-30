module

public import IxCK.Kernel.Verify.Cached.KnotExt.Defs
public import IxCK.Kernel.Cached.CheckerC
import all IxCK.Kernel.Verify.Cached.KnotExt.Defs
import IxCK.Kernel.Verify.Cached.BlockWFC
import IxCK.Kernel.Verify.Cached.WalkersC

public section

/-!
# Closed-extension invariance of the uniform block installer's tail (`BlockExt.RecTail`)

Proves closed-extension invariance (`ClosedExt fe₁ fe₂`) for the recursor,
stream-recursor, stored-rule, projection-table, and tail stages of the cached
uniform inductive installer (`Ix.Kernel.Cached.checkBlockTailC` and
`checkBlockS`), parameterized by `hKnot : ∀ {fe₁ fe₂}, ClosedExt fe₁ fe₂ →
KnotExtAt mode fe₁ fe₂ checkFuel`.
-/

namespace Ix.Kernel.Cached

open Ix.Kernel

section PrivateHelpers

/-! ## Private `CheckCM` combinators -/

private theorem cm_bind_ok {α β : Type} {x : CheckCM md α} {k : α → CheckCM md β}
    {s s' : CState md} {b : β} (h : (x >>= k) s = .ok (b, s')) :
    ∃ a s₁, x s = .ok (a, s₁) ∧ k a s₁ = .ok (b, s') := by
  simp only [bind, StateT.bind, Except.bind] at h
  cases hx : x s with
  | error e => rw [hx] at h; cases h
  | ok p => rw [hx] at h; exact ⟨p.1, p.2, rfl, h⟩

private theorem cm_bind_step {α β : Type} {x : CheckCM md α} {k : α → CheckCM md β}
    {s s₁ s' : CState md} {a : α} {b : β}
    (hx : x s = .ok (a, s₁)) (hk : k a s₁ = .ok (b, s')) :
    (x >>= k) s = .ok (b, s') := by
  simp only [bind, StateT.bind, Except.bind, hx, hk]

private theorem cm_pure_ok {α : Type} {a b : α} {s s' : CState md}
    (h : (pure a : CheckCM md α) s = .ok (b, s')) :
    a = b ∧ s = s' := by
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact h

private theorem cm_throw_ne_ok {α : Type} {e : CheckError md} {s s' : CState md} {a : α}
    (h : (throw e : CheckCM md α) s = .ok (a, s')) : False := by
  simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, Functor.map, Except.map] at h

private theorem cm_if_throw_ok {α : Type} {c : Prop} [Decidable c]
    {e : CheckError md} {k : Unit → CheckCM md α} {s s' : CState md} {a : α}
    (h : (if c then throw e >>= k else k ()) s = .ok (a, s')) :
    ¬c ∧ k () s = .ok (a, s') := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨_, _, ht, _⟩ := cm_bind_ok h
    exact False.elim (cm_throw_ne_ok ht)
  · simp only [hc, ↓reduceIte] at h
    exact ⟨hc, h⟩

private theorem cm_unless_throw_ok {α : Type} {c : Prop} [Decidable c]
    {e : CheckError md} {k : Unit → CheckCM md α} {s s' : CState md} {a : α}
    (h : (if c then k () else throw e >>= k) s = .ok (a, s')) :
    c ∧ k () s = .ok (a, s') := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h
    exact ⟨hc, h⟩
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨_, _, ht, _⟩ := cm_bind_ok h
    exact False.elim (cm_throw_ne_ok ht)

private theorem cm_unwrapOr_ok {α : Type} {o : Option α} {e : CheckError md}
    {a : α} {s s' : CState md}
    (h : unwrapOr (m := CheckCM md) o e s = .ok (a, s')) :
    o = some a ∧ s' = s := by
  cases o with
  | none =>
    unfold unwrapOr at h
    exact False.elim (cm_throw_ne_ok h)
  | some x =>
    unfold unwrapOr at h
    obtain ⟨rfl, rfl⟩ := cm_pure_ok h
    exact ⟨rfl, rfl⟩

private theorem cm_liftFueled_ok {α : Type} {what : String} {o : Option α}
    {a : α} {s s' : CState md}
    (h : liftFueled (m := CheckCM md) what o s = .ok (a, s')) :
    o = some a ∧ s' = s := by
  cases o with
  | none =>
    unfold liftFueled at h
    exact False.elim (cm_throw_ne_ok h)
  | some x =>
    unfold liftFueled at h
    obtain ⟨rfl, rfl⟩ := cm_pure_ok h
    exact ⟨rfl, rfl⟩

private theorem cm_forIn_list_ext {α β : Type}
    {P : CState md → Prop}
    {f₁ f₂ : α → β → CheckCM md (ForInStep β)} :
    ∀ {xs : List α} {b b' : β} {s s' : CState md},
      (∀ x ∈ xs, ∀ b₀ s₀, P s₀ →
        ∀ r s₁, f₁ x b₀ s₀ = .ok (r, s₁) →
          f₂ x b₀ s₀ = .ok (r, s₁) ∧ P s₁) →
      P s →
      forIn (m := CheckCM md) xs b f₁ s = .ok (b', s') →
      forIn (m := CheckCM md) xs b f₂ s = .ok (b', s') ∧ P s'
  | [], b, b', s, s', _, hs, hrun => by
    rw [List.forIn_nil] at hrun ⊢
    obtain ⟨rfl, rfl⟩ := cm_pure_ok hrun
    exact ⟨rfl, hs⟩
  | x :: xs, b, b', s, s', hf, hs, hrun => by
    rw [List.forIn_cons] at hrun ⊢
    obtain ⟨step, s₁, hstep, hrest⟩ := cm_bind_ok hrun
    obtain ⟨hstep₂, hs₁⟩ := hf x List.mem_cons_self b s hs step s₁ hstep
    cases step with
    | done d =>
      obtain ⟨rfl, rfl⟩ := cm_pure_ok hrest
      exact ⟨cm_bind_step hstep₂ rfl, hs₁⟩
    | yield y =>
      have ⟨hrest₂, hs'⟩ := cm_forIn_list_ext
        (fun z hz => hf z (List.mem_cons_of_mem x hz)) hs₁ hrest
      exact ⟨cm_bind_step hstep₂ hrest₂, hs'⟩

/-! ## Private `constsResolveFP` helpers -/

private theorem crfp_eq_constsResolveF {fe : FEnv md} :
    ∀ (e : Expr md), constsResolveFP fe e = e.constsResolveF fe
  | .bvar _ | .sort _ => rfl
  | .lit (.natVal _) => rfl
  | .lit (.strVal _) => rfl
  | .const _ _ => rfl
  | .fvar _ ty => crfp_eq_constsResolveF ty
  | .app f a => by
    simp only [constsResolveFP, Expr.constsResolveF,
      crfp_eq_constsResolveF f, crfp_eq_constsResolveF a]
  | .lam ty b _ => by
    simp only [constsResolveFP, Expr.constsResolveF,
      crfp_eq_constsResolveF ty, crfp_eq_constsResolveF b]
  | .forallE ty b _ => by
    simp only [constsResolveFP, Expr.constsResolveF,
      crfp_eq_constsResolveF ty, crfp_eq_constsResolveF b]
  | .letE ty v b _ => by
    simp only [constsResolveFP, Expr.constsResolveF,
      crfp_eq_constsResolveF ty, crfp_eq_constsResolveF v, crfp_eq_constsResolveF b]
  | .proj _ _ sub => by
    simp only [constsResolveFP, Expr.constsResolveF, crfp_eq_constsResolveF sub]

private theorem crfp_eq_constsResolveFC {fe : FEnv md} (e : Expr md) :
    constsResolveFP fe e = constsResolveFC fe e := by
  rw [constsResolveFC_spec, crfp_eq_constsResolveF]

private theorem crfp_default {fe : FEnv md} :
    constsResolveFP fe (default : Expr md) = true := rfl

private theorem crfp_fvarTypeD {fe : FEnv md} {e : Expr md}
    (he : constsResolveFP fe e = true) :
    constsResolveFP fe e.fvarTypeD = true := by
  cases e <;> first | exact he | rfl

private theorem crfp_getD {fe : FEnv md} {xs : List (Expr md)}
    (hxs : ∀ x ∈ xs, constsResolveFP fe x = true) (i : Nat) :
    constsResolveFP fe (xs.getD i default) = true := by
  simp only [List.getD]
  cases h : xs[i]? with
  | none => exact crfp_default
  | some x => exact hxs x (List.mem_of_getElem? h)

private theorem crfp_stripPis {fe : FEnv md} :
    ∀ {n : Nat} {e : Expr md} {bs : List (Expr md × BinderMeta)} {body : Expr md},
      e.stripPis n = some (bs, body) →
      constsResolveFP fe e = true →
      (∀ b ∈ bs, constsResolveFP fe b.1 = true) ∧ constsResolveFP fe body = true
  | 0, e, bs, body, h, he => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨(fun _ hm => nomatch hm), he⟩
  | n + 1, .forallE ty b m, bs, body, h, he => by
    simp only [constsResolveFP_forallE, Bool.and_eq_true] at he
    simp only [Expr.stripPis] at h
    cases hs : b.stripPis n with
    | none => rw [hs] at h; exact nomatch h
    | some p =>
      obtain ⟨bs', body'⟩ := p
      rw [hs] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hbs, hbody⟩ := crfp_stripPis hs he.2
      refine ⟨fun x hx => ?_, hbody⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact he.1
      · exact hbs x hx'
  | _ + 1, .bvar _, _, _, h, _ => nomatch h
  | _ + 1, .fvar _ _, _, _, h, _ => nomatch h
  | _ + 1, .sort _, _, _, h, _ => nomatch h
  | _ + 1, .const _ _, _, _, h, _ => nomatch h
  | _ + 1, .app _ _, _, _, h, _ => nomatch h
  | _ + 1, .lam _ _ _, _, _, h, _ => nomatch h
  | _ + 1, .letE _ _ _ _, _, _, h, _ => nomatch h
  | _ + 1, .lit _, _, _, h, _ => nomatch h
  | _ + 1, .proj _ _ _, _, _, h, _ => nomatch h

private theorem crfp_openPisAtFvars {fe : FEnv md} :
    ∀ {n : Nat} {e : Expr md} {i : Nat} {fvs : List (Expr md)} {body : Expr md},
      openPisAtFvars n e i = some (fvs, body) →
      constsResolveFP fe e = true →
      (∀ x ∈ fvs, constsResolveFP fe x = true) ∧ constsResolveFP fe body = true
  | 0, e, _, fvs, body, h, he => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨(fun _ hm => nomatch hm), he⟩
  | n + 1, .forallE dom b _, i, fvs, body, h, he => by
    simp only [constsResolveFP_forallE, Bool.and_eq_true] at he
    simp only [openPisAtFvars] at h
    cases ho : openPisAtFvars n (b.instantiate1 (.fvar i dom)) (i + 1) with
    | none => rw [ho] at h; exact nomatch h
    | some p =>
      obtain ⟨fvs', body'⟩ := p
      rw [ho] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hinst : constsResolveFP fe (b.instantiate1 (.fvar i dom)) = true :=
        constsResolveFP_instantiate1 (v := .fvar i dom) he.1 0 he.2
      obtain ⟨hfvs, hbody⟩ := crfp_openPisAtFvars ho hinst
      refine ⟨fun x hx => ?_, hbody⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact he.1
      · exact hfvs x hx'
  | _ + 1, .bvar _, _, _, _, h, _ => nomatch h
  | _ + 1, .fvar _ _, _, _, _, h, _ => nomatch h
  | _ + 1, .sort _, _, _, _, h, _ => nomatch h
  | _ + 1, .const _ _, _, _, _, h, _ => nomatch h
  | _ + 1, .app _ _, _, _, _, h, _ => nomatch h
  | _ + 1, .lam _ _ _, _, _, _, h, _ => nomatch h
  | _ + 1, .letE _ _ _ _, _, _, _, h, _ => nomatch h
  | _ + 1, .lit _, _, _, _, h, _ => nomatch h
  | _ + 1, .proj _ _ _, _, _, _, h, _ => nomatch h

private theorem crfp_targetPiDomsWith {fe : FEnv md} :
    ∀ {xs : List (Expr md)} {e : Expr md} {ds : List (Expr md)},
      targetPiDomsWith xs e = some ds →
      constsResolveFP fe e = true →
      (∀ x ∈ xs, constsResolveFP fe x = true) →
      ∀ d ∈ ds, constsResolveFP fe d = true
  | [], _, ds, h, _, _ => by
    simp only [targetPiDomsWith, Option.some.injEq] at h
    subst h; intro _ hm; exact nomatch hm
  | x :: xs, .forallE d b _, ds, h, he, hxs => by
    simp only [constsResolveFP_forallE, Bool.and_eq_true] at he
    simp only [targetPiDomsWith] at h
    cases ht : targetPiDomsWith xs (b.instantiate1 x) with
    | none => rw [ht] at h; exact nomatch h
    | some rest =>
      rw [ht] at h
      simp only [Functor.map, Option.map_some, Option.some.injEq] at h
      subst h
      have hinst := constsResolveFP_instantiate1 (hxs x List.mem_cons_self) 0 he.2
      have hrest := crfp_targetPiDomsWith ht hinst (fun y hy => hxs y (List.mem_cons_of_mem x hy))
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact he.1
      · exact hrest a ha'
  | _ :: _, .bvar _, _, h, _, _ => nomatch h
  | _ :: _, .fvar _ _, _, h, _, _ => nomatch h
  | _ :: _, .sort _, _, h, _, _ => nomatch h
  | _ :: _, .const _ _, _, h, _, _ => nomatch h
  | _ :: _, .app _ _, _, h, _, _ => nomatch h
  | _ :: _, .lam _ _ _, _, h, _, _ => nomatch h
  | _ :: _, .letE _ _ _ _, _, h, _, _ => nomatch h
  | _ :: _, .lit _, _, h, _, _ => nomatch h
  | _ :: _, .proj _ _ _, _, h, _, _ => nomatch h

private theorem crfp_lowerBVars {fe : FEnv md} (amount : Nat) :
    ∀ (c : Nat) (e : Expr md), constsResolveFP fe (e.lowerBVars amount c) = constsResolveFP fe e
  | c, .bvar i => by
    unfold Expr.lowerBVars
    split <;> rfl
  | _, .fvar _ _ | _, .sort _ | _, .const _ _ | _, .lit _ => rfl
  | c, .app f a => by
    simp only [Expr.lowerBVars, constsResolveFP_app,
      crfp_lowerBVars amount c f, crfp_lowerBVars amount c a]
  | c, .lam ty b _ => by
    simp only [Expr.lowerBVars, constsResolveFP_lam,
      crfp_lowerBVars amount c ty, crfp_lowerBVars amount (c + 1) b]
  | c, .forallE ty b _ => by
    simp only [Expr.lowerBVars, constsResolveFP_forallE,
      crfp_lowerBVars amount c ty, crfp_lowerBVars amount (c + 1) b]
  | c, .letE ty v b _ => by
    simp only [Expr.lowerBVars, constsResolveFP_letE,
      crfp_lowerBVars amount c ty, crfp_lowerBVars amount c v,
      crfp_lowerBVars amount (c + 1) b]
  | c, .proj _ _ sub => by
    simp only [Expr.lowerBVars, constsResolveFP_proj, crfp_lowerBVars amount c sub]

private theorem crfp_targetHoles {fe : FEnv md} {formerTys : List (Expr md)} {base : Nat}
    (hft : ∀ t ∈ formerTys, constsResolveFP fe t = true) :
    ∀ h ∈ targetHoles formerTys base, constsResolveFP fe h = true := by
  intro h hh
  unfold targetHoles at hh
  rcases List.mem_map.mp hh with ⟨t, _, rfl⟩
  exact crfp_getD hft t

private theorem crfp_targetAbs {fe : FEnv md} {names : List (Key md)} {lvls : List Level}
    {holes : List (Expr md)} (hholes : ∀ h ∈ holes, constsResolveFP fe h = true) :
    ∀ {e : Expr md}, constsResolveFP fe e = true →
      constsResolveFP fe (targetAbs names lvls holes e) = true
  | .bvar _, he | .fvar _ _, he | .sort _, he | .lit _, he => he
  | .const n us, he => by
    unfold targetAbs
    split
    · split
      · rename_i t _
        simp only [List.getD]
        cases hg : holes[t]? with
        | none => exact he
        | some h => exact hholes h (List.mem_of_getElem? hg)
      · exact he
    · exact he
  | .app a b, he => by
    simp only [constsResolveFP_app, Bool.and_eq_true] at he
    simp only [targetAbs, constsResolveFP_app, Bool.and_eq_true]
    exact ⟨crfp_targetAbs hholes he.1, crfp_targetAbs hholes he.2⟩
  | .lam ty b _, he => by
    simp only [constsResolveFP_lam, Bool.and_eq_true] at he
    simp only [targetAbs, constsResolveFP_lam, Bool.and_eq_true]
    exact ⟨crfp_targetAbs hholes he.1, crfp_targetAbs hholes he.2⟩
  | .forallE ty b _, he => by
    simp only [constsResolveFP_forallE, Bool.and_eq_true] at he
    simp only [targetAbs, constsResolveFP_forallE, Bool.and_eq_true]
    exact ⟨crfp_targetAbs hholes he.1, crfp_targetAbs hholes he.2⟩
  | .letE ty v b _, he => by
    simp only [constsResolveFP_letE, Bool.and_eq_true] at he
    simp only [targetAbs, constsResolveFP_letE, Bool.and_eq_true]
    exact ⟨⟨crfp_targetAbs hholes he.1.1, crfp_targetAbs hholes he.1.2⟩,
      crfp_targetAbs hholes he.2⟩
  | .proj s i sub, he => by
    simp only [constsResolveFP_proj, Bool.and_eq_true] at he
    simp only [targetAbs, constsResolveFP_proj, Bool.and_eq_true]
    exact ⟨he.1, crfp_targetAbs hholes he.2⟩

private theorem crfp_targetAbsMemo {fe : FEnv md} {names : List (Key md)} {lvls : List Level}
    {holes : List (Expr md)} (hholes : ∀ h ∈ holes, constsResolveFP fe h = true)
    {e : Expr md} (he : constsResolveFP fe e = true) :
    constsResolveFP fe (targetAbsMemo names lvls holes e) = true := by
  rw [targetAbsMemo_eq]
  exact crfp_targetAbs hholes he

private theorem crfp_replaceFVars {fe : FEnv md} {f : Nat → Option (Expr md)}
    (hf : ∀ i x, f i = some x → constsResolveFP fe x = true) :
    ∀ {e : Expr md}, constsResolveFP fe e = true →
      constsResolveFP fe (e.replaceFVars f) = true
  | .bvar _, he | .sort _, he | .const _ _, he | .lit _, he => he
  | .fvar i ty, he => by
    unfold Expr.replaceFVars
    cases hfi : f i with
    | none => exact he
    | some x => exact hf i x hfi
  | .app a b, he => by
    simp only [constsResolveFP_app, Bool.and_eq_true] at he
    simp only [Expr.replaceFVars, constsResolveFP_app, Bool.and_eq_true]
    exact ⟨crfp_replaceFVars hf he.1, crfp_replaceFVars hf he.2⟩
  | .lam ty b _, he => by
    simp only [constsResolveFP_lam, Bool.and_eq_true] at he
    simp only [Expr.replaceFVars, constsResolveFP_lam, Bool.and_eq_true]
    exact ⟨crfp_replaceFVars hf he.1, crfp_replaceFVars hf he.2⟩
  | .forallE ty b _, he => by
    simp only [constsResolveFP_forallE, Bool.and_eq_true] at he
    simp only [Expr.replaceFVars, constsResolveFP_forallE, Bool.and_eq_true]
    exact ⟨crfp_replaceFVars hf he.1, crfp_replaceFVars hf he.2⟩
  | .letE ty v b _, he => by
    simp only [constsResolveFP_letE, Bool.and_eq_true] at he
    simp only [Expr.replaceFVars, constsResolveFP_letE, Bool.and_eq_true]
    exact ⟨⟨crfp_replaceFVars hf he.1.1, crfp_replaceFVars hf he.1.2⟩,
      crfp_replaceFVars hf he.2⟩
  | .proj s i sub, he => by
    simp only [constsResolveFP_proj, Bool.and_eq_true] at he
    simp only [Expr.replaceFVars, constsResolveFP_proj, Bool.and_eq_true]
    exact ⟨he.1, crfp_replaceFVars hf he.2⟩

private theorem crfp_targetCanonParams {fe : FEnv md} {params : List (Expr md)}
    (hp : ∀ x ∈ params, constsResolveFP fe x = true)
    {e : Expr md} (he : constsResolveFP fe e = true) :
    constsResolveFP fe (targetCanonParams params e) = true := by
  unfold targetCanonParams
  rw [Expr.replaceFVarsMemo_eq]
  refine crfp_replaceFVars (fun i x hx => ?_) he
  split at hx
  · exact hp x (List.mem_of_getElem? hx)
  · exact nomatch hx

private theorem crfp_exprEqPW {fe : FEnv md} :
    ∀ {e₁ e₂ : Expr md}, e₁.hasFvar = false → exprEqPW e₁ e₂ = true →
      constsResolveFP fe e₁ = constsResolveFP fe e₂
  | .bvar _, .bvar _, _, _ => rfl
  | .sort _, .sort _, _, _ => rfl
  | .const n₁ _, .const n₂ _, _, heq => by
    simp only [exprEqPW, Bool.and_eq_true, beq_iff_eq] at heq
    simp [constsResolveFP, heq.1]
  | .lit l₁, .lit l₂, _, heq => by
    simp only [exprEqPW, beq_iff_eq] at heq
    rw [heq]
  | .app f₁ a₁, .app f₂ a₂, hfv, heq => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [exprEqPW, Bool.and_eq_true] at heq
    simp only [constsResolveFP_app,
      crfp_exprEqPW hfv.1 heq.1, crfp_exprEqPW hfv.2 heq.2]
  | .lam t₁ b₁ _, .lam t₂ b₂ _, hfv, heq => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [exprEqPW, Bool.and_eq_true] at heq
    simp only [constsResolveFP_lam,
      crfp_exprEqPW hfv.1 heq.1.2, crfp_exprEqPW hfv.2 heq.2]
  | .forallE t₁ b₁ _, .forallE t₂ b₂ _, hfv, heq => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [exprEqPW, Bool.and_eq_true] at heq
    simp only [constsResolveFP_forallE,
      crfp_exprEqPW hfv.1 heq.1.2, crfp_exprEqPW hfv.2 heq.2]
  | .letE t₁ v₁ b₁ _, .letE t₂ v₂ b₂ _, hfv, heq => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [exprEqPW, Bool.and_eq_true] at heq
    simp only [constsResolveFP_letE,
      crfp_exprEqPW hfv.1.1 heq.1.1, crfp_exprEqPW hfv.1.2 heq.1.2,
      crfp_exprEqPW hfv.2 heq.2]
  | .proj s₁ _ e₁, .proj s₂ _ e₂, hfv, heq => by
    simp only [Expr.hasFvar] at hfv
    simp only [exprEqPW, Bool.and_eq_true, beq_iff_eq] at heq
    simp only [constsResolveFP_proj, heq.1.1, crfp_exprEqPW hfv heq.2]
  | .fvar _ _, _, hfv, _ => by simp [Expr.hasFvar] at hfv
  | .bvar _, .fvar _ _, _, h | .bvar _, .sort _, _, h | .bvar _, .const _ _, _, h
  | .bvar _, .app _ _, _, h | .bvar _, .lam _ _ _, _, h | .bvar _, .forallE _ _ _, _, h
  | .bvar _, .letE _ _ _ _, _, h | .bvar _, .lit _, _, h | .bvar _, .proj _ _ _, _, h
  | .sort _, .bvar _, _, h | .sort _, .fvar _ _, _, h | .sort _, .const _ _, _, h
  | .sort _, .app _ _, _, h | .sort _, .lam _ _ _, _, h | .sort _, .forallE _ _ _, _, h
  | .sort _, .letE _ _ _ _, _, h | .sort _, .lit _, _, h | .sort _, .proj _ _ _, _, h
  | .const _ _, .bvar _, _, h | .const _ _, .fvar _ _, _, h | .const _ _, .sort _, _, h
  | .const _ _, .app _ _, _, h | .const _ _, .lam _ _ _, _, h | .const _ _, .forallE _ _ _, _, h
  | .const _ _, .letE _ _ _ _, _, h | .const _ _, .lit _, _, h | .const _ _, .proj _ _ _, _, h
  | .app _ _, .bvar _, _, h | .app _ _, .fvar _ _, _, h | .app _ _, .sort _, _, h
  | .app _ _, .const _ _, _, h | .app _ _, .lam _ _ _, _, h | .app _ _, .forallE _ _ _, _, h
  | .app _ _, .letE _ _ _ _, _, h | .app _ _, .lit _, _, h | .app _ _, .proj _ _ _, _, h
  | .lam _ _ _, .bvar _, _, h | .lam _ _ _, .fvar _ _, _, h | .lam _ _ _, .sort _, _, h
  | .lam _ _ _, .const _ _, _, h | .lam _ _ _, .app _ _, _, h | .lam _ _ _, .forallE _ _ _, _, h
  | .lam _ _ _, .letE _ _ _ _, _, h | .lam _ _ _, .lit _, _, h | .lam _ _ _, .proj _ _ _, _, h
  | .forallE _ _ _, .bvar _, _, h | .forallE _ _ _, .fvar _ _, _, h | .forallE _ _ _, .sort _, _, h
  | .forallE _ _ _, .const _ _, _, h | .forallE _ _ _, .app _ _, _, h | .forallE _ _ _, .lam _ _ _, _, h
  | .forallE _ _ _, .letE _ _ _ _, _, h | .forallE _ _ _, .lit _, _, h | .forallE _ _ _, .proj _ _ _, _, h
  | .letE _ _ _ _, .bvar _, _, h | .letE _ _ _ _, .fvar _ _, _, h | .letE _ _ _ _, .sort _, _, h
  | .letE _ _ _ _, .const _ _, _, h | .letE _ _ _ _, .app _ _, _, h | .letE _ _ _ _, .lam _ _ _, _, h
  | .letE _ _ _ _, .forallE _ _ _, _, h | .letE _ _ _ _, .lit _, _, h | .letE _ _ _ _, .proj _ _ _, _, h
  | .lit _, .bvar _, _, h | .lit _, .fvar _ _, _, h | .lit _, .sort _, _, h
  | .lit _, .const _ _, _, h | .lit _, .app _ _, _, h | .lit _, .lam _ _ _, _, h
  | .lit _, .forallE _ _ _, _, h | .lit _, .letE _ _ _ _, _, h | .lit _, .proj _ _ _, _, h
  | .proj _ _ _, .bvar _, _, h | .proj _ _ _, .fvar _ _, _, h | .proj _ _ _, .sort _, _, h
  | .proj _ _ _, .const _ _, _, h | .proj _ _ _, .app _ _, _, h | .proj _ _ _, .lam _ _ _, _, h
  | .proj _ _ _, .forallE _ _ _, _, h | .proj _ _ _, .letE _ _ _ _, _, h | .proj _ _ _, .lit _, _, h =>
    nomatch h

/-! ## Private `StateClosed` & `blockOpsC` helpers -/

private theorem stateClosed_mono {fe₁ fe₂ : FEnv md} {s : CState md}
    (hext : ∀ k ci, fe₁.find? k = some ci → fe₂.find? k = some ci)
    (hs : StateClosed fe₁ s) : StateClosed fe₂ s where
  constTyAt k r hr := constsResolveFP_mono hext (hs.constTyAt k r hr)
  constValAt k r hr := constsResolveFP_mono hext (hs.constValAt k r hr)
  ruleRhsAt k r hr := constsResolveFP_mono hext (hs.ruleRhsAt k r hr)
  ruleBodyAt k r hr := constsResolveFP_mono hext (hs.ruleBodyAt k r hr)
  whnfCoreC k r hr := constsResolveFP_mono hext (hs.whnfCoreC k r hr)
  whnfCoreCheapC k r hr := constsResolveFP_mono hext (hs.whnfCoreCheapC k r hr)
  whnfC k r hr := constsResolveFP_mono hext (hs.whnfC k r hr)
  inferC k r hr := constsResolveFP_mono hext (hs.inferC k r hr)
  inferIOC k r hr := constsResolveFP_mono hext (hs.inferIOC k r hr)
  annotC k r hr := constsResolveFP_mono hext (hs.annotC k r hr)
  instC k r hr := constsResolveFP_mono hext (hs.instC k r hr)

private theorem stateClosed_flushed (fe : FEnv md) (s : CState md) :
    StateClosed fe s.flushed where
  constTyAt _ _ h := by simp [CState.flushed] at h
  constValAt _ _ h := by simp [CState.flushed] at h
  ruleRhsAt _ _ h := by simp [CState.flushed] at h
  ruleBodyAt _ _ h := by simp [CState.flushed] at h
  whnfCoreC _ _ h := by simp [CState.flushed] at h
  whnfCoreCheapC _ _ h := by simp [CState.flushed] at h
  whnfC _ _ h := by simp [CState.flushed] at h
  inferC _ _ h := by simp [CState.flushed] at h
  inferIOC _ _ h := by simp [CState.flushed] at h
  annotC _ _ h := by simp [CState.flushed] at h
  instC _ _ h := by simp [CState.flushed] at h

private theorem list_all_congr {α : Type} {f g : α → Bool} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.all f = xs.all g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.all_cons, h x List.mem_cons_self,
      list_all_congr (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem blockOpsC_annotate_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (ih : KnotExtAt mode fe₁ fe₂ checkFuel) (env₁ env₂ : Env md)
    {d : Nat} {e r : Expr md} {s s' : CState md}
    (he : constsResolveFP fe₁ e = true) (hs : StateClosed fe₁ s)
    (hrun : (blockOpsC mode fe₁).annotate env₁ d e s = .ok (r, s')) :
    (blockOpsC mode fe₂).annotate env₂ d e s = .ok (r, s') ∧
    constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s' := by
  simp only [blockOpsC, opE] at hrun ⊢
  split at hrun
  · rename_i hsc
    simp only [hsc, ↓reduceIte]
    obtain ⟨heq, hcl⟩ := ih.annotate d e s he hs
    exact ⟨heq ▸ hrun, hcl r s' hrun⟩
  · exact False.elim (cm_throw_ne_ok hrun)

private theorem blockOpsC_infer_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (ih : KnotExtAt mode fe₁ fe₂ checkFuel) (env₁ env₂ : Env md)
    {d : Nat} {e r : Expr md} {s s' : CState md}
    (he : constsResolveFP fe₁ e = true) (hs : StateClosed fe₁ s)
    (hrun : (blockOpsC mode fe₁).inferType env₁ d e s = .ok (r, s')) :
    (blockOpsC mode fe₂).inferType env₂ d e s = .ok (r, s') ∧
    constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s' := by
  simp only [blockOpsC, opE] at hrun ⊢
  split at hrun
  · rename_i hsc
    simp only [hsc, ↓reduceIte]
    obtain ⟨heq, hcl⟩ := ih.infer d e s he hs
    exact ⟨heq ▸ hrun, hcl r s' hrun⟩
  · exact False.elim (cm_throw_ne_ok hrun)

private theorem blockOpsC_ensureSort_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (ih : KnotExtAt mode fe₁ fe₂ checkFuel) (env₁ env₂ : Env md)
    {d : Nat} {e : Expr md} {u : Level} {s s' : CState md}
    (he : constsResolveFP fe₁ e = true) (hs : StateClosed fe₁ s)
    (hrun : (blockOpsC mode fe₁).ensureSort env₁ d e s = .ok (u, s')) :
    (blockOpsC mode fe₂).ensureSort env₂ d e s = .ok (u, s') ∧
    StateClosed fe₁ s' := by
  simp only [blockOpsC, opS] at hrun ⊢
  split at hrun
  · rename_i hsc
    simp only [hsc, ↓reduceIte]
    obtain ⟨heq, hcl⟩ := ensureSortI_ext ih he hs
    exact ⟨heq ▸ hrun, hcl u s' hrun⟩
  · exact False.elim (cm_throw_ne_ok hrun)

private theorem blockOpsC_defeq_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (ih : KnotExtAt mode fe₁ fe₂ checkFuel) (env₁ env₂ : Env md)
    {d : Nat} {a b : Expr md} {res : Bool} {s s' : CState md}
    (ha : constsResolveFP fe₁ a = true) (hb : constsResolveFP fe₁ b = true)
    (hs : StateClosed fe₁ s)
    (hrun : (blockOpsC mode fe₁).isDefEq env₁ d a b s = .ok (res, s')) :
    (blockOpsC mode fe₂).isDefEq env₂ d a b s = .ok (res, s') ∧
    StateClosed fe₁ s' := by
  simp only [blockOpsC, opB] at hrun ⊢
  split at hrun
  · rename_i hsc
    simp only [hsc, ↓reduceIte]
    obtain ⟨heq, hcl⟩ := ih.defeq d a b s ha hb hs
    exact ⟨heq ▸ hrun, hcl res s' hrun⟩
  · exact False.elim (cm_throw_ne_ok hrun)

private theorem checkConstantValF_block_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ checkFuel)
    {cv cvA : ConstantVal md} {s s' : CState md}
    (hFresh₂ : fe₂.find? cv.name = none)
    (hty : constsResolveFP fe₁ cv.type = true)
    (hs : StateClosed fe₁ s)
    (hrun : checkConstantValF (blockOpsC mode fe₁) fe₁ cv s = .ok (cvA, s')) :
    checkConstantValF (blockOpsC mode fe₂) fe₂ cv s = .ok (cvA, s') ∧
    cvA.name = cv.name ∧ cvA.levelParams = cv.levelParams ∧
    constsResolveFP fe₁ cvA.type = true ∧ StateClosed fe₁ s' := by
  unfold checkConstantValF at hrun ⊢
  have ⟨_, hrun⟩ := cm_if_throw_ok hrun
  have ⟨h2, hrun⟩ := cm_if_throw_ok hrun
  have ⟨h3, hrun⟩ := cm_if_throw_ok hrun
  have ⟨h4, hrun⟩ := cm_unless_throw_ok hrun
  have ⟨h5, hrun⟩ := cm_unless_throw_ok hrun
  have ⟨h6, hrun⟩ := cm_if_throw_ok hrun
  obtain ⟨tyA, s₁, hann, hrun⟩ := cm_bind_ok hrun
  have ⟨h7, hrun⟩ := cm_unless_throw_ok hrun
  have ⟨_, hrun⟩ := cm_unless_throw_ok hrun
  obtain ⟨sty, s₂, hinf, hrun⟩ := cm_bind_ok hrun
  obtain ⟨u, s₃, hsort, hrun⟩ := cm_bind_ok hrun
  obtain ⟨rfl, rfl⟩ := cm_pure_ok hrun
  obtain ⟨hann₂, htyA, hs₁⟩ := blockOpsC_annotate_ext ih fe₁.env fe₂.env hty hs hann
  obtain ⟨hinf₂, hsty, hs₂⟩ := blockOpsC_infer_ext ih fe₁.env fe₂.env htyA hs₁ hinf
  obtain ⟨hsort₂, hs₃⟩ := blockOpsC_ensureSort_ext ih fe₁.env fe₂.env hsty hs₂ hsort
  have hres2 : tyA.constsResolveF fe₂ = true := by
    rw [← crfp_eq_constsResolveF]
    exact hExt.constsResolveFP_mono htyA
  refine ⟨?_, rfl, rfl, htyA, hs₃⟩
  simp only [hFresh₂, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    h2, h3, h4, h5, h6]
  exact cm_bind_step hann₂ (by
    simp only [h7, hres2, ↓reduceIte]
    exact cm_bind_step hinf₂ (cm_bind_step hsort₂ rfl))

private theorem checkConstantValF_info {ops : (CheckerOps md) (CheckCM md)} {fe : FEnv md}
    {cv cvA : ConstantVal md} {s s' : CState md}
    (hrun : checkConstantValF ops fe cv s = .ok (cvA, s')) :
    cvA.name = cv.name ∧ cvA.levelParams = cv.levelParams ∧
    cv.type.hasFvar = false ∧ constsResolveFP fe cvA.type = true := by
  unfold checkConstantValF at hrun
  have ⟨_, hrun⟩ := cm_if_throw_ok hrun
  have ⟨_, hrun⟩ := cm_if_throw_ok hrun
  have ⟨_, hrun⟩ := cm_if_throw_ok hrun
  have ⟨_, hrun⟩ := cm_unless_throw_ok hrun
  have ⟨_, hrun⟩ := cm_unless_throw_ok hrun
  have ⟨h6, hrun⟩ := cm_if_throw_ok hrun
  obtain ⟨tyA, _, _, hrun⟩ := cm_bind_ok hrun
  have ⟨_, hrun⟩ := cm_unless_throw_ok hrun
  have ⟨h8, hrun⟩ := cm_unless_throw_ok hrun
  obtain ⟨_, _, _, hrun⟩ := cm_bind_ok hrun
  obtain ⟨_, _, _, hrun⟩ := cm_bind_ok hrun
  obtain ⟨rfl, rfl⟩ := cm_pure_ok hrun
  exact ⟨rfl, rfl, Bool.eq_false_iff.mpr h6, by rw [crfp_eq_constsResolveF]; exact h8⟩

/-! ## Private `IdxB` / `FEnv.pushAll` / `ClosedExt` helpers -/

private abbrev IdxB (fe : FEnv md) : Prop :=
  ∀ (k : Key md) (c : Nat) (ci : ConstantInfo md),
    fe.mergedIdxGet? k = some (c, ci) → c < fe.visibleBelow

private theorem idxB_push {fe : FEnv md} (hb : IdxB fe) (ci : ConstantInfo md) :
    IdxB (fe.push ci) := by
  intro k c ci' hk
  rw [FEnv.mergedIdxGet?_push] at hk
  change c < fe.visibleBelow + 1
  split at hk
  · cases hk; omega
  · exact Nat.lt_succ_of_lt (hb k c ci' hk)

private theorem idxB_pushAll :
    ∀ (L : List (ConstantInfo md)) {fe : FEnv md}, IdxB fe → IdxB (FEnv.pushAll L fe)
  | [], _, hb => hb
  | ci :: rest, _, hb => idxB_pushAll rest (idxB_push hb ci)

private theorem find?_push_of_idxB {fe : FEnv md} (hb : IdxB fe) (ci : ConstantInfo md)
    (k : Key md) :
    (fe.push ci).find? k = if k = ci.name then some ci else fe.find? k := by
  rw [FEnv.push_find?_of_bounded hb ci k]
  by_cases h : k = ci.name
  · subst h; simp
  · have hne : (ci.name == k) = false := beq_false_of_ne (Ne.symm h)
    simp [h, hne]

private theorem find?_pushAll_eq_of_eq :
    ∀ (L : List (ConstantInfo md)) {fe₁ fe₂ : FEnv md},
      IdxB fe₁ → IdxB fe₂ → ∀ {k : Key md},
      fe₂.find? k = fe₁.find? k →
      (FEnv.pushAll L fe₂).find? k = (FEnv.pushAll L fe₁).find? k
  | [], _, _, _, _, _, heq => heq
  | ci :: rest, fe₁, fe₂, hb₁, hb₂, k, heq => by
    simp only [FEnv.pushAll]
    refine find?_pushAll_eq_of_eq rest (idxB_push hb₁ ci) (idxB_push hb₂ ci) ?_
    rw [find?_push_of_idxB hb₂ ci k, find?_push_of_idxB hb₁ ci k, heq]

private theorem find?_pushAll_of_not_mem :
    ∀ (L : List (ConstantInfo md)) {fe : FEnv md},
      IdxB fe → ∀ {k : Key md}, (∀ c ∈ L, c.name ≠ k) →
      (FEnv.pushAll L fe).find? k = fe.find? k
  | [], _, _, _, _ => rfl
  | c₀ :: rest, fe, hb, k, hne => by
    simp only [FEnv.pushAll]
    have h1 : (fe.push c₀).find? k = fe.find? k := by
      rw [find?_push_of_idxB hb c₀ k, if_neg (Ne.symm (hne c₀ List.mem_cons_self))]
    rw [find?_pushAll_of_not_mem rest (idxB_push hb c₀)
      (fun c hc => hne c (List.mem_cons_of_mem c₀ hc)), h1]

private theorem find?_pushAll_ext_clean {L : List (ConstantInfo md)} {fe : FEnv md}
    (hb : IdxB fe) (hfr : ∀ c ∈ L, fe.find? c.name = none) :
    ∀ k ci, fe.find? k = some ci → (FEnv.pushAll L fe).find? k = some ci := by
  intro k ci hf
  rw [find?_pushAll_of_not_mem L hb (fun c hc heq => by
    subst heq; rw [hfr c hc] at hf; exact nomatch hf)]
  exact hf

private theorem find?_pushAll_isSome_old :
    ∀ (L : List (ConstantInfo md)) {fe : FEnv md},
      IdxB fe → ∀ {k : Key md}, (fe.find? k).isSome = true →
      ((FEnv.pushAll L fe).find? k).isSome = true
  | [], _, _, _, h => h
  | c₀ :: rest, fe, hb, k, h => by
    simp only [FEnv.pushAll]
    refine find?_pushAll_isSome_old rest (idxB_push hb c₀) ?_
    rw [find?_push_of_idxB hb c₀ k]
    split
    · rfl
    · exact h

private theorem find?_none_of_pushAll_none {L : List (ConstantInfo md)} {fe : FEnv md}
    (hb : IdxB fe) {k : Key md} (h : (FEnv.pushAll L fe).find? k = none) :
    fe.find? k = none := by
  cases hf : fe.find? k with
  | none => rfl
  | some ci =>
    have hsome := find?_pushAll_isSome_old L hb (k := k) (by simp [hf])
    rw [h] at hsome; exact nomatch hsome

private theorem find?_pushAll_mem_isSome :
    ∀ (L : List (ConstantInfo md)) {fe : FEnv md},
      IdxB fe → ∀ {c : ConstantInfo md}, c ∈ L →
      ((FEnv.pushAll L fe).find? c.name).isSome = true
  | [], _, _, _, hc => nomatch hc
  | c₀ :: rest, fe, hb, c, hc => by
    simp only [FEnv.pushAll]
    rcases List.mem_cons.mp hc with rfl | hrest
    · refine find?_pushAll_isSome_old rest (idxB_push hb c) ?_
      rw [find?_push_of_idxB hb c c.name, if_pos rfl]; rfl
    · exact find?_pushAll_mem_isSome rest (idxB_push hb c₀) hrest

private theorem find?_pushAll_mem_or_old :
    ∀ (L : List (ConstantInfo md)) {fe : FEnv md},
      IdxB fe → ∀ {k : Key md} {ci : ConstantInfo md},
      (FEnv.pushAll L fe).find? k = some ci →
      (ci ∈ L ∧ ci.name = k) ∨ ((∀ c ∈ L, c.name ≠ k) ∧ fe.find? k = some ci)
  | [], _, _, _, _, hf => Or.inr ⟨(fun _ h => nomatch h), hf⟩
  | c₀ :: rest, fe, hb, k, ci, hf => by
    simp only [FEnv.pushAll] at hf
    rcases find?_pushAll_mem_or_old rest (idxB_push hb c₀) hf with ⟨hm, hn⟩ | ⟨hne, hf1⟩
    · exact Or.inl ⟨List.mem_cons_of_mem c₀ hm, hn⟩
    · rw [find?_push_of_idxB hb c₀ k] at hf1
      split at hf1
      · rename_i heq
        obtain rfl := Option.some.inj hf1
        exact Or.inl ⟨List.mem_cons_self, heq.symm⟩
      · rename_i hne0
        refine Or.inr ⟨fun c hc => ?_, hf1⟩
        rcases List.mem_cons.mp hc with rfl | hrest
        · exact Ne.symm hne0
        · exact hne c hrest

private theorem find?_pushAll_ext_both {L : List (ConstantInfo md)} {fe₁ fe₂ : FEnv md}
    (hb₁ : IdxB fe₁) (hb₂ : IdxB fe₂)
    (hext : ∀ k ci, fe₁.find? k = some ci → fe₂.find? k = some ci) :
    ∀ k ci, (FEnv.pushAll L fe₁).find? k = some ci →
      (FEnv.pushAll L fe₂).find? k = some ci := by
  induction L generalizing fe₁ fe₂ with
  | nil => exact hext
  | cons c₀ rest ih =>
    simp only [FEnv.pushAll]
    refine ih (idxB_push hb₁ c₀) (idxB_push hb₂ c₀) ?_
    intro k ci hf
    rw [find?_push_of_idxB hb₁ c₀ k] at hf
    rw [find?_push_of_idxB hb₂ c₀ k]
    split at hf
    · rename_i heq; rw [if_pos heq]; exact hf
    · rename_i hne; rw [if_neg hne]; exact hext k ci hf

private theorem reservedRecKey_false_ne {k : Key md} (h : reservedRecKey k = false) :
    k ≠ natName ∧ k ≠ natZeroName ∧ k ≠ natSuccName ∧
    k ≠ punitName ∧ k ≠ punitRecName ∧
    k ≠ stringName ∧ k ≠ stringOfListName ∧
    k ≠ listName ∧ k ≠ listNilName ∧ k ≠ listConsName ∧
    k ≠ charName ∧ k ≠ charOfNatName := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro heq; subst heq; simp [reservedRecKey, reservedBasisNames] at h)

private theorem closedExt_pushAll_bareRecs {L : List (ConstantInfo md)} {fe₁ fe₂ : FEnv md}
    (hExt : ClosedExt fe₁ fe₂) (hb₁ : IdxB fe₁) (hb₂ : IdxB fe₂)
    (hBare : ∀ c ∈ L, ∃ cv mI rP, c = .recInfo cv mI rP [] ∧
      constsResolveFP fe₁ cv.type = true ∧
      reservedRecKey cv.name = false ∧
      fe₂.find? cv.name = none ∧
      fe₂.find? (projTableName cv.name) = fe₁.find? (projTableName cv.name) ∧
      ∀ j, fe₂.find? (projFnName cv.name j) = fe₁.find? (projFnName cv.name j)) :
    ClosedExt (FEnv.pushAll L fe₁) (FEnv.pushAll L fe₂) := by
  have hFresh₂ : ∀ c ∈ L, fe₂.find? c.name = none := by
    intro c hc; obtain ⟨cv, mI, rP, rfl, _, _, hfr, _, _⟩ := hBare c hc; exact hfr
  have hFresh₁ : ∀ c ∈ L, fe₁.find? c.name = none := by
    intro c hc
    cases hf : fe₁.find? c.name with
    | none => rfl
    | some ci =>
      have h2 := hExt.ext c.name ci hf
      rw [hFresh₂ c hc] at h2; exact nomatch h2
  have hExt1 : ∀ k ci, fe₁.find? k = some ci → (FEnv.pushAll L fe₁).find? k = some ci :=
    find?_pushAll_ext_clean hb₁ hFresh₁
  have hNotRes : ∀ k, (∀ c ∈ L, c.name ≠ k) →
      (FEnv.pushAll L fe₁).find? k = fe₁.find? k ∧
      (FEnv.pushAll L fe₂).find? k = fe₂.find? k := fun k hne =>
    ⟨find?_pushAll_of_not_mem L hb₁ hne, find?_pushAll_of_not_mem L hb₂ hne⟩
  have hKeyEq : ∀ k,
      (k = natName ∨ k = natZeroName ∨ k = natSuccName ∨
       k = punitName ∨ k = punitRecName ∨
       k = stringName ∨ k = stringOfListName ∨
       k = listName ∨ k = listNilName ∨ k = listConsName ∨
       k = charName ∨ k = charOfNatName) →
      (FEnv.pushAll L fe₁).find? k = fe₁.find? k ∧
      (FEnv.pushAll L fe₂).find? k = fe₂.find? k := by
    intro k hk
    refine hNotRes k (fun c hc => ?_)
    obtain ⟨cv, mI, rP, rfl, _, hres, _, _, _⟩ := hBare c hc
    have hnes := reservedRecKey_false_ne hres
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hnes.1
    · exact hnes.2.1
    · exact hnes.2.2.1
    · exact hnes.2.2.2.1
    · exact hnes.2.2.2.2.1
    · exact hnes.2.2.2.2.2.1
    · exact hnes.2.2.2.2.2.2.1
    · exact hnes.2.2.2.2.2.2.2.1
    · exact hnes.2.2.2.2.2.2.2.2.1
    · exact hnes.2.2.2.2.2.2.2.2.2.1
    · exact hnes.2.2.2.2.2.2.2.2.2.2.1
    · exact hnes.2.2.2.2.2.2.2.2.2.2.2
  have hNat1 : natLitSupportedF (FEnv.pushAll L fe₁) = natLitSupportedF fe₁ := by
    unfold natLitSupportedF
    rw [(hKeyEq natName (Or.inl rfl)).1,
        (hKeyEq natZeroName (Or.inr (Or.inl rfl))).1,
        (hKeyEq natSuccName (Or.inr (Or.inr (Or.inl rfl)))).1]
  have hNat2 : natLitSupportedF (FEnv.pushAll L fe₂) = natLitSupportedF fe₂ := by
    unfold natLitSupportedF
    rw [(hKeyEq natName (Or.inl rfl)).2,
        (hKeyEq natZeroName (Or.inr (Or.inl rfl))).2,
        (hKeyEq natSuccName (Or.inr (Or.inr (Or.inl rfl)))).2]
  have hStr1 : strLitSupportedF (FEnv.pushAll L fe₁) = strLitSupportedF fe₁ := by
    unfold strLitSupportedF
    rw [hNat1,
        (hKeyEq stringName (by simp)).1, (hKeyEq stringOfListName (by simp)).1,
        (hKeyEq listName (by simp)).1, (hKeyEq listNilName (by simp)).1,
        (hKeyEq listConsName (by simp)).1, (hKeyEq charName (by simp)).1,
        (hKeyEq charOfNatName (by simp)).1]
  have hStr2 : strLitSupportedF (FEnv.pushAll L fe₂) = strLitSupportedF fe₂ := by
    unfold strLitSupportedF
    rw [hNat2,
        (hKeyEq stringName (by simp)).2, (hKeyEq stringOfListName (by simp)).2,
        (hKeyEq listName (by simp)).2, (hKeyEq listNilName (by simp)).2,
        (hKeyEq listConsName (by simp)).2, (hKeyEq charName (by simp)).2,
        (hKeyEq charOfNatName (by simp)).2]
  refine ⟨find?_pushAll_ext_both hb₁ hb₂ hExt.ext, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · -- EnvClosed.consts
    intro k ci hfk
    rcases find?_pushAll_mem_or_old L hb₁ hfk with ⟨hm, _⟩ | ⟨_, hfold⟩
    · obtain ⟨cv, mI, rP, rfl, hty, _, _, _, _⟩ := hBare ci hm
      exact ⟨constsResolveFP_mono hExt1 hty, fun _ hr => nomatch hr⟩
    · have hc := hExt.closed₁.consts k ci hfold
      cases ci with
      | axiomInfo cv => exact constsResolveFP_mono hExt1 hc
      | defnInfo cv val _ => exact ⟨constsResolveFP_mono hExt1 hc.1, constsResolveFP_mono hExt1 hc.2⟩
      | thmInfo cv _ => exact constsResolveFP_mono hExt1 hc
      | indInfo cv _ => exact constsResolveFP_mono hExt1 hc
      | ctorInfo cv _ _ => exact constsResolveFP_mono hExt1 hc
      | recInfo cv mI rP rules =>
        refine ⟨constsResolveFP_mono hExt1 hc.1, fun rl hrl => ?_⟩
        obtain ⟨hrhs, hctor, hnest⟩ := hc.2 rl hrl
        refine ⟨constsResolveFP_mono hExt1 hrhs, find?_pushAll_isSome_old L hb₁ hctor,
          fun lvls pins hfr p hp => constsResolveFP_mono hExt1 (hnest lvls pins hfr p hp)⟩
      | projInfo tbl =>
        exact ⟨find?_pushAll_isSome_old L hb₁ hc.1,
          fun i b hb' => constsResolveFP_mono hExt1 (hc.2 i b hb')⟩
  · -- EnvClosed.natOps
    intro op hop
    unfold natOpStoredF at hop
    cases hf : (FEnv.pushAll L fe₁).find? op.key with
    | none => rw [hf] at hop; exact nomatch hop
    | some ci =>
      rw [hf] at hop
      rcases find?_pushAll_mem_or_old L hb₁ hf with ⟨hm, _⟩ | ⟨_, hfold⟩
      · obtain ⟨_, _, _, rfl, _⟩ := hBare ci hm
        exact nomatch hop
      · have hop1 : natOpStoredF fe₁ op.key = true := by
          unfold natOpStoredF; rw [hfold]; exact hop
        obtain ⟨hnl, hbl⟩ := hExt.closed₁.natOps op hop1
        refine ⟨by rw [hNat1]; exact hnl, fun hbb => ?_⟩
        obtain ⟨hT, hF⟩ := hbl hbb
        exact ⟨find?_pushAll_isSome_old L hb₁ hT, find?_pushAll_isSome_old L hb₁ hF⟩
  · -- EnvClosed.etaSlots
    intro k cv mI rP rl hfk heta cvj cnP cnF T us cvT caps hfc hpi hfT
    rcases find?_pushAll_mem_or_old L hb₁ hfk with ⟨hm, _⟩ | ⟨_, hfold⟩
    · obtain ⟨_, _, _, heq, _⟩ := hBare _ hm
      cases heq
    · have hrc := hExt.closed₁.consts k _ hfold
      have hctorSome : (fe₁.find? rl.ctor).isSome = true := (hrc.2 rl List.mem_cons_self).2.1
      cases hfc1 : fe₁.find? rl.ctor with
      | none => rw [hfc1] at hctorSome; exact nomatch hctorSome
      | some ciC =>
        have hfc' := hExt1 rl.ctor ciC hfc1
        rw [hfc] at hfc'; cases hfc'
        have htyC : constsResolveFP fe₁ cvj.type = true := (hExt.closed₁.consts _ _ hfc1).type
        have hfnC := constsResolveFP_getAppFn (constsResolveFP_piResult htyC)
        rw [hpi] at hfnC
        cases hfT1 : fe₁.find? T with
        | none => simp only [constsResolveFP, hfT1] at hfnC; exact nomatch hfnC
        | some ciT =>
          have hfT' := hExt1 T ciT hfT1
          rw [hfT] at hfT'; cases hfT'
          rcases hExt.closed₁.etaSlots k cv mI rP rl hfold heta cvj cnP cnF T us cvT caps
              hfc1 hpi hfT1 with ht | hr
          · left
            unfold FEnv.towerSlotsAllF at ht ⊢
            rw [List.all_eq_true] at ht ⊢
            intro j hj
            have hsj := ht j hj
            unfold FEnv.findProj? at hsj ⊢
            cases hpt : fe₁.find? (projTableName T) with
            | none => rw [hpt] at hsj; exact nomatch hsj
            | some ciP => rw [hExt1 _ _ hpt]; rw [hpt] at hsj; exact hsj
          · right
            unfold FEnv.recSlotsAllF at hr ⊢
            rw [List.all_eq_true] at hr ⊢
            intro j hj
            have hsj := hr j hj
            cases hpf : fe₁.find? (projFnName T j) with
            | none => rw [hpf] at hsj; exact nomatch hsj
            | some ciP => rw [hExt1 _ _ hpf]; rw [hpf] at hsj; exact hsj
  · -- natLit
    rw [hNat1, hNat2, hExt.natLit]
  · -- strLit
    rw [hStr1, hStr2, hExt.strLit]
  · -- punitRec
    intro hp
    rw [(hKeyEq punitName (by simp)).1] at hp
    rw [(hKeyEq punitRecName (by simp)).1, (hKeyEq punitRecName (by simp)).2]
    exact hExt.punitRec hp
  · -- projTable
    intro T hT
    cases hTf : (FEnv.pushAll L fe₁).find? T with
    | none => rw [hTf] at hT; exact nomatch hT
    | some ci =>
      rcases find?_pushAll_mem_or_old L hb₁ hTf with ⟨hm, hnm⟩ | ⟨_, hfold⟩
      · obtain ⟨cv, mI, rP, rfl, _, _, _, hpt, _⟩ := hBare ci hm
        have hT' : T = cv.name := hnm.symm
        subst hT'
        exact find?_pushAll_eq_of_eq L hb₁ hb₂ hpt
      · exact find?_pushAll_eq_of_eq L hb₁ hb₂ (hExt.projTable T (by simp [hfold]))
  · -- projFn
    intro T j hT
    cases hTf : (FEnv.pushAll L fe₁).find? T with
    | none => rw [hTf] at hT; exact nomatch hT
    | some ci =>
      rcases find?_pushAll_mem_or_old L hb₁ hTf with ⟨hm, hnm⟩ | ⟨_, hfold⟩
      · obtain ⟨cv, mI, rP, rfl, _, _, _, _, hpf⟩ := hBare ci hm
        have hT' : T = cv.name := hnm.symm
        subst hT'
        exact find?_pushAll_eq_of_eq L hb₁ hb₂ (hpf j)
      · exact find?_pushAll_eq_of_eq L hb₁ hb₂ (hExt.projFn T j (by simp [hfold]))

/-! ## Private `constWFC` / `newConstsWFC` / `newNamesFreshC` helpers -/

private theorem exprWFC_mono {fe₁ fe₂ : FEnv md}
    (hext : ∀ k ci, fe₁.find? k = some ci → fe₂.find? k = some ci)
    {lps : List LevelParam} {k : Nat} {e : Expr md}
    (h : exprWFC fe₁ lps k e = true) : exprWFC fe₂ lps k e = true := by
  unfold exprWFC at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨⟨⟨h.1.1.1, h.1.1.2⟩, ?_⟩, h.2⟩
  rw [← crfp_eq_constsResolveFC] at h ⊢
  exact constsResolveFP_mono hext h.1.2

private theorem nestedFireWFC_mono {fe₁ fe₂ : FEnv md}
    (hext : ∀ k ci, fe₁.find? k = some ci → fe₂.find? k = some ci)
    {cv : ConstantVal md} {mI rP : Nat} {lvls : List Level} {pins : List (Expr md)}
    (h : nestedFireWFC fe₁ cv mI rP lvls pins = true) :
    nestedFireWFC fe₂ cv mI rP lvls pins = true := by
  unfold nestedFireWFC at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨⟨⟨h.1.1.1, h.1.1.2⟩, ?_⟩, h.2⟩
  rw [List.all_eq_true]
  intro p hp
  exact exprWFC_mono hext (List.all_eq_true.mp h.1.2 p hp)

private theorem constWFC_mono {fe₁ fe₂ : FEnv md}
    (hext : ∀ k ci, fe₁.find? k = some ci → fe₂.find? k = some ci)
    {c : ConstantInfo md} (h : constWFC fe₁ c = true) :
    constWFC fe₂ c = true := by
  unfold constWFC at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨exprWFC_mono hext h.1, ?_⟩
  cases c with
  | axiomInfo _ | thmInfo _ _ | ctorInfo _ _ _ => exact h.2
  | defnInfo _ _ _ => exact exprWFC_mono hext h.2
  | indInfo _ _ => exact h.2
  | recInfo cv mI rP rules =>
    rw [List.all_eq_true] at h ⊢
    intro r hr
    have hr' := h.2 r hr
    simp only [Bool.and_eq_true] at hr' ⊢
    refine ⟨exprWFC_mono hext hr'.1, ?_⟩
    cases hf : r.fire with
    | nested lvls pins =>
      rw [hf] at hr'
      exact nestedFireWFC_mono hext hr'.2
    | _ => exact rfl
  | projInfo tbl =>
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨h.2.1, ?_⟩
    rw [Array.all_eq_true_iff_forall_mem] at h ⊢
    intro b hb
    exact exprWFC_mono hext (h.2.2 b hb)

private theorem newConstsWFC_pushAll_mono {L : List (ConstantInfo md)} {fe₁ fe₂ : FEnv md}
    (hext : ∀ k ci, (FEnv.pushAll L fe₁).find? k = some ci →
      (FEnv.pushAll L fe₂).find? k = some ci)
    (h : newConstsWFC fe₁ (FEnv.pushAll L fe₁) = true) :
    newConstsWFC fe₂ (FEnv.pushAll L fe₂) = true := by
  unfold newConstsWFC at h ⊢
  rw [newConstsC_pushAll] at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro c hc
  exact constWFC_mono hext (h c hc)

private theorem newNamesFreshC_pushAll_ext {L : List (ConstantInfo md)} {fe₁ fe₂ : FEnv md}
    (hFresh₂ : ∀ c ∈ L, fe₂.find? c.name = none)
    (h : newNamesFreshC fe₁ (FEnv.pushAll L fe₁) = true) :
    newNamesFreshC fe₂ (FEnv.pushAll L fe₂) = true := by
  unfold newNamesFreshC at h ⊢
  rw [newConstsC_pushAll] at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  rw [List.all_eq_true]
  intro n hn
  rcases List.mem_map.mp hn with ⟨c, hc, rfl⟩
  simp [hFresh₂ c (List.mem_reverse.mp hc)]

/-! ## Private `checkBlockIdxSortsF` invariance -/

private theorem checkStructFieldSortsIF_prop_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (ih : KnotExtAt mode fe₁ fe₂ checkFuel) (s : Level) (nP : Nat)
    (fvs idxArgs : List (Expr md)) (hfvs : ∀ fv ∈ fvs, constsResolveFP fe₁ fv = true) :
    ∀ (k : Nat) {res : List Level} {st st' : CState md},
      StateClosed fe₁ st →
      checkStructFieldSortsIF (blockOpsC mode fe₁) fe₁ true false s nP fvs idxArgs k st =
        .ok (res, st') →
      checkStructFieldSortsIF (blockOpsC mode fe₂) fe₂ true false s nP fvs idxArgs k st =
        .ok (res, st') ∧ StateClosed fe₁ st'
  | 0, res, st, st', hst, hrun => by
    unfold checkStructFieldSortsIF at hrun ⊢
    obtain ⟨rfl, rfl⟩ := cm_pure_ok hrun
    exact ⟨rfl, hst⟩
  | j + 1, res, st, st', hst, hrun => by
    unfold checkStructFieldSortsIF at hrun ⊢
    obtain ⟨fv, st₁, hfv, h1⟩ := cm_bind_ok hrun
    obtain ⟨hfvEq, rfl⟩ := cm_unwrapOr_ok hfv
    obtain ⟨ty, st₂, hinf, h2⟩ := cm_bind_ok h1
    obtain ⟨u, st₃, hsort, h3⟩ := cm_bind_ok h2
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h3 ⊢
    obtain ⟨rest, st₄, hrest, h4⟩ := cm_bind_ok h3
    obtain ⟨rfl, rfl⟩ := cm_pure_ok h4
    have hfvCl : constsResolveFP fe₁ fv.fvarTypeD = true :=
      crfp_fvarTypeD (hfvs fv (List.mem_of_getElem? hfvEq))
    obtain ⟨hinf₂, htyCl, hst₂⟩ := blockOpsC_infer_ext ih fe₁.env fe₂.env hfvCl hst hinf
    obtain ⟨hsort₂, hst₃⟩ := blockOpsC_ensureSort_ext ih fe₁.env fe₂.env htyCl hst₂ hsort
    obtain ⟨hrest₂, hst₄⟩ := checkStructFieldSortsIF_prop_ext ih s nP fvs idxArgs hfvs j hst₃ hrest
    exact ⟨cm_bind_step hfv (cm_bind_step hinf₂ (cm_bind_step hsort₂
      (cm_bind_step hrest₂ rfl))), hst₄⟩

private theorem checkBlockIdxSortsF_tail_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (ih : KnotExtAt mode fe₁ fe₂ checkFuel) (p : BlockShape md) :
    ∀ {xs : List (MemberShape md × ConstantVal md)} {res : List (List Level)}
      {st st' : CState md},
      (∀ x ∈ xs, constsResolveFP fe₁ x.2.type = true) →
      StateClosed fe₁ st →
      checkBlockIdxSortsF (blockOpsC mode fe₁) fe₁ p xs st = .ok (res, st') →
      checkBlockIdxSortsF (blockOpsC mode fe₂) fe₂ p xs st = .ok (res, st') ∧
        StateClosed fe₁ st'
  | [], res, st, st', _, hst, hrun => by
    unfold checkBlockIdxSortsF at hrun ⊢
    obtain ⟨rfl, rfl⟩ := cm_pure_ok hrun
    exact ⟨rfl, hst⟩
  | (ms, cvTa) :: rest, res, st, st', hxs, hst, hrun => by
    unfold checkBlockIdxSortsF at hrun ⊢
    obtain ⟨tq, st₁, htq, h1⟩ := cm_bind_ok hrun
    obtain ⟨htqEq, rfl⟩ := cm_unwrapOr_ok htq
    obtain ⟨isorts, st₂, his, h2⟩ := cm_bind_ok h1
    obtain ⟨rrest, st₃, hrrest, h3⟩ := cm_bind_ok h2
    obtain ⟨rfl, rfl⟩ := cm_pure_ok h3
    have htyCl := hxs (ms, cvTa) List.mem_cons_self
    have hfvsAll := (crfp_openPisAtFvars htqEq htyCl).1
    have hfvsDrop : ∀ fv ∈ tq.1.drop p.nP, constsResolveFP fe₁ fv = true :=
      fun fv hfv => hfvsAll fv (List.mem_of_mem_drop hfv)
    obtain ⟨his₂, hst₂⟩ :=
      checkStructFieldSortsIF_prop_ext ih p.resSort p.nP (tq.1.drop p.nP) [] hfvsDrop ms.nIdx hst his
    obtain ⟨hrrest₂, hst₃⟩ := checkBlockIdxSortsF_tail_ext ih p
      (fun x hx => hxs x (List.mem_cons_of_mem _ hx)) hst₂ hrrest
    exact ⟨cm_bind_step htq (cm_bind_step his₂ (cm_bind_step hrrest₂ rfl)), hst₃⟩

end PrivateHelpers


/-! ## Section 2: `genRecCheck_ext` -/

section GenRecExt

private theorem targetLevelsEquiv_state :
    ∀ {us vs : List Level} {b : Bool} {s s' : CState md},
      targetLevelsEquiv (m := CheckCM md) us vs s = .ok (b, s') → s' = s
  | [], [], _, _, _, h => by
    unfold targetLevelsEquiv at h
    exact (cm_pure_ok h).2.symm
  | u :: us, v :: vs, _, s, s', h => by
    unfold targetLevelsEquiv at h
    obtain ⟨b₁, s₁, hl, h1⟩ := cm_bind_ok h
    obtain ⟨_, rfl⟩ := cm_liftFueled_ok hl
    cases b₁ with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      exact (cm_pure_ok h1).2.symm
    | true =>
      simp only [↓reduceIte] at h1
      exact targetLevelsEquiv_state h1
  | [], _ :: _, _, _, _, h => by
    unfold targetLevelsEquiv at h
    exact (cm_pure_ok h).2.symm
  | _ :: _, [], _, _, _, h => by
    unfold targetLevelsEquiv at h
    exact (cm_pure_ok h).2.symm

private theorem targetParamsDefEq_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (ih : KnotExtAt mode fe₁ fe₂ checkFuel) (p : BlockShape md)
    (formerTys : List (Expr md)) (dep : Nat)
    (hft : ∀ t ∈ formerTys, constsResolveFP fe₁ t = true) :
    ∀ {xs ys : List (Expr md)} {res : Bool} {s s' : CState md},
      (∀ x ∈ xs, constsResolveFP fe₁ x = true) →
      (∀ y ∈ ys, constsResolveFP fe₁ y = true) →
      StateClosed fe₁ s →
      targetParamsDefEq (blockOpsC mode fe₁) fe₁.env p formerTys dep xs ys s = .ok (res, s') →
      targetParamsDefEq (blockOpsC mode fe₂) fe₂.env p formerTys dep xs ys s = .ok (res, s') ∧
        StateClosed fe₁ s'
  | [], [], _, _, _, _, _, hs, hrun => by
    unfold targetParamsDefEq at hrun ⊢
    obtain ⟨rfl, rfl⟩ := cm_pure_ok hrun
    exact ⟨rfl, hs⟩
  | x :: xs, y :: ys, res, s, s', hxs, hys, hs, hrun => by
    unfold targetParamsDefEq at hrun ⊢
    dsimp only at hrun ⊢
    obtain ⟨b₁, s₁, hdeq, h1⟩ := cm_bind_ok hrun
    have hholes := crfp_targetHoles (base := dep) hft
    have hax := crfp_targetAbsMemo (names := p.memberNames) (lvls := p.lps.map .param)
      hholes (hxs x List.mem_cons_self)
    have hay := crfp_targetAbsMemo (names := p.memberNames) (lvls := p.lps.map .param)
      hholes (hys y List.mem_cons_self)
    obtain ⟨hdeq₂, hs₁⟩ := blockOpsC_defeq_ext ih fe₁.env fe₂.env hax hay hs hdeq
    cases b₁ with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      obtain ⟨rfl, rfl⟩ := cm_pure_ok h1
      exact ⟨cm_bind_step hdeq₂ (by simp only [Bool.false_eq_true, ↓reduceIte]; rfl), hs₁⟩
    | true =>
      simp only [↓reduceIte] at h1 ⊢
      obtain ⟨hrest₂, hs'⟩ := targetParamsDefEq_ext ih p formerTys dep hft
        (fun a ha => hxs a (List.mem_cons_of_mem x ha))
        (fun a ha => hys a (List.mem_cons_of_mem y ha)) hs₁ h1
      exact ⟨cm_bind_step hdeq₂ (by simp only [↓reduceIte]; exact hrest₂), hs'⟩
  | [], _ :: _, _, _, _, _, _, hs, hrun => by
    unfold targetParamsDefEq at hrun ⊢
    obtain ⟨rfl, rfl⟩ := cm_pure_ok hrun
    exact ⟨rfl, hs⟩
  | _ :: _, [], _, _, _, _, _, hs, hrun => by
    unfold targetParamsDefEq at hrun ⊢
    obtain ⟨rfl, rfl⟩ := cm_pure_ok hrun
    exact ⟨rfl, hs⟩

private theorem targetClassMatch_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (ih : KnotExtAt mode fe₁ fe₂ checkFuel) (p : BlockShape md)
    (formerTys pfvs : List (Expr md)) (lvls₁ : List Level) (ds₁ : List (Expr md))
    (lvls₂ : List Level) (ds₂ : List (Expr md)) {res : Bool} {s s' : CState md}
    (hft : ∀ t ∈ formerTys, constsResolveFP fe₁ t = true)
    (hpfvs : ∀ x ∈ pfvs, constsResolveFP fe₁ x = true)
    (hds₁ : ∀ d ∈ ds₁, constsResolveFP fe₁ d = true)
    (hds₂ : ∀ d ∈ ds₂, constsResolveFP fe₁ d = true)
    (hs : StateClosed fe₁ s)
    (hrun : targetClassMatch (blockOpsC mode fe₁) fe₁.env p formerTys pfvs lvls₁ ds₁ lvls₂ ds₂ s =
      .ok (res, s')) :
    targetClassMatch (blockOpsC mode fe₂) fe₂.env p formerTys pfvs lvls₁ ds₁ lvls₂ ds₂ s =
      .ok (res, s') ∧ StateClosed fe₁ s' := by
  unfold targetClassMatch at hrun ⊢
  obtain ⟨b₁, s₁, hlv, h1⟩ := cm_bind_ok hrun
  have hs1 : s₁ = s := targetLevelsEquiv_state hlv
  subst hs1
  cases b₁ with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    obtain ⟨rfl, rfl⟩ := cm_pure_ok h1
    exact ⟨cm_bind_step hlv (by simp only [Bool.false_eq_true, ↓reduceIte]; rfl), hs⟩
  | true =>
    simp only [↓reduceIte] at h1 ⊢
    have hcanon : ∀ d ∈ ds₂.map (targetCanonParams pfvs), constsResolveFP fe₁ d = true := by
      intro d hd
      rcases List.mem_map.mp hd with ⟨x, hx, rfl⟩
      exact crfp_targetCanonParams hpfvs (hds₂ x hx)
    obtain ⟨hpd₂, hs'⟩ := targetParamsDefEq_ext ih p formerTys pfvs.length hft hds₁ hcanon hs h1
    exact ⟨cm_bind_step hlv (by simp only [↓reduceIte]; exact hpd₂), hs'⟩

private theorem targetMajorNfs_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (ih : KnotExtAt mode fe₁ fe₂ checkFuel) (p : BlockShape md)
    (formerTys pfvs : List (Expr md)) (lvls : List Level) (ds : List (Expr md))
    (ctors : List (ConstantVal md × Nat))
    (hft : ∀ t ∈ formerTys, constsResolveFP fe₁ t = true)
    (hpfvs : ∀ x ∈ pfvs, constsResolveFP fe₁ x = true)
    (hds : ∀ d ∈ ds, constsResolveFP fe₁ d = true) :
    ∀ {tbl res : List (NestCtorNf md)} {s s' : CState md},
      (∀ e ∈ tbl, constsResolveFP fe₁ e.ty = true ∧ ∀ d ∈ e.ds, constsResolveFP fe₁ d = true) →
      StateClosed fe₁ s →
      targetMajorNfs (blockOpsC mode fe₁) fe₁.env p formerTys pfvs lvls ds ctors tbl s =
        .ok (res, s') →
      targetMajorNfs (blockOpsC mode fe₂) fe₂.env p formerTys pfvs lvls ds ctors tbl s =
        .ok (res, s') ∧ StateClosed fe₁ s' ∧
        ∀ e ∈ res, e ∈ tbl
  | [], res, s, s', _, hs, hrun => by
    unfold targetMajorNfs at hrun ⊢
    obtain ⟨rfl, rfl⟩ := cm_pure_ok hrun
    exact ⟨rfl, hs, fun _ h => nomatch h⟩
  | e :: es, res, s, s', htbl, hs, hrun => by
    unfold targetMajorNfs at hrun ⊢
    dsimp only at hrun ⊢
    have he := htbl e List.mem_cons_self
    by_cases hc : (ctors.any fun x => x.1.name == e.ctor) = true
    · simp only [hc, ↓reduceIte] at hrun ⊢
      obtain ⟨hit, s₁, hhit, h1⟩ := cm_bind_ok hrun
      obtain ⟨rest, s₂, hrest, h2⟩ := cm_bind_ok h1
      obtain ⟨rfl, rfl⟩ := cm_pure_ok h2
      obtain ⟨hhit₂, hs₁⟩ := targetClassMatch_ext ih p formerTys pfvs lvls ds e.lvls e.ds
        hft hpfvs hds he.2 hs hhit
      obtain ⟨hrest₂, hs₂, hsub⟩ := targetMajorNfs_ext ih p formerTys pfvs lvls ds ctors hft hpfvs hds
        (fun x hx => htbl x (List.mem_cons_of_mem e hx)) hs₁ hrest
      refine ⟨cm_bind_step hhit₂ (cm_bind_step hrest₂ rfl), hs₂, ?_⟩
      intro x hx
      cases hit with
      | false => exact List.mem_cons_of_mem e (hsub x hx)
      | true =>
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem e (hsub x hx')
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hrun ⊢
      obtain ⟨hit, s₁, hhit, h1⟩ := cm_bind_ok hrun
      obtain ⟨rfl, rfl⟩ := cm_pure_ok hhit
      obtain ⟨rest, s₂, hrest, h2⟩ := cm_bind_ok h1
      obtain ⟨rfl, rfl⟩ := cm_pure_ok h2
      obtain ⟨hrest₂, hs₂, hsub⟩ := targetMajorNfs_ext ih p formerTys pfvs lvls ds ctors hft hpfvs hds
        (fun x hx => htbl x (List.mem_cons_of_mem e hx)) hs hrest
      refine ⟨cm_bind_step rfl (cm_bind_step hrest₂ rfl), hs₂, ?_⟩
      intro x hx
      exact List.mem_cons_of_mem e (hsub x hx)

private theorem classesNfs_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (ih : KnotExtAt mode fe₁ fe₂ checkFuel) (p : BlockShape md)
    (formerTys : List (Expr md)) (tbl : List (NestCtorNf md))
    (hft : ∀ t ∈ formerTys, constsResolveFP fe₁ t = true)
    (htbl : ∀ e ∈ tbl, constsResolveFP fe₁ e.ty = true ∧ ∀ d ∈ e.ds, constsResolveFP fe₁ d = true) :
    ∀ {Ms Ms' : List (TargetMajor md)} {s s' : CState md},
      (∀ M ∈ Ms, (fe₁.find? M.ind).isSome = true ∧
        (∀ x ∈ M.pfvs, constsResolveFP fe₁ x = true) ∧
        (∀ d ∈ M.ds, constsResolveFP fe₁ d = true) ∧
        (∀ c ∈ M.ctors, (fe₁.find? c.1.name).isSome = true)) →
      StateClosed fe₁ s →
      classesNfs (blockOpsC mode fe₁) fe₁.env p formerTys tbl Ms s = .ok (Ms', s') →
      classesNfs (blockOpsC mode fe₂) fe₂.env p formerTys tbl Ms s = .ok (Ms', s') ∧
        StateClosed fe₁ s' ∧
        (∀ M ∈ Ms', (fe₁.find? M.ind).isSome = true ∧
          (∀ x ∈ M.pfvs, constsResolveFP fe₁ x = true) ∧
          (∀ d ∈ M.ds, constsResolveFP fe₁ d = true) ∧
          (∀ c ∈ M.ctors, (fe₁.find? c.1.name).isSome = true) ∧
          (∀ e ∈ M.nfs, constsResolveFP fe₁ e.ty = true ∧ ∀ d ∈ e.ds, constsResolveFP fe₁ d = true))
  | [], Ms', s, s', _, hs, hrun => by
    unfold classesNfs at hrun ⊢
    obtain ⟨rfl, rfl⟩ := cm_pure_ok hrun
    exact ⟨rfl, hs, fun _ h => nomatch h⟩
  | M :: Ms, Ms', s, s', hMs, hs, hrun => by
    unfold classesNfs at hrun ⊢
    obtain ⟨es, s₁, hes, h1⟩ := cm_bind_ok hrun
    obtain ⟨rest, s₂, hrest, h2⟩ := cm_bind_ok h1
    obtain ⟨rfl, rfl⟩ := cm_pure_ok h2
    have hM := hMs M List.mem_cons_self
    obtain ⟨hes₂, hs₁, hsub⟩ := targetMajorNfs_ext ih p formerTys M.pfvs M.lvls M.ds M.ctors
      hft hM.2.1 hM.2.2.1 htbl hs hes
    obtain ⟨hrest₂, hs₂, hMs'⟩ := classesNfs_ext ih p formerTys tbl hft htbl
      (fun X hX => hMs X (List.mem_cons_of_mem M hX)) hs₁ hrest
    refine ⟨cm_bind_step hes₂ (cm_bind_step hrest₂ rfl), hs₂, ?_⟩
    intro X hX
    rcases List.mem_cons.mp hX with rfl | hX'
    · exact ⟨hM.1, hM.2.1, hM.2.2.1, hM.2.2.2, fun e he => htbl e (hsub e he)⟩
    · exact hMs' X hX'

private theorem targetK53_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (ih : KnotExtAt mode fe₁ fe₂ checkFuel) (p : BlockShape md)
    (formerTys : List (Expr md)) (Mc : TargetMajor md)
    (tele : List (Expr md × BinderMeta)) (majDom f : Expr md)
    {res : Bool} {s s' : CState md}
    (hft : ∀ t ∈ formerTys, constsResolveFP fe₁ t = true)
    (hMcPfvs : ∀ x ∈ Mc.pfvs, constsResolveFP fe₁ x = true)
    (hMcDs : ∀ d ∈ Mc.ds, constsResolveFP fe₁ d = true)
    (hf : constsResolveFP fe₁ f = true)
    (hs : StateClosed fe₁ s)
    (hrun : targetK53 (blockOpsC mode fe₁) fe₁.env p formerTys Mc tele majDom f s = .ok (res, s')) :
    targetK53 (blockOpsC mode fe₂) fe₂.env p formerTys Mc tele majDom f s = .ok (res, s') ∧
      StateClosed fe₁ s' := by
  unfold targetK53 at hrun ⊢
  cases hsp : f.stripPis tele.length with
  | none =>
    rw [hsp] at hrun
    obtain ⟨rfl, rfl⟩ := cm_pure_ok hrun
    exact ⟨rfl, hs⟩
  | some q =>
    obtain ⟨teleW, leafW⟩ := q
    rw [hsp] at hrun
    dsimp only at hrun ⊢
    split at hrun
    · rename_i hne
      rw [if_pos hne]
      obtain ⟨rfl, rfl⟩ := cm_pure_ok hrun
      exact ⟨rfl, hs⟩
    · rename_i hne
      rw [if_neg hne]
      cases hfn1 : leafW.getAppFn with
      | const I' us' =>
        rw [hfn1] at hrun
        cases hfn2 : majDom.getAppFn with
        | const I us =>
          rw [hfn2] at hrun
          dsimp only at hrun ⊢
          split at hrun
          · rename_i hcond
            rw [if_pos hcond]
            have hleaf := (crfp_stripPis hsp hf).2
            have hargs : ∀ d ∈ leafW.getAppArgs.take Mc.nPc, constsResolveFP fe₁ d = true :=
              fun d hd => constsResolveFP_getAppArgs hleaf d (List.mem_of_mem_take hd)
            exact targetClassMatch_ext ih p formerTys Mc.pfvs Mc.lvls Mc.ds us'
              (leafW.getAppArgs.take Mc.nPc) hft hMcPfvs hMcDs hargs hs hrun
          · rename_i hcond
            rw [if_neg hcond]
            obtain ⟨rfl, rfl⟩ := cm_pure_ok hrun
            exact ⟨rfl, hs⟩
        | _ =>
          rw [hfn2] at hrun
          obtain ⟨rfl, rfl⟩ := cm_pure_ok hrun
          exact ⟨rfl, hs⟩
      | _ =>
        rw [hfn1] at hrun
        obtain ⟨rfl, rfl⟩ := cm_pure_ok hrun
        exact ⟨rfl, hs⟩

private theorem classFieldsAgree_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (ih : KnotExtAt mode fe₁ fe₂ checkFuel) (p : BlockShape md)
    (formerTys : List (Expr md)) (Ms : List (TargetMajor md)) (fvs : List (Expr md))
    (C : Key md) (E : List (NestCtorNf md))
    (hft : ∀ t ∈ formerTys, constsResolveFP fe₁ t = true)
    (hMs : ∀ M ∈ Ms, (∀ x ∈ M.pfvs, constsResolveFP fe₁ x = true) ∧
      (∀ d ∈ M.ds, constsResolveFP fe₁ d = true))
    (hfvs : ∀ x ∈ fvs, constsResolveFP fe₁ x = true)
    (hE : ∀ e ∈ E, constsResolveFP fe₁ e.ty = true) :
    ∀ (i : Nat) (ks : List ClassField) {u : Unit} {s s' : CState md},
      StateClosed fe₁ s →
      classFieldsAgree (blockOpsC mode fe₁) fe₁.env p formerTys Ms fvs C E i ks s = .ok (u, s') →
      classFieldsAgree (blockOpsC mode fe₂) fe₂.env p formerTys Ms fvs C E i ks s = .ok (u, s') ∧
        StateClosed fe₁ s'
  | _, [], _, s, s', hs, hrun => by
    unfold classFieldsAgree at hrun ⊢
    obtain ⟨rfl, rfl⟩ := cm_pure_ok hrun
    exact ⟨rfl, hs⟩
  | i, .ordinary :: ks, u, s, s', hs, hrun => by
    unfold classFieldsAgree at hrun ⊢
    exact classFieldsAgree_ext ih p formerTys Ms fvs C E hft hMs hfvs hE (i + 1) ks hs hrun
  | i, .recursive t tele :: ks, u, s, s', hs, hrun => by
    unfold classFieldsAgree at hrun ⊢
    dsimp only at hrun ⊢
    have ⟨hleaf, h1⟩ := cm_unless_throw_ok hrun
    simp only [hleaf, ↓reduceIte]
    obtain ⟨_, s₁, hloop, h2⟩ := cm_bind_ok h1
    have hMc : (∀ x ∈ (Ms.getD t default).pfvs, constsResolveFP fe₁ x = true) ∧
        (∀ d ∈ (Ms.getD t default).ds, constsResolveFP fe₁ d = true) := by
      simp only [List.getD]
      cases hg : Ms[t]? with
      | none => exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
      | some M => exact hMs M (List.mem_of_getElem? hg)
    have hstep : ∀ e ∈ E, ∀ (b₀ : Unit) (s₀ : CState md), StateClosed fe₁ s₀ →
        ∀ r s₁',
          (do
            let ws ← unwrapOr (targetPiDomsWith fvs e.ty)
              (CheckError.internal "generated recursor: table entry telescope")
            unless ← targetK53 (blockOpsC mode fe₁) fe₁.env p formerTys (Ms.getD t default)
                (fvs.getD i default).fvarTypeD.piBinders.1 (fvs.getD i default).fvarTypeD.piBinders.2
                (ws.getD i default) do
              throw (CheckError.invalid msg!"generated recursor: K.53' node agreement failed on field {i} of {C}")
            pure (ForInStep.yield b₀)) s₀ = .ok (r, s₁') →
          (do
            let ws ← unwrapOr (targetPiDomsWith fvs e.ty)
              (CheckError.internal "generated recursor: table entry telescope")
            unless ← targetK53 (blockOpsC mode fe₂) fe₂.env p formerTys (Ms.getD t default)
                (fvs.getD i default).fvarTypeD.piBinders.1 (fvs.getD i default).fvarTypeD.piBinders.2
                (ws.getD i default) do
              throw (CheckError.invalid msg!"generated recursor: K.53' node agreement failed on field {i} of {C}")
            pure (ForInStep.yield b₀)) s₀ = .ok (r, s₁') ∧ StateClosed fe₁ s₁' := by
      intro e he b₀ s₀ hs₀ r s₁' hb
      obtain ⟨ws, sa, hws, hb1⟩ := cm_bind_ok hb
      obtain ⟨hwsEq, rfl⟩ := cm_unwrapOr_ok hws
      obtain ⟨ok53, sb, hk53, hb2⟩ := cm_bind_ok hb1
      have hwsCl : ∀ d ∈ ws, constsResolveFP fe₁ d = true :=
        crfp_targetPiDomsWith hwsEq (hE e he) hfvs
      obtain ⟨hk53₂, hsb⟩ := targetK53_ext ih p formerTys (Ms.getD t default)
        (fvs.getD i default).fvarTypeD.piBinders.1 (fvs.getD i default).fvarTypeD.piBinders.2
        (ws.getD i default) hft hMc.1 hMc.2 (crfp_getD hwsCl i) hs₀ hk53
      cases ok53 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hb2
        obtain ⟨_, _, hth, _⟩ := cm_bind_ok hb2
        exact False.elim (cm_throw_ne_ok hth)
      | true =>
        simp only [↓reduceIte] at hb2 ⊢
        obtain ⟨rfl, rfl⟩ := cm_pure_ok hb2
        exact ⟨cm_bind_step hws (cm_bind_step hk53₂ (by simp only [↓reduceIte]; rfl)), hsb⟩
    obtain ⟨hloop₂, hs₁⟩ := cm_forIn_list_ext hstep hs hloop
    obtain ⟨hrest₂, hs'⟩ := classFieldsAgree_ext ih p formerTys Ms fvs C E hft hMs hfvs hE (i + 1) ks hs₁ h2
    exact ⟨cm_bind_step hloop₂ hrest₂, hs'⟩

private theorem classMinorSlot_state {rd : ClassRead md} {c : Nat} {C : Key md}
    {r : Nat × List (Nat × Nat)} {s s' : CState md}
    (h : classMinorSlot (m := CheckCM md) rd c C s = .ok (r, s')) : s' = s := by
  unfold classMinorSlot at h
  have hmatch : ∀ (xs : List (Nat × List (Nat × Nat))) (e : CheckError md),
      (match xs with
       | [x] => (pure x : CheckCM md _)
       | _ => throw e) s = .ok (r, s') → s' = s := by
    intro xs e hxs
    cases xs with
    | nil => exact False.elim (cm_throw_ne_ok hxs)
    | cons x rest =>
      cases rest with
      | nil => exact (cm_pure_ok hxs).2.symm
      | cons _ _ => exact False.elim (cm_throw_ne_ok hxs)
  exact hmatch _ _ h

private theorem classFieldsOf_state {p : BlockShape md} {params : List (Expr md)}
    {auxList : List (AuxClassEntry md)} {C : Key md} {ihs : List (Nat × Nat)} :
    ∀ {i : Nat} {fvs : List (Expr md)} {ks : List ClassField} {s s' : CState md},
      classFieldsOf (m := CheckCM md) p params auxList C ihs i fvs s = .ok (ks, s') → s' = s
  | _, [], _, _, _, h => by
    unfold classFieldsOf at h
    exact (cm_pure_ok h).2.symm
  | i, fv :: fvs, _, s, s', h => by
    unfold classFieldsOf at h
    dsimp only at h
    by_cases hocc : (!fv.fvarTypeD.nestOccMemo p.memberNames 0 0) = true
    · simp only [hocc, ↓reduceIte] at h
      by_cases hhit : (!(ihs.filter (·.1 == i)).isEmpty) = true
      · simp only [hhit, ↓reduceIte] at h
        obtain ⟨_, _, hth, _⟩ := cm_bind_ok h
        exact False.elim (cm_throw_ne_ok hth)
      · simp only [hhit, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, s₁, hk, h1⟩ := cm_bind_ok h
        obtain ⟨rfl, rfl⟩ := cm_pure_ok hk
        obtain ⟨rest, s₂, hrest, h2⟩ := cm_bind_ok h1
        obtain ⟨_, rfl⟩ := cm_pure_ok h2
        exact classFieldsOf_state hrest
    · simp only [hocc, Bool.false_eq_true, ↓reduceIte] at h
      cases hfn : fv.fvarTypeD.piBinders.2.getAppFn with
      | const I us =>
        rw [hfn] at h
        dsimp only at h
        obtain ⟨t, sa, ht, h1⟩ := cm_bind_ok h
        obtain ⟨_, rfl⟩ := cm_unwrapOr_ok ht
        have ⟨_, h2⟩ := cm_unless_throw_ok h1
        obtain ⟨_, s₁, hk, h3⟩ := cm_bind_ok h2
        obtain ⟨rfl, rfl⟩ := cm_pure_ok hk
        obtain ⟨rest, s₂, hrest, h4⟩ := cm_bind_ok h3
        obtain ⟨_, rfl⟩ := cm_pure_ok h4
        exact classFieldsOf_state hrest
      | _ =>
        rw [hfn] at h
        dsimp only at h
        obtain ⟨_, _, hth, _⟩ := cm_bind_ok h
        exact False.elim (cm_throw_ne_ok hth)

private theorem classCtorOf_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (ih : KnotExtAt mode fe₁ fe₂ checkFuel) (p : BlockShape md)
    (params : List (Expr md)) (auxList : List (AuxClassEntry md))
    (formerTys : List (Expr md)) (rd : ClassRead md) (Ms : List (TargetMajor md))
    (c : Nat) (cA : ConstantVal md × Nat) {res : ClassCtor md} {s s' : CState md}
    (hft : ∀ t ∈ formerTys, constsResolveFP fe₁ t = true)
    (hMs : ∀ M ∈ Ms, (∀ x ∈ M.pfvs, constsResolveFP fe₁ x = true) ∧
      (∀ d ∈ M.ds, constsResolveFP fe₁ d = true) ∧
      (∀ e ∈ M.nfs, constsResolveFP fe₁ e.ty = true))
    (hs : StateClosed fe₁ s)
    (hrun : classCtorOf (blockOpsC mode fe₁) fe₁.env p params auxList formerTys rd Ms c cA s =
      .ok (res, s')) :
    classCtorOf (blockOpsC mode fe₂) fe₂.env p params auxList formerTys rd Ms c cA s =
      .ok (res, s') ∧ StateClosed fe₁ s' := by
  unfold classCtorOf at hrun ⊢
  obtain ⟨⟨slot, ihs⟩, s₁, hslot, h1⟩ := cm_bind_ok hrun
  have hs1 := classMinorSlot_state hslot; subst hs1
  obtain ⟨e0, s₂, he0, h2⟩ := cm_bind_ok h1
  obtain ⟨he0Eq, rfl⟩ := cm_unwrapOr_ok he0
  obtain ⟨⟨fvs, body⟩, s₃, hfvs, h3⟩ := cm_bind_ok h2
  obtain ⟨hfvsEq, rfl⟩ := cm_unwrapOr_ok hfvs
  obtain ⟨kinds, s₄, hkinds, h4⟩ := cm_bind_ok h3
  have hs4 := classFieldsOf_state hkinds; subst hs4
  have ⟨hnRec, h5⟩ := cm_unless_throw_ok h4
  obtain ⟨_, s₅, hagree, h6⟩ := cm_bind_ok h5
  obtain ⟨tyD, s₆, htyD, h7⟩ := cm_bind_ok h6
  obtain ⟨htyDEq, rfl⟩ := cm_unwrapOr_ok htyD
  obtain ⟨rfl, rfl⟩ := cm_pure_ok h7
  have hMNfs : ∀ e ∈ (Ms.getD c default).nfs, constsResolveFP fe₁ e.ty = true := by
    simp only [List.getD]
    cases hg : Ms[c]? with
    | none => intro _ h; exact nomatch h
    | some M => exact (hMs M (List.mem_of_getElem? hg)).2.2
  have hECl : ∀ e ∈ (Ms.getD c default).nfs.filter (·.ctor == cA.1.name),
      constsResolveFP fe₁ e.ty = true :=
    fun e he => hMNfs e (List.mem_filter.mp he).1
  have he0Mem : e0 ∈ (Ms.getD c default).nfs.filter (·.ctor == cA.1.name) :=
    List.mem_of_head? he0Eq
  have hfvsCl : ∀ x ∈ fvs, constsResolveFP fe₁ x = true :=
    (crfp_openPisAtFvars hfvsEq (hECl e0 he0Mem)).1
  obtain ⟨hagree₂, hs₅⟩ := classFieldsAgree_ext ih p formerTys Ms fvs cA.1.name
    ((Ms.getD c default).nfs.filter (·.ctor == cA.1.name)) hft
    (fun M hM => ⟨(hMs M hM).1, (hMs M hM).2.1⟩) hfvsCl hECl 0 kinds hs hagree
  refine ⟨cm_bind_step hslot (cm_bind_step he0 (cm_bind_step hfvs (cm_bind_step hkinds ?_))), hs₅⟩
  simp only [hnRec, ↓reduceIte]
  exact cm_bind_step hagree₂ (cm_bind_step htyD rfl)

private theorem classCtorsOf_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (ih : KnotExtAt mode fe₁ fe₂ checkFuel) (p : BlockShape md)
    (params : List (Expr md)) (auxList : List (AuxClassEntry md))
    (formerTys : List (Expr md)) (rd : ClassRead md) (Ms : List (TargetMajor md))
    (c : Nat)
    (hft : ∀ t ∈ formerTys, constsResolveFP fe₁ t = true)
    (hMs : ∀ M ∈ Ms, (∀ x ∈ M.pfvs, constsResolveFP fe₁ x = true) ∧
      (∀ d ∈ M.ds, constsResolveFP fe₁ d = true) ∧
      (∀ e ∈ M.nfs, constsResolveFP fe₁ e.ty = true)) :
    ∀ {cs : List (ConstantVal md × Nat)} {res : List (ClassCtor md)} {s s' : CState md},
      StateClosed fe₁ s →
      classCtorsOf (blockOpsC mode fe₁) fe₁.env p params auxList formerTys rd Ms c cs s =
        .ok (res, s') →
      classCtorsOf (blockOpsC mode fe₂) fe₂.env p params auxList formerTys rd Ms c cs s =
        .ok (res, s') ∧ StateClosed fe₁ s'
  | [], res, s, s', hs, hrun => by
    unfold classCtorsOf at hrun ⊢
    obtain ⟨rfl, rfl⟩ := cm_pure_ok hrun
    exact ⟨rfl, hs⟩
  | cA :: cs, res, s, s', hs, hrun => by
    unfold classCtorsOf at hrun ⊢
    obtain ⟨x, s₁, hx, h1⟩ := cm_bind_ok hrun
    obtain ⟨xs, s₂, hxs, h2⟩ := cm_bind_ok h1
    obtain ⟨rfl, rfl⟩ := cm_pure_ok h2
    obtain ⟨hx₂, hs₁⟩ := classCtorOf_ext ih p params auxList formerTys rd Ms c cA hft hMs hs hx
    obtain ⟨hxs₂, hs₂⟩ := classCtorsOf_ext ih p params auxList formerTys rd Ms c hft hMs hs₁ hxs
    exact ⟨cm_bind_step hx₂ (cm_bind_step hxs₂ rfl), hs₂⟩

private theorem classesCtors_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (ih : KnotExtAt mode fe₁ fe₂ checkFuel) (p : BlockShape md)
    (params : List (Expr md)) (auxList : List (AuxClassEntry md))
    (formerTys : List (Expr md)) (rd : ClassRead md) (MsAll : List (TargetMajor md))
    (hft : ∀ t ∈ formerTys, constsResolveFP fe₁ t = true)
    (hMsAll : ∀ M ∈ MsAll, (∀ x ∈ M.pfvs, constsResolveFP fe₁ x = true) ∧
      (∀ d ∈ M.ds, constsResolveFP fe₁ d = true) ∧
      (∀ e ∈ M.nfs, constsResolveFP fe₁ e.ty = true)) :
    ∀ (c : Nat) {Ms : List (TargetMajor md)} {res : List (List (ClassCtor md))} {s s' : CState md},
      StateClosed fe₁ s →
      classesCtors (blockOpsC mode fe₁) fe₁.env p params auxList formerTys rd MsAll c Ms s =
        .ok (res, s') →
      classesCtors (blockOpsC mode fe₂) fe₂.env p params auxList formerTys rd MsAll c Ms s =
        .ok (res, s') ∧ StateClosed fe₁ s'
  | _, [], res, s, s', hs, hrun => by
    unfold classesCtors at hrun ⊢
    obtain ⟨rfl, rfl⟩ := cm_pure_ok hrun
    exact ⟨rfl, hs⟩
  | c, M :: rest, res, s, s', hs, hrun => by
    unfold classesCtors at hrun ⊢
    obtain ⟨xs, s₁, hxs, h1⟩ := cm_bind_ok hrun
    obtain ⟨xss, s₂, hxss, h2⟩ := cm_bind_ok h1
    obtain ⟨rfl, rfl⟩ := cm_pure_ok h2
    obtain ⟨hxs₂, hs₁⟩ := classCtorsOf_ext ih p params auxList formerTys rd MsAll c hft hMsAll hs hxs
    obtain ⟨hxss₂, hs₂⟩ := classesCtors_ext ih p params auxList formerTys rd MsAll hft hMsAll
      (c + 1) hs₁ hxss
    exact ⟨cm_bind_step hxs₂ (cm_bind_step hxss₂ rfl), hs₂⟩

private theorem classFormerTy_ext {fe₁ fe₂ : FEnv md}
    (hExt : ClosedExt fe₁ fe₂) (cvTas : List (ConstantVal md)) {M : TargetMajor md}
    (hM : (fe₁.find? M.ind).isSome = true) (s : CState md) :
    classFormerTy (m := CheckCM md) fe₂ cvTas M s =
      classFormerTy (m := CheckCM md) fe₁ cvTas M s := by
  unfold classFormerTy
  cases M.member with
  | some t => rfl
  | none =>
    dsimp only
    rw [hExt.find?_eq_of_isSome hM]

private theorem classFormerTy_state {fe : FEnv md} {cvTas : List (ConstantVal md)}
    {M : TargetMajor md} {r : Expr md} {s s' : CState md}
    (h : classFormerTy (m := CheckCM md) fe cvTas M s = .ok (r, s')) : s' = s := by
  unfold classFormerTy at h
  cases hm : M.member with
  | some _ => rw [hm] at h; exact (cm_pure_ok h).2.symm
  | none =>
    rw [hm] at h
    cases hf : fe.find? M.ind with
    | none => rw [hf] at h; exact False.elim (cm_throw_ne_ok h)
    | some ci =>
      rw [hf] at h
      cases ci with
      | indInfo _ _ => exact (cm_pure_ok h).2.symm
      | _ => exact False.elim (cm_throw_ne_ok h)

private theorem list_mapM_classFormerTy_ext {fe₁ fe₂ : FEnv md}
    (hExt : ClosedExt fe₁ fe₂) (cvTas : List (ConstantVal md)) :
    ∀ {Ms : List (TargetMajor md)} {res : List (Expr md)} {s s' : CState md},
      (∀ M ∈ Ms, (fe₁.find? M.ind).isSome = true) →
      Ms.mapM (m := CheckCM md) (classFormerTy fe₁ cvTas) s = .ok (res, s') →
      Ms.mapM (m := CheckCM md) (classFormerTy fe₂ cvTas) s = .ok (res, s') ∧ s' = s
  | [], res, s, s', _, hrun => by
    simp only [List.mapM, List.mapM.loop] at hrun ⊢
    obtain ⟨rfl, rfl⟩ := cm_pure_ok hrun
    exact ⟨rfl, rfl⟩
  | M :: Ms, res, s, s', hMs, hrun => by
    rw [List.mapM_cons] at hrun ⊢
    obtain ⟨r, s₁, hr, h1⟩ := cm_bind_ok hrun
    have hs1 : s₁ = s := classFormerTy_state hr
    subst hs1
    obtain ⟨rs, s₂, hrs, h2⟩ := cm_bind_ok h1
    obtain ⟨rfl, rfl⟩ := cm_pure_ok h2
    have hr₂ : classFormerTy (m := CheckCM md) fe₂ cvTas M s₁ = .ok (r, s₁) := by
      rw [classFormerTy_ext hExt cvTas (hMs M List.mem_cons_self)]; exact hr
    obtain ⟨hrs₂, rfl⟩ := list_mapM_classFormerTy_ext hExt cvTas
      (fun X hX => hMs X (List.mem_cons_of_mem M hX)) hrs
    exact ⟨cm_bind_step hr₂ (cm_bind_step hrs₂ rfl), rfl⟩

private theorem classStreamRecs_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ checkFuel) :
    ∀ {rcs : List (RecShape md)} {cvRis : List (ConstantVal md)} {s s' : CState md},
      (∀ rc ∈ rcs, fe₂.find? rc.cvR.name = none ∧ constsResolveFP fe₁ rc.cvR.type = true) →
      StateClosed fe₁ s →
      classStreamRecs (blockOpsC mode fe₁) fe₁ rcs s = .ok (cvRis, s') →
      classStreamRecs (blockOpsC mode fe₂) fe₂ rcs s = .ok (cvRis, s') ∧
        StateClosed fe₁ s' ∧
        (∀ cv ∈ cvRis, constsResolveFP fe₁ cv.type = true)
  | [], cvRis, s, s', _, hs, hrun => by
    unfold classStreamRecs at hrun ⊢
    obtain ⟨rfl, rfl⟩ := cm_pure_ok hrun
    exact ⟨rfl, hs, fun _ h => nomatch h⟩
  | rc :: rcs, cvRis, s, s', hrcs, hs, hrun => by
    unfold classStreamRecs at hrun ⊢
    obtain ⟨cv, s₁, hcv, h1⟩ := cm_bind_ok hrun
    obtain ⟨cvs, s₂, hcvs, h2⟩ := cm_bind_ok h1
    obtain ⟨rfl, rfl⟩ := cm_pure_ok h2
    have hrc := hrcs rc List.mem_cons_self
    obtain ⟨hcv₂, _, _, hcvTy, hs₁⟩ :=
      checkConstantValF_block_ext hExt ih hrc.1 hrc.2 hs hcv
    obtain ⟨hcvs₂, hs₂, hcvsTy⟩ := classStreamRecs_ext hExt ih
      (fun x hx => hrcs x (List.mem_cons_of_mem rc hx)) hs₁ hcvs
    refine ⟨cm_bind_step hcv₂ (cm_bind_step hcvs₂ rfl), hs₂, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hcvTy
    · exact hcvsTy x hx'

private theorem classRecTyOk_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ checkFuel)
    (g : ClassGen md) (k : Nat) (rc : RecShape md) (cvRi : ConstantVal md) (c : Nat)
    {cvG : ConstantVal md} {s s' : CState md}
    (hFresh₂ : fe₂.find? rc.cvR.name = none)
    (hRi : constsResolveFP fe₁ cvRi.type = true)
    (hs : StateClosed fe₁ s)
    (hrun : classRecTyOk (blockOpsC mode fe₁) fe₁ g k rc cvRi c s = .ok (cvG, s')) :
    classRecTyOk (blockOpsC mode fe₂) fe₂ g k rc cvRi c s = .ok (cvG, s') ∧
      StateClosed fe₁ s' ∧ cvG.name = rc.cvR.name ∧
      constsResolveFP fe₁ cvG.type = true := by
  unfold classRecTyOk at hrun ⊢
  dsimp only at hrun ⊢
  have ⟨h1, hrun1⟩ := cm_unless_throw_ok hrun
  have ⟨h2, hrun2⟩ := cm_unless_throw_ok hrun1
  obtain ⟨gty, s₁, hgty, hrun3⟩ := cm_bind_ok hrun2
  obtain ⟨hgtyEq, rfl⟩ := cm_unwrapOr_ok hgty
  obtain ⟨cvG', s₂, hcv, hrun4⟩ := cm_bind_ok hrun3
  have ⟨hdiv, hrun5⟩ := cm_unless_throw_ok hrun4
  obtain ⟨deq, s₃, hdeq, hrun6⟩ := cm_bind_ok hrun5
  cases deq with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hrun6
    obtain ⟨_, _, hth, _⟩ := cm_bind_ok hrun6
    exact False.elim (cm_throw_ne_ok hth)
  | true =>
    simp only [↓reduceIte] at hrun6
    obtain ⟨rfl, rfl⟩ := cm_pure_ok hrun6
    obtain ⟨hnm, _, hfv, hcvTy⟩ := checkConstantValF_info hcv
    have hgtyCl : constsResolveFP fe₁ gty = true := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hdiv
      rcases hdiv with heq | hpw
      · rw [← heq]; exact hcvTy
      · rw [crfp_exprEqPW hfv hpw]; exact hcvTy
    obtain ⟨hcv₂, _, _, _, hs₂⟩ :=
      checkConstantValF_block_ext (cv := { rc.cvR with type := gty }) hExt ih hFresh₂ hgtyCl hs hcv
    obtain ⟨hdeq₂, hs₃⟩ :=
      blockOpsC_defeq_ext ih fe₁.env fe₂.env hRi hcvTy hs₂ hdeq
    refine ⟨?_, hs₃, hnm, hcvTy⟩
    simp only [h1, h2, ↓reduceIte]
    exact cm_bind_step hgty (cm_bind_step hcv₂ (by
      simp only [hdiv, ↓reduceIte]
      exact cm_bind_step hdeq₂ (by simp only [↓reduceIte]; rfl)))

private theorem classRecTysOk_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ checkFuel)
    (g : ClassGen md) (k : Nat) :
    ∀ {rcs : List (RecShape md)} {cvRis : List (ConstantVal md)} {cs : List Nat}
      {cvGs : List (ConstantVal md)} {s s' : CState md},
      (∀ rc ∈ rcs, fe₂.find? rc.cvR.name = none) →
      (∀ cv ∈ cvRis, constsResolveFP fe₁ cv.type = true) →
      StateClosed fe₁ s →
      classRecTysOk (blockOpsC mode fe₁) fe₁ g k rcs cvRis cs s = .ok (cvGs, s') →
      classRecTysOk (blockOpsC mode fe₂) fe₂ g k rcs cvRis cs s = .ok (cvGs, s') ∧
        StateClosed fe₁ s' ∧
        cvGs.map (·.name) = rcs.map (·.cvR.name) ∧
        cvGs.length = cs.length ∧
        (∀ cv ∈ cvGs, constsResolveFP fe₁ cv.type = true)
  | [], [], [], cvGs, s, s', _, _, hs, hrun => by
    unfold classRecTysOk at hrun ⊢
    obtain ⟨rfl, rfl⟩ := cm_pure_ok hrun
    exact ⟨rfl, hs, rfl, rfl, fun _ h => nomatch h⟩
  | rc :: rcs, cvRi :: cvRis, c :: cs, cvGs, s, s', hfr, hris, hs, hrun => by
    unfold classRecTysOk at hrun ⊢
    obtain ⟨x, s₁, hx, h1⟩ := cm_bind_ok hrun
    obtain ⟨xs, s₂, hxs, h2⟩ := cm_bind_ok h1
    obtain ⟨rfl, rfl⟩ := cm_pure_ok h2
    obtain ⟨hx₂, hs₁, hxnm, hxty⟩ := classRecTyOk_ext hExt ih g k rc cvRi c
      (hfr rc List.mem_cons_self) (hris cvRi List.mem_cons_self) hs hx
    obtain ⟨hxs₂, hs₂, hxsnm, hlen, hxsty⟩ := classRecTysOk_ext hExt ih g k
      (fun r hr => hfr r (List.mem_cons_of_mem rc hr))
      (fun v hv => hris v (List.mem_cons_of_mem cvRi hv)) hs₁ hxs
    refine ⟨cm_bind_step hx₂ (cm_bind_step hxs₂ rfl), hs₂,
      by simp [hxnm, hxsnm], by simp [hlen], ?_⟩
    intro cv hcv
    rcases List.mem_cons.mp hcv with rfl | hcv'
    · exact hxty
    · exact hxsty cv hcv'
  | [], _ :: _, _, _, _, _, _, _, _, hrun => by
    unfold classRecTysOk at hrun; exact False.elim (cm_throw_ne_ok hrun)
  | [], [], _ :: _, _, _, _, _, _, _, hrun => by
    unfold classRecTysOk at hrun; exact False.elim (cm_throw_ne_ok hrun)
  | _ :: _, [], _, _, _, _, _, _, _, hrun => by
    unfold classRecTysOk at hrun; exact False.elim (cm_throw_ne_ok hrun)
  | _ :: _, _ :: _, [], _, _, _, _, _, _, hrun => by
    unfold classRecTysOk at hrun; exact False.elim (cm_throw_ne_ok hrun)

private theorem consBlockRecsBareF_eq_pushAll (p : BlockShape md) :
    ∀ (m : Nat) (xs : List (ConstantVal md × Nat)) (fe : FEnv md),
      consBlockRecsBareF p m xs fe = FEnv.pushAll (bareRecInfos p m xs) fe
  | _, [], _ => rfl
  | m, (cv, _) :: rest, fe => by
    simp only [consBlockRecsBareF, bareRecInfos, FEnv.pushAll]
    exact consBlockRecsBareF_eq_pushAll p (m + 1) rest _

private theorem bareRecInfos_mem (p : BlockShape md) :
    ∀ (m : Nat) (xs : List (ConstantVal md × Nat)) {c : ConstantInfo md},
      c ∈ bareRecInfos p m xs →
      ∃ cv mI rP, c = .recInfo cv mI rP [] ∧ cv ∈ xs.map Prod.fst
  | _, [], _, hc => nomatch hc
  | m, (cv, n) :: rest, c, hc => by
    simp only [bareRecInfos, List.mem_cons] at hc
    rcases hc with rfl | hrest
    · exact ⟨cv, p.majorIdxAt m, p.rulePrefixAt m, rfl, List.mem_cons_self⟩
    · obtain ⟨cv', mI, rP, heq, hm⟩ := bareRecInfos_mem p (m + 1) rest hrest
      exact ⟨cv', mI, rP, heq, List.mem_cons_of_mem cv hm⟩

private theorem bareRecInfos_map_name (p : BlockShape md) :
    ∀ (m : Nat) (xs : List (ConstantVal md × Nat)),
      (bareRecInfos p m xs).map (·.name) = xs.map (fun x => x.1.name)
  | _, [] => rfl
  | m, (cv, _) :: rest => by
    simp only [bareRecInfos, List.map_cons]; rw [bareRecInfos_map_name p (m + 1) rest]; rfl

private theorem classRuleOk_ext {mode : CheckMode} {feT₁ feT₂ feR₁ feR₂ : FEnv md}
    (hExtT : ClosedExt feT₁ feT₂) (hExtR : ClosedExt feR₁ feR₂)
    (ihR : KnotExtAt mode feR₁ feR₂ checkFuel)
    (cvR : ConstantVal md) (pw : PropWhen) (n : Nat) (gen : Expr md)
    {genA : Expr md} {s s' : CState md}
    (hs : StateClosed feR₁ s)
    (hrun : classRuleOk (blockOpsC mode feR₁) structWalkersC feT₁ feR₁ cvR pw n gen s =
      .ok (genA, s')) :
    classRuleOk (blockOpsC mode feR₂) structWalkersC feT₂ feR₂ cvR pw n gen s =
      .ok (genA, s') ∧ StateClosed feR₁ s' ∧ constsResolveFP feR₁ genA = true := by
  unfold classRuleOk at hrun ⊢
  have ⟨hcl, h1⟩ := cm_unless_throw_ok hrun
  obtain ⟨genA', s₁, hann, h2⟩ := cm_bind_ok h1
  have ⟨hlps, h3⟩ := cm_unless_throw_ok h2
  have ⟨hresR, h4⟩ := cm_unless_throw_ok h3
  obtain ⟨_, s₂, hinf, h5⟩ := cm_bind_ok h4
  obtain ⟨⟨rbs, rbody⟩, s₃, hst, h6⟩ := cm_bind_ok h5
  obtain ⟨hstEq, rfl⟩ := cm_unwrapOr_ok hst
  have ⟨hrbsT, h7⟩ := cm_unless_throw_ok h6
  have ⟨hpw, h8⟩ := cm_unless_throw_ok h7
  have ⟨hdiv, h9⟩ := cm_unless_throw_ok h8
  obtain ⟨hga, hs3eq⟩ := cm_pure_ok h9
  subst hga; subst hs3eq
  have hfv : gen.hasFvar = false := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcl
    exact hcl.2
  have hgenACl : constsResolveFP feR₁ genA' = true := by
    simp only [structWalkersC] at hresR
    rw [crfp_eq_constsResolveFC]; exact hresR
  have hgenCl : constsResolveFP feR₁ gen = true := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hdiv
    rcases hdiv with heq | hpw'
    · rw [← heq]; exact hgenACl
    · rw [crfp_exprEqPW hfv hpw']; exact hgenACl
  obtain ⟨hann₂, _, hs₁⟩ := blockOpsC_annotate_ext ihR feR₁.env feR₂.env hgenCl hs hann
  obtain ⟨hinf₂, _, hs₂⟩ := blockOpsC_infer_ext ihR feR₁.env feR₂.env hgenACl hs₁ hinf
  have hresR₂ : structWalkersC.resolve feR₂ genA' = true := by
    simp only [structWalkersC]
    rw [← crfp_eq_constsResolveFC]
    exact hExtR.constsResolveFP_mono hgenACl
  have hrbsT₂ : rbs.all (fun b => structWalkersC.resolve feT₂ b.1) = true := by
    rw [List.all_eq_true] at hrbsT ⊢
    intro b hb
    have hb1 := hrbsT b hb
    simp only [structWalkersC] at hb1 ⊢
    rw [← crfp_eq_constsResolveFC] at hb1 ⊢
    exact hExtT.constsResolveFP_mono hb1
  refine ⟨?_, hs₂, hgenACl⟩
  simp only [hcl, ↓reduceIte]
  exact cm_bind_step hann₂ (by
    simp only [hlps, hresR₂, ↓reduceIte]
    exact cm_bind_step hinf₂ (cm_bind_step hst (by
      simp only [hrbsT₂, hpw, hdiv, ↓reduceIte]; rfl)))

private theorem classRulesOk_ext {mode : CheckMode} {feT₁ feT₂ feR₁ feR₂ : FEnv md}
    (hExtT : ClosedExt feT₁ feT₂) (hExtR : ClosedExt feR₁ feR₂)
    (ihR : KnotExtAt mode feR₁ feR₂ checkFuel)
    (g : ClassGen md) (recOf : Nat → Option (Key md)) (cvR : ConstantVal md)
    (pw : PropWhen) (c : Nat) :
    ∀ {xs : List (ClassCtor md)} {rhss : List (Expr md)} {s s' : CState md},
      StateClosed feR₁ s →
      classRulesOk (blockOpsC mode feR₁) structWalkersC feT₁ feR₁ g recOf cvR pw c xs s =
        .ok (rhss, s') →
      classRulesOk (blockOpsC mode feR₂) structWalkersC feT₂ feR₂ g recOf cvR pw c xs s =
        .ok (rhss, s') ∧ StateClosed feR₁ s' ∧
        (∀ rhs ∈ rhss, constsResolveFP feR₁ rhs = true)
  | [], rhss, s, s', hs, hrun => by
    unfold classRulesOk at hrun ⊢
    obtain ⟨rfl, rfl⟩ := cm_pure_ok hrun
    exact ⟨rfl, hs, fun _ h => nomatch h⟩
  | x :: xs, rhss, s, s', hs, hrun => by
    unfold classRulesOk at hrun ⊢
    obtain ⟨gen, s₁, hgen, h1⟩ := cm_bind_ok hrun
    obtain ⟨hgenEq, rfl⟩ := cm_unwrapOr_ok hgen
    obtain ⟨r, s₂, hr, h2⟩ := cm_bind_ok h1
    obtain ⟨rs, s₃, hrs, h3⟩ := cm_bind_ok h2
    obtain ⟨rfl, rfl⟩ := cm_pure_ok h3
    obtain ⟨hr₂, hs₂, hrCl⟩ :=
      classRuleOk_ext hExtT hExtR ihR cvR pw (g.nP + g.slots.length + x.nF) gen hs hr
    obtain ⟨hrs₂, hs₃, hrsCl⟩ :=
      classRulesOk_ext hExtT hExtR ihR g recOf cvR pw c hs₂ hrs
    refine ⟨cm_bind_step hgen (cm_bind_step hr₂ (cm_bind_step hrs₂ rfl)), hs₃, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hrCl
    · exact hrsCl y hy'

private theorem classRecsRulesOk_ext {mode : CheckMode} {feT₁ feT₂ feR₁ feR₂ : FEnv md}
    (hExtT : ClosedExt feT₁ feT₂) (hExtR : ClosedExt feR₁ feR₂)
    (ihR : KnotExtAt mode feR₁ feR₂ checkFuel)
    (g : ClassGen md) (recOf : Nat → Option (Key md)) (pw : PropWhen)
    (hCls : ∀ M ∈ g.cls, ∀ c ∈ M.ctors, (feT₁.find? c.1.name).isSome = true) :
    ∀ {cvGs : List (ConstantVal md)} {cs : List Nat}
      {out : List (ConstantVal md × TargetMajor md × List (Expr md))} {s s' : CState md},
      (∀ cv ∈ cvGs, constsResolveFP feT₁ cv.type = true) →
      StateClosed feR₁ s →
      classRecsRulesOk (blockOpsC mode feR₁) structWalkersC feT₁ feR₁ g recOf pw cvGs cs s =
        .ok (out, s') →
      classRecsRulesOk (blockOpsC mode feR₂) structWalkersC feT₂ feR₂ g recOf pw cvGs cs s =
        .ok (out, s') ∧ StateClosed feR₁ s' ∧
        (out.map (·.1) = cvGs.take cs.length) ∧
        (∀ x ∈ out,
          constsResolveFP feT₁ x.1.type = true ∧
          (∀ c ∈ x.2.1.ctors, (feT₁.find? c.1.name).isSome = true) ∧
          (∀ rhs ∈ x.2.2, constsResolveFP feR₁ rhs = true))
  | cvG :: cvs, c :: cs, out, s, s', hcvGs, hs, hrun => by
    unfold classRecsRulesOk at hrun ⊢
    obtain ⟨rhss, s₁, hrhss, h1⟩ := cm_bind_ok hrun
    obtain ⟨xs, s₂, hxs, h2⟩ := cm_bind_ok h1
    obtain ⟨rfl, rfl⟩ := cm_pure_ok h2
    obtain ⟨hrhss₂, hs₁, hrhssCl⟩ :=
      classRulesOk_ext hExtT hExtR ihR g recOf cvG pw c hs hrhss
    obtain ⟨hxs₂, hs₂, hmap, hxsOut⟩ :=
      classRecsRulesOk_ext hExtT hExtR ihR g recOf pw hCls
        (fun v hv => hcvGs v (List.mem_cons_of_mem cvG hv)) hs₁ hxs
    have hMctors : ∀ ct ∈ (g.cls.getD c default).ctors, (feT₁.find? ct.1.name).isSome = true := by
      simp only [List.getD]
      cases hg : g.cls[c]? with
      | none => intro _ h; exact nomatch h
      | some M => exact hCls M (List.mem_of_getElem? hg)
    refine ⟨cm_bind_step hrhss₂ (cm_bind_step hxs₂ rfl), hs₂, by simp [hmap], ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨hcvGs cvG List.mem_cons_self, hMctors, hrhssCl⟩
    · exact hxsOut x hx'
  | [], _, out, s, s', _, hs, hrun => by
    unfold classRecsRulesOk at hrun ⊢
    obtain ⟨rfl, rfl⟩ := cm_pure_ok hrun
    exact ⟨rfl, hs, by simp, fun _ h => nomatch h⟩
  | _ :: _, [], out, s, s', _, hs, hrun => by
    unfold classRecsRulesOk at hrun ⊢
    obtain ⟨rfl, rfl⟩ := cm_pure_ok hrun
    exact ⟨rfl, hs, by simp, fun _ h => nomatch h⟩

private theorem targetRecPins_info {p : BlockShape md} {block : List (ConstantInfo md)}
    {u : Unit} {s s' : CState md}
    (h : targetRecPins (m := CheckCM md) p block s = .ok (u, s')) :
    blockRecNamesUnreserved p = true ∧ s' = s := by
  unfold targetRecPins at h
  have ⟨_, h1⟩ := cm_unless_throw_ok h
  have ⟨hunres, h2⟩ := cm_unless_throw_ok h1
  have ⟨_, h3⟩ := cm_unless_throw_ok h2
  cases hbs : blockSplit block with
  | none => rw [hbs] at h3; exact False.elim (cm_throw_ne_ok h3)
  | some q =>
    rw [hbs] at h3
    dsimp only at h3
    have ⟨_, h4⟩ := cm_unless_throw_ok h3
    obtain ⟨_, rfl⟩ := cm_pure_ok h4
    exact ⟨hunres, rfl⟩

/-- **Generated recursor stage closed-extension invariance (`genRecCheck_ext`)**:
if `genRecCheck` succeeds on `fe₂₁`, then on any closed extension `fe₂₂` of `fe₂₁`
(with fresh recursor names and agreeing projection table/fn slots on recursor names)
it returns the exact same `(out, cvRis)` and `CState`, constructs `feR₂` by pushing
the exact same bare recursor list onto `fe₂₂`, and establishes `ClosedExt feR₁ feR₂`. -/
theorem genRecCheck_ext {mode : CheckMode} {fe₂₁ fe₂₂ : FEnv md}
    (hKnot : ∀ {fe₁ fe₂ : FEnv md}, ClosedExt fe₁ fe₂ → KnotExtAt mode fe₁ fe₂ checkFuel)
    (hExt₂ : ClosedExt fe₂₁ fe₂₂)
    (hb₂₁ : ∀ (k : Key md) (c : Nat) (ci : ConstantInfo md),
      fe₂₁.mergedIdxGet? k = some (c, ci) → c < fe₂₁.visibleBelow)
    (hb₂₂ : ∀ (k : Key md) (c : Nat) (ci : ConstantInfo md),
      fe₂₂.mergedIdxGet? k = some (c, ci) → c < fe₂₂.visibleBelow)
    {p : BlockShape md} {nestedBit singleCtorSub : Bool}
    {params : List (Expr md)} {tbl : List (NestCtorNf md)}
    {rd : ClassRead md} {Ms : List (TargetMajor md)}
    {auxList : List (AuxClassEntry md)} {cvTas : List (ConstantVal md)}
    {block : List (ConstantInfo md)}
    {out : List (ConstantVal md × TargetMajor md × List (Expr md))}
    {feR₁ : FEnv md} {cvRis : List (ConstantVal md)} {s s' : CState md}
    (hCvTas : ∀ cvTa ∈ cvTas, constsResolveFP fe₂₁ cvTa.type = true)
    (hTbl : ∀ e ∈ tbl, constsResolveFP fe₂₁ e.ty = true ∧ ∀ d ∈ e.ds, constsResolveFP fe₂₁ d = true)
    (hMs : ∀ M ∈ Ms, (fe₂₁.find? M.ind).isSome = true ∧
      (∀ x ∈ M.pfvs, constsResolveFP fe₂₁ x = true) ∧
      (∀ d ∈ M.ds, constsResolveFP fe₂₁ d = true) ∧
      (∀ c ∈ M.ctors, (fe₂₁.find? c.1.name).isSome = true))
    (hRecsFresh₂ : ∀ rc ∈ p.recs, fe₂₂.find? rc.cvR.name = none)
    (hRecsProjTable : ∀ rc ∈ p.recs,
      fe₂₂.find? (projTableName rc.cvR.name) = fe₂₁.find? (projTableName rc.cvR.name))
    (hRecsProjFn : ∀ rc ∈ p.recs, ∀ j,
      fe₂₂.find? (projFnName rc.cvR.name j) = fe₂₁.find? (projFnName rc.cvR.name j))
    (hRecsTyRes : ∀ rc ∈ p.recs, constsResolveFP fe₂₁ rc.cvR.type = true)
    (hs : StateClosed fe₂₁ s)
    (hrun : genRecCheck (blockShadowC mode) fe₂₁ p nestedBit singleCtorSub params tbl
        rd Ms auxList cvTas block s = .ok ((out, feR₁, cvRis), s')) :
    ∃ (bare : List (ConstantInfo md)),
      feR₁ = FEnv.pushAll bare fe₂₁ ∧
      genRecCheck (blockShadowC mode) fe₂₂ p nestedBit singleCtorSub params tbl
        rd Ms auxList cvTas block s = .ok ((out, FEnv.pushAll bare fe₂₂, cvRis), s') ∧
      ClosedExt feR₁ (FEnv.pushAll bare fe₂₂) ∧
      (∀ (k : Key md) (c : Nat) (ci : ConstantInfo md),
        feR₁.mergedIdxGet? k = some (c, ci) → c < feR₁.visibleBelow) ∧
      (∀ (k : Key md) (c : Nat) (ci : ConstantInfo md),
        (FEnv.pushAll bare fe₂₂).mergedIdxGet? k = some (c, ci) →
          c < (FEnv.pushAll bare fe₂₂).visibleBelow) ∧
      (∀ k ci, fe₂₁.find? k = some ci → feR₁.find? k = some ci) ∧
      (∀ rc ∈ p.recs, (feR₁.find? rc.cvR.name).isSome = true) ∧
      StateClosed feR₁ s' ∧
      (out.map (·.1.name) = p.recs.map (·.cvR.name)) ∧
      (∀ x ∈ out,
        constsResolveFP fe₂₁ x.1.type = true ∧
        (∀ c ∈ x.2.1.ctors, (fe₂₁.find? c.1.name).isSome = true) ∧
        (∀ rhs ∈ x.2.2, constsResolveFP feR₁ rhs = true)) := by
  have ih₂ := hKnot hExt₂
  unfold genRecCheck at hrun ⊢
  dsimp only [blockShadowC] at hrun ⊢
  obtain ⟨_, s₁, hpins, h1⟩ := cm_bind_ok hrun
  obtain ⟨hunres, rfl⟩ := targetRecPins_info hpins
  obtain ⟨cvRis', s₂, hstream, h2⟩ := cm_bind_ok h1
  have ⟨hkpos, h3⟩ := cm_unless_throw_ok h2
  have hlarge : (p.large == !blockElimOnlyAtZero p auxList.length
      (nestedBit || !auxList.isEmpty) singleCtorSub) = true := by
    by_cases hl : (p.large == !blockElimOnlyAtZero p auxList.length
        (nestedBit || !auxList.isEmpty) singleCtorSub) = true
    · exact hl
    · simp only [hl, Bool.false_eq_true, ↓reduceIte] at h3
      by_cases hpl : p.large = true
      · simp only [hpl, ↓reduceIte] at h3
        obtain ⟨_, _, hth, _⟩ := cm_bind_ok h3
        exact False.elim (cm_throw_ne_ok hth)
      · simp only [hpl, Bool.false_eq_true, ↓reduceIte] at h3
        obtain ⟨_, _, hth, _⟩ := cm_bind_ok h3
        exact False.elim (cm_throw_ne_ok hth)
  have h4 := h3
  simp only [hlarge, ↓reduceIte] at h4
  obtain ⟨Ms', s₃, hMsNfs, h5⟩ := cm_bind_ok h4
  obtain ⟨ctors, s₄, hctors, h6⟩ := cm_bind_ok h5
  have ⟨hminor, h7⟩ := cm_unless_throw_ok h6
  obtain ⟨formerTysC, s₅, hftC, h8⟩ := cm_bind_ok h7
  obtain ⟨pre, s₆, hpre, h9⟩ := cm_bind_ok h8
  obtain ⟨hpreEq, rfl⟩ := cm_unwrapOr_ok hpre
  obtain ⟨cvGs, s₇, hcvGs, h10⟩ := cm_bind_ok h9
  obtain ⟨_, s₈, hfl1, h11⟩ := cm_bind_ok h10
  obtain ⟨out', s₉, hrules, h12⟩ := cm_bind_ok h11
  obtain ⟨_, s₁₀, hfl2, h13⟩ := cm_bind_ok h12
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := cm_pure_ok h13
  have hfl1Eq : s₈ = s₇.flushed := by
    have := cm_pure_ok (a := ()) (s := s₇.flushed) hfl1
    exact this.2.symm
  have hfl2Eq : s₁₀ = s₉.flushed := by
    have := cm_pure_ok (a := ()) (s := s₉.flushed) hfl2
    exact this.2.symm
  have hftCl : ∀ t ∈ cvTas.map (·.type), constsResolveFP fe₂₁ t = true := by
    intro t ht
    rcases List.mem_map.mp ht with ⟨cv, hcv, rfl⟩
    exact hCvTas cv hcv
  obtain ⟨hstream₂, hs₂, hcvRisCl⟩ := classStreamRecs_ext hExt₂ ih₂
    (fun rc hrc => ⟨hRecsFresh₂ rc hrc, hRecsTyRes rc hrc⟩) hs hstream
  obtain ⟨hMsNfs₂, hs₃, hMs'Cl⟩ := classesNfs_ext ih₂ p (cvTas.map (·.type)) tbl
    hftCl hTbl hMs hs₂ hMsNfs
  obtain ⟨hctors₂, hs₄⟩ := classesCtors_ext ih₂ p params auxList (cvTas.map (·.type))
    rd Ms' hftCl (fun M hM => ⟨(hMs'Cl M hM).2.1, (hMs'Cl M hM).2.2.1,
      fun e he => ((hMs'Cl M hM).2.2.2.2 e he).1⟩) 0 hs₃ hctors
  obtain ⟨hftC₂, rfl⟩ := list_mapM_classFormerTy_ext hExt₂ cvTas
    (fun M hM => (hMs'Cl M hM).1) hftC
  let elim := structElimLevel p.elim p.large
  let g0 : ClassGen md := ⟨p.nP, params, Ms', formerTysC, rd.slots, ctors, elim, []⟩
  let g : ClassGen md := { g0 with pre := pre }
  obtain ⟨hcvGs₂, hs₇, hcvGsNames, hcvGsLen, hcvGsCl⟩ :=
    classRecTysOk_ext hExt₂ ih₂ g p.k hRecsFresh₂ hcvRisCl hs₄ hcvGs
  let specs := (cvGs.zip rd.recCls).map fun (cv, c) => (cv, (Ms'.getD c default).nIdx)
  let bare := bareRecInfos p 0 specs
  have hfeR1Eq : classFeR p Ms' cvGs rd.recCls fe₂₁ = FEnv.pushAll bare fe₂₁ :=
    consBlockRecsBareF_eq_pushAll p 0 specs fe₂₁
  have hfeR2Eq : classFeR p Ms' cvGs rd.recCls fe₂₂ = FEnv.pushAll bare fe₂₂ :=
    consBlockRecsBareF_eq_pushAll p 0 specs fe₂₂
  have hspecsFst : specs.map Prod.fst = cvGs := by
    change ((cvGs.zip rd.recCls).map fun (cv, c) => (cv, (Ms'.getD c default).nIdx)).map Prod.fst = cvGs
    rw [List.map_map]
    have hfun : (Prod.fst ∘ fun x : ConstantVal md × Nat => (x.1, (Ms'.getD x.2 default).nIdx)) = Prod.fst := rfl
    rw [hfun, List.map_fst_zip (by omega)]
  have hBareProps : ∀ c ∈ bare, ∃ cv mI rP, c = .recInfo cv mI rP [] ∧
      constsResolveFP fe₂₁ cv.type = true ∧
      reservedRecKey cv.name = false ∧
      fe₂₂.find? cv.name = none ∧
      fe₂₂.find? (projTableName cv.name) = fe₂₁.find? (projTableName cv.name) ∧
      ∀ j, fe₂₂.find? (projFnName cv.name j) = fe₂₁.find? (projFnName cv.name j) := by
    intro c hc
    obtain ⟨cv, mI, rP, rfl, hcvMem⟩ := bareRecInfos_mem p 0 specs hc
    rw [hspecsFst] at hcvMem
    have hnmMem : cv.name ∈ p.recs.map (·.cvR.name) := by
      rw [← hcvGsNames]; exact List.mem_map.mpr ⟨cv, hcvMem, rfl⟩
    rcases List.mem_map.mp hnmMem with ⟨rc, hrc, hrcnm⟩
    have hunresRc : reservedRecKey rc.cvR.name = false := by
      have := List.all_eq_true.mp hunres rc hrc
      simpa using this
    exact ⟨cv, mI, rP, rfl, hcvGsCl cv hcvMem, hrcnm ▸ hunresRc,
      hrcnm ▸ hRecsFresh₂ rc hrc, hrcnm ▸ hRecsProjTable rc hrc,
      fun j => hrcnm ▸ hRecsProjFn rc hrc j⟩
  have hExtR : ClosedExt (FEnv.pushAll bare fe₂₁) (FEnv.pushAll bare fe₂₂) :=
    closedExt_pushAll_bareRecs hExt₂ hb₂₁ hb₂₂ hBareProps
  have hExtR' : ClosedExt (classFeR p Ms' cvGs rd.recCls fe₂₁) (classFeR p Ms' cvGs rd.recCls fe₂₂) := by
    rw [hfeR1Eq, hfeR2Eq]; exact hExtR
  have ihR := hKnot hExtR'
  have hs₈ : StateClosed (classFeR p Ms' cvGs rd.recCls fe₂₁) s₈ := by
    rw [hfl1Eq]; exact stateClosed_flushed _ _
  obtain ⟨hrules₂, hs₉, houtMap, houtProps⟩ := classRecsRulesOk_ext hExt₂ hExtR' ihR g
    (classRecOf rd.recCls cvGs) (Level.zeronessOf elim)
    (fun M hM => (hMs'Cl M hM).2.2.2.1) hcvGsCl hs₈ hrules
  have hs₁₀ : StateClosed (classFeR p Ms' cvGs rd.recCls fe₂₁) s₁₀ := by
    rw [hfl2Eq]; exact stateClosed_flushed _ _
  have hFresh₁ : ∀ c ∈ bare, fe₂₁.find? c.name = none := by
    intro c hc
    obtain ⟨cv, mI, rP, rfl, _, _, hfr2, _, _⟩ := hBareProps c hc
    cases hf : fe₂₁.find? cv.name with
    | none => exact hf
    | some ci => have := hExt₂.ext _ _ hf; rw [hfr2] at this; exact nomatch this
  have hRecsInFeR : ∀ rc ∈ p.recs, ((FEnv.pushAll bare fe₂₁).find? rc.cvR.name).isSome = true := by
    intro rc hrc
    have hnm : rc.cvR.name ∈ bare.map (·.name) := by
      rw [bareRecInfos_map_name]
      have h1 : specs.map (fun x => x.1.name) = cvGs.map (·.name) := by
        have : specs.map (fun x => x.1.name) = (specs.map Prod.fst).map (·.name) :=
          (List.map_map (g := fun x : ConstantVal md => x.name) (f := Prod.fst) (l := specs)).symm
        rw [this, hspecsFst]
      rw [h1, hcvGsNames]
      exact List.mem_map.mpr ⟨rc, hrc, rfl⟩
    rcases List.mem_map.mp hnm with ⟨ci, hci, hcinm⟩
    rw [← hcinm]
    exact find?_pushAll_mem_isSome bare hb₂₁ hci
  have houtNames : out.map (·.1.name) = p.recs.map (·.cvR.name) := by
    have h1 : out.map (·.1.name) = (out.map (·.1)).map (·.name) := by rw [List.map_map]; rfl
    rw [h1, houtMap, ← hcvGsLen, List.take_length, hcvGsNames]
  refine ⟨bare, hfeR1Eq, ?_, by rw [hfeR1Eq]; exact hExtR,
    by rw [hfeR1Eq]; exact idxB_pushAll bare hb₂₁, idxB_pushAll bare hb₂₂,
    by rw [hfeR1Eq]; exact find?_pushAll_ext_clean hb₂₁ hFresh₁,
    by rw [hfeR1Eq]; exact hRecsInFeR, hs₁₀, houtNames, houtProps⟩
  exact cm_bind_step hpins (cm_bind_step hstream₂ (by
    simp only [hkpos, hlarge, ↓reduceIte]
    exact cm_bind_step hMsNfs₂ (cm_bind_step hctors₂ (by
      simp only [hminor, ↓reduceIte]
      exact cm_bind_step hftC₂ (cm_bind_step hpre (cm_bind_step hcvGs₂
        (cm_bind_step hfl1 (cm_bind_step hrules₂ (cm_bind_step hfl2 (by
          rw [hfeR2Eq]; rfl))))))))))

end GenRecExt

/-! ## Section 3: `streamRecsCheck_ext` -/

section StreamRecsExt

private theorem streamRulesShape_state {recName : Key md} :
    ∀ {rs : List (RecRule md)} {cs : List (ConstantVal md × Nat)} {u : Unit} {s s' : CState md},
      streamRulesShape (m := CheckCM md) recName rs cs s = .ok (u, s') → s' = s
  | [], [], _, _, _, h => by unfold streamRulesShape at h; exact (cm_pure_ok h).2.symm
  | r :: rs, c :: cs, _, _, _, h => by
    unfold streamRulesShape at h
    have ⟨_, h1⟩ := cm_unless_throw_ok h
    exact streamRulesShape_state h1
  | [], _ :: _, _, _, _, h => by unfold streamRulesShape at h; exact False.elim (cm_throw_ne_ok h)
  | _ :: _, [], _, _, _, h => by unfold streamRulesShape at h; exact False.elim (cm_throw_ne_ok h)

private theorem streamRuleBinds_state {recName : Key md} {rP : Nat} {r : RecRule md}
    {u : Unit} {s s' : CState md}
    (h : streamRuleBinds (m := CheckCM md) recName rP r s = .ok (u, s')) : s' = s := by
  unfold streamRuleBinds at h
  have ⟨_, h1⟩ := cm_unless_throw_ok h
  exact (cm_pure_ok h1).2.symm

private theorem streamRecKCheck_state {p : BlockShape md} {auxCount : Nat} {rc : RecShape md}
    {M : TargetMajor md} {u : Unit} {s s' : CState md}
    (h : streamRecKCheck (m := CheckCM md) p auxCount rc M s = .ok (u, s')) : s' = s := by
  unfold streamRecKCheck at h
  have hloop : ∀ (xs : List (RecRule md)) (b b' : PUnit) (s₀ s₁ : CState md),
      forIn (m := CheckCM md) xs b (fun rl _ =>
        if (rl.k && !recKExpected p auxCount M.member) = true then
          throw (CheckError.invalid msg!"recursor {rc.cvR.name}'s rule for {rl.ctor} declares k := true, \
        but the generated recursor is not K-like")
        else pure (ForInStep.yield PUnit.unit)) s₀ = .ok (b', s₁) → s₁ = s₀ := by
    intro xs
    induction xs with
    | nil =>
      intro b b' s₀ s₁ hl
      rw [List.forIn_nil] at hl
      exact (cm_pure_ok hl).2.symm
    | cons rl rest ih =>
      intro b b' s₀ s₁ hl
      rw [List.forIn_cons] at hl
      obtain ⟨step, sa, hstep, hrest⟩ := cm_bind_ok hl
      split at hstep
      · exact False.elim (cm_throw_ne_ok hstep)
      · obtain ⟨rfl, rfl⟩ := cm_pure_ok hstep
        exact ih PUnit.unit b' s₀ s₁ hrest
  obtain ⟨_, s₁, hfl, htail⟩ := cm_bind_ok h
  have hs1 := hloop rc.rules PUnit.unit () s s₁ hfl
  have hs2 := (cm_pure_ok htail).2.symm
  exact hs2.trans hs1

private theorem streamRuleAgree_ext {mode : CheckMode} {feR₁ feR₂ : FEnv md}
    (hExtR : ClosedExt feR₁ feR₂) (ihR : KnotExtAt mode feR₁ feR₂ checkFuel)
    (recName ctorName : Key md) (lps : List LevelParam) (sr gr : Expr md)
    {u : Unit} {s s' : CState md}
    (hsr : constsResolveFP feR₁ sr = true)
    (hgr : constsResolveFP feR₁ gr = true)
    (hs : StateClosed feR₁ s)
    (hrun : streamRuleAgree (blockOpsC mode feR₁) feR₁ recName ctorName lps sr gr s = .ok (u, s')) :
    streamRuleAgree (blockOpsC mode feR₂) feR₂ recName ctorName lps sr gr s = .ok (u, s') ∧
      StateClosed feR₁ s' := by
  unfold streamRuleAgree at hrun ⊢
  by_cases hger : exprEqGeran sr gr = true
  · simp only [hger, ↓reduceIte] at hrun ⊢
    obtain ⟨rfl, rfl⟩ := cm_pure_ok hrun
    exact ⟨rfl, hs⟩
  · simp only [hger, Bool.false_eq_true, ↓reduceIte] at hrun ⊢
    have ⟨h1, hr1⟩ := cm_unless_throw_ok hrun
    have ⟨h2, hr2⟩ := cm_unless_throw_ok hr1
    obtain ⟨sA, s₁, hann, hr3⟩ := cm_bind_ok hr2
    have ⟨h3, hr4⟩ := cm_unless_throw_ok hr3
    have ⟨h4, hr5⟩ := cm_unless_throw_ok hr4
    obtain ⟨st, s₂, hinfS, hr6⟩ := cm_bind_ok hr5
    obtain ⟨gt, s₃, hinfG, hr7⟩ := cm_bind_ok hr6
    obtain ⟨b1, s₄, hdeq1, hr8⟩ := cm_bind_ok hr7
    cases b1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hr8
      obtain ⟨_, _, hth, _⟩ := cm_bind_ok hr8
      exact False.elim (cm_throw_ne_ok hth)
    | true =>
      simp only [↓reduceIte] at hr8
      obtain ⟨b2, s₅, hdeq2, hr9⟩ := cm_bind_ok hr8
      cases b2 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hr9
        exact False.elim (cm_throw_ne_ok hr9)
      | true =>
        simp only [↓reduceIte] at hr9
        obtain ⟨rfl, rfl⟩ := cm_pure_ok hr9
        obtain ⟨hann₂, hsACl, hs₁⟩ := blockOpsC_annotate_ext ihR feR₁.env feR₂.env hsr hs hann
        obtain ⟨hinfS₂, hstCl, hs₂⟩ := blockOpsC_infer_ext ihR feR₁.env feR₂.env hsACl hs₁ hinfS
        obtain ⟨hinfG₂, hgtCl, hs₃⟩ := blockOpsC_infer_ext ihR feR₁.env feR₂.env hgr hs₂ hinfG
        obtain ⟨hdeq1₂, hs₄⟩ := blockOpsC_defeq_ext ihR feR₁.env feR₂.env hstCl hgtCl hs₃ hdeq1
        obtain ⟨hdeq2₂, hs₅⟩ := blockOpsC_defeq_ext ihR feR₁.env feR₂.env hsACl hgr hs₄ hdeq2
        have hres2 : sA.constsResolveF feR₂ = true := by
          rw [← crfp_eq_constsResolveF]
          exact hExtR.constsResolveFP_mono hsACl
        refine ⟨?_, hs₅⟩
        simp only [h1, h2, ↓reduceIte]
        exact cm_bind_step hann₂ (by
          simp only [h3, hres2, ↓reduceIte]
          exact cm_bind_step hinfS₂ (cm_bind_step hinfG₂ (cm_bind_step hdeq1₂ (by
            simp only [↓reduceIte]
            exact cm_bind_step hdeq2₂ (by simp only [↓reduceIte]; rfl)))))

private theorem streamRulesCheck_ext {mode : CheckMode} {feR₁ feR₂ : FEnv md}
    (hExtR : ClosedExt feR₁ feR₂) (ihR : KnotExtAt mode feR₁ feR₂ checkFuel)
    (recName : Key md) (lps : List LevelParam) (rP : Nat) :
    ∀ {rs : List (RecRule md)} {gs : List (Expr md)} {u : Unit} {s s' : CState md},
      (∀ r ∈ rs, constsResolveFP feR₁ r.rhs = true) →
      (∀ g ∈ gs, constsResolveFP feR₁ g = true) →
      StateClosed feR₁ s →
      streamRulesCheck (blockOpsC mode feR₁) feR₁ recName lps rP rs gs s = .ok (u, s') →
      streamRulesCheck (blockOpsC mode feR₂) feR₂ recName lps rP rs gs s = .ok (u, s') ∧
        StateClosed feR₁ s'
  | [], [], _, s, s', _, _, hs, hrun => by
    unfold streamRulesCheck at hrun ⊢
    obtain ⟨rfl, rfl⟩ := cm_pure_ok hrun
    exact ⟨rfl, hs⟩
  | r :: rs, g :: gs, u, s, s', hrs, hgs, hs, hrun => by
    unfold streamRulesCheck at hrun ⊢
    obtain ⟨_, s₁, hb, h1⟩ := cm_bind_ok hrun
    have hs1 := streamRuleBinds_state hb; subst hs1
    obtain ⟨_, s₂, hag, h2⟩ := cm_bind_ok h1
    obtain ⟨hag₂, hs₂⟩ := streamRuleAgree_ext hExtR ihR recName r.ctor lps r.rhs g
      (hrs r List.mem_cons_self) (hgs g List.mem_cons_self) hs hag
    obtain ⟨hrest₂, hs'⟩ := streamRulesCheck_ext hExtR ihR recName lps rP
      (fun x hx => hrs x (List.mem_cons_of_mem r hx))
      (fun y hy => hgs y (List.mem_cons_of_mem g hy)) hs₂ h2
    exact ⟨cm_bind_step hb (cm_bind_step hag₂ hrest₂), hs'⟩
  | [], _ :: _, _, _, _, _, _, _, hrun => by
    unfold streamRulesCheck at hrun; exact False.elim (cm_throw_ne_ok hrun)
  | _ :: _, [], _, _, _, _, _, _, hrun => by
    unfold streamRulesCheck at hrun; exact False.elim (cm_throw_ne_ok hrun)

private theorem streamRecCheck_ext {mode : CheckMode} {feR₁ feR₂ : FEnv md}
    (hExtR : ClosedExt feR₁ feR₂) (ihR : KnotExtAt mode feR₁ feR₂ checkFuel)
    (p : BlockShape md) (auxCount : Nat) (rc : RecShape md)
    (g : ConstantVal md × TargetMajor md × List (Expr md))
    {u : Unit} {s s' : CState md}
    (hrc : ∀ r ∈ rc.rules, constsResolveFP feR₁ r.rhs = true)
    (hg : ∀ rhs ∈ g.2.2, constsResolveFP feR₁ rhs = true)
    (hs : StateClosed feR₁ s)
    (hrun : streamRecCheck (blockOpsC mode feR₁) feR₁ p auxCount rc g s = .ok (u, s')) :
    streamRecCheck (blockOpsC mode feR₂) feR₂ p auxCount rc g s = .ok (u, s') ∧
      StateClosed feR₁ s' := by
  unfold streamRecCheck at hrun ⊢
  obtain ⟨_, s₁, hsh, h1⟩ := cm_bind_ok hrun
  have hs1 := streamRulesShape_state hsh; subst hs1
  obtain ⟨_, s₂, hk, h2⟩ := cm_bind_ok h1
  have hs2 := streamRecKCheck_state hk; subst hs2
  obtain ⟨hrc₂, hs'⟩ := streamRulesCheck_ext hExtR ihR g.1.name g.1.levelParams rc.rP hrc hg hs h2
  exact ⟨cm_bind_step hsh (cm_bind_step hk hrc₂), hs'⟩

/-- **Stream recursor validation closed-extension invariance (`streamRecsCheck_ext`)**:
transports `streamRecsCheck` from bare recursor environment `feR₁` to `feR₂` with
identical `((), s')` and `StateClosed feR₁ s'`. -/
theorem streamRecsCheck_ext {mode : CheckMode} {feR₁ feR₂ : FEnv md}
    (hExtR : ClosedExt feR₁ feR₂) (ihR : KnotExtAt mode feR₁ feR₂ checkFuel)
    (p : BlockShape md) (auxCount : Nat) :
    ∀ {rcs : List (RecShape md)} {out : List (ConstantVal md × TargetMajor md × List (Expr md))}
      {u : Unit} {s s' : CState md},
      (∀ rc ∈ rcs, ∀ rl ∈ rc.rules, constsResolveFP feR₁ rl.rhs = true) →
      (∀ g ∈ out, ∀ rhs ∈ g.2.2, constsResolveFP feR₁ rhs = true) →
      StateClosed feR₁ s →
      streamRecsCheck (blockOpsC mode feR₁) feR₁ p auxCount rcs out s = .ok (u, s') →
      streamRecsCheck (blockOpsC mode feR₂) feR₂ p auxCount rcs out s = .ok (u, s') ∧
        StateClosed feR₁ s'
  | [], [], _, s, s', _, _, hs, hrun => by
    unfold streamRecsCheck at hrun ⊢
    obtain ⟨rfl, rfl⟩ := cm_pure_ok hrun
    exact ⟨rfl, hs⟩
  | rc :: rcs, g :: gs, u, s, s', hrcs, hout, hs, hrun => by
    unfold streamRecsCheck at hrun ⊢
    obtain ⟨_, s₁, h1, h2⟩ := cm_bind_ok hrun
    obtain ⟨h1₂, hs₁⟩ := streamRecCheck_ext hExtR ihR p auxCount rc g
      (hrcs rc List.mem_cons_self) (hout g List.mem_cons_self) hs h1
    obtain ⟨h2₂, hs'⟩ := streamRecsCheck_ext hExtR ihR p auxCount
      (fun x hx => hrcs x (List.mem_cons_of_mem rc hx))
      (fun y hy => hout y (List.mem_cons_of_mem g hy)) hs₁ h2
    exact ⟨cm_bind_step h1₂ h2₂, hs'⟩
  | [], _ :: _, _, _, _, _, _, _, hrun => by
    unfold streamRecsCheck at hrun; exact False.elim (cm_throw_ne_ok hrun)
  | _ :: _, [], _, _, _, _, _, _, hrun => by
    unfold streamRecsCheck at hrun; exact False.elim (cm_throw_ne_ok hrun)

end StreamRecsExt


/-! ## Section 4: `tgtStoredRules_ext` and `blockRecInfosT_ext` -/

section StoredRulesExt

private theorem recRuleKOf_ext {fe₁ fe₂ : FEnv md} (hExt : ClosedExt fe₁ fe₂)
    {ctor : Key md} (hctor : (fe₁.find? ctor).isSome = true) :
    recRuleKOf fe₂.find? ctor = recRuleKOf fe₁.find? ctor := by
  unfold recRuleKOf
  rw [hExt.find?_eq_of_isSome hctor]
  cases hfc : fe₁.find? ctor with
  | none => rfl
  | some ci =>
    cases ci with
    | ctorInfo cvj _ cnF =>
      dsimp only
      have hty : constsResolveFP fe₁ cvj.type = true := hExt.closed₁.find?_type hfc
      have hfn := constsResolveFP_getAppFn (constsResolveFP_piResult hty)
      cases hget : (cvj.type.piResult).getAppFn with
      | const T us =>
        rw [hget] at hfn
        dsimp only
        rw [hExt.find?_eq_of_isSome hfn]
      | _ => rfl
    | _ => rfl

private theorem recRuleEtaOf_ext {fe₁ fe₂ : FEnv md} (hExt : ClosedExt fe₁ fe₂)
    (recName : Key md) {ctor : Key md} (hctor : (fe₁.find? ctor).isSome = true) :
    recRuleEtaOf fe₂.find? recName ctor = recRuleEtaOf fe₁.find? recName ctor := by
  unfold recRuleEtaOf
  rw [hExt.find?_eq_of_isSome hctor]
  cases hfc : fe₁.find? ctor with
  | none => rfl
  | some ci =>
    cases ci with
    | ctorInfo cvj _ cnF =>
      dsimp only
      have hty : constsResolveFP fe₁ cvj.type = true := hExt.closed₁.find?_type hfc
      have hfn := constsResolveFP_getAppFn (constsResolveFP_piResult hty)
      cases hget : (cvj.type.piResult).getAppFn with
      | const T us =>
        rw [hget] at hfn
        dsimp only
        rw [hExt.find?_eq_of_isSome hfn]
      | _ => rfl
    | _ => rfl

private theorem recRuleBits_ext {fe₁ fe₂ : FEnv md} (hExt : ClosedExt fe₁ fe₂)
    (recName : Key md) (rl : RecRule md) (hctor : (fe₁.find? rl.ctor).isSome = true) :
    recRuleBits fe₂.find? recName rl = recRuleBits fe₁.find? recName rl := by
  unfold recRuleBits
  rw [recRuleKOf_ext hExt hctor, recRuleEtaOf_ext hExt recName hctor]

private theorem sumRules_ext {fe₁ fe₂ : FEnv md} (hExt : ClosedExt fe₁ fe₂)
    (recName : Key md) (nP mI rP : Nat) (recTy : Expr md) :
    ∀ {ctors : List (ConstantVal md × Nat)} {rhss : List (Expr md)},
      (∀ c ∈ ctors, (fe₁.find? c.1.name).isSome = true) →
      sumRules fe₂.find? recName nP mI rP recTy ctors rhss =
        sumRules fe₁.find? recName nP mI rP recTy ctors rhss
  | c :: cs, rhs :: rhss, hctors => by
    unfold sumRules
    rw [recRuleBits_ext hExt recName _ (hctors c List.mem_cons_self),
      sumRules_ext hExt recName nP mI rP recTy
        (fun x hx => hctors x (List.mem_cons_of_mem c hx))]
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl

/-- `nestedRuleSyn` pins extracted from a `fe₁`-resolving recursor type already resolve
in `fe₁`, hence also in any closed extension `fe₂`. -/
theorem nestedRuleSyn_ext {fe₁ fe₂ : FEnv md} (hExt : ClosedExt fe₁ fe₂)
    (lps : List LevelParam) {tyA : Expr md} (hty : constsResolveFP fe₁ tyA = true)
    (mI rP cnP : Nat) :
    nestedRuleSyn (structWalkersC.resolve fe₂) lps tyA mI rP cnP =
      nestedRuleSyn (structWalkersC.resolve fe₁) lps tyA mI rP cnP := by
  unfold nestedRuleSyn
  split
  · cases hsp : tyA.stripPis mI with
    | none => rfl
    | some q =>
      obtain ⟨pre, body⟩ := q
      cases body with
      | forallE dom rest bm =>
        dsimp only
        have hbody := (crfp_stripPis hsp hty).2
        simp only [constsResolveFP_forallE, Bool.and_eq_true] at hbody
        cases hfn : dom.getAppFn with
        | const D lvls =>
          dsimp only
          have hpins : ∀ p ∈ (dom.getAppArgs.take cnP).map (Expr.lowerBVars (mI - rP) 0),
              structWalkersC.resolve fe₂ p = structWalkersC.resolve fe₁ p := by
            intro p hp
            rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
            have haCl : constsResolveFP fe₁ a = true :=
              constsResolveFP_getAppArgs hbody.1 a (List.mem_of_mem_take ha)
            have hpCl₁ : constsResolveFP fe₁ (a.lowerBVars (mI - rP) 0) = true := by
              rw [crfp_lowerBVars]; exact haCl
            have hpCl₂ : constsResolveFP fe₂ (a.lowerBVars (mI - rP) 0) = true :=
              hExt.constsResolveFP_mono hpCl₁
            simp only [structWalkersC]
            rw [← crfp_eq_constsResolveFC, ← crfp_eq_constsResolveFC, hpCl₁, hpCl₂]
          have hall :
              ((dom.getAppArgs.take cnP).map (Expr.lowerBVars (mI - rP) 0)).all
                (fun p => !p.hasFvar && p.looseBVarsBounded rP &&
                  structWalkersC.resolve fe₂ p && p.allLevelParamsDefined lps) =
              ((dom.getAppArgs.take cnP).map (Expr.lowerBVars (mI - rP) 0)).all
                (fun p => !p.hasFvar && p.looseBVarsBounded rP &&
                  structWalkersC.resolve fe₁ p && p.allLevelParamsDefined lps) := by
            apply list_all_congr
            intro p hp
            rw [hpins p hp]
          rw [hall]
        | _ => rfl
      | _ => rfl
  · rfl

/-- `auxRuleFireR` agrees between `fe₁` and any closed extension `fe₂` when `cv.type`
resolves in `fe₁`. -/
theorem auxRuleFireR_ext {fe₁ fe₂ : FEnv md} (hExt : ClosedExt fe₁ fe₂)
    {cv : ConstantVal md} (hty : constsResolveFP fe₁ cv.type = true) (mI rP nPc : Nat) :
    auxRuleFireR (structWalkersC.resolve fe₂) cv mI rP nPc =
      auxRuleFireR (structWalkersC.resolve fe₁) cv mI rP nPc := by
  unfold auxRuleFireR
  rw [nestedRuleSyn_ext hExt cv.levelParams hty mI rP nPc]

/-- **Stored recursor rules closed-extension invariance (`tgtStoredRules_ext`)**:
both the K/η rescue bits (`sumRules`) and the nested firing pins (`auxRuleFireR`)
agree identically between `fe₁` and `fe₂`. -/
theorem tgtStoredRules_ext {fe₁ fe₂ : FEnv md} (hExt : ClosedExt fe₁ fe₂)
    {cv : ConstantVal md} (hty : constsResolveFP fe₁ cv.type = true)
    (mI rP : Nat) {M : TargetMajor md}
    (hctors : ∀ c ∈ M.ctors, (fe₁.find? c.1.name).isSome = true)
    (rhss : List (Expr md)) :
    tgtStoredRules fe₂.find? (structWalkersC.resolve fe₂) cv mI rP M rhss =
      tgtStoredRules fe₁.find? (structWalkersC.resolve fe₁) cv mI rP M rhss := by
  unfold tgtStoredRules
  rw [sumRules_ext hExt cv.name M.nPc mI rP cv.type hctors]
  cases M.member with
  | some _ => rfl
  | none =>
    dsimp only
    rw [auxRuleFireR_ext hExt hty mI rP M.nPc]

/-- **Block recursor records closed-extension invariance (`blockRecInfosT_ext`)**:
`blockRecInfosT` produces the bit-identical `List (ConstantInfo md)` on `fe₂` as on `fe₁`. -/
theorem blockRecInfosT_ext {fe₁ fe₂ : FEnv md} (hExt : ClosedExt fe₁ fe₂)
    (p : BlockShape md) :
    ∀ (m : Nat) {out : List (ConstantVal md × TargetMajor md × List (Expr md))},
      (∀ x ∈ out, constsResolveFP fe₁ x.1.type = true ∧
        ∀ c ∈ x.2.1.ctors, (fe₁.find? c.1.name).isSome = true) →
      blockRecInfosT fe₂.find? (structWalkersC.resolve fe₂) p m out =
        blockRecInfosT fe₁.find? (structWalkersC.resolve fe₁) p m out
  | _, [], _ => rfl
  | m, (cv, M, rhss) :: rest, hout => by
    unfold blockRecInfosT
    have hx := hout (cv, M, rhss) List.mem_cons_self
    rw [tgtStoredRules_ext hExt hx.1 (p.majorIdxAt m) (p.rulePrefixAt m) hx.2 rhss,
      blockRecInfosT_ext hExt p (m + 1) (fun y hy => hout y (List.mem_cons_of_mem _ hy))]

private theorem blockRecInfosT_map_name (find? : Key md → Option (ConstantInfo md))
    (resolves : Expr md → Bool) (p : BlockShape md) :
    ∀ (m : Nat) (out : List (ConstantVal md × TargetMajor md × List (Expr md))),
      (blockRecInfosT find? resolves p m out).map (·.name) = out.map (·.1.name)
  | _, [] => rfl
  | m, (cv, M, rhss) :: rest => by
    simp only [blockRecInfosT, List.map_cons]
    rw [blockRecInfosT_map_name find? resolves p (m + 1) rest]; rfl

end StoredRulesExt

/-! ## Section 5: `checkBlockTablesF_ext` -/

section BlockTablesExt

/-- Single projection-table installation invariance: when `fe₂` extends `fe₁`'s lookups
and agrees on `projTableName T` and `projFnName T j`, `checkStructProjTableF` pushes
the identical `.projInfo tbl` onto both environments without touching `CState`. -/
theorem checkStructProjTableF_ext {fe₁ fe₂ fe₁' : FEnv md}
    (hext : ∀ k ci, fe₁.find? k = some ci → fe₂.find? k = some ci)
    {T C : Key md} {lps : List LevelParam} {nP nF : Nat}
    {resSort : Level} {guards : List Level} {off : Nat} {cvCa : ConstantVal md}
    {s s' : CState md}
    (hTblEq : fe₂.find? (projTableName T) = fe₁.find? (projTableName T))
    (hFnEq : ∀ j, fe₂.find? (projFnName T j) = fe₁.find? (projFnName T j))
    (hrun : checkStructProjTableF (m := CheckCM md) structWalkersC T C lps nP nF resSort
        guards off cvCa fe₁ s = .ok (fe₁', s')) :
    s' = s ∧
    ∃ tbl : ProjTable md,
      fe₁' = fe₁.push (.projInfo tbl) ∧
      checkStructProjTableF (m := CheckCM md) structWalkersC T C lps nP nF resSort
        guards off cvCa fe₂ s = .ok (fe₂.push (.projInfo tbl), s) ∧
      tbl.structName = T := by
  unfold checkStructProjTableF at hrun ⊢
  obtain ⟨bodies, s₁, hbod, h1⟩ := cm_bind_ok hrun
  obtain ⟨hbodEq, rfl⟩ := cm_unwrapOr_ok hbod
  have ⟨hscope, h2⟩ := cm_unless_throw_ok h1
  have ⟨hfn, h3⟩ := cm_unless_throw_ok h2
  have ⟨htbl, h4⟩ := cm_unless_throw_ok h3
  obtain ⟨rfl, rfl⟩ := cm_pure_ok h4
  have hscope₂ : bodies.size = nF ∧
      bodies.all (fun b => !b.hasFvar && b.allLevelParamsDefined lps &&
        structWalkersC.resolve fe₂ b && b.looseBVarsBounded (nP + 1)) = true := by
    refine ⟨hscope.1, ?_⟩
    rw [Array.all_eq_true_iff_forall_mem] at hscope ⊢
    intro b hb
    have hb1 := hscope.2 b hb
    simp only [Bool.and_eq_true] at hb1 ⊢
    refine ⟨⟨⟨hb1.1.1.1, hb1.1.1.2⟩, ?_⟩, hb1.2⟩
    simp only [structWalkersC] at hb1 ⊢
    rw [← crfp_eq_constsResolveFC] at hb1 ⊢
    exact constsResolveFP_mono hext hb1.1.2
  have hfn₂ : (List.range nF).all (fun j => (fe₂.find? (projFnName T j)).isNone) = true := by
    rw [List.all_eq_true] at hfn ⊢
    intro j hj
    rw [hFnEq j]
    exact hfn j hj
  have htbl₂ : (fe₂.find? (projTableName T)).isNone = true := by
    rw [hTblEq]; exact htbl
  refine ⟨rfl, ⟨T, lps, nP, C, nF, resSort, bodies, guards, off⟩, rfl, ?_, rfl⟩
  refine cm_bind_step hbod ?_
  rw [if_pos hscope₂, if_pos hfn₂, if_pos htbl₂]; rfl

/-- **Projection-table stage closed-extension invariance (`checkBlockTablesF_ext`)**:
transports `checkBlockTablesF` from `fe₁` to `fe₂`, pushing the identical list
`L_tbl` of `.projInfo` entries onto both environments with unchanged `CState` and
preserved lookup extension. -/
theorem checkBlockTablesF_ext (p : BlockShape md) :
    ∀ {xs : List (MemberShape md × List (ConstantVal md × Nat) × List (List Level))}
      {fe₁ fe₂ fe₁' : FEnv md} {s s' : CState md},
      (∀ k ci, fe₁.find? k = some ci → fe₂.find? k = some ci) →
      (∀ (k : Key md) (c : Nat) (ci : ConstantInfo md),
        fe₁.mergedIdxGet? k = some (c, ci) → c < fe₁.visibleBelow) →
      (∀ (k : Key md) (c : Nat) (ci : ConstantInfo md),
        fe₂.mergedIdxGet? k = some (c, ci) → c < fe₂.visibleBelow) →
      (∀ x ∈ xs, fe₂.find? (projTableName x.1.cvT.name) = fe₁.find? (projTableName x.1.cvT.name)) →
      (∀ x ∈ xs, ∀ j, fe₂.find? (projFnName x.1.cvT.name j) = fe₁.find? (projFnName x.1.cvT.name j)) →
      checkBlockTablesF (m := CheckCM md) structWalkersC p xs fe₁ s = .ok (fe₁', s') →
      s' = s ∧
      ∃ L_tbl : List (ConstantInfo md),
        fe₁' = FEnv.pushAll L_tbl fe₁ ∧
        checkBlockTablesF (m := CheckCM md) structWalkersC p xs fe₂ s =
          .ok (FEnv.pushAll L_tbl fe₂, s) ∧
        (∀ k ci, fe₁'.find? k = some ci → (FEnv.pushAll L_tbl fe₂).find? k = some ci)
  | [], fe₁, fe₂, fe₁', s, s', hext, _, _, _, _, hrun => by
    unfold checkBlockTablesF at hrun ⊢
    obtain ⟨rfl, rfl⟩ := cm_pure_ok hrun
    exact ⟨rfl, [], rfl, rfl, hext⟩
  | (ms, ctorsA, sortss) :: rest, fe₁, fe₂, fe₁', s, s', hext, hb₁, hb₂, hTblEq, hFnEq, hrun => by
    unfold checkBlockTablesF at hrun ⊢
    obtain ⟨feMid₁, s₁, hstep, hrest⟩ := cm_bind_ok hrun
    have hstepRes : s₁ = s ∧ ∃ L₁ : List (ConstantInfo md),
        feMid₁ = FEnv.pushAll L₁ fe₁ ∧
        (match ctorsA, sortss with
         | [cA], [sorts] =>
           if ms.nIdx == 0 then
             checkStructProjTableF (m := CheckCM md) structWalkersC ms.cvT.name cA.1.name
               p.lps p.nP cA.2 p.resSort (structProjGuards cA.1.type p.nP cA.2 sorts) 1 cA.1 fe₂
           else pure fe₂
         | _, _ => pure fe₂) s = .ok (FEnv.pushAll L₁ fe₂, s) := by
      cases ctorsA with
      | nil =>
        obtain ⟨rfl, rfl⟩ := cm_pure_ok hstep
        exact ⟨rfl, [], rfl, rfl⟩
      | cons cA ctorsTail =>
        cases ctorsTail with
        | cons _ _ =>
          obtain ⟨rfl, rfl⟩ := cm_pure_ok hstep
          exact ⟨rfl, [], rfl, rfl⟩
        | nil =>
          cases sortss with
          | nil =>
            obtain ⟨rfl, rfl⟩ := cm_pure_ok hstep
            exact ⟨rfl, [], rfl, rfl⟩
          | cons sorts sortsTail =>
            cases sortsTail with
            | cons _ _ =>
              obtain ⟨rfl, rfl⟩ := cm_pure_ok hstep
              exact ⟨rfl, [], rfl, rfl⟩
            | nil =>
              dsimp only at hstep ⊢
              by_cases hidx : (ms.nIdx == 0) = true
              · simp only [hidx, ↓reduceIte] at hstep ⊢
                obtain ⟨hs1, tbl, hpush1, hstep₂, _⟩ :=
                  checkStructProjTableF_ext hext
                    (hTblEq (ms, [cA], [sorts]) List.mem_cons_self)
                    (hFnEq (ms, [cA], [sorts]) List.mem_cons_self) hstep
                exact ⟨hs1, [.projInfo tbl], hpush1, hstep₂⟩
              · simp only [hidx, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
                obtain ⟨rfl, rfl⟩ := cm_pure_ok hstep
                exact ⟨rfl, [], rfl, rfl⟩
    obtain ⟨hs1, L₁, hfeMid₁, hstep₂⟩ := hstepRes
    subst hs1
    subst hfeMid₁
    have hextMid := find?_pushAll_ext_both (L := L₁) hb₁ hb₂ hext
    have hb₁Mid := idxB_pushAll L₁ hb₁
    have hb₂Mid := idxB_pushAll L₁ hb₂
    have hTblEqMid : ∀ x ∈ rest,
        (FEnv.pushAll L₁ fe₂).find? (projTableName x.1.cvT.name) =
        (FEnv.pushAll L₁ fe₁).find? (projTableName x.1.cvT.name) :=
      fun x hx => find?_pushAll_eq_of_eq L₁ hb₁ hb₂ (hTblEq x (List.mem_cons_of_mem _ hx))
    have hFnEqMid : ∀ x ∈ rest, ∀ j,
        (FEnv.pushAll L₁ fe₂).find? (projFnName x.1.cvT.name j) =
        (FEnv.pushAll L₁ fe₁).find? (projFnName x.1.cvT.name j) :=
      fun x hx j => find?_pushAll_eq_of_eq L₁ hb₁ hb₂ (hFnEq x (List.mem_cons_of_mem _ hx) j)
    obtain ⟨hs', L₂, hfe₁', hrest₂, hext'⟩ :=
      checkBlockTablesF_ext p hextMid hb₁Mid hb₂Mid hTblEqMid hFnEqMid hrest
    refine ⟨hs', L₁ ++ L₂, ?_, ?_, ?_⟩
    · rw [pushAll_append]; exact hfe₁'
    · rw [pushAll_append]
      exact cm_bind_step hstep₂ hrest₂
    · rw [pushAll_append]; exact hext'

end BlockTablesExt

/-! ## Section 6: `checkBlockTailC_ext` and `checkBlockS_ext` -/

section BlockTailAndSExt

private def sumCtorInfosOf (nP : Nat) : List (ConstantVal md × Nat) → List (ConstantInfo md)
  | [] => []
  | c :: cs => .ctorInfo c.1 nP c.2 :: sumCtorInfosOf nP cs

private def blockCtorInfosOf (nP : Nat) :
    List (List (ConstantVal md × Nat)) → List (ConstantInfo md)
  | [] => []
  | cs :: rest => sumCtorInfosOf nP cs ++ blockCtorInfosOf nP rest

private theorem consSumCtorsF_eq_pushAll (nP : Nat) :
    ∀ (cs : List (ConstantVal md × Nat)) (fe : FEnv md),
      consSumCtorsF nP cs fe = FEnv.pushAll (sumCtorInfosOf nP cs) fe
  | [], _ => rfl
  | c :: cs, fe => by
    simp only [consSumCtorsF, sumCtorInfosOf, FEnv.pushAll]
    exact consSumCtorsF_eq_pushAll nP cs _

private theorem consBlockCtorsF_eq_pushAll (nP : Nat) :
    ∀ (css : List (List (ConstantVal md × Nat))) (fe : FEnv md),
      consBlockCtorsF nP css fe = FEnv.pushAll (blockCtorInfosOf nP css) fe
  | [], _ => rfl
  | cs :: rest, fe => by
    simp only [consBlockCtorsF, blockCtorInfosOf, pushAll_append]
    rw [consSumCtorsF_eq_pushAll, consBlockCtorsF_eq_pushAll]

private theorem sumCtorInfosOf_mem (nP : Nat) :
    ∀ (cs : List (ConstantVal md × Nat)) {ci : ConstantInfo md},
      ci ∈ sumCtorInfosOf nP cs → ∃ c ∈ cs, ci = .ctorInfo c.1 nP c.2
  | [], _, h => nomatch h
  | c :: cs, ci, h => by
    simp only [sumCtorInfosOf, List.mem_cons] at h
    rcases h with rfl | hrest
    · exact ⟨c, List.mem_cons_self, rfl⟩
    · obtain ⟨c', hc', heq⟩ := sumCtorInfosOf_mem nP cs hrest
      exact ⟨c', List.mem_cons_of_mem c hc', heq⟩

private theorem blockCtorInfosOf_mem (nP : Nat) :
    ∀ (css : List (List (ConstantVal md × Nat))) {ci : ConstantInfo md},
      ci ∈ blockCtorInfosOf nP css → ∃ cs ∈ css, ∃ c ∈ cs, ci = .ctorInfo c.1 nP c.2
  | [], _, h => nomatch h
  | cs :: rest, ci, h => by
    simp only [blockCtorInfosOf, List.mem_append] at h
    rcases h with h1 | h2
    · obtain ⟨c, hc, heq⟩ := sumCtorInfosOf_mem nP cs h1
      exact ⟨cs, List.mem_cons_self, c, hc, heq⟩
    · obtain ⟨ds, hds, c, hc, heq⟩ := blockCtorInfosOf_mem nP rest h2
      exact ⟨ds, List.mem_cons_of_mem cs hds, c, hc, heq⟩

private theorem mem_sumCtorInfosOf (nP : Nat) :
    ∀ {cs : List (ConstantVal md × Nat)} {c : ConstantVal md × Nat},
      c ∈ cs → .ctorInfo c.1 nP c.2 ∈ sumCtorInfosOf nP cs
  | [], _, h => nomatch h
  | c₀ :: cs, c, h => by
    simp only [sumCtorInfosOf, List.mem_cons]
    rcases List.mem_cons.mp h with rfl | hrest
    · exact Or.inl rfl
    · exact Or.inr (mem_sumCtorInfosOf nP hrest)

private theorem mem_blockCtorInfosOf (nP : Nat) :
    ∀ {css : List (List (ConstantVal md × Nat))} {cs : List (ConstantVal md × Nat)}
      {c : ConstantVal md × Nat},
      cs ∈ css → c ∈ cs → .ctorInfo c.1 nP c.2 ∈ blockCtorInfosOf nP css
  | [], _, _, h, _ => nomatch h
  | cs₀ :: rest, cs, c, hcs, hc => by
    simp only [blockCtorInfosOf, List.mem_append]
    rcases List.mem_cons.mp hcs with rfl | hrest
    · exact Or.inl (mem_sumCtorInfosOf nP hc)
    · exact Or.inr (mem_blockCtorInfosOf nP hrest hc)

/-- **Uniform block tail closed-extension invariance (`checkBlockTailC_ext`)**:
given a `BlockPass` `q₁` whose formers (`L_inds`) were pushed onto both `fe₀₁` and `fe₀₂`
producing closed-extended `q₁.env₁` and `fe₁₂`, transports `checkBlockTailC` from
`(fe₀₁, q₁)` to `(fe₀₂, { q₁ with env₁ := fe₁₂ })` with identical `CState`, identical
pushed constant list `L_tail`, identical `newConstsC`, preserved `StateClosed`, and
preserved lookup extension. -/
theorem checkBlockTailC_ext {mode : CheckMode} {fe₀₁ fe₀₂ fe₁₂ : FEnv md}
    (hKnot : ∀ {fe₁ fe₂ : FEnv md}, ClosedExt fe₁ fe₂ → KnotExtAt mode fe₁ fe₂ checkFuel)
    {block : List (ConstantInfo md)} {q₁ : BlockPass md (FEnv md)}
    {L_inds : List (ConstantInfo md)} {fe'₁ : FEnv md} {s s' : CState md}
    (hInds1 : q₁.env₁ = FEnv.pushAll L_inds fe₀₁)
    (hInds2 : fe₁₂ = FEnv.pushAll L_inds fe₀₂)
    (hb₀₁ : ∀ (k : Key md) (c : Nat) (ci : ConstantInfo md),
      fe₀₁.mergedIdxGet? k = some (c, ci) → c < fe₀₁.visibleBelow)
    (hb₀₂ : ∀ (k : Key md) (c : Nat) (ci : ConstantInfo md),
      fe₀₂.mergedIdxGet? k = some (c, ci) → c < fe₀₂.visibleBelow)
    (hIndsFresh₂ : ∀ c ∈ L_inds, fe₀₂.find? c.name = none)
    (hExt₁ : ClosedExt q₁.env₁ fe₁₂)
    (hExt₂ : ClosedExt (consBlockCtorsF q₁.p.nP q₁.ctorsAs q₁.env₁)
      (consBlockCtorsF q₁.p.nP q₁.ctorsAs fe₁₂))
    (hMembers : ∀ n ∈ q₁.p.memberNames, (q₁.env₁.find? n).isSome = true)
    (hCvTas : ∀ cvTa ∈ q₁.cvTas, constsResolveFP q₁.env₁ cvTa.type = true)
    (hCtorsFresh₂ : ∀ cs ∈ q₁.ctorsAs, ∀ c ∈ cs, fe₁₂.find? c.1.name = none)
    (hCls : ∀ M ∈ q₁.cls,
      (q₁.env₁.find? M.ind).isSome = true ∧
      (∀ x ∈ M.pfvs, constsResolveFP q₁.env₁ x = true) ∧
      (∀ d ∈ M.ds, constsResolveFP q₁.env₁ d = true) ∧
      (∀ c ∈ M.ctors, (q₁.env₁.find? c.1.name).isSome = true ∨ ∃ cs ∈ q₁.ctorsAs, c ∈ cs))
    (hTbl : ∀ e ∈ q₁.tbl.toList,
      constsResolveFP q₁.env₁ e.ty = true ∧ ∀ d ∈ e.ds, constsResolveFP q₁.env₁ d = true)
    (hRecsFresh₂ : ∀ rc ∈ q₁.p.recs,
      (consBlockCtorsF q₁.p.nP q₁.ctorsAs fe₁₂).find? rc.cvR.name = none)
    (hRecsProjTable : ∀ rc ∈ q₁.p.recs,
      (consBlockCtorsF q₁.p.nP q₁.ctorsAs fe₁₂).find? (projTableName rc.cvR.name) =
      (consBlockCtorsF q₁.p.nP q₁.ctorsAs q₁.env₁).find? (projTableName rc.cvR.name))
    (hRecsProjFn : ∀ rc ∈ q₁.p.recs, ∀ j,
      (consBlockCtorsF q₁.p.nP q₁.ctorsAs fe₁₂).find? (projFnName rc.cvR.name j) =
      (consBlockCtorsF q₁.p.nP q₁.ctorsAs q₁.env₁).find? (projFnName rc.cvR.name j))
    (hRecsTyRes : ∀ rc ∈ q₁.p.recs,
      constsResolveFP (consBlockCtorsF q₁.p.nP q₁.ctorsAs q₁.env₁) rc.cvR.type = true)
    (hRecsRuleRes : ∀ rc ∈ q₁.p.recs, ∀ rl ∈ rc.rules,
      ∀ feR : FEnv md,
        (∀ k ci, (consBlockCtorsF q₁.p.nP q₁.ctorsAs q₁.env₁).find? k = some ci →
          feR.find? k = some ci) →
        (∀ rc' ∈ q₁.p.recs, (feR.find? rc'.cvR.name).isSome = true) →
        constsResolveFP feR rl.rhs = true)
    (hs : StateClosed q₁.env₁ s)
    (hrun : checkBlockTailC mode block fe₀₁ q₁ s = .ok (fe'₁, s')) :
    ∃ L_tail : List (ConstantInfo md),
      fe'₁ = FEnv.pushAll L_tail q₁.env₁ ∧
      checkBlockTailC mode block fe₀₂ { q₁ with env₁ := fe₁₂ } s =
        .ok (FEnv.pushAll L_tail fe₁₂, s') ∧
      fe'₁ = FEnv.pushAll (L_inds ++ L_tail) fe₀₁ ∧
      FEnv.pushAll L_tail fe₁₂ = FEnv.pushAll (L_inds ++ L_tail) fe₀₂ ∧
      newConstsC fe₀₁ fe'₁ = newConstsC fe₀₂ (FEnv.pushAll L_tail fe₁₂) ∧
      StateClosed fe'₁ s' ∧
      (∀ k ci, fe'₁.find? k = some ci → (FEnv.pushAll L_tail fe₁₂).find? k = some ci) ∧
      (∀ (k : Key md) (c : Nat) (ci : ConstantInfo md),
        fe'₁.mergedIdxGet? k = some (c, ci) → c < fe'₁.visibleBelow) ∧
      (∀ (k : Key md) (c : Nat) (ci : ConstantInfo md),
        (FEnv.pushAll L_tail fe₁₂).mergedIdxGet? k = some (c, ci) →
          c < (FEnv.pushAll L_tail fe₁₂).visibleBelow) := by
  have ih₁ := hKnot hExt₁
  have hb₁₁ : IdxB q₁.env₁ := by rw [hInds1]; exact idxB_pushAll L_inds hb₀₁
  have hb₁₂ : IdxB fe₁₂ := by rw [hInds2]; exact idxB_pushAll L_inds hb₀₂
  let p := q₁.p
  let L_ctors := blockCtorInfosOf p.nP q₁.ctorsAs
  let fe₂₁ := consBlockCtorsF p.nP q₁.ctorsAs q₁.env₁
  let fe₂₂ := consBlockCtorsF p.nP q₁.ctorsAs fe₁₂
  have hfe₂₁Eq : fe₂₁ = FEnv.pushAll L_ctors q₁.env₁ :=
    consBlockCtorsF_eq_pushAll p.nP q₁.ctorsAs q₁.env₁
  have hfe₂₂Eq : fe₂₂ = FEnv.pushAll L_ctors fe₁₂ :=
    consBlockCtorsF_eq_pushAll p.nP q₁.ctorsAs fe₁₂
  have hb₂₁ : IdxB fe₂₁ := by rw [hfe₂₁Eq]; exact idxB_pushAll L_ctors hb₁₁
  have hb₂₂ : IdxB fe₂₂ := by rw [hfe₂₂Eq]; exact idxB_pushAll L_ctors hb₁₂
  have hCtorsFreshL₂ : ∀ ci ∈ L_ctors, fe₁₂.find? ci.name = none := by
    intro ci hci
    obtain ⟨cs, hcs, c, hc, rfl⟩ := blockCtorInfosOf_mem p.nP q₁.ctorsAs hci
    exact hCtorsFresh₂ cs hcs c hc
  have hCtorsFreshL₁ : ∀ ci ∈ L_ctors, q₁.env₁.find? ci.name = none := by
    intro ci hci
    cases hf : q₁.env₁.find? ci.name with
    | none => rfl
    | some x =>
      have := hExt₁.ext _ _ hf
      rw [hCtorsFreshL₂ ci hci] at this; exact nomatch this
  have hExt12_1 : ∀ k ci, q₁.env₁.find? k = some ci → fe₂₁.find? k = some ci := by
    rw [hfe₂₁Eq]; exact find?_pushAll_ext_clean hb₁₁ hCtorsFreshL₁
  unfold checkBlockTailC at hrun ⊢
  dsimp only at hrun ⊢
  obtain ⟨_isorts, s₁, hidx, h1⟩ := cm_bind_ok hrun
  have ⟨hwf1, h2⟩ := cm_unless_throw_ok h1
  obtain ⟨_, s₂, hfl1, h3⟩ := cm_bind_ok h2
  obtain ⟨⟨out, feR₁, cvRis⟩, s₃, hgen, h4⟩ := cm_bind_ok h3
  obtain ⟨_, s₄, hstr, h5⟩ := cm_bind_ok h4
  obtain ⟨_, s₅, hfl2, h6⟩ := cm_bind_ok h5
  have ⟨hfresh, h7⟩ := cm_unless_throw_ok h6
  obtain ⟨fe'₁', s₆, htbls, h8⟩ := cm_bind_ok h7
  have ⟨hwf2, h9⟩ := cm_unless_throw_ok h8
  obtain ⟨rfl, rfl⟩ := cm_pure_ok h9
  have hfl1Eq : s₂ = s₁.flushed := (cm_pure_ok (a := ()) (s := s₁.flushed) hfl1).2.symm
  have hfl2Eq : s₅ = s₄.flushed := (cm_pure_ok (a := ()) (s := s₄.flushed) hfl2).2.symm
  -- Step 1: checkBlockIdxSortsF
  have hZipCv : ∀ x ∈ p.members.zip q₁.cvTas, constsResolveFP q₁.env₁ x.2.type = true := by
    intro x hx
    exact hCvTas x.2 (List.of_mem_zip hx).2
  obtain ⟨hidx₂, hs₁⟩ := checkBlockIdxSortsF_tail_ext ih₁ p.toBlockShape hZipCv hs hidx
  -- Step 2: newConstsWFC q.env₁ fe₂
  have hwf1₂ : newConstsWFC fe₁₂ fe₂₂ = true := by
    have hwf1' : newConstsWFC q₁.env₁ (FEnv.pushAll L_ctors q₁.env₁) = true := by
      rw [← hfe₂₁Eq]; exact hwf1
    rw [hfe₂₂Eq]
    exact newConstsWFC_pushAll_mono (by rw [← hfe₂₁Eq, ← hfe₂₂Eq]; exact hExt₂.ext) hwf1'
  -- Step 3: genRecCheck
  have hs₂ : StateClosed fe₂₁ s₂ := by rw [hfl1Eq]; exact stateClosed_flushed _ _
  have hCvTas₂ : ∀ cvTa ∈ q₁.cvTas, constsResolveFP fe₂₁ cvTa.type = true :=
    fun cvTa h => constsResolveFP_mono hExt12_1 (hCvTas cvTa h)
  have hTbl₂ : ∀ e ∈ q₁.tbl.toList,
      constsResolveFP fe₂₁ e.ty = true ∧ ∀ d ∈ e.ds, constsResolveFP fe₂₁ d = true := fun e he =>
    ⟨constsResolveFP_mono hExt12_1 (hTbl e he).1,
     fun d hd => constsResolveFP_mono hExt12_1 ((hTbl e he).2 d hd)⟩
  have hMs₂ : ∀ M ∈ q₁.cls, (fe₂₁.find? M.ind).isSome = true ∧
      (∀ x ∈ M.pfvs, constsResolveFP fe₂₁ x = true) ∧
      (∀ d ∈ M.ds, constsResolveFP fe₂₁ d = true) ∧
      (∀ c ∈ M.ctors, (fe₂₁.find? c.1.name).isSome = true) := by
    intro M hM
    obtain ⟨hInd, hPfvs, hDs, hCts⟩ := hCls M hM
    refine ⟨?_, fun x hx => constsResolveFP_mono hExt12_1 (hPfvs x hx),
      fun d hd => constsResolveFP_mono hExt12_1 (hDs d hd), ?_⟩
    · rw [hfe₂₁Eq]; exact find?_pushAll_isSome_old L_ctors hb₁₁ hInd
    · intro c hc
      rcases hCts c hc with hOld | ⟨cs, hcs, hcMem⟩
      · rw [hfe₂₁Eq]; exact find?_pushAll_isSome_old L_ctors hb₁₁ hOld
      · rw [hfe₂₁Eq]
        exact find?_pushAll_mem_isSome L_ctors hb₁₁ (c := .ctorInfo c.1 p.nP c.2)
          (mem_blockCtorInfosOf p.nP hcs hcMem)
  obtain ⟨bare, hfeR1Eq, hgen₂, hExtR, hbR₁, hbR₂, hExt2R, hRecsInR, hs₃, houtNames, houtProps⟩ :=
    genRecCheck_ext hKnot hExt₂ hb₂₁ hb₂₂ hCvTas₂ hTbl₂ hMs₂
      hRecsFresh₂ hRecsProjTable hRecsProjFn hRecsTyRes hs₂ hgen
  -- Step 4: streamRecsCheck
  have hStreamRuleRes : ∀ rc ∈ p.toBlockShape.recs, ∀ rl ∈ rc.rules,
      constsResolveFP feR₁ rl.rhs = true :=
    fun rc hrc rl hrl => hRecsRuleRes rc hrc rl hrl feR₁ hExt2R hRecsInR
  obtain ⟨hstr₂, hs₄⟩ := streamRecsCheck_ext hExtR (hKnot hExtR) p.toBlockShape q₁.auxList.length
    hStreamRuleRes (fun g hg => (houtProps g hg).2.2) hs₃ hstr
  -- Step 5: blockRecInfosT & newNamesFreshC
  let recInfos := blockRecInfosT fe₂₁.find? (structWalkersC.resolve fe₂₁) p.toBlockShape 0 out
  have hRecInfosEq :
      blockRecInfosT fe₂₂.find? (structWalkersC.resolve fe₂₂) p.toBlockShape 0 out = recInfos :=
    blockRecInfosT_ext hExt₂ p.toBlockShape 0 (fun x hx => ⟨(houtProps x hx).1, (houtProps x hx).2.1⟩)
  let fe₃₁ := FEnv.pushAll recInfos fe₂₁
  let fe₃₂ := FEnv.pushAll recInfos fe₂₂
  have hfe₃₁All : fe₃₁ = FEnv.pushAll (L_inds ++ L_ctors ++ recInfos) fe₀₁ := by
    simp only [fe₃₁, hfe₂₁Eq, hInds1, pushAll_append]
  have hfe₃₂All : fe₃₂ = FEnv.pushAll (L_inds ++ L_ctors ++ recInfos) fe₀₂ := by
    simp only [fe₃₂, hfe₂₂Eq, hInds2, pushAll_append]
  have hFreshAll₂ : ∀ c ∈ L_inds ++ L_ctors ++ recInfos, fe₀₂.find? c.name = none := by
    intro c hc
    rcases List.mem_append.mp hc with h12 | h3
    · rcases List.mem_append.mp h12 with h1' | h2'
      · exact hIndsFresh₂ c h1'
      · have hfr12 := hCtorsFreshL₂ c h2'
        rw [hInds2] at hfr12
        exact find?_none_of_pushAll_none hb₀₂ hfr12
    · have hnm : c.name ∈ p.recs.map (·.cvR.name) := by
        rw [← houtNames, ← blockRecInfosT_map_name fe₂₁.find? (structWalkersC.resolve fe₂₁) p.toBlockShape 0 out]
        exact List.mem_map.mpr ⟨c, h3, rfl⟩
      rcases List.mem_map.mp hnm with ⟨rc, hrc, hrcnm⟩
      have hfr22 : fe₂₂.find? c.name = none := by rw [← hrcnm]; exact hRecsFresh₂ rc hrc
      rw [hfe₂₂Eq, hInds2, ← pushAll_append] at hfr22
      exact find?_none_of_pushAll_none hb₀₂ hfr22
  have hfresh₂ : newNamesFreshC fe₀₂ fe₃₂ = true := by
    have hfresh' : newNamesFreshC fe₀₁ (FEnv.pushAll (L_inds ++ L_ctors ++ recInfos) fe₀₁) = true := by
      rw [← hfe₃₁All]; exact hfresh
    rw [hfe₃₂All]
    exact newNamesFreshC_pushAll_ext hFreshAll₂ hfresh'
  -- Step 6: checkBlockTablesF
  have hext3 : ∀ k ci, fe₃₁.find? k = some ci → fe₃₂.find? k = some ci :=
    find?_pushAll_ext_both hb₂₁ hb₂₂ hExt₂.ext
  have hb₃₁ : IdxB fe₃₁ := idxB_pushAll recInfos hb₂₁
  have hb₃₂ : IdxB fe₃₂ := idxB_pushAll recInfos hb₂₂
  have hTblEq3 : ∀ x ∈ p.members.zip (q₁.ctorsAs.zip q₁.sortsss),
      fe₃₂.find? (projTableName x.1.cvT.name) = fe₃₁.find? (projTableName x.1.cvT.name) := by
    intro x hx
    have hmem : x.1.cvT.name ∈ q₁.p.memberNames :=
      List.mem_map.mpr ⟨x.1, (List.of_mem_zip hx).1, rfl⟩
    have hin2 : (fe₂₁.find? x.1.cvT.name).isSome = true := by
      rw [hfe₂₁Eq]; exact find?_pushAll_isSome_old L_ctors hb₁₁ (hMembers _ hmem)
    exact find?_pushAll_eq_of_eq recInfos hb₂₁ hb₂₂ (hExt₂.projTable _ hin2)
  have hFnEq3 : ∀ x ∈ p.members.zip (q₁.ctorsAs.zip q₁.sortsss), ∀ j,
      fe₃₂.find? (projFnName x.1.cvT.name j) = fe₃₁.find? (projFnName x.1.cvT.name j) := by
    intro x hx j
    have hmem : x.1.cvT.name ∈ q₁.p.memberNames :=
      List.mem_map.mpr ⟨x.1, (List.of_mem_zip hx).1, rfl⟩
    have hin2 : (fe₂₁.find? x.1.cvT.name).isSome = true := by
      rw [hfe₂₁Eq]; exact find?_pushAll_isSome_old L_ctors hb₁₁ (hMembers _ hmem)
    exact find?_pushAll_eq_of_eq recInfos hb₂₁ hb₂₂ (hExt₂.projFn _ j hin2)
  obtain ⟨hs6, L_tbl, hfe'₁Eq, htbls₂, hextFinal⟩ :=
    checkBlockTablesF_ext p.toBlockShape hext3 hb₃₁ hb₃₂ hTblEq3 hFnEq3 htbls
  subst hs6
  -- Step 7: newConstsWFC fe₂ fe'
  have hfe'₁From2 : fe'₁' = FEnv.pushAll (recInfos ++ L_tbl) fe₂₁ := by
    rw [pushAll_append]; exact hfe'₁Eq
  have hfe'₂From2 : FEnv.pushAll L_tbl fe₃₂ = FEnv.pushAll (recInfos ++ L_tbl) fe₂₂ := by
    rw [pushAll_append]
  have hwf2₂ : newConstsWFC fe₂₂ (FEnv.pushAll L_tbl fe₃₂) = true := by
    rw [hfe'₂From2]
    rw [hfe'₁From2] at hwf2
    exact newConstsWFC_pushAll_mono (by rw [← hfe'₁From2, ← hfe'₂From2]; exact hextFinal) hwf2
  -- Assemble final result
  let L_tail := L_ctors ++ recInfos ++ L_tbl
  have hFinal1 : fe'₁' = FEnv.pushAll L_tail q₁.env₁ := by
    simp only [L_tail, pushAll_append, ← hfe₂₁Eq]; exact hfe'₁Eq
  have hFinal2 : FEnv.pushAll L_tbl fe₃₂ = FEnv.pushAll L_tail fe₁₂ := by
    simp only [L_tail, pushAll_append, ← hfe₂₂Eq, fe₃₂]
  have hAll1 : fe'₁' = FEnv.pushAll (L_inds ++ L_tail) fe₀₁ := by
    rw [pushAll_append, ← hInds1]; exact hFinal1
  have hAll2 : FEnv.pushAll L_tail fe₁₂ = FEnv.pushAll (L_inds ++ L_tail) fe₀₂ := by
    rw [hInds2, ← pushAll_append]
  have hNewEq : newConstsC fe₀₁ fe'₁' = newConstsC fe₀₂ (FEnv.pushAll L_tail fe₁₂) := by
    rw [hAll1, hAll2, newConstsC_pushAll, newConstsC_pushAll]
  have hsFinal : StateClosed fe'₁' s₆ := by
    rw [hfl2Eq]; exact stateClosed_flushed _ _
  refine ⟨L_tail, hFinal1, ?_, hAll1, hAll2, hNewEq, hsFinal,
    by rw [← hFinal2]; exact hextFinal,
    by rw [hFinal1]; exact idxB_pushAll L_tail hb₁₁,
    idxB_pushAll L_tail hb₁₂⟩
  refine cm_bind_step hidx₂ ?_
  rw [if_pos hwf1₂]
  refine cm_bind_step hfl1 (cm_bind_step hgen₂ (cm_bind_step hstr₂ (cm_bind_step hfl2 ?_)))
  have hfreshStep : newNamesFreshC fe₀₂
      (FEnv.pushAll (blockRecInfosT (consBlockCtorsF q₁.p.nP q₁.ctorsAs fe₁₂).find?
        (structWalkersC.resolve (consBlockCtorsF q₁.p.nP q₁.ctorsAs fe₁₂))
        q₁.p.toBlockShape 0 out) (consBlockCtorsF q₁.p.nP q₁.ctorsAs fe₁₂)) = true := by
    show newNamesFreshC fe₀₂ (FEnv.pushAll (blockRecInfosT fe₂₂.find? (structWalkersC.resolve fe₂₂) p.toBlockShape 0 out) fe₂₂) = true
    rw [hRecInfosEq]; exact hfresh₂
  rw [if_pos hfreshStep]
  have htbls₂' : checkBlockTablesF (m := CheckCM md) structWalkersC q₁.p.toBlockShape
      (q₁.p.members.zip (q₁.ctorsAs.zip q₁.sortsss))
      (FEnv.pushAll (blockRecInfosT (consBlockCtorsF q₁.p.nP q₁.ctorsAs fe₁₂).find?
        (structWalkersC.resolve (consBlockCtorsF q₁.p.nP q₁.ctorsAs fe₁₂))
        q₁.p.toBlockShape 0 out) (consBlockCtorsF q₁.p.nP q₁.ctorsAs fe₁₂)) s₆ =
      .ok (FEnv.pushAll L_tbl fe₃₂, s₆) := by
    show checkBlockTablesF (m := CheckCM md) structWalkersC p.toBlockShape (p.members.zip (q₁.ctorsAs.zip q₁.sortsss))
      (FEnv.pushAll (blockRecInfosT fe₂₂.find? (structWalkersC.resolve fe₂₂) p.toBlockShape 0 out) fe₂₂) s₆ = _
    rw [hRecInfosEq]; exact htbls₂
  refine cm_bind_step htbls₂' ?_
  rw [if_pos hwf2₂, hFinal2]; rfl

/-- **Parameterized full uniform block closed-extension combinator (`checkBlockS_ext`)**:
glues `checkBlockPassS_ext` (Parts 1 + 2) and `checkBlockTailC_ext` (Part 3) into a
single end-to-end closed-extension theorem for `checkBlockS`. -/
theorem checkBlockS_ext {mode : CheckMode} {fe₀₁ fe₀₂ : FEnv md}
    (hKnot : ∀ {fe₁ fe₂ : FEnv md}, ClosedExt fe₁ fe₂ → KnotExtAt mode fe₁ fe₂ checkFuel)
    {block : List (ConstantInfo md)} {p₀ : BlockParts md} {fe'₁ : FEnv md} {s s' : CState md}
    (hb₀₁ : ∀ (k : Key md) (c : Nat) (ci : ConstantInfo md),
      fe₀₁.mergedIdxGet? k = some (c, ci) → c < fe₀₁.visibleBelow)
    (hb₀₂ : ∀ (k : Key md) (c : Nat) (ci : ConstantInfo md),
      fe₀₂.mergedIdxGet? k = some (c, ci) → c < fe₀₂.visibleBelow)
    (hPass : ∀ (q₁ : BlockPass md (FEnv md)) (s₁ : CState md),
      checkBlockPassS mode fe₀₁ p₀ (blockRawRec p₀) s.flushed = .ok (q₁, s₁) →
      ∃ (L_inds : List (ConstantInfo md)) (fe₁₂ : FEnv md),
        q₁.env₁ = FEnv.pushAll L_inds fe₀₁ ∧
        fe₁₂ = FEnv.pushAll L_inds fe₀₂ ∧
        (∀ c ∈ L_inds, fe₀₂.find? c.name = none) ∧
        checkBlockPassS mode fe₀₂ p₀ (blockRawRec p₀) s.flushed =
          .ok ({ q₁ with env₁ := fe₁₂ }, s₁) ∧
        ClosedExt q₁.env₁ fe₁₂ ∧
        StateClosed q₁.env₁ s₁ ∧
        ClosedExt (consBlockCtorsF q₁.p.nP q₁.ctorsAs q₁.env₁)
          (consBlockCtorsF q₁.p.nP q₁.ctorsAs fe₁₂) ∧
        (∀ n ∈ q₁.p.memberNames, (q₁.env₁.find? n).isSome = true) ∧
        (∀ cvTa ∈ q₁.cvTas, constsResolveFP q₁.env₁ cvTa.type = true) ∧
        (∀ cs ∈ q₁.ctorsAs, ∀ c ∈ cs, fe₁₂.find? c.1.name = none) ∧
        (∀ M ∈ q₁.cls,
          (q₁.env₁.find? M.ind).isSome = true ∧
          (∀ x ∈ M.pfvs, constsResolveFP q₁.env₁ x = true) ∧
          (∀ d ∈ M.ds, constsResolveFP q₁.env₁ d = true) ∧
          (∀ c ∈ M.ctors, (q₁.env₁.find? c.1.name).isSome = true ∨ ∃ cs ∈ q₁.ctorsAs, c ∈ cs)) ∧
        (∀ e ∈ q₁.tbl.toList,
          constsResolveFP q₁.env₁ e.ty = true ∧ ∀ d ∈ e.ds, constsResolveFP q₁.env₁ d = true) ∧
        (∀ rc ∈ q₁.p.recs,
          (consBlockCtorsF q₁.p.nP q₁.ctorsAs fe₁₂).find? rc.cvR.name = none) ∧
        (∀ rc ∈ q₁.p.recs,
          (consBlockCtorsF q₁.p.nP q₁.ctorsAs fe₁₂).find? (projTableName rc.cvR.name) =
          (consBlockCtorsF q₁.p.nP q₁.ctorsAs q₁.env₁).find? (projTableName rc.cvR.name)) ∧
        (∀ rc ∈ q₁.p.recs, ∀ j,
          (consBlockCtorsF q₁.p.nP q₁.ctorsAs fe₁₂).find? (projFnName rc.cvR.name j) =
          (consBlockCtorsF q₁.p.nP q₁.ctorsAs q₁.env₁).find? (projFnName rc.cvR.name j)) ∧
        (∀ rc ∈ q₁.p.recs,
          constsResolveFP (consBlockCtorsF q₁.p.nP q₁.ctorsAs q₁.env₁) rc.cvR.type = true) ∧
        (∀ rc ∈ q₁.p.recs, ∀ rl ∈ rc.rules,
          ∀ feR : FEnv md,
            (∀ k ci, (consBlockCtorsF q₁.p.nP q₁.ctorsAs q₁.env₁).find? k = some ci →
              feR.find? k = some ci) →
            (∀ rc' ∈ q₁.p.recs, (feR.find? rc'.cvR.name).isSome = true) →
            constsResolveFP feR rl.rhs = true))
    (hrun : checkBlockS mode fe₀₁ block p₀ s = .ok (fe'₁, s')) :
    ∃ L_all : List (ConstantInfo md),
      fe'₁ = FEnv.pushAll L_all fe₀₁ ∧
      checkBlockS mode fe₀₂ block p₀ s = .ok (FEnv.pushAll L_all fe₀₂, s') ∧
      newConstsC fe₀₁ fe'₁ = newConstsC fe₀₂ (FEnv.pushAll L_all fe₀₂) ∧
      StateClosed fe'₁ s' ∧
      (∀ k ci, fe'₁.find? k = some ci → (FEnv.pushAll L_all fe₀₂).find? k = some ci) ∧
      (∀ (k : Key md) (c : Nat) (ci : ConstantInfo md),
        fe'₁.mergedIdxGet? k = some (c, ci) → c < fe'₁.visibleBelow) ∧
      (∀ (k : Key md) (c : Nat) (ci : ConstantInfo md),
        (FEnv.pushAll L_all fe₀₂).mergedIdxGet? k = some (c, ci) →
          c < (FEnv.pushAll L_all fe₀₂).visibleBelow) := by
  unfold checkBlockS at hrun ⊢
  have ⟨h1, hr1⟩ := cm_unless_throw_ok hrun
  have ⟨h2, hr2⟩ := cm_unless_throw_ok hr1
  obtain ⟨_, s₀, hfl, hr3⟩ := cm_bind_ok hr2
  have hs₀ : s₀ = s.flushed := (cm_pure_ok (a := ()) (s := s.flushed) hfl).2.symm
  subst hs₀
  obtain ⟨q₁, s₁, hpass₁, htail₁⟩ := cm_bind_ok hr3
  obtain ⟨L_inds, fe₁₂, hInds1, hInds2, hIndsFresh₂, hpass₂, hExt₁, hs₁, hExt₂,
    hMembers, hCvTas, hCtorsFresh₂, hCls, hTbl,
    hRecsFresh₂, hRecsProjTable, hRecsProjFn, hRecsTyRes, hRecsRuleRes⟩ := hPass q₁ s₁ hpass₁
  obtain ⟨L_tail, _, htail₂, hAll1, hAll2, hNewEq, hs', hextFinal, hb'₁, hb'₂⟩ :=
    checkBlockTailC_ext hKnot hInds1 hInds2 hb₀₁ hb₀₂ hIndsFresh₂ hExt₁ hExt₂
      hMembers hCvTas hCtorsFresh₂ hCls hTbl
      hRecsFresh₂ hRecsProjTable hRecsProjFn hRecsTyRes hRecsRuleRes hs₁ htail₁
  refine ⟨L_inds ++ L_tail, hAll1, ?_, by rw [← hAll2]; exact hNewEq, hs',
    by rw [← hAll2]; exact hextFinal, hb'₁, by rw [← hAll2]; exact hb'₂⟩
  rw [if_pos h1, if_pos h2]
  exact cm_bind_step hfl (cm_bind_step hpass₂ (by rw [← hAll2]; exact htail₂))

end BlockTailAndSExt

end Ix.Kernel.Cached
