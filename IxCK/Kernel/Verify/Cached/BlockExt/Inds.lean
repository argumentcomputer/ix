module

public import IxCK.Kernel.Verify.Cached.KnotExt.Defs
public import IxCK.Kernel.Cached.CheckerC
public import IxCK.Kernel.Verify.Cached.BlockWFC
import all IxCK.Kernel.Verify.Cached.KnotExt.Defs
import IxCK.Kernel.Verify.EnvBound
import IxCK.Kernel.Verify.CheckerF

public section

/-!
# Closed-extension invariance of `checkBlockS`: Part 1 (ops, pushing, formers)

Foundation for closed-extension invariance of the cached uniform inductive
installer (`Ix.Kernel.Cached.checkBlockS`):

* `OpsExt`, `sharedOpsC_ext`, `blockOpsC_ext`: closed-extension result/state
  agreement and `constsResolveFP`/`StateClosed` preservation for `sharedOpsC`
  and `blockOpsC`, parameterized by `KnotExtAt mode fe₁ fe₂ checkFuel`;
* `IdxBounded`, `ClosedExt.pushAll_both`, `ClosedExt.push_both`,
  `ClosedExt.consBlockIndsF`, `ClosedExt.consBlockCtorsF`: extending a
  `ClosedExt` pair by pushing the same fresh constants onto both bounded
  indices;
* `indShapeOk_ext`, `indShapeOk_resolves`, `checkIndShape_ext`;
* `checkConstantValF_ext`, `checkConstantValC_ext`, `whnfTelescope_ext`,
  `checkSumTeleF_ext`, `checkBlockTeleF_ext`, `checkBlockTelesF_ext`,
  `checkBlockDomsAtF_ext`, `checkBlockAgreeF_ext`, `checkBlockIndsF_ext`;
* `exprWFC_ext`, `nestedFireWFC_ext`, `constWFC_ext`, `newConstsWFC_pushAll_eq`,
  `newNamesFreshC_pushAll_eq`, `flushC_ext`, `StateClosed.mono`.
-/

namespace Ix.Kernel.Cached

open Ix.Kernel

/-! ## General monadic and `constsResolveFP` helpers -/

private theorem bind_ext {fe₁ : FEnv md} {α β : Type} {P : α → Prop} {Q : β → Prop}
    {x₁ x₂ : (CheckCM md) α} {f₁ f₂ : α → (CheckCM md) β} {st : CState md}
    (hx : x₁ st = x₂ st ∧ ∀ a st₁, x₁ st = .ok (a, st₁) → P a ∧ StateClosed fe₁ st₁)
    (hf : ∀ a st₁, P a → StateClosed fe₁ st₁ →
      f₁ a st₁ = f₂ a st₁ ∧ ∀ b st₂, f₁ a st₁ = .ok (b, st₂) → Q b ∧ StateClosed fe₁ st₂) :
    (x₁ >>= f₁) st = (x₂ >>= f₂) st ∧
    (∀ b st₂, (x₁ >>= f₁) st = .ok (b, st₂) → Q b ∧ StateClosed fe₁ st₂) := by
  dsimp only [bind, StateT.bind, Except.bind]
  rw [← hx.1]
  cases h : x₁ st with
  | error e => exact ⟨rfl, fun _ _ hrun => nomatch hrun⟩
  | ok p =>
    obtain ⟨a, st₁⟩ := p
    obtain ⟨ha, hst₁⟩ := hx.2 a st₁ h
    exact hf a st₁ ha hst₁

private theorem bind_ext_state {fe₁ : FEnv md} {α β : Type} {Q : β → Prop}
    {x₁ x₂ : (CheckCM md) α} {f₁ f₂ : α → (CheckCM md) β} {st : CState md}
    (hx : x₁ st = x₂ st ∧ ∀ a st₁, x₁ st = .ok (a, st₁) → StateClosed fe₁ st₁)
    (hf : ∀ a st₁, StateClosed fe₁ st₁ →
      f₁ a st₁ = f₂ a st₁ ∧ ∀ b st₂, f₁ a st₁ = .ok (b, st₂) → Q b ∧ StateClosed fe₁ st₂) :
    (x₁ >>= f₁) st = (x₂ >>= f₂) st ∧
    (∀ b st₂, (x₁ >>= f₁) st = .ok (b, st₂) → Q b ∧ StateClosed fe₁ st₂) :=
  bind_ext (P := fun _ => True) ⟨hx.1, fun a st₁ h => ⟨trivial, hx.2 a st₁ h⟩⟩
    (fun a st₁ _ hst₁ => hf a st₁ hst₁)

private theorem pure_bind_ext {fe₁ : FEnv md} {α β : Type} {Q : β → Prop}
    {a : α} {f₁ f₂ : α → (CheckCM md) β} {st : CState md}
    (hf : f₁ a st = f₂ a st ∧ ∀ b st', f₁ a st = .ok (b, st') → Q b ∧ StateClosed fe₁ st') :
    (pure a >>= f₁) st = (pure a >>= f₂) st ∧
    (∀ b st', (pure a >>= f₁) st = .ok (b, st') → Q b ∧ StateClosed fe₁ st') :=
  hf

private theorem throw_bind_ext {fe₁ : FEnv md} {α β : Type} {Q : β → Prop}
    {e : CheckError md} {f₁ f₂ : α → (CheckCM md) β} {st : CState md} :
    ((throw e : (CheckCM md) α) >>= f₁) st = ((throw e : (CheckCM md) α) >>= f₂) st ∧
    (∀ b st', ((throw e : (CheckCM md) α) >>= f₁) st = .ok (b, st') →
      Q b ∧ StateClosed fe₁ st') :=
  ⟨rfl, fun _ _ h => nomatch h⟩

private theorem find?_name_eq {L : List (ConstantInfo md)} {k : Key md} {ci : ConstantInfo md}
    (hl : L.find? (fun c => c.name == k) = some ci) : ci.name = k := by
  have h := List.find?_some hl
  exact eq_of_beq h

private theorem isSome_mono_find? {fe₁ fe₂ : FEnv md}
    (hmono : ∀ k ci, fe₁.find? k = some ci → fe₂.find? k = some ci)
    {k : Key md} (h : (fe₁.find? k).isSome = true) :
    (fe₂.find? k).isSome = true := by
  cases hf : fe₁.find? k with
  | none => rw [hf] at h; exact nomatch h
  | some ci => rw [hmono k ci hf]; rfl

theorem constsResolveF_eq_FP (fe : FEnv md) : ∀ (e : Expr md),
    e.constsResolveF fe = constsResolveFP fe e
  | .bvar _ | .sort _ | .const _ _ => rfl
  | .lit (.natVal _) | .lit (.strVal _) => rfl
  | .fvar _ ty => constsResolveF_eq_FP fe ty
  | .app f a => by
    simp only [Expr.constsResolveF, constsResolveFP, constsResolveF_eq_FP fe f,
      constsResolveF_eq_FP fe a]
  | .lam ty body _ => by
    simp only [Expr.constsResolveF, constsResolveFP, constsResolveF_eq_FP fe ty,
      constsResolveF_eq_FP fe body]
  | .forallE ty body _ => by
    simp only [Expr.constsResolveF, constsResolveFP, constsResolveF_eq_FP fe ty,
      constsResolveF_eq_FP fe body]
  | .letE ty val body _ => by
    simp only [Expr.constsResolveF, constsResolveFP, constsResolveF_eq_FP fe ty,
      constsResolveF_eq_FP fe val, constsResolveF_eq_FP fe body]
  | .proj _ _ sub => by
    simp only [Expr.constsResolveF, constsResolveFP, constsResolveF_eq_FP fe sub]

theorem constsResolveFC_eq_FP (fe : FEnv md) (e : Expr md) :
    constsResolveFC fe e = constsResolveFP fe e := by
  rw [constsResolveFC_spec, constsResolveF_eq_FP]

theorem ClosedExt.constsResolveF_eq {fe₁ fe₂ : FEnv md} (h : ClosedExt fe₁ fe₂)
    {e : Expr md} (he : constsResolveFP fe₁ e = true) :
    e.constsResolveF fe₂ = e.constsResolveF fe₁ := by
  rw [constsResolveF_eq_FP, constsResolveF_eq_FP]
  exact h.constsResolveFP_eq he

theorem ClosedExt.constsResolveFC_eq {fe₁ fe₂ : FEnv md} (h : ClosedExt fe₁ fe₂)
    {e : Expr md} (he : constsResolveFP fe₁ e = true) :
    constsResolveFC fe₂ e = constsResolveFC fe₁ e := by
  rw [constsResolveFC_eq_FP, constsResolveFC_eq_FP]
  exact h.constsResolveFP_eq he

theorem constsResolveFP_fvarTypeD {fe : FEnv md} {e : Expr md}
    (h : constsResolveFP fe e = true) :
    constsResolveFP fe e.fvarTypeD = true := by
  cases e <;> exact h

theorem constsResolveFP_openPisAtFvars {fe : FEnv md} :
    ∀ {n i : Nat} {e body : Expr md} {fvs : List (Expr md)},
      constsResolveFP fe e = true →
      openPisAtFvars n e i = some (fvs, body) →
      (∀ fv ∈ fvs, constsResolveFP fe fv = true) ∧ constsResolveFP fe body = true
  | 0, _, e, body, fvs, he, hop => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hop)
    exact ⟨(fun _ hm => nomatch hm), he⟩
  | n + 1, i, e, body, fvs, he, hop => by
    cases e with
    | forallE dom b _ =>
      simp only [constsResolveFP_forallE, Bool.and_eq_true] at he
      unfold openPisAtFvars at hop
      dsimp only at hop
      cases hrec : openPisAtFvars n (b.instantiate1 (.fvar i dom)) (i + 1) with
      | none => rw [hrec] at hop; exact nomatch hop
      | some p =>
        obtain ⟨fvs', body'⟩ := p
        rw [hrec] at hop
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hop)
        have hinst : constsResolveFP fe (b.instantiate1 (.fvar i dom)) = true :=
          constsResolveFP_instantiate1 (v := .fvar i dom) he.1 0 he.2
        obtain ⟨hfvs', hbody'⟩ := constsResolveFP_openPisAtFvars hinst hrec
        refine ⟨fun x hx => ?_, hbody'⟩
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact he.1
        · exact hfvs' x hmem
    | _ => simp [openPisAtFvars] at hop

theorem constsResolveFP_closeTelescope {fe : FEnv md} :
    ∀ {bs : List (Expr md × BinderMeta)} {i : Nat} {body : Expr md},
      (∀ b ∈ bs, constsResolveFP fe b.1 = true) →
      constsResolveFP fe body = true →
      constsResolveFP fe (closeTelescope bs i body) = true
  | [], _, _, _, hbody => hbody
  | (dom, bm) :: bs, i, body, hbs, hbody => by
    unfold closeTelescope
    simp only [constsResolveFP_forallE, Bool.and_eq_true]
    refine ⟨hbs (dom, bm) List.mem_cons_self, ?_⟩
    exact constsResolveFP_abstract1 i 0
      (constsResolveFP_closeTelescope (fun b hb => hbs b (List.mem_cons_of_mem _ hb)) hbody)

theorem StateClosed.mono {fe₁ fe₂ : FEnv md}
    (hmono : ∀ k ci, fe₁.find? k = some ci → fe₂.find? k = some ci)
    {s : CState md} (hs : StateClosed fe₁ s) :
    StateClosed fe₂ s where
  constTyAt k r h := constsResolveFP_mono hmono (hs.constTyAt k r h)
  constValAt k r h := constsResolveFP_mono hmono (hs.constValAt k r h)
  ruleRhsAt k r h := constsResolveFP_mono hmono (hs.ruleRhsAt k r h)
  ruleBodyAt k r h := constsResolveFP_mono hmono (hs.ruleBodyAt k r h)
  whnfCoreC k r h := constsResolveFP_mono hmono (hs.whnfCoreC k r h)
  whnfCoreCheapC k r h := constsResolveFP_mono hmono (hs.whnfCoreCheapC k r h)
  whnfC k r h := constsResolveFP_mono hmono (hs.whnfC k r h)
  inferC k r h := constsResolveFP_mono hmono (hs.inferC k r h)
  inferIOC k r h := constsResolveFP_mono hmono (hs.inferIOC k r h)
  annotC k r h := constsResolveFP_mono hmono (hs.annotC k r h)
  instC k r h := constsResolveFP_mono hmono (hs.instC k r h)

theorem flushC_ext {fe₁ : FEnv md} {s : CState md} (hs : StateClosed fe₁ s) :
    (flushC : (CheckCM md) Unit) s = flushC s ∧
    (∀ u s', (flushC : (CheckCM md) Unit) s = .ok (u, s') → StateClosed fe₁ s') := by
  refine ⟨rfl, fun u s' hrun => ?_⟩
  unfold flushC at hrun
  dsimp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, Except.pure] at hrun
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
  exact hs.flushed

/-! ## Section 1: `OpsExt`, `sharedOpsC_ext`, and `blockOpsC_ext` -/

/-- Closed-extension result/state agreement and `constsResolveFP`/`StateClosed`
preservation for a pair of `CheckerOps` records over `CheckCM`. Quantifies over
arbitrary `env₁ env₂ : Env md` because `sharedOpsC` and `blockOpsC` ignore the
`Env` argument and read exclusively through their captured `FEnv`. -/
structure OpsExt (fe₁ : FEnv md) (ops₁ ops₂ : (CheckerOps md) (CheckCM md)) : Prop where
  annotate : ∀ (env₁ env₂ : Env md) (d : Nat) (e : Expr md) (s : CState md),
    constsResolveFP fe₁ e = true → StateClosed fe₁ s →
    ops₁.annotate env₁ d e s = ops₂.annotate env₂ d e s ∧
    (∀ r s', ops₁.annotate env₁ d e s = .ok (r, s') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s')
  inferType : ∀ (env₁ env₂ : Env md) (d : Nat) (e : Expr md) (s : CState md),
    constsResolveFP fe₁ e = true → StateClosed fe₁ s →
    ops₁.inferType env₁ d e s = ops₂.inferType env₂ d e s ∧
    (∀ r s', ops₁.inferType env₁ d e s = .ok (r, s') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s')
  isDefEq : ∀ (env₁ env₂ : Env md) (d : Nat) (a b : Expr md) (s : CState md),
    constsResolveFP fe₁ a = true → constsResolveFP fe₁ b = true → StateClosed fe₁ s →
    ops₁.isDefEq env₁ d a b s = ops₂.isDefEq env₂ d a b s ∧
    (∀ b' s', ops₁.isDefEq env₁ d a b s = .ok (b', s') →
      StateClosed fe₁ s')
  ensureSort : ∀ (env₁ env₂ : Env md) (d : Nat) (e : Expr md) (s : CState md),
    constsResolveFP fe₁ e = true → StateClosed fe₁ s →
    ops₁.ensureSort env₁ d e s = ops₂.ensureSort env₂ d e s ∧
    (∀ u s', ops₁.ensureSort env₁ d e s = .ok (u, s') →
      StateClosed fe₁ s')
  whnf : ∀ (env₁ env₂ : Env md) (d : Nat) (e : Expr md) (s : CState md),
    constsResolveFP fe₁ e = true → StateClosed fe₁ s →
    ops₁.whnf env₁ d e s = ops₂.whnf env₂ d e s ∧
    (∀ r s', ops₁.whnf env₁ d e s = .ok (r, s') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s')
  leqLevel : ∀ (u v : Level) (s : CState md),
    StateClosed fe₁ s →
    ops₁.leqLevel u v s = ops₂.leqLevel u v s ∧
    (∀ b s', ops₁.leqLevel u v s = .ok (b, s') →
      StateClosed fe₁ s')
  orElse : ∀ (x₁ x₂ : (CheckCM md) Bool) (k₁ k₂ : Option (CheckError md) → (CheckCM md) Unit)
    (s : CState md),
    StateClosed fe₁ s →
    (x₁ s = x₂ s ∧ ∀ b s', x₁ s = .ok (b, s') → StateClosed fe₁ s') →
    (∀ o s', StateClosed fe₁ s' →
      k₁ o s' = k₂ o s' ∧ ∀ u s'', k₁ o s' = .ok (u, s'') → StateClosed fe₁ s'') →
    ops₁.orElse x₁ k₁ s = ops₂.orElse x₂ k₂ s ∧
    (∀ u s', ops₁.orElse x₁ k₁ s = .ok (u, s') → StateClosed fe₁ s')

/-- `sharedOpsC` satisfies `OpsExt` from `KnotExtAt` at `checkFuel`. -/
theorem sharedOpsC_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (ih : KnotExtAt mode fe₁ fe₂ checkFuel) :
    OpsExt fe₁ (sharedOpsC mode fe₁) (sharedOpsC mode fe₂) where
  annotate _ _ d e s he hs := ih.annotate d e s he hs
  inferType _ _ d e s he hs := ih.infer d e s he hs
  isDefEq _ _ d a b s ha hb hs := ih.defeq d a b s ha hb hs
  ensureSort _ _ d e s he hs := ensureSortI_ext ih he hs
  whnf _ _ d e s he hs := ih.whnf d e s he hs
  leqLevel u v s hs := ⟨rfl, fun _ _ h => isLeqLM_stateClosed hs h⟩
  orElse x₁ x₂ k₁ k₂ s hs hx hk := by
    unfold sharedOpsC
    dsimp only
    rw [← hx.1]
    cases h : x₁ s with
    | error e => exact hk (some e) s hs
    | ok p =>
      obtain ⟨b, s₁⟩ := p
      have hs₁ := hx.2 b s₁ h
      cases b with
      | true =>
        refine ⟨rfl, fun u s' hrun => ?_⟩
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
        exact hs₁
      | false => exact hk none s₁ hs₁

/-- `blockOpsC` satisfies `OpsExt` from `KnotExtAt` at `checkFuel`. -/
theorem blockOpsC_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (ih : KnotExtAt mode fe₁ fe₂ checkFuel) :
    OpsExt fe₁ (blockOpsC mode fe₁) (blockOpsC mode fe₂) where
  annotate _ _ d e s he hs := by
    dsimp only [blockOpsC, opE]
    by_cases hw : Expr.wscopedBC d e = true
    · rw [if_pos hw, if_pos hw]; exact ih.annotate d e s he hs
    · rw [if_neg hw, if_neg hw]; exact ⟨rfl, fun _ _ h => nomatch h⟩
  inferType _ _ d e s he hs := by
    dsimp only [blockOpsC, opE]
    by_cases hw : Expr.wscopedBC d e = true
    · rw [if_pos hw, if_pos hw]; exact ih.infer d e s he hs
    · rw [if_neg hw, if_neg hw]; exact ⟨rfl, fun _ _ h => nomatch h⟩
  isDefEq _ _ d a b s ha hb hs := by
    dsimp only [blockOpsC, opB]
    by_cases hw : (Expr.wscopedBC d a && Expr.wscopedBC d b) = true
    · rw [if_pos hw, if_pos hw]; exact ih.defeq d a b s ha hb hs
    · rw [if_neg hw, if_neg hw]; exact ⟨rfl, fun _ _ h => nomatch h⟩
  ensureSort _ _ d e s he hs := by
    dsimp only [blockOpsC, opS]
    by_cases hw : Expr.wscopedBC d e = true
    · rw [if_pos hw, if_pos hw]; exact ensureSortI_ext ih he hs
    · rw [if_neg hw, if_neg hw]; exact ⟨rfl, fun _ _ h => nomatch h⟩
  whnf _ _ d e s he hs := by
    dsimp only [blockOpsC, opE]
    by_cases hw : Expr.wscopedBC d e = true
    · rw [if_pos hw, if_pos hw]; exact ih.whnf d e s he hs
    · rw [if_neg hw, if_neg hw]; exact ⟨rfl, fun _ _ h => nomatch h⟩
  leqLevel u v s hs := ⟨rfl, fun _ _ h => isLeqLM_stateClosed hs h⟩
  orElse x₁ x₂ k₁ k₂ s hs hx hk :=
    (sharedOpsC_ext ih).orElse x₁ x₂ k₁ k₂ s hs hx hk

/-! ## Section 2: `IdxBounded`, `ClosedExt.pushAll_both`, `ClosedExt.push_both` -/

/-- Every entry currently stored in `fe` (consulting `overlay` before `idx`)
has installation counter strictly below `fe.visibleBelow` (no hidden entries
above the visibility bound). Holds for every canonical `mkFEnv env` and is
preserved by `FEnv.push` and `FEnv.pushAll` (both flat and overlay-backed). -/
@[expose] def IdxBounded (fe : FEnv md) : Prop :=
  ∀ (k : Key md) (c : Nat) (ci : ConstantInfo md),
    fe.mergedIdxGet? k = some (c, ci) → c < fe.visibleBelow

theorem IdxBounded.of_mkFEnv (env : Env md) : IdxBounded (mkFEnv env) := by
  intro k c ci h
  change (mkFEnv env).idx[k]? = some (c, ci) at h
  rw [mkFEnv_idx] at h
  rw [mkFEnv_visibleBelow]
  exact idxSpec_lt h

theorem IdxBounded.push {fe : FEnv md} (hb : IdxBounded fe) (ci : ConstantInfo md) :
    IdxBounded (fe.push ci) := by
  intro k c cj h
  rw [FEnv.mergedIdxGet?_push] at h
  change c < fe.visibleBelow + 1
  split at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact Nat.lt_succ_self _
  · exact Nat.lt_succ_of_lt (hb k c cj h)

theorem IdxBounded.pushAll {fe : FEnv md} (hb : IdxBounded fe) :
    ∀ (L : List (ConstantInfo md)), IdxBounded (FEnv.pushAll L fe)
  | [] => hb
  | ci :: rest => (hb.push ci).pushAll rest

theorem FEnv.find?_push_of_bounded {fe : FEnv md} (hb : IdxBounded fe)
    (ci : ConstantInfo md) (k : Key md) :
    (fe.push ci).find? k = if ci.name == k then some ci else fe.find? k :=
  FEnv.push_find?_of_bounded hb ci k

theorem FEnv.find?_pushAll_of_bounded {fe : FEnv md} (hb : IdxBounded fe) :
    ∀ (L : List (ConstantInfo md)) (k : Key md),
      (FEnv.pushAll L fe).find? k =
        match L.reverse.find? (fun ci => ci.name == k) with
        | some ci => some ci
        | none => fe.find? k
  | [], k => rfl
  | ci :: rest, k => by
    unfold FEnv.pushAll
    rw [FEnv.find?_pushAll_of_bounded (hb.push ci) rest k, List.reverse_cons, List.find?_append]
    cases hfind : rest.reverse.find? (fun cj => cj.name == k) with
    | some cj => rfl
    | none =>
      simp only [Option.none_or, List.find?_cons, List.find?_nil]
      rw [FEnv.find?_push_of_bounded hb ci k]
      cases ci.name == k <;> rfl

theorem FEnv.find?_pushAll_extends {fe : FEnv md} (hb : IdxBounded fe)
    {L : List (ConstantInfo md)} (hfr : ∀ ci ∈ L, fe.find? ci.name = none) :
    ∀ k cj, fe.find? k = some cj → (FEnv.pushAll L fe).find? k = some cj := by
  intro k cj hfk
  rw [FEnv.find?_pushAll_of_bounded hb L k]
  cases hl : L.reverse.find? (fun ci => ci.name == k) with
  | none => exact hfk
  | some ci =>
    have hmem : ci ∈ L := List.mem_reverse.mp (List.mem_of_find?_eq_some hl)
    have hnm : ci.name = k := find?_name_eq hl
    rw [← hnm, hfr ci hmem] at hfk
    exact nomatch hfk

/-! ### `ConstClosed` constructor builders (avoiding `import all` downstream) -/

theorem ConstClosed.axiomInfo {fe : FEnv md} {cv : ConstantVal md}
    (h : constsResolveFP fe cv.type = true) :
    ConstClosed fe (.axiomInfo cv) := h

theorem ConstClosed.defnInfo {fe : FEnv md} {cv : ConstantVal md} {val : Expr md}
    {hint : ReducibilityHint}
    (ht : constsResolveFP fe cv.type = true) (hv : constsResolveFP fe val = true) :
    ConstClosed fe (.defnInfo cv val hint) := ⟨ht, hv⟩

theorem ConstClosed.thmInfo {fe : FEnv md} {cv : ConstantVal md} {val : Expr md}
    (h : constsResolveFP fe cv.type = true) :
    ConstClosed fe (.thmInfo cv val) := h

theorem ConstClosed.indInfo {fe : FEnv md} {cv : ConstantVal md} {caps : IndCaps md}
    (h : constsResolveFP fe cv.type = true) :
    ConstClosed fe (.indInfo cv caps) := h

theorem ConstClosed.ctorInfo {fe : FEnv md} {cv : ConstantVal md} {nP nF : Nat}
    (h : constsResolveFP fe cv.type = true) :
    ConstClosed fe (.ctorInfo cv nP nF) := h

theorem ConstClosed.recInfo {fe : FEnv md} {cv : ConstantVal md} {mI rP : Nat}
    {rules : List (RecRule md)}
    (ht : constsResolveFP fe cv.type = true)
    (hr : ∀ rl ∈ rules,
      constsResolveFP fe rl.rhs = true ∧
      (fe.find? rl.ctor).isSome = true ∧
      (∀ lvls pins, rl.fire = .nested lvls pins → ∀ p ∈ pins, constsResolveFP fe p = true)) :
    ConstClosed fe (.recInfo cv mI rP rules) := ⟨ht, hr⟩

theorem ConstClosed.projInfo {fe : FEnv md} {tbl : ProjTable md}
    (hctor : (fe.find? tbl.ctor).isSome = true)
    (hbodies : ∀ (i : Nat) (b : Expr md), tbl.bodies[i]? = some b → constsResolveFP fe b = true) :
    ConstClosed fe (.projInfo tbl) := ⟨hctor, hbodies⟩

theorem ConstClosed.mono {fe₁ fe₂ : FEnv md}
    (hmono : ∀ k cj, fe₁.find? k = some cj → fe₂.find? k = some cj)
    {ci : ConstantInfo md} (h : ConstClosed fe₁ ci) :
    ConstClosed fe₂ ci := by
  cases ci with
  | axiomInfo cv => exact constsResolveFP_mono hmono h
  | defnInfo cv val hint => exact ⟨constsResolveFP_mono hmono h.1, constsResolveFP_mono hmono h.2⟩
  | thmInfo cv val => exact constsResolveFP_mono hmono h
  | indInfo cv caps => exact constsResolveFP_mono hmono h
  | ctorInfo cv nP nF => exact constsResolveFP_mono hmono h
  | recInfo cv mI rP rules =>
    refine ⟨constsResolveFP_mono hmono h.1, fun rl hrl => ?_⟩
    obtain ⟨hrhs, hctor, hnest⟩ := h.2 rl hrl
    exact ⟨constsResolveFP_mono hmono hrhs, isSome_mono_find? hmono hctor,
      fun lvls pins hfire p hp => constsResolveFP_mono hmono (hnest lvls pins hfire p hp)⟩
  | projInfo tbl =>
    exact ⟨isSome_mono_find? hmono h.1,
      fun i b hb => constsResolveFP_mono hmono (h.2 i b hb)⟩

private theorem findProj?_mono {fe₁ fe₂ : FEnv md}
    (hmono : ∀ k cj, fe₁.find? k = some cj → fe₂.find? k = some cj)
    {T : Key md} {i : Nat} {entry : ProjEntry md}
    (h : fe₁.findProj? T i = some entry) :
    fe₂.findProj? T i = some entry := by
  unfold FEnv.findProj? at h ⊢
  cases hf : fe₁.find? (projTableName T) with
  | none => rw [hf] at h; exact nomatch h
  | some ci =>
    rw [hf] at h
    rw [hmono _ _ hf]
    exact h

private theorem towerSlotsAllF_mono {fe₁ fe₂ : FEnv md}
    (hmono : ∀ k cj, fe₁.find? k = some cj → fe₂.find? k = some cj)
    {T : Key md} {nF : Nat} (h : fe₁.towerSlotsAllF T nF = true) :
    fe₂.towerSlotsAllF T nF = true := by
  unfold FEnv.towerSlotsAllF at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro j hj
  have h1 := h j hj
  cases hp : fe₁.findProj? T j with
  | none => rw [hp] at h1; exact nomatch h1
  | some entry => rw [findProj?_mono hmono hp]; rfl

private theorem recSlotsAllF_mono {fe₁ fe₂ : FEnv md}
    (hmono : ∀ k cj, fe₁.find? k = some cj → fe₂.find? k = some cj)
    {T : Key md} {nF : Nat} (h : fe₁.recSlotsAllF T nF = true) :
    fe₂.recSlotsAllF T nF = true := by
  unfold FEnv.recSlotsAllF at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro j hj
  have h1 := h j hj
  cases hf : fe₁.find? (projFnName T j) with
  | none => rw [hf] at h1; exact nomatch h1
  | some ci =>
    rw [hf] at h1
    rw [hmono _ _ hf]
    exact h1

private theorem natLitSupportedF_mono {fe₁ fe₂ : FEnv md}
    (hmono : ∀ k cj, fe₁.find? k = some cj → fe₂.find? k = some cj)
    (h : natLitSupportedF fe₁ = true) :
    natLitSupportedF fe₂ = true := by
  obtain ⟨h1, h2, h3⟩ := natLitSupportedF_isSome h
  have eqOf : ∀ k, (fe₁.find? k).isSome = true → fe₂.find? k = fe₁.find? k := by
    intro k hk
    cases hf : fe₁.find? k with
    | none => rw [hf] at hk; exact nomatch hk
    | some ci => exact hmono k ci hf
  unfold natLitSupportedF at h ⊢
  rw [eqOf _ h1, eqOf _ h2, eqOf _ h3]
  exact h

/-- Pushing a list of fresh constants `L` onto both sides of a `ClosedExt` pair
of bounded indices preserves `ClosedExt`. Handles mutual blocks directly because
`hClosed` is evaluated at the post-push index `FEnv.pushAll L fe₁`. -/
theorem ClosedExt.pushAll_both {fe₁ fe₂ : FEnv md}
    (hExt : ClosedExt fe₁ fe₂) (hb₁ : IdxBounded fe₁) (hb₂ : IdxBounded fe₂)
    {L : List (ConstantInfo md)}
    (hFresh₂ : ∀ ci ∈ L, fe₂.find? ci.name = none)
    (hClosed : ∀ ci ∈ L, ConstClosed (FEnv.pushAll L fe₁) ci)
    (hNatOps : ∀ ci ∈ L, ∀ op : NatBinOp, ci.name = op.key →
      (∃ cv v hint, ci = .defnInfo cv v hint) →
      natLitSupportedF (FEnv.pushAll L fe₁) = true ∧
      (op = .beq ∨ op = .ble →
        ((FEnv.pushAll L fe₁).find? boolTrueName).isSome = true ∧
        ((FEnv.pushAll L fe₁).find? boolFalseName).isSome = true))
    (hEta : ∀ ci ∈ L, ∀ cv mI rP rl, ci = .recInfo cv mI rP [rl] → rl.eta = true →
      ∀ cvj cnP cnF T us cvT caps,
        (FEnv.pushAll L fe₁).find? rl.ctor = some (.ctorInfo cvj cnP cnF) →
        (cvj.type.piResult).getAppFn = .const T us →
        (FEnv.pushAll L fe₁).find? T = some (.indInfo cvT caps) →
        (FEnv.pushAll L fe₁).towerSlotsAllF T caps.etaFields = true ∨
        (FEnv.pushAll L fe₁).recSlotsAllF T caps.etaFields = true)
    (hNatLit : natLitSupportedF (FEnv.pushAll L fe₂) = natLitSupportedF (FEnv.pushAll L fe₁))
    (hStrLit : strLitSupportedF (FEnv.pushAll L fe₂) = strLitSupportedF (FEnv.pushAll L fe₁))
    (hPunit : (∃ ci ∈ L, ci.name = punitName) → fe₂.find? punitRecName = fe₁.find? punitRecName)
    (hProjTable : ∀ ci ∈ L, fe₂.find? (projTableName ci.name) = fe₁.find? (projTableName ci.name))
    (hProjFn : ∀ ci ∈ L, ∀ j, fe₂.find? (projFnName ci.name j) = fe₁.find? (projFnName ci.name j)) :
    ClosedExt (FEnv.pushAll L fe₁) (FEnv.pushAll L fe₂) := by
  have hFresh₁ : ∀ ci ∈ L, fe₁.find? ci.name = none := by
    intro ci hci
    cases hf : fe₁.find? ci.name with
    | none => rfl
    | some cj =>
      have := hExt.ext _ _ hf
      rw [hFresh₂ ci hci] at this
      exact nomatch this
  have hExt₁ : ∀ k cj, fe₁.find? k = some cj → (FEnv.pushAll L fe₁).find? k = some cj :=
    FEnv.find?_pushAll_extends hb₁ hFresh₁
  refine ⟨?_, ⟨?_, ?_, ?_⟩, hNatLit, hStrLit, ?_, ?_, ?_⟩
  · intro k cj hfk
    rw [FEnv.find?_pushAll_of_bounded hb₁ L k] at hfk
    rw [FEnv.find?_pushAll_of_bounded hb₂ L k]
    cases hl : L.reverse.find? (fun ci => ci.name == k) with
    | some ci => rw [hl] at hfk; exact hfk
    | none => rw [hl] at hfk; exact hExt.ext k cj hfk
  · intro k cj hfk
    rw [FEnv.find?_pushAll_of_bounded hb₁ L k] at hfk
    cases hl : L.reverse.find? (fun ci => ci.name == k) with
    | some ci =>
      rw [hl] at hfk
      obtain rfl := Option.some.inj hfk
      exact hClosed ci (List.mem_reverse.mp (List.mem_of_find?_eq_some hl))
    | none =>
      rw [hl] at hfk
      exact ConstClosed.mono hExt₁ (hExt.closed₁.consts k cj hfk)
  · intro op hst
    unfold natOpStoredF at hst
    rw [FEnv.find?_pushAll_of_bounded hb₁ L op.key] at hst
    cases hl : L.reverse.find? (fun ci => ci.name == op.key) with
    | some ci =>
      rw [hl] at hst
      cases ci with
      | defnInfo cv v hint =>
        have hmem : ConstantInfo.defnInfo cv v hint ∈ L :=
          List.mem_reverse.mp (List.mem_of_find?_eq_some hl)
        have hnm : (ConstantInfo.defnInfo cv v hint).name = op.key := find?_name_eq hl
        exact hNatOps _ hmem op hnm ⟨cv, v, hint, rfl⟩
      | _ => exact nomatch hst
    | none =>
      rw [hl] at hst
      obtain ⟨hnat, hbool⟩ := hExt.closed₁.natOps op hst
      refine ⟨natLitSupportedF_mono hExt₁ hnat, fun hor => ?_⟩
      obtain ⟨hT, hF⟩ := hbool hor
      exact ⟨isSome_mono_find? hExt₁ hT, isSome_mono_find? hExt₁ hF⟩
  · intro k cv mI rP rl hfk heta cvj cnP cnF T us cvT caps hfc hres hfT
    have hfk' := hfk
    rw [FEnv.find?_pushAll_of_bounded hb₁ L k] at hfk'
    cases hl : L.reverse.find? (fun ci => ci.name == k) with
    | some ci =>
      rw [hl] at hfk'
      obtain rfl := Option.some.inj hfk'
      exact hEta _ (List.mem_reverse.mp (List.mem_of_find?_eq_some hl))
        cv mI rP rl rfl heta cvj cnP cnF T us cvT caps hfc hres hfT
    | none =>
      rw [hl] at hfk'
      have hctorIsSome : (fe₁.find? rl.ctor).isSome = true :=
        ((hExt.closed₁.consts k _ hfk').2 rl List.mem_cons_self).2.1
      have hfc₁ : fe₁.find? rl.ctor = some (.ctorInfo cvj cnP cnF) := by
        cases hq : fe₁.find? rl.ctor with
        | none => rw [hq] at hctorIsSome; exact nomatch hctorIsSome
        | some cj =>
          have h1 := hExt₁ _ _ hq
          rw [hfc] at h1
          cases h1
          rfl
      have hcvjTy : constsResolveFP fe₁ cvj.type = true :=
        hExt.closed₁.consts rl.ctor _ hfc₁
      have hTIsSome : (fe₁.find? T).isSome = true := by
        have h := constsResolveFP_getAppFn (constsResolveFP_piResult hcvjTy)
        rw [hres] at h
        exact h
      have hfT₁ : fe₁.find? T = some (.indInfo cvT caps) := by
        cases hq : fe₁.find? T with
        | none => rw [hq] at hTIsSome; exact nomatch hTIsSome
        | some cj =>
          have h1 := hExt₁ _ _ hq
          rw [hfT] at h1
          cases h1
          rfl
      rcases hExt.closed₁.etaSlots k cv mI rP rl hfk' heta cvj cnP cnF T us cvT caps
          hfc₁ hres hfT₁ with h1 | h2
      · exact Or.inl (towerSlotsAllF_mono hExt₁ h1)
      · exact Or.inr (recSlotsAllF_mono hExt₁ h2)
  · intro hpu
    rw [FEnv.find?_pushAll_of_bounded hb₁ L punitName] at hpu
    rw [FEnv.find?_pushAll_of_bounded hb₂ L punitRecName,
      FEnv.find?_pushAll_of_bounded hb₁ L punitRecName]
    cases L.reverse.find? (fun ci => ci.name == punitRecName) with
    | some _ => rfl
    | none =>
      cases hl : L.reverse.find? (fun ci => ci.name == punitName) with
      | some ci =>
        exact hPunit ⟨ci, List.mem_reverse.mp (List.mem_of_find?_eq_some hl),
          find?_name_eq hl⟩
      | none =>
        rw [hl] at hpu
        exact hExt.punitRec hpu
  · intro T hT
    rw [FEnv.find?_pushAll_of_bounded hb₁ L T] at hT
    rw [FEnv.find?_pushAll_of_bounded hb₂ L (projTableName T),
      FEnv.find?_pushAll_of_bounded hb₁ L (projTableName T)]
    cases L.reverse.find? (fun ci => ci.name == projTableName T) with
    | some _ => rfl
    | none =>
      cases hl : L.reverse.find? (fun ci => ci.name == T) with
      | some ci =>
        have hnm : ci.name = T := find?_name_eq hl
        rw [← hnm]
        exact hProjTable ci (List.mem_reverse.mp (List.mem_of_find?_eq_some hl))
      | none =>
        rw [hl] at hT
        exact hExt.projTable T hT
  · intro T j hT
    rw [FEnv.find?_pushAll_of_bounded hb₁ L T] at hT
    rw [FEnv.find?_pushAll_of_bounded hb₂ L (projFnName T j),
      FEnv.find?_pushAll_of_bounded hb₁ L (projFnName T j)]
    cases L.reverse.find? (fun ci => ci.name == projFnName T j) with
    | some _ => rfl
    | none =>
      cases hl : L.reverse.find? (fun ci => ci.name == T) with
      | some ci =>
        have hnm : ci.name = T := find?_name_eq hl
        rw [← hnm]
        exact hProjFn ci (List.mem_reverse.mp (List.mem_of_find?_eq_some hl)) j
      | none =>
        rw [hl] at hT
        exact hExt.projFn T j hT

/-- Single-constant specialization of `ClosedExt.pushAll_both`. -/
theorem ClosedExt.push_both {fe₁ fe₂ : FEnv md}
    (hExt : ClosedExt fe₁ fe₂) (hb₁ : IdxBounded fe₁) (hb₂ : IdxBounded fe₂)
    {ci : ConstantInfo md}
    (hFresh₂ : fe₂.find? ci.name = none)
    (hClosed : ConstClosed (fe₁.push ci) ci)
    (hNatOps : ∀ op : NatBinOp, ci.name = op.key →
      (∃ cv v hint, ci = .defnInfo cv v hint) →
      natLitSupportedF (fe₁.push ci) = true ∧
      (op = .beq ∨ op = .ble →
        ((fe₁.push ci).find? boolTrueName).isSome = true ∧
        ((fe₁.push ci).find? boolFalseName).isSome = true))
    (hEta : ∀ cv mI rP rl, ci = .recInfo cv mI rP [rl] → rl.eta = true →
      ∀ cvj cnP cnF T us cvT caps,
        (fe₁.push ci).find? rl.ctor = some (.ctorInfo cvj cnP cnF) →
        (cvj.type.piResult).getAppFn = .const T us →
        (fe₁.push ci).find? T = some (.indInfo cvT caps) →
        (fe₁.push ci).towerSlotsAllF T caps.etaFields = true ∨
        (fe₁.push ci).recSlotsAllF T caps.etaFields = true)
    (hNatLit : natLitSupportedF (fe₂.push ci) = natLitSupportedF (fe₁.push ci))
    (hStrLit : strLitSupportedF (fe₂.push ci) = strLitSupportedF (fe₁.push ci))
    (hPunit : ci.name = punitName → fe₂.find? punitRecName = fe₁.find? punitRecName)
    (hProjTable : fe₂.find? (projTableName ci.name) = fe₁.find? (projTableName ci.name))
    (hProjFn : ∀ j, fe₂.find? (projFnName ci.name j) = fe₁.find? (projFnName ci.name j)) :
    ClosedExt (fe₁.push ci) (fe₂.push ci) :=
  ClosedExt.pushAll_both (L := [ci]) hExt hb₁ hb₂
    (fun c hc => by rw [List.mem_singleton.mp hc]; exact hFresh₂)
    (fun c hc => by rw [List.mem_singleton.mp hc]; exact hClosed)
    (fun c hc => by rw [List.mem_singleton.mp hc]; exact hNatOps)
    (fun c hc => by rw [List.mem_singleton.mp hc]; exact hEta)
    hNatLit hStrLit
    (fun ⟨c, hc, hnm⟩ => hPunit (by rw [← List.mem_singleton.mp hc]; exact hnm))
    (fun c hc => by rw [List.mem_singleton.mp hc]; exact hProjTable)
    (fun c hc => by rw [List.mem_singleton.mp hc]; exact hProjFn)

/-! ### Helper lemmas for discharging `pushAll_both` side conditions -/

theorem unreserved_ne_basis {k : Key md} (h : reservedBasisNames.contains k = false) :
    k ≠ natName ∧ k ≠ natZeroName ∧ k ≠ natSuccName ∧ k ≠ punitName := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro heq; subst heq; simp [reservedBasisNames] at h)

private theorem find?_pushAll_eq_of_not_mem {fe : FEnv md} (hb : IdxBounded fe)
    {L : List (ConstantInfo md)} {k : Key md} (h : ∀ ci ∈ L, ci.name ≠ k) :
    (FEnv.pushAll L fe).find? k = fe.find? k := by
  rw [FEnv.find?_pushAll_of_bounded hb L k]
  cases hl : L.reverse.find? (fun ci => ci.name == k) with
  | none => rfl
  | some ci =>
    exact absurd (find?_name_eq hl)
      (h ci (List.mem_reverse.mp (List.mem_of_find?_eq_some hl)))

theorem natLitSupportedF_pushAll_of_unreserved {fe₁ fe₂ : FEnv md}
    (hExt : ClosedExt fe₁ fe₂) (hb₁ : IdxBounded fe₁) (hb₂ : IdxBounded fe₂)
    {L : List (ConstantInfo md)}
    (hUnres : ∀ ci ∈ L, reservedBasisNames.contains ci.name = false) :
    natLitSupportedF (FEnv.pushAll L fe₂) = natLitSupportedF (FEnv.pushAll L fe₁) := by
  have h1 : ∀ ci ∈ L, ci.name ≠ natName := fun ci hci => (unreserved_ne_basis (hUnres ci hci)).1
  have h2 : ∀ ci ∈ L, ci.name ≠ natZeroName := fun ci hci => (unreserved_ne_basis (hUnres ci hci)).2.1
  have h3 : ∀ ci ∈ L, ci.name ≠ natSuccName := fun ci hci => (unreserved_ne_basis (hUnres ci hci)).2.2.1
  unfold natLitSupportedF
  rw [find?_pushAll_eq_of_not_mem hb₂ h1, find?_pushAll_eq_of_not_mem hb₂ h2,
    find?_pushAll_eq_of_not_mem hb₂ h3,
    find?_pushAll_eq_of_not_mem hb₁ h1, find?_pushAll_eq_of_not_mem hb₁ h2,
    find?_pushAll_eq_of_not_mem hb₁ h3]
  exact hExt.natLit

/-- The ten keys inspected by `strLitSupportedF`. -/
@[expose] def strLitKeyList : List (Key md) :=
  [natName, natZeroName, natSuccName, stringName, stringOfListName,
   listName, listNilName, listConsName, charName, charOfNatName]

theorem strLitSupportedF_pushAll_of_disjoint {fe₁ fe₂ : FEnv md}
    (hExt : ClosedExt fe₁ fe₂) (hb₁ : IdxBounded fe₁) (hb₂ : IdxBounded fe₂)
    {L : List (ConstantInfo md)}
    (hDisj : ∀ ci ∈ L, ci.name ∉ (strLitKeyList (md := md))) :
    strLitSupportedF (FEnv.pushAll L fe₂) = strLitSupportedF (FEnv.pushAll L fe₁) := by
  have hne : ∀ k ∈ (strLitKeyList (md := md)), ∀ ci ∈ L, ci.name ≠ k := by
    intro k hk ci hci heq
    exact hDisj ci hci (heq ▸ hk)
  have hf : ∀ k ∈ (strLitKeyList (md := md)),
      (FEnv.pushAll L fe₂).find? k = fe₂.find? k ∧
      (FEnv.pushAll L fe₁).find? k = fe₁.find? k := fun k hk =>
    ⟨find?_pushAll_eq_of_not_mem hb₂ (hne k hk), find?_pushAll_eq_of_not_mem hb₁ (hne k hk)⟩
  unfold strLitSupportedF natLitSupportedF
  have hn1 := hf natName (by simp [strLitKeyList])
  have hn2 := hf natZeroName (by simp [strLitKeyList])
  have hn3 := hf natSuccName (by simp [strLitKeyList])
  have hs1 := hf stringName (by simp [strLitKeyList])
  have hs2 := hf stringOfListName (by simp [strLitKeyList])
  have hl1 := hf listName (by simp [strLitKeyList])
  have hl2 := hf listNilName (by simp [strLitKeyList])
  have hl3 := hf listConsName (by simp [strLitKeyList])
  have hc1 := hf charName (by simp [strLitKeyList])
  have hc2 := hf charOfNatName (by simp [strLitKeyList])
  rw [hn1.1, hn2.1, hn3.1, hs1.1, hs2.1, hl1.1, hl2.1, hl3.1, hc1.1, hc2.1,
    hn1.2, hn2.2, hn3.2, hs1.2, hs2.2, hl1.2, hl2.2, hl3.2, hc1.2, hc2.2]
  exact hExt.strLit

/-! ### Explicit `pushAll` lists for `consBlockIndsF` and `consBlockCtorsF` -/

/-- The list of `.indInfo` constants pushed by `consBlockIndsF`. -/
@[expose] def indInfosOf (p₁ : BlockShape md) (isRec : Bool) :
    List (ConstantVal md) → Nat → List (ConstantInfo md)
  | [], _ => []
  | cvTa :: rest, i => .indInfo cvTa (blockCapsAt p₁ i isRec) :: indInfosOf p₁ isRec rest (i + 1)

theorem consBlockIndsF_eq_pushAll (p₁ : BlockShape md) (isRec : Bool) :
    ∀ (cvTas : List (ConstantVal md)) (i : Nat) (fe : FEnv md),
      consBlockIndsF p₁ isRec cvTas i fe = FEnv.pushAll (indInfosOf p₁ isRec cvTas i) fe
  | [], _, _ => rfl
  | _ :: rest, i, _ => consBlockIndsF_eq_pushAll p₁ isRec rest (i + 1) _

theorem indInfosOf_mem {p₁ : BlockShape md} {isRec : Bool} :
    ∀ {cvTas : List (ConstantVal md)} {i : Nat} {ci : ConstantInfo md},
      ci ∈ indInfosOf p₁ isRec cvTas i →
      ∃ cv ∈ cvTas, ∃ caps, ci = .indInfo cv caps
  | [], _, _, h => nomatch h
  | cvTa :: rest, i, ci, h => by
    unfold indInfosOf at h
    rcases List.mem_cons.mp h with rfl | hrest
    · exact ⟨cvTa, List.mem_cons_self, blockCapsAt p₁ i isRec, rfl⟩
    · obtain ⟨cv, hcv, caps, rfl⟩ := indInfosOf_mem hrest
      exact ⟨cv, List.mem_cons_of_mem _ hcv, caps, rfl⟩

/-- `consBlockIndsF` preserves `ClosedExt` and `IdxBounded` on both sides. -/
theorem ClosedExt.consBlockIndsF {fe₁ fe₂ : FEnv md}
    (hExt : ClosedExt fe₁ fe₂) (hb₁ : IdxBounded fe₁) (hb₂ : IdxBounded fe₂)
    (p₁ : BlockShape md) (isRec : Bool) (cvTas : List (ConstantVal md))
    (hFresh₂ : ∀ cv ∈ cvTas, fe₂.find? cv.name = none)
    (hUnres : ∀ cv ∈ cvTas, reservedBasisNames.contains cv.name = false)
    (hTys : ∀ cv ∈ cvTas, constsResolveFP fe₁ cv.type = true)
    (hStrLit : strLitSupportedF (consBlockIndsF p₁ isRec cvTas 0 fe₂) =
      strLitSupportedF (consBlockIndsF p₁ isRec cvTas 0 fe₁))
    (hProjTable : ∀ cv ∈ cvTas, fe₂.find? (projTableName cv.name) = fe₁.find? (projTableName cv.name))
    (hProjFn : ∀ cv ∈ cvTas, ∀ j, fe₂.find? (projFnName cv.name j) = fe₁.find? (projFnName cv.name j)) :
    ClosedExt (consBlockIndsF p₁ isRec cvTas 0 fe₁) (consBlockIndsF p₁ isRec cvTas 0 fe₂) ∧
    IdxBounded (consBlockIndsF p₁ isRec cvTas 0 fe₁) ∧
    IdxBounded (consBlockIndsF p₁ isRec cvTas 0 fe₂) := by
  rw [consBlockIndsF_eq_pushAll, consBlockIndsF_eq_pushAll] at hStrLit ⊢
  let L := indInfosOf p₁ isRec cvTas 0
  have hLFresh₂ : ∀ ci ∈ L, fe₂.find? ci.name = none := by
    intro ci hci
    obtain ⟨cv, hcv, _, rfl⟩ := indInfosOf_mem hci
    exact hFresh₂ cv hcv
  have hLFresh₁ : ∀ ci ∈ L, fe₁.find? ci.name = none := by
    intro ci hci
    cases hf : fe₁.find? ci.name with
    | none => rfl
    | some cj =>
      have := hExt.ext _ _ hf
      rw [hLFresh₂ ci hci] at this
      exact nomatch this
  have hLUnres : ∀ ci ∈ L, reservedBasisNames.contains ci.name = false := by
    intro ci hci
    obtain ⟨cv, hcv, _, rfl⟩ := indInfosOf_mem hci
    exact hUnres cv hcv
  have hExt₁ := FEnv.find?_pushAll_extends hb₁ hLFresh₁
  refine ⟨ClosedExt.pushAll_both hExt hb₁ hb₂ hLFresh₂ ?_ ?_ ?_
      (natLitSupportedF_pushAll_of_unreserved hExt hb₁ hb₂ hLUnres) hStrLit ?_ ?_ ?_,
    hb₁.pushAll L, hb₂.pushAll L⟩
  · intro ci hci
    obtain ⟨cv, hcv, _, rfl⟩ := indInfosOf_mem hci
    exact Ix.Kernel.Cached.constsResolveFP_mono hExt₁ (hTys cv hcv)
  · intro ci hci _ _ ⟨_, _, _, h⟩
    obtain ⟨_, _, _, rfl⟩ := indInfosOf_mem hci
    exact nomatch h
  · intro ci hci _ _ _ _ h
    obtain ⟨_, _, _, rfl⟩ := indInfosOf_mem hci
    exact nomatch h
  · rintro ⟨ci, hci, hnm⟩
    exact absurd hnm (unreserved_ne_basis (hLUnres ci hci)).2.2.2
  · intro ci hci
    obtain ⟨cv, hcv, _, rfl⟩ := indInfosOf_mem hci
    exact hProjTable cv hcv
  · intro ci hci
    obtain ⟨cv, hcv, _, rfl⟩ := indInfosOf_mem hci
    exact hProjFn cv hcv

/-- The list of `.ctorInfo` constants pushed by `consSumCtorsF`. -/
@[expose] def sumCtorInfosOf (nP : Nat) : List (ConstantVal md × Nat) → List (ConstantInfo md)
  | [] => []
  | c :: cs => .ctorInfo c.1 nP c.2 :: sumCtorInfosOf nP cs

theorem consSumCtorsF_eq_pushAll (nP : Nat) :
    ∀ (cs : List (ConstantVal md × Nat)) (fe : FEnv md),
      consSumCtorsF nP cs fe = FEnv.pushAll (sumCtorInfosOf nP cs) fe
  | [], _ => rfl
  | _ :: cs, _ => consSumCtorsF_eq_pushAll nP cs _

/-- The list of `.ctorInfo` constants pushed by `consBlockCtorsF`. -/
@[expose] def blockCtorInfosOf (nP : Nat) : List (List (ConstantVal md × Nat)) → List (ConstantInfo md)
  | [] => []
  | cs :: rest => sumCtorInfosOf nP cs ++ blockCtorInfosOf nP rest

theorem consBlockCtorsF_eq_pushAll (nP : Nat) :
    ∀ (css : List (List (ConstantVal md × Nat))) (fe : FEnv md),
      consBlockCtorsF nP css fe = FEnv.pushAll (blockCtorInfosOf nP css) fe
  | [], _ => rfl
  | cs :: rest, fe => by
    unfold consBlockCtorsF blockCtorInfosOf
    rw [consBlockCtorsF_eq_pushAll nP rest, consSumCtorsF_eq_pushAll nP cs, pushAll_append]

private theorem sumCtorInfosOf_mem {nP : Nat} :
    ∀ {cs : List (ConstantVal md × Nat)} {ci : ConstantInfo md},
      ci ∈ sumCtorInfosOf nP cs →
      ∃ c ∈ cs, ci = .ctorInfo c.1 nP c.2
  | [], _, h => nomatch h
  | c :: cs, ci, h => by
    unfold sumCtorInfosOf at h
    rcases List.mem_cons.mp h with rfl | hrest
    · exact ⟨c, List.mem_cons_self, rfl⟩
    · obtain ⟨c', hc', rfl⟩ := sumCtorInfosOf_mem hrest
      exact ⟨c', List.mem_cons_of_mem _ hc', rfl⟩

theorem blockCtorInfosOf_mem {nP : Nat} :
    ∀ {css : List (List (ConstantVal md × Nat))} {ci : ConstantInfo md},
      ci ∈ blockCtorInfosOf nP css →
      ∃ cs ∈ css, ∃ c ∈ cs, ci = .ctorInfo c.1 nP c.2
  | [], _, h => nomatch h
  | cs :: rest, ci, h => by
    unfold blockCtorInfosOf at h
    rcases List.mem_append.mp h with h1 | h2
    · obtain ⟨c, hc, rfl⟩ := sumCtorInfosOf_mem h1
      exact ⟨cs, List.mem_cons_self, c, hc, rfl⟩
    · obtain ⟨ds, hds, c, hc, rfl⟩ := blockCtorInfosOf_mem h2
      exact ⟨ds, List.mem_cons_of_mem _ hds, c, hc, rfl⟩

/-- `consBlockCtorsF` preserves `ClosedExt` and `IdxBounded` on both sides. -/
theorem ClosedExt.consBlockCtorsF {fe₁ fe₂ : FEnv md}
    (hExt : ClosedExt fe₁ fe₂) (hb₁ : IdxBounded fe₁) (hb₂ : IdxBounded fe₂)
    (nP : Nat) (ctorsAs : List (List (ConstantVal md × Nat)))
    (hFresh₂ : ∀ cs ∈ ctorsAs, ∀ c ∈ cs, fe₂.find? c.1.name = none)
    (hUnres : ∀ cs ∈ ctorsAs, ∀ c ∈ cs, reservedBasisNames.contains c.1.name = false)
    (hTys : ∀ cs ∈ ctorsAs, ∀ c ∈ cs, constsResolveFP fe₁ c.1.type = true)
    (hStrLit : strLitSupportedF (consBlockCtorsF nP ctorsAs fe₂) =
      strLitSupportedF (consBlockCtorsF nP ctorsAs fe₁))
    (hProjTable : ∀ cs ∈ ctorsAs, ∀ c ∈ cs,
      fe₂.find? (projTableName c.1.name) = fe₁.find? (projTableName c.1.name))
    (hProjFn : ∀ cs ∈ ctorsAs, ∀ c ∈ cs, ∀ j,
      fe₂.find? (projFnName c.1.name j) = fe₁.find? (projFnName c.1.name j)) :
    ClosedExt (consBlockCtorsF nP ctorsAs fe₁) (consBlockCtorsF nP ctorsAs fe₂) ∧
    IdxBounded (consBlockCtorsF nP ctorsAs fe₁) ∧
    IdxBounded (consBlockCtorsF nP ctorsAs fe₂) := by
  rw [consBlockCtorsF_eq_pushAll, consBlockCtorsF_eq_pushAll] at hStrLit ⊢
  let L := blockCtorInfosOf nP ctorsAs
  have hLFresh₂ : ∀ ci ∈ L, fe₂.find? ci.name = none := by
    intro ci hci
    obtain ⟨cs, hcs, c, hc, rfl⟩ := blockCtorInfosOf_mem hci
    exact hFresh₂ cs hcs c hc
  have hLFresh₁ : ∀ ci ∈ L, fe₁.find? ci.name = none := by
    intro ci hci
    cases hf : fe₁.find? ci.name with
    | none => rfl
    | some cj =>
      have := hExt.ext _ _ hf
      rw [hLFresh₂ ci hci] at this
      exact nomatch this
  have hLUnres : ∀ ci ∈ L, reservedBasisNames.contains ci.name = false := by
    intro ci hci
    obtain ⟨cs, hcs, c, hc, rfl⟩ := blockCtorInfosOf_mem hci
    exact hUnres cs hcs c hc
  have hExt₁ := FEnv.find?_pushAll_extends hb₁ hLFresh₁
  refine ⟨ClosedExt.pushAll_both hExt hb₁ hb₂ hLFresh₂ ?_ ?_ ?_
      (natLitSupportedF_pushAll_of_unreserved hExt hb₁ hb₂ hLUnres) hStrLit ?_ ?_ ?_,
    hb₁.pushAll L, hb₂.pushAll L⟩
  · intro ci hci
    obtain ⟨cs, hcs, c, hc, rfl⟩ := blockCtorInfosOf_mem hci
    exact Ix.Kernel.Cached.constsResolveFP_mono hExt₁ (hTys cs hcs c hc)
  · intro ci hci _ _ ⟨_, _, _, h⟩
    obtain ⟨_, _, _, _, rfl⟩ := blockCtorInfosOf_mem hci
    exact nomatch h
  · intro ci hci _ _ _ _ h
    obtain ⟨_, _, _, _, rfl⟩ := blockCtorInfosOf_mem hci
    exact nomatch h
  · rintro ⟨ci, hci, hnm⟩
    exact absurd hnm (unreserved_ne_basis (hLUnres ci hci)).2.2.2
  · intro ci hci
    obtain ⟨cs, hcs, c, hc, rfl⟩ := blockCtorInfosOf_mem hci
    exact hProjTable cs hcs c hc
  · intro ci hci
    obtain ⟨cs, hcs, c, hc, rfl⟩ := blockCtorInfosOf_mem hci
    exact hProjFn cs hcs c hc

/-! ## Section 3: `indShapeOk_ext` and `constsResolveBy` bridges -/

theorem constsResolveBy_mono {f₁ f₂ : Key md → Bool}
    (hf : ∀ k, f₁ k = true → f₂ k = true) :
    ∀ {e : Expr md}, e.constsResolveBy f₁ = true → e.constsResolveBy f₂ = true := by
  intro e
  induction e with
  | bvar _ | sort _ => intro _; rfl
  | lit l =>
    cases l with
    | natVal _ =>
      intro h
      simp only [Expr.constsResolveBy, Bool.and_eq_true] at h ⊢
      exact ⟨⟨hf _ h.1.1, hf _ h.1.2⟩, hf _ h.2⟩
    | strVal _ =>
      intro h
      simp only [Expr.constsResolveBy, Bool.and_eq_true] at h ⊢
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hf _ h.1.1.1.1.1.1.1.1.1,
        hf _ h.1.1.1.1.1.1.1.1.2⟩,
        hf _ h.1.1.1.1.1.1.1.2⟩,
        hf _ h.1.1.1.1.1.1.2⟩,
        hf _ h.1.1.1.1.1.2⟩,
        hf _ h.1.1.1.1.2⟩,
        hf _ h.1.1.1.2⟩,
        hf _ h.1.1.2⟩,
        hf _ h.1.2⟩,
        hf _ h.2⟩
  | const nm _ => intro h; exact hf nm h
  | fvar _ ty ih => intro h; exact ih h
  | app f a ihf iha =>
    intro h
    simp only [Expr.constsResolveBy, Bool.and_eq_true] at h ⊢
    exact ⟨ihf h.1, iha h.2⟩
  | lam ty body _ iht ihb =>
    intro h
    simp only [Expr.constsResolveBy, Bool.and_eq_true] at h ⊢
    exact ⟨iht h.1, ihb h.2⟩
  | forallE ty body _ iht ihb =>
    intro h
    simp only [Expr.constsResolveBy, Bool.and_eq_true] at h ⊢
    exact ⟨iht h.1, ihb h.2⟩
  | letE ty val body _ iht ihv ihb =>
    intro h
    simp only [Expr.constsResolveBy, Bool.and_eq_true] at h ⊢
    exact ⟨⟨iht h.1.1, ihv h.1.2⟩, ihb h.2⟩
  | proj sn _ sub ih =>
    intro h
    simp only [Expr.constsResolveBy, Bool.and_eq_true] at h ⊢
    exact ⟨hf sn h.1, ih h.2⟩

theorem constsResolveBy_find?_eq_FP (fe : FEnv md) : ∀ (e : Expr md),
    e.constsResolveBy (fun n => (fe.find? n).isSome) = constsResolveFP fe e
  | .bvar _ | .sort _ | .const _ _ => rfl
  | .lit (.natVal _) | .lit (.strVal _) => rfl
  | .fvar _ ty => constsResolveBy_find?_eq_FP fe ty
  | .app f a => by
    simp only [Expr.constsResolveBy, constsResolveFP, constsResolveBy_find?_eq_FP fe f,
      constsResolveBy_find?_eq_FP fe a]
  | .lam ty body _ => by
    simp only [Expr.constsResolveBy, constsResolveFP, constsResolveBy_find?_eq_FP fe ty,
      constsResolveBy_find?_eq_FP fe body]
  | .forallE ty body _ => by
    simp only [Expr.constsResolveBy, constsResolveFP, constsResolveBy_find?_eq_FP fe ty,
      constsResolveBy_find?_eq_FP fe body]
  | .letE ty val body _ => by
    simp only [Expr.constsResolveBy, constsResolveFP, constsResolveBy_find?_eq_FP fe ty,
      constsResolveBy_find?_eq_FP fe val, constsResolveBy_find?_eq_FP fe body]
  | .proj _ _ sub => by
    simp only [Expr.constsResolveBy, constsResolveFP, constsResolveBy_find?_eq_FP fe sub]

/-- `indShapeOk` is preserved under a closed extension `fe₁ ⊆ fe₂` provided the
block's constructor names remain fresh in `fe₂`. -/
theorem indShapeOk_ext {fe₁ fe₂ : FEnv md} (hExt : ClosedExt fe₁ fe₂)
    {block : List (ConstantInfo md)}
    (hShape : indShapeOk fe₁.find? block = true)
    (hCtorFresh₂ : ∀ c ∈ indCtorNames block, fe₂.find? c = none) :
    indShapeOk fe₂.find? block = true := by
  unfold indShapeOk at hShape ⊢
  simp only [Bool.and_eq_true] at hShape ⊢
  obtain ⟨⟨hRes, hCtors⟩, hNodup⟩ := hShape
  refine ⟨⟨?_, ?_⟩, hNodup⟩
  · rw [List.all_eq_true] at hRes ⊢
    intro ci hci
    have h1 := hRes ci hci
    cases ci with
    | indInfo cv _ | ctorInfo cv _ _ =>
      refine constsResolveBy_mono (fun k hk => ?_) h1
      unfold indShapeHas at hk ⊢
      simp only [Bool.or_eq_true] at hk ⊢
      rcases hk with hfind | hform
      · exact Or.inl (isSome_mono_find? hExt.ext hfind)
      · exact Or.inr hform
    | _ => rfl
  · rw [List.all_eq_true] at hCtors ⊢
    intro c hc
    have h1 := hCtors c hc
    simp only [Bool.and_eq_true] at h1 ⊢
    exact ⟨by simp [hCtorFresh₂ c hc], h1.2⟩

/-- From `indShapeOk fe.find? block = true`, once all formers of `block` are
installed into an extension `fe₁` of `fe`, every former's and constructor's
declared type satisfies `constsResolveFP fe₁ cv.type = true`. -/
theorem indShapeOk_resolves {fe fe₁ : FEnv md} {block : List (ConstantInfo md)}
    (hShape : indShapeOk fe.find? block = true)
    (hext : ∀ k ci, fe.find? k = some ci → fe₁.find? k = some ci)
    (hFormers : ∀ n ∈ indFormerNames block, (fe₁.find? n).isSome = true) :
    ∀ ci ∈ block, match ci with
      | .indInfo cv _ | .ctorInfo cv _ _ => constsResolveFP fe₁ cv.type = true
      | _ => True := by
  unfold indShapeOk at hShape
  simp only [Bool.and_eq_true] at hShape
  have hRes := List.all_eq_true.mp hShape.1.1
  intro ci hci
  have h1 := hRes ci hci
  cases ci with
  | indInfo cv _ | ctorInfo cv _ _ =>
    dsimp only
    rw [← constsResolveBy_find?_eq_FP]
    refine constsResolveBy_mono (fun k hk => ?_) h1
    unfold indShapeHas at hk
    simp only [Bool.or_eq_true] at hk
    rcases hk with hfind | hform
    · exact isSome_mono_find? hext hfind
    · exact hFormers k (by simpa using hform)
  | _ => trivial

/-- `checkIndShape` succeeds identically on both `fe₁` and `fe₂`. -/
theorem checkIndShape_ext {fe₁ fe₂ : FEnv md} (hExt : ClosedExt fe₁ fe₂)
    {block : List (ConstantInfo md)} {s : CState md}
    (hShape : indShapeOk fe₁.find? block = true)
    (hCtorFresh₂ : ∀ c ∈ indCtorNames block, fe₂.find? c = none) :
    (checkIndShape fe₁.find? block : (CheckCM md) Unit) s = .ok ((), s) ∧
    (checkIndShape fe₂.find? block : (CheckCM md) Unit) s = .ok ((), s) := by
  have h2 := indShapeOk_ext hExt hShape hCtorFresh₂
  unfold checkIndShape
  rw [if_pos hShape, if_pos h2]
  exact ⟨rfl, rfl⟩

/-! ## Section 4: `checkConstantValF_ext` and `checkConstantValC_ext` -/

/-- `checkConstantValF` agrees on `fe₁` vs `fe₂` and preserves `constsResolveFP fe₁`,
`StateClosed fe₁`, name, level parameters, and non-reservedness. -/
theorem checkConstantValF_ext {fe₁ fe₂ : FEnv md}
    {ops₁ ops₂ : (CheckerOps md) (CheckCM md)}
    (hExt : ClosedExt fe₁ fe₂) (hops : OpsExt fe₁ ops₁ ops₂)
    {cv : ConstantVal md} {s : CState md}
    (hFresh₂ : fe₂.find? cv.name = none)
    (hty : constsResolveFP fe₁ cv.type = true)
    (hs : StateClosed fe₁ s) :
    checkConstantValF ops₁ fe₁ cv s = checkConstantValF ops₂ fe₂ cv s ∧
    (∀ cvA s', checkConstantValF ops₁ fe₁ cv s = .ok (cvA, s') →
      cvA.name = cv.name ∧
      cvA.levelParams = cv.levelParams ∧
      reservedBasisNames.contains cvA.name = false ∧
      constsResolveFP fe₁ cvA.type = true ∧
      StateClosed fe₁ s') := by
  suffices h :
      checkConstantValF ops₁ fe₁ cv s = checkConstantValF ops₂ fe₂ cv s ∧
      (∀ cvA s', checkConstantValF ops₁ fe₁ cv s = .ok (cvA, s') →
        (cvA.name = cv.name ∧ cvA.levelParams = cv.levelParams ∧
          reservedBasisNames.contains cvA.name = false ∧ constsResolveFP fe₁ cvA.type = true) ∧
        StateClosed fe₁ s') by
    refine ⟨h.1, fun cvA s' hrun => ?_⟩
    obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h.2 cvA s' hrun
    exact ⟨h1, h2, h3, h4, h5⟩
  have hFresh₁ : fe₁.find? cv.name = none := by
    cases hf : fe₁.find? cv.name with
    | none => rfl
    | some ci =>
      have := hExt.ext _ _ hf
      rw [hFresh₂] at this
      exact nomatch this
  unfold checkConstantValF
  rw [hFresh₁, hFresh₂]
  dsimp only [Option.isSome]
  rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
  by_cases hres : reservedBasisNames.contains cv.name = true
  · rw [if_pos hres, if_pos hres]; exact throw_bind_ext
  · rw [if_neg hres, if_neg hres]
    have hresF : reservedBasisNames.contains cv.name = false := Bool.eq_false_iff.mpr hres
    by_cases hpf : cv.name.isProjFnShape = true
    · rw [if_pos hpf, if_pos hpf]; exact throw_bind_ext
    · rw [if_neg hpf, if_neg hpf]
      by_cases hnd : LevelParam.nodup cv.levelParams = true
      · rw [if_pos hnd, if_pos hnd]
        by_cases hlb : cv.type.looseBVarsBounded 0 = true
        · rw [if_pos hlb, if_pos hlb]
          by_cases hfv : cv.type.hasFvar = true
          · rw [if_pos hfv, if_pos hfv]; exact throw_bind_ext
          · rw [if_neg hfv, if_neg hfv]
            refine bind_ext (hops.annotate fe₁.env fe₂.env 0 cv.type s hty hs)
              fun type s₁ htype hs₁ => ?_
            by_cases hlp : (cv.type.allLevelParamsDefined cv.levelParams &&
                type.allLevelParamsDefined cv.levelParams) = true
            · rw [if_pos hlp, if_pos hlp]
              have hr₁ : type.constsResolveF fe₁ = true := by
                rw [constsResolveF_eq_FP]; exact htype
              have hr₂ : type.constsResolveF fe₂ = true := by
                rw [constsResolveF_eq_FP]; exact hExt.constsResolveFP_mono htype
              rw [if_pos hr₁, if_pos hr₂]
              refine bind_ext (hops.inferType fe₁.env fe₂.env 0 type s₁ htype hs₁)
                fun stype s₂ hstype hs₂ => ?_
              refine bind_ext_state (hops.ensureSort fe₁.env fe₂.env 0 stype s₂ hstype hs₂)
                fun _ s₃ hs₃ => ?_
              refine ⟨rfl, fun cvA s' hrun => ?_⟩
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
              exact ⟨⟨rfl, rfl, hresF, htype⟩, hs₃⟩
            · rw [if_neg hlp, if_neg hlp]; exact throw_bind_ext
        · rw [if_neg hlb, if_neg hlb]; exact throw_bind_ext
      · rw [if_neg hnd, if_neg hnd]; exact throw_bind_ext

/-- `checkConstantValC` agrees on `fe₁` vs `fe₂` under `ClosedExt` and
`KnotExtAt` at `checkFuel`. -/
theorem checkConstantValC_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (hExt : ClosedExt fe₁ fe₂) (ih : KnotExtAt mode fe₁ fe₂ checkFuel)
    {cv : ConstantVal md} {s : CState md}
    (hFresh₂ : fe₂.find? cv.name = none)
    (hty : constsResolveFP fe₁ cv.type = true)
    (hs : StateClosed fe₁ s) :
    checkConstantValC mode fe₁ cv s = checkConstantValC mode fe₂ cv s ∧
    (∀ cvA jty s', checkConstantValC mode fe₁ cv s = .ok ((cvA, jty), s') →
      cvA.name = cv.name ∧
      cvA.levelParams = cv.levelParams ∧
      cvA.type = jty ∧
      reservedBasisNames.contains cvA.name = false ∧
      constsResolveFP fe₁ jty = true ∧
      StateClosed fe₁ s') := by
  suffices h :
      checkConstantValC mode fe₁ cv s = checkConstantValC mode fe₂ cv s ∧
      (∀ p s', checkConstantValC mode fe₁ cv s = .ok (p, s') →
        (p.1.name = cv.name ∧ p.1.levelParams = cv.levelParams ∧ p.1.type = p.2 ∧
          reservedBasisNames.contains p.1.name = false ∧ constsResolveFP fe₁ p.2 = true) ∧
        StateClosed fe₁ s') by
    refine ⟨h.1, fun cvA jty s' hrun => ?_⟩
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := h.2 (cvA, jty) s' hrun
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  have hFresh₁ : fe₁.find? cv.name = none := by
    cases hf : fe₁.find? cv.name with
    | none => rfl
    | some ci =>
      have := hExt.ext _ _ hf
      rw [hFresh₂] at this
      exact nomatch this
  unfold checkConstantValC opSIxC
  generalize checkFuel = F at ih ⊢
  rw [hFresh₁, hFresh₂]
  dsimp only [Option.isSome]
  rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
  by_cases hres : reservedBasisNames.contains cv.name = true
  · rw [if_pos hres, if_pos hres]; exact throw_bind_ext
  · rw [if_neg hres, if_neg hres]
    have hresF : reservedBasisNames.contains cv.name = false := Bool.eq_false_iff.mpr hres
    by_cases hpf : cv.name.isProjFnShape = true
    · rw [if_pos hpf, if_pos hpf]; exact throw_bind_ext
    · rw [if_neg hpf, if_neg hpf]
      by_cases hnd : LevelParam.nodup cv.levelParams = true
      · rw [if_pos hnd, if_pos hnd]
        by_cases hlb : Expr.looseBVarsBounded 0 cv.type = true
        · rw [if_pos hlb, if_pos hlb]
          by_cases hfv : Expr.hasFvar cv.type = true
          · rw [if_pos hfv, if_pos hfv]; exact throw_bind_ext
          · rw [if_neg hfv, if_neg hfv]
            refine bind_ext (ih.annotate 0 cv.type s hty hs) fun jty s₁ hjty hs₁ => ?_
            by_cases hlp : (Expr.allLevelParamsDefinedC cv.levelParams cv.type &&
                Expr.allLevelParamsDefinedC cv.levelParams jty) = true
            · rw [if_pos hlp, if_pos hlp]
              have hr₁ : constsResolveFC fe₁ jty = true := by
                rw [constsResolveFC_eq_FP]; exact hjty
              have hr₂ : constsResolveFC fe₂ jty = true := by
                rw [constsResolveFC_eq_FP]; exact hExt.constsResolveFP_mono hjty
              rw [if_pos hr₁, if_pos hr₂]
              refine bind_ext (ih.infer 0 jty s₁ hjty hs₁) fun jsty s₂ hjsty hs₂ => ?_
              refine bind_ext_state (ensureSortI_ext ih hjsty hs₂) fun _ s₃ hs₃ => ?_
              refine ⟨rfl, fun p s' hrun => ?_⟩
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
              exact ⟨⟨rfl, rfl, rfl, hresF, hjty⟩, hs₃⟩
            · rw [if_neg hlp, if_neg hlp]; exact throw_bind_ext
        · rw [if_neg hlb, if_neg hlb]; exact throw_bind_ext
      · rw [if_neg hnd, if_neg hnd]; exact throw_bind_ext

/-! ## Section 5: Former telescope, agreement, and `checkBlockIndsF_ext` -/

theorem whnfTelescope_ext {fe₁ : FEnv md}
    {ops₁ ops₂ : (CheckerOps md) (CheckCM md)}
    (hops : OpsExt fe₁ ops₁ ops₂) {env₁ env₂ : Env md} :
    ∀ {n i : Nat} {e : Expr md} {s : CState md},
      constsResolveFP fe₁ e = true → StateClosed fe₁ s →
      whnfTelescope ops₁ env₁ i n e s = whnfTelescope ops₂ env₂ i n e s ∧
      (∀ bs u s', whnfTelescope ops₁ env₁ i n e s = .ok ((bs, u), s') →
        (∀ b ∈ bs, constsResolveFP fe₁ b.1 = true) ∧ StateClosed fe₁ s')
  | 0, i, e, s, he, hs => by
    suffices h :
        whnfTelescope ops₁ env₁ i 0 e s = whnfTelescope ops₂ env₂ i 0 e s ∧
        (∀ p s', whnfTelescope ops₁ env₁ i 0 e s = .ok (p, s') →
          (∀ b ∈ p.1, constsResolveFP fe₁ b.1 = true) ∧ StateClosed fe₁ s') by
      exact ⟨h.1, fun bs u s' hrun => h.2 (bs, u) s' hrun⟩
    unfold whnfTelescope
    refine bind_ext (hops.whnf env₁ env₂ i e s he hs) fun e' s₁ _ hs₁ => ?_
    cases e' with
    | sort u =>
      refine ⟨rfl, fun p s' hrun => ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
      exact ⟨(fun _ hm => nomatch hm), hs₁⟩
    | _ => exact ⟨rfl, fun _ _ hrun => nomatch hrun⟩
  | n + 1, i, e, s, he, hs => by
    suffices h :
        whnfTelescope ops₁ env₁ i (n + 1) e s = whnfTelescope ops₂ env₂ i (n + 1) e s ∧
        (∀ p s', whnfTelescope ops₁ env₁ i (n + 1) e s = .ok (p, s') →
          (∀ b ∈ p.1, constsResolveFP fe₁ b.1 = true) ∧ StateClosed fe₁ s') by
      exact ⟨h.1, fun bs u s' hrun => h.2 (bs, u) s' hrun⟩
    unfold whnfTelescope
    refine bind_ext (hops.whnf env₁ env₂ i e s he hs) fun e' s₁ he' hs₁ => ?_
    cases e' with
    | forallE dom body bm =>
      simp only [constsResolveFP_forallE, Bool.and_eq_true] at he'
      have hinst : constsResolveFP fe₁ (body.instantiate1 (.fvar i dom)) = true :=
        constsResolveFP_instantiate1 (v := .fvar i dom) he'.1 0 he'.2
      have hrec := whnfTelescope_ext (env₁ := env₁) (env₂ := env₂) hops (n := n)
        (i := i + 1) hinst hs₁
      refine bind_ext
        (P := fun p : List (Expr md × BinderMeta) × Level =>
          ∀ b ∈ p.1, constsResolveFP fe₁ b.1 = true)
        ⟨hrec.1, fun p s' hrun => hrec.2 p.1 p.2 s' hrun⟩ fun p s₂ hp hs₂ => ?_
      refine ⟨rfl, fun q s' hrun => ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
      refine ⟨fun b hb => ?_, hs₂⟩
      rcases List.mem_cons.mp hb with rfl | hmem
      · exact he'.1
      · exact hp b hmem
    | _ => exact ⟨rfl, fun _ _ hrun => nomatch hrun⟩

theorem checkSumTeleF_ext {fe₁ fe₂ : FEnv md}
    {ops₁ ops₂ : (CheckerOps md) (CheckCM md)}
    (hExt : ClosedExt fe₁ fe₂) (hops : OpsExt fe₁ ops₁ ops₂)
    {cv cvTa₀ : ConstantVal md} {n : Nat} {s : CState md}
    (hFresh₂ : fe₂.find? cv.name = none)
    (hnm₀ : cvTa₀.name = cv.name)
    (hlps₀ : cvTa₀.levelParams = cv.levelParams)
    (hUnres₀ : reservedBasisNames.contains cvTa₀.name = false)
    (hty₀ : constsResolveFP fe₁ cvTa₀.type = true)
    (hs : StateClosed fe₁ s) :
    checkSumTeleF ops₁ fe₁ cv n cvTa₀ s = checkSumTeleF ops₂ fe₂ cv n cvTa₀ s ∧
    (∀ cvTa u s', checkSumTeleF ops₁ fe₁ cv n cvTa₀ s = .ok ((cvTa, u), s') →
      cvTa.name = cv.name ∧
      cvTa.levelParams = cv.levelParams ∧
      reservedBasisNames.contains cvTa.name = false ∧
      constsResolveFP fe₁ cvTa.type = true ∧
      StateClosed fe₁ s') := by
  have hSlow :
      ((do
        let (bs, u) ← whnfTelescope ops₁ fe₁.env 0 n cvTa₀.type
        let cvTa ← checkConstantValF ops₁ fe₁ { cv with type := closeTelescope bs 0 (.sort u) }
        pure (cvTa, u)) : (CheckCM md) (ConstantVal md × Level)) s =
      ((do
        let (bs, u) ← whnfTelescope ops₂ fe₂.env 0 n cvTa₀.type
        let cvTa ← checkConstantValF ops₂ fe₂ { cv with type := closeTelescope bs 0 (.sort u) }
        pure (cvTa, u)) : (CheckCM md) (ConstantVal md × Level)) s ∧
      (∀ p s',
        ((do
          let (bs, u) ← whnfTelescope ops₁ fe₁.env 0 n cvTa₀.type
          let cvTa ← checkConstantValF ops₁ fe₁ { cv with type := closeTelescope bs 0 (.sort u) }
          pure (cvTa, u)) : (CheckCM md) (ConstantVal md × Level)) s = .ok (p, s') →
        (p.1.name = cv.name ∧
         p.1.levelParams = cv.levelParams ∧
         reservedBasisNames.contains p.1.name = false ∧
         constsResolveFP fe₁ p.1.type = true) ∧
        StateClosed fe₁ s') := by
    have hwt := whnfTelescope_ext (env₁ := fe₁.env) (env₂ := fe₂.env) hops (n := n) (i := 0) hty₀ hs
    refine bind_ext
      (P := fun p : List (Expr md × BinderMeta) × Level =>
        ∀ b ∈ p.1, constsResolveFP fe₁ b.1 = true)
      ⟨hwt.1, fun p s' hrun => hwt.2 p.1 p.2 s' hrun⟩ fun p s₁ hp hs₁ => ?_
    obtain ⟨bs, u⟩ := p
    dsimp only
    have hct : constsResolveFP fe₁ (closeTelescope bs 0 (.sort u)) = true :=
      constsResolveFP_closeTelescope hp rfl
    have hcv := checkConstantValF_ext hExt hops (cv := { cv with type := closeTelescope bs 0 (.sort u) })
      hFresh₂ hct hs₁
    refine bind_ext
      (P := fun cvTa : ConstantVal md =>
        cvTa.name = cv.name ∧ cvTa.levelParams = cv.levelParams ∧
        reservedBasisNames.contains cvTa.name = false ∧ constsResolveFP fe₁ cvTa.type = true)
      ⟨hcv.1, fun cvTa s' hrun =>
        let ⟨h1, h2, h3, h4, h5⟩ := hcv.2 cvTa s' hrun
        ⟨⟨h1, h2, h3, h4⟩, h5⟩⟩ fun cvTa s₂ hcvTa hs₂ => ?_
    refine ⟨rfl, fun q s' hrun => ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
    exact ⟨hcvTa, hs₂⟩
  unfold checkSumTeleF
  cases hsp : cvTa₀.type.stripPis n with
  | none =>
    refine ⟨hSlow.1, fun cvTa u s' hrun => ?_⟩
    obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hSlow.2 (cvTa, u) s' hrun
    exact ⟨h1, h2, h3, h4, h5⟩
  | some p =>
    obtain ⟨bs, body⟩ := p
    cases body with
    | sort u =>
      refine ⟨rfl, fun cvTa u' s' hrun => ?_⟩
      obtain ⟨hpair, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      exact ⟨hnm₀, hlps₀, hUnres₀, hty₀, hs⟩
    | _ =>
      refine ⟨hSlow.1, fun cvTa u s' hrun => ?_⟩
      obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hSlow.2 (cvTa, u) s' hrun
      exact ⟨h1, h2, h3, h4, h5⟩

/-- `checkBlockTeleF` agrees on `fe₁` vs `fe₂` and preserves closedness and
freshness metadata. -/
theorem checkBlockTeleF_ext {fe₁ fe₂ : FEnv md}
    {ops₁ ops₂ : (CheckerOps md) (CheckCM md)}
    (hExt : ClosedExt fe₁ fe₂) (hops : OpsExt fe₁ ops₁ ops₂)
    {nP : Nat} {ms : MemberShape md} {s : CState md}
    (hFresh₂ : fe₂.find? ms.cvT.name = none)
    (hty : constsResolveFP fe₁ ms.cvT.type = true)
    (hs : StateClosed fe₁ s) :
    checkBlockTeleF ops₁ fe₁ nP ms s = checkBlockTeleF ops₂ fe₂ nP ms s ∧
    (∀ cvTa u s', checkBlockTeleF ops₁ fe₁ nP ms s = .ok ((cvTa, u), s') →
      cvTa.name = ms.cvT.name ∧
      cvTa.levelParams = ms.cvT.levelParams ∧
      reservedBasisNames.contains cvTa.name = false ∧
      constsResolveFP fe₁ cvTa.type = true ∧
      StateClosed fe₁ s') := by
  suffices h :
      checkBlockTeleF ops₁ fe₁ nP ms s = checkBlockTeleF ops₂ fe₂ nP ms s ∧
      (∀ p s', checkBlockTeleF ops₁ fe₁ nP ms s = .ok (p, s') →
        (p.1.name = ms.cvT.name ∧ p.1.levelParams = ms.cvT.levelParams ∧
          reservedBasisNames.contains p.1.name = false ∧ constsResolveFP fe₁ p.1.type = true) ∧
        StateClosed fe₁ s') by
    refine ⟨h.1, fun cvTa u s' hrun => ?_⟩
    obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h.2 (cvTa, u) s' hrun
    exact ⟨h1, h2, h3, h4, h5⟩
  unfold checkBlockTeleF
  have hcv := checkConstantValF_ext hExt hops hFresh₂ hty hs
  refine bind_ext
    (P := fun cvTa₀ : ConstantVal md =>
      cvTa₀.name = ms.cvT.name ∧ cvTa₀.levelParams = ms.cvT.levelParams ∧
      reservedBasisNames.contains cvTa₀.name = false ∧ constsResolveFP fe₁ cvTa₀.type = true)
    ⟨hcv.1, fun cvTa₀ s' hrun =>
      let ⟨h1, h2, h3, h4, h5⟩ := hcv.2 cvTa₀ s' hrun
      ⟨⟨h1, h2, h3, h4⟩, h5⟩⟩ fun cvTa₀ s₁ hcv₀ hs₁ => ?_
  have htele := checkSumTeleF_ext hExt hops (n := nP + ms.nIdx) hFresh₂
    hcv₀.1 hcv₀.2.1 hcv₀.2.2.1 hcv₀.2.2.2 hs₁
  refine bind_ext
    (P := fun p : ConstantVal md × Level =>
      p.1.name = ms.cvT.name ∧ p.1.levelParams = ms.cvT.levelParams ∧
      reservedBasisNames.contains p.1.name = false ∧ constsResolveFP fe₁ p.1.type = true)
    ⟨htele.1, fun p s' hrun =>
      let ⟨h1, h2, h3, h4, h5⟩ := htele.2 p.1 p.2 s' hrun
      ⟨⟨h1, h2, h3, h4⟩, h5⟩⟩ fun p s₂ hp hs₂ => ?_
  obtain ⟨cvTa, u⟩ := p
  dsimp only [unwrapOr]
  cases cvTa.type.stripPis (nP + ms.nIdx) with
  | none => exact ⟨rfl, fun _ _ hrun => nomatch hrun⟩
  | some q =>
    dsimp only
    apply pure_bind_ext
    by_cases hb : (q.2 == Expr.sort u) = true
    · rw [if_pos hb]
      refine ⟨rfl, fun r s' hrun => ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
      exact ⟨hp, hs₂⟩
    · rw [if_neg hb]
      exact ⟨rfl, fun _ _ hrun => nomatch hrun⟩

/-- `checkBlockTelesF` agrees on `fe₁` vs `fe₂` and preserves closedness and
member metadata across the list. -/
theorem checkBlockTelesF_ext {fe₁ fe₂ : FEnv md}
    {ops₁ ops₂ : (CheckerOps md) (CheckCM md)}
    (hExt : ClosedExt fe₁ fe₂) (hops : OpsExt fe₁ ops₁ ops₂) {nP : Nat} :
    ∀ {mss : List (MemberShape md)} {s : CState md},
      (∀ ms ∈ mss, fe₂.find? ms.cvT.name = none) →
      (∀ ms ∈ mss, constsResolveFP fe₁ ms.cvT.type = true) →
      StateClosed fe₁ s →
      checkBlockTelesF ops₁ fe₁ nP mss s = checkBlockTelesF ops₂ fe₂ nP mss s ∧
      (∀ res s', checkBlockTelesF ops₁ fe₁ nP mss s = .ok (res, s') →
        res.map (·.1.name) = mss.map (·.cvT.name) ∧
        (∀ p ∈ res, reservedBasisNames.contains p.1.name = false ∧
          constsResolveFP fe₁ p.1.type = true) ∧
        StateClosed fe₁ s')
  | [], s, _, _, hs => by
    unfold checkBlockTelesF
    refine ⟨rfl, fun res s' hrun => ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
    exact ⟨rfl, (fun _ hm => nomatch hm), hs⟩
  | ms :: rest, s, hFresh₂, hTys, hs => by
    suffices h :
        checkBlockTelesF ops₁ fe₁ nP (ms :: rest) s =
          checkBlockTelesF ops₂ fe₂ nP (ms :: rest) s ∧
        (∀ res s', checkBlockTelesF ops₁ fe₁ nP (ms :: rest) s = .ok (res, s') →
          (res.map (·.1.name) = (ms :: rest).map (·.cvT.name) ∧
            ∀ p ∈ res, reservedBasisNames.contains p.1.name = false ∧
              constsResolveFP fe₁ p.1.type = true) ∧
          StateClosed fe₁ s') by
      refine ⟨h.1, fun res s' hrun => ?_⟩
      obtain ⟨⟨hm, ha⟩, hs'⟩ := h.2 res s' hrun
      exact ⟨hm, ha, hs'⟩
    unfold checkBlockTelesF
    have h1 := checkBlockTeleF_ext hExt hops (nP := nP)
      (hFresh₂ ms List.mem_cons_self) (hTys ms List.mem_cons_self) hs
    refine bind_ext
      (P := fun p : ConstantVal md × Level =>
        p.1.name = ms.cvT.name ∧ reservedBasisNames.contains p.1.name = false ∧
        constsResolveFP fe₁ p.1.type = true)
      ⟨h1.1, fun p s' hrun =>
        let ⟨hn, _, hu, ht, hs'⟩ := h1.2 p.1 p.2 s' hrun
        ⟨⟨hn, hu, ht⟩, hs'⟩⟩ fun r s₁ hr hs₁ => ?_
    have h2 := checkBlockTelesF_ext hExt hops (nP := nP) (mss := rest)
      (fun m hm => hFresh₂ m (List.mem_cons_of_mem _ hm))
      (fun m hm => hTys m (List.mem_cons_of_mem _ hm)) hs₁
    refine bind_ext
      (P := fun rs : List (ConstantVal md × Level) =>
        rs.map (·.1.name) = rest.map (·.cvT.name) ∧
        ∀ p ∈ rs, reservedBasisNames.contains p.1.name = false ∧
          constsResolveFP fe₁ p.1.type = true)
      ⟨h2.1, fun rs s' hrun =>
        let ⟨hm, ha, hs'⟩ := h2.2 rs s' hrun
        ⟨⟨hm, ha⟩, hs'⟩⟩ fun rs s₂ hrs hs₂ => ?_
    refine ⟨rfl, fun res s' hrun => ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
    refine ⟨⟨by simp [hr.1, hrs.1], fun p hp => ?_⟩, hs₂⟩
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact ⟨hr.2.1, hr.2.2⟩
    · exact hrs.2 p hmem

/-- `checkBlockDomsAtF` agrees on `fe₁` vs `fe₂` and preserves `StateClosed fe₁`. -/
theorem checkBlockDomsAtF_ext {fe₁ fe₂ : FEnv md}
    {ops₁ ops₂ : (CheckerOps md) (CheckCM md)}
    (hops : OpsExt fe₁ ops₁ ops₂) {off : Nat} {fvs doms : List (Expr md)} :
    ∀ {n : Nat} {s : CState md},
      (∀ a ∈ fvs, constsResolveFP fe₁ a = true) →
      (∀ b ∈ doms, constsResolveFP fe₁ b = true) →
      StateClosed fe₁ s →
      checkBlockDomsAtF ops₁ fe₁ off fvs doms n s =
        checkBlockDomsAtF ops₂ fe₂ off fvs doms n s ∧
      (∀ u s', checkBlockDomsAtF ops₁ fe₁ off fvs doms n s = .ok (u, s') →
        StateClosed fe₁ s')
  | 0, s, _, _, hs => by
    unfold checkBlockDomsAtF
    refine ⟨rfl, fun _ s' hrun => ?_⟩
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
    exact hs
  | j + 1, s, hfvs, hdoms, hs => by
    suffices h :
        checkBlockDomsAtF ops₁ fe₁ off fvs doms (j + 1) s =
          checkBlockDomsAtF ops₂ fe₂ off fvs doms (j + 1) s ∧
        (∀ u s', checkBlockDomsAtF ops₁ fe₁ off fvs doms (j + 1) s = .ok (u, s') →
          True ∧ StateClosed fe₁ s') by
      exact ⟨h.1, fun u s' hrun => (h.2 u s' hrun).2⟩
    unfold checkBlockDomsAtF
    dsimp only [unwrapOr]
    cases ha : fvs[j]? with
    | none => dsimp only; exact throw_bind_ext
    | some a =>
      dsimp only
      apply pure_bind_ext
      cases hb : doms[j]? with
      | none => dsimp only; exact throw_bind_ext
      | some b =>
        dsimp only
        apply pure_bind_ext
        have haf : constsResolveFP fe₁ a.fvarTypeD = true :=
          constsResolveFP_fvarTypeD (hfvs a (List.mem_of_getElem? ha))
        have hbf : constsResolveFP fe₁ b = true :=
          hdoms b (List.mem_of_getElem? hb)
        refine bind_ext_state
          (hops.isDefEq fe₁.env fe₂.env (off + j) a.fvarTypeD b s haf hbf hs)
          fun ok s₁ hs₁ => ?_
        cases ok with
        | false => exact throw_bind_ext
        | true =>
          have hrec := checkBlockDomsAtF_ext (fe₂ := fe₂) hops (off := off) (n := j) hfvs hdoms hs₁
          exact ⟨hrec.1, fun u s' hrun => ⟨trivial, hrec.2 u s' hrun⟩⟩

/-- `checkBlockAgreeF` agrees on `fe₁` vs `fe₂` and preserves `StateClosed fe₁`. -/
theorem checkBlockAgreeF_ext {fe₁ fe₂ : FEnv md}
    {ops₁ ops₂ : (CheckerOps md) (CheckCM md)}
    (hops : OpsExt fe₁ ops₁ ops₂) {nP : Nat} {cvTa0 : ConstantVal md} {s0 : Level} :
    ∀ {cvs : List (ConstantVal md × Level)} {s : CState md},
      constsResolveFP fe₁ cvTa0.type = true →
      (∀ p ∈ cvs, constsResolveFP fe₁ p.1.type = true) →
      StateClosed fe₁ s →
      checkBlockAgreeF ops₁ fe₁ nP cvTa0 s0 cvs s =
        checkBlockAgreeF ops₂ fe₂ nP cvTa0 s0 cvs s ∧
      (∀ u s', checkBlockAgreeF ops₁ fe₁ nP cvTa0 s0 cvs s = .ok (u, s') →
        StateClosed fe₁ s')
  | [], s, _, _, hs => by
    unfold checkBlockAgreeF
    refine ⟨rfl, fun _ s' hrun => ?_⟩
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
    exact hs
  | (cvTa, u) :: rest, s, h0, hcvs, hs => by
    suffices h :
        checkBlockAgreeF ops₁ fe₁ nP cvTa0 s0 ((cvTa, u) :: rest) s =
          checkBlockAgreeF ops₂ fe₂ nP cvTa0 s0 ((cvTa, u) :: rest) s ∧
        (∀ w s', checkBlockAgreeF ops₁ fe₁ nP cvTa0 s0 ((cvTa, u) :: rest) s = .ok (w, s') →
          True ∧ StateClosed fe₁ s') by
      exact ⟨h.1, fun w s' hrun => (h.2 w s' hrun).2⟩
    unfold checkBlockAgreeF
    dsimp only [unwrapOr]
    cases hq0 : openPisAtFvars nP cvTa0.type 0 with
    | none => dsimp only; exact throw_bind_ext
    | some tq0 =>
      dsimp only
      apply pure_bind_ext
      cases hq : openPisAtFvars nP cvTa.type 0 with
      | none => dsimp only; exact throw_bind_ext
      | some tq =>
        dsimp only
        apply pure_bind_ext
        by_cases hlen : (tq.1.length == tq0.1.length) = true
        · rw [if_pos hlen, if_pos hlen]
          have hdoms0 : ∀ b ∈ tq0.1.map Expr.fvarTypeD, constsResolveFP fe₁ b = true := by
            intro b hb
            rcases List.mem_map.mp hb with ⟨x, hx, rfl⟩
            exact constsResolveFP_fvarTypeD ((constsResolveFP_openPisAtFvars h0 hq0).1 x hx)
          have hfvs : ∀ a ∈ tq.1, constsResolveFP fe₁ a = true :=
            (constsResolveFP_openPisAtFvars (hcvs (cvTa, u) List.mem_cons_self) hq).1
          have hd := checkBlockDomsAtF_ext (fe₂ := fe₂) hops (off := 0) (n := nP) hfvs hdoms0 hs
          refine bind_ext_state hd fun _ s₁ hs₁ => ?_
          dsimp only [liftFueled]
          cases Level.isEquiv u s0 with
          | none => dsimp only; exact throw_bind_ext
          | some b =>
            dsimp only
            apply pure_bind_ext
            cases b with
            | false => exact throw_bind_ext
            | true =>
              have hrec := checkBlockAgreeF_ext (fe₂ := fe₂) hops (nP := nP) (cvTa0 := cvTa0)
                (s0 := s0) h0 (fun p hp => hcvs p (List.mem_cons_of_mem _ hp)) hs₁
              exact ⟨hrec.1, fun w s' hrun => ⟨trivial, hrec.2 w s' hrun⟩⟩
        · rw [if_neg hlen, if_neg hlen]
          exact throw_bind_ext

/-- `checkBlockIndsF` produces the exact same error or the exact same
`(cvTas, p₁, s')` with pushed formers `consBlockIndsF p₁ isRec cvTas 0 fe₁` vs
`consBlockIndsF p₁ isRec cvTas 0 fe₂`, preserving former metadata,
`constsResolveFP fe₁`, and `StateClosed fe₁`. -/
theorem checkBlockIndsF_ext {fe₁ fe₂ : FEnv md}
    {ops₁ ops₂ : (CheckerOps md) (CheckCM md)}
    (hExt : ClosedExt fe₁ fe₂) (hops : OpsExt fe₁ ops₁ ops₂)
    {p : BlockParts md} {isRec : Bool} {s : CState md}
    (hFresh₂ : ∀ ms ∈ p.members, fe₂.find? ms.cvT.name = none)
    (hTys : ∀ ms ∈ p.members, constsResolveFP fe₁ ms.cvT.type = true)
    (hs : StateClosed fe₁ s) :
    (∀ err, checkBlockIndsF ops₁ fe₁ p isRec s = .error err →
      checkBlockIndsF ops₂ fe₂ p isRec s = .error err) ∧
    (∀ fe₁' cvTas p₁ s',
      checkBlockIndsF ops₁ fe₁ p isRec s = .ok ((fe₁', cvTas, p₁), s') →
        fe₁' = consBlockIndsF p₁ isRec cvTas 0 fe₁ ∧
        checkBlockIndsF ops₂ fe₂ p isRec s =
          .ok ((consBlockIndsF p₁ isRec cvTas 0 fe₂, cvTas, p₁), s') ∧
        cvTas.map (·.name) = p.members.map (·.cvT.name) ∧
        (∀ cv ∈ cvTas, reservedBasisNames.contains cv.name = false ∧
          constsResolveFP fe₁ cv.type = true) ∧
        StateClosed fe₁ s') := by
  unfold checkBlockIndsF
  cases hm : p.members with
  | nil =>
    refine ⟨fun err h => h, fun _ _ _ _ h => nomatch h⟩
  | cons ms0 rest =>
    rw [hm] at hFresh₂ hTys
    have h0 := checkBlockTeleF_ext hExt hops (nP := p.nP)
      (hFresh₂ ms0 List.mem_cons_self) (hTys ms0 List.mem_cons_self) hs
    dsimp only [bind, StateT.bind, Except.bind]
    rw [← h0.1]
    cases hr0 : checkBlockTeleF ops₁ fe₁ p.nP ms0 s with
    | error err =>
      exact ⟨fun _ h => h, fun _ _ _ _ h => nomatch h⟩
    | ok q0 =>
      obtain ⟨⟨cvTa0, s0⟩, s₁⟩ := q0
      dsimp only
      obtain ⟨hnm0, _, hUnres0, hty0, hs₁⟩ := h0.2 cvTa0 s0 s₁ hr0
      have h1 := checkBlockTelesF_ext hExt hops (nP := p.nP) (mss := rest)
        (fun m hm' => hFresh₂ m (List.mem_cons_of_mem _ hm'))
        (fun m hm' => hTys m (List.mem_cons_of_mem _ hm')) hs₁
      rw [← h1.1]
      cases hr1 : checkBlockTelesF ops₁ fe₁ p.nP rest s₁ with
      | error err =>
        exact ⟨fun _ h => h, fun _ _ _ _ h => nomatch h⟩
      | ok q1 =>
        obtain ⟨cvs, s₂⟩ := q1
        dsimp only
        obtain ⟨hmapRest, hcvsProps, hs₂⟩ := h1.2 cvs s₂ hr1
        have h2 := checkBlockAgreeF_ext (fe₂ := fe₂) hops (nP := p.nP) (cvTa0 := cvTa0) (s0 := s0)
          hty0 (fun q hq => (hcvsProps q hq).2) hs₂
        rw [← h2.1]
        cases hr2 : checkBlockAgreeF ops₁ fe₁ p.nP cvTa0 s0 cvs s₂ with
        | error err =>
          exact ⟨fun _ h => h, fun _ _ _ _ h => nomatch h⟩
        | ok q2 =>
          obtain ⟨_, s₃⟩ := q2
          dsimp only
          have hs₃ := h2.2 () s₃ hr2
          refine ⟨(fun _ h => nomatch h), fun fe₁' cvTas p₁ s' hrun => ?_⟩
          obtain ⟨hres, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
          obtain ⟨rfl, hres2⟩ := Prod.mk.inj hres
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hres2
          refine ⟨rfl, rfl, ?_, ?_, hs₃⟩
          · simp only [List.map_cons, hnm0, List.map_map, Function.comp_def]
            exact congrArg (ms0.cvT.name :: ·) hmapRest
          · intro cv hcv
            rcases List.mem_cons.mp hcv with rfl | hmem
            · exact ⟨hUnres0, hty0⟩
            · rcases List.mem_map.mp hmem with ⟨q, hq, rfl⟩
              exact hcvsProps q hq

/-! ## Section 6: `exprWFC`, `constWFC`, `newConstsWFC`, and `newNamesFreshC` helpers -/

theorem exprWFC_mono {fe₁ fe₂ : FEnv md}
    (hmono : ∀ k ci, fe₁.find? k = some ci → fe₂.find? k = some ci)
    {lps : List LevelParam} {k : Nat} {e : Expr md}
    (h : exprWFC fe₁ lps k e = true) :
    exprWFC fe₂ lps k e = true := by
  unfold exprWFC at h ⊢
  simp only [Bool.and_eq_true, constsResolveFC_eq_FP] at h ⊢
  exact ⟨⟨⟨h.1.1.1, h.1.1.2⟩, constsResolveFP_mono hmono h.1.2⟩, h.2⟩

theorem exprWFC_ext {fe₁ fe₂ : FEnv md} (hExt : ClosedExt fe₁ fe₂)
    {lps : List LevelParam} {k : Nat} {e : Expr md}
    (he : constsResolveFP fe₁ e = true) :
    exprWFC fe₂ lps k e = exprWFC fe₁ lps k e := by
  unfold exprWFC
  rw [hExt.constsResolveFC_eq he]

theorem nestedFireWFC_mono {fe₁ fe₂ : FEnv md}
    (hmono : ∀ k ci, fe₁.find? k = some ci → fe₂.find? k = some ci)
    {cv : ConstantVal md} {mI rP : Nat} {lvls : List Level} {pins : List (Expr md)}
    (h : nestedFireWFC fe₁ cv mI rP lvls pins = true) :
    nestedFireWFC fe₂ cv mI rP lvls pins = true := by
  unfold nestedFireWFC at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨⟨⟨h.1.1.1, h.1.1.2⟩, ?_⟩, h.2⟩
  have hpins := List.all_eq_true.mp h.1.2
  rw [List.all_eq_true]
  intro p hp
  exact exprWFC_mono hmono (hpins p hp)

theorem nestedFireWFC_ext {fe₁ fe₂ : FEnv md} (hExt : ClosedExt fe₁ fe₂)
    {cv : ConstantVal md} {mI rP : Nat} {lvls : List Level} {pins : List (Expr md)}
    (hpins : ∀ p ∈ pins, constsResolveFP fe₁ p = true) :
    nestedFireWFC fe₂ cv mI rP lvls pins = nestedFireWFC fe₁ cv mI rP lvls pins := by
  unfold nestedFireWFC
  have hall : pins.all (exprWFC fe₂ cv.levelParams rP) =
      pins.all (exprWFC fe₁ cv.levelParams rP) := by
    induction pins with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.all_cons, exprWFC_ext hExt (hpins p List.mem_cons_self),
        ih (fun q hq => hpins q (List.mem_cons_of_mem _ hq))]
  rw [hall]

theorem constWFC_mono {fe₁ fe₂ : FEnv md}
    (hmono : ∀ k ci, fe₁.find? k = some ci → fe₂.find? k = some ci)
    {c : ConstantInfo md} (h : constWFC fe₁ c = true) :
    constWFC fe₂ c = true := by
  unfold constWFC at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨exprWFC_mono hmono h.1, ?_⟩
  cases c with
  | axiomInfo _ | thmInfo _ _ | ctorInfo _ _ _ | indInfo _ _ => exact h.2
  | defnInfo _ _ _ => exact exprWFC_mono hmono h.2
  | recInfo cv mI rP rules =>
    have h2 := List.all_eq_true.mp h.2
    rw [List.all_eq_true]
    intro r hr
    have h1 := h2 r hr
    simp only [Bool.and_eq_true] at h1 ⊢
    refine ⟨exprWFC_mono hmono h1.1, ?_⟩
    cases hf : r.fire with
    | nested lvls pins =>
      rw [hf] at h1
      exact nestedFireWFC_mono hmono h1.2
    | _ => rfl
  | projInfo tbl =>
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨h.2.1, ?_⟩
    rw [Array.all_eq_true_iff_forall_mem] at h ⊢
    intro b hb
    exact exprWFC_mono hmono (h.2.2 b hb)

/-- On any `ConstClosed fe₁` constant, `constWFC` agrees identically on `fe₁`
and `fe₂`. -/
theorem constWFC_ext {fe₁ fe₂ : FEnv md} (hExt : ClosedExt fe₁ fe₂)
    {c : ConstantInfo md} (hc : ConstClosed fe₁ c) :
    constWFC fe₂ c = constWFC fe₁ c := by
  unfold constWFC
  rw [exprWFC_ext hExt hc.type]
  cases c with
  | axiomInfo _ | thmInfo _ _ | ctorInfo _ _ _ | indInfo _ _ => rfl
  | defnInfo _ _ _ =>
    dsimp only
    rw [exprWFC_ext hExt hc.2]
  | recInfo cv mI rP rules =>
    dsimp only
    congr 1
    have hrules := hc.2
    clear hc
    induction rules with
    | nil => rfl
    | cons r rs ih =>
      have hr := hrules r List.mem_cons_self
      simp only [List.all_cons]
      rw [exprWFC_ext hExt hr.1, ih (fun r' hr' => hrules r' (List.mem_cons_of_mem _ hr'))]
      cases hf : r.fire with
      | nested lvls pins =>
        dsimp only
        rw [nestedFireWFC_ext hExt (hr.2.2 lvls pins hf)]
      | _ => rfl
  | projInfo tbl =>
    dsimp only
    congr 1
    congr 1
    have hall : ∀ (i : Nat) (h : i < tbl.bodies.size),
        exprWFC fe₂ tbl.levelParams (tbl.numParams + 1) tbl.bodies[i] =
        exprWFC fe₁ tbl.levelParams (tbl.numParams + 1) tbl.bodies[i] := by
      intro i hi
      exact exprWFC_ext hExt (hc.2 i tbl.bodies[i] (by simp [hi]))
    apply Bool.eq_iff_iff.mpr
    simp only [Array.all_eq_true]
    exact ⟨fun h i hi => (hall i hi) ▸ h i hi, fun h i hi => (hall i hi).symm ▸ h i hi⟩

/-- `newConstsWFC` across `FEnv.pushAll L` agrees identically on `fe₁` vs `fe₂`
whenever `FEnv.pushAll L fe₁` and `FEnv.pushAll L fe₂` form a `ClosedExt` pair
and every `c ∈ L` is `ConstClosed` at `FEnv.pushAll L fe₁`. -/
theorem newConstsWFC_pushAll_eq {fe₁ fe₂ : FEnv md} {L : List (ConstantInfo md)}
    (hExt' : ClosedExt (FEnv.pushAll L fe₁) (FEnv.pushAll L fe₂))
    (hClosed : ∀ c ∈ L, ConstClosed (FEnv.pushAll L fe₁) c) :
    newConstsWFC fe₁ (FEnv.pushAll L fe₁) = newConstsWFC fe₂ (FEnv.pushAll L fe₂) := by
  unfold newConstsWFC
  rw [newConstsC_pushAll, newConstsC_pushAll]
  have hRev : ∀ c ∈ L.reverse, ConstClosed (FEnv.pushAll L fe₁) c :=
    fun c hc => hClosed c (List.mem_reverse.mp hc)
  generalize L.reverse = R at hRev ⊢
  induction R with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.all_cons, constWFC_ext hExt' (hRev c List.mem_cons_self),
      ih (fun d hd => hRev d (List.mem_cons_of_mem _ hd))]

/-- Monotonicity of `newConstsWFC` across `FEnv.pushAll L`. -/
theorem newConstsWFC_pushAll_mono {fe₁ fe₂ : FEnv md} {L : List (ConstantInfo md)}
    (hmono : ∀ k ci, (FEnv.pushAll L fe₁).find? k = some ci →
      (FEnv.pushAll L fe₂).find? k = some ci)
    (hwf : newConstsWFC fe₁ (FEnv.pushAll L fe₁) = true) :
    newConstsWFC fe₂ (FEnv.pushAll L fe₂) = true := by
  unfold newConstsWFC at hwf ⊢
  rw [newConstsC_pushAll] at hwf ⊢
  rw [List.all_eq_true] at hwf ⊢
  intro c hc
  exact constWFC_mono hmono (hwf c hc)

/-- `newNamesFreshC` across `FEnv.pushAll L` agrees identically on `fe₁` vs `fe₂`
when all constants in `L` are fresh in `fe₂`. -/
theorem newNamesFreshC_pushAll_eq {fe₁ fe₂ : FEnv md}
    (hExt : ClosedExt fe₁ fe₂) {L : List (ConstantInfo md)}
    (hFresh₂ : ∀ c ∈ L, fe₂.find? c.name = none) :
    newNamesFreshC fe₁ (FEnv.pushAll L fe₁) = newNamesFreshC fe₂ (FEnv.pushAll L fe₂) := by
  have hFresh₁ : ∀ c ∈ L, fe₁.find? c.name = none := by
    intro c hc
    cases hf : fe₁.find? c.name with
    | none => rfl
    | some cj =>
      have := hExt.ext _ _ hf
      rw [hFresh₂ c hc] at this
      exact nomatch this
  unfold newNamesFreshC
  rw [newConstsC_pushAll, newConstsC_pushAll]
  dsimp only
  have h1 : (L.reverse.map (·.name)).all (fun n => (fe₁.find? n).isNone) = true := by
    rw [List.all_eq_true]
    intro n hn
    rcases List.mem_map.mp hn with ⟨c, hc, rfl⟩
    simp [hFresh₁ c (List.mem_reverse.mp hc)]
  have h2 : (L.reverse.map (·.name)).all (fun n => (fe₂.find? n).isNone) = true := by
    rw [List.all_eq_true]
    intro n hn
    rcases List.mem_map.mp hn with ⟨c, hc, rfl⟩
    simp [hFresh₂ c (List.mem_reverse.mp hc)]
  rw [h1, h2]

end Ix.Kernel.Cached
