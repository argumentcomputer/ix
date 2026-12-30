module

public import IxCK.Kernel.Verify.Cached.KnotExt.Defs
public import IxCK.Kernel.Cached.CheckerC

public section

/-!
# Closed-extension invariance of `checkBlockS`: constructors, classes, positivity, and index sorts

Proves closed-extension invariance (`.ok`-transport and exact `CheckCM`
equality) together with `StateClosed` and `constsResolveFP`-closure
preservation for the post-formers stages of `checkBlockPassS` and
`checkBlockIdxSortsF`:

* Stage 1b (`BlockInstallF`): `checkStructDomsAtF_ext`,
  `checkBlockFieldSortsF_ext`, `checkBlockCtorF_ext`,
  `checkBlockMemberCtorsF_ext`, `checkBlockCtorsF_ext`;
* Context & classes (`BlockInstall`, `NestedAux`, `ClassRead`, `RecCheck`,
  `GenRec`): `blockNestCtx_ext`, `computeAuxClasses_ext`, `classKeyOf_ext`,
  `classMajors_ext`, `checkBlockClasses_ext`;
* Positivity & seeds (`Positivity`, `BlockInstall`): `nestPos_ext`,
  `nestRoot_ext`, `checkAbsCtorSorts_ext`, `checkAbsCtorSortsAll_ext`,
  `checkBlockPositivity_ext`, `nestSeeds_ext`;
* Index sorts (`SumInstallF`, `BlockInstallF`): `checkStructFieldSortsI_ext`,
  `checkStructFieldSortsIF_ext`, `checkBlockIdxSortsF_ext`;
* Pass assembly: `BlockPassClosed`, `checkBlockPassPostInds_ext`,
  `checkBlockPassS_ext`.
-/

namespace Ix.Kernel.Cached

open Ix.Kernel

/-! ## Private monad and `constsResolveFP` helpers -/

section Helpers

private theorem cm_bind_ok {α β : Type} {x : CheckCM md α} {k : α → CheckCM md β}
    {s s' : CState md} {b : β} (h : (x >>= k) s = .ok (b, s')) :
    ∃ a s₁, x s = .ok (a, s₁) ∧ k a s₁ = .ok (b, s') := by
  simp only [bind, StateT.bind, Except.bind] at h
  cases hx : x s with
  | error e => rw [hx] at h; exact nomatch h
  | ok p => rw [hx] at h; exact ⟨p.1, p.2, rfl, h⟩

private theorem cm_bind_eq {α β : Type} {x : CheckCM md α} {k : α → CheckCM md β}
    {s s₁ : CState md} {a : α} (hx : x s = .ok (a, s₁)) :
    (x >>= k) s = k a s₁ := by
  simp only [bind, StateT.bind, Except.bind, hx]

private theorem cm_bind_congr {α β : Type} {x y : CheckCM md α} {f g : α → CheckCM md β}
    {s : CState md} (hxy : x s = y s)
    (hfg : ∀ a s₁, x s = .ok (a, s₁) → f a s₁ = g a s₁) :
    (x >>= f) s = (y >>= g) s := by
  simp only [bind, StateT.bind, Except.bind]
  rw [← hxy]
  cases hx : x s with
  | error e => rfl
  | ok p => exact hfg p.1 p.2 hx

private theorem cm_pure_ok {α : Type} {a b : α} {s s' : CState md}
    (h : (pure a : CheckCM md α) s = .ok (b, s')) : b = a ∧ s' = s := by
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

private theorem cm_throw_ne_ok {α : Type} {e : CheckError md} {s : CState md} {r : α × CState md}
    (h : (throw e : CheckCM md α) s = .ok r) : False := by
  simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, Functor.map, Except.map] at h

private theorem cm_pure_bind {α β : Type} (a : α) (k : α → CheckCM md β) (s : CState md) :
    (pure a >>= k : CheckCM md β) s = k a s := rfl

private theorem cm_throw_bind_eq {α β : Type} (e : CheckError md)
    (k₁ k₂ : α → CheckCM md β) (s : CState md) :
    (throw e >>= k₁ : CheckCM md β) s = (throw e >>= k₂ : CheckCM md β) s := by
  simp [bind, StateT.bind, Except.bind, throw, throwThe, MonadExceptOf.throw, StateT.lift]

private theorem cm_throw_bind_ne_ok {α β : Type} {e : CheckError md} {k : α → CheckCM md β}
    {s : CState md} {r : β × CState md}
    (h : (throw e >>= k : CheckCM md β) s = .ok r) : False := by
  obtain ⟨_, _, ht, _⟩ := cm_bind_ok h
  exact cm_throw_ne_ok ht

private theorem cm_unwrapOr_ok {α : Type} {o : Option α} {e : CheckError md}
    {s s' : CState md} {a : α} (h : (unwrapOr o e : CheckCM md α) s = .ok (a, s')) :
    o = some a ∧ s = s' := by
  unfold unwrapOr at h
  cases ho : o with
  | none => rw [ho] at h; exact False.elim (cm_throw_ne_ok h)
  | some v =>
    rw [ho] at h
    obtain ⟨rfl, rfl⟩ := cm_pure_ok h
    exact ⟨rfl, rfl⟩

private theorem cm_unwrapOr_some {α : Type} (a : α) (e : CheckError md) (s : CState md) :
    (unwrapOr (some a) e : CheckCM md α) s = .ok (a, s) := rfl

private theorem cm_liftFueled_ok {α : Type} {what : String} {o : Option α}
    {s s' : CState md} {a : α} (h : (liftFueled what o : CheckCM md α) s = .ok (a, s')) :
    o = some a ∧ s' = s := by
  unfold liftFueled at h
  cases ho : o with
  | none => rw [ho] at h; exact False.elim (cm_throw_ne_ok h)
  | some v =>
    rw [ho] at h
    obtain ⟨rfl, rfl⟩ := cm_pure_ok h
    exact ⟨rfl, rfl⟩

private theorem cm_if_throw_ok {α : Type} {c : Prop} [Decidable c]
    {e : CheckError md} {k₁ : Unit → CheckCM md α} {k₂ : CheckCM md α}
    {s s' : CState md} {a : α}
    (h : (if c then throw e >>= k₁ else k₂) s = .ok (a, s')) :
    ¬c ∧ k₂ s = .ok (a, s') := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h
    exact False.elim (cm_throw_bind_ne_ok h)
  · simp only [hc, ↓reduceIte] at h
    exact ⟨hc, h⟩

private theorem cm_unless_throw_ok {α : Type} {c : Prop} [Decidable c]
    {e : CheckError md} {k₁ : Unit → CheckCM md α} {k₂ : CheckCM md α}
    {s s' : CState md} {a : α}
    (h : (if c then k₂ else throw e >>= k₁) s = .ok (a, s')) :
    c ∧ k₂ s = .ok (a, s') := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h
    exact ⟨hc, h⟩
  · simp only [hc, ↓reduceIte] at h
    exact False.elim (cm_throw_bind_ne_ok h)

private theorem option_bind_eq_some {α β : Type} {o : Option α} {f : α → Option β} {b : β}
    (h : (o >>= f) = some b) : ∃ a, o = some a ∧ f a = some b := by
  cases o with
  | none => exact nomatch h
  | some a => exact ⟨a, rfl, h⟩

private theorem option_mapM_mem {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
      ∀ y ∈ ys, ∃ x ∈ xs, f x = some y
  | [], _, h, y, hy => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; exact nomatch hy
  | x :: xs, _, h, y, hy => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := option_bind_eq_some h
    obtain ⟨bs, hbs, h⟩ := option_bind_eq_some h
    simp only [Option.pure_def, Option.some.injEq] at h
    subst h
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact ⟨x, List.mem_cons_self, hb⟩
    · obtain ⟨a, ha, hfa⟩ := option_mapM_mem hbs y hy'
      exact ⟨a, List.mem_cons_of_mem _ ha, hfa⟩

private theorem option_mapM_congr_some {α β : Type} {f g : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
      (∀ x ∈ xs, ∀ y, f x = some y → g x = some y) → xs.mapM g = some ys
  | [], _, h, _ => h
  | x :: xs, _, h, hfg => by
    rw [List.mapM_cons] at h ⊢
    obtain ⟨b, hb, h⟩ := option_bind_eq_some h
    obtain ⟨bs, hbs, h⟩ := option_bind_eq_some h
    rw [hfg x List.mem_cons_self b hb]
    simp only [bind, Option.bind]
    rw [option_mapM_congr_some hbs (fun a ha => hfg a (List.mem_cons_of_mem _ ha))]
    exact h

private theorem cr_eq_F {fe : FEnv md} {e : Expr md} :
    e.constsResolveF fe = constsResolveFP fe e :=
  constsResolveFP_spec.symm

private theorem cr_eq_FC {fe : FEnv md} {e : Expr md} :
    constsResolveFC fe e = constsResolveFP fe e :=
  constsResolveFC_spec.trans constsResolveFP_spec.symm

private theorem structWalkersC_resolve_eq_FP {fe : FEnv md} {e : Expr md} :
    structWalkersC.resolve fe e = constsResolveFP fe e :=
  cr_eq_FC

private theorem cr_fvarTypeD {fe : FEnv md} {e : Expr md}
    (h : constsResolveFP fe e = true) : constsResolveFP fe e.fvarTypeD = true := by
  cases e with
  | fvar _ ty => exact h
  | _ => exact h

private theorem cr_instPisWith {fe : FEnv md} :
    ∀ {as : List (Expr md)} {e b : Expr md},
      (∀ a ∈ as, constsResolveFP fe a = true) →
      constsResolveFP fe e = true →
      instPisWith as e = some b →
      constsResolveFP fe b = true
  | [], e, b, _, he, h => by
    simp only [instPisWith, Option.some.injEq] at h
    exact h ▸ he
  | a :: as, e, b, has, he, h => by
    cases e with
    | forallE dom body _ =>
      simp only [instPisWith] at h
      simp only [constsResolveFP_forallE, Bool.and_eq_true] at he
      exact cr_instPisWith (fun x hx => has x (List.mem_cons_of_mem _ hx))
        (constsResolveFP_instantiate1 (has a List.mem_cons_self) 0 he.2) h
    | _ => simp [instPisWith] at h

private theorem cr_openPisAtFvars {fe : FEnv md} :
    ∀ {n : Nat} {e : Expr md} {i : Nat} {fvs : List (Expr md)} {body : Expr md},
      constsResolveFP fe e = true →
      openPisAtFvars n e i = some (fvs, body) →
      (∀ x ∈ fvs, constsResolveFP fe x = true) ∧ constsResolveFP fe body = true
  | 0, e, _, fvs, body, he, h => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨(fun _ hx => nomatch hx), he⟩
  | n + 1, e, i, fvs, body, he, h => by
    cases e with
    | forallE dom b _ =>
      simp only [openPisAtFvars] at h
      simp only [constsResolveFP_forallE, Bool.and_eq_true] at he
      cases hop : openPisAtFvars n (b.instantiate1 (.fvar i dom)) (i + 1) with
      | none => rw [hop] at h; exact nomatch h
      | some p =>
        rw [hop] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hfv : constsResolveFP fe (.fvar i dom) = true := he.1
        obtain ⟨hfvs, hbod⟩ := cr_openPisAtFvars
          (constsResolveFP_instantiate1 hfv 0 he.2) hop
        refine ⟨fun x hx => ?_, hbod⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hfv
        · exact hfvs x hx'
    | _ => simp [openPisAtFvars] at h

private theorem cr_closeTelescope {fe : FEnv md} :
    ∀ {bs : List (Expr md × BinderMeta)} {i : Nat} {body : Expr md},
      (∀ b ∈ bs, constsResolveFP fe b.1 = true) →
      constsResolveFP fe body = true →
      constsResolveFP fe (closeTelescope bs i body) = true
  | [], _, _, _, hb => hb
  | (dom, bm) :: bs, i, body, hbs, hb => by
    simp only [closeTelescope, constsResolveFP_forallE, Bool.and_eq_true]
    refine ⟨hbs (dom, bm) List.mem_cons_self, ?_⟩
    exact constsResolveFP_abstract1 i 0
      (cr_closeTelescope (fun b hb' => hbs b (List.mem_cons_of_mem _ hb')) hb)

private theorem cr_replaceFVars {fe : FEnv md} {f : Nat → Option (Expr md)}
    (hf : ∀ i v, f i = some v → constsResolveFP fe v = true) :
    ∀ {e : Expr md}, constsResolveFP fe e = true →
      constsResolveFP fe (e.replaceFVars f) = true := by
  intro e
  induction e with
  | bvar _ | sort _ | lit _ | const _ _ => intro h; exact h
  | fvar i ty _ =>
    intro h
    simp only [Expr.replaceFVars]
    cases hfi : f i with
    | none => exact h
    | some v => exact hf i v hfi
  | app a b iha ihb =>
    intro h; simp only [constsResolveFP_app, Bool.and_eq_true] at h
    simp only [Expr.replaceFVars, constsResolveFP_app, Bool.and_eq_true]
    exact ⟨iha h.1, ihb h.2⟩
  | lam t b _ iht ihb =>
    intro h; simp only [constsResolveFP_lam, Bool.and_eq_true] at h
    simp only [Expr.replaceFVars, constsResolveFP_lam, Bool.and_eq_true]
    exact ⟨iht h.1, ihb h.2⟩
  | forallE t b _ iht ihb =>
    intro h; simp only [constsResolveFP_forallE, Bool.and_eq_true] at h
    simp only [Expr.replaceFVars, constsResolveFP_forallE, Bool.and_eq_true]
    exact ⟨iht h.1, ihb h.2⟩
  | letE t v b _ iht ihv ihb =>
    intro h; simp only [constsResolveFP_letE, Bool.and_eq_true] at h
    simp only [Expr.replaceFVars, constsResolveFP_letE, Bool.and_eq_true]
    exact ⟨⟨iht h.1.1, ihv h.1.2⟩, ihb h.2⟩
  | proj s i x ih =>
    intro h; simp only [constsResolveFP_proj, Bool.and_eq_true] at h
    simp only [Expr.replaceFVars, constsResolveFP_proj, Bool.and_eq_true]
    exact ⟨h.1, ih h.2⟩

private theorem cr_replaceFVarsMemo {fe : FEnv md} {f : Nat → Option (Expr md)}
    (hf : ∀ i v, f i = some v → constsResolveFP fe v = true) {e : Expr md}
    (he : constsResolveFP fe e = true) :
    constsResolveFP fe (e.replaceFVarsMemo f) = true := by
  rw [Expr.replaceFVarsMemo_eq]
  exact cr_replaceFVars hf he

private theorem cr_replaceApps {fe : FEnv md} {f : Key md → List Level → Option (Expr md)}
    {b n : Nat} (hf : ∀ c us v, f c us = some v → constsResolveFP fe v = true) :
    ∀ {e : Expr md}, constsResolveFP fe e = true →
      constsResolveFP fe (e.replaceApps f b n) = true := by
  intro e
  induction e with
  | bvar _ | sort _ | lit _ | fvar _ _ => intro h; exact h
  | const c us =>
    intro h
    simp only [Expr.replaceApps]
    cases ha : (Expr.const c us).appHole? f b n with
    | none => exact h
    | some v =>
      unfold Expr.appHole? at ha
      obtain ⟨p, _, hp⟩ := option_bind_eq_some ha
      exact hf p.1 p.2 v hp
  | app a x iha ihx =>
    intro h
    simp only [Expr.replaceApps]
    cases ha : (Expr.app a x).appHole? f b n with
    | some v =>
      unfold Expr.appHole? at ha
      obtain ⟨p, _, hp⟩ := option_bind_eq_some ha
      exact hf p.1 p.2 v hp
    | none =>
      simp only [constsResolveFP_app, Bool.and_eq_true] at h
      simp only [Option.getD_none, constsResolveFP_app, Bool.and_eq_true]
      exact ⟨iha h.1, ihx h.2⟩
  | lam t body _ iht ihb =>
    intro h; simp only [constsResolveFP_lam, Bool.and_eq_true] at h
    simp only [Expr.replaceApps, constsResolveFP_lam, Bool.and_eq_true]
    exact ⟨iht h.1, ihb h.2⟩
  | forallE t body _ iht ihb =>
    intro h; simp only [constsResolveFP_forallE, Bool.and_eq_true] at h
    simp only [Expr.replaceApps, constsResolveFP_forallE, Bool.and_eq_true]
    exact ⟨iht h.1, ihb h.2⟩
  | letE t v body _ iht ihv ihb =>
    intro h; simp only [constsResolveFP_letE, Bool.and_eq_true] at h
    simp only [Expr.replaceApps, constsResolveFP_letE, Bool.and_eq_true]
    exact ⟨⟨iht h.1.1, ihv h.1.2⟩, ihb h.2⟩
  | proj s i x ih =>
    intro h; simp only [constsResolveFP_proj, Bool.and_eq_true] at h
    simp only [Expr.replaceApps, constsResolveFP_proj, Bool.and_eq_true]
    exact ⟨h.1, ih h.2⟩

private theorem cr_replaceAppsMemo {fe : FEnv md} {f : Key md → List Level → Option (Expr md)}
    {b n : Nat} (hf : ∀ c us v, f c us = some v → constsResolveFP fe v = true) {e : Expr md}
    (he : constsResolveFP fe e = true) :
    constsResolveFP fe (e.replaceAppsMemo f b n) = true := by
  rw [Expr.replaceAppsMemo_eq]
  exact cr_replaceApps hf he

private theorem cr_nestPhs {fe : FEnv md} (n : Nat) :
    ∀ x ∈ (nestPhs n : List (Expr md)), constsResolveFP fe x = true := by
  intro x hx
  unfold nestPhs at hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  rfl

private theorem cr_nestCanonSub {fe : FEnv md} (names : List (Key md)) (us : List Level)
    (n : Nat) :
    ∀ c v r, nestCanonSub names us n c v = some r → constsResolveFP fe r = true := by
  intro c v r h
  unfold nestCanonSub at h
  split at h
  · cases hidx : names.findIdx? (· == c) with
    | none => rw [hidx] at h; exact nomatch h
    | some m =>
      rw [hidx] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h; rfl
  · exact nomatch h

private theorem cr_nestCanonCrest {fe : FEnv md} {names : List (Key md)} {us : List Level}
    {n : Nat} {cty crest : Expr md}
    (hcty : constsResolveFP fe cty = true)
    (h : nestCanonCrest names us n cty = some crest) :
    constsResolveFP fe crest = true := by
  unfold nestCanonCrest at h
  cases hi : instPisWith (nestPhs n) cty with
  | none => rw [hi] at h; exact nomatch h
  | some b =>
    rw [hi] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    exact cr_replaceAppsMemo (cr_nestCanonSub names us n)
      (cr_instPisWith (cr_nestPhs n) hcty hi)

private theorem cr_nestKeyMap {fe : FEnv md} {ds holes : List (Expr md)}
    (hds : ∀ d ∈ ds, constsResolveFP fe d = true)
    (hhs : ∀ h ∈ holes, constsResolveFP fe h = true) :
    ∀ i v, nestKeyMap ds holes i = some v → constsResolveFP fe v = true := by
  intro i v h
  unfold nestKeyMap at h
  split at h
  · exact hds v (List.mem_of_getElem? h)
  · exact hhs v (List.mem_of_getElem? h)

private theorem cr_nestCrest {fe : FEnv md} {names : List (Key md)} {us : List Level}
    {ds holes : List (Expr md)} {cty crest : Expr md}
    (hds : ∀ d ∈ ds, constsResolveFP fe d = true)
    (hhs : ∀ h ∈ holes, constsResolveFP fe h = true)
    (hcty : constsResolveFP fe cty = true)
    (h : nestCrest names us ds holes cty = some crest) :
    constsResolveFP fe crest = true := by
  unfold nestCrest at h
  cases hc : nestCanonCrest names us ds.length cty with
  | none => rw [hc] at h; exact nomatch h
  | some cc =>
    rw [hc] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    exact cr_replaceFVarsMemo (cr_nestKeyMap hds hhs) (cr_nestCanonCrest hcty hc)

private theorem cr_nestSeedOf {fe : FEnv md} {ctx : NestCtx md} {holes : List (Expr md)}
    {I : Key md} {us : List Level} {ds : List (Expr md)} {nPc : Nat}
    (hp : ∀ x ∈ ctx.params, constsResolveFP fe x = true)
    (hhs : ∀ h ∈ holes, constsResolveFP fe h = true)
    (hds : ∀ d ∈ ds, constsResolveFP fe d = true) :
    ∀ d ∈ (nestSeedOf ctx holes I us ds nPc).1.ds, constsResolveFP fe d = true := by
  intro d hd
  unfold nestSeedOf at hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
  exact cr_replaceFVarsMemo (cr_nestKeyMap hp hhs)
    (cr_replaceAppsMemo (cr_nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP) (hds x hx))

private theorem cr_targetCanonParams {fe : FEnv md} {params : List (Expr md)} {e : Expr md}
    (hp : ∀ x ∈ params, constsResolveFP fe x = true) (he : constsResolveFP fe e = true) :
    constsResolveFP fe (targetCanonParams params e) = true := by
  unfold targetCanonParams
  refine cr_replaceFVarsMemo (fun i v h => ?_) he
  split at h
  · exact hp v (List.mem_of_getElem? h)
  · exact nomatch h

/-! ## Private `blockOpsC` and `checkConstantValF` extension lemmas -/

private theorem blockOpsC_annotate_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (hKnot : KnotExtAt mode fe₁ fe₂ checkFuel) (env₁ env₂ : Env md)
    {d : Nat} {e : Expr md} {s : CState md}
    (he : constsResolveFP fe₁ e = true) (hs : StateClosed fe₁ s) :
    (blockOpsC mode fe₁).annotate env₁ d e s = (blockOpsC mode fe₂).annotate env₂ d e s ∧
    (∀ r s', (blockOpsC mode fe₁).annotate env₁ d e s = .ok (r, s') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s') := by
  simp only [blockOpsC, opE]
  split
  · exact hKnot.annotate d e s he hs
  · exact ⟨rfl, fun _ _ h => False.elim (cm_throw_ne_ok h)⟩

private theorem blockOpsC_inferType_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (hKnot : KnotExtAt mode fe₁ fe₂ checkFuel) (env₁ env₂ : Env md)
    {d : Nat} {e : Expr md} {s : CState md}
    (he : constsResolveFP fe₁ e = true) (hs : StateClosed fe₁ s) :
    (blockOpsC mode fe₁).inferType env₁ d e s = (blockOpsC mode fe₂).inferType env₂ d e s ∧
    (∀ r s', (blockOpsC mode fe₁).inferType env₁ d e s = .ok (r, s') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s') := by
  simp only [blockOpsC, opE]
  split
  · exact hKnot.infer d e s he hs
  · exact ⟨rfl, fun _ _ h => False.elim (cm_throw_ne_ok h)⟩

private theorem blockOpsC_isDefEq_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (hKnot : KnotExtAt mode fe₁ fe₂ checkFuel) (env₁ env₂ : Env md)
    {d : Nat} {a b : Expr md} {s : CState md}
    (ha : constsResolveFP fe₁ a = true) (hb : constsResolveFP fe₁ b = true)
    (hs : StateClosed fe₁ s) :
    (blockOpsC mode fe₁).isDefEq env₁ d a b s = (blockOpsC mode fe₂).isDefEq env₂ d a b s ∧
    (∀ r s', (blockOpsC mode fe₁).isDefEq env₁ d a b s = .ok (r, s') →
      StateClosed fe₁ s') := by
  simp only [blockOpsC, opB]
  split
  · exact hKnot.defeq d a b s ha hb hs
  · exact ⟨rfl, fun _ _ h => False.elim (cm_throw_ne_ok h)⟩

private theorem blockOpsC_ensureSort_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (hKnot : KnotExtAt mode fe₁ fe₂ checkFuel) (env₁ env₂ : Env md)
    {d : Nat} {e : Expr md} {s : CState md}
    (he : constsResolveFP fe₁ e = true) (hs : StateClosed fe₁ s) :
    (blockOpsC mode fe₁).ensureSort env₁ d e s = (blockOpsC mode fe₂).ensureSort env₂ d e s ∧
    (∀ u s', (blockOpsC mode fe₁).ensureSort env₁ d e s = .ok (u, s') →
      StateClosed fe₁ s') := by
  simp only [blockOpsC, opS]
  split
  · exact ensureSortI_ext hKnot he hs
  · exact ⟨rfl, fun _ _ h => False.elim (cm_throw_ne_ok h)⟩

private theorem blockOpsC_whnf_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (hKnot : KnotExtAt mode fe₁ fe₂ checkFuel) (env₁ env₂ : Env md)
    {d : Nat} {e : Expr md} {s : CState md}
    (he : constsResolveFP fe₁ e = true) (hs : StateClosed fe₁ s) :
    (blockOpsC mode fe₁).whnf env₁ d e s = (blockOpsC mode fe₂).whnf env₂ d e s ∧
    (∀ r s', (blockOpsC mode fe₁).whnf env₁ d e s = .ok (r, s') →
      constsResolveFP fe₁ r = true ∧ StateClosed fe₁ s') := by
  simp only [blockOpsC, opE]
  split
  · exact hKnot.whnf d e s he hs
  · exact ⟨rfl, fun _ _ h => False.elim (cm_throw_ne_ok h)⟩

private theorem blockOpsC_leqLevel_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (u v : Level) {s : CState md} (hs : StateClosed fe₁ s) :
    (blockOpsC mode fe₁).leqLevel u v s = (blockOpsC mode fe₂).leqLevel u v s ∧
    (∀ b s', (blockOpsC mode fe₁).leqLevel u v s = .ok (b, s') →
      StateClosed fe₁ s') :=
  ⟨rfl, fun _ _ h => isLeqLM_stateClosed hs h⟩

private theorem checkConstantValF_ext_aux {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (hExt : ClosedExt fe₁ fe₂) (hKnot : KnotExtAt mode fe₁ fe₂ checkFuel)
    {cv cvA : ConstantVal md} {s s' : CState md}
    (hFresh : fe₂.find? cv.name = none)
    (hRes : constsResolveFP fe₁ cv.type = true) (hs : StateClosed fe₁ s)
    (hRun : checkConstantValF (blockOpsC mode fe₁) fe₁ cv s = .ok (cvA, s')) :
    checkConstantValF (blockOpsC mode fe₂) fe₂ cv s = .ok (cvA, s') ∧
    cvA.name = cv.name ∧ constsResolveFP fe₁ cvA.type = true ∧ StateClosed fe₁ s' := by
  unfold checkConstantValF at hRun ⊢
  obtain ⟨h1, hRun⟩ := cm_if_throw_ok hRun
  have h1' : ¬((fe₂.find? cv.name).isSome = true) := by simp [hFresh]
  rw [if_neg h1']
  obtain ⟨h2, hRun⟩ := cm_if_throw_ok hRun
  rw [if_neg h2]
  obtain ⟨h3, hRun⟩ := cm_if_throw_ok hRun
  rw [if_neg h3]
  obtain ⟨h4, hRun⟩ := cm_unless_throw_ok hRun
  rw [if_pos h4]
  obtain ⟨h5, hRun⟩ := cm_unless_throw_ok hRun
  rw [if_pos h5]
  obtain ⟨h6, hRun⟩ := cm_if_throw_ok hRun
  rw [if_neg h6]
  dsimp only
  obtain ⟨ty, s₁, hty, hRun⟩ := cm_bind_ok hRun
  obtain ⟨haEq, haCl⟩ := blockOpsC_annotate_ext hKnot fe₁.env fe₂.env hRes hs
  obtain ⟨htyR, hs₁⟩ := haCl ty s₁ hty
  rw [cm_bind_eq (haEq.symm.trans hty)]
  obtain ⟨h7, hRun⟩ := cm_unless_throw_ok hRun
  rw [if_pos h7]
  obtain ⟨h8, hRun⟩ := cm_unless_throw_ok hRun
  have h8' : ty.constsResolveF fe₂ = true := by
    rw [cr_eq_F]; exact hExt.constsResolveFP_mono htyR
  rw [if_pos h8']
  obtain ⟨stype, s₂, hst, hRun⟩ := cm_bind_ok hRun
  obtain ⟨hiEq, hiCl⟩ := blockOpsC_inferType_ext hKnot fe₁.env fe₂.env htyR hs₁
  obtain ⟨hstR, hs₂⟩ := hiCl stype s₂ hst
  rw [cm_bind_eq (hiEq.symm.trans hst)]
  obtain ⟨u, s₃, hu, hRun⟩ := cm_bind_ok hRun
  obtain ⟨heEq, heCl⟩ := blockOpsC_ensureSort_ext hKnot fe₁.env fe₂.env hstR hs₂
  have hs₃ := heCl u s₃ hu
  rw [cm_bind_eq (heEq.symm.trans hu)]
  obtain ⟨rfl, rfl⟩ := cm_pure_ok hRun
  exact ⟨rfl, rfl, htyR, hs₃⟩

end Helpers

/-! ## Stage 1b & 2a: Constructors, field sorts, and index sorts -/

section CtorsAndSorts

/-- `checkStructDomsAtF` agrees on closed extensions and preserves `StateClosed`. -/
theorem checkStructDomsAtF_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (hKnot : KnotExtAt mode fe₁ fe₂ checkFuel) {off : Nat}
    {fvs doms : List (Expr md)}
    (hfvs : ∀ x ∈ fvs, constsResolveFP fe₁ x = true)
    (hdoms : ∀ d ∈ doms, constsResolveFP fe₁ d = true) :
    ∀ (n : Nat) (s : CState md), StateClosed fe₁ s →
      checkStructDomsAtF (blockOpsC mode fe₁) fe₁ off fvs doms n s =
        checkStructDomsAtF (blockOpsC mode fe₂) fe₂ off fvs doms n s ∧
      (∀ u s', checkStructDomsAtF (blockOpsC mode fe₁) fe₁ off fvs doms n s = .ok (u, s') →
        StateClosed fe₁ s')
  | 0, s, hs => ⟨rfl, fun _ _ h => (cm_pure_ok h).2 ▸ hs⟩
  | j + 1, s, hs => by
    unfold checkStructDomsAtF
    cases ha : fvs[j]? with
    | none =>
      simp only [unwrapOr]
      exact ⟨cm_throw_bind_eq _ _ _ _, fun _ _ h => False.elim (cm_throw_bind_ne_ok h)⟩
    | some a =>
      simp only [unwrapOr, cm_pure_bind]
      cases hb : doms[j]? with
      | none =>
        exact ⟨cm_throw_bind_eq _ _ _ _, fun _ _ h => False.elim (cm_throw_bind_ne_ok h)⟩
      | some b =>
        simp only [cm_pure_bind]
        have haR : constsResolveFP fe₁ a.fvarTypeD = true :=
          cr_fvarTypeD (hfvs a (List.mem_of_getElem? ha))
        have hbR : constsResolveFP fe₁ b = true := hdoms b (List.mem_of_getElem? hb)
        obtain ⟨hdEq, hdCl⟩ := blockOpsC_isDefEq_ext hKnot fe₁.env fe₂.env haR hbR hs
        constructor
        · refine cm_bind_congr hdEq fun eq s₁ heq => ?_
          have hs₁ := hdCl eq s₁ heq
          cases eq
          · exact cm_throw_bind_eq _ _ _ _
          · exact (checkStructDomsAtF_ext hKnot hfvs hdoms j s₁ hs₁).1
        · intro u s' hok
          obtain ⟨eq, s₁, heq, hok⟩ := cm_bind_ok hok
          have hs₁ := hdCl eq s₁ heq
          cases eq
          · exact False.elim (cm_throw_bind_ne_ok hok)
          · exact (checkStructDomsAtF_ext hKnot hfvs hdoms j s₁ hs₁).2 u s' hok

/-- `checkBlockFieldSortsF` agrees on closed extensions and preserves `StateClosed`. -/
theorem checkBlockFieldSortsF_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (hKnot : KnotExtAt mode fe₁ fe₂ checkFuel) {isProp : Bool} {sr : Level} {nP : Nat}
    {fvs idxArgs : List (Expr md)}
    (hfvs : ∀ x ∈ fvs, constsResolveFP fe₁ x = true) :
    ∀ (n : Nat) (s : CState md), StateClosed fe₁ s →
      checkBlockFieldSortsF (blockOpsC mode fe₁) fe₁ isProp sr nP fvs idxArgs n s =
        checkBlockFieldSortsF (blockOpsC mode fe₂) fe₂ isProp sr nP fvs idxArgs n s ∧
      (∀ r s', checkBlockFieldSortsF (blockOpsC mode fe₁) fe₁ isProp sr nP fvs idxArgs n s =
        .ok (r, s') → StateClosed fe₁ s')
  | 0, s, hs => ⟨rfl, fun _ _ h => (cm_pure_ok h).2 ▸ hs⟩
  | j + 1, s, hs => by
    unfold checkBlockFieldSortsF
    cases hf : fvs[j]? with
    | none =>
      simp only [unwrapOr]
      exact ⟨cm_throw_bind_eq _ _ _ _, fun _ _ h => False.elim (cm_throw_bind_ne_ok h)⟩
    | some fv =>
      simp only [unwrapOr, cm_pure_bind]
      have hfvR : constsResolveFP fe₁ fv.fvarTypeD = true :=
        cr_fvarTypeD (hfvs fv (List.mem_of_getElem? hf))
      obtain ⟨hiEq, hiCl⟩ := blockOpsC_inferType_ext hKnot fe₁.env fe₂.env hfvR hs
      constructor
      · refine cm_bind_congr hiEq fun ty s₁ hty => ?_
        obtain ⟨htyR, hs₁⟩ := hiCl ty s₁ hty
        obtain ⟨heEq, heCl⟩ := blockOpsC_ensureSort_ext hKnot fe₁.env fe₂.env htyR hs₁
        refine cm_bind_congr heEq fun u s₂ hu => ?_
        have hs₂ := heCl u s₂ hu
        cases isProp
        · simp only [Bool.not_false, ↓reduceIte]
          obtain ⟨hlEq, hlCl⟩ := blockOpsC_leqLevel_ext (mode := mode) (fe₁ := fe₁) (fe₂ := fe₂) u sr hs₂
          refine cm_bind_congr hlEq fun b s₃ hb => ?_
          have hs₃ := hlCl b s₃ hb
          cases b
          · exact cm_throw_bind_eq _ _ _ _
          · exact cm_bind_congr (checkBlockFieldSortsF_ext hKnot hfvs j s₃ hs₃).1
              fun _ _ _ => rfl
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact cm_bind_congr (checkBlockFieldSortsF_ext hKnot hfvs j s₂ hs₂).1
            fun _ _ _ => rfl
      · intro r s' hok
        obtain ⟨ty, s₁, hty, hok⟩ := cm_bind_ok hok
        obtain ⟨htyR, hs₁⟩ := hiCl ty s₁ hty
        obtain ⟨u, s₂, hu, hok⟩ := cm_bind_ok hok
        have hs₂ := (blockOpsC_ensureSort_ext hKnot fe₁.env fe₂.env htyR hs₁).2 u s₂ hu
        cases isProp
        · simp only [Bool.not_false, ↓reduceIte] at hok
          obtain ⟨b, s₃, hb, hok⟩ := cm_bind_ok hok
          have hs₃ := (blockOpsC_leqLevel_ext (mode := mode) (fe₁ := fe₁) (fe₂ := fe₂) u sr hs₂).2 b s₃ hb
          cases b
          · exact False.elim (cm_throw_bind_ne_ok hok)
          · obtain ⟨res, s₄, hres, hok⟩ := cm_bind_ok hok
            have hs₄ := (checkBlockFieldSortsF_ext hKnot hfvs j s₃ hs₃).2 res s₄ hres
            exact (cm_pure_ok hok).2 ▸ hs₄
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
          obtain ⟨res, s₄, hres, hok⟩ := cm_bind_ok hok
          have hs₄ := (checkBlockFieldSortsF_ext hKnot hfvs j s₂ hs₂).2 res s₄ hres
          exact (cm_pure_ok hok).2 ▸ hs₄

/-- `checkStructFieldSortsI` agrees on closed extensions and preserves `StateClosed`
(for arbitrary ignored `Env md` arguments). -/
theorem checkStructFieldSortsI_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (hKnot : KnotExtAt mode fe₁ fe₂ checkFuel) (env₁ env₂ : Env md)
    {isProp large : Bool} {sr : Level} {nP : Nat}
    {fvs idxArgs : List (Expr md)}
    (hfvs : ∀ x ∈ fvs, constsResolveFP fe₁ x = true) :
    ∀ (n : Nat) (s : CState md), StateClosed fe₁ s →
      checkStructFieldSortsI (blockOpsC mode fe₁) env₁ isProp large sr nP fvs idxArgs n s =
        checkStructFieldSortsI (blockOpsC mode fe₂) env₂ isProp large sr nP fvs idxArgs n s ∧
      (∀ r s', checkStructFieldSortsI (blockOpsC mode fe₁) env₁ isProp large sr nP fvs idxArgs n s =
        .ok (r, s') → StateClosed fe₁ s')
  | 0, s, hs => ⟨rfl, fun _ _ h => (cm_pure_ok h).2 ▸ hs⟩
  | j + 1, s, hs => by
    unfold checkStructFieldSortsI
    cases hf : fvs[j]? with
    | none =>
      simp only [unwrapOr]
      exact ⟨cm_throw_bind_eq _ _ _ _, fun _ _ h => False.elim (cm_throw_bind_ne_ok h)⟩
    | some fv =>
      simp only [unwrapOr, cm_pure_bind]
      have hfvR : constsResolveFP fe₁ fv.fvarTypeD = true :=
        cr_fvarTypeD (hfvs fv (List.mem_of_getElem? hf))
      obtain ⟨hiEq, hiCl⟩ := blockOpsC_inferType_ext hKnot env₁ env₂ hfvR hs
      constructor
      · refine cm_bind_congr hiEq fun ty s₁ hty => ?_
        obtain ⟨htyR, hs₁⟩ := hiCl ty s₁ hty
        obtain ⟨heEq, heCl⟩ := blockOpsC_ensureSort_ext hKnot env₁ env₂ htyR hs₁
        refine cm_bind_congr heEq fun u s₂ hu => ?_
        have hs₂ := heCl u s₂ hu
        cases isProp
        · simp only [Bool.not_false, ↓reduceIte]
          obtain ⟨hlEq, hlCl⟩ := blockOpsC_leqLevel_ext (mode := mode) (fe₁ := fe₁) (fe₂ := fe₂) u sr hs₂
          refine cm_bind_congr hlEq fun b s₃ hb => ?_
          have hs₃ := hlCl b s₃ hb
          cases b
          · exact cm_throw_bind_eq _ _ _ _
          · exact cm_bind_congr (checkStructFieldSortsI_ext hKnot env₁ env₂ hfvs j s₃ hs₃).1
              fun _ _ _ => rfl
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases large
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact cm_bind_congr (checkStructFieldSortsI_ext hKnot env₁ env₂ hfvs j s₂ hs₂).1
              fun _ _ _ => rfl
          · simp only [↓reduceIte]
            split
            · exact cm_bind_congr (checkStructFieldSortsI_ext hKnot env₁ env₂ hfvs j s₂ hs₂).1
                fun _ _ _ => rfl
            · exact cm_throw_bind_eq _ _ _ _
      · intro r s' hok
        obtain ⟨ty, s₁, hty, hok⟩ := cm_bind_ok hok
        obtain ⟨htyR, hs₁⟩ := hiCl ty s₁ hty
        obtain ⟨u, s₂, hu, hok⟩ := cm_bind_ok hok
        have hs₂ := (blockOpsC_ensureSort_ext hKnot env₁ env₂ htyR hs₁).2 u s₂ hu
        cases isProp
        · simp only [Bool.not_false, ↓reduceIte] at hok
          obtain ⟨b, s₃, hb, hok⟩ := cm_bind_ok hok
          have hs₃ := (blockOpsC_leqLevel_ext (mode := mode) (fe₁ := fe₁) (fe₂ := fe₂) u sr hs₂).2 b s₃ hb
          cases b
          · exact False.elim (cm_throw_bind_ne_ok hok)
          · obtain ⟨res, s₄, hres, hok⟩ := cm_bind_ok hok
            have hs₄ := (checkStructFieldSortsI_ext hKnot env₁ env₂ hfvs j s₃ hs₃).2 res s₄ hres
            exact (cm_pure_ok hok).2 ▸ hs₄
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
          cases large
          · simp only [Bool.false_eq_true, ↓reduceIte] at hok
            obtain ⟨res, s₄, hres, hok⟩ := cm_bind_ok hok
            have hs₄ := (checkStructFieldSortsI_ext hKnot env₁ env₂ hfvs j s₂ hs₂).2 res s₄ hres
            exact (cm_pure_ok hok).2 ▸ hs₄
          · simp only [↓reduceIte] at hok
            split at hok
            · obtain ⟨res, s₄, hres, hok⟩ := cm_bind_ok hok
              have hs₄ := (checkStructFieldSortsI_ext hKnot env₁ env₂ hfvs j s₂ hs₂).2 res s₄ hres
              exact (cm_pure_ok hok).2 ▸ hs₄
            · exact False.elim (cm_throw_bind_ne_ok hok)

/-- `checkStructFieldSortsIF` agrees on closed extensions and preserves `StateClosed`. -/
theorem checkStructFieldSortsIF_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (hKnot : KnotExtAt mode fe₁ fe₂ checkFuel) {isProp large : Bool} {sr : Level} {nP : Nat}
    {fvs idxArgs : List (Expr md)}
    (hfvs : ∀ x ∈ fvs, constsResolveFP fe₁ x = true) :
    ∀ (n : Nat) (s : CState md), StateClosed fe₁ s →
      checkStructFieldSortsIF (blockOpsC mode fe₁) fe₁ isProp large sr nP fvs idxArgs n s =
        checkStructFieldSortsIF (blockOpsC mode fe₂) fe₂ isProp large sr nP fvs idxArgs n s ∧
      (∀ r s', checkStructFieldSortsIF (blockOpsC mode fe₁) fe₁ isProp large sr nP fvs idxArgs n s =
        .ok (r, s') → StateClosed fe₁ s') := by
  have hEq : ∀ (fe : FEnv md) (n : Nat),
      checkStructFieldSortsIF (blockOpsC mode fe) fe isProp large sr nP fvs idxArgs n =
      checkStructFieldSortsI (blockOpsC mode fe) fe.env isProp large sr nP fvs idxArgs n := by
    intro fe n
    induction n with
    | zero => rfl
    | succ j ih =>
      unfold checkStructFieldSortsIF checkStructFieldSortsI
      simp only [ih]
  intro n s hs
  rw [hEq fe₁ n, hEq fe₂ n]
  exact checkStructFieldSortsI_ext hKnot fe₁.env fe₂.env hfvs n s hs

/-- `checkBlockCtorF` transports `.ok` across closed extensions `(fe₀₁, fe₁₁) → (fe₀₂, fe₁₂)`,
preserving `cvCa.name`, `constsResolveFP fe₁₁ cvCa.type`, and `StateClosed fe₁₁`. -/
theorem checkBlockCtorF_ext {mode : CheckMode} {fe₀₁ fe₀₂ fe₁₁ fe₁₂ : FEnv md}
    (hExt₀ : ClosedExt fe₀₁ fe₀₂) (hExt₁ : ClosedExt fe₁₁ fe₁₂)
    (hKnot₁ : KnotExtAt mode fe₁₁ fe₁₂ checkFuel)
    {p : BlockShape md} {ms : MemberShape md} {cvTa cvC : ConstantVal md} {nF : Nat}
    {s s' : CState md} {cvCa : ConstantVal md} {sorts : List Level} {sub : Bool}
    (hFresh : fe₁₂.find? cvC.name = none)
    (hCvC : constsResolveFP fe₁₁ cvC.type = true)
    (hCvTa : constsResolveFP fe₁₁ cvTa.type = true)
    (hs : StateClosed fe₁₁ s)
    (hRun : checkBlockCtorF (blockOpsC mode fe₁₁) structWalkersC fe₀₁ fe₁₁ p ms cvTa cvC nF s =
      .ok ((cvCa, sorts, sub), s')) :
    checkBlockCtorF (blockOpsC mode fe₁₂) structWalkersC fe₀₂ fe₁₂ p ms cvTa cvC nF s =
      .ok ((cvCa, sorts, sub), s') ∧
    cvCa.name = cvC.name ∧ constsResolveFP fe₁₁ cvCa.type = true ∧ StateClosed fe₁₁ s' := by
  unfold checkBlockCtorF at hRun ⊢
  obtain ⟨cvCa', s₁, hc1, hRun1⟩ := cm_bind_ok hRun
  obtain ⟨hc1₂, hNm, hCvCaR, hs₁⟩ := checkConstantValF_ext_aux hExt₁ hKnot₁ hFresh hCvC hs hc1
  rw [cm_bind_eq hc1₂]
  obtain ⟨⟨_, cbody⟩, s₂, hsp, hRun2⟩ := cm_bind_ok hRun1
  rw [cm_bind_eq hsp]
  obtain ⟨_, rfl⟩ := cm_unwrapOr_ok hsp
  dsimp only at hRun2 ⊢
  obtain ⟨hResid, hRun3⟩ := cm_unless_throw_ok hRun2
  rw [if_pos hResid]
  obtain ⟨cq, s₃, hcqRun, hRun4⟩ := cm_bind_ok hRun3
  rw [cm_bind_eq hcqRun]
  obtain ⟨hcq, rfl⟩ := cm_unwrapOr_ok hcqRun
  obtain ⟨tq, s₄, htqRun, hRun5⟩ := cm_bind_ok hRun4
  rw [cm_bind_eq htqRun]
  obtain ⟨htq, rfl⟩ := cm_unwrapOr_ok htqRun
  obtain ⟨hcqFvs, hcqBod⟩ := cr_openPisAtFvars hCvCaR hcq
  obtain ⟨htqFvs, _⟩ := cr_openPisAtFvars hCvTa htq
  have htqDoms : ∀ d ∈ tq.1.map Expr.fvarTypeD, constsResolveFP fe₁₁ d = true := by
    intro d hd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
    exact cr_fvarTypeD (htqFvs x hx)
  obtain ⟨_, s₅, hdoms, hRun6⟩ := cm_bind_ok hRun5
  obtain ⟨hdEq, hdCl⟩ := checkStructDomsAtF_ext hKnot₁ hcqFvs htqDoms p.nP s₁ hs₁
  have hs₅ := hdCl () s₅ hdoms
  rw [cm_bind_eq (hdEq.symm.trans hdoms)]
  obtain ⟨xq, s₆, hxqRun, hRun7⟩ := cm_bind_ok hRun6
  rw [cm_bind_eq hxqRun]
  obtain ⟨hxq, rfl⟩ := cm_unwrapOr_ok hxqRun
  obtain ⟨hxqFvs, _⟩ := cr_openPisAtFvars hcqBod hxq
  obtain ⟨hOpenRes, hRun8⟩ := cm_unless_throw_ok hRun7
  rw [if_pos hOpenRes]
  obtain ⟨hFds1, hRun9⟩ := cm_unless_throw_ok hRun8
  have hFds2 : (xq.1.all fun x => structWalkersC.resolve fe₁₂ x.fvarTypeD) = true := by
    rw [List.all_eq_true] at hFds1 ⊢
    intro x hx
    rw [structWalkersC_resolve_eq_FP]
    exact hExt₁.constsResolveFP_mono (by rw [← structWalkersC_resolve_eq_FP]; exact hFds1 x hx)
  rw [if_pos hFds2]
  obtain ⟨hIdx1, hRun10⟩ := cm_unless_throw_ok hRun9
  have hIdx2 : ((xq.2.getAppArgs.drop p.nP).all fun e =>
      structWalkersC.resolve fe₀₂ e && e.memberFree p.memberNames) = true := by
    rw [List.all_eq_true] at hIdx1 ⊢
    intro e he
    have h1 := hIdx1 e he
    simp only [Bool.and_eq_true] at h1 ⊢
    exact ⟨by
      rw [structWalkersC_resolve_eq_FP]
      exact hExt₀.constsResolveFP_mono (by rw [← structWalkersC_resolve_eq_FP]; exact h1.1),
      h1.2⟩
  rw [if_pos hIdx2]
  obtain ⟨⟨sorts', sub'⟩, s₇, hfs, hRun11⟩ := cm_bind_ok hRun10
  obtain ⟨hfsEq, hfsCl⟩ := checkBlockFieldSortsF_ext hKnot₁ hxqFvs nF s₅ hs₅
  have hs₇ := hfsCl (sorts', sub') s₇ hfs
  rw [cm_bind_eq (hfsEq.symm.trans hfs)]
  dsimp only at hRun11 ⊢
  obtain ⟨hEqOut, rfl⟩ := cm_pure_ok hRun11
  obtain ⟨rfl, rfl, rfl⟩ := hEqOut
  exact ⟨rfl, hNm, hCvCaR, hs₇⟩

/-- `checkBlockMemberCtorsF` transports `.ok` across closed extensions. -/
theorem checkBlockMemberCtorsF_ext {mode : CheckMode} {fe₀₁ fe₀₂ fe₁₁ fe₁₂ : FEnv md}
    (hExt₀ : ClosedExt fe₀₁ fe₀₂) (hExt₁ : ClosedExt fe₁₁ fe₁₂)
    (hKnot₁ : KnotExtAt mode fe₁₁ fe₁₂ checkFuel)
    {p : BlockShape md} {ms : MemberShape md} {cvTa : ConstantVal md}
    (hCvTa : constsResolveFP fe₁₁ cvTa.type = true) :
    ∀ {cs : List (ConstantVal md × Nat)} {s s' : CState md}
      {ctorsA : List (ConstantVal md × Nat)} {sortss : List (List Level)} {sub : Bool},
      (∀ c ∈ cs, fe₁₂.find? c.1.name = none) →
      (∀ c ∈ cs, constsResolveFP fe₁₁ c.1.type = true) →
      StateClosed fe₁₁ s →
      checkBlockMemberCtorsF (blockOpsC mode fe₁₁) structWalkersC fe₀₁ fe₁₁ p ms cvTa cs s =
        .ok ((ctorsA, sortss, sub), s') →
      checkBlockMemberCtorsF (blockOpsC mode fe₁₂) structWalkersC fe₀₂ fe₁₂ p ms cvTa cs s =
        .ok ((ctorsA, sortss, sub), s') ∧
      (∀ c ∈ ctorsA, constsResolveFP fe₁₁ c.1.type = true) ∧
      ctorsA.map (·.1.name) = cs.map (·.1.name) ∧
      StateClosed fe₁₁ s'
  | [], s, s', ctorsA, sortss, sub, _, _, hs, hRun => by
    unfold checkBlockMemberCtorsF at hRun ⊢
    obtain ⟨hEq, rfl⟩ := cm_pure_ok hRun
    obtain ⟨rfl, rfl, rfl⟩ := hEq
    exact ⟨rfl, (fun _ h => nomatch h), rfl, hs⟩
  | c :: cs, s, s', ctorsA, sortss, sub, hFr, hRes, hs, hRun => by
    unfold checkBlockMemberCtorsF at hRun ⊢
    obtain ⟨⟨cvCa, sorts, sub1⟩, s₁, h1, hRun⟩ := cm_bind_ok hRun
    obtain ⟨h1₂, hNm1, hCvCaR, hs₁⟩ := checkBlockCtorF_ext hExt₀ hExt₁ hKnot₁
      (hFr c List.mem_cons_self) (hRes c List.mem_cons_self) hCvTa hs h1
    rw [cm_bind_eq h1₂]
    dsimp only at hRun ⊢
    obtain ⟨⟨rest, srest, subRest⟩, s₂, h2, hRun⟩ := cm_bind_ok hRun
    obtain ⟨h2₂, hRestR, hRestNm, hs₂⟩ := checkBlockMemberCtorsF_ext hExt₀ hExt₁ hKnot₁ hCvTa
      (fun x hx => hFr x (List.mem_cons_of_mem _ hx))
      (fun x hx => hRes x (List.mem_cons_of_mem _ hx)) hs₁ h2
    rw [cm_bind_eq h2₂]
    dsimp only at hRun ⊢
    obtain ⟨hEq, rfl⟩ := cm_pure_ok hRun
    obtain ⟨rfl, rfl, rfl⟩ := hEq
    refine ⟨rfl, fun x hx => ?_, ?_, hs₂⟩
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact hCvCaR
      · exact hRestR x hx'
    · simp [hNm1, hRestNm]

/-- `checkBlockCtorsF` transports `.ok` across closed extensions. -/
theorem checkBlockCtorsF_ext {mode : CheckMode} {fe₀₁ fe₀₂ fe₁₁ fe₁₂ : FEnv md}
    (hExt₀ : ClosedExt fe₀₁ fe₀₂) (hExt₁ : ClosedExt fe₁₁ fe₁₂)
    (hKnot₁ : KnotExtAt mode fe₁₁ fe₁₂ checkFuel) {p : BlockShape md} :
    ∀ {xs : List (MemberShape md × ConstantVal md)} {s s' : CState md}
      {ctorsAs : List (List (ConstantVal md × Nat))} {sortsss : List (List (List Level))}
      {sub : Bool},
      (∀ x ∈ xs, constsResolveFP fe₁₁ x.2.type = true) →
      (∀ x ∈ xs, ∀ c ∈ x.1.ctors, fe₁₂.find? c.1.name = none) →
      (∀ x ∈ xs, ∀ c ∈ x.1.ctors, constsResolveFP fe₁₁ c.1.type = true) →
      StateClosed fe₁₁ s →
      checkBlockCtorsF (blockOpsC mode fe₁₁) structWalkersC fe₀₁ fe₁₁ p xs s =
        .ok ((ctorsAs, sortsss, sub), s') →
      checkBlockCtorsF (blockOpsC mode fe₁₂) structWalkersC fe₀₂ fe₁₂ p xs s =
        .ok ((ctorsAs, sortsss, sub), s') ∧
      (∀ cs ∈ ctorsAs, ∀ c ∈ cs, constsResolveFP fe₁₁ c.1.type = true) ∧
      (∀ cs ∈ ctorsAs, ∀ c ∈ cs, ∃ x ∈ xs, ∃ c₀ ∈ x.1.ctors, c.1.name = c₀.1.name) ∧
      StateClosed fe₁₁ s'
  | [], s, s', ctorsAs, sortsss, sub, _, _, _, hs, hRun => by
    unfold checkBlockCtorsF at hRun ⊢
    obtain ⟨hEq, rfl⟩ := cm_pure_ok hRun
    obtain ⟨rfl, rfl, rfl⟩ := hEq
    exact ⟨rfl, (fun _ h => nomatch h), (fun _ h => nomatch h), hs⟩
  | (ms, cvTa) :: rest, s, s', ctorsAs, sortsss, sub, hTys, hFr, hRes, hs, hRun => by
    unfold checkBlockCtorsF at hRun ⊢
    obtain ⟨⟨ctorsA, sortss, sub1⟩, s₁, h1, hRun⟩ := cm_bind_ok hRun
    obtain ⟨h1₂, hR1, hNm1, hs₁⟩ := checkBlockMemberCtorsF_ext hExt₀ hExt₁ hKnot₁
      (hTys (ms, cvTa) List.mem_cons_self)
      (hFr (ms, cvTa) List.mem_cons_self)
      (hRes (ms, cvTa) List.mem_cons_self) hs h1
    rw [cm_bind_eq h1₂]
    dsimp only at hRun ⊢
    obtain ⟨⟨restC, restS, restSub⟩, s₂, h2, hRun⟩ := cm_bind_ok hRun
    obtain ⟨h2₂, hR2, hNm2, hs₂⟩ := checkBlockCtorsF_ext hExt₀ hExt₁ hKnot₁
      (fun x hx => hTys x (List.mem_cons_of_mem _ hx))
      (fun x hx => hFr x (List.mem_cons_of_mem _ hx))
      (fun x hx => hRes x (List.mem_cons_of_mem _ hx)) hs₁ h2
    rw [cm_bind_eq h2₂]
    dsimp only at hRun ⊢
    obtain ⟨hEq, rfl⟩ := cm_pure_ok hRun
    obtain ⟨rfl, rfl, rfl⟩ := hEq
    refine ⟨rfl, fun cs hcs => ?_, fun cs hcs c hc => ?_, hs₂⟩
    · rcases List.mem_cons.mp hcs with rfl | hcs'
      · exact hR1
      · exact hR2 cs hcs'
    · rcases List.mem_cons.mp hcs with rfl | hcs'
      · have hmem : c.1.name ∈ cs.map (·.1.name) := List.mem_map.mpr ⟨c, hc, rfl⟩
        rw [hNm1] at hmem
        obtain ⟨c₀, hc₀, hcn⟩ := List.mem_map.mp hmem
        exact ⟨(ms, cvTa), List.mem_cons_self, c₀, hc₀, hcn.symm⟩
      · obtain ⟨x, hx, c₀, hc₀, hcn⟩ := hNm2 cs hcs' c hc
        exact ⟨x, List.mem_cons_of_mem _ hx, c₀, hc₀, hcn⟩

/-- `checkBlockIdxSortsF` agrees on closed extensions and preserves `StateClosed`. -/
theorem checkBlockIdxSortsF_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (hKnot : KnotExtAt mode fe₁ fe₂ checkFuel) {p : BlockShape md} :
    ∀ {xs : List (MemberShape md × ConstantVal md)} (s : CState md),
      (∀ x ∈ xs, constsResolveFP fe₁ x.2.type = true) →
      StateClosed fe₁ s →
      checkBlockIdxSortsF (blockOpsC mode fe₁) fe₁ p xs s =
        checkBlockIdxSortsF (blockOpsC mode fe₂) fe₂ p xs s ∧
      (∀ r s', checkBlockIdxSortsF (blockOpsC mode fe₁) fe₁ p xs s = .ok (r, s') →
        StateClosed fe₁ s')
  | [], s, _, hs => ⟨rfl, fun _ _ h => (cm_pure_ok h).2 ▸ hs⟩
  | (ms, cvTa) :: rest, s, hTys, hs => by
    unfold checkBlockIdxSortsF
    cases htq : openPisAtFvars (p.nP + ms.nIdx) cvTa.type 0 with
    | none =>
      simp only [unwrapOr]
      exact ⟨cm_throw_bind_eq _ _ _ _, fun _ _ h => False.elim (cm_throw_bind_ne_ok h)⟩
    | some tq =>
      simp only [unwrapOr, cm_pure_bind]
      obtain ⟨htqFvs, _⟩ := cr_openPisAtFvars (hTys (ms, cvTa) List.mem_cons_self) htq
      have hDrop : ∀ x ∈ tq.1.drop p.nP, constsResolveFP fe₁ x = true :=
        fun x hx => htqFvs x (List.mem_of_mem_drop hx)
      obtain ⟨hsEq, hsCl⟩ := checkStructFieldSortsIF_ext hKnot hDrop ms.nIdx s hs
      constructor
      · refine cm_bind_congr hsEq fun isorts s₁ his => ?_
        have hs₁ := hsCl isorts s₁ his
        exact cm_bind_congr
          (checkBlockIdxSortsF_ext hKnot s₁ (fun x hx => hTys x (List.mem_cons_of_mem _ hx)) hs₁).1
          fun _ _ _ => rfl
      · intro r s' hok
        obtain ⟨isorts, s₁, his, hok⟩ := cm_bind_ok hok
        have hs₁ := hsCl isorts s₁ his
        obtain ⟨rs, s₂, hrs, hok⟩ := cm_bind_ok hok
        have hs₂ := (checkBlockIdxSortsF_ext hKnot s₁
          (fun x hx => hTys x (List.mem_cons_of_mem _ hx)) hs₁).2 rs s₂ hrs
        exact (cm_pure_ok hok).2 ▸ hs₂

end CtorsAndSorts

/-! ## Stage 1c: Nest context, auxiliary classes, and recursor class reading -/

section ContextAndClasses

private inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : ListRel R [] []
  | cons {a b as bs} : R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

private theorem ListRel.mem_right {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : ListRel R as bs) : ∀ b ∈ bs, ∃ a ∈ as, R a b := by
  induction h with
  | nil => intro _ hb; exact nomatch hb
  | cons hab _ ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, hR⟩ := ih b hb'
      exact ⟨a, List.mem_cons_of_mem _ ha, hR⟩

private theorem ListRel.map_eq {α β γ : Type} {R : α → β → Prop} {f : α → γ} {g : β → γ}
    {as : List α} {bs : List β} (hfg : ∀ a b, R a b → g b = f a) (h : ListRel R as bs) :
    bs.map g = as.map f := by
  induction h with
  | nil => rfl
  | cons hab _ ih => simp [hfg _ _ hab, ih]

private theorem mem_of_findIdx?_eq_some {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {xs : List α} {a : α} {t : Nat}, xs.findIdx? (· == a) = some t → a ∈ xs
  | [], _, _, h => by simp [List.findIdx?, List.findIdx?.go] at h
  | x :: xs, a, t, h => by
    rw [List.findIdx?_cons] at h
    cases hbeq : (x == a) with
    | true =>
      rw [eq_of_beq hbeq]
      exact List.mem_cons_self
    | false =>
      rw [hbeq] at h
      cases h' : xs.findIdx? (· == a) with
      | none => simp [h'] at h
      | some t' => exact List.mem_cons_of_mem _ (mem_of_findIdx?_eq_some h')

private theorem cm_list_mapM_ext {α β : Type} {f₁ f₂ : α → CheckCM md β}
    {P : α → Prop} {Q : α → β → Prop} {fe₁ : FEnv md}
    (hf : ∀ a, P a → ∀ s, StateClosed fe₁ s →
      f₁ a s = f₂ a s ∧ ∀ b s', f₁ a s = .ok (b, s') → Q a b ∧ StateClosed fe₁ s') :
    ∀ {xs : List α} (s : CState md), (∀ x ∈ xs, P x) → StateClosed fe₁ s →
      xs.mapM f₁ s = xs.mapM f₂ s ∧
      (∀ ys s', xs.mapM f₁ s = .ok (ys, s') →
        ListRel Q xs ys ∧ StateClosed fe₁ s')
  | [], s, _, hs => by
    refine ⟨rfl, fun ys s' h => ?_⟩
    rw [List.mapM_nil] at h
    obtain ⟨rfl, rfl⟩ := cm_pure_ok h
    exact ⟨ListRel.nil, hs⟩
  | x :: xs, s, hP, hs => by
    simp only [List.mapM_cons]
    obtain ⟨hxEq, hxCl⟩ := hf x (hP x List.mem_cons_self) s hs
    constructor
    · refine cm_bind_congr hxEq fun b s₁ hb => ?_
      obtain ⟨_, hs₁⟩ := hxCl b s₁ hb
      exact cm_bind_congr
        (cm_list_mapM_ext hf s₁ (fun a ha => hP a (List.mem_cons_of_mem _ ha)) hs₁).1
        fun _ _ _ => rfl
    · intro ys s' hok
      obtain ⟨b, s₁, hb, hok⟩ := cm_bind_ok hok
      obtain ⟨hQb, hs₁⟩ := hxCl b s₁ hb
      obtain ⟨bs, s₂, hbs, hok⟩ := cm_bind_ok hok
      obtain ⟨hQbs, hs₂⟩ := (cm_list_mapM_ext hf s₁
        (fun a ha => hP a (List.mem_cons_of_mem _ ha)) hs₁).2 bs s₂ hbs
      obtain ⟨rfl, rfl⟩ := cm_pure_ok hok
      exact ⟨ListRel.cons hQb hQbs, hs₂⟩

private theorem option_mapM_all_some {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
      ∀ x ∈ xs, ∃ y ∈ ys, f x = some y
  | [], _, _, _, hx => nomatch hx
  | x :: xs, _, h, a, ha => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := option_bind_eq_some h
    obtain ⟨bs, hbs, h⟩ := option_bind_eq_some h
    simp only [Option.pure_def, Option.some.injEq] at h
    subst h
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨b, List.mem_cons_self, hb⟩
    · obtain ⟨y, hy, hfy⟩ := option_mapM_all_some hbs a ha'
      exact ⟨y, List.mem_cons_of_mem _ hy, hfy⟩

private theorem nestHoles_ext_aux {fe₁ fe₂ : FEnv md} (hExt : ClosedExt fe₁ fe₂)
    {p : BlockShape md} {params holes : List (Expr md)}
    (hParams : ∀ x ∈ params, constsResolveFP fe₁ x = true)
    (hRun : nestHoles (p.nestCtx params fe₁.find?) = some holes) :
    nestHoles (p.nestCtx params fe₂.find?) = some holes ∧
    (∀ n ∈ p.memberNames, (fe₁.find? n).isSome = true) ∧
    (∀ h ∈ holes, constsResolveFP fe₁ h = true) := by
  unfold nestHoles at hRun ⊢
  dsimp only [BlockShape.nestCtx] at hRun ⊢
  refine ⟨?_, ?_, ?_⟩
  · refine option_mapM_congr_some hRun fun mm _ y hy => ?_
    cases hf : fe₁.find? (p.memberNames.getD mm default) with
    | none => rw [hf] at hy; exact nomatch hy
    | some ci =>
      rw [hf] at hy
      rw [hExt.ext _ _ hf]
      exact hy
  · intro n hn
    obtain ⟨mm, hmm, rfl⟩ := List.mem_iff_getElem.mp hn
    obtain ⟨y, _, hy⟩ := option_mapM_all_some hRun mm (List.mem_range.mpr hmm)
    have hget : p.memberNames.getD mm default = p.memberNames[mm] := by
      simp [List.getD_eq_getElem?_getD, hmm]
    rw [hget] at hy
    cases hf : fe₁.find? p.memberNames[mm] with
    | none => rw [hf] at hy; exact nomatch hy
    | some ci => rfl
  · intro h hh
    obtain ⟨mm, _, hy⟩ := option_mapM_mem hRun h hh
    cases hf : fe₁.find? (p.memberNames.getD mm default) with
    | none => rw [hf] at hy; exact nomatch hy
    | some ci =>
      rw [hf] at hy
      cases ci with
      | indInfo cv caps =>
        dsimp only at hy
        cases hi : instPisWith params cv.type with
        | none => rw [hi] at hy; exact nomatch hy
        | some ty =>
          rw [hi] at hy
          simp only [Option.map_some, Option.some.injEq] at hy
          subst hy
          simp only [constsResolveFP_fvar]
          exact cr_instPisWith hParams (hExt.closed₁.find?_type hf) hi
      | _ => exact nomatch hy

/-- `blockNestCtx` transports `.ok` across closed extensions, preserving the
parameter list, root holes, member findability, and `constsResolveFP`. -/
theorem blockNestCtx_ext {fe₁ fe₂ : FEnv md} (hExt : ClosedExt fe₁ fe₂)
    {p : BlockShape md} {cvTas : List (ConstantVal md)}
    {s s' : CState md} {ctx₁ : NestCtx md} {holes : List (Expr md)}
    (hCvTas : ∀ cv ∈ cvTas, constsResolveFP fe₁ cv.type = true)
    (hRun : blockNestCtx (m := CheckCM md) p cvTas fe₁.find? s = .ok ((ctx₁, holes), s')) :
    blockNestCtx (m := CheckCM md) p cvTas fe₂.find? s =
      .ok (({ ctx₁ with find? := fe₂.find? }, holes), s') ∧
    s' = s ∧
    ctx₁.find? = fe₁.find? ∧
    ctx₁.names = p.memberNames ∧
    ctx₁.lps = p.lps ∧
    ctx₁.nP = p.nP ∧
    (∀ n ∈ p.memberNames, (fe₁.find? n).isSome = true) ∧
    (∀ x ∈ ctx₁.params, constsResolveFP fe₁ x = true) ∧
    (∀ h ∈ holes, constsResolveFP fe₁ h = true) := by
  unfold blockNestCtx at hRun ⊢
  obtain ⟨cvTa0, s₁, hhdRun, hRun1⟩ := cm_bind_ok hRun
  rw [cm_bind_eq hhdRun]
  obtain ⟨hhd, rfl⟩ := cm_unwrapOr_ok hhdRun
  obtain ⟨pq, s₂, hpqRun, hRun2⟩ := cm_bind_ok hRun1
  rw [cm_bind_eq hpqRun]
  obtain ⟨hpq, rfl⟩ := cm_unwrapOr_ok hpqRun
  obtain ⟨hParams, _⟩ := cr_openPisAtFvars (hCvTas cvTa0 (List.mem_of_head? hhd)) hpq
  obtain ⟨holes', s₃, hhoRun, hRun3⟩ := cm_bind_ok hRun2
  obtain ⟨hho, rfl⟩ := cm_unwrapOr_ok hhoRun
  obtain ⟨hho₂, hMem, hHoles⟩ := nestHoles_ext_aux hExt hParams hho
  rw [cm_bind_eq (by rw [hho₂]; exact cm_unwrapOr_some _ _ _)]
  obtain ⟨hEq, rfl⟩ := cm_pure_ok hRun3
  obtain ⟨rfl, rfl⟩ := hEq
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hMem, hParams, hHoles⟩

private def AuxListClosed (fe : FEnv md) (acc : List (AuxClassEntry md)) : Prop :=
  ∀ a ∈ acc, ∀ d ∈ a.ds, constsResolveFP fe d = true

private theorem auxNestedOcc?_congr {fe₁ fe₂ : FEnv md} (hExt : ClosedExt fe₁ fe₂)
    {blockNames : List (Key md)} {e : Expr md}
    (he : constsResolveFP fe₁ e = true) :
    auxNestedOcc? fe₁.find? blockNames e = auxNestedOcc? fe₂.find? blockNames e ∧
    (∀ us ps allM, auxNestedOcc? fe₁.find? blockNames e = some (us, ps, allM) →
      ∀ d ∈ ps, constsResolveFP fe₁ d = true) := by
  unfold auxNestedOcc?
  have hfn := constsResolveFP_getAppFn he
  cases hfnEq : e.getAppFn with
  | const I us =>
    rw [hfnEq] at hfn
    simp only [constsResolveFP_const] at hfn
    dsimp only
    rw [hExt.find?_eq_of_isSome hfn]
    refine ⟨rfl, fun us' ps allM h => ?_⟩
    by_cases hskip : (blockNames.contains I || I == quotName) = true
    · rw [if_pos hskip] at h; exact nomatch h
    · rw [if_neg hskip] at h
      cases hfi : fe₁.find? I with
      | none => rw [hfi] at h; exact nomatch h
      | some ci =>
        rw [hfi] at h
        cases ci with
        | indInfo _ caps =>
          dsimp only at h
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, rfl, _⟩ := h
            exact constsResolveFP_getAppArgs he
          · exact nomatch h
        | _ => exact nomatch h
  | _ => exact ⟨rfl, (fun _ _ _ h => nomatch h)⟩

private theorem auxAddMembers_closed {fe : FEnv md} {ps : List (Expr md)} {us : List Level}
    (hps : ∀ d ∈ ps, constsResolveFP fe d = true) :
    ∀ (allM : List (Key md)) {acc : List (AuxClassEntry md)},
      AuxListClosed fe acc → AuxListClosed fe (auxAddMembers ps us allM acc)
  | [], _, hacc => hacc
  | I :: rest, acc, hacc => by
    unfold auxAddMembers
    apply auxAddMembers_closed hps rest
    split
    · exact hacc
    · intro a ha
      rcases List.mem_append.mp ha with ha' | ha'
      · exact hacc a ha'
      · simp only [List.mem_singleton] at ha'
        subst ha'
        exact hps

private theorem auxNestedScan_congr {fe₁ fe₂ : FEnv md} (hExt : ClosedExt fe₁ fe₂)
    {blockNames : List (Key md)} :
    ∀ (e : Expr md) (o : Option (List (AuxClassEntry md))),
      constsResolveFP fe₁ e = true →
      auxNestedScan fe₁.find? blockNames e o = auxNestedScan fe₂.find? blockNames e o ∧
      (∀ acc acc', o = some acc → AuxListClosed fe₁ acc →
        auxNestedScan fe₁.find? blockNames e o = some acc' → AuxListClosed fe₁ acc') := by
  intro e
  induction e with
  | bvar _ | fvar _ _ | sort _ | const _ _ | lit _ =>
    intro o _
    cases o with
    | none => exact ⟨rfl, fun _ _ h => nomatch h⟩
    | some acc => exact ⟨rfl, fun acc₀ acc' h1 hcl h2 => by
      cases h1; cases h2; exact hcl⟩
  | app g a ihg iha =>
    intro o he
    cases o with
    | none => exact ⟨rfl, fun _ _ h => nomatch h⟩
    | some acc =>
      simp only [constsResolveFP_app, Bool.and_eq_true] at he
      have hga : constsResolveFP fe₁ (.app g a) = true := by
        simp only [constsResolveFP_app, Bool.and_eq_true]; exact he
      unfold auxNestedScan
      split
      · obtain ⟨hoccEq, hoccCl⟩ := auxNestedOcc?_congr hExt (blockNames := blockNames) hga
        rw [hoccEq]
        cases hocc : auxNestedOcc? fe₂.find? blockNames (.app g a) with
        | some triple =>
          rcases triple with ⟨us, ps, allM⟩
          dsimp only
          split
          · refine ⟨rfl, fun acc₀ acc' h1 hcl h2 => ?_⟩
            cases h1; cases h2
            exact auxAddMembers_closed (hoccCl us ps allM (hoccEq.trans hocc)) allM hcl
          · exact ⟨rfl, fun _ _ _ _ h2 => nomatch h2⟩
        | none =>
          dsimp only
          obtain ⟨hgEq, hgCl⟩ := ihg (some acc) he.1
          rw [← hgEq]
          obtain ⟨haEq, haCl⟩ := iha (auxNestedScan fe₁.find? blockNames g (some acc)) he.2
          refine ⟨haEq, fun acc₀ acc' h1 hcl h2 => ?_⟩
          cases h1
          cases hgs : auxNestedScan fe₁.find? blockNames g (some acc) with
          | none => rw [hgs] at h2; simp [auxNestedScan] at h2
          | some acc₁ =>
            rw [hgs] at h2
            exact haCl acc₁ acc' hgs (hgCl acc acc₁ rfl hcl hgs) (by rw [hgs]; exact h2)
      · exact ⟨rfl, (fun acc₀ acc' h1 hcl h2 => by cases h1; cases h2; exact hcl)⟩
  | lam t b _ iht ihb =>
    intro o he
    cases o with
    | none => exact ⟨rfl, (fun _ _ h _ _ => nomatch h)⟩
    | some acc =>
      simp only [constsResolveFP_lam, Bool.and_eq_true] at he
      unfold auxNestedScan
      split
      · obtain ⟨htEq, htCl⟩ := iht (some acc) he.1
        rw [← htEq]
        obtain ⟨hbEq, hbCl⟩ := ihb (auxNestedScan fe₁.find? blockNames t (some acc)) he.2
        refine ⟨hbEq, fun acc₀ acc' h1 hcl h2 => ?_⟩
        cases h1
        cases hts : auxNestedScan fe₁.find? blockNames t (some acc) with
        | none => rw [hts] at h2; simp [auxNestedScan] at h2
        | some acc₁ =>
          rw [hts] at h2
          exact hbCl acc₁ acc' hts (htCl acc acc₁ rfl hcl hts) (by rw [hts]; exact h2)
      · exact ⟨rfl, (fun acc₀ acc' h1 hcl h2 => by cases h1; cases h2; exact hcl)⟩
  | forallE t b _ iht ihb =>
    intro o he
    cases o with
    | none => exact ⟨rfl, (fun _ _ h _ _ => nomatch h)⟩
    | some acc =>
      simp only [constsResolveFP_forallE, Bool.and_eq_true] at he
      unfold auxNestedScan
      split
      · obtain ⟨htEq, htCl⟩ := iht (some acc) he.1
        rw [← htEq]
        obtain ⟨hbEq, hbCl⟩ := ihb (auxNestedScan fe₁.find? blockNames t (some acc)) he.2
        refine ⟨hbEq, fun acc₀ acc' h1 hcl h2 => ?_⟩
        cases h1
        cases hts : auxNestedScan fe₁.find? blockNames t (some acc) with
        | none => rw [hts] at h2; simp [auxNestedScan] at h2
        | some acc₁ =>
          rw [hts] at h2
          exact hbCl acc₁ acc' hts (htCl acc acc₁ rfl hcl hts) (by rw [hts]; exact h2)
      · exact ⟨rfl, (fun acc₀ acc' h1 hcl h2 => by cases h1; cases h2; exact hcl)⟩
  | letE t v b _ iht ihv ihb =>
    intro o he
    cases o with
    | none => exact ⟨rfl, (fun _ _ h _ _ => nomatch h)⟩
    | some acc =>
      simp only [constsResolveFP_letE, Bool.and_eq_true] at he
      unfold auxNestedScan
      split
      · obtain ⟨htEq, htCl⟩ := iht (some acc) he.1.1
        rw [← htEq]
        obtain ⟨hvEq, hvCl⟩ := ihv (auxNestedScan fe₁.find? blockNames t (some acc)) he.1.2
        rw [← hvEq]
        obtain ⟨hbEq, hbCl⟩ :=
          ihb (auxNestedScan fe₁.find? blockNames v (auxNestedScan fe₁.find? blockNames t (some acc))) he.2
        refine ⟨hbEq, fun acc₀ acc' h1 hcl h2 => ?_⟩
        cases h1
        cases hts : auxNestedScan fe₁.find? blockNames t (some acc) with
        | none => rw [hts] at h2; simp [auxNestedScan] at h2
        | some acc₁ =>
          rw [hts] at h2
          have hcl₁ := htCl acc acc₁ rfl hcl hts
          cases hvs : auxNestedScan fe₁.find? blockNames v (some acc₁) with
          | none => rw [hvs] at h2; simp [auxNestedScan] at h2
          | some acc₂ =>
            rw [hvs] at h2
            have hcl₂ := hvCl acc₁ acc₂ hts hcl₁ (by rw [hts]; exact hvs)
            exact hbCl acc₂ acc' (by rw [hts, hvs]) hcl₂ (by rw [hts, hvs]; exact h2)
      · exact ⟨rfl, (fun acc₀ acc' h1 hcl h2 => by cases h1; cases h2; exact hcl)⟩
  | proj s i x ihx =>
    intro o he
    cases o with
    | none => exact ⟨rfl, (fun _ _ h _ _ => nomatch h)⟩
    | some acc =>
      simp only [constsResolveFP_proj, Bool.and_eq_true] at he
      unfold auxNestedScan
      split
      · exact ihx (some acc) he.2
      · exact ⟨rfl, (fun acc₀ acc' h1 hcl h2 => by cases h1; cases h2; exact hcl)⟩

private theorem auxNestedScanList_congr {fe₁ fe₂ : FEnv md} (hExt : ClosedExt fe₁ fe₂)
    {blockNames : List (Key md)} :
    ∀ (es : List (Expr md)) (o : Option (List (AuxClassEntry md))),
      (∀ e ∈ es, constsResolveFP fe₁ e = true) →
      auxNestedScanList fe₁.find? blockNames es o = auxNestedScanList fe₂.find? blockNames es o ∧
      (∀ acc acc', o = some acc → AuxListClosed fe₁ acc →
        auxNestedScanList fe₁.find? blockNames es o = some acc' → AuxListClosed fe₁ acc')
  | [], o, _ => ⟨rfl, fun acc acc' h1 hcl h2 => by
      simp only [auxNestedScanList] at h2; rw [h1] at h2; cases h2; exact hcl⟩
  | e :: es, o, hes => by
    unfold auxNestedScanList
    obtain ⟨heEq, heCl⟩ := auxNestedScan_congr hExt (blockNames := blockNames) e o
      (hes e List.mem_cons_self)
    rw [← heEq]
    obtain ⟨hsEq, hsCl⟩ := auxNestedScanList_congr hExt es
      (auxNestedScan fe₁.find? blockNames e o) (fun x hx => hes x (List.mem_cons_of_mem _ hx))
    refine ⟨hsEq, fun acc acc' h1 hcl h2 => ?_⟩
    cases h1s : auxNestedScan fe₁.find? blockNames e o with
    | none =>
      rw [h1s] at h2
      have hnone : ∀ xs, auxNestedScanList fe₁.find? blockNames xs none = none := by
        intro xs; induction xs with
        | nil => rfl
        | cons _ _ ih => simp only [auxNestedScanList, auxNestedScan]; exact ih
      rw [hnone] at h2; exact nomatch h2
    | some acc₁ =>
      exact hsCl acc₁ acc' h1s (heCl acc acc₁ h1 hcl h1s) h2

private theorem auxEntryCtorBodies_ext {fe₁ fe₂ : FEnv md} (hExt : ClosedExt fe₁ fe₂)
    {e : AuxClassEntry md} {bodies : List (Expr md)}
    (hds : ∀ d ∈ e.ds, constsResolveFP fe₁ d = true)
    (hRun : auxEntryCtorBodies fe₁.find? e = some bodies) :
    auxEntryCtorBodies fe₂.find? e = some bodies ∧
    (∀ b ∈ bodies, constsResolveFP fe₁ b = true) := by
  unfold auxEntryCtorBodies at hRun ⊢
  cases hfi : fe₁.find? e.ind with
  | none => rw [hfi] at hRun; exact nomatch hRun
  | some ci =>
    rw [hfi] at hRun
    rw [hExt.ext _ _ hfi]
    cases ci with
    | indInfo cvI caps =>
      dsimp only at hRun ⊢
      constructor
      · refine option_mapM_congr_some hRun fun cn _ b hb => ?_
        cases hfc : fe₁.find? cn with
        | none => rw [hfc] at hb; exact nomatch hb
        | some cj =>
          rw [hfc] at hb
          rw [hExt.ext _ _ hfc]
          exact hb
      · intro b hb
        obtain ⟨cn, _, hcn⟩ := option_mapM_mem hRun b hb
        cases hfc : fe₁.find? cn with
        | none => rw [hfc] at hcn; exact nomatch hcn
        | some cj =>
          rw [hfc] at hcn
          cases cj with
          | ctorInfo cvC _ _ =>
            dsimp only at hcn
            have hcvC : constsResolveFP fe₁
                (cvC.type.instantiateLevelParams cvI.levelParams e.lvls) = true := by
              rw [constsResolveFP_instantiateLevelParams]
              exact hExt.closed₁.find?_type hfc
            exact cr_instPisWith hds hcvC hcn
          | _ => exact nomatch hcn
    | _ => exact nomatch hRun

private theorem auxNestedWalk_ext {fe₁ fe₂ : FEnv md} (hExt : ClosedExt fe₁ fe₂)
    {blockNames : List (Key md)} :
    ∀ (fuel i : Nat) (acc res : List (AuxClassEntry md)),
      AuxListClosed fe₁ acc →
      auxNestedWalk fe₁.find? blockNames fuel i acc = some res →
      auxNestedWalk fe₂.find? blockNames fuel i acc = some res ∧ AuxListClosed fe₁ res
  | 0, _, _, _, _, hRun => nomatch hRun
  | fuel + 1, i, acc, res, hcl, hRun => by
    unfold auxNestedWalk at hRun ⊢
    cases he : acc[i]? with
    | none =>
      rw [he] at hRun
      simp only [Option.some.injEq] at hRun
      subst hRun
      exact ⟨rfl, hcl⟩
    | some e =>
      rw [he] at hRun
      dsimp only at hRun ⊢
      cases hb : auxEntryCtorBodies fe₁.find? e with
      | none => rw [hb] at hRun; exact nomatch hRun
      | some bodies =>
        rw [hb] at hRun
        obtain ⟨hb₂, hbCl⟩ := auxEntryCtorBodies_ext hExt
          (hcl e (List.mem_of_getElem? he)) hb
        rw [hb₂]
        dsimp only at hRun ⊢
        obtain ⟨hsEq, hsCl⟩ := auxNestedScanList_congr hExt (blockNames := blockNames)
          bodies (some acc) hbCl
        rw [← hsEq]
        cases hsc : auxNestedScanList fe₁.find? blockNames bodies (some acc) with
        | none => rw [hsc] at hRun; exact nomatch hRun
        | some acc' =>
          rw [hsc] at hRun
          exact auxNestedWalk_ext hExt fuel (i + 1) acc' res
            (hsCl acc acc' rfl hcl hsc) hRun

/-- `computeAuxClasses` transports `.ok` across closed extensions and preserves
`constsResolveFP` on all derived auxiliary parameter lists. -/
theorem computeAuxClasses_ext {fe₁ fe₂ : FEnv md} (hExt : ClosedExt fe₁ fe₂)
    {blockNames : List (Key md)} {nP maxEntries : Nat}
    {params : List (Expr md)} {rawCtors : List (ConstantVal md × Nat)}
    {s s' : CState md} {auxList : List (AuxClassEntry md)}
    (hParams : ∀ x ∈ params, constsResolveFP fe₁ x = true)
    (hCtors : ∀ c ∈ rawCtors, constsResolveFP fe₁ c.1.type = true)
    (hRun : computeAuxClasses (m := CheckCM md) fe₁.find? blockNames nP params rawCtors
        maxEntries s = .ok (auxList, s')) :
    computeAuxClasses (m := CheckCM md) fe₂.find? blockNames nP params rawCtors
        maxEntries s = .ok (auxList, s') ∧
    s' = s ∧
    (∀ a ∈ auxList, ∀ d ∈ a.ds, constsResolveFP fe₁ d = true) := by
  unfold computeAuxClasses at hRun ⊢
  obtain ⟨hLen, hRun1⟩ := cm_unless_throw_ok hRun
  rw [if_pos hLen]
  dsimp only
  obtain ⟨bodies, s₁, hbodRun, hRun2⟩ := cm_bind_ok hRun1
  rw [cm_bind_eq hbodRun]
  obtain ⟨hbod, rfl⟩ := cm_unwrapOr_ok hbodRun
  have hbodCl : ∀ b ∈ bodies, constsResolveFP fe₁ b = true := by
    intro b hb
    obtain ⟨c, hc, hci⟩ := option_mapM_mem hbod b hb
    exact cr_instPisWith hParams (hCtors c hc) hci
  obtain ⟨seed, s₂, hseedRun, hRun3⟩ := cm_bind_ok hRun2
  obtain ⟨hseed, rfl⟩ := cm_unwrapOr_ok hseedRun
  obtain ⟨hsEq, hsCl⟩ := auxNestedScanList_congr hExt (blockNames := blockNames) bodies (some []) hbodCl
  have hseedCl : AuxListClosed fe₁ seed :=
    hsCl [] seed rfl (fun _ h => nomatch h) hseed
  rw [cm_bind_eq (by rw [← hsEq, hseed]; exact cm_unwrapOr_some _ _ _)]
  obtain ⟨hwalk, rfl⟩ := cm_unwrapOr_ok hRun3
  obtain ⟨hwalk₂, hAuxCl⟩ := auxNestedWalk_ext hExt (maxEntries + 1) 0 seed auxList hseedCl hwalk
  rw [hwalk₂]
  exact ⟨rfl, rfl, hAuxCl⟩

private theorem classNPcOf_eq {fe₁ fe₂ : FEnv md} (hExt : ClosedExt fe₁ fe₂)
    {p : BlockShape md} {I : Key md}
    (hI : p.memberNames.contains I = true ∨ (fe₁.find? I).isSome = true) :
    classNPcOf p fe₁ I = classNPcOf p fe₂ I := by
  unfold classNPcOf
  by_cases hm : p.memberNames.contains I = true
  · rw [if_pos hm, if_pos hm]
  · rw [if_neg hm, if_neg hm]
    rcases hI with hm' | hfind
    · exact absurd hm' hm
    · rw [hExt.find?_eq_of_isSome hfind]

private theorem classReadSlots_congr {nPc₁ nPc₂ : Key md → Nat} {nP : Nat} :
    ∀ (n : Nat) (motPos : List Nat) (d : Nat) (e : Expr md) (slots : List (ClassSlot md)),
      classReadSlots nPc₁ nP n motPos d e = some slots →
      (∀ k, ClassSlot.motive k ∈ slots → nPc₁ k.ind = nPc₂ k.ind) →
      classReadSlots nPc₂ nP n motPos d e = some slots
  | 0, _, _, _, _, h, _ => h
  | n + 1, motPos, d, .forallE dom body bm, slots, h, hEq => by
    unfold classReadSlots at h ⊢
    cases hpr : dom.piResult with
    | sort u =>
      rw [hpr] at h
      dsimp only at h ⊢
      obtain ⟨⟨mdom, _⟩, hlast, h⟩ := option_bind_eq_some h
      rw [hlast]; simp only [bind, Option.bind]
      cases hfn : mdom.getAppFn with
      | const I us =>
        rw [hfn] at h
        simp only [Option.pure_def, bind, Option.bind] at h ⊢
        obtain ⟨rest, hrest, h⟩ := option_bind_eq_some h
        simp only [Option.some.injEq] at h
        subst h
        have hI : nPc₁ I = nPc₂ I := hEq _ List.mem_cons_self
        rw [← hI]
        rw [classReadSlots_congr n _ (d + 1) (body.instantiate1 (.fvar d dom)) rest hrest
          (fun k hk => hEq k (List.mem_cons_of_mem _ hk))]
      | _ => rw [hfn] at h; exact nomatch h
    | _ =>
      rw [hpr] at h
      dsimp only at h ⊢
      obtain ⟨slot, hsl, h⟩ := option_bind_eq_some h
      rw [hsl]; simp only [bind, Option.bind]
      obtain ⟨rest, hrest, h⟩ := option_bind_eq_some h
      simp only [Option.pure_def, Option.some.injEq] at h
      subst h
      rw [classReadSlots_congr n _ (d + 1) (body.instantiate1 (.fvar d dom)) rest hrest
        (fun k hk => hEq k (List.mem_cons_of_mem _ hk))]
      rfl
  | _ + 1, _, _, .bvar _, _, h, _ => nomatch h
  | _ + 1, _, _, .fvar _ _, _, h, _ => nomatch h
  | _ + 1, _, _, .sort _, _, h, _ => nomatch h
  | _ + 1, _, _, .const _ _, _, h, _ => nomatch h
  | _ + 1, _, _, .app _ _, _, h, _ => nomatch h
  | _ + 1, _, _, .lam _ _ _, _, h, _ => nomatch h
  | _ + 1, _, _, .letE _ _ _ _, _, h, _ => nomatch h
  | _ + 1, _, _, .lit _, _, h, _ => nomatch h
  | _ + 1, _, _, .proj _ _ _, _, h, _ => nomatch h

private theorem mem_classes_of_motive {rd : ClassRead md} {k : ClassKey md}
    (h : ClassSlot.motive k ∈ rd.slots) : k ∈ rd.classes := by
  unfold ClassRead.classes
  exact List.mem_filterMap.mpr ⟨.motive k, h, rfl⟩

private theorem classRead_congr {nPc₁ nPc₂ : Key md → Nat} {nP : Nat}
    {recs : List (RecShape md)} {rd : ClassRead md}
    (hRun : classRead nP nPc₁ recs = some rd)
    (hEq : ∀ k ∈ rd.classes, nPc₁ k.ind = nPc₂ k.ind) :
    classRead nP nPc₂ recs = some rd := by
  unfold classRead at hRun ⊢
  obtain ⟨rc0, hrc0, hRun⟩ := option_bind_eq_some hRun
  rw [hrc0]; simp only [bind, Option.bind]
  by_cases hlt : rc0.rP < nP
  · rw [if_pos hlt] at hRun; exact nomatch hRun
  · rw [if_neg hlt] at hRun ⊢
    dsimp only at hRun ⊢
    obtain ⟨⟨_, body⟩, hop, hRun⟩ := option_bind_eq_some hRun
    rw [hop]; dsimp only
    obtain ⟨slots, hsl, hRun⟩ := option_bind_eq_some hRun
    obtain ⟨recCls, hrec, hRun⟩ := option_bind_eq_some hRun
    simp only [Option.pure_def, Option.some.injEq] at hRun
    subst hRun
    rw [classReadSlots_congr (rc0.rP - nP) [] nP body slots hsl
      (fun k hk => hEq k (mem_classes_of_motive hk))]
    dsimp only
    rw [hrec]
    rfl

/-- `classKeyOf` agrees on closed extensions and preserves `StateClosed` and
`constsResolveFP` on the annotated parameter expressions. -/
theorem classKeyOf_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (hKnot : KnotExtAt mode fe₁ fe₂ checkFuel) (env₁ env₂ : Env md)
    {nP : Nat} {params : List (Expr md)} {k : ClassKey md}
    {s : CState md}
    (hRes : ∀ d ∈ (classKeyCanon params k).ds, constsResolveFP fe₁ d = true)
    (hs : StateClosed fe₁ s) :
    classKeyOf (blockOpsC mode fe₁) env₁ nP params k s =
      classKeyOf (blockOpsC mode fe₂) env₂ nP params k s ∧
    (∀ k' s', classKeyOf (blockOpsC mode fe₁) env₁ nP params k s = .ok (k', s') →
      k'.ind = k.ind ∧
      (∀ d ∈ k'.ds, constsResolveFP fe₁ d = true) ∧
      StateClosed fe₁ s') := by
  unfold classKeyOf
  dsimp only
  split
  · obtain ⟨hMapEq, hMapCl⟩ := cm_list_mapM_ext
      (P := fun d => constsResolveFP fe₁ d = true)
      (Q := fun _ d' => constsResolveFP fe₁ d' = true)
      (fun d hd s₀ hs₀ => blockOpsC_annotate_ext hKnot env₁ env₂ hd hs₀)
      s hRes hs
    constructor
    · exact cm_bind_congr hMapEq fun _ _ _ => rfl
    · intro k' s' hok
      obtain ⟨ds', s₁, hds, hok⟩ := cm_bind_ok hok
      obtain ⟨hRel, hs₁⟩ := hMapCl ds' s₁ hds
      obtain ⟨rfl, rfl⟩ := cm_pure_ok hok
      refine ⟨rfl, fun d hd => ?_, hs₁⟩
      obtain ⟨_, _, hQ⟩ := hRel.mem_right d hd
      exact hQ
  · exact ⟨cm_throw_bind_eq _ _ _ _, fun _ _ h => False.elim (cm_throw_bind_ne_ok h)⟩

private theorem getAppFn_mkAppN_const (I : Key md) (us : List Level) (ds : List (Expr md)) :
    (Expr.mkAppN (.const I us) ds).getAppFn = .const I us := by
  induction ds generalizing I us with
  | nil => rfl
  | cons d rest ih =>
    have h : ∀ f (xs : List (Expr md)), (Expr.mkAppN f xs).getAppFn = f.getAppFn := by
      intro f xs
      induction xs generalizing f with
      | nil => rfl
      | cons a as ih' => exact ih' (.app f a)
    exact h (.const I us) (d :: rest)

private theorem getAppArgs_mkAppN_const (I : Key md) (us : List Level) (ds : List (Expr md)) :
    (Expr.mkAppN (.const I us) ds).getAppArgs = ds := by
  have h : ∀ f (xs : List (Expr md)),
      (Expr.mkAppN f xs).getAppArgs = f.getAppArgs ++ xs := by
    intro f xs
    induction xs generalizing f with
    | nil => simp [Expr.mkAppN]
    | cons a as ih =>
      simp only [Expr.mkAppN, ih (.app f a), Expr.getAppArgs, List.append_assoc,
        List.singleton_append]
  simpa [Expr.getAppArgs] using h (.const I us) ds

private theorem targetCtorsOf_ext {fe₁ fe₂ : FEnv md} (hExt : ClosedExt fe₁ fe₂)
    (hName₁ : ∀ k ci, fe₁.find? k = some ci → ci.name = k)
    {I : Key md} {nPc : Nat} {ctors : List (ConstantVal md × Nat)}
    (hRun : targetCtorsOf fe₁ I = some (nPc, ctors)) :
    targetCtorsOf fe₂ I = some (nPc, ctors) ∧
    (fe₁.find? I).isSome = true ∧
    (∀ c ∈ ctors, constsResolveFP fe₁ c.1.type = true ∧ (fe₁.find? c.1.name).isSome = true) := by
  unfold targetCtorsOf at hRun ⊢
  cases hfi : fe₁.find? I with
  | none => rw [hfi] at hRun; exact nomatch hRun
  | some ci =>
    rw [hfi] at hRun
    rw [hExt.ext _ _ hfi]
    cases ci with
    | indInfo _ caps =>
      dsimp only at hRun ⊢
      cases hcs : caps.ctors.mapM (fun n => (fe₁.find? n).bind (nestCtorEntry I)) with
      | none => rw [hcs] at hRun; exact nomatch hRun
      | some cs =>
        rw [hcs] at hRun
        have hcs₂ : caps.ctors.mapM (fun n => (fe₂.find? n).bind (nestCtorEntry I)) = some cs := by
          refine option_mapM_congr_some hcs fun n _ entry hen => ?_
          cases hfn : fe₁.find? n with
          | none => rw [hfn] at hen; exact nomatch hen
          | some cj =>
            rw [hfn] at hen
            rw [hExt.ext _ _ hfn]
            exact hen
        rw [hcs₂]
        have hcsCl : ∀ e ∈ cs, constsResolveFP fe₁ e.1.type = true ∧
            (fe₁.find? e.1.name).isSome = true := by
          intro e he
          obtain ⟨n, _, hen⟩ := option_mapM_mem hcs e he
          cases hfn : fe₁.find? n with
          | none => rw [hfn] at hen; exact nomatch hen
          | some cj =>
            rw [hfn] at hen
            dsimp only [Option.bind] at hen
            cases cj with
            | ctorInfo cv cnP cnF =>
              unfold nestCtorEntry at hen
              dsimp only at hen
              cases hsp : cv.type.stripPis (cnP + cnF) with
              | none => rw [hsp] at hen; exact nomatch hen
              | some pair =>
                rcases pair with ⟨_, body⟩
                rw [hsp] at hen
                dsimp only at hen
                cases hgf : body.getAppFn with
                | const nm _ =>
                  rw [hgf] at hen
                  dsimp only at hen
                  split at hen
                  · simp only [Option.some.injEq] at hen
                    subst hen
                    have hcn : cv.name = n := hName₁ n _ hfn
                    refine ⟨hExt.closed₁.find?_type hfn, ?_⟩
                    rw [hcn, hfn]; rfl
                  · exact nomatch hen
                | _ => rw [hgf] at hen; exact nomatch hen
            | _ => exact nomatch hen
        cases cs with
        | nil =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hRun
          obtain ⟨rfl, rfl⟩ := hRun
          exact ⟨rfl, rfl, (fun _ h => nomatch h)⟩
        | cons hd tl =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hRun
          obtain ⟨rfl, rfl⟩ := hRun
          refine ⟨rfl, rfl, fun c hc => ?_⟩
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
          exact hcsCl e he
    | _ => exact nomatch hRun

private theorem targetOutsideInst_ext {fe₁ fe₂ : FEnv md} (hExt : ClosedExt fe₁ fe₂)
    {I : Key md} {us : List Level} {ds : List (Expr md)}
    {s s' : CState md} {r : Nat × Level}
    (hRun : targetOutsideInst (m := CheckCM md) fe₁ I us ds s = .ok (r, s')) :
    targetOutsideInst (m := CheckCM md) fe₂ I us ds s = .ok (r, s') ∧ s' = s := by
  unfold targetOutsideInst at hRun ⊢
  obtain ⟨cvI, s₁, hcvRun, hRun1⟩ := cm_bind_ok hRun
  obtain ⟨hcv, rfl⟩ := cm_unwrapOr_ok hcvRun
  have hfi₂ : fe₂.find? I = fe₁.find? I := by
    cases hfi : fe₁.find? I with
    | none => rw [hfi] at hcv; exact nomatch hcv
    | some ci => exact hExt.ext _ _ hfi
  rw [hfi₂, cm_bind_eq hcvRun]
  obtain ⟨h1, hRun2⟩ := cm_unless_throw_ok hRun1
  rw [if_pos h1]
  obtain ⟨h2, hRun3⟩ := cm_unless_throw_ok hRun2
  rw [if_pos h2]
  dsimp only
  obtain ⟨ty, s₂, htyRun, hRun4⟩ := cm_bind_ok hRun3
  rw [cm_bind_eq htyRun]
  obtain ⟨_, rfl⟩ := cm_unwrapOr_ok htyRun
  obtain ⟨u, s₃, huRun, hRun5⟩ := cm_bind_ok hRun4
  rw [cm_bind_eq huRun]
  obtain ⟨_, rfl⟩ := cm_unwrapOr_ok huRun
  obtain ⟨rfl, rfl⟩ := cm_pure_ok hRun5
  exact ⟨rfl, rfl⟩

private theorem targetMajorOf_ext {fe₁ fe₂ : FEnv md} (hExt : ClosedExt fe₁ fe₂)
    (hName₁ : ∀ k ci, fe₁.find? k = some ci → ci.name = k)
    {p : BlockShape md} {ctorsAs : List (List (ConstantVal md × Nat))}
    {pfvs : List (Expr md)} {key : ClassKey md}
    {s s' : CState md} {M : TargetMajor md}
    (hMem : ∀ n ∈ p.memberNames, (fe₁.find? n).isSome = true)
    (hPfvs : ∀ x ∈ pfvs, constsResolveFP fe₁ x = true)
    (hCtorsAs : ∀ cs ∈ ctorsAs, ∀ c ∈ cs, constsResolveFP fe₁ c.1.type = true)
    (hKeyDs : ∀ d ∈ key.ds, constsResolveFP fe₁ d = true)
    (hRun : targetMajorOf (m := CheckCM md) fe₁ p ctorsAs pfvs pfvs
        (Expr.mkAppN (.const key.ind key.lvls) key.ds) s = .ok (M, s')) :
    targetMajorOf (m := CheckCM md) fe₂ p ctorsAs pfvs pfvs
        (Expr.mkAppN (.const key.ind key.lvls) key.ds) s = .ok (M, s') ∧
    s' = s ∧
    M.ind = key.ind ∧
    (fe₁.find? M.ind).isSome = true ∧
    (∀ x ∈ M.pfvs, constsResolveFP fe₁ x = true) ∧
    (∀ d ∈ M.ds, constsResolveFP fe₁ d = true) ∧
    (∀ c ∈ M.ctors, constsResolveFP fe₁ c.1.type = true) ∧
    (∀ c ∈ M.ctors, (fe₁.find? c.1.name).isSome = true ∨ ∃ cs ∈ ctorsAs, c ∈ cs) := by
  unfold targetMajorOf at hRun ⊢
  rw [getAppFn_mkAppN_const, getAppArgs_mkAppN_const] at hRun ⊢
  dsimp only at hRun ⊢
  cases hidx : p.memberNames.findIdx? (· == key.ind) with
  | some t =>
    rw [hidx] at hRun
    dsimp only at hRun ⊢
    obtain ⟨ms, s₁, hmsRun, hRun1⟩ := cm_bind_ok hRun
    rw [cm_bind_eq hmsRun]
    obtain ⟨_, rfl⟩ := cm_unwrapOr_ok hmsRun
    obtain ⟨ctorsA, s₂, hcsRun, hRun2⟩ := cm_bind_ok hRun1
    rw [cm_bind_eq hcsRun]
    obtain ⟨hcs, rfl⟩ := cm_unwrapOr_ok hcsRun
    obtain ⟨hchk, hRun3⟩ := cm_unless_throw_ok hRun2
    rw [if_pos hchk]
    obtain ⟨rfl, rfl⟩ := cm_pure_ok hRun3
    have hmemI : key.ind ∈ p.memberNames := mem_of_findIdx?_eq_some hidx
    have hcsMem : ctorsA ∈ ctorsAs := List.mem_of_getElem? hcs
    exact ⟨rfl, rfl, rfl, hMem _ hmemI, hPfvs,
      fun d hd => hPfvs d (List.mem_of_mem_take hd),
      fun c hc => hCtorsAs ctorsA hcsMem c hc,
      fun c hc => Or.inr ⟨ctorsA, hcsMem, hc⟩⟩
  | none =>
    rw [hidx] at hRun
    dsimp only at hRun ⊢
    obtain ⟨hNotQ, hRun1⟩ := cm_if_throw_ok hRun
    rw [if_neg hNotQ]
    cases htc : targetCtorsOf fe₁ key.ind with
    | none =>
      rw [htc] at hRun1
      exact False.elim (cm_throw_ne_ok hRun1)
    | some pair =>
      rcases pair with ⟨nPc, ctors⟩
      rw [htc] at hRun1
      obtain ⟨htc₂, hFindI, hCtorsCl⟩ := targetCtorsOf_ext hExt hName₁ htc
      rw [htc₂]
      dsimp only at hRun1 ⊢
      obtain ⟨h1, hRun2⟩ := cm_unless_throw_ok hRun1
      rw [if_pos h1]
      obtain ⟨h2, hRun3⟩ := cm_unless_throw_ok hRun2
      rw [if_pos h2]
      obtain ⟨⟨nIdx, sI⟩, s₁, hout, hRun4⟩ := cm_bind_ok hRun3
      obtain ⟨hout₂, rfl⟩ := targetOutsideInst_ext hExt hout
      rw [cm_bind_eq hout₂]
      dsimp only at hRun4 ⊢
      obtain ⟨eqv, s₂, heqvRun, hRun5⟩ := cm_bind_ok hRun4
      rw [cm_bind_eq heqvRun]
      obtain ⟨_, rfl⟩ := cm_liftFueled_ok heqvRun
      obtain ⟨heqvTrue, hRun6⟩ := cm_unless_throw_ok hRun5
      rw [if_pos heqvTrue]
      obtain ⟨rfl, rfl⟩ := cm_pure_ok hRun6
      exact ⟨rfl, rfl, rfl, hFindI, hPfvs,
        fun d hd => hKeyDs d (List.mem_of_mem_take hd),
        fun c hc => (hCtorsCl c hc).1,
        fun c hc => Or.inl (hCtorsCl c hc).2⟩

private theorem targetPinTys_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (hKnot : KnotExtAt mode fe₁ fe₂ checkFuel) (env₁ env₂ : Env md) {d : Nat} :
    ∀ {xs : List (Expr md)} (s : CState md),
      (∀ x ∈ xs, constsResolveFP fe₁ x = true) →
      StateClosed fe₁ s →
      targetPinTys (blockOpsC mode fe₁) env₁ d xs s =
        targetPinTys (blockOpsC mode fe₂) env₂ d xs s ∧
      (∀ u s', targetPinTys (blockOpsC mode fe₁) env₁ d xs s = .ok (u, s') →
        StateClosed fe₁ s')
  | [], s, _, hs => ⟨rfl, fun _ _ h => (cm_pure_ok h).2 ▸ hs⟩
  | x :: xs, s, hxs, hs => by
    unfold targetPinTys
    obtain ⟨hiEq, hiCl⟩ := blockOpsC_inferType_ext hKnot env₁ env₂ (hxs x List.mem_cons_self) hs
    constructor
    · refine cm_bind_congr hiEq fun ty s₁ hty => ?_
      have hs₁ := (hiCl ty s₁ hty).2
      exact (targetPinTys_ext hKnot env₁ env₂ s₁
        (fun a ha => hxs a (List.mem_cons_of_mem _ ha)) hs₁).1
    · intro u s' hok
      obtain ⟨ty, s₁, hty, hok⟩ := cm_bind_ok hok
      have hs₁ := (hiCl ty s₁ hty).2
      exact (targetPinTys_ext hKnot env₁ env₂ s₁
        (fun a ha => hxs a (List.mem_cons_of_mem _ ha)) hs₁).2 u s' hok

private theorem targetMajorPins_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (hKnot : KnotExtAt mode fe₁ fe₂ checkFuel) (env₁ env₂ : Env md)
    {rP : Nat} {M : TargetMajor md} {s : CState md}
    (hInd : (fe₁.find? M.ind).isSome = true)
    (hDs : ∀ d ∈ M.ds, constsResolveFP fe₁ d = true)
    (hs : StateClosed fe₁ s) :
    targetMajorPins (blockOpsC mode fe₁) env₁ rP M s =
      targetMajorPins (blockOpsC mode fe₂) env₂ rP M s ∧
    (∀ u s', targetMajorPins (blockOpsC mode fe₁) env₁ rP M s = .ok (u, s') →
      StateClosed fe₁ s') := by
  unfold targetMajorPins
  split
  · obtain ⟨hpEq, hpCl⟩ := targetPinTys_ext hKnot env₁ env₂ (d := rP) s hDs hs
    have happ : constsResolveFP fe₁ (Expr.mkAppN (.const M.ind M.lvls) M.ds) = true :=
      constsResolveFP_mkAppN (by simp [hInd]) hDs
    constructor
    · refine cm_bind_congr hpEq fun _ s₁ hp => ?_
      have hs₁ := hpCl () s₁ hp
      obtain ⟨hiEq, _⟩ := blockOpsC_inferType_ext hKnot env₁ env₂ happ hs₁
      exact cm_bind_congr hiEq fun _ _ _ => rfl
    · intro u s' hok
      obtain ⟨_, s₁, hp, hok⟩ := cm_bind_ok hok
      have hs₁ := hpCl () s₁ hp
      obtain ⟨ty, s₂, hty, hok⟩ := cm_bind_ok hok
      have hs₂ := ((blockOpsC_inferType_ext hKnot env₁ env₂ happ hs₁).2 ty s₂ hty).2
      exact (cm_pure_ok hok).2 ▸ hs₂
  · exact ⟨rfl, fun _ _ h => (cm_pure_ok h).2 ▸ hs⟩

/-- `classMajors` transports `.ok` across closed extensions and yields full
closure invariants on every returned `TargetMajor`. -/
theorem classMajors_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (hExt : ClosedExt fe₁ fe₂) (hKnot : KnotExtAt mode fe₁ fe₂ checkFuel)
    (hName₁ : ∀ k ci, fe₁.find? k = some ci → ci.name = k)
    {p : BlockShape md} {ctorsAs : List (List (ConstantVal md × Nat))}
    {pfvs : List (Expr md)}
    (hMem : ∀ n ∈ p.memberNames, (fe₁.find? n).isSome = true)
    (hPfvs : ∀ x ∈ pfvs, constsResolveFP fe₁ x = true)
    (hCtorsAs : ∀ cs ∈ ctorsAs, ∀ c ∈ cs, constsResolveFP fe₁ c.1.type = true) :
    ∀ {keys : List (ClassKey md)} {s s' : CState md} {Ms : List (TargetMajor md)},
      (∀ k ∈ keys, ∀ d ∈ k.ds, constsResolveFP fe₁ d = true) →
      StateClosed fe₁ s →
      classMajors (blockOpsC mode fe₁) fe₁ p ctorsAs pfvs keys s = .ok (Ms, s') →
      classMajors (blockOpsC mode fe₂) fe₂ p ctorsAs pfvs keys s = .ok (Ms, s') ∧
      List.map (·.ind) Ms = List.map (·.ind) keys ∧
      (∀ M ∈ Ms,
        (fe₁.find? M.ind).isSome = true ∧
        (∀ x ∈ M.pfvs, constsResolveFP fe₁ x = true) ∧
        (∀ d ∈ M.ds, constsResolveFP fe₁ d = true) ∧
        (∀ c ∈ M.ctors, constsResolveFP fe₁ c.1.type = true) ∧
        (∀ c ∈ M.ctors, (fe₁.find? c.1.name).isSome = true ∨ ∃ cs ∈ ctorsAs, c ∈ cs)) ∧
      StateClosed fe₁ s'
  | [], s, s', Ms, _, hs, hRun => by
    unfold classMajors at hRun ⊢
    obtain ⟨rfl, rfl⟩ := cm_pure_ok hRun
    exact ⟨rfl, rfl, (fun _ h => nomatch h), hs⟩
  | key :: keys, s, s', Ms, hKeys, hs, hRun => by
    unfold classMajors at hRun ⊢
    obtain ⟨M, s₁, hM, hRun1⟩ := cm_bind_ok hRun
    obtain ⟨hM₂, rfl, hMind, hFindI, hMpfvs, hMds, hMctors, hMctorsFind⟩ :=
      targetMajorOf_ext hExt hName₁ hMem hPfvs hCtorsAs (hKeys key List.mem_cons_self) hM
    rw [cm_bind_eq hM₂]
    obtain ⟨_, s₂, hpins, hRun2⟩ := cm_bind_ok hRun1
    obtain ⟨hpEq, hpCl⟩ := targetMajorPins_ext hKnot fe₁.env fe₂.env hFindI hMds hs
    have hs₂ := hpCl () s₂ hpins
    rw [cm_bind_eq (hpEq.symm.trans hpins)]
    obtain ⟨rest, s₃, hrest, hRun3⟩ := cm_bind_ok hRun2
    obtain ⟨hrest₂, hInds, hRestCl, hs₃⟩ := classMajors_ext hExt hKnot hName₁ hMem hPfvs hCtorsAs
      (fun k hk => hKeys k (List.mem_cons_of_mem _ hk)) hs₂ hrest
    rw [cm_bind_eq hrest₂]
    obtain ⟨rfl, rfl⟩ := cm_pure_ok hRun3
    refine ⟨rfl, by simp [hMind, hInds], fun M' hM' => ?_, hs₃⟩
    rcases List.mem_cons.mp hM' with rfl | hM''
    · exact ⟨hFindI, hMpfvs, hMds, hMctors, hMctorsFind⟩
    · exact hRestCl M' hM''

/-- `checkBlockClasses` transports `.ok` across closed extensions and yields full
closure invariants on `Ms` and `auxList` together with `StateClosed`. -/
theorem checkBlockClasses_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (hExt : ClosedExt fe₁ fe₂) (hKnot : KnotExtAt mode fe₁ fe₂ checkFuel)
    (hName₁ : ∀ k ci, fe₁.find? k = some ci → ci.name = k)
    (env₁ env₂ : Env md)
    {p : BlockShape md} {params : List (Expr md)}
    {ctorsAs : List (List (ConstantVal md × Nat))}
    {s s' : CState md} {rd : ClassRead md} {Ms : List (TargetMajor md)}
    {auxList : List (AuxClassEntry md)}
    (hMem : ∀ n ∈ p.memberNames, (fe₁.find? n).isSome = true)
    (hParams : ∀ x ∈ params, constsResolveFP fe₁ x = true)
    (hCtorsAs : ∀ cs ∈ ctorsAs, ∀ c ∈ cs, constsResolveFP fe₁ c.1.type = true)
    (hAllCtors : ∀ c ∈ p.allCtors, constsResolveFP fe₁ c.1.type = true)
    (hMotRes : ∀ k ∈ rd.classes, ∀ d ∈ (classKeyCanon params k).ds, constsResolveFP fe₁ d = true)
    (hs : StateClosed fe₁ s)
    (hRun : checkBlockClasses (blockOpsC mode fe₁) fe₁ env₁ p params ctorsAs s =
      .ok ((rd, Ms, auxList), s')) :
    checkBlockClasses (blockOpsC mode fe₂) fe₂ env₂ p params ctorsAs s =
      .ok ((rd, Ms, auxList), s') ∧
    (∀ M ∈ Ms,
      (fe₁.find? M.ind).isSome = true ∧
      (∀ x ∈ M.pfvs, constsResolveFP fe₁ x = true) ∧
      (∀ d ∈ M.ds, constsResolveFP fe₁ d = true) ∧
      (∀ c ∈ M.ctors, constsResolveFP fe₁ c.1.type = true) ∧
      (∀ c ∈ M.ctors, (fe₁.find? c.1.name).isSome = true ∨ ∃ cs ∈ ctorsAs, c ∈ cs)) ∧
    (∀ a ∈ auxList, ∀ d ∈ a.ds, constsResolveFP fe₁ d = true) ∧
    StateClosed fe₁ s' := by
  unfold checkBlockClasses at hRun ⊢
  obtain ⟨rd', s₁, hrdRun, hRun1⟩ := cm_bind_ok hRun
  obtain ⟨hrd₁, rfl⟩ := cm_unwrapOr_ok hrdRun
  obtain ⟨keys, s₂, hkeysRun, hRun2⟩ := cm_bind_ok hRun1
  obtain ⟨Ms', s₃, hMsRun, hRun3⟩ := cm_bind_ok hRun2
  obtain ⟨hFirst, hRun4⟩ := cm_unless_throw_ok hRun3
  obtain ⟨hOut, hRun5⟩ := cm_unless_throw_ok hRun4
  obtain ⟨auxList', s₄, hauxRun, hRun6⟩ := cm_bind_ok hRun5
  obtain ⟨_, s₅, hmatchRun, hRun7⟩ := cm_bind_ok hRun6
  obtain ⟨hmates, hRun8⟩ := cm_unless_throw_ok hRun7
  obtain ⟨hg7, hRun9⟩ := cm_unless_throw_ok hRun8
  obtain ⟨hEqOut, rfl⟩ := cm_pure_ok hRun9
  obtain ⟨rfl, rfl, rfl⟩ := hEqOut
  obtain ⟨hKeysEq, hKeysCl⟩ := cm_list_mapM_ext
    (P := fun (k : ClassKey md) => ∀ d ∈ (classKeyCanon params k).ds, constsResolveFP fe₁ d = true)
    (Q := fun (k k' : ClassKey md) => k'.ind = k.ind ∧ ∀ d ∈ k'.ds, constsResolveFP fe₁ d = true)
    (fun k hk s₀ hs₀ => by
      obtain ⟨heq, hcl⟩ := classKeyOf_ext hKnot env₁ env₂ (nP := p.nP) hk hs₀
      exact ⟨heq, fun b s' hb => let ⟨h1, h2, h3⟩ := hcl b s' hb; ⟨⟨h1, h2⟩, h3⟩⟩)
    s hMotRes hs
  obtain ⟨hKeysRel, hs₂⟩ := hKeysCl keys s₂ hkeysRun
  have hKeysDs : ∀ k ∈ keys, ∀ d ∈ k.ds, constsResolveFP fe₁ d = true := by
    intro k hk
    obtain ⟨_, _, _, hds⟩ := hKeysRel.mem_right k hk
    exact hds
  obtain ⟨hMs₂, hMsInds, hMsCl, hs₃⟩ :=
    classMajors_ext hExt hKnot hName₁ hMem hParams hCtorsAs hKeysDs hs₂ hMsRun
  have hKeysInds : keys.map (·.ind) = rd.classes.map (·.ind) :=
    hKeysRel.map_eq (fun _ _ h => h.1)
  have hrd₂ : classRead p.nP (classNPcOf p fe₂) p.recs = some rd := by
    refine classRead_congr hrd₁ fun k hk => ?_
    have hmem : k.ind ∈ Ms.map (·.ind) := by
      rw [hMsInds, hKeysInds]
      exact List.mem_map.mpr ⟨k, hk, rfl⟩
    obtain ⟨M, hM, hMind⟩ := List.mem_map.mp hmem
    rw [← hMind]
    exact classNPcOf_eq hExt (Or.inr (hMsCl M hM).1)
  obtain ⟨haux₂, rfl, hAuxCl⟩ := computeAuxClasses_ext hExt hParams hAllCtors hauxRun
  have hs' : StateClosed fe₁ s' := by
    unfold checkAuxClassesMatch at hmatchRun
    split at hmatchRun
    · exact (cm_pure_ok hmatchRun).2 ▸ hs₃
    · split at hmatchRun
      · exact False.elim (cm_throw_ne_ok hmatchRun)
      · exact False.elim (cm_throw_ne_ok hmatchRun)
  rw [cm_bind_eq (by rw [hrd₂]; exact cm_unwrapOr_some _ _ _)]
  rw [cm_bind_eq (hKeysEq.symm.trans hkeysRun)]
  rw [cm_bind_eq hMs₂]
  rw [if_pos hFirst]
  rw [if_pos hOut]
  dsimp only
  rw [cm_bind_eq haux₂]
  rw [cm_bind_eq hmatchRun]
  rw [if_pos hmates]
  rw [if_pos hg7]
  exact ⟨rfl, hMsCl, hAuxCl, hs'⟩

end ContextAndClasses

/-! ## Stage 1d: Positivity walk, abstracted constructor sorts, and seeds -/

section PositivityAndSeeds

private def ProgClosed (fe : FEnv md) (prog : List (NestHole md)) : Prop :=
  ∀ h ∈ prog, (fe.find? h.key.cname).isSome = true ∧
    ∀ d ∈ h.key.ds, constsResolveFP fe d = true

private def TblClosed (fe : FEnv md) (st : NestState md) : Prop :=
  ∀ e ∈ st.ctorNfs.toList,
    constsResolveFP fe e.ty = true ∧ ∀ d ∈ e.ds, constsResolveFP fe d = true

private theorem nestCtx_hiAt_withFind (ctx : NestCtx md)
    (f : Key md → Option (ConstantInfo md)) (n : Nat) :
    ({ ctx with find? := f } : NestCtx md).hiAt n = ctx.hiAt n := rfl

private theorem nestWalkStack_withFind (ctx : NestCtx md)
    (f : Key md → Option (ConstantInfo md)) (prog : List (NestHole md)) (ds : List (Expr md)) :
    nestWalkStack { ctx with find? := f } prog ds = nestWalkStack ctx prog ds := rfl

private theorem nestHoleAt_withFind (ctx : NestCtx md)
    (f : Key md → Option (ConstantInfo md)) (prog : List (NestHole md)) (i : Nat) :
    nestHoleAt { ctx with find? := f } prog i = nestHoleAt ctx prog i := rfl

private theorem nestUniform_withFind (ctx : NestCtx md)
    (f : Key md → Option (ConstantInfo md)) (ctorss : List (List (ConstantVal md × Nat))) :
    nestUniform (m := CheckCM md) { ctx with find? := f } ctorss =
      nestUniform (m := CheckCM md) ctx ctorss := rfl

private theorem nestUniform_ok_state {ctx : NestCtx md}
    {ctorss : List (List (ConstantVal md × Nat))} {s s' : CState md} {u : Unit}
    (h : nestUniform (m := CheckCM md) ctx ctorss s = .ok (u, s')) : s' = s := by
  unfold nestUniform at h
  cases hf : ctorss.findSome? (·.find? (!nestUniformOk ctx ·.1)) with
  | some c => rw [hf] at h; exact False.elim (cm_throw_ne_ok h)
  | none => rw [hf] at h; exact (cm_pure_ok h).2

private theorem nestHoleImg_withFind (ctx : NestCtx md)
    (f : Key md → Option (ConstantInfo md)) :
    ∀ (prog : List (NestHole md)) (i : Nat),
      nestHoleImg { ctx with find? := f } prog i = nestHoleImg ctx prog i
  | [], _ => rfl
  | h :: prog, i => by
    unfold nestHoleImg
    have hfun : nestHoleImg { ctx with find? := f } prog = nestHoleImg ctx prog :=
      funext (nestHoleImg_withFind ctx f prog)
    rw [hfun]; rfl

private theorem nestCtorNf_withFind (ctx : NestCtx md)
    (f : Key md → Option (ConstantInfo md))
    (prog : List (NestHole md)) (hi : Nat) (us : List Level)
    (ds : List (Expr md)) (cv : ConstantVal md)
    (nds : List (Expr md × BinderMeta)) (cur : Expr md) :
    nestCtorNf { ctx with find? := f } prog hi us ds cv nds cur =
      nestCtorNf ctx prog hi us ds cv nds cur := by
  unfold nestCtorNf
  have hfun : nestHoleImg { ctx with find? := f } prog = nestHoleImg ctx prog :=
    funext (nestHoleImg_withFind ctx f prog)
  rw [hfun]

private theorem cr_nestHoleImg {fe : FEnv md} {ctx : NestCtx md}
    (hMem : ∀ n ∈ ctx.names, (fe.find? n).isSome = true)
    (hParams : ∀ x ∈ ctx.params, constsResolveFP fe x = true) :
    ∀ {prog : List (NestHole md)}, ProgClosed fe prog →
      ∀ i v, nestHoleImg ctx prog i = some v → constsResolveFP fe v = true
  | [], _, i, v, h => by
    unfold nestHoleImg at h
    split at h
    · rename_i hlt
      simp only [Option.some.injEq] at h
      subst h
      have hidx : i - ctx.nP < ctx.names.length := by
        unfold NestCtx.hiAt at hlt; omega
      have hget : ctx.names.getD (i - ctx.nP) default = ctx.names[i - ctx.nP] := by
        simp [List.getD_eq_getElem?_getD, hidx]
      refine constsResolveFP_mkAppN ?_ hParams
      rw [constsResolveFP_const, hget]
      exact hMem _ (List.getElem_mem hidx)
    · exact nomatch h
  | h :: prog, hProg, i, v, hImg => by
    unfold nestHoleImg at hImg
    have hProg' : ProgClosed fe prog := fun x hx => hProg x (List.mem_cons_of_mem _ hx)
    split at hImg
    · simp only [Option.some.injEq] at hImg
      subst hImg
      obtain ⟨hFind, hDs⟩ := hProg h List.mem_cons_self
      refine constsResolveFP_mkAppN (by simp [hFind]) ?_
      intro a ha
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
      exact cr_replaceFVarsMemo (cr_nestHoleImg hMem hParams hProg') (hDs d hd)
    · exact cr_nestHoleImg hMem hParams hProg' i v hImg

private theorem cr_nestCtorNf {fe : FEnv md} {ctx : NestCtx md}
    (hMem : ∀ n ∈ ctx.names, (fe.find? n).isSome = true)
    (hParams : ∀ x ∈ ctx.params, constsResolveFP fe x = true)
    {prog : List (NestHole md)} (hProg : ProgClosed fe prog)
    {hi : Nat} {us : List Level} {ds : List (Expr md)} {cv : ConstantVal md}
    {nds : List (Expr md × BinderMeta)} {cur : Expr md}
    (hDs : ∀ d ∈ ds, constsResolveFP fe d = true)
    (hNds : ∀ b ∈ nds, constsResolveFP fe b.1 = true)
    (hCur : constsResolveFP fe cur = true) :
    let e := nestCtorNf ctx prog hi us ds cv nds cur
    constsResolveFP fe e.ty = true ∧ ∀ d ∈ e.ds, constsResolveFP fe d = true := by
  dsimp only [nestCtorNf]
  have hf := cr_nestHoleImg hMem hParams hProg
  refine ⟨cr_replaceFVarsMemo hf (cr_closeTelescope hNds hCur), fun d hd => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
  exact cr_replaceFVarsMemo hf (hDs x hx)

private theorem tblClosed_push {fe : FEnv md} {st : NestState md} {e : NestCtorNf md}
    (hTbl : TblClosed fe st)
    (hTy : constsResolveFP fe e.ty = true)
    (hDs : ∀ d ∈ e.ds, constsResolveFP fe d = true) :
    TblClosed fe { st with ctorNfs := st.ctorNfs.push e } := by
  intro x hx
  rw [Array.toList_push] at hx
  rcases List.mem_append.mp hx with hx' | hx'
  · exact hTbl x hx'
  · simp only [List.mem_singleton] at hx'
    subst hx'
    exact ⟨hTy, hDs⟩

private theorem nestContainer_ext {fe₁ fe₂ : FEnv md} (hExt : ClosedExt fe₁ fe₂)
    {ctx₁ : NestCtx md} (hCtx : ctx₁.find? = fe₁.find?)
    {C : Key md} {nPc : Nat} {ctors : List (ConstantVal md × Nat)}
    (hRun : nestContainer ctx₁ C = some (nPc, ctors)) :
    nestContainer { ctx₁ with find? := fe₂.find? } C = some (nPc, ctors) ∧
    (fe₁.find? C).isSome = true ∧
    (∀ c ∈ ctors, constsResolveFP fe₁ c.1.type = true) := by
  unfold nestContainer at hRun ⊢
  rw [hCtx] at hRun
  dsimp only
  cases hfc : fe₁.find? C with
  | none => rw [hfc] at hRun; exact nomatch hRun
  | some ci =>
    rw [hfc] at hRun
    rw [hExt.ext _ _ hfc]
    cases ci with
    | indInfo _ caps =>
      dsimp only at hRun ⊢
      cases hcs : caps.ctors.mapM (fun n => (fe₁.find? n).bind (nestCtorEntry C)) with
      | none => rw [hcs] at hRun; exact nomatch hRun
      | some cs =>
        rw [hcs] at hRun
        have hcs₂ : caps.ctors.mapM (fun n => (fe₂.find? n).bind (nestCtorEntry C)) = some cs := by
          refine option_mapM_congr_some hcs fun n _ entry hen => ?_
          cases hfn : fe₁.find? n with
          | none => rw [hfn] at hen; exact nomatch hen
          | some cj =>
            rw [hfn] at hen
            rw [hExt.ext _ _ hfn]
            exact hen
        rw [hcs₂]
        have hcsCl : ∀ e ∈ cs, constsResolveFP fe₁ e.1.type = true := by
          intro e he
          obtain ⟨n, _, hen⟩ := option_mapM_mem hcs e he
          cases hfn : fe₁.find? n with
          | none => rw [hfn] at hen; exact nomatch hen
          | some cj =>
            rw [hfn] at hen
            dsimp only [Option.bind] at hen
            cases cj with
            | ctorInfo cv cnP cnF =>
              unfold nestCtorEntry at hen
              dsimp only at hen
              cases hsp : cv.type.stripPis (cnP + cnF) with
              | none => rw [hsp] at hen; exact nomatch hen
              | some pair =>
                rcases pair with ⟨_, body⟩
                rw [hsp] at hen
                dsimp only at hen
                cases hgf : body.getAppFn with
                | const nm _ =>
                  rw [hgf] at hen
                  dsimp only at hen
                  split at hen
                  · simp only [Option.some.injEq] at hen
                    subst hen
                    exact hExt.closed₁.find?_type hfn
                  · exact nomatch hen
                | _ => rw [hgf] at hen; exact nomatch hen
            | _ => exact nomatch hen
        cases cs with
        | nil =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hRun
          obtain ⟨rfl, rfl⟩ := hRun
          exact ⟨rfl, rfl, (fun _ h => nomatch h)⟩
        | cons hd tl =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hRun
          obtain ⟨rfl, rfl⟩ := hRun
          refine ⟨rfl, rfl, fun c hc => ?_⟩
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
          exact hcsCl e he
    | _ => exact nomatch hRun

private theorem nestGroupCtors_ext {fe₁ fe₂ : FEnv md} (hExt : ClosedExt fe₁ fe₂)
    {ctx₁ : NestCtx md} (hCtx : ctx₁.find? = fe₁.find?) {nPc : Nat} :
    ∀ {cs : List (Key md)} {s s' : CState md} {ctors : List (ConstantVal md × Nat)},
      nestGroupCtors (m := CheckCM md) ctx₁ nPc cs s = .ok (ctors, s') →
      nestGroupCtors (m := CheckCM md) { ctx₁ with find? := fe₂.find? } nPc cs s =
        .ok (ctors, s') ∧
      s' = s ∧
      (∀ c ∈ ctors, constsResolveFP fe₁ c.1.type = true)
  | [], s, s', ctors, hRun => by
    unfold nestGroupCtors at hRun ⊢
    obtain ⟨rfl, rfl⟩ := cm_pure_ok hRun
    exact ⟨rfl, rfl, (fun _ h => nomatch h)⟩
  | c :: cs, s, s', ctors, hRun => by
    unfold nestGroupCtors at hRun ⊢
    obtain ⟨q, s₁, hqRun, hRun1⟩ := cm_bind_ok hRun
    obtain ⟨hq, rfl⟩ := cm_unwrapOr_ok hqRun
    rcases q with ⟨nPc', ctors₁⟩
    obtain ⟨hq₂, _, hCtors₁⟩ := nestContainer_ext hExt hCtx hq
    rw [cm_bind_eq (by rw [hq₂]; exact cm_unwrapOr_some _ _ _)]
    dsimp only at hRun1 ⊢
    obtain ⟨hOk, hRun2⟩ := cm_unless_throw_ok hRun1
    rw [if_pos hOk]
    obtain ⟨rest, s₂, hrest, hRun3⟩ := cm_bind_ok hRun2
    obtain ⟨hrest₂, rfl, hRestCl⟩ := nestGroupCtors_ext hExt hCtx hrest
    rw [cm_bind_eq hrest₂]
    obtain ⟨rfl, rfl⟩ := cm_pure_ok hRun3
    refine ⟨rfl, rfl, fun x hx => ?_⟩
    rcases List.mem_append.mp hx with hx' | hx'
    · exact hCtors₁ x hx'
    · exact hRestCl x hx'

private theorem nestInstType_ext {fe₁ fe₂ : FEnv md} (hExt : ClosedExt fe₁ fe₂)
    {ctx₁ : NestCtx md} (hCtx : ctx₁.find? = fe₁.find?)
    {hi : Nat} {key : NestKey md} {s s' : CState md} {nIdx : Nat} {ty : Expr md}
    (hDs : ∀ d ∈ key.ds, constsResolveFP fe₁ d = true)
    (hRun : nestInstType (m := CheckCM md) ctx₁ hi key s = .ok ((nIdx, ty), s')) :
    nestInstType (m := CheckCM md) { ctx₁ with find? := fe₂.find? } hi key s =
      .ok ((nIdx, ty), s') ∧
    s' = s ∧
    (fe₁.find? key.cname).isSome = true ∧
    constsResolveFP fe₁ ty = true := by
  unfold nestInstType at hRun ⊢
  obtain ⟨cvC, s₁, hcvRun, hRun1⟩ := cm_bind_ok hRun
  obtain ⟨hcv, rfl⟩ := cm_unwrapOr_ok hcvRun
  rw [hCtx] at hcv
  have hFind : (fe₁.find? key.cname).isSome = true ∧
      constsResolveFP fe₁ cvC.type = true ∧
      fe₂.find? key.cname = fe₁.find? key.cname := by
    cases hfi : fe₁.find? key.cname with
    | none => rw [hfi] at hcv; exact nomatch hcv
    | some ci =>
      rw [hfi] at hcv
      cases ci with
      | indInfo cv _ =>
        simp only [Option.some.injEq] at hcv
        subst hcv
        exact ⟨rfl, hExt.closed₁.find?_type hfi, hExt.ext _ _ hfi⟩
      | _ => exact nomatch hcv
  rw [cm_bind_eq (by dsimp only; rw [hFind.2.2, ← hCtx]; exact hcvRun)]
  obtain ⟨h1, hRun2⟩ := cm_unless_throw_ok hRun1
  rw [if_pos h1]
  obtain ⟨h2, hRun3⟩ := cm_unless_throw_ok hRun2
  rw [if_pos h2]
  dsimp only
  obtain ⟨ty', s₂, htyRun, hRun4⟩ := cm_bind_ok hRun3
  rw [cm_bind_eq htyRun]
  obtain ⟨hty, rfl⟩ := cm_unwrapOr_ok htyRun
  have htyCl : constsResolveFP fe₁ ty' = true := by
    refine cr_instPisWith hDs ?_ hty
    rw [constsResolveFP_instantiateLevelParams]
    exact hFind.2.1
  obtain ⟨u, s₃, huRun, hRun5⟩ := cm_bind_ok hRun4
  rw [cm_bind_eq huRun]
  obtain ⟨_, rfl⟩ := cm_unwrapOr_ok huRun
  obtain ⟨h3, hRun6⟩ := cm_if_throw_ok hRun5
  rw [if_neg h3]
  obtain ⟨eqv, s₄, heqvRun, hRun7⟩ := cm_bind_ok hRun6
  rw [cm_bind_eq heqvRun]
  obtain ⟨_, rfl⟩ := cm_liftFueled_ok heqvRun
  obtain ⟨h4, hRun8⟩ := cm_unless_throw_ok hRun7
  rw [if_pos h4]
  obtain ⟨hEqOut, rfl⟩ := cm_pure_ok hRun8
  obtain ⟨rfl, rfl⟩ := hEqOut
  exact ⟨rfl, rfl, hFind.1, htyCl⟩

private theorem nestFrameMates_eq {fe₁ fe₂ : FEnv md} (hExt : ClosedExt fe₁ fe₂)
    {ctx₁ : NestCtx md} (hCtx : ctx₁.find? = fe₁.find?) {C : Key md}
    (hFind : (fe₁.find? C).isSome = true) :
    nestFrameMates { ctx₁ with find? := fe₂.find? } C = nestFrameMates ctx₁ C := by
  unfold nestFrameMates nestBlockOf
  dsimp only
  rw [hCtx, hExt.find?_eq_of_isSome hFind]

private theorem nestArity_eq {fe₁ fe₂ : FEnv md} (hExt : ClosedExt fe₁ fe₂)
    {ctx₁ : NestCtx md} (hCtx : ctx₁.find? = fe₁.find?) {C : Key md}
    (hFind : (fe₁.find? C).isSome = true) :
    nestArity { ctx₁ with find? := fe₂.find? } C = nestArity ctx₁ C := by
  unfold nestArity
  dsimp only
  rw [hCtx, hExt.find?_eq_of_isSome hFind]

private theorem nestHoleAt_cname_isSome {fe : FEnv md} {ctx : NestCtx md}
    (hMem : ∀ n ∈ ctx.names, (fe.find? n).isSome = true)
    {prog : List (NestHole md)} (hProg : ProgClosed fe prog)
    {i : Nat} {h : NestHole md} (hAt : nestHoleAt ctx prog i = some h) :
    (fe.find? h.key.cname).isSome = true := by
  unfold nestHoleAt at hAt
  split at hAt
  · have hmem := List.mem_of_getElem? hAt
    rcases List.mem_append.mp hmem with hroot | hpr
    · unfold NestCtx.rootHoles at hroot
      obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hroot
      exact hMem n hn
    · exact (hProg h (List.mem_reverse.mp hpr)).1
  · exact nomatch hAt

private theorem nestGrowGroup_ext {fe₁ fe₂ : FEnv md} (hExt : ClosedExt fe₁ fe₂)
    {ctx₁ : NestCtx md} (hCtx : ctx₁.find? = fe₁.find?)
    {hi : Nat} {us : List Level} {ds : List (Expr md)}
    (hDs : ∀ d ∈ ds, constsResolveFP fe₁ d = true) :
    ∀ {cs : List (Key md)} {grp grp' : List (Key md × Expr md)} {s s' : CState md},
      grp ≠ [] →
      (∀ p ∈ grp, (fe₁.find? p.1).isSome = true ∧ constsResolveFP fe₁ p.2 = true) →
      nestGrowGroup (m := CheckCM md) ctx₁ hi us ds cs grp s = .ok (grp', s') →
      nestGrowGroup (m := CheckCM md) { ctx₁ with find? := fe₂.find? } hi us ds cs grp s =
        .ok (grp', s') ∧
      s' = s ∧
      grp' ≠ [] ∧
      (∀ p ∈ grp', (fe₁.find? p.1).isSome = true ∧ constsResolveFP fe₁ p.2 = true)
  | [], grp, grp', s, s', hNe, hGrp, hRun => by
    unfold nestGrowGroup at hRun ⊢
    obtain ⟨rfl, rfl⟩ := cm_pure_ok hRun
    exact ⟨rfl, rfl, hNe, hGrp⟩
  | c :: cs, grp, grp', s, s', hNe, hGrp, hRun => by
    unfold nestGrowGroup at hRun ⊢
    obtain ⟨⟨nIdx, cty⟩, s₁, hinst, hRun1⟩ := cm_bind_ok hRun
    obtain ⟨hinst₂, rfl, hFind, hCty⟩ := nestInstType_ext hExt hCtx hDs hinst
    rw [cm_bind_eq hinst₂]
    dsimp only at hRun1 ⊢
    have hGrp' : ∀ p ∈ grp ++ [(c, cty)],
        (fe₁.find? p.1).isSome = true ∧ constsResolveFP fe₁ p.2 = true := by
      intro p hp
      rcases List.mem_append.mp hp with hp' | hp'
      · exact hGrp p hp'
      · simp only [List.mem_singleton] at hp'
        subst hp'
        exact ⟨hFind, hCty⟩
    have hNe' : grp ++ [(c, cty)] ≠ [] := by simp
    exact nestGrowGroup_ext hExt hCtx hDs hNe' hGrp' hRun1

private theorem nestFields_ext {fe₁ : FEnv md}
    {rec₁ rec₂ : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      CheckCM md (NestFieldKind × Expr md × NestState md)}
    (hRec : ∀ prog dep kb e st s k nd st' s',
      ProgClosed fe₁ prog → constsResolveFP fe₁ e = true → TblClosed fe₁ st → StateClosed fe₁ s →
      rec₁ prog dep kb e st s = .ok ((k, nd, st'), s') →
      rec₂ prog dep kb e st s = .ok ((k, nd, st'), s') ∧
        constsResolveFP fe₁ nd = true ∧ TblClosed fe₁ st' ∧ StateClosed fe₁ s')
    {prog : List (NestHole md)} (hProg : ProgClosed fe₁ prog)
    {base : Nat} {err : CheckError md} :
    ∀ (nF j : Nat) (cur : Expr md) (st : NestState md) (s s' : CState md)
      (ks : List NestFieldKind) (nds : List (Expr md × BinderMeta))
      (res : Expr md) (st' : NestState md),
      constsResolveFP fe₁ cur = true →
      TblClosed fe₁ st →
      StateClosed fe₁ s →
      nestFields rec₁ prog base err nF j cur st s = .ok ((ks, nds, res, st'), s') →
      nestFields rec₂ prog base err nF j cur st s = .ok ((ks, nds, res, st'), s') ∧
      (∀ b ∈ nds, constsResolveFP fe₁ b.1 = true) ∧
      constsResolveFP fe₁ res = true ∧
      TblClosed fe₁ st' ∧
      StateClosed fe₁ s'
  | 0, _, cur, st, s, s', ks, nds, res, st', hCur, hTbl, hs, hRun => by
    unfold nestFields at hRun ⊢
    obtain ⟨hEq, rfl⟩ := cm_pure_ok hRun
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hEq
    exact ⟨rfl, (fun _ h => nomatch h), hCur, hTbl, hs⟩
  | nF + 1, j, cur, st, s, s', ks, nds, res, st', hCur, hTbl, hs, hRun => by
    unfold nestFields at hRun ⊢
    cases cur with
    | forallE a b bm =>
      dsimp only at hRun ⊢
      simp only [constsResolveFP_forallE, Bool.and_eq_true] at hCur
      obtain ⟨⟨k, nd, st₁⟩, s₁, h1, hRun1⟩ := cm_bind_ok hRun
      obtain ⟨h1₂, hNd, hTbl₁, hs₁⟩ := hRec prog (base + j) 0 a st s k nd st₁ s₁
        hProg hCur.1 hTbl hs h1
      rw [cm_bind_eq h1₂]
      dsimp only at hRun1 ⊢
      have hInst : constsResolveFP fe₁ (b.instantiate1 (.fvar (base + j) a)) = true :=
        constsResolveFP_instantiate1 (by simp [hCur.1]) 0 hCur.2
      obtain ⟨⟨ks', nds', res', st₂⟩, s₂, h2, hRun2⟩ := cm_bind_ok hRun1
      obtain ⟨h2₂, hNds', hRes', hTbl₂, hs₂⟩ :=
        nestFields_ext hRec hProg nF (j + 1) _ st₁ s₁ s₂ ks' nds' res' st₂ hInst hTbl₁ hs₁ h2
      rw [cm_bind_eq h2₂]
      dsimp only at hRun2 ⊢
      obtain ⟨hEq, rfl⟩ := cm_pure_ok hRun2
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hEq
      refine ⟨rfl, fun x hx => ?_, hRes', hTbl₂, hs₂⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hNd
      · exact hNds' x hx'
    | _ => exact False.elim (cm_throw_ne_ok hRun)

private theorem nestCtors_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (hKnot : KnotExtAt mode fe₁ fe₂ checkFuel) (env₁ env₂ : Env md)
    {ctx₁ : NestCtx md}
    (hMem : ∀ n ∈ ctx₁.names, (fe₁.find? n).isSome = true)
    (hParams : ∀ x ∈ ctx₁.params, constsResolveFP fe₁ x = true)
    {rec₁ rec₂ : Expr md → List (NestHole md) → Nat → Nat → Expr md → NestState md →
      CheckCM md (NestFieldKind × Expr md × NestState md)}
    (hRec : ∀ crest, constsResolveFP fe₁ crest = true →
      ∀ prog dep kb e st s k nd st' s',
        ProgClosed fe₁ prog → constsResolveFP fe₁ e = true → TblClosed fe₁ st → StateClosed fe₁ s →
        rec₁ crest prog dep kb e st s = .ok ((k, nd, st'), s') →
        rec₂ crest prog dep kb e st s = .ok ((k, nd, st'), s') ∧
          constsResolveFP fe₁ nd = true ∧ TblClosed fe₁ st' ∧ StateClosed fe₁ s')
    {prog : List (NestHole md)} (hProg : ProgClosed fe₁ prog)
    {hi : Nat} {us : List Level} {ds : List (Expr md)}
    {names : List (Key md)} {holes : List (Expr md)}
    (hDs : ∀ d ∈ ds, constsResolveFP fe₁ d = true)
    (hHoles : ∀ h ∈ holes, constsResolveFP fe₁ h = true) :
    ∀ {cs : List (ConstantVal md × Nat)} {st st' : NestState md} {s s' : CState md}
      {os : List (List NestFieldKind × Expr md)},
      (∀ c ∈ cs, constsResolveFP fe₁ c.1.type = true) →
      TblClosed fe₁ st →
      StateClosed fe₁ s →
      nestCtors ctx₁ (blockOpsC mode fe₁) env₁ rec₁ prog hi us ds names holes cs st s =
        .ok ((os, st'), s') →
      nestCtors { ctx₁ with find? := fe₂.find? } (blockOpsC mode fe₂) env₂ rec₂ prog hi us ds
        names holes cs st s = .ok ((os, st'), s') ∧
      (∀ o ∈ os, constsResolveFP fe₁ o.2 = true) ∧
      TblClosed fe₁ st' ∧
      StateClosed fe₁ s'
  | [], st, st', s, s', os, _, hTbl, hs, hRun => by
    unfold nestCtors at hRun ⊢
    obtain ⟨hEq, rfl⟩ := cm_pure_ok hRun
    obtain ⟨rfl, rfl⟩ := hEq
    exact ⟨rfl, (fun _ h => nomatch h), hTbl, hs⟩
  | (cv, nF) :: cs, st, st', s, s', os, hCs, hTbl, hs, hRun => by
    unfold nestCtors at hRun ⊢
    obtain ⟨crest, s₁, hcrRun, hRun1⟩ := cm_bind_ok hRun
    rw [cm_bind_eq hcrRun]
    obtain ⟨hcr, rfl⟩ := cm_unwrapOr_ok hcrRun
    have hCrestCl : constsResolveFP fe₁ crest = true := by
      refine cr_nestCrest hDs hHoles ?_ hcr
      rw [constsResolveFP_instantiateLevelParams]
      exact hCs (cv, nF) List.mem_cons_self
    obtain ⟨ty, s₂, hty, hRun2⟩ := cm_bind_ok hRun1
    obtain ⟨hiEq, hiCl⟩ := blockOpsC_inferType_ext hKnot env₁ env₂ hCrestCl hs
    obtain ⟨htyCl, hs₂⟩ := hiCl ty s₂ hty
    rw [cm_bind_eq (hiEq.symm.trans hty)]
    obtain ⟨u, s₃, hu, hRun3⟩ := cm_bind_ok hRun2
    obtain ⟨heEq, heCl⟩ := blockOpsC_ensureSort_ext hKnot env₁ env₂ htyCl hs₂
    have hs₃ := heCl u s₃ hu
    rw [cm_bind_eq (heEq.symm.trans hu)]
    obtain ⟨⟨ks, nds, cur, st₁⟩, s₄, hfs, hRun4⟩ := cm_bind_ok hRun3
    obtain ⟨hfs₂, hNds, hCur, hTbl₁, hs₄⟩ := nestFields_ext (hRec crest hCrestCl) hProg
      nF 0 crest st s₃ s₄ ks nds cur st₁ hCrestCl hTbl hs₃ hfs
    rw [cm_bind_eq hfs₂]
    dsimp only at hRun4 ⊢
    obtain ⟨hUsed, hRun5⟩ := cm_if_throw_ok hRun4
    rw [if_neg hUsed]
    obtain ⟨hRes, hRun6⟩ := cm_unless_throw_ok hRun5
    rw [if_pos hRes]
    obtain ⟨hMf, hRun7⟩ := cm_unless_throw_ok hRun6
    rw [if_pos hMf]
    have hNfCl := cr_nestCtorNf (hi := hi) (us := us) (cv := cv) hMem hParams hProg hDs hNds hCur
    have hTbl₂ : TblClosed fe₁
        { st₁ with ctorNfs := st₁.ctorNfs.push (nestCtorNf ctx₁ prog hi us ds cv nds cur) } :=
      tblClosed_push hTbl₁ hNfCl.1 hNfCl.2
    rw [nestCtorNf_withFind ctx₁ fe₂.find?]
    obtain ⟨⟨os', st₂⟩, s₅, hrest, hRun8⟩ := cm_bind_ok hRun7
    obtain ⟨hrest₂, hOs', hTbl₂', hs₅⟩ := nestCtors_ext hKnot env₁ env₂ hMem hParams hRec hProg
      hDs hHoles (fun c hc => hCs c (List.mem_cons_of_mem _ hc)) hTbl₂ hs₄ hrest
    rw [cm_bind_eq hrest₂]
    dsimp only at hRun8 ⊢
    obtain ⟨hEq, rfl⟩ := cm_pure_ok hRun8
    obtain ⟨rfl, rfl⟩ := hEq
    refine ⟨rfl, fun o ho => ?_, hTbl₂', hs₅⟩
    rcases List.mem_cons.mp ho with rfl | ho'
    · exact cr_closeTelescope hNds hCur
    · exact hOs' o ho'

private theorem nestFrame_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (hExt : ClosedExt fe₁ fe₂) (hKnot : KnotExtAt mode fe₁ fe₂ checkFuel)
    (env₁ env₂ : Env md) {ctx₁ : NestCtx md} (hCtx : ctx₁.find? = fe₁.find?)
    (hMem : ∀ n ∈ ctx₁.names, (fe₁.find? n).isSome = true)
    (hParams : ∀ x ∈ ctx₁.params, constsResolveFP fe₁ x = true)
    {rec₁ rec₂ : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      CheckCM md (NestFieldKind × Expr md × NestState md)}
    (hRec : ∀ prog dep kb e st s k nd st' s',
      ProgClosed fe₁ prog → constsResolveFP fe₁ e = true → TblClosed fe₁ st → StateClosed fe₁ s →
      rec₁ prog dep kb e st s = .ok ((k, nd, st'), s') →
      rec₂ prog dep kb e st s = .ok ((k, nd, st'), s') ∧
        constsResolveFP fe₁ nd = true ∧ TblClosed fe₁ st' ∧ StateClosed fe₁ s')
    {prog : List (NestHole md)} {hi nPc : Nat} {us : List Level} {ds : List (Expr md)}
    {grp : List (Key md × Expr md)} {st st' : NestState md} {s s' : CState md}
    (hProg : ProgClosed fe₁ prog)
    (hDs : ∀ d ∈ ds, constsResolveFP fe₁ d = true)
    (hGrpNe : grp ≠ [])
    (hGrp : ∀ p ∈ grp, (fe₁.find? p.1).isSome = true ∧ constsResolveFP fe₁ p.2 = true)
    (hTbl : TblClosed fe₁ st) (hs : StateClosed fe₁ s)
    (hRun : nestFrame ctx₁ (blockOpsC mode fe₁) env₁ rec₁ prog hi us ds nPc grp st s =
      .ok (st', s')) :
    nestFrame { ctx₁ with find? := fe₂.find? } (blockOpsC mode fe₂) env₂ rec₂ prog hi us ds nPc
      grp st s = .ok (st', s') ∧
    TblClosed fe₁ st' ∧
    StateClosed fe₁ s' := by
  unfold nestFrame at hRun ⊢
  have hHdMem : grp.headD default ∈ grp := by
    cases grp with
    | nil => exact absurd rfl hGrpNe
    | cons a _ => exact List.mem_cons_self
  have hAppCl : constsResolveFP fe₁ (Expr.mkAppN (.const (grp.headD default).1 us) ds) = true :=
    constsResolveFP_mkAppN (by rw [constsResolveFP_const]; exact (hGrp _ hHdMem).1) hDs
  obtain ⟨ty, s₁, hty, hRun1⟩ := cm_bind_ok hRun
  obtain ⟨hiEq, hiCl⟩ := blockOpsC_inferType_ext hKnot env₁ env₂ hAppCl hs
  have hs₁ := (hiCl ty s₁ hty).2
  rw [cm_bind_eq (hiEq.symm.trans hty)]
  obtain ⟨ctors, s₂, hctors, hRun2⟩ := cm_bind_ok hRun1
  obtain ⟨hctors₂, rfl, hCtorsCl⟩ := nestGroupCtors_ext hExt hCtx hctors
  rw [cm_bind_eq hctors₂]
  have hProg' : ProgClosed fe₁
      ((grp.mapIdx fun _ p => ({ key := ⟨p.1, us, ds⟩, base := hi } : NestHole md)).reverse ++ prog) := by
    intro h hh
    rcases List.mem_append.mp hh with h1 | h2
    · have h1' := List.mem_reverse.mp h1
      obtain ⟨i, hi', hEq⟩ := List.mem_iff_getElem.mp h1'
      rw [List.length_mapIdx] at hi'
      rw [List.getElem_mapIdx] at hEq
      subst hEq
      exact ⟨(hGrp _ (List.getElem_mem hi')).1, hDs⟩
    · exact hProg h h2
  have hHoles' : ∀ h ∈ grp.mapIdx (fun i p => Expr.fvar (hi + i) p.2),
      constsResolveFP fe₁ h = true := by
    intro h hh
    obtain ⟨i, hi', hEq⟩ := List.mem_iff_getElem.mp hh
    rw [List.length_mapIdx] at hi'
    rw [List.getElem_mapIdx] at hEq
    subst hEq
    exact (hGrp _ (List.getElem_mem hi')).2
  obtain ⟨⟨os, st₁⟩, s₃, hnc, hRun3⟩ := cm_bind_ok hRun2
  obtain ⟨hnc₂, _, hTbl₁, hs₃⟩ := nestCtors_ext hKnot env₁ env₂ hMem hParams
    (fun _ _ => hRec) hProg' hDs hHoles' hCtorsCl hTbl hs₁ hnc
  rw [cm_bind_eq hnc₂]
  dsimp only at hRun3 ⊢
  obtain ⟨rfl, rfl⟩ := cm_pure_ok hRun3
  exact ⟨rfl, hTbl₁, hs₃⟩

private theorem nestContNew_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (hExt : ClosedExt fe₁ fe₂) (hKnot : KnotExtAt mode fe₁ fe₂ checkFuel)
    (env₁ env₂ : Env md) {ctx₁ : NestCtx md} (hCtx : ctx₁.find? = fe₁.find?)
    (hMem : ∀ n ∈ ctx₁.names, (fe₁.find? n).isSome = true)
    (hParams : ∀ x ∈ ctx₁.params, constsResolveFP fe₁ x = true)
    {rec₁ rec₂ : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      CheckCM md (NestFieldKind × Expr md × NestState md)}
    (hRec : ∀ prog dep kb e st s k nd st' s',
      ProgClosed fe₁ prog → constsResolveFP fe₁ e = true → TblClosed fe₁ st → StateClosed fe₁ s →
      rec₁ prog dep kb e st s = .ok ((k, nd, st'), s') →
      rec₂ prog dep kb e st s = .ok ((k, nd, st'), s') ∧
        constsResolveFP fe₁ nd = true ∧ TblClosed fe₁ st' ∧ StateClosed fe₁ s')
    {prog : List (NestHole md)} {kb nPc : Nat} {n : Key md} {us : List Level}
    {ds : List (Expr md)} {cty : Expr md}
    {st st' : NestState md} {s s' : CState md} {k : NestFieldKind}
    (hProg : ProgClosed fe₁ prog)
    (hFindN : (fe₁.find? n).isSome = true)
    (hDs : ∀ d ∈ ds, constsResolveFP fe₁ d = true)
    (hCty : constsResolveFP fe₁ cty = true)
    (hTbl : TblClosed fe₁ st) (hs : StateClosed fe₁ s)
    (hRun : nestContNew ctx₁ (blockOpsC mode fe₁) env₁ rec₁ prog kb n us ds nPc cty st s =
      .ok ((k, st'), s')) :
    nestContNew { ctx₁ with find? := fe₂.find? } (blockOpsC mode fe₂) env₂ rec₂ prog kb n us ds
      nPc cty st s = .ok ((k, st'), s') ∧
    TblClosed fe₁ st' ∧
    StateClosed fe₁ s' := by
  unfold nestContNew at hRun ⊢
  rw [nestFrameMates_eq hExt hCtx hFindN, nestWalkStack_withFind, nestCtx_hiAt_withFind]
  have hWp : ProgClosed fe₁ (nestWalkStack ctx₁ prog ds) := by
    unfold nestWalkStack
    split
    · intro _ h; exact nomatch h
    · exact hProg
  obtain ⟨grp, s₁, hgrp, hRun1⟩ := cm_bind_ok hRun
  have hInitGrp : ∀ p ∈ [(n, cty)], (fe₁.find? p.1).isSome = true ∧ constsResolveFP fe₁ p.2 = true := by
    intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact ⟨hFindN, hCty⟩
  obtain ⟨hgrp₂, hs₁Eq, hGrpNe, hGrpCl⟩ :=
    nestGrowGroup_ext hExt hCtx hDs (by simp) hInitGrp hgrp
  rw [hs₁Eq] at hgrp₂ hRun1
  rw [cm_bind_eq hgrp₂]
  obtain ⟨st₁, s₂, hfr, hRun2⟩ := cm_bind_ok hRun1
  have hTblAct : TblClosed fe₁
      { st with active := grp.map (fun p => ({ cname := p.1, lvls := us, ds := ds } : NestKey md)) ++ st.active } :=
    hTbl
  obtain ⟨hfr₂, hTbl₁, hs₂⟩ := nestFrame_ext hExt hKnot env₁ env₂ hCtx hMem hParams hRec
    hWp hDs hGrpNe hGrpCl hTblAct hs hfr
  rw [cm_bind_eq hfr₂]
  obtain ⟨hEq, rfl⟩ := cm_pure_ok hRun2
  obtain ⟨rfl, rfl⟩ := hEq
  rw [nestCtx_hiAt_withFind]
  exact ⟨rfl, hTbl₁, hs₂⟩

private theorem nestContKey_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (hExt : ClosedExt fe₁ fe₂) (hKnot : KnotExtAt mode fe₁ fe₂ checkFuel)
    (env₁ env₂ : Env md) {ctx₁ : NestCtx md} (hCtx : ctx₁.find? = fe₁.find?)
    (hMem : ∀ n ∈ ctx₁.names, (fe₁.find? n).isSome = true)
    (hParams : ∀ x ∈ ctx₁.params, constsResolveFP fe₁ x = true)
    {rec₁ rec₂ : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      CheckCM md (NestFieldKind × Expr md × NestState md)}
    (hRec : ∀ prog dep kb e st s k nd st' s',
      ProgClosed fe₁ prog → constsResolveFP fe₁ e = true → TblClosed fe₁ st → StateClosed fe₁ s →
      rec₁ prog dep kb e st s = .ok ((k, nd, st'), s') →
      rec₂ prog dep kb e st s = .ok ((k, nd, st'), s') ∧
        constsResolveFP fe₁ nd = true ∧ TblClosed fe₁ st' ∧ StateClosed fe₁ s')
    {prog : List (NestHole md)} {kb nPc : Nat} {n : Key md} {us : List Level}
    {ds : List (Expr md)} {cty : Expr md}
    {st st' : NestState md} {s s' : CState md} {k : NestFieldKind}
    (hProg : ProgClosed fe₁ prog)
    (hFindN : (fe₁.find? n).isSome = true)
    (hDs : ∀ d ∈ ds, constsResolveFP fe₁ d = true)
    (hCty : constsResolveFP fe₁ cty = true)
    (hTbl : TblClosed fe₁ st) (hs : StateClosed fe₁ s)
    (hRun : nestContKey ctx₁ (blockOpsC mode fe₁) env₁ rec₁ prog kb n us ds nPc cty st s =
      .ok ((k, st'), s')) :
    nestContKey { ctx₁ with find? := fe₂.find? } (blockOpsC mode fe₂) env₂ rec₂ prog kb n us ds
      nPc cty st s = .ok ((k, st'), s') ∧
    TblClosed fe₁ st' ∧
    StateClosed fe₁ s' := by
  unfold nestContKey at hRun ⊢
  rw [nestCtx_hiAt_withFind]
  split at hRun
  · exact False.elim (cm_throw_ne_ok hRun)
  · rename_i hAct
    rw [if_neg hAct]
    split at hRun
    · rename_i hHit
      rw [if_pos hHit]
      obtain ⟨hEq, rfl⟩ := cm_pure_ok hRun
      obtain ⟨rfl, rfl⟩ := hEq
      exact ⟨rfl, hTbl, hs⟩
    · rename_i hHit
      rw [if_neg hHit]
      exact nestContNew_ext hExt hKnot env₁ env₂ hCtx hMem hParams hRec
        hProg hFindN hDs hCty hTbl hs hRun

private theorem nestCont_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (hExt : ClosedExt fe₁ fe₂) (hKnot : KnotExtAt mode fe₁ fe₂ checkFuel)
    (env₁ env₂ : Env md) {ctx₁ : NestCtx md} (hCtx : ctx₁.find? = fe₁.find?)
    (hMem : ∀ n ∈ ctx₁.names, (fe₁.find? n).isSome = true)
    (hParams : ∀ x ∈ ctx₁.params, constsResolveFP fe₁ x = true)
    {rec₁ rec₂ : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      CheckCM md (NestFieldKind × Expr md × NestState md)}
    (hRec : ∀ prog dep kb e st s k nd st' s',
      ProgClosed fe₁ prog → constsResolveFP fe₁ e = true → TblClosed fe₁ st → StateClosed fe₁ s →
      rec₁ prog dep kb e st s = .ok ((k, nd, st'), s') →
      rec₂ prog dep kb e st s = .ok ((k, nd, st'), s') ∧
        constsResolveFP fe₁ nd = true ∧ TblClosed fe₁ st' ∧ StateClosed fe₁ s')
    {prog : List (NestHole md)} {kb : Nat} {n : Key md} {us : List Level}
    {args : List (Expr md)} {st st' : NestState md} {s s' : CState md} {k : NestFieldKind}
    (hProg : ProgClosed fe₁ prog)
    (hArgs : ∀ a ∈ args, constsResolveFP fe₁ a = true)
    (hTbl : TblClosed fe₁ st) (hs : StateClosed fe₁ s)
    (hRun : nestCont ctx₁ (blockOpsC mode fe₁) env₁ rec₁ prog kb n us args st s =
      .ok ((k, st'), s')) :
    nestCont { ctx₁ with find? := fe₂.find? } (blockOpsC mode fe₂) env₂ rec₂ prog kb n us args
      st s = .ok ((k, st'), s') ∧
    TblClosed fe₁ st' ∧
    StateClosed fe₁ s' := by
  unfold nestCont at hRun ⊢
  rw [nestCtx_hiAt_withFind]
  dsimp only
  obtain ⟨q, s₁, hqRun, hRun1⟩ := cm_bind_ok hRun
  obtain ⟨hq, rfl⟩ := cm_unwrapOr_ok hqRun
  rcases q with ⟨nPc, ctors⟩
  obtain ⟨hq₂, hFindN, _⟩ := nestContainer_ext hExt hCtx hq
  rw [cm_bind_eq (by rw [hq₂]; exact cm_unwrapOr_some _ _ _)]
  obtain ⟨h1, hRun2⟩ := cm_if_throw_ok hRun1
  rw [if_neg h1]
  obtain ⟨h2, hRun3⟩ := cm_if_throw_ok hRun2
  rw [if_neg h2]
  obtain ⟨h3, hRun4⟩ := cm_unless_throw_ok hRun3
  rw [if_pos h3]
  dsimp only
  have hDs : ∀ d ∈ args.take nPc, constsResolveFP fe₁ d = true :=
    fun d hd => hArgs d (List.mem_of_mem_take hd)
  obtain ⟨ni, s₂, hni, hRun5⟩ := cm_bind_ok hRun4
  rcases ni with ⟨nIdx, cty⟩
  obtain ⟨hni₂, rfl, _, hCty⟩ := nestInstType_ext hExt hCtx hDs hni
  rw [cm_bind_eq hni₂]
  obtain ⟨h4, hRun6⟩ := cm_unless_throw_ok hRun5
  rw [if_pos h4]
  exact nestContKey_ext hExt hKnot env₁ env₂ hCtx hMem hParams hRec
    hProg hFindN hDs hCty hTbl hs hRun6

/-- `nestPos` transports `.ok` across closed extensions, preserving
`constsResolveFP` on the carried normal form, `ctorNfs` closure, and `StateClosed`. -/
theorem nestPos_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (hExt : ClosedExt fe₁ fe₂) (hKnot : KnotExtAt mode fe₁ fe₂ checkFuel)
    (env₁ env₂ : Env md) {ctx₁ : NestCtx md} (hCtx : ctx₁.find? = fe₁.find?)
    (hMem : ∀ n ∈ ctx₁.names, (fe₁.find? n).isSome = true)
    (hParams : ∀ x ∈ ctx₁.params, constsResolveFP fe₁ x = true) :
    ∀ (fuel : Nat) (prog : List (NestHole md)) (dep kb : Nat) (e : Expr md)
      (st : NestState md) (s s' : CState md) (k : NestFieldKind) (nd : Expr md)
      (st' : NestState md),
      (∀ h ∈ prog, (fe₁.find? h.key.cname).isSome = true ∧
        ∀ d ∈ h.key.ds, constsResolveFP fe₁ d = true) →
      constsResolveFP fe₁ e = true →
      (∀ nf ∈ st.ctorNfs.toList,
        constsResolveFP fe₁ nf.ty = true ∧ ∀ d ∈ nf.ds, constsResolveFP fe₁ d = true) →
      StateClosed fe₁ s →
      nestPos (blockOpsC mode fe₁) env₁ ctx₁ fuel prog dep kb e st s = .ok ((k, nd, st'), s') →
      nestPos (blockOpsC mode fe₂) env₂ { ctx₁ with find? := fe₂.find? } fuel prog dep kb e st s =
        .ok ((k, nd, st'), s') ∧
      constsResolveFP fe₁ nd = true ∧
      (∀ nf ∈ st'.ctorNfs.toList,
        constsResolveFP fe₁ nf.ty = true ∧ ∀ d ∈ nf.ds, constsResolveFP fe₁ d = true) ∧
      StateClosed fe₁ s'
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hRun => by
    unfold nestPos at hRun
    exact False.elim (cm_throw_ne_ok hRun)
  | fuel + 1, prog, dep, kb, e, st, s, s', k, nd, st', hProg, he, hTbl, hs, hRun => by
    unfold nestPos at hRun ⊢
    rw [nestCtx_hiAt_withFind]
    dsimp only
    obtain ⟨w, s₁, hw, hRun1⟩ := cm_bind_ok hRun
    obtain ⟨hwEq, hwCl⟩ := blockOpsC_whnf_ext hKnot env₁ env₂ he hs
    obtain ⟨hwR, hs₁⟩ := hwCl w s₁ hw
    rw [cm_bind_eq (hwEq.symm.trans hw)]
    by_cases hOcc : (!w.nestOccMemo ctx₁.names ctx₁.nP (ctx₁.hiAt prog.length)) = true
    · rw [if_pos hOcc] at hRun1 ⊢
      obtain ⟨hEq, rfl⟩ := cm_pure_ok hRun1
      obtain ⟨rfl, rfl, rfl⟩ := hEq
      refine ⟨rfl, ?_, hTbl, hs₁⟩
      split
      · exact hwR
      · exact he
    · rw [if_neg hOcc] at hRun1 ⊢
      have hNonPi :
          (match w.getAppFn with
            | .fvar i _ =>
              match nestHoleAt ctx₁ prog i with
              | some h =>
                if w.getAppArgs.all (fun x => !x.nestOccMemo ctx₁.names ctx₁.nP (ctx₁.hiAt prog.length)) &&
                    w.getAppArgs.length + h.key.ds.length == nestArity ctx₁ h.key.cname then
                  pure (if i < ctx₁.hiAt 0 then
                      (if kb == 0 then NestFieldKind.recursive (i - ctx₁.nP)
                        else NestFieldKind.reflexive (i - ctx₁.nP))
                    else NestFieldKind.inProgress, w, st)
                else throw nestNonValid
              | none => throw nestNonValid
            | .const n us => do
              if ctx₁.names.contains n then throw nestNonValid
              let (k₁, st₁) ← nestCont ctx₁ (blockOpsC mode fe₁) env₁
                (nestPos (blockOpsC mode fe₁) env₁ ctx₁ fuel) prog kb n us w.getAppArgs st
              pure (k₁, w, st₁)
            | _ => throw nestNonValid) s₁ = .ok ((k, nd, st'), s') →
          (match w.getAppFn with
            | .fvar i _ =>
              match nestHoleAt { ctx₁ with find? := fe₂.find? } prog i with
              | some h =>
                if w.getAppArgs.all (fun x => !x.nestOccMemo ctx₁.names ctx₁.nP (ctx₁.hiAt prog.length)) &&
                    w.getAppArgs.length + h.key.ds.length ==
                      nestArity { ctx₁ with find? := fe₂.find? } h.key.cname then
                  pure (if i < ({ ctx₁ with find? := fe₂.find? } : NestCtx md).hiAt 0 then
                      (if kb == 0 then NestFieldKind.recursive (i - ctx₁.nP)
                        else NestFieldKind.reflexive (i - ctx₁.nP))
                    else NestFieldKind.inProgress, w, st)
                else throw nestNonValid
              | none => throw nestNonValid
            | .const n us => do
              if ctx₁.names.contains n then throw nestNonValid
              let (k₁, st₁) ← nestCont { ctx₁ with find? := fe₂.find? } (blockOpsC mode fe₂) env₂
                (nestPos (blockOpsC mode fe₂) env₂ { ctx₁ with find? := fe₂.find? } fuel)
                prog kb n us w.getAppArgs st
              pure (k₁, w, st₁)
            | _ => throw nestNonValid) s₁ = .ok ((k, nd, st'), s') ∧
          constsResolveFP fe₁ nd = true ∧
          (∀ nf ∈ st'.ctorNfs.toList,
            constsResolveFP fe₁ nf.ty = true ∧ ∀ d ∈ nf.ds, constsResolveFP fe₁ d = true) ∧
          StateClosed fe₁ s' := by
        intro hnp
        cases hfn : w.getAppFn with
        | fvar i ty =>
          rw [hfn] at hnp
          dsimp only at hnp ⊢
          rw [nestHoleAt_withFind]
          cases hAt : nestHoleAt ctx₁ prog i with
          | none =>
            rw [hAt] at hnp
            exact False.elim (cm_throw_ne_ok hnp)
          | some h =>
            rw [hAt] at hnp
            have hFindH := nestHoleAt_cname_isSome hMem hProg hAt
            have hAr := nestArity_eq hExt hCtx hFindH
            dsimp only at hnp ⊢
            split at hnp
            · rename_i hCond
              have hCond₂ : (w.getAppArgs.all (fun x => !x.nestOccMemo ctx₁.names ctx₁.nP (ctx₁.hiAt prog.length)) &&
                  (w.getAppArgs.length + h.key.ds.length ==
                    nestArity { ctx₁ with find? := fe₂.find? } h.key.cname)) = true := by
                rw [hAr]; exact hCond
              rw [if_pos hCond₂, nestCtx_hiAt_withFind]
              obtain ⟨hEq, rfl⟩ := cm_pure_ok hnp
              obtain ⟨rfl, rfl, rfl⟩ := hEq
              exact ⟨rfl, hwR, hTbl, hs₁⟩
            · exact False.elim (cm_throw_ne_ok hnp)
        | const n us =>
          rw [hfn] at hnp
          dsimp only at hnp ⊢
          obtain ⟨hNotMem, hnp1⟩ := cm_if_throw_ok hnp
          rw [if_neg hNotMem]
          obtain ⟨⟨k₁, st₁⟩, s₂, hcont, hnp2⟩ := cm_bind_ok hnp1
          obtain ⟨hcont₂, hTbl₁, hs₂⟩ := nestCont_ext hExt hKnot env₁ env₂ hCtx hMem hParams
            (fun prog' dep' kb' e' st' s' k' nd' st'' s'' =>
              nestPos_ext hExt hKnot env₁ env₂ hCtx hMem hParams fuel prog' dep' kb' e' st' s' s'' k' nd' st'')
            hProg (constsResolveFP_getAppArgs hwR) hTbl hs₁ hcont
          rw [cm_bind_eq hcont₂]
          dsimp only at hnp2 ⊢
          obtain ⟨hEq, rfl⟩ := cm_pure_ok hnp2
          obtain ⟨rfl, rfl, rfl⟩ := hEq
          exact ⟨rfl, hwR, hTbl₁, hs₂⟩
        | _ =>
          rw [hfn] at hnp
          exact False.elim (cm_throw_ne_ok hnp)
      cases w with
      | forallE a b bm =>
        simp only [constsResolveFP_forallE, Bool.and_eq_true] at hwR
        dsimp only at hRun1 ⊢
        obtain ⟨hNotA, hRun2⟩ := cm_if_throw_ok hRun1
        rw [if_neg hNotA]
        have hInst : constsResolveFP fe₁ (b.instantiate1 (.fvar dep a)) = true :=
          constsResolveFP_instantiate1 (by simp [hwR.1]) 0 hwR.2
        obtain ⟨⟨k₁, nb, st₁⟩, s₂, hrec, hRun3⟩ := cm_bind_ok hRun2
        obtain ⟨hrec₂, hNbR, hTbl₁, hs₂⟩ := nestPos_ext hExt hKnot env₁ env₂ hCtx hMem hParams
          fuel prog (dep + 1) (kb + 1) _ st s₁ s₂ k₁ nb st₁ hProg hInst hTbl hs₁ hrec
        rw [cm_bind_eq hrec₂]
        dsimp only at hRun3 ⊢
        obtain ⟨hEq, rfl⟩ := cm_pure_ok hRun3
        obtain ⟨rfl, rfl, rfl⟩ := hEq
        refine ⟨rfl, ?_, hTbl₁, hs₂⟩
        simp only [constsResolveFP_forallE, Bool.and_eq_true]
        exact ⟨hwR.1, constsResolveFP_abstract1 dep 0 hNbR⟩
      | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
        exact hNonPi hRun1

/-- `nestRoot` transports `.ok` across closed extensions and preserves
`constsResolveFP` on every carried constructor normal form, `ctorNfs` closure, and
`StateClosed`. -/
theorem nestRoot_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (hExt : ClosedExt fe₁ fe₂) (hKnot : KnotExtAt mode fe₁ fe₂ checkFuel)
    (env₁ env₂ : Env md) {ctx₁ : NestCtx md} (hCtx : ctx₁.find? = fe₁.find?)
    (hMem : ∀ n ∈ ctx₁.names, (fe₁.find? n).isSome = true)
    (hParams : ∀ x ∈ ctx₁.params, constsResolveFP fe₁ x = true)
    {holes : List (Expr md)} (hHoles : ∀ h ∈ holes, constsResolveFP fe₁ h = true) :
    ∀ {css : List (List (ConstantVal md × Nat))} {st st' : NestState md}
      {s s' : CState md} {oss : List (List (List NestFieldKind × Expr md))},
      (∀ cs ∈ css, ∀ c ∈ cs, constsResolveFP fe₁ c.1.type = true) →
      (∀ nf ∈ st.ctorNfs.toList,
        constsResolveFP fe₁ nf.ty = true ∧ ∀ d ∈ nf.ds, constsResolveFP fe₁ d = true) →
      StateClosed fe₁ s →
      nestRoot (blockOpsC mode fe₁) env₁ ctx₁ holes css st s = .ok ((oss, st'), s') →
      nestRoot (blockOpsC mode fe₂) env₂ { ctx₁ with find? := fe₂.find? } holes css st s =
        .ok ((oss, st'), s') ∧
      (∀ os ∈ oss, ∀ o ∈ os, constsResolveFP fe₁ o.2 = true) ∧
      (∀ nf ∈ st'.ctorNfs.toList,
        constsResolveFP fe₁ nf.ty = true ∧ ∀ d ∈ nf.ds, constsResolveFP fe₁ d = true) ∧
      StateClosed fe₁ s'
  | [], st, st', s, s', oss, _, hTbl, hs, hRun => by
    unfold nestRoot at hRun ⊢
    obtain ⟨hEq, rfl⟩ := cm_pure_ok hRun
    obtain ⟨rfl, rfl⟩ := hEq
    exact ⟨rfl, (fun _ h _ _ => nomatch h), hTbl, hs⟩
  | cs :: css, st, st', s, s', oss, hCss, hTbl, hs, hRun => by
    unfold nestRoot at hRun ⊢
    rw [nestCtx_hiAt_withFind]
    dsimp only
    obtain ⟨⟨o, st₁⟩, s₁, h1, hRun1⟩ := cm_bind_ok hRun
    obtain ⟨h1₂, hO, hTbl₁, hs₁⟩ := nestCtors_ext hKnot env₁ env₂ hMem hParams
      (fun crest _ prog dep kb e st₀ s₀ k nd st₀' s₀' =>
        nestPos_ext hExt hKnot env₁ env₂ hCtx hMem hParams (whnfWalkFuel crest)
          prog dep kb e st₀ s₀ s₀' k nd st₀')
      (show ProgClosed fe₁ [] from fun _ h => nomatch h) hParams hHoles (hCss cs List.mem_cons_self) hTbl hs h1
    rw [cm_bind_eq h1₂]
    dsimp only at hRun1 ⊢
    obtain ⟨⟨os', st₂⟩, s₂, h2, hRun2⟩ := cm_bind_ok hRun1
    obtain ⟨h2₂, hOs', hTbl₂, hs₂⟩ := nestRoot_ext hExt hKnot env₁ env₂ hCtx hMem hParams hHoles
      (fun xs hxs => hCss xs (List.mem_cons_of_mem _ hxs)) hTbl₁ hs₁ h2
    rw [cm_bind_eq h2₂]
    dsimp only at hRun2 ⊢
    obtain ⟨hEq, rfl⟩ := cm_pure_ok hRun2
    obtain ⟨rfl, rfl⟩ := hEq
    refine ⟨rfl, fun xs hxs => ?_, hTbl₂, hs₂⟩
    rcases List.mem_cons.mp hxs with rfl | hxs'
    · exact hO
    · exact hOs' xs hxs'

/-- `checkAbsCtorSorts` agrees on closed extensions and preserves `StateClosed`. -/
theorem checkAbsCtorSorts_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (hKnot : KnotExtAt mode fe₁ fe₂ checkFuel) (env₁ env₂ : Env md)
    {ctx₁ : NestCtx md} {f₂ : Key md → Option (ConstantInfo md)} :
    ∀ (cs : List (ConstantVal md × Nat)) (os : List (List NestFieldKind × Expr md))
      (s : CState md),
      (∀ o ∈ os, constsResolveFP fe₁ o.2 = true) →
      StateClosed fe₁ s →
      checkAbsCtorSorts (blockOpsC mode fe₁) env₁ ctx₁ cs os s =
        checkAbsCtorSorts (blockOpsC mode fe₂) env₂ { ctx₁ with find? := f₂ } cs os s ∧
      (∀ u s', checkAbsCtorSorts (blockOpsC mode fe₁) env₁ ctx₁ cs os s = .ok (u, s') →
        StateClosed fe₁ s')
  | c :: cs, o :: os, s, hOs, hs => by
    unfold checkAbsCtorSorts
    simp only [nestCtx_hiAt_withFind]
    by_cases hLps : o.2.allLevelParamsDefined ctx₁.lps = true
    · rw [if_pos hLps, if_pos hLps]
      cases hxq : openPisAtFvars c.2 o.2 (ctx₁.hiAt 0) with
      | none =>
        simp only [unwrapOr]
        exact ⟨cm_throw_bind_eq _ _ _ _, fun _ _ h => False.elim (cm_throw_bind_ne_ok h)⟩
      | some xq =>
        simp only [unwrapOr, cm_pure_bind]
        obtain ⟨hxqFvs, _⟩ := cr_openPisAtFvars (hOs o List.mem_cons_self) hxq
        obtain ⟨hsEq, hsCl⟩ := checkStructFieldSortsI_ext hKnot env₁ env₂ hxqFvs c.2 s hs
        constructor
        · refine cm_bind_congr hsEq fun r s₁ hr => ?_
          have hs₁ := hsCl r s₁ hr
          exact (checkAbsCtorSorts_ext hKnot env₁ env₂ (f₂ := f₂) cs os s₁
            (fun x hx => hOs x (List.mem_cons_of_mem _ hx)) hs₁).1
        · intro u s' hok
          obtain ⟨r, s₁, hr, hok⟩ := cm_bind_ok hok
          have hs₁ := hsCl r s₁ hr
          exact (checkAbsCtorSorts_ext hKnot env₁ env₂ (f₂ := f₂) cs os s₁
            (fun x hx => hOs x (List.mem_cons_of_mem _ hx)) hs₁).2 u s' hok
    · rw [if_neg hLps, if_neg hLps]
      exact ⟨cm_throw_bind_eq _ _ _ _, fun _ _ h => False.elim (cm_throw_bind_ne_ok h)⟩
  | [], _, s, _, hs => ⟨rfl, fun _ _ h => (cm_pure_ok h).2 ▸ hs⟩
  | _ :: _, [], s, _, hs => ⟨rfl, fun _ _ h => (cm_pure_ok h).2 ▸ hs⟩

/-- `checkAbsCtorSortsAll` agrees on closed extensions and preserves `StateClosed`. -/
theorem checkAbsCtorSortsAll_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (hKnot : KnotExtAt mode fe₁ fe₂ checkFuel) (env₁ env₂ : Env md)
    {ctx₁ : NestCtx md} {f₂ : Key md → Option (ConstantInfo md)} :
    ∀ (css : List (List (ConstantVal md × Nat)))
      (oss : List (List (List NestFieldKind × Expr md))) (s : CState md),
      (∀ os ∈ oss, ∀ o ∈ os, constsResolveFP fe₁ o.2 = true) →
      StateClosed fe₁ s →
      checkAbsCtorSortsAll (blockOpsC mode fe₁) env₁ ctx₁ css oss s =
        checkAbsCtorSortsAll (blockOpsC mode fe₂) env₂ { ctx₁ with find? := f₂ } css oss s ∧
      (∀ u s', checkAbsCtorSortsAll (blockOpsC mode fe₁) env₁ ctx₁ css oss s = .ok (u, s') →
        StateClosed fe₁ s')
  | cs :: css, os :: oss, s, hOss, hs => by
    unfold checkAbsCtorSortsAll
    obtain ⟨h1Eq, h1Cl⟩ := checkAbsCtorSorts_ext hKnot env₁ env₂ (f₂ := f₂)
      cs os s (hOss os List.mem_cons_self) hs
    constructor
    · refine cm_bind_congr h1Eq fun _ s₁ h1 => ?_
      have hs₁ := h1Cl () s₁ h1
      exact (checkAbsCtorSortsAll_ext hKnot env₁ env₂ (f₂ := f₂) css oss s₁
        (fun x hx => hOss x (List.mem_cons_of_mem _ hx)) hs₁).1
    · intro u s' hok
      obtain ⟨_, s₁, h1, hok⟩ := cm_bind_ok hok
      have hs₁ := h1Cl () s₁ h1
      exact (checkAbsCtorSortsAll_ext hKnot env₁ env₂ (f₂ := f₂) css oss s₁
        (fun x hx => hOss x (List.mem_cons_of_mem _ hx)) hs₁).2 u s' hok
  | [], _, s, _, hs => ⟨rfl, fun _ _ h => (cm_pure_ok h).2 ▸ hs⟩
  | _ :: _, [], s, _, hs => ⟨rfl, fun _ _ h => (cm_pure_ok h).2 ▸ hs⟩

/-- `checkBlockPositivity` transports `.ok` across closed extensions and yields
`constsResolveFP`-closure on `pos.ctorNfs` together with `StateClosed`. -/
theorem checkBlockPositivity_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (hExt : ClosedExt fe₁ fe₂) (hKnot : KnotExtAt mode fe₁ fe₂ checkFuel)
    (env₁ env₂ : Env md) {p : BlockParts md}
    {cvTas : List (ConstantVal md)} {ctorsAs : List (List (ConstantVal md × Nat))}
    {s s' : CState md} {kinds : List (List (List NestFieldKind))}
    {nfs : List (List (Expr md))} {pos : NestState md}
    (hCvTas : ∀ cv ∈ cvTas, constsResolveFP fe₁ cv.type = true)
    (hCtorsAs : ∀ cs ∈ ctorsAs, ∀ c ∈ cs, constsResolveFP fe₁ c.1.type = true)
    (hs : StateClosed fe₁ s)
    (hRun : checkBlockPositivity (blockOpsC mode fe₁) env₁ fe₁.find? p cvTas ctorsAs s =
      .ok ((kinds, nfs, pos), s')) :
    checkBlockPositivity (blockOpsC mode fe₂) env₂ fe₂.find? p cvTas ctorsAs s =
      .ok ((kinds, nfs, pos), s') ∧
    (∀ e ∈ pos.ctorNfs.toList,
      constsResolveFP fe₁ e.ty = true ∧ ∀ d ∈ e.ds, constsResolveFP fe₁ d = true) ∧
    StateClosed fe₁ s' := by
  unfold checkBlockPositivity at hRun ⊢
  obtain ⟨⟨ctx₁, holes⟩, s₁, hctx, hRun1⟩ := cm_bind_ok hRun
  obtain ⟨hctx₂, hs₁Eq, hFind, hNames, _, _, hMem, hParams, hHoles⟩ :=
    blockNestCtx_ext hExt hCvTas hctx
  rw [hs₁Eq] at hctx₂ hRun1
  rw [cm_bind_eq hctx₂]
  dsimp only at hRun1 ⊢
  obtain ⟨_, s₂, hu1, hRun2⟩ := cm_bind_ok hRun1
  have hs₂ : s₂ = s := nestUniform_ok_state hu1
  rw [hs₂] at hu1 hRun2
  rw [nestUniform_withFind, cm_bind_eq hu1]
  obtain ⟨_, s₃, hu2, hRun3⟩ := cm_bind_ok hRun2
  have hs₃ : s₃ = s := nestUniform_ok_state hu2
  rw [hs₃] at hu2 hRun3
  rw [nestUniform_withFind, cm_bind_eq hu2]
  obtain ⟨⟨outs, st₁⟩, s₄, hroot, hRun4⟩ := cm_bind_ok hRun3
  have hMemCtx : ∀ n ∈ ctx₁.names, (fe₁.find? n).isSome = true := by
    rw [hNames]; exact hMem
  have hTbl₀ : TblClosed fe₁ ({} : NestState md) := fun _ h => by simp at h
  obtain ⟨hroot₂, hOutsCl, hTbl₁, hs₄⟩ := nestRoot_ext hExt hKnot env₁ env₂
    hFind hMemCtx hParams hHoles hCtorsAs hTbl₀ hs hroot
  rw [cm_bind_eq hroot₂]
  dsimp only at hRun4 ⊢
  obtain ⟨_, s₅, habs, hRun5⟩ := cm_bind_ok hRun4
  obtain ⟨habsEq, habsCl⟩ := checkAbsCtorSortsAll_ext hKnot env₁ env₂ (f₂ := fe₂.find?)
    ctorsAs outs s₄ hOutsCl hs₄
  have hs₅ := habsCl () s₅ habs
  rw [cm_bind_eq (habsEq.symm.trans habs)]
  obtain ⟨hEqOut, rfl⟩ := cm_pure_ok hRun5
  obtain ⟨rfl, rfl, rfl⟩ := hEqOut
  exact ⟨rfl, hTbl₁, hs₅⟩

/-- `nestSeeds` transports `.ok` across closed extensions and preserves
`constsResolveFP`-closure on `st.ctorNfs` and `StateClosed`. -/
theorem nestSeeds_ext {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (hExt : ClosedExt fe₁ fe₂) (hKnot : KnotExtAt mode fe₁ fe₂ checkFuel)
    (env₁ env₂ : Env md) {ctx₁ : NestCtx md} (hCtx : ctx₁.find? = fe₁.find?)
    (hMem : ∀ n ∈ ctx₁.names, (fe₁.find? n).isSome = true)
    (hParams : ∀ x ∈ ctx₁.params, constsResolveFP fe₁ x = true) :
    ∀ {ks : List (NestKey md × Nat)} {st st' : NestState md} {s s' : CState md},
      (∀ k ∈ ks, ∀ d ∈ k.1.ds, constsResolveFP fe₁ d = true) →
      (∀ e ∈ st.ctorNfs.toList,
        constsResolveFP fe₁ e.ty = true ∧ ∀ d ∈ e.ds, constsResolveFP fe₁ d = true) →
      StateClosed fe₁ s →
      nestSeeds (blockOpsC mode fe₁) env₁ ctx₁ ks st s = .ok (st', s') →
      nestSeeds (blockOpsC mode fe₂) env₂ { ctx₁ with find? := fe₂.find? } ks st s =
        .ok (st', s') ∧
      (∀ e ∈ st'.ctorNfs.toList,
        constsResolveFP fe₁ e.ty = true ∧ ∀ d ∈ e.ds, constsResolveFP fe₁ d = true) ∧
      StateClosed fe₁ s'
  | [], st, st', s, s', _, hTbl, hs, hRun => by
    unfold nestSeeds at hRun ⊢
    obtain ⟨rfl, rfl⟩ := cm_pure_ok hRun
    exact ⟨rfl, hTbl, hs⟩
  | (key, nPc) :: ks, st, st', s, s', hKs, hTbl, hs, hRun => by
    unfold nestSeeds at hRun ⊢
    rw [nestCtx_hiAt_withFind]
    dsimp only
    obtain ⟨hOk, hRun1⟩ := cm_unless_throw_ok hRun
    rw [if_pos hOk]
    have hDs : ∀ d ∈ key.ds, constsResolveFP fe₁ d = true := hKs (key, nPc) List.mem_cons_self
    obtain ⟨⟨nIdx, cty⟩, s₁, hinst, hRun2⟩ := cm_bind_ok hRun1
    obtain ⟨hinst₂, rfl, hFind, hCty⟩ := nestInstType_ext hExt hCtx hDs hinst
    rw [cm_bind_eq hinst₂]
    dsimp only at hRun2 ⊢
    obtain ⟨⟨k, st₁⟩, s₂, hck, hRun3⟩ := cm_bind_ok hRun2
    let F := key.ds.foldl (fun a d => max a (whnfWalkFuel d)) fuelSlack
    obtain ⟨hck₂, hTbl₁, hs₂⟩ := nestContKey_ext hExt hKnot env₁ env₂ hCtx hMem hParams
      (fun prog dep kb e st₀ s₀ k' nd st₀' s₀' =>
        nestPos_ext hExt hKnot env₁ env₂ hCtx hMem hParams F prog dep kb e st₀ s₀ s₀' k' nd st₀')
      (show ProgClosed fe₁ [] from fun _ h => nomatch h) hFind hDs hCty hTbl hs hck
    rw [cm_bind_eq hck₂]
    dsimp only at hRun3 ⊢
    exact nestSeeds_ext hExt hKnot env₁ env₂ hCtx hMem hParams
      (fun x hx => hKs x (List.mem_cons_of_mem _ hx)) hTbl₁ hs₂ hRun3

end PositivityAndSeeds

/-! ## Pass assembly: `BlockPassClosed`, `checkBlockPassPostInds_ext`, `checkBlockPassS_ext` -/

section PassAssembly

/-- Closure invariants guaranteed on the `BlockPass` returned by
`checkBlockPassS`, consumed by the recursor-generation and installation tail
(`BlockExt/RecTail.lean`). -/
structure BlockPassClosed (q : BlockPass md (FEnv md)) : Prop where
  members : ∀ n ∈ q.p.memberNames, (q.env₁.find? n).isSome = true
  cvTas : ∀ cvTa ∈ q.cvTas, constsResolveFP q.env₁ cvTa.type = true
  ctorsAs : ∀ cs ∈ q.ctorsAs, ∀ c ∈ cs, constsResolveFP q.env₁ c.1.type = true
  ctorsNames : ∀ cs ∈ q.ctorsAs, ∀ c ∈ cs, c.1.name ∈ q.p.allCtors.map (·.1.name)
  params : ∀ x ∈ q.params, constsResolveFP q.env₁ x = true
  cls : ∀ M ∈ q.cls,
    (q.env₁.find? M.ind).isSome = true ∧
    (∀ x ∈ M.pfvs, constsResolveFP q.env₁ x = true) ∧
    (∀ d ∈ M.ds, constsResolveFP q.env₁ d = true) ∧
    (∀ c ∈ M.ctors, constsResolveFP q.env₁ c.1.type = true) ∧
    (∀ c ∈ M.ctors, (q.env₁.find? c.1.name).isSome = true ∨ ∃ cs ∈ q.ctorsAs, c ∈ cs)
  auxList : ∀ a ∈ q.auxList, ∀ d ∈ a.ds, constsResolveFP q.env₁ d = true
  tbl : ∀ e ∈ q.tbl.toList,
    constsResolveFP q.env₁ e.ty = true ∧ ∀ d ∈ e.ds, constsResolveFP q.env₁ d = true

private theorem stateClosed_flushed_any (fe : FEnv md) (s : CState md) :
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

private theorem flushC_ok {s s' : CState md} {u : Unit}
    (h : (flushC : CheckCM md Unit) s = .ok (u, s')) :
    s' = s.flushed := by
  simp only [flushC, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact h.2.symm

private theorem mem_allCtors_of_mem_members {p : BlockShape md} {ms : MemberShape md}
    {c : ConstantVal md × Nat} (hms : ms ∈ p.members) (hc : c ∈ ms.ctors) :
    c ∈ p.allCtors := by
  unfold BlockShape.allCtors
  exact List.mem_flatten.mpr ⟨ms.ctors, List.mem_map.mpr ⟨ms, hms, rfl⟩, hc⟩

private theorem classSeeds_withFind (ctx : NestCtx md)
    (f : Key md → Option (ConstantInfo md)) (holes : List (Expr md))
    (Ms : List (TargetMajor md)) :
    classSeeds { ctx with find? := f } holes Ms = classSeeds ctx holes Ms := rfl

/-- Post-formers body of `checkBlockPassS` (constructors, nest context,
classes, positivity, and outside seeds) transports `.ok` across closed
extensions, establishing `BlockPassClosed` and preserving `StateClosed`. -/
theorem checkBlockPassPostInds_ext {mode : CheckMode} {fe₀₁ fe₀₂ fe₁₁ fe₁₂ : FEnv md}
    (hExt₀ : ClosedExt fe₀₁ fe₀₂) (hExt₁ : ClosedExt fe₁₁ fe₁₂)
    (hKnot₁ : KnotExtAt mode fe₁₁ fe₁₂ checkFuel)
    (hName₁ : ∀ k ci, fe₁₁.find? k = some ci → ci.name = k)
    {pC : BlockParts md} {cvTas : List (ConstantVal md)}
    {s s' : CState md} {q₁ : BlockPass md (FEnv md)}
    (hCvTas : ∀ cv ∈ cvTas, constsResolveFP fe₁₁ cv.type = true)
    (hCtorsFresh : ∀ c ∈ pC.allCtors, fe₁₂.find? c.1.name = none)
    (hCtorsRes : ∀ c ∈ pC.allCtors, constsResolveFP fe₁₁ c.1.type = true)
    (hMotRes : ∀ k ∈ q₁.rd.classes, ∀ d ∈ (classKeyCanon q₁.params k).ds,
      constsResolveFP fe₁₁ d = true)
    (hs : StateClosed fe₁₁ s)
    (hRun : (do
      let ops₁ := blockOpsC mode fe₁₁
      let (ctorsAs, sortsss, singleCtorSub) ← checkBlockCtorsF ops₁ structWalkersC fe₀₁ fe₁₁
        pC.toBlockShape (pC.members.zip cvTas)
      let (ctx, holes) ← blockNestCtx pC.toBlockShape cvTas fe₁₁.find?
      let (rd, Ms, auxList) ← checkBlockClasses ops₁ fe₁₁ fe₁₁.env pC.toBlockShape ctx.params ctorsAs
      let (kinds, nfs, pos) ← checkBlockPositivity ops₁ fe₁₁.env fe₁₁.find? pC cvTas ctorsAs
      let st ← nestSeeds ops₁ fe₁₁.env ctx (classSeeds ctx holes Ms) pos
      pure (⟨fe₁₁, cvTas, pC, ctorsAs, sortsss, singleCtorSub, kinds, nfs, ctx.params,
        rd, Ms, auxList, st.ctorNfs⟩ : BlockPass md (FEnv md))) s = .ok (q₁, s')) :
    (do
      let ops₁ := blockOpsC mode fe₁₂
      let (ctorsAs, sortsss, singleCtorSub) ← checkBlockCtorsF ops₁ structWalkersC fe₀₂ fe₁₂
        pC.toBlockShape (pC.members.zip cvTas)
      let (ctx, holes) ← blockNestCtx pC.toBlockShape cvTas fe₁₂.find?
      let (rd, Ms, auxList) ← checkBlockClasses ops₁ fe₁₂ fe₁₂.env pC.toBlockShape ctx.params ctorsAs
      let (kinds, nfs, pos) ← checkBlockPositivity ops₁ fe₁₂.env fe₁₂.find? pC cvTas ctorsAs
      let st ← nestSeeds ops₁ fe₁₂.env ctx (classSeeds ctx holes Ms) pos
      pure (⟨fe₁₂, cvTas, pC, ctorsAs, sortsss, singleCtorSub, kinds, nfs, ctx.params,
        rd, Ms, auxList, st.ctorNfs⟩ : BlockPass md (FEnv md))) s =
      .ok ({ q₁ with env₁ := fe₁₂ }, s') ∧
    BlockPassClosed q₁ ∧
    StateClosed fe₁₁ s' := by
  obtain ⟨⟨ctorsAs, sortsss, singleCtorSub⟩, s₁, hctors, hRun1⟩ := cm_bind_ok hRun
  dsimp only at hRun1
  obtain ⟨⟨ctx₁, holes⟩, s₂, hctx, hRun2⟩ := cm_bind_ok hRun1
  dsimp only at hRun2
  obtain ⟨⟨rd, Ms, auxList⟩, s₃, hcls, hRun3⟩ := cm_bind_ok hRun2
  dsimp only at hRun3
  obtain ⟨⟨kinds, nfs, pos⟩, s₄, hpos, hRun4⟩ := cm_bind_ok hRun3
  dsimp only at hRun4
  obtain ⟨st, s₅, hseeds, hRun5⟩ := cm_bind_ok hRun4
  obtain ⟨hq₁, rfl⟩ := cm_pure_ok hRun5
  subst hq₁
  have hZipTys : ∀ x ∈ pC.members.zip cvTas, constsResolveFP fe₁₁ x.2.type = true := fun x hx =>
    hCvTas x.2 (List.of_mem_zip hx).2
  have hZipFr : ∀ x ∈ pC.members.zip cvTas, ∀ c ∈ x.1.ctors, fe₁₂.find? c.1.name = none :=
    fun x hx c hc => hCtorsFresh c (mem_allCtors_of_mem_members (List.of_mem_zip hx).1 hc)
  have hZipRes : ∀ x ∈ pC.members.zip cvTas, ∀ c ∈ x.1.ctors, constsResolveFP fe₁₁ c.1.type = true :=
    fun x hx c hc => hCtorsRes c (mem_allCtors_of_mem_members (List.of_mem_zip hx).1 hc)
  obtain ⟨hctors₂, hCtorsAsCl, hCtorsAsNm, hs₁⟩ :=
    checkBlockCtorsF_ext hExt₀ hExt₁ hKnot₁ hZipTys hZipFr hZipRes hs hctors
  obtain ⟨hctx₂, hs₂Eq, hCtxFind, hCtxNames, hCtxLps, hCtxNP, hMem, hParams, hHoles⟩ :=
    blockNestCtx_ext hExt₁ hCvTas hctx
  rw [hs₂Eq] at hctx₂ hcls
  obtain ⟨hcls₂, hMsCl, hAuxCl, hs₃⟩ :=
    checkBlockClasses_ext hExt₁ hKnot₁ hName₁ fe₁₁.env fe₁₂.env hMem hParams hCtorsAsCl
      hCtorsRes hMotRes hs₁ hcls
  obtain ⟨hpos₂, hPosTbl, hs₄⟩ :=
    checkBlockPositivity_ext hExt₁ hKnot₁ fe₁₁.env fe₁₂.env hCvTas hCtorsAsCl hs₃ hpos
  have hMemCtx : ∀ n ∈ ctx₁.names, (fe₁₁.find? n).isSome = true := by
    rw [hCtxNames]; exact hMem
  have hSeedsDs : ∀ k ∈ classSeeds ctx₁ holes Ms, ∀ d ∈ k.1.ds, constsResolveFP fe₁₁ d = true := by
    intro k hk
    unfold classSeeds at hk
    obtain ⟨M, hM, hkEq⟩ := List.mem_filterMap.mp hk
    split at hkEq
    · simp only [Option.some.injEq] at hkEq
      subst hkEq
      exact cr_nestSeedOf hParams hHoles (hMsCl M hM).2.2.1
    · exact nomatch hkEq
  obtain ⟨hseeds₂, hTblCl, hs₅⟩ :=
    nestSeeds_ext hExt₁ hKnot₁ fe₁₁.env fe₁₂.env hCtxFind hMemCtx hParams hSeedsDs hPosTbl hs₄ hseeds
  have hCtorsNames : ∀ cs ∈ ctorsAs, ∀ c ∈ cs, c.1.name ∈ pC.allCtors.map (·.1.name) := by
    intro cs hcs c hc
    obtain ⟨x, hx, c₀, hc₀, hcn⟩ := hCtorsAsNm cs hcs c hc
    exact List.mem_map.mpr
      ⟨c₀, mem_allCtors_of_mem_members (List.of_mem_zip hx).1 hc₀, hcn.symm⟩
  rw [cm_bind_eq hctors₂]
  dsimp only
  rw [cm_bind_eq hctx₂]
  dsimp only
  rw [cm_bind_eq hcls₂]
  dsimp only
  rw [cm_bind_eq hpos₂]
  dsimp only
  rw [classSeeds_withFind, cm_bind_eq hseeds₂]
  refine ⟨rfl, ?_, hs₅⟩
  exact ⟨hMem, hCvTas, hCtorsAsCl, hCtorsNames, hParams, hMsCl, hAuxCl, hTblCl⟩

/-- `checkBlockPassS` transports `.ok` across closed extensions given the
Stage-1 (`checkBlockIndsF` + `newConstsWFC`) extension result, establishing
`BlockPassClosed q₁` and `StateClosed q₁.env₁ s'`. -/
theorem checkBlockPassS_ext {mode : CheckMode} {fe₀₁ fe₀₂ fe₁₂ : FEnv md}
    (hExt₀ : ClosedExt fe₀₁ fe₀₂)
    {p₀ : BlockParts md} {isRec : Bool} {s s' : CState md}
    {q₁ : BlockPass md (FEnv md)}
    (hRun : checkBlockPassS mode fe₀₁ p₀ isRec s = .ok (q₁, s'))
    (hInds : ∀ s₁,
      checkBlockIndsF (blockOpsC mode fe₀₁) fe₀₁ p₀ isRec s =
        .ok ((q₁.env₁, q₁.cvTas, q₁.p.toBlockShape), s₁) →
      newConstsWFC fe₀₁ q₁.env₁ = true →
      checkBlockIndsF (blockOpsC mode fe₀₂) fe₀₂ p₀ isRec s =
        .ok ((fe₁₂, q₁.cvTas, q₁.p.toBlockShape), s₁) ∧
      newConstsWFC fe₀₂ fe₁₂ = true)
    (hExt₁ : ClosedExt q₁.env₁ fe₁₂)
    (hKnot₁ : KnotExtAt mode q₁.env₁ fe₁₂ checkFuel)
    (hName₁ : ∀ k ci, q₁.env₁.find? k = some ci → ci.name = k)
    (hCvTas : ∀ cv ∈ q₁.cvTas, constsResolveFP q₁.env₁ cv.type = true)
    (hCtorsFresh : ∀ c ∈ q₁.p.allCtors, fe₁₂.find? c.1.name = none)
    (hCtorsRes : ∀ c ∈ q₁.p.allCtors, constsResolveFP q₁.env₁ c.1.type = true)
    (hMotRes : ∀ k ∈ q₁.rd.classes, ∀ d ∈ (classKeyCanon q₁.params k).ds,
      constsResolveFP q₁.env₁ d = true) :
    checkBlockPassS mode fe₀₂ p₀ isRec s = .ok ({ q₁ with env₁ := fe₁₂ }, s') ∧
    BlockPassClosed q₁ ∧
    StateClosed q₁.env₁ s' := by
  unfold checkBlockPassS at hRun ⊢
  obtain ⟨⟨fe₁₁, cvTas, p₁⟩, s₁, hinds₁, hRun1⟩ := cm_bind_ok hRun
  dsimp only at hRun1
  obtain ⟨hwf₁, hRun2⟩ := cm_unless_throw_ok hRun1
  obtain ⟨_, s₂, hfl, hRun3⟩ := cm_bind_ok hRun2
  have hs₂Eq : s₂ = s₁.flushed := flushC_ok hfl
  have hqShape : fe₁₁ = q₁.env₁ ∧ cvTas = q₁.cvTas ∧ p₀.complete p₁ = q₁.p := by
    obtain ⟨⟨_, _, _⟩, _, _, h1⟩ := cm_bind_ok hRun3
    dsimp only at h1
    obtain ⟨⟨_, _⟩, _, _, h2⟩ := cm_bind_ok h1
    dsimp only at h2
    obtain ⟨⟨_, _, _⟩, _, _, h3⟩ := cm_bind_ok h2
    dsimp only at h3
    obtain ⟨⟨_, _, _⟩, _, _, h4⟩ := cm_bind_ok h3
    dsimp only at h4
    obtain ⟨_, _, _, h5⟩ := cm_bind_ok h4
    obtain ⟨hq, _⟩ := cm_pure_ok h5
    subst hq
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨rfl, rfl, hpC⟩ := hqShape
  have hp₁ : p₁ = q₁.p.toBlockShape := by
    rw [← hpC]; rfl
  subst hp₁
  obtain ⟨hinds₂, hwf₂⟩ := hInds s₁ hinds₁ hwf₁
  have hs₂ : StateClosed q₁.env₁ s₂ := hs₂Eq ▸ stateClosed_flushed_any q₁.env₁ s₁
  rw [← hpC] at hCtorsFresh hCtorsRes
  obtain ⟨hpost₂, hClosed, hs'⟩ := checkBlockPassPostInds_ext hExt₀ hExt₁ hKnot₁ hName₁
    hCvTas hCtorsFresh hCtorsRes hMotRes hs₂ hRun3
  rw [cm_bind_eq hinds₂]
  dsimp only
  rw [if_pos hwf₂]
  rw [cm_bind_eq hfl]
  exact ⟨hpost₂, hClosed, hs'⟩

end PassAssembly

end Ix.Kernel.Cached
