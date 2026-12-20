import IxVM_A_Refinement.Ordinary.PosAugDischarge
import IxCK.Kernel.Rules.Transport

/-! # WHNF / `Red` transport and member-freeness preservation across `PosRel`

Proves the reduction meta-theorems on `Ix.Kernel.Rules.Red` / `rulesJ.whnf` across `PosRel ctx`:
1. **Unconditional full-`Red` lifting (`red_lift_posRel`, `hwhnfRed_lift_free`)**: via
   `Ix.Kernel.Rules.Transport.lift`, every `Red env d_circ e_raw w_raw` (all 25 constructors)
   lifts to `Red env dep (e_raw.renFV (posLiftRen ctx)) (w_raw.renFV (posLiftRen ctx))` at
   `dep = d_circ + ctx.names.length`, and relates `w_raw` to `w_raw.renFV (posLiftRen ctx)`
   by `PosRel ctx` whenever `exprMentionsAny ctx.names w_raw = false`.
2. **Member-freeness preservation (`hwhnfRed_pres_free_head`, `hwhnfRed_pres_free`)**: under
   `MemberInertEnv env ctx.names`, every standard reduction `PosHeadRed` (all 20 non-reflection,
   non-rescue rules of `Red`: congruence, `betaGate`, `beta`, `delta`, `deltaThm`, `nat*`/`str*`,
   `proj`, `iota`) preserves `exprMentionsAny ctx.names _ = false`, and leaves `.fvar` and
   member-former parameter applications `Expr.mkAppN (.const m us) ps` inert.
3. **Mentioning WHNF transport (`whnfTransportMentioning_head`, `whnfTransportMentioning_oracle`)**:
   transports `PosHeadRed` across `PosRelExact ctx` / `PosRel ctx` by induction on reduction,
   producing `w_nest` with `rulesJ.whnf cS.env dep e_nest w_nest` and `PosRel ctx d_circ dep w_raw w_nest`.
4. **Concrete-fuel `ContKeyOk` adapters (`contKeyOk_at_whnfWalkFuel`, `contKeyOk_at_seedFuel`)**:
   instantiates `contKeyOk_of_auxCtors_scoped` at `whnfWalkFuel crest` and at the seed fuel
   `ds.foldl (fun a d => max a (whnfWalkFuel d)) fuelSlack` required by `houtside`.
-/

namespace IxVM_A.Ordinary

open Aiur (Heap SourceValue)
open Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM.Refinement
open IxVM.Refinement.Core (KExpr KKey KLevel)
open IxVM.Refinement.Obs
open Ix.Kernel Ix.Kernel.Rules Ix.Kernel.Semantics Ix.Kernel.Model

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 100000

/-! ## Section 1: `posLiftRen`, `PosRelExact`, and structural lemmas -/

/-- Free-variable renaming that fixes parameter indices `< ctx.nP` and shifts opened binder
indices `≥ ctx.nP` up by `ctx.names.length` (matching `PosRelExpr` and `Transport.lift`). -/
def posLiftRen (ctx : NestCtx .anon) (i : Nat) : Nat :=
  if i < ctx.nP then i else i + ctx.names.length

/-- Exact variant of `PosRelExpr` that preserves `Level`, `BinderMeta`, and `LetMeta`,
so head-reduction rules (`betaGate`, `nat*`, `str*`, etc.) fire identically on the target. -/
inductive PosRelExact (ctx : NestCtx .anon) : KExpr → KExpr → Prop where
  | bvar {i : Nat} : PosRelExact ctx (.bvar i) (.bvar i)
  | fvarParam {i : Nat} {ty₁ ty₂ : KExpr} (hi : i < ctx.nP) :
      PosRelExact ctx (.fvar i ty₁) (.fvar i ty₂)
  | fvarHole {m : Nat} {us : List Level} {ps : List KExpr} {ty : KExpr}
      (hm : m < ctx.names.length)
      (hus : us = ctx.lps.map .param)
      (hps : ps.length = ctx.nP)
      (hps_fvar : ∀ j (hj : j < ctx.nP), ∃ t, ps[j]'(hps.symm ▸ hj) = .fvar j t) :
      PosRelExact ctx (Expr.mkAppN (.const (ctx.names[m]'hm) us) ps) (.fvar (ctx.nP + m) ty)
  | fvarBinder {i : Nat} {ty₁ ty₂ : KExpr} (hi : ctx.hiAt 0 ≤ i) :
      PosRelExact ctx (.fvar (i - ctx.names.length) ty₁) (.fvar i ty₂)
  | sort {u : Level} : PosRelExact ctx (.sort u) (.sort u)
  | const {n : KKey} {us : List Level} (hnotMem : ctx.names.contains n = false) :
      PosRelExact ctx (.const n us) (.const n us)
  | app {f₁ f₂ a₁ a₂ : KExpr} :
      PosRelExact ctx f₁ f₂ → PosRelExact ctx a₁ a₂ → PosRelExact ctx (.app f₁ a₁) (.app f₂ a₂)
  | lam {t₁ t₂ b₁ b₂ : KExpr} {bm : BinderMeta} :
      PosRelExact ctx t₁ t₂ → PosRelExact ctx b₁ b₂ →
      PosRelExact ctx (.lam t₁ b₁ bm) (.lam t₂ b₂ bm)
  | forallE {t₁ t₂ b₁ b₂ : KExpr} {bm : BinderMeta} :
      PosRelExact ctx t₁ t₂ → PosRelExact ctx b₁ b₂ →
      PosRelExact ctx (.forallE t₁ b₁ bm) (.forallE t₂ b₂ bm)
  | letE {t₁ t₂ v₁ v₂ b₁ b₂ : KExpr} {l : LetMeta} :
      PosRelExact ctx t₁ t₂ → PosRelExact ctx v₁ v₂ → PosRelExact ctx b₁ b₂ →
      PosRelExact ctx (.letE t₁ v₁ b₁ l) (.letE t₂ v₂ b₂ l)
  | lit {l : Literal} : PosRelExact ctx (.lit l) (.lit l)
  | proj {c : KKey} {i : Nat} {s₁ s₂ : KExpr} :
      PosRelExact ctx s₁ s₂ → PosRelExact ctx (.proj c i s₁) (.proj c i s₂)

theorem PosRelExact.toPosRelExpr {ctx : NestCtx .anon} {e₁ e₂ : KExpr}
    (h : PosRelExact ctx e₁ e₂) : PosRelExpr ctx e₁ e₂ := by
  induction h with
  | bvar => exact .bvar
  | fvarParam hi => exact .fvarParam hi
  | fvarHole hm hus hps hps_fvar => exact .fvarHole hm hus hps hps_fvar
  | fvarBinder hi => exact .fvarBinder hi
  | sort => exact .sort
  | const hnotMem => exact .const hnotMem
  | app _ _ ihf iha => exact .app ihf iha
  | lam _ _ iht ihb => exact .lam iht ihb
  | forallE _ _ iht ihb => exact .forallE iht ihb
  | letE _ _ _ iht ihv ihb => exact .letE iht ihv ihb
  | lit => exact .lit
  | proj _ ihs => exact .proj ihs

theorem PosRelExact.of_closed_free {ctx : NestCtx .anon} :
    ∀ {e : KExpr}, e.hasFvar = false → exprMentionsAny ctx.names e = false →
      PosRelExact ctx e e
  | .bvar _, _, _ => .bvar
  | .fvar _ _, hfv, _ => by simp [Expr.hasFvar] at hfv
  | .sort _, _, _ => .sort
  | .const _ _, _, hfree => .const hfree
  | .app f a, hfv, hfree => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [exprMentionsAny, Bool.or_eq_false_iff] at hfree
    exact .app (of_closed_free hfv.1 hfree.1) (of_closed_free hfv.2 hfree.2)
  | .lam t b _, hfv, hfree => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [exprMentionsAny, Bool.or_eq_false_iff] at hfree
    exact .lam (of_closed_free hfv.1 hfree.1) (of_closed_free hfv.2 hfree.2)
  | .forallE t b _, hfv, hfree => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [exprMentionsAny, Bool.or_eq_false_iff] at hfree
    exact .forallE (of_closed_free hfv.1 hfree.1) (of_closed_free hfv.2 hfree.2)
  | .letE t v b _, hfv, hfree => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [exprMentionsAny, Bool.or_eq_false_iff] at hfree
    exact .letE (of_closed_free hfv.1.1 hfree.1.1)
      (of_closed_free hfv.1.2 hfree.1.2) (of_closed_free hfv.2 hfree.2)
  | .lit _, _, _ => .lit
  | .proj _ _ s, hfv, hfree =>
    .proj (of_closed_free hfv hfree)

theorem PosRelExact.renFV_of_free {ctx : NestCtx .anon} :
    ∀ {e : KExpr}, exprMentionsAny ctx.names e = false →
      PosRelExact ctx e (e.renFV (posLiftRen ctx))
  | .bvar _, _ => .bvar
  | .fvar i ty, _ => by
    simp only [Expr.renFV, posLiftRen]
    split
    · next hi => exact .fvarParam hi
    · next hge =>
      have hhi : ctx.hiAt 0 ≤ i + ctx.names.length := by simp [NestCtx.hiAt]; omega
      have hsub : i + ctx.names.length - ctx.names.length = i := by omega
      simpa [hsub] using
        (PosRelExact.fvarBinder (ctx := ctx) (ty₁ := ty)
          (ty₂ := ty.renFV (posLiftRen ctx)) hhi)
  | .sort _, _ => .sort
  | .const _ _, hfree => .const hfree
  | .app f a, hfree => by
    simp only [exprMentionsAny, Bool.or_eq_false_iff] at hfree
    exact .app (renFV_of_free hfree.1) (renFV_of_free hfree.2)
  | .lam t b _, hfree => by
    simp only [exprMentionsAny, Bool.or_eq_false_iff] at hfree
    exact .lam (renFV_of_free hfree.1) (renFV_of_free hfree.2)
  | .forallE t b _, hfree => by
    simp only [exprMentionsAny, Bool.or_eq_false_iff] at hfree
    exact .forallE (renFV_of_free hfree.1) (renFV_of_free hfree.2)
  | .letE t v b _, hfree => by
    simp only [exprMentionsAny, Bool.or_eq_false_iff] at hfree
    exact .letE (renFV_of_free hfree.1.1) (renFV_of_free hfree.1.2) (renFV_of_free hfree.2)
  | .lit _, _ => .lit
  | .proj _ _ s, hfree => .proj (renFV_of_free hfree)

theorem PosRelExpr.renFV_of_free {ctx : NestCtx .anon} {e : KExpr}
    (hfree : exprMentionsAny ctx.names e = false) :
    PosRelExpr ctx e (e.renFV (posLiftRen ctx)) :=
  (PosRelExact.renFV_of_free hfree).toPosRelExpr

private theorem instantiate1_mkAppN_whnf (v : KExpr) (k : Nat) :
    ∀ (f : KExpr) (args : List KExpr),
      (Expr.mkAppN f args).instantiate1 v k =
        Expr.mkAppN (f.instantiate1 v k) (args.map (·.instantiate1 v k))
  | _, [] => rfl
  | f, a :: as => by
    simp only [Expr.mkAppN, List.map_cons]
    rw [instantiate1_mkAppN_whnf v k (.app f a) as]
    rfl

theorem PosRelExact.instantiate1 {ctx : NestCtx .anon} {e₁ e₂ v₁ v₂ : KExpr}
    (he : PosRelExact ctx e₁ e₂) (hv : PosRelExact ctx v₁ v₂) :
    ∀ (k : Nat), PosRelExact ctx (e₁.instantiate1 v₁ k) (e₂.instantiate1 v₂ k) := by
  induction he with
  | bvar =>
    intro k
    simp only [Expr.instantiate1]
    split
    · exact hv
    · split <;> exact .bvar
  | fvarParam hi => intro _; exact .fvarParam hi
  | @fvarHole m us ps ty hm hus hps hps_fvar =>
    intro k
    rw [instantiate1_mkAppN_whnf]
    have hmap : ps.map (·.instantiate1 v₁ k) = ps := by
      apply List.ext_getElem (by simp)
      intro j _ hj₂
      simp only [List.getElem_map]
      obtain ⟨t, ht⟩ := hps_fvar j (hps ▸ hj₂)
      rw [ht]
      rfl
    rw [hmap]
    exact .fvarHole hm hus hps hps_fvar
  | fvarBinder hi => intro _; exact .fvarBinder hi
  | sort => intro _; exact .sort
  | const hnotMem => intro _; exact .const hnotMem
  | app _ _ ihf iha => intro k; exact .app (ihf k) (iha k)
  | lam _ _ iht ihb => intro k; exact .lam (iht k) (ihb (k + 1))
  | forallE _ _ iht ihb => intro k; exact .forallE (iht k) (ihb (k + 1))
  | letE _ _ _ iht ihv ihb => intro k; exact .letE (iht k) (ihv k) (ihb (k + 1))
  | lit => intro _; exact .lit
  | proj _ ihs => intro k; exact .proj (ihs k)

theorem PosRelExact.mkAppN {ctx : NestCtx .anon} {as₁ as₂ : List KExpr} {f₁ f₂ : KExpr}
    (hf : PosRelExact ctx f₁ f₂) (hfor : List.Forall₂ (PosRelExact ctx) as₁ as₂) :
    PosRelExact ctx (Expr.mkAppN f₁ as₁) (Expr.mkAppN f₂ as₂) := by
  induction hfor generalizing f₁ f₂ with
  | nil => exact hf
  | cons ha _ ih => exact ih (.app hf ha)

private theorem mkAppN_snoc_whnf : ∀ (As : List KExpr) (H A : KExpr),
    Expr.mkAppN H (As ++ [A]) = .app (Expr.mkAppN H As) A
  | [], _, _ => rfl
  | B :: As, H, A => mkAppN_snoc_whnf As (.app H B) A

private theorem mkAppN_const_inj_whnf {c₁ c₂ : KKey} {us₁ us₂ : List Level} {ps₁ ps₂ : List KExpr}
    (h : Expr.mkAppN (.const c₁ us₁) ps₁ = Expr.mkAppN (.const c₂ us₂) ps₂) :
    c₁ = c₂ ∧ us₁ = us₂ ∧ ps₁ = ps₂ := by
  have hfn := congrArg Expr.getAppFn h
  have hargs := congrArg Expr.getAppArgs h
  rw [Expr.getAppFn_mkAppN, Expr.getAppFn_mkAppN] at hfn
  rw [Expr.getAppArgs_mkAppN, Expr.getAppArgs_mkAppN] at hargs
  simp only [Expr.getAppFn, Expr.getAppArgs, List.nil_append, Expr.const.injEq] at hfn hargs
  exact ⟨hfn.1, hfn.2, hargs⟩

private theorem mkAppN_const_ne_lam (c : KKey) (us : List Level) (ps : List KExpr)
    (t b : KExpr) (bm : BinderMeta) :
    Expr.mkAppN (.const c us) ps ≠ .lam t b bm := by
  cases ps using List.reverseRecOn with
  | nil => simp [Expr.mkAppN]
  | append_singleton xs x => rw [mkAppN_snoc_whnf]; intro h; cases h

private theorem mkAppN_const_ne_proj (c : KKey) (us : List Level) (ps : List KExpr)
    (sn : KKey) (i : Nat) (s : KExpr) :
    Expr.mkAppN (.const c us) ps ≠ .proj sn i s := by
  cases ps using List.reverseRecOn with
  | nil => simp [Expr.mkAppN]
  | append_singleton xs x => rw [mkAppN_snoc_whnf]; intro h; cases h

private theorem mkAppN_const_ne_lit (c : KKey) (us : List Level) (ps : List KExpr) (l : Literal) :
    Expr.mkAppN (.const c us) ps ≠ .lit l := by
  cases ps using List.reverseRecOn with
  | nil => simp [Expr.mkAppN]
  | append_singleton xs x => rw [mkAppN_snoc_whnf]; intro h; cases h

private theorem forall₂_append_whnf {α β : Type} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h₁ : List.Forall₂ R xs₁ ys₁) (h₂ : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons ha _ ih => exact .cons ha ih

private theorem forall₂_take_whnf {α β : Type} {R : α → β → Prop} :
    ∀ (n : Nat) {xs : List α} {ys : List β},
      List.Forall₂ R xs ys → List.Forall₂ R (xs.take n) (ys.take n)
  | 0, _, _, _ => .nil
  | _ + 1, [], [], .nil => .nil
  | n + 1, _ :: _, _ :: _, .cons ha h => .cons ha (forall₂_take_whnf n h)

private theorem forall₂_drop_whnf {α β : Type} {R : α → β → Prop} :
    ∀ (n : Nat) {xs : List α} {ys : List β},
      List.Forall₂ R xs ys → List.Forall₂ R (xs.drop n) (ys.drop n)
  | 0, _, _, h => h
  | _ + 1, [], [], .nil => .nil
  | n + 1, _ :: _, _ :: _, .cons _ h => forall₂_drop_whnf n h

private theorem forall₂_getD_whnf {ctx : NestCtx .anon} :
    ∀ (i : Nat) {xs ys : List KExpr},
      List.Forall₂ (PosRelExact ctx) xs ys →
      PosRelExact ctx (xs.getD i (.bvar 0)) (ys.getD i (.bvar 0))
  | _, [], [], .nil => .bvar
  | 0, _ :: _, _ :: _, .cons ha _ => ha
  | i + 1, _ :: _, _ :: _, .cons _ h => forall₂_getD_whnf i h

theorem PosRelExact.inv_lam_left {ctx : NestCtx .anon} {t₁ b₁ e₂ : KExpr} {bm : BinderMeta}
    (hr : PosRelExact ctx (.lam t₁ b₁ bm) e₂) :
    ∃ t₂ b₂, e₂ = .lam t₂ b₂ bm ∧ PosRelExact ctx t₁ t₂ ∧ PosRelExact ctx b₁ b₂ := by
  generalize he : Expr.lam t₁ b₁ bm = e₁ at hr
  cases hr with
  | fvarHole => exact absurd he.symm (mkAppN_const_ne_lam _ _ _ _ _ _)
  | lam ht hb => cases he; exact ⟨_, _, rfl, ht, hb⟩
  | bvar | fvarParam _ | fvarBinder _ | sort | const _ | app _ _ | forallE _ _ | letE _ _ _
  | lit | proj _ => cases he

theorem PosRelExact.inv_proj_left {ctx : NestCtx .anon} {sn : KKey} {i : Nat} {s₁ e₂ : KExpr}
    (hr : PosRelExact ctx (.proj sn i s₁) e₂) :
    ∃ s₂, e₂ = .proj sn i s₂ ∧ PosRelExact ctx s₁ s₂ := by
  generalize he : Expr.proj sn i s₁ = e₁ at hr
  cases hr with
  | fvarHole => exact absurd he.symm (mkAppN_const_ne_proj _ _ _ _ _ _)
  | proj hs => cases he; exact ⟨_, rfl, hs⟩
  | bvar | fvarParam _ | fvarBinder _ | sort | const _ | app _ _ | lam _ _ | forallE _ _
  | letE _ _ _ | lit => cases he

theorem PosRelExact.inv_lit_left {ctx : NestCtx .anon} {l : Literal} {e₂ : KExpr}
    (hr : PosRelExact ctx (.lit l) e₂) : e₂ = .lit l := by
  generalize he : Expr.lit l = e₁ at hr
  cases hr with
  | fvarHole => exact absurd he.symm (mkAppN_const_ne_lit _ _ _ _)
  | lit => cases he; rfl
  | bvar | fvarParam _ | fvarBinder _ | sort | const _ | app _ _ | lam _ _ | forallE _ _
  | letE _ _ _ | proj _ => cases he

theorem PosRelExact.inv_mkAppN_const_nonMember {ctx : NestCtx .anon}
    {n : KKey} {us : List Level} (hnotMem : ctx.names.contains n = false) :
    ∀ (args₁ : List KExpr) {e₂ : KExpr},
      PosRelExact ctx (Expr.mkAppN (.const n us) args₁) e₂ →
      ∃ args₂, e₂ = Expr.mkAppN (.const n us) args₂ ∧
        List.Forall₂ (PosRelExact ctx) args₁ args₂ := by
  intro args₁
  induction args₁ using List.reverseRecOn with
  | nil =>
    intro e₂ hr
    simp only [Expr.mkAppN] at hr
    generalize he : Expr.const n us = e₁ at hr
    cases hr with
    | const _ => cases he; exact ⟨[], rfl, .nil⟩
    | @fvarHole m' _ _ _ hm' _ _ _ =>
      have ⟨hcEq, _, _⟩ := mkAppN_const_inj_whnf (ps₂ := []) he.symm
      have hmem : ctx.names.contains n = true :=
        List.contains_iff_mem.mpr (hcEq ▸ List.getElem_mem hm')
      rw [hmem] at hnotMem; cases hnotMem
    | bvar | fvarParam _ | fvarBinder _ | sort | app _ _ | lam _ _ | forallE _ _ | letE _ _ _
    | lit | proj _ => cases he
  | append_singleton xs a ih =>
    intro e₂ hr
    rw [mkAppN_snoc_whnf] at hr
    generalize he : Expr.app (Expr.mkAppN (.const n us) xs) a = e₁ at hr
    cases hr with
    | @fvarHole m' _ _ _ hm' _ _ _ =>
      rw [← mkAppN_snoc_whnf] at he
      have ⟨hcEq, _, _⟩ := mkAppN_const_inj_whnf he.symm
      have hmem : ctx.names.contains n = true :=
        List.contains_iff_mem.mpr (hcEq ▸ List.getElem_mem hm')
      rw [hmem] at hnotMem; cases hnotMem
    | app hf ha =>
      cases he
      obtain ⟨xs₂, rfl, hfor⟩ := ih hf
      exact ⟨xs₂ ++ [_], (mkAppN_snoc_whnf xs₂ _ _).symm,
        forall₂_append_whnf hfor (.cons ha .nil)⟩
    | bvar | fvarParam _ | fvarBinder _ | sort | const _ | lam _ _ | forallE _ _ | letE _ _ _
    | lit | proj _ => cases he

theorem PosRelExact.inv_const_nonMember {ctx : NestCtx .anon} {n : KKey} {us : List Level}
    {e₂ : KExpr} (hnotMem : ctx.names.contains n = false)
    (hr : PosRelExact ctx (.const n us) e₂) : e₂ = .const n us := by
  obtain ⟨args₂, rfl, hfor⟩ := hr.inv_mkAppN_const_nonMember hnotMem []
  cases hfor
  rfl

theorem PosRelExact.rawNatLit?_eq {ctx : NestCtx .anon} {w₁ w₂ : KExpr} {n : Nat}
    (hzero : ctx.names.contains natZeroName = false)
    (hr : PosRelExact ctx w₁ w₂) (hlit : rawNatLit? w₁ = some n) :
    rawNatLit? w₂ = some n := by
  cases w₁ with
  | lit l =>
    cases l with
    | natVal k =>
      simp only [rawNatLit?, Option.some.injEq] at hlit
      subst hlit
      rw [hr.inv_lit_left]
      rfl
    | strVal _ => simp [rawNatLit?] at hlit
  | const c us =>
    cases us with
    | nil =>
      simp only [rawNatLit?] at hlit
      split at hlit
      · next hc =>
        subst hc
        injection hlit with hn
        subst hn
        rw [hr.inv_const_nonMember hzero]
        simp [rawNatLit?]
      · cases hlit
    | cons _ _ => simp [rawNatLit?] at hlit
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | proj _ _ _ => simp [rawNatLit?] at hlit

theorem exprMentionsAny_instantiate1_false (names : List (Key .anon)) {v : KExpr}
    (hv : exprMentionsAny names v = false) :
    ∀ (e : KExpr) (k : Nat),
      exprMentionsAny names e = false →
      exprMentionsAny names (e.instantiate1 v k) = false
  | .bvar i, k, _ => by
    simp only [Expr.instantiate1]
    split
    · exact hv
    · split <;> rfl
  | .fvar _ _, _, _ | .sort _, _, _ | .lit _, _, _ => rfl
  | .const _ _, _, he => he
  | .app f a, k, he => by
    simp only [Expr.instantiate1, exprMentionsAny, Bool.or_eq_false_iff] at he ⊢
    exact ⟨exprMentionsAny_instantiate1_false names hv f k he.1,
      exprMentionsAny_instantiate1_false names hv a k he.2⟩
  | .lam t b _, k, he => by
    simp only [Expr.instantiate1, exprMentionsAny, Bool.or_eq_false_iff] at he ⊢
    exact ⟨exprMentionsAny_instantiate1_false names hv t k he.1,
      exprMentionsAny_instantiate1_false names hv b (k + 1) he.2⟩
  | .forallE t b _, k, he => by
    simp only [Expr.instantiate1, exprMentionsAny, Bool.or_eq_false_iff] at he ⊢
    exact ⟨exprMentionsAny_instantiate1_false names hv t k he.1,
      exprMentionsAny_instantiate1_false names hv b (k + 1) he.2⟩
  | .letE t v' b _, k, he => by
    simp only [Expr.instantiate1, exprMentionsAny, Bool.or_eq_false_iff] at he ⊢
    exact ⟨⟨exprMentionsAny_instantiate1_false names hv t k he.1.1,
      exprMentionsAny_instantiate1_false names hv v' k he.1.2⟩,
      exprMentionsAny_instantiate1_false names hv b (k + 1) he.2⟩
  | .proj _ _ s, k, he =>
    exprMentionsAny_instantiate1_false names hv s k he

theorem exprMentionsAny_instantiateLevelParams (names : List (Key .anon))
    (lps : List LevelParam) (us : List Level) :
    ∀ (e : KExpr),
      exprMentionsAny names (e.instantiateLevelParams lps us) = exprMentionsAny names e
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lit _ => rfl
  | .app f a => by
    simp [Expr.instantiateLevelParams, exprMentionsAny,
      exprMentionsAny_instantiateLevelParams names lps us f,
      exprMentionsAny_instantiateLevelParams names lps us a]
  | .lam t b _ => by
    simp [Expr.instantiateLevelParams, exprMentionsAny,
      exprMentionsAny_instantiateLevelParams names lps us t,
      exprMentionsAny_instantiateLevelParams names lps us b]
  | .forallE t b _ => by
    simp [Expr.instantiateLevelParams, exprMentionsAny,
      exprMentionsAny_instantiateLevelParams names lps us t,
      exprMentionsAny_instantiateLevelParams names lps us b]
  | .letE t v b _ => by
    simp [Expr.instantiateLevelParams, exprMentionsAny,
      exprMentionsAny_instantiateLevelParams names lps us t,
      exprMentionsAny_instantiateLevelParams names lps us v,
      exprMentionsAny_instantiateLevelParams names lps us b]
  | .proj _ _ s => by
    simp [Expr.instantiateLevelParams, exprMentionsAny,
      exprMentionsAny_instantiateLevelParams names lps us s]

private theorem hasFvar_instantiateLevelParams (lps : List LevelParam) (us : List Level) :
    ∀ {e : KExpr}, e.hasFvar = false → (e.instantiateLevelParams lps us).hasFvar = false := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _; rfl
  | fvar _ _ => intro h; simp [Expr.hasFvar] at h
  | app f a ihf iha =>
    intro h
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Expr.instantiateLevelParams, Expr.hasFvar, ihf h.1, iha h.2]
  | lam t b _ iht ihb =>
    intro h
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Expr.instantiateLevelParams, Expr.hasFvar, iht h.1, ihb h.2]
  | forallE t b _ iht ihb =>
    intro h
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Expr.instantiateLevelParams, Expr.hasFvar, iht h.1, ihb h.2]
  | letE t v b _ iht ihv ihb =>
    intro h
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Expr.instantiateLevelParams, Expr.hasFvar, iht h.1.1, ihv h.1.2, ihb h.2]
  | proj _ _ s ihs =>
    intro h
    exact ihs h

/-! ## Section 2: Unconditional full-`Red` lifting via `Transport.lift` -/

/-- Lifts any `Ix.Kernel.Rules.Red` derivation (all 25 constructors) from opening depth `d_circ`
to `dep = d_circ + ctx.names.length` along `posLiftRen ctx`, via `Transport.lift`. -/
theorem red_lift_posRel {env : Env .anon} {ctx : NestCtx .anon}
    {d_circ dep : Nat} {e_raw w_raw : KExpr}
    (hs : StoreClosed env)
    (hnp : ctx.nP ≤ d_circ)
    (hdep : d_circ + ctx.names.length = dep)
    (hred : Red env d_circ e_raw w_raw) :
    Red env dep (e_raw.renFV (posLiftRen ctx)) (w_raw.renFV (posLiftRen ctx)) := by
  subst hdep
  exact red_tr (Transport.lift (EnvExt.refl env) hs ctx.nP ctx.names.length) hred hnp

/-- Transports any `rulesJ.whnf` (= `Red`) derivation on a member-free term `e_raw` whose
`PosRel` counterpart is `e_nest = e_raw.renFV (posLiftRen ctx)`, whenever `w_raw` remains
member-free. -/
theorem hwhnfRed_lift_free {cS : Core.ScopedCtx} {ctx : NestCtx .anon}
    {d_circ dep : Nat} {e_raw w_raw e_nest : KExpr}
    (hs : StoreClosed cS.env)
    (hrel : PosRel ctx d_circ dep e_raw e_nest)
    (heq : e_nest = e_raw.renFV (posLiftRen ctx))
    (hred : rulesJ.whnf cS.env d_circ e_raw w_raw)
    (hwFree : exprMentionsAny ctx.names w_raw = false) :
    rulesJ.whnf cS.env dep e_nest (w_raw.renFV (posLiftRen ctx)) ∧
      PosRel ctx d_circ dep w_raw (w_raw.renFV (posLiftRen ctx)) := by
  rcases hrel with ⟨hnp, hdep, _⟩
  refine ⟨?_, hnp, hdep, PosRelExpr.renFV_of_free hwFree⟩
  rw [heq]
  exact red_lift_posRel hs hnp hdep hred

/-- `oracleOps T` adapter for `hwhnfRed_lift_free` when `T.wh` is pinned to the lifted reduct. -/
theorem hwhnfRed_lift_free_oracle {T : OracleTables} {cS : Core.ScopedCtx} {ctx : NestCtx .anon}
    {d_circ dep : Nat} {e_raw w_raw e_nest : KExpr}
    (hrel : PosRel ctx d_circ dep e_raw e_nest)
    (hwFree : exprMentionsAny ctx.names w_raw = false)
    (hpin : T.wh cS.env dep e_nest = some (w_raw.renFV (posLiftRen ctx))) :
    ∃ w_nest, (oracleOps T).whnf cS.env dep e_nest = .ok w_nest ∧
      PosRel ctx d_circ dep w_raw w_nest :=
  ⟨w_raw.renFV (posLiftRen ctx), oracleOps_whnf_of_some hpin,
    hrel.1, hrel.2.1, PosRelExpr.renFV_of_free hwFree⟩

/-! ## Section 3: `MemberInertEnv`, `PosHeadRed`, and `hwhnfRed_pres_free` -/

/-- Environment invariant for an ordinary inductive block whose member formers `names`
are installed as inert `.indInfo` declarations in `env`. -/
structure MemberInertEnv (env : Env .anon) (names : List (Key .anon)) : Prop where
  memInd : ∀ m ∈ names, ∃ cv caps, env.find? m = some (.indInfo cv caps)
  defnFree : ∀ c cv val h, env.find? c = some (.defnInfo cv val h) →
    val.hasFvar = false ∧ exprMentionsAny names val = false
  thmFree : ∀ c cv val, env.find? c = some (.thmInfo cv val) →
    val.hasFvar = false ∧ exprMentionsAny names val = false
  recRhsFree : ∀ c cv mI rP rules, env.find? c = some (.recInfo cv mI rP rules) →
    ∀ rl ∈ rules, rl.rhs.hasFvar = false ∧ exprMentionsAny names rl.rhs = false
  builtinsDisjoint : ∀ k ∈ ([natZeroName, natSuccName, natPredName, natAddName,
      boolTrueName, boolFalseName, stringOfListName, listNilName, listConsName,
      charName, charOfNatName] ++ natBinOpNames : List (Key .anon)),
    names.contains k = false

theorem MemberInertEnv.notMem_of_defn {env : Env .anon} {names : List (Key .anon)}
    (h : MemberInertEnv env names) {c : KKey} {cv : ConstantVal .anon} {val : KExpr}
    {hint : ReducibilityHint} (hf : env.find? c = some (.defnInfo cv val hint)) :
    names.contains c = false := by
  cases hm : names.contains c with
  | false => rfl
  | true =>
    obtain ⟨_, _, hind⟩ := h.memInd c (List.contains_iff_mem.mp hm)
    rw [hf] at hind; cases hind

theorem MemberInertEnv.notMem_of_thm {env : Env .anon} {names : List (Key .anon)}
    (h : MemberInertEnv env names) {c : KKey} {cv : ConstantVal .anon} {val : KExpr}
    (hf : env.find? c = some (.thmInfo cv val)) :
    names.contains c = false := by
  cases hm : names.contains c with
  | false => rfl
  | true =>
    obtain ⟨_, _, hind⟩ := h.memInd c (List.contains_iff_mem.mp hm)
    rw [hf] at hind; cases hind

theorem MemberInertEnv.notMem_of_ctor {env : Env .anon} {names : List (Key .anon)}
    (h : MemberInertEnv env names) {c : KKey} {cv : ConstantVal .anon} {nP nF : Nat}
    (hf : env.find? c = some (.ctorInfo cv nP nF)) :
    names.contains c = false := by
  cases hm : names.contains c with
  | false => rfl
  | true =>
    obtain ⟨_, _, hind⟩ := h.memInd c (List.contains_iff_mem.mp hm)
    rw [hf] at hind; cases hind

theorem MemberInertEnv.notMem_of_rec {env : Env .anon} {names : List (Key .anon)}
    (h : MemberInertEnv env names) {c : KKey} {cv : ConstantVal .anon} {mI rP : Nat}
    {rules : List (RecRule .anon)} (hf : env.find? c = some (.recInfo cv mI rP rules)) :
    names.contains c = false := by
  cases hm : names.contains c with
  | false => rfl
  | true =>
    obtain ⟨_, _, hind⟩ := h.memInd c (List.contains_iff_mem.mp hm)
    rw [hf] at hind; cases hind

/-- Standard head-reduction rules of `Ix.Kernel.Rules.Red` (all 20 non-reflection, non-rescue
constructors: congruence, `betaGate`, `beta`, `delta`, `deltaThm`, `nat*`/`str*`, `proj`, `iota`). -/
inductive PosHeadRed (env : Env .anon) : Nat → KExpr → KExpr → Prop where
  | refl {d : Nat} {e : KExpr} : PosHeadRed env d e e
  | trans {d : Nat} {e₁ e₂ e₃ : KExpr} :
      PosHeadRed env d e₁ e₂ → PosHeadRed env d e₂ e₃ → PosHeadRed env d e₁ e₃
  | appFn {d : Nat} {f f' a : KExpr} :
      PosHeadRed env d f f' → PosHeadRed env d (.app f a) (.app f' a)
  | projArg {d : Nat} {sn : KKey} {i : Nat} {e e' : KExpr} :
      PosHeadRed env d e e' → PosHeadRed env d (.proj sn i e) (.proj sn i e')
  | appArg {d : Nat} {f a a' : KExpr} :
      PosHeadRed env d a a' → PosHeadRed env d (.app f a) (.app f a')
  | betaGate {d : Nat} {ty body a : KExpr} {mb : BinderMeta} :
      mb.pw.isNever = true →
      PosHeadRed env d (.app (.lam ty body mb) a) (body.instantiate1 a)
  | beta {d : Nat} {ty body a ta : KExpr} {mb : BinderMeta} :
      Infer env .io d a ta → DefEq env d ta ty →
      PosHeadRed env d (.app (.lam ty body mb) a) (body.instantiate1 a)
  | delta {d : Nat} {e e' : KExpr} :
      unfoldDefinition env e = some e' → PosHeadRed env d e e'
  | deltaThm {d : Nat} {n : KKey} {us : List Level} {cv : ConstantVal .anon}
      {value vt s : KExpr} {u : Level} :
      env.find? n = some (.thmInfo cv value) →
      us.length = cv.levelParams.length →
      value.hasFvar = false → value.looseBVarsBounded 0 = true →
      Infer env .full 0 value vt →
      DefEq env 0 vt cv.type →
      Infer env .full 0 cv.type s →
      Red env 0 s (.sort u) → (∀ φ : LevelParam → Nat, Level.eval φ u = 0) →
      PosHeadRed env d (.const n us) (value.instantiateLevelParams cv.levelParams us)
  | natLit {d n : Nat} :
      natLitSupported env = true →
      PosHeadRed env d (.lit (.natVal n)) (natLitToConstructor n)
  | natZeroLit {d : Nat} :
      natLitSupported env = true →
      PosHeadRed env d (.const natZeroName []) (.lit (.natVal 0))
  | strLit {d : Nat} {s : String} :
      strLitSupported env = true →
      PosHeadRed env d (.lit (.strVal s)) (strLitToConstructor s)
  | strLitFold {d : Nat} {s : String} :
      strLitSupported env = true →
      PosHeadRed env d (strLitToConstructor s) (.lit (.strVal s))
  | natSucc {d : Nat} {a w : KExpr} {n : Nat} :
      natLitSupported env = true →
      PosHeadRed env d a w → rawNatLit? w = some n →
      PosHeadRed env d (.app (.const natSuccName []) a) (.lit (.natVal (n + 1)))
  | natPred {d : Nat} {a w : KExpr} {n : Nat} :
      natOpStored env natPredName = true →
      PosHeadRed env d a w → rawNatLit? w = some n →
      PosHeadRed env d (.app (.const natPredName []) a) (.lit (.natVal (n - 1)))
  | natOp {d : Nat} {c : KKey} {a wa b wb r : KExpr} {n₁ n₂ : Nat} :
      c ∈ natBinOpNames → natOpStored env c = true →
      PosHeadRed env d a wa → rawNatLit? wa = some n₁ →
      PosHeadRed env d b wb → rawNatLit? wb = some n₂ →
      natOpResult c n₁ n₂ = some r →
      PosHeadRed env d (.app (.app (.const c []) a) b) r
  | natAddSucc {d : Nat} {us : List Level} {b : KExpr} {k : Nat} :
      natLitSupported env = true → natAddTyOk (env.find? natAddName) = true →
      PosHeadRed env d (.app (.app (.const natAddName us) b) (.lit (.natVal (k + 1))))
        (.app (.const natSuccName []) (natAddLit b k))
  | natAddZero {d : Nat} {us : List Level} {b a w : KExpr} :
      natLitSupported env = true → natAddTyOk (env.find? natAddName) = true →
      PosHeadRed env d a w → rawNatLit? w = some 0 →
      PosHeadRed env d (.app (.app (.const natAddName us) b) a) b
  | proj {d : Nat} {sn : KKey} {i : Nat} {e : KExpr} {entry : ProjEntry .anon}
      {us : List Level} {cvC : ConstantVal .anon} {nP nF : Nat} :
      env.findProj? sn i = some entry →
      e.getAppFn = .const entry.ctor us →
      i < entry.numFields →
      e.getAppArgs.length = entry.numParams + entry.numFields →
      us.length = entry.levelParams.length →
      FireSem entry us →
      env.find? entry.ctor = some (.ctorInfo cvC nP nF) →
      Certs env d true (cvC.type.instantiateLevelParams cvC.levelParams us) e.getAppArgs →
      PosHeadRed env d (.proj sn i e) (e.getAppArgs.getD (entry.numParams + i) (.bvar 0))
  | iota {d : Nat} {e : KExpr} {c : KKey} {us : List Level} {cv : ConstantVal .anon}
      {mI rP : Nat} {rules : List (RecRule .anon)} {major : KExpr} {cj : KKey}
      {usj : List Level} {cvj : ConstantVal .anon} {cnP cnF : Nat} {rl : RecRule .anon}
      {residual : KExpr} :
      e.getAppFn = .const c us →
      env.find? c = some (.recInfo cv mI rP rules) →
      e.getAppArgs.length = mI + 1 →
      us.length = cv.levelParams.length →
      PosHeadRed env d (e.getAppArgs.getD mI (.bvar 0)) major →
      major.getAppFn = .const cj usj →
      env.find? cj = some (.ctorInfo cvj cnP cnF) →
      rules.find? (fun r' => r'.ctor == cj) = some rl →
      major.getAppArgs.length = rl.ctorParams + rl.nfields →
      rl.fire ≠ .inert →
      (∀ φ, Level.EvalEqList φ usj
        (recFireComparands rl cv.levelParams us cvj.levelParams e.getAppArgs rP).1) →
      (rl.compareParams = true →
        DefEqList env d (major.getAppArgs.take rl.ctorParams)
          (recFireComparands rl cv.levelParams us cvj.levelParams e.getAppArgs rP).2) →
      Certs env d true (cv.type.instantiateLevelParams cv.levelParams us)
        (e.getAppArgs.take mI ++ [major]) →
      Certs env d true (cvj.type.instantiateLevelParams cvj.levelParams usj) major.getAppArgs →
      (mI ≠ rP →
        piResidual (cvj.type.instantiateLevelParams cvj.levelParams usj) major.getAppArgs =
          some residual) →
      (mI ≠ rP →
        DefEqList env d (residual.getAppArgs.drop rl.ctorParams)
          ((e.getAppArgs.take mI).drop rP)) →
      PosHeadRed env d e
        (Expr.mkAppN (rl.rhs.instantiateLevelParams cv.levelParams us)
          (e.getAppArgs.take rP ++ major.getAppArgs.drop rl.ctorParams))

theorem PosHeadRed.toRed {env : Env .anon} {d : Nat} {e w : KExpr}
    (h : PosHeadRed env d e w) : Red env d e w := by
  induction h with
  | refl => exact .refl
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | appFn _ ih => exact .appFn ih
  | projArg _ ih => exact .projArg ih
  | appArg _ ih => exact .appArg ih
  | betaGate hmb => exact .betaGate hmb
  | beta hi hd => exact .beta hi hd
  | delta hu => exact .delta hu
  | deltaThm hf hl hfv hlb hi hd hit hs hz => exact .deltaThm hf hl hfv hlb hi hd hit hs hz
  | natLit hs => exact .natLit hs
  | natZeroLit hs => exact .natZeroLit hs
  | strLit hs => exact .strLit hs
  | strLitFold hs => exact .strLitFold hs
  | natSucc hs _ hl ih => exact .natSucc hs ih hl
  | natPred hs _ hl ih => exact .natPred hs ih hl
  | natOp hmem hs _ hla _ hlb hr iha ihb => exact .natOp hmem hs iha hla ihb hlb hr
  | natAddSucc hs ha => exact .natAddSucc hs ha
  | natAddZero hs ha _ hl ih => exact .natAddZero hs ha ih hl
  | proj hp hfn hi hlen hl hfire hc hcerts => exact .proj hp hfn hi hlen hl hfire hc hcerts
  | iota hfn hrec hlen hl _ hmfn hc hrl hmlen hfire hlv hpar hc1 hc2 hres hidx ihm =>
    exact .iota hfn hrec hlen hl ihm hmfn hc hrl hmlen hfire hlv hpar hc1 hc2 hres hidx

private theorem exprMentionsAny_getAppArgs_false (names : List (Key .anon)) :
    ∀ {e : KExpr}, exprMentionsAny names e = false →
      e.getAppArgs.any (exprMentionsAny names) = false := by
  intro e
  induction e with
  | app f a ihf _ =>
    intro h
    simp only [exprMentionsAny, Bool.or_eq_false_iff] at h
    simp only [Expr.getAppArgs, List.any_append, List.any_cons, List.any_nil,
      Bool.or_false, Bool.or_eq_false_iff]
    exact ⟨ihf h.1, h.2⟩
  | _ => intro _; rfl

private theorem exprMentionsAny_getD_false (names : List (Key .anon)) :
    ∀ (i : Nat) {xs : List KExpr},
      xs.any (exprMentionsAny names) = false →
      exprMentionsAny names (xs.getD i (.bvar 0)) = false
  | _, [], _ => rfl
  | 0, x :: _, h => by simp only [List.any_cons, Bool.or_eq_false_iff] at h; exact h.1
  | i + 1, _ :: xs, h => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    exact exprMentionsAny_getD_false names i h.2

private theorem any_take_false {α : Type} (p : α → Bool) :
    ∀ (n : Nat) {xs : List α}, xs.any p = false → (xs.take n).any p = false
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | n + 1, x :: xs, h => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    simp only [List.take_succ_cons, List.any_cons, Bool.or_eq_false_iff]
    exact ⟨h.1, any_take_false p n h.2⟩

private theorem any_drop_false {α : Type} (p : α → Bool) :
    ∀ (n : Nat) {xs : List α}, xs.any p = false → (xs.drop n).any p = false
  | 0, _, h => h
  | _ + 1, [], _ => rfl
  | n + 1, _ :: xs, h => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    exact any_drop_false p n h.2

private theorem exprMentionsAny_natLitToConstructor {env : Env .anon} {names : List (Key .anon)}
    (hin : MemberInertEnv env names) (n : Nat) :
    exprMentionsAny names (natLitToConstructor n) = false := by
  cases n with
  | zero => exact hin.builtinsDisjoint natZeroName (by simp)
  | succ k =>
    simp only [natLitToConstructor, exprMentionsAny, Bool.or_false]
    exact hin.builtinsDisjoint natSuccName (by simp)

private theorem exprMentionsAny_strLitToConstructor {env : Env .anon} {names : List (Key .anon)}
    (hin : MemberInertEnv env names) (s : String) :
    exprMentionsAny names (strLitToConstructor s) = false := by
  have h1 := hin.builtinsDisjoint stringOfListName (by simp)
  have h2 := hin.builtinsDisjoint listNilName (by simp)
  have h3 := hin.builtinsDisjoint listConsName (by simp)
  have h4 := hin.builtinsDisjoint charName (by simp)
  have h5 := hin.builtinsDisjoint charOfNatName (by simp)
  suffices ∀ (cs : List Char),
      exprMentionsAny names (cs.foldr
        (init := .app (.const listNilName [.zero]) (.const charName []))
        fun c e =>
          .app (.app (.app (.const listConsName [.zero]) (.const charName []))
            (.app (.const charOfNatName []) (.lit (.natVal c.toNat)))) e) = false by
    simp only [strLitToConstructor, exprMentionsAny, h1, this s.toList, Bool.false_or]
  intro cs
  induction cs with
  | nil => simp only [List.foldr_nil, exprMentionsAny, h2, h4, Bool.or_self]
  | cons c rest ih =>
    simp only [List.foldr_cons, exprMentionsAny, h3, h4, h5, ih, Bool.or_self]

private theorem natOpResult_cases {c : KKey} {a b : Nat} {r : KExpr}
    (hr : natOpResult c a b = some r) :
    (∃ k, r = .lit (.natVal k)) ∨ r = .const boolTrueName [] ∨ r = .const boolFalseName [] := by
  unfold natOpResult at hr
  by_cases h1 : c = natPredName
  · simp only [h1, ↓reduceIte] at hr; injection hr with hr; exact Or.inl ⟨_, hr.symm⟩
  simp only [h1, ↓reduceIte] at hr
  by_cases h2 : c = natAddName
  · simp only [h2, ↓reduceIte] at hr; injection hr with hr; exact Or.inl ⟨_, hr.symm⟩
  simp only [h2, ↓reduceIte] at hr
  by_cases h3 : c = natSubName
  · simp only [h3, ↓reduceIte] at hr; injection hr with hr; exact Or.inl ⟨_, hr.symm⟩
  simp only [h3, ↓reduceIte] at hr
  by_cases h4 : c = natMulName
  · simp only [h4, ↓reduceIte] at hr; injection hr with hr; exact Or.inl ⟨_, hr.symm⟩
  simp only [h4, ↓reduceIte] at hr
  by_cases h5 : c = natPowName
  · simp only [h5, ↓reduceIte] at hr
    by_cases hb : b > 16777216
    · simp only [hb, ↓reduceIte] at hr; cases hr
    · simp only [hb, ↓reduceIte] at hr; injection hr with hr; exact Or.inl ⟨_, hr.symm⟩
  simp only [h5, ↓reduceIte] at hr
  by_cases h6 : c = natDivName
  · simp only [h6, ↓reduceIte] at hr; injection hr with hr; exact Or.inl ⟨_, hr.symm⟩
  simp only [h6, ↓reduceIte] at hr
  by_cases h7 : c = natModName
  · simp only [h7, ↓reduceIte] at hr; injection hr with hr; exact Or.inl ⟨_, hr.symm⟩
  simp only [h7, ↓reduceIte] at hr
  by_cases h8 : c = natGcdName
  · simp only [h8, ↓reduceIte] at hr; injection hr with hr; exact Or.inl ⟨_, hr.symm⟩
  simp only [h8, ↓reduceIte] at hr
  by_cases h9 : c = natLandName
  · simp only [h9, ↓reduceIte] at hr; injection hr with hr; exact Or.inl ⟨_, hr.symm⟩
  simp only [h9, ↓reduceIte] at hr
  by_cases h10 : c = natLorName
  · simp only [h10, ↓reduceIte] at hr; injection hr with hr; exact Or.inl ⟨_, hr.symm⟩
  simp only [h10, ↓reduceIte] at hr
  by_cases h11 : c = natXorName
  · simp only [h11, ↓reduceIte] at hr; injection hr with hr; exact Or.inl ⟨_, hr.symm⟩
  simp only [h11, ↓reduceIte] at hr
  by_cases h12 : c = natShiftLeftName
  · simp only [h12, ↓reduceIte] at hr; injection hr with hr; exact Or.inl ⟨_, hr.symm⟩
  simp only [h12, ↓reduceIte] at hr
  by_cases h13 : c = natShiftRightName
  · simp only [h13, ↓reduceIte] at hr; injection hr with hr; exact Or.inl ⟨_, hr.symm⟩
  simp only [h13, ↓reduceIte] at hr
  by_cases h14 : c = natBeqName
  · simp only [h14, ↓reduceIte] at hr; injection hr with hr; subst hr
    by_cases hab : a = b
    · simp [hab]
    · simp [hab]
  simp only [h14, ↓reduceIte] at hr
  by_cases h15 : c = natBleName
  · simp only [h15, ↓reduceIte] at hr; injection hr with hr; subst hr
    by_cases hab : a ≤ b
    · simp [hab]
    · simp [hab]
  simp only [h15, ↓reduceIte] at hr; cases hr

private theorem exprMentionsAny_natOpResult {env : Env .anon} {names : List (Key .anon)}
    (hin : MemberInertEnv env names) {c : KKey} {a b : Nat} {r : KExpr}
    (hr : natOpResult c a b = some r) :
    exprMentionsAny names r = false := by
  rcases natOpResult_cases hr with ⟨_, rfl⟩ | rfl | rfl
  · rfl
  · exact hin.builtinsDisjoint boolTrueName (by simp)
  · exact hin.builtinsDisjoint boolFalseName (by simp)

private theorem exprMentionsAny_natAddLit {env : Env .anon} {names : List (Key .anon)}
    (hin : MemberInertEnv env names) {b : KExpr} (hb : exprMentionsAny names b = false) (k : Nat) :
    exprMentionsAny names (natAddLit b k) = false := by
  unfold natAddLit
  split
  · exact hb
  · have hadd := hin.builtinsDisjoint natAddName (by simp)
    simp only [exprMentionsAny, hadd, hb, Bool.or_self]

/-- **Theorem 1 (`hwhnfRed_pres_free` on `PosHeadRed`)**: under `MemberInertEnv env names`,
standard head reduction never introduces a fresh block member constant from a member-free term. -/
theorem hwhnfRed_pres_free_head {env : Env .anon} {names : List (Key .anon)}
    (hin : MemberInertEnv env names) {d : Nat} {e w : KExpr}
    (hred : PosHeadRed env d e w) :
    exprMentionsAny names e = false → exprMentionsAny names w = false := by
  induction hred with
  | refl => exact id
  | trans _ _ ih1 ih2 => exact fun h => ih2 (ih1 h)
  | appFn _ ih =>
    intro h
    simp only [exprMentionsAny, Bool.or_eq_false_iff] at h ⊢
    exact ⟨ih h.1, h.2⟩
  | projArg _ ih => exact ih
  | appArg _ ih =>
    intro h
    simp only [exprMentionsAny, Bool.or_eq_false_iff] at h ⊢
    exact ⟨h.1, ih h.2⟩
  | betaGate _ | beta _ _ =>
    intro h
    simp only [exprMentionsAny, Bool.or_eq_false_iff] at h
    exact exprMentionsAny_instantiate1_false names h.2 _ 0 h.1.2
  | @delta e e' hunf =>
    intro h
    unfold unfoldDefinition at hunf
    cases hfn : e.getAppFn with
    | const n us =>
      rw [hfn] at hunf
      dsimp only at hunf
      cases hf : env.find? n with
      | none => rw [hf] at hunf; cases hunf
      | some ci =>
        rw [hf] at hunf
        cases ci with
        | defnInfo cv val hint =>
          dsimp only at hunf
          split at hunf
          · injection hunf with he'
            subst he'
            rw [exprMentionsAny_mkAppN, exprMentionsAny_instantiateLevelParams,
              (hin.defnFree n cv val hint hf).2, exprMentionsAny_getAppArgs_false names h]
            rfl
          · cases hunf
        | _ => cases hunf
    | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rw [hfn] at hunf; cases hunf
  | @deltaThm n us cv val _ _ _ hf _ _ _ _ _ _ _ _ =>
    intro _
    rw [exprMentionsAny_instantiateLevelParams]
    exact (hin.thmFree n cv val hf).2
  | natLit _ => intro _; exact exprMentionsAny_natLitToConstructor hin _
  | natZeroLit _ | strLitFold _ | natSucc _ _ _ | natPred _ _ _ => intro _; rfl
  | strLit _ => intro _; exact exprMentionsAny_strLitToConstructor hin _
  | natOp _ _ _ _ _ _ hr => intro _; exact exprMentionsAny_natOpResult hin hr
  | @natAddSucc _ _ k _ _ =>
    intro h
    simp only [exprMentionsAny, Bool.or_eq_false_iff] at h
    have hsucc := hin.builtinsDisjoint natSuccName (by simp)
    have hlit := exprMentionsAny_natAddLit hin h.1.2 k
    simp only [exprMentionsAny, hsucc, hlit, Bool.or_self]
  | natAddZero _ _ _ _ =>
    intro h
    simp only [exprMentionsAny, Bool.or_eq_false_iff] at h
    exact h.1.2
  | proj _ _ _ _ _ _ _ _ =>
    intro h
    exact exprMentionsAny_getD_false names _ (exprMentionsAny_getAppArgs_false names h)
  | @iota e c us cv mI rP rules major _ _ _ _ _ rl _ _ hrec _ _ _ _ _ hrl _ _ _ _ _ _ _ _ ihm =>
    intro h
    have hargs := exprMentionsAny_getAppArgs_false names h
    have hmajFree : exprMentionsAny names major = false :=
      ihm (exprMentionsAny_getD_false names mI hargs)
    have hrlMem : rl ∈ rules := List.mem_of_find?_eq_some hrl
    rw [exprMentionsAny_mkAppN, exprMentionsAny_instantiateLevelParams,
      (hin.recRhsFree c cv mI rP rules hrec rl hrlMem).2, List.any_append,
      any_take_false _ rP hargs,
      any_drop_false _ rl.ctorParams (exprMentionsAny_getAppArgs_false names hmajFree)]
    rfl

/-- Combined member-free WHNF transport: given `StoreClosed cS.env`, `MemberInertEnv cS.env ctx.names`,
and `PosHeadRed cS.env d_circ e_raw w_raw` on a member-free `e_raw` with
`e_nest = e_raw.renFV (posLiftRen ctx)`, we obtain both `exprMentionsAny ctx.names w_raw = false`
and `rulesJ.whnf cS.env dep e_nest (w_raw.renFV (posLiftRen ctx)) ∧ PosRel ctx d_circ dep w_raw _`. -/
theorem hwhnfRed_pres_free {cS : Core.ScopedCtx} {ctx : NestCtx .anon}
    {d_circ dep : Nat} {e_raw w_raw e_nest : KExpr}
    (hs : StoreClosed cS.env)
    (hin : MemberInertEnv cS.env ctx.names)
    (hrel : PosRel ctx d_circ dep e_raw e_nest)
    (heq : e_nest = e_raw.renFV (posLiftRen ctx))
    (hfree : exprMentionsAny ctx.names e_raw = false)
    (hred : PosHeadRed cS.env d_circ e_raw w_raw) :
    exprMentionsAny ctx.names w_raw = false ∧
      rulesJ.whnf cS.env dep e_nest (w_raw.renFV (posLiftRen ctx)) ∧
      PosRel ctx d_circ dep w_raw (w_raw.renFV (posLiftRen ctx)) := by
  have hwFree := hwhnfRed_pres_free_head hin hred hfree
  exact ⟨hwFree, hwhnfRed_lift_free hs hrel heq hred.toRed hwFree⟩

private theorem strLitToConstructor_getAppFn (s : String) :
    (strLitToConstructor (md := .anon) s).getAppFn = .const stringOfListName [] := rfl

/-- Free variables are inert under `PosHeadRed`. -/
theorem PosHeadRed.inert_fvar {env : Env .anon} {d i : Nat} {ty w : KExpr}
    (h : PosHeadRed env d (.fvar i ty) w) : w = .fvar i ty := by
  suffices ∀ {e w}, PosHeadRed env d e w → e = .fvar i ty → w = .fvar i ty from this h rfl
  intro e w h
  induction h with
  | refl => intro he; exact he
  | trans _ _ ih1 ih2 => intro he; exact ih2 (ih1 he)
  | delta hunf =>
    intro he; subst he
    simp [unfoldDefinition, Expr.getAppFn] at hunf
  | iota hfn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    intro he; subst he
    simp [Expr.getAppFn] at hfn
  | strLitFold _ =>
    intro he
    have hfn := congrArg Expr.getAppFn he
    rw [strLitToConstructor_getAppFn] at hfn
    simp [Expr.getAppFn] at hfn
  | appFn _ | projArg _ | appArg _ | betaGate _ | beta _ _ | deltaThm _ _ _ _ _ _ _ _ _
  | natLit _ | natZeroLit _ | strLit _ | natSucc _ _ _ | natPred _ _ _ | natOp _ _ _ _ _ _ _
  | natAddSucc _ _ | natAddZero _ _ _ _ | proj _ _ _ _ _ _ _ _ => intro he; cases he

/-- A member former applied only to free variables is inert under `PosHeadRed` when
`MemberInertEnv env names` holds. -/
theorem PosHeadRed.inert_member_app {env : Env .anon} {names : List (Key .anon)}
    (hin : MemberInertEnv env names) {d : Nat} {m : KKey} {us : List Level} {ps : List KExpr}
    {w : KExpr}
    (hm : m ∈ names)
    (hps : ∀ x ∈ ps, ∃ j t, x = .fvar j t)
    (h : PosHeadRed env d (Expr.mkAppN (.const m us) ps) w) :
    w = Expr.mkAppN (.const m us) ps := by
  suffices ∀ {e w}, PosHeadRed env d e w →
      ∀ {ps : List KExpr}, (∀ x ∈ ps, ∃ j t, x = .fvar j t) →
      e = Expr.mkAppN (.const m us) ps → w = Expr.mkAppN (.const m us) ps from
    this h hps rfl
  intro e w h
  induction h with
  | refl => intro _ _ he; exact he
  | trans _ _ ih1 ih2 => intro ps hps he; exact ih2 hps (ih1 hps he)
  | @appFn f f' a _ ih =>
    intro ps hps he
    cases ps using List.reverseRecOn with
    | nil => simp [Expr.mkAppN] at he
    | append_singleton xs x =>
      rw [mkAppN_snoc_whnf] at he
      injection he with hf ha
      have hxs : ∀ y ∈ xs, ∃ j t, y = .fvar j t := fun y hy => hps y (by simp [hy])
      have hf' := ih hxs hf
      rw [mkAppN_snoc_whnf, hf', ha]
  | @appArg f a a' harg _ =>
    intro ps hps he
    cases ps using List.reverseRecOn with
    | nil => simp [Expr.mkAppN] at he
    | append_singleton xs x =>
      rw [mkAppN_snoc_whnf] at he
      injection he with hf ha
      obtain ⟨j, t, rfl⟩ := hps x (by simp)
      subst ha
      have ha' := harg.inert_fvar
      rw [mkAppN_snoc_whnf, hf, ha']
  | @delta e₀ e' hunf =>
    intro ps _ he
    have hfn : e₀.getAppFn = .const m us := by rw [he, Expr.getAppFn_mkAppN]; rfl
    unfold unfoldDefinition at hunf
    rw [hfn] at hunf
    dsimp only at hunf
    obtain ⟨cv, caps, hind⟩ := hin.memInd m hm
    rw [hind] at hunf
    cases hunf
  | deltaThm hf _ _ _ _ _ _ _ _ =>
    intro ps _ he
    have ⟨hc, _, _⟩ := mkAppN_const_inj_whnf (ps₁ := []) he
    obtain ⟨_, _, hind⟩ := hin.memInd m hm
    rw [hc] at hf
    rw [hind] at hf; cases hf
  | natZeroLit _ =>
    intro ps _ he
    have ⟨hc, _, _⟩ := mkAppN_const_inj_whnf (ps₁ := []) he
    subst hc
    have hdisj := hin.builtinsDisjoint natZeroName (by simp)
    have hmem : names.contains natZeroName = true := List.contains_iff_mem.mpr hm
    rw [hmem] at hdisj; cases hdisj
  | strLitFold _ =>
    intro ps _ he
    have hfn := congrArg Expr.getAppFn he
    rw [strLitToConstructor_getAppFn, Expr.getAppFn_mkAppN] at hfn
    simp only [Expr.getAppFn, Expr.const.injEq] at hfn
    have hdisj := hin.builtinsDisjoint stringOfListName (by simp)
    have hmem : names.contains stringOfListName = true :=
      List.contains_iff_mem.mpr (hfn.1 ▸ hm)
    rw [hmem] at hdisj; cases hdisj
  | natSucc _ _ _ =>
    intro ps _ he
    have hfn := congrArg Expr.getAppFn he
    rw [Expr.getAppFn_mkAppN] at hfn
    simp only [Expr.getAppFn, Expr.const.injEq] at hfn
    have hdisj := hin.builtinsDisjoint natSuccName (by simp)
    have hmem : names.contains natSuccName = true :=
      List.contains_iff_mem.mpr (hfn.1 ▸ hm)
    rw [hmem] at hdisj; cases hdisj
  | natPred _ _ _ =>
    intro ps _ he
    have hfn := congrArg Expr.getAppFn he
    rw [Expr.getAppFn_mkAppN] at hfn
    simp only [Expr.getAppFn, Expr.const.injEq] at hfn
    have hdisj := hin.builtinsDisjoint natPredName (by simp)
    have hmem : names.contains natPredName = true :=
      List.contains_iff_mem.mpr (hfn.1 ▸ hm)
    rw [hmem] at hdisj; cases hdisj
  | natOp hmemBin _ _ _ _ _ _ =>
    intro ps _ he
    have hfn := congrArg Expr.getAppFn he
    rw [Expr.getAppFn_mkAppN] at hfn
    simp only [Expr.getAppFn, Expr.const.injEq] at hfn
    have hdisj := hin.builtinsDisjoint _ (List.mem_append_right _ hmemBin)
    have hmem' : names.contains _ = true :=
      List.contains_iff_mem.mpr (hfn.1 ▸ hm)
    rw [hmem'] at hdisj; cases hdisj
  | natAddSucc _ _ | natAddZero _ _ _ _ =>
    intro ps _ he
    have hfn := congrArg Expr.getAppFn he
    rw [Expr.getAppFn_mkAppN] at hfn
    simp only [Expr.getAppFn, Expr.const.injEq] at hfn
    have hdisj := hin.builtinsDisjoint natAddName (by simp)
    have hmem : names.contains natAddName = true :=
      List.contains_iff_mem.mpr (hfn.1 ▸ hm)
    rw [hmem] at hdisj; cases hdisj
  | iota hfn hrec _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    intro ps _ he
    rw [he, Expr.getAppFn_mkAppN] at hfn
    simp only [Expr.getAppFn, Expr.const.injEq] at hfn
    obtain ⟨_, _, hind⟩ := hin.memInd m hm
    rw [hfn.1] at hind
    rw [hind] at hrec; cases hrec
  | betaGate _ | beta _ _ =>
    intro ps _ he
    have hfn := congrArg Expr.getAppFn he
    rw [Expr.getAppFn_mkAppN] at hfn
    simp [Expr.getAppFn] at hfn
  | projArg _ | proj _ _ _ _ _ _ _ _ =>
    intro ps _ he
    exact absurd he.symm (mkAppN_const_ne_proj _ _ _ _ _ _)
  | natLit _ | strLit _ =>
    intro ps _ he
    exact absurd he.symm (mkAppN_const_ne_lit _ _ _ _)

/-! ## Section 4: `whnfTransportMentioning` across `PosRelExact` / `PosRel` -/

/-- Target-side typing/certificate transport obligations for the 3 typed rules of `PosHeadRed`
(`beta`, `proj`, `iota`). Vacuous for any reduction built from the 17 untyped rules
(`refl`, `trans`, `appFn`, `projArg`, `appArg`, `betaGate`, `delta`, `deltaThm`, `nat*`, `str*`). -/
structure PosTargetCerts (env : Env .anon) (ctx : NestCtx .anon) (d_circ dep : Nat) : Prop where
  betaCert : ∀ {ty₁ ty₂ a₁ a₂ ta₁ : KExpr},
    PosRelExact ctx ty₁ ty₂ → PosRelExact ctx a₁ a₂ →
    Infer env .io d_circ a₁ ta₁ → DefEq env d_circ ta₁ ty₁ →
    ∃ ta₂, Infer env .io dep a₂ ta₂ ∧ DefEq env dep ta₂ ty₂
  projCert : ∀ {cvC : ConstantVal .anon} {us : List Level} {args₁ args₂ : List KExpr},
    List.Forall₂ (PosRelExact ctx) args₁ args₂ →
    Certs env d_circ true (cvC.type.instantiateLevelParams cvC.levelParams us) args₁ →
    Certs env dep true (cvC.type.instantiateLevelParams cvC.levelParams us) args₂
  iotaCert : ∀ {c cj : KKey} {us usj : List Level} {cv cvj : ConstantVal .anon}
      {mI rP cnP cnF : Nat} {rules : List (RecRule .anon)} {rl : RecRule .anon}
      {args₁ args₂ margs₁ margs₂ : List KExpr} {major₁ major₂ residual₁ : KExpr},
    env.find? c = some (.recInfo cv mI rP rules) →
    env.find? cj = some (.ctorInfo cvj cnP cnF) →
    rules.find? (fun r' => r'.ctor == cj) = some rl →
    List.Forall₂ (PosRelExact ctx) args₁ args₂ →
    List.Forall₂ (PosRelExact ctx) margs₁ margs₂ →
    major₁ = Expr.mkAppN (.const cj usj) margs₁ →
    major₂ = Expr.mkAppN (.const cj usj) margs₂ →
    (∀ φ, Level.EvalEqList φ usj
      (recFireComparands rl cv.levelParams us cvj.levelParams args₁ rP).1) →
    (rl.compareParams = true →
      DefEqList env d_circ (margs₁.take rl.ctorParams)
        (recFireComparands rl cv.levelParams us cvj.levelParams args₁ rP).2) →
    Certs env d_circ true (cv.type.instantiateLevelParams cv.levelParams us)
      (args₁.take mI ++ [major₁]) →
    Certs env d_circ true (cvj.type.instantiateLevelParams cvj.levelParams usj) margs₁ →
    (mI ≠ rP →
      piResidual (cvj.type.instantiateLevelParams cvj.levelParams usj) margs₁ = some residual₁) →
    (mI ≠ rP →
      DefEqList env d_circ (residual₁.getAppArgs.drop rl.ctorParams)
        ((args₁.take mI).drop rP)) →
    (∀ φ, Level.EvalEqList φ usj
      (recFireComparands rl cv.levelParams us cvj.levelParams args₂ rP).1) ∧
    (rl.compareParams = true →
      DefEqList env dep (margs₂.take rl.ctorParams)
        (recFireComparands rl cv.levelParams us cvj.levelParams args₂ rP).2) ∧
    Certs env dep true (cv.type.instantiateLevelParams cv.levelParams us)
      (args₂.take mI ++ [major₂]) ∧
    Certs env dep true (cvj.type.instantiateLevelParams cvj.levelParams usj) margs₂ ∧
    ∃ residual₂,
      (mI ≠ rP →
        piResidual (cvj.type.instantiateLevelParams cvj.levelParams usj) margs₂ = some residual₂) ∧
      (mI ≠ rP →
        DefEqList env dep (residual₂.getAppArgs.drop rl.ctorParams)
          ((args₂.take mI).drop rP))

private theorem posRelExact_natLitToConstructor {env : Env .anon} {ctx : NestCtx .anon}
    (hin : MemberInertEnv env ctx.names) (n : Nat) :
    PosRelExact ctx (natLitToConstructor n) (natLitToConstructor n) := by
  cases n with
  | zero => exact .const (hin.builtinsDisjoint natZeroName (by simp))
  | succ k => exact .app (.const (hin.builtinsDisjoint natSuccName (by simp))) .lit

private theorem posRelExact_strLitToConstructor {env : Env .anon} {ctx : NestCtx .anon}
    (hin : MemberInertEnv env ctx.names) (s : String) :
    PosRelExact ctx (strLitToConstructor s) (strLitToConstructor s) := by
  have h1 := hin.builtinsDisjoint stringOfListName (by simp)
  have h2 := hin.builtinsDisjoint listNilName (by simp)
  have h3 := hin.builtinsDisjoint listConsName (by simp)
  have h4 := hin.builtinsDisjoint charName (by simp)
  have h5 := hin.builtinsDisjoint charOfNatName (by simp)
  apply PosRelExact.app (.const h1)
  induction s.toList with
  | nil => exact .app (.const h2) (.const h4)
  | cons c rest ih =>
    exact .app (.app (.app (.const h3) (.const h4)) (.app (.const h5) .lit)) ih

private theorem posRelExact_natOpResult {env : Env .anon} {ctx : NestCtx .anon}
    (hin : MemberInertEnv env ctx.names) {c : KKey} {a b : Nat} {r : KExpr}
    (hr : natOpResult c a b = some r) :
    PosRelExact ctx r r := by
  rcases natOpResult_cases hr with ⟨_, rfl⟩ | rfl | rfl
  · exact .lit
  · exact .const (hin.builtinsDisjoint boolTrueName (by simp))
  · exact .const (hin.builtinsDisjoint boolFalseName (by simp))

private theorem posRelExact_natAddLit {env : Env .anon} {ctx : NestCtx .anon}
    (hin : MemberInertEnv env ctx.names) {b₁ b₂ : KExpr}
    (hb : PosRelExact ctx b₁ b₂) (k : Nat) :
    PosRelExact ctx (natAddLit b₁ k) (natAddLit b₂ k) := by
  unfold natAddLit
  split
  · exact hb
  · exact .app (.app (.const (hin.builtinsDisjoint natAddName (by simp))) hb) .lit

theorem PosRelExact.eq_of_closed_free {ctx : NestCtx .anon} {e₁ e₂ : KExpr}
    (hr : PosRelExact ctx e₁ e₂) :
    e₁.hasFvar = false → exprMentionsAny ctx.names e₁ = false → e₂ = e₁ := by
  induction hr with
  | bvar | sort | const _ | lit => intro _ _; rfl
  | fvarParam _ | fvarBinder _ => intro hfv _; simp [Expr.hasFvar] at hfv
  | @fvarHole m _ _ _ hm _ _ _ =>
    intro _ hfree
    rw [exprMentionsAny_mkAppN] at hfree
    simp [exprMentionsAny, List.getElem_mem hm] at hfree
  | app _ _ ihf iha =>
    intro hfv hfree
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [exprMentionsAny, Bool.or_eq_false_iff] at hfree
    rw [ihf hfv.1 hfree.1, iha hfv.2 hfree.2]
  | lam _ _ iht ihb =>
    intro hfv hfree
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [exprMentionsAny, Bool.or_eq_false_iff] at hfree
    rw [iht hfv.1 hfree.1, ihb hfv.2 hfree.2]
  | forallE _ _ iht ihb =>
    intro hfv hfree
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [exprMentionsAny, Bool.or_eq_false_iff] at hfree
    rw [iht hfv.1 hfree.1, ihb hfv.2 hfree.2]
  | letE _ _ _ iht ihv ihb =>
    intro hfv hfree
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [exprMentionsAny, Bool.or_eq_false_iff] at hfree
    rw [iht hfv.1.1 hfree.1.1, ihv hfv.1.2 hfree.1.2, ihb hfv.2 hfree.2]
  | proj _ ihs =>
    intro hfv hfree
    rw [ihs hfv hfree]

private theorem hasFvar_strLitToConstructor (s : String) :
    (strLitToConstructor (md := .anon) s).hasFvar = false := by
  suffices ∀ (cs : List Char),
      (cs.foldr
        (init := (Expr.app (.const listNilName [.zero]) (.const charName []) : KExpr))
        fun c e =>
          Expr.app (Expr.app (Expr.app (.const listConsName [.zero]) (.const charName []))
            (Expr.app (.const charOfNatName []) (.lit (.natVal c.toNat)))) e).hasFvar = false by
    simp only [strLitToConstructor, Expr.hasFvar, this s.toList, Bool.or_self]
  intro cs
  induction cs with
  | nil => rfl
  | cons _ _ ih => simp only [List.foldr_cons, Expr.hasFvar, ih, Bool.or_self]

private theorem posRelExact_strLitToConstructor_inv {env : Env .anon} {ctx : NestCtx .anon}
    (hin : MemberInertEnv env ctx.names) (s : String) {e₂ : KExpr}
    (hr : PosRelExact ctx (strLitToConstructor s) e₂) :
    e₂ = strLitToConstructor s :=
  hr.eq_of_closed_free (hasFvar_strLitToConstructor s) (exprMentionsAny_strLitToConstructor hin s)

private theorem expr_eq_mkAppN_getAppFn_getAppArgs :
    ∀ (e : KExpr), e = Expr.mkAppN e.getAppFn e.getAppArgs
  | .app f a => by
    simp only [Expr.getAppFn, Expr.getAppArgs]
    rw [mkAppN_snoc_whnf, ← expr_eq_mkAppN_getAppFn_getAppArgs f]
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lam _ _ _ | .forallE _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ => rfl

/-- **Theorem 2 (`whnfTransportMentioning` on `PosHeadRed`)**: transports any `PosHeadRed`
derivation across `PosRelExact ctx`, constructing `w_nest` with `rulesJ.whnf cS.env dep e_nest w_nest`
and `PosRelExact ctx w_raw w_nest`. -/
theorem whnfTransportMentioning_exact {env : Env .anon} {ctx : NestCtx .anon}
    {d_circ dep : Nat}
    (hin : MemberInertEnv env ctx.names)
    (hcerts : PosTargetCerts env ctx d_circ dep)
    {e_raw w_raw : KExpr}
    (hred : PosHeadRed env d_circ e_raw w_raw) :
    ∀ {e_nest : KExpr}, PosRelExact ctx e_raw e_nest →
      ∃ w_nest, Red env dep e_nest w_nest ∧ PosRelExact ctx w_raw w_nest := by
  induction hred with
  | refl =>
    intro e_nest hrel
    exact ⟨e_nest, .refl, hrel⟩
  | trans _ _ ih1 ih2 =>
    intro e_nest hrel
    obtain ⟨w₂, hr1, hrel2⟩ := ih1 hrel
    obtain ⟨w₃, hr2, hrel3⟩ := ih2 hrel2
    exact ⟨w₃, .trans hr1 hr2, hrel3⟩
  | @appFn f f' a hrf ih =>
    intro e_nest hrel
    generalize he : Expr.app f a = e₁ at hrel
    cases hrel with
    | app hf ha =>
      cases he
      obtain ⟨f₂', hrf', hrelf'⟩ := ih hf
      exact ⟨.app f₂' _, .appFn hrf', .app hrelf' ha⟩
    | @fvarHole m us ps ty hm hus hps hps_fvar =>
      cases ps using List.reverseRecOn with
      | nil => simp [Expr.mkAppN] at he
      | append_singleton xs x =>
        rw [mkAppN_snoc_whnf] at he
        injection he with hf ha
        have hxs : ∀ y ∈ xs, ∃ j t, y = .fvar j t := by
          intro y hy
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
          have hj' : j < ctx.nP := by
            have hlen : xs.length + 1 = ctx.nP := by simpa using hps
            omega
          obtain ⟨t, ht⟩ := hps_fvar j hj'
          refine ⟨j, t, ?_⟩
          have : (xs ++ [x])[j]'(hps.symm ▸ hj') = xs[j]'hj := List.getElem_append_left hj
          rw [← this, ht]
        subst hf
        have hfix := hrf.inert_member_app hin (List.getElem_mem hm) hxs
        subst hfix; subst ha
        rw [← mkAppN_snoc_whnf]
        exact ⟨.fvar (ctx.nP + m) ty, .refl, .fvarHole hm hus hps hps_fvar⟩
    | bvar | fvarParam _ | fvarBinder _ | sort | const _ | lam _ _ | forallE _ _ | letE _ _ _
    | lit | proj _ => cases he
  | projArg _ ih =>
    intro e_nest hrel
    obtain ⟨s₂, rfl, hs⟩ := hrel.inv_proj_left
    obtain ⟨s₂', hrs', hrels'⟩ := ih hs
    exact ⟨.proj _ _ s₂', .projArg hrs', .proj hrels'⟩
  | @appArg f a a' hra ih =>
    intro e_nest hrel
    generalize he : Expr.app f a = e₁ at hrel
    cases hrel with
    | app hf ha =>
      cases he
      obtain ⟨a₂', hra', hrela'⟩ := ih ha
      exact ⟨.app _ a₂', .appArg hra', .app hf hrela'⟩
    | @fvarHole m us ps ty hm hus hps hps_fvar =>
      cases ps using List.reverseRecOn with
      | nil => simp [Expr.mkAppN] at he
      | append_singleton xs x =>
        rw [mkAppN_snoc_whnf] at he
        injection he with hf ha
        have hxlen : xs.length < ctx.nP := by
          have hlen : xs.length + 1 = ctx.nP := by simpa using hps
          omega
        obtain ⟨t, ht⟩ := hps_fvar xs.length hxlen
        have hxeq : x = .fvar xs.length t := by
          have : (xs ++ [x])[xs.length]'(hps.symm ▸ hxlen) = x := by simp
          rw [← this, ht]
        subst ha
        rw [hxeq] at hra
        have hfix := hra.inert_fvar
        rw [← hxeq] at hfix
        subst hfix; subst hf
        rw [← mkAppN_snoc_whnf]
        exact ⟨.fvar (ctx.nP + m) ty, .refl, .fvarHole hm hus hps hps_fvar⟩
    | bvar | fvarParam _ | fvarBinder _ | sort | const _ | lam _ _ | forallE _ _ | letE _ _ _
    | lit | proj _ => cases he
  | @betaGate ty body a mb hmb =>
    intro e_nest hrel
    generalize he : Expr.app (.lam ty body mb) a = e₁ at hrel
    cases hrel with
    | app hf ha =>
      cases he
      obtain ⟨ty₂, body₂, rfl, _, hb⟩ := hf.inv_lam_left
      exact ⟨body₂.instantiate1 _, .betaGate hmb, hb.instantiate1 ha 0⟩
    | fvarHole =>
      have hfn := congrArg Expr.getAppFn he
      rw [Expr.getAppFn_mkAppN] at hfn
      simp [Expr.getAppFn] at hfn
    | bvar | fvarParam _ | fvarBinder _ | sort | const _ | lam _ _ | forallE _ _ | letE _ _ _
    | lit | proj _ => cases he
  | @beta ty body a ta mb hinf hdeq =>
    intro e_nest hrel
    generalize he : Expr.app (.lam ty body mb) a = e₁ at hrel
    cases hrel with
    | app hf ha =>
      cases he
      obtain ⟨ty₂, body₂, rfl, ht, hb⟩ := hf.inv_lam_left
      obtain ⟨ta₂, hinf₂, hdeq₂⟩ := hcerts.betaCert ht ha hinf hdeq
      exact ⟨body₂.instantiate1 _, .beta hinf₂ hdeq₂, hb.instantiate1 ha 0⟩
    | fvarHole =>
      have hfn := congrArg Expr.getAppFn he
      rw [Expr.getAppFn_mkAppN] at hfn
      simp [Expr.getAppFn] at hfn
    | bvar | fvarParam _ | fvarBinder _ | sort | const _ | lam _ _ | forallE _ _ | letE _ _ _
    | lit | proj _ => cases he
  | @delta e e' hunf =>
    intro e_nest hrel
    unfold unfoldDefinition at hunf
    cases hfn : e.getAppFn with
    | const n us =>
      rw [hfn] at hunf
      dsimp only at hunf
      cases hf : env.find? n with
      | none => rw [hf] at hunf; cases hunf
      | some ci =>
        rw [hf] at hunf
        cases ci with
        | defnInfo cv val hint =>
          dsimp only at hunf
          split at hunf
          · next hlen =>
            injection hunf with he'
            subst he'
            have hnotMem := hin.notMem_of_defn hf
            have heq : e = Expr.mkAppN (.const n us) e.getAppArgs := by
              conv => lhs; rw [expr_eq_mkAppN_getAppFn_getAppArgs e, hfn]
            rw [heq] at hrel
            obtain ⟨args₂, rfl, hfor⟩ := hrel.inv_mkAppN_const_nonMember hnotMem e.getAppArgs
            have hunf₂ : unfoldDefinition env (Expr.mkAppN (.const n us) args₂) =
                some (Expr.mkAppN (val.instantiateLevelParams cv.levelParams us) args₂) := by
              unfold unfoldDefinition
              rw [Expr.getAppFn_mkAppN, Expr.getAppArgs_mkAppN]
              simp [Expr.getAppFn, Expr.getAppArgs, hf, hlen]
            have hvalRel : PosRelExact ctx (val.instantiateLevelParams cv.levelParams us)
                (val.instantiateLevelParams cv.levelParams us) := by
              obtain ⟨hfv, hfree⟩ := hin.defnFree n cv val hint hf
              exact PosRelExact.of_closed_free
                (hasFvar_instantiateLevelParams cv.levelParams us hfv)
                (by rw [exprMentionsAny_instantiateLevelParams]; exact hfree)
            exact ⟨_, .delta hunf₂, hvalRel.mkAppN hfor⟩
          · cases hunf
        | _ => cases hunf
    | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rw [hfn] at hunf; cases hunf
  | @deltaThm n us cv val vt s u hf hl hfv hlb hi hd hit hs hz =>
    intro e_nest hrel
    have hnotMem := hin.notMem_of_thm hf
    rw [hrel.inv_const_nonMember hnotMem]
    have hvalRel : PosRelExact ctx (val.instantiateLevelParams cv.levelParams us)
        (val.instantiateLevelParams cv.levelParams us) := by
      obtain ⟨hfv', hfree⟩ := hin.thmFree n cv val hf
      exact PosRelExact.of_closed_free
        (hasFvar_instantiateLevelParams cv.levelParams us hfv')
        (by rw [exprMentionsAny_instantiateLevelParams]; exact hfree)
    exact ⟨_, .deltaThm hf hl hfv hlb hi hd hit hs hz, hvalRel⟩
  | natLit hsup =>
    intro e_nest hrel
    rw [hrel.inv_lit_left]
    exact ⟨_, .natLit hsup, posRelExact_natLitToConstructor hin _⟩
  | natZeroLit hsup =>
    intro e_nest hrel
    rw [hrel.inv_const_nonMember (hin.builtinsDisjoint natZeroName (by simp))]
    exact ⟨_, .natZeroLit hsup, .lit⟩
  | strLit hsup =>
    intro e_nest hrel
    rw [hrel.inv_lit_left]
    exact ⟨_, .strLit hsup, posRelExact_strLitToConstructor hin _⟩
  | @strLitFold s hsup =>
    intro e_nest hrel
    rw [posRelExact_strLitToConstructor_inv hin s hrel]
    exact ⟨_, .strLitFold hsup, .lit⟩
  | natSucc hsup _ hlit ih =>
    intro e_nest hrel
    obtain ⟨args₂, rfl, hfor⟩ :=
      hrel.inv_mkAppN_const_nonMember (hin.builtinsDisjoint natSuccName (by simp)) [_]
    cases hfor with
    | cons ha hnil =>
      cases hnil
      obtain ⟨w₂, hrw, hrelw⟩ := ih ha
      have hlit₂ := hrelw.rawNatLit?_eq (hin.builtinsDisjoint natZeroName (by simp)) hlit
      exact ⟨_, .natSucc hsup hrw hlit₂, .lit⟩
  | natPred hsup _ hlit ih =>
    intro e_nest hrel
    obtain ⟨args₂, rfl, hfor⟩ :=
      hrel.inv_mkAppN_const_nonMember (hin.builtinsDisjoint natPredName (by simp)) [_]
    cases hfor with
    | cons ha hnil =>
      cases hnil
      obtain ⟨w₂, hrw, hrelw⟩ := ih ha
      have hlit₂ := hrelw.rawNatLit?_eq (hin.builtinsDisjoint natZeroName (by simp)) hlit
      exact ⟨_, .natPred hsup hrw hlit₂, .lit⟩
  | @natOp c a wa b wb r n₁ n₂ hmemBin hst _ hla _ hlb hres iha ihb =>
    intro e_nest hrel
    obtain ⟨args₂, rfl, hfor⟩ :=
      hrel.inv_mkAppN_const_nonMember (hin.builtinsDisjoint c (List.mem_append_right _ hmemBin)) [a, b]
    cases hfor with
    | cons ha hfor =>
      cases hfor with
      | cons hb hnil =>
        cases hnil
        obtain ⟨wa₂, hrwa, hrelwa⟩ := iha ha
        obtain ⟨wb₂, hrwb, hrelwb⟩ := ihb hb
        have hla₂ := hrelwa.rawNatLit?_eq (hin.builtinsDisjoint natZeroName (by simp)) hla
        have hlb₂ := hrelwb.rawNatLit?_eq (hin.builtinsDisjoint natZeroName (by simp)) hlb
        exact ⟨r, .natOp hmemBin hst hrwa hla₂ hrwb hlb₂ hres, posRelExact_natOpResult hin hres⟩
  | @natAddSucc us b k hsup hty =>
    intro e_nest hrel
    obtain ⟨args₂, rfl, hfor⟩ :=
      hrel.inv_mkAppN_const_nonMember (hin.builtinsDisjoint natAddName (by simp)) [b, .lit (.natVal (k + 1))]
    cases hfor with
    | cons hb hfor =>
      cases hfor with
      | cons hl hnil =>
        cases hnil
        rw [hl.inv_lit_left]
        exact ⟨_, .natAddSucc hsup hty,
          .app (.const (hin.builtinsDisjoint natSuccName (by simp)))
            (posRelExact_natAddLit hin hb k)⟩
  | @natAddZero us b a w hsup hty _ hlit ih =>
    intro e_nest hrel
    obtain ⟨args₂, rfl, hfor⟩ :=
      hrel.inv_mkAppN_const_nonMember (hin.builtinsDisjoint natAddName (by simp)) [b, a]
    cases hfor with
    | cons hb hfor =>
      cases hfor with
      | cons ha hnil =>
        cases hnil
        obtain ⟨w₂, hrw, hrelw⟩ := ih ha
        have hlit₂ := hrelw.rawNatLit?_eq (hin.builtinsDisjoint natZeroName (by simp)) hlit
        exact ⟨_, .natAddZero hsup hty hrw hlit₂, hb⟩
  | @proj sn i e entry us cvC nP nF hp hfn hi hlen hl hfire hc hcert =>
    intro e_nest hrel
    obtain ⟨s₂, rfl, hs⟩ := hrel.inv_proj_left
    have hnotMem := hin.notMem_of_ctor hc
    have heq : e = Expr.mkAppN (.const entry.ctor us) e.getAppArgs := by
      conv => lhs; rw [expr_eq_mkAppN_getAppFn_getAppArgs e, hfn]
    rw [heq] at hs
    obtain ⟨args₂, rfl, hfor⟩ := hs.inv_mkAppN_const_nonMember hnotMem e.getAppArgs
    have hfn₂ : (Expr.mkAppN (.const entry.ctor us) args₂).getAppFn = .const entry.ctor us := by
      rw [Expr.getAppFn_mkAppN]; rfl
    have hargs₂ : (Expr.mkAppN (.const entry.ctor us) args₂).getAppArgs = args₂ := by
      rw [Expr.getAppArgs_mkAppN]; rfl
    have hcert₂ := hcerts.projCert hfor hcert
    refine ⟨args₂.getD (entry.numParams + i) (.bvar 0), ?_, forall₂_getD_whnf _ hfor⟩
    have hstep := Red.proj hp hfn₂ hi (by rw [hargs₂, ← hfor.length_eq]; exact hlen) hl hfire hc
      (by rw [hargs₂]; exact hcert₂)
    simpa [hargs₂] using hstep
  | @iota e c us cv mI rP rules major cj usj cvj cnP cnF rl residual
      hfn hrec hlen hl hmaj hmfn hc hrl hmlen hfire hlv hpar hc1 hc2 hres hidx ihm =>
    intro e_nest hrel
    have hnotMemC := hin.notMem_of_rec hrec
    have hnotMemCj := hin.notMem_of_ctor hc
    have heq : e = Expr.mkAppN (.const c us) e.getAppArgs := by
      conv => lhs; rw [expr_eq_mkAppN_getAppFn_getAppArgs e, hfn]
    rw [heq] at hrel
    obtain ⟨args₂, rfl, hfor⟩ := hrel.inv_mkAppN_const_nonMember hnotMemC e.getAppArgs
    have hmRel := forall₂_getD_whnf mI hfor
    obtain ⟨major₂, hrmaj₂, hrelmaj⟩ := ihm hmRel
    have hmajEq : major = Expr.mkAppN (.const cj usj) major.getAppArgs := by
      conv => lhs; rw [expr_eq_mkAppN_getAppFn_getAppArgs major, hmfn]
    rw [hmajEq] at hrelmaj
    obtain ⟨margs₂, rfl, hform⟩ := hrelmaj.inv_mkAppN_const_nonMember hnotMemCj major.getAppArgs
    obtain ⟨hlv₂, hpar₂, hc1₂, hc2₂, residual₂, hres₂, hidx₂⟩ :=
      hcerts.iotaCert hrec hc hrl hfor hform hmajEq rfl hlv hpar hc1 hc2 hres hidx
    have hfn₂ : (Expr.mkAppN (.const c us) args₂).getAppFn = .const c us := by
      rw [Expr.getAppFn_mkAppN]; rfl
    have hargs₂ : (Expr.mkAppN (.const c us) args₂).getAppArgs = args₂ := by
      rw [Expr.getAppArgs_mkAppN]; rfl
    have hmfn₂ : (Expr.mkAppN (.const cj usj) margs₂).getAppFn = .const cj usj := by
      rw [Expr.getAppFn_mkAppN]; rfl
    have hmargs₂ : (Expr.mkAppN (.const cj usj) margs₂).getAppArgs = margs₂ := by
      rw [Expr.getAppArgs_mkAppN]; rfl
    have hstep := Red.iota hfn₂ hrec (by rw [hargs₂, ← hfor.length_eq]; exact hlen) hl
      (by rw [hargs₂]; exact hrmaj₂) hmfn₂ hc hrl
      (by rw [hmargs₂, ← hform.length_eq]; exact hmlen) hfire
      (by rw [hargs₂]; exact hlv₂)
      (by rw [hargs₂, hmargs₂]; exact hpar₂)
      (by rw [hargs₂]; exact hc1₂)
      (by rw [hmargs₂]; exact hc2₂)
      (by rw [hmargs₂]; exact hres₂)
      (by rw [hargs₂]; exact hidx₂)
    rw [hargs₂, hmargs₂] at hstep
    have hrlMem : rl ∈ rules := List.mem_of_find?_eq_some hrl
    have hrhsRel : PosRelExact ctx (rl.rhs.instantiateLevelParams cv.levelParams us)
        (rl.rhs.instantiateLevelParams cv.levelParams us) := by
      obtain ⟨hfv, hfree⟩ := hin.recRhsFree c cv mI rP rules hrec rl hrlMem
      exact PosRelExact.of_closed_free
        (hasFvar_instantiateLevelParams cv.levelParams us hfv)
        (by rw [exprMentionsAny_instantiateLevelParams]; exact hfree)
    exact ⟨_, hstep,
      hrhsRel.mkAppN (forall₂_append_whnf (forall₂_take_whnf rP hfor)
        (forall₂_drop_whnf rl.ctorParams hform))⟩

/-- `PosRel` + `rulesJ.whnf` wrapper for `whnfTransportMentioning_exact`. -/
theorem whnfTransportMentioning_head {cS : Core.ScopedCtx} {ctx : NestCtx .anon}
    {d_circ dep : Nat} {e_raw w_raw e_nest : KExpr}
    (hin : MemberInertEnv cS.env ctx.names)
    (hcerts : PosTargetCerts cS.env ctx d_circ dep)
    (hnp : ctx.nP ≤ d_circ)
    (hdep : d_circ + ctx.names.length = dep)
    (hrel : PosRelExact ctx e_raw e_nest)
    (hred : PosHeadRed cS.env d_circ e_raw w_raw) :
    ∃ w_nest, rulesJ.whnf cS.env dep e_nest w_nest ∧
      PosRel ctx d_circ dep w_raw w_nest := by
  obtain ⟨w_nest, hr, hrel'⟩ := whnfTransportMentioning_exact hin hcerts hred hrel
  exact ⟨w_nest, hr, hnp, hdep, hrel'.toPosRelExpr⟩

/-- `oracleOps T` adapter for `whnfTransportMentioning_head` when `T.wh` agrees with the
transported reduct. -/
theorem whnfTransportMentioning_oracle {T : OracleTables} {cS : Core.ScopedCtx}
    {ctx : NestCtx .anon} {d_circ dep : Nat} {e_raw w_raw e_nest : KExpr}
    (hin : MemberInertEnv cS.env ctx.names)
    (hcerts : PosTargetCerts cS.env ctx d_circ dep)
    (hnp : ctx.nP ≤ d_circ)
    (hdep : d_circ + ctx.names.length = dep)
    (hrel : PosRelExact ctx e_raw e_nest)
    (hred : PosHeadRed cS.env d_circ e_raw w_raw)
    (hpin : ∀ w_nest, rulesJ.whnf cS.env dep e_nest w_nest →
      PosRel ctx d_circ dep w_raw w_nest →
      T.wh cS.env dep e_nest = some w_nest) :
    ∃ w_nest, (oracleOps T).whnf cS.env dep e_nest = .ok w_nest ∧
      PosRel ctx d_circ dep w_raw w_nest := by
  obtain ⟨w_nest, hr, hrel'⟩ := whnfTransportMentioning_head hin hcerts hnp hdep hrel hred
  exact ⟨w_nest, oracleOps_whnf_of_some (hpin w_nest hr hrel'), hrel'⟩

/-! ## Section 5: Concrete-fuel `ContKeyOk` adapters (`whnfWalkFuel` / `seedFuel`) -/

/-- Any foldl-max starting at `acc` is at least `acc`. -/
theorem le_foldl_max (f : Expr .anon → Nat) :
    ∀ (ds : List (Expr .anon)) (acc : Nat),
      acc ≤ ds.foldl (fun a d => max a (f d)) acc
  | [], _ => Nat.le_refl _
  | d :: ds, acc =>
    Nat.le_trans (Nat.le_max_left acc (f d)) (le_foldl_max f ds (max acc (f d)))

/-- The container seed fuel `ds.foldl (fun a d => max a (whnfWalkFuel d)) fuelSlack` is always
at least `fuelSlack` (`1024`). -/
theorem fuelSlack_le_seedFuel (ds : List (Expr .anon)) :
    fuelSlack ≤ ds.foldl (fun a d => max a (whnfWalkFuel d)) fuelSlack :=
  le_foldl_max whnfWalkFuel ds fuelSlack

/-- `ContKeyOk` adapter for `PosRel`, producing an existential sufficient fuel from
`contKeyOk_of_auxCtors_scoped` and `Core.CoreGood`. -/
theorem contKeyOk_of_posRel {eqLvl : Level → Level → CheckM .anon Bool}
    {T : OracleTables} {cS : Core.ScopedCtx}
    {ctx : NestCtx .anon} {prog : List (NestHole .anon)}
    {active : List (NestKey .anon)} {n : Key .anon} {us : List Level}
    {ds : List (Expr .anon)} {nPc : Nat} {cty tyInf : Expr .anon}
    {grp : List (Key .anon × Expr .anon)} {ctors : List (ConstantVal .anon × Nat)}
    {rc block paramsV argsV levelsV levelV ownerV slotV countV jV blocks : SV}
    {calls : List (Call F)} {hStart h h' : Heap F}
    (hef : Core.CoreEnvFacts cS.toCtx)
    (hlf : Core.ScopedLoadFacts cS)
    (hgood : Core.CoreGood cS calls)
    (hauxCtors : AuxCtorsTrace rc block paramsV argsV levelsV levelV ownerV slotV countV jV h h')
    (hnotAct : active.contains ⟨n, us, ds⟩ = false)
    (hgrow : nestGrowGroupAt (m := CheckM .anon) eqLvl ctx (ctx.hiAt (nestWalkStack ctx prog ds).length)
      us ds (nestFrameMates ctx n) [(n, cty)] = .ok grp)
    (hinf : (oracleOps T).inferType cS.env (ctx.hiAt (nestWalkStack ctx prog ds).length)
      (Expr.mkAppN (.const (grp.headD default).1 us) ds) = .ok tyInf)
    (hctors : nestGroupCtors (m := CheckM .anon) ctx nPc (grp.map (·.1)) = .ok ctors)
    (hb : ScopedPosAugBridge eqLvl T cS ctx
      ((grp.mapIdx fun _ (c', _) =>
        ({ key := ⟨c', us, ds⟩, base := ctx.hiAt (nestWalkStack ctx prog ds).length } : NestHole .anon)).reverse
        ++ nestWalkStack ctx prog ds)
      (grp.map (fun p => ({ cname := p.1, lvls := us, ds := ds } : NestKey .anon)) ++ active)
      calls rc blocks hStart (PosRel ctx))
    (hctorTraces : ∀ c ∈ ctors,
      let prog' := (grp.mapIdx fun _ (c', _) =>
        ({ key := ⟨c', us, ds⟩, base := ctx.hiAt (nestWalkStack ctx prog ds).length } : NestHole .anon)).reverse
        ++ nestWalkStack ctx prog ds
      let active' := grp.map (fun p => ({ cname := p.1, lvls := us, ds := ds } : NestKey .anon)) ++ active
      let hi' := ctx.hiAt (nestWalkStack ctx prog ds).length + grp.length
      let holes' := grp.mapIdx fun i (_, ty) => Expr.fvar (ctx.hiAt (nestWalkStack ctx prog ds).length + i) ty
      LevelParam.nodup c.1.levelParams = true ∧
      ∃ crest' ty u types tyV hc hc' d_circ Γ ty_raw bs body,
        ∃ _ : PosFieldsTrace calls rc blocks types tyV hc hc',
          Heap.Extends hStart hc ∧
          nestCrest (grp.map (·.1)) us ds holes'
            (c.1.type.instantiateLevelParams c.1.levelParams us) = some crest' ∧
          (oracleOps T).inferType cS.env hi' crest' = .ok ty ∧
          (oracleOps T).ensureSort cS.env hi' ty = .ok u ∧
          Core.RCRep cS.t cS.lim hc rc ∧
          Core.TypesRep cS.κ Γ hc d_circ types ∧
          Core.GhostScoped Γ d_circ ∧
          Core.Tm cS.κ d_circ Γ hc 0 ty_raw tyV ∧
          PosRel ctx d_circ hi' ty_raw crest' ∧
          crest'.stripPis c.2 = some (bs, body) ∧
          ∀ fuel ks nds cur,
            FieldsPosOk eqLvl (oracleOps T) cS.env ctx fuel prog' active' hi' c.2 0 crest' ks nds cur →
            (((List.range c.2).any fun i =>
              ks.getD i .ordinary != .ordinary &&
              structUsedLater (closeTelescope nds hi' cur) 0 i) = false) ∧
            nestResHead cur = true ∧
            cur.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP hi') = true) :
    ∃ fuel : Nat, ContKeyOk eqLvl (oracleOps T) cS.env ctx fuel prog active n us ds nPc cty :=
  contKeyOk_of_auxCtors_scoped hef hlf hauxCtors hnotAct hgrow hinf hctors hb
    PosRel.hrelPi PosRel.hrelForall
    (posRel_hletTm (hinstBd_of_coreGood_sub hgood))
    hctorTraces

/-! ## Section 6: Axiom guards -/

#guard_kernel_axioms IxVM_A.Ordinary.PosRelExact.toPosRelExpr
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.PosRelExact.of_closed_free
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.PosRelExact.eq_of_closed_free
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.PosRelExact.renFV_of_free
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.PosRelExpr.renFV_of_free
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.PosRelExact.instantiate1
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.PosRelExact.mkAppN
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.PosRelExact.inv_lam_left
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.PosRelExact.inv_proj_left
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.PosRelExact.inv_lit_left
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.PosRelExact.inv_mkAppN_const_nonMember
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.PosRelExact.inv_const_nonMember
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.PosRelExact.rawNatLit?_eq
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.exprMentionsAny_instantiate1_false
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.exprMentionsAny_instantiateLevelParams
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.red_lift_posRel
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.hwhnfRed_lift_free
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.hwhnfRed_lift_free_oracle
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.MemberInertEnv.notMem_of_defn
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.MemberInertEnv.notMem_of_thm
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.MemberInertEnv.notMem_of_ctor
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.MemberInertEnv.notMem_of_rec
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.PosHeadRed.toRed
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.hwhnfRed_pres_free_head
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.hwhnfRed_pres_free
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.PosHeadRed.inert_fvar
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.PosHeadRed.inert_member_app
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.whnfTransportMentioning_exact
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.whnfTransportMentioning_head
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.whnfTransportMentioning_oracle
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.le_foldl_max
  [propext]
#guard_kernel_axioms IxVM_A.Ordinary.fuelSlack_le_seedFuel
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.contKeyOk_of_posRel
  [propext, Classical.choice, Quot.sound]

end IxVM_A.Ordinary
