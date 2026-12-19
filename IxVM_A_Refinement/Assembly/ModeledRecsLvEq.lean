import IxVM_A_Refinement.Assembly.ModeledRecsBridge
import IxVM_A_Refinement.Assembly.ModeledRecsSupport
import IxVM_A_Refinement.Assembly.ModeledBlockHelpers

/-! # Exact-`BinderMeta` `ExprLvEq` & `ClassGenLvEq` bridges for modeled recursor preparation

Complements `ModeledRecsBridge` and `ModeledRecsCertLift` with exact-`BinderMeta` level-equivalence
(`ExprLvEq`) bridges required by `WrapRel`:

1. **Exact-`BinderMeta` load extraction & level scoping**:
   - `tmC_tmOExact_exprLvEq`, `ind_exprLvEq_of_paddr_load_obs`, `ctor_exprLvEq_of_rules_ctor_load`.
   - `loadedAt_allLevelParamsDefined_of_exprLvEq`: combines `StoreLevelsOk.ctorTy` (raw non-`pw`
     levels) with `ExprLvEq` to a stored `EnvWF` constructor type (`BinderMeta.pw` levels) to yield
     `cty.allLevelParamsDefined (List.range n) = true`.
   - `basisRows_ctor_lvls_eq`: decidable check over `StoreInhabit.basisRows` that every basis
     inductive's constructors share `ind.lvls`, and `basisEnv` inductive level counts match `ind.lvls`.
2. **Left `WrapRel` transport along `ExprLvEq`**:
   - `wrapDom_of_exprLvEq_left`, `wrapRel_of_exprLvEq_left`: since `ExprLvEq` enforces literal
     `BinderMeta` equality on `.lam`/`.forallE` and `LvEq` on `.sort`/`.const`, `WrapRel` is
     invariant under `ExprLvEq` on the left.
3. **`ClassGenLvEq`**:
   - Exact-`BinderMeta` twin of `ClassGenEqPW`, projecting to `ClassGenEqPW` and transporting
     `ClassGen.prefixBinders`, `classGenRecTy`, and `classGenRule` up to `ExprLvEq`.
4. **Preparation utilities**:
   - `rprjAddr_inj_of_famRec`, `cprjAddr_inj_of_usedClosed`, `key_ne_projTableName_of_isBaseKey`,
     `not_natOpName_of_id`, `recRuleEtaOf_consRecs`, `recLevelParams_eq_recLps`, `wrapAt_ind_none`,
     and `shiftExpr_invPosOf_of_shifted`.
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 200000
set_option linter.unusedVariables false

namespace IxVM.Refinement.Assembly

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library
open IxVM_A (F)
open IxVM.Consistency
open IxVM.Refinement.Core
open IxVM.Refinement.Decl
open IxVM.Refinement.Binding.FamilyFlat
open IxVM.Refinement.Binding.FamilyRecon
open IxVM.Refinement.KernelLevels
open Ix.Kernel (Mode Env EnvExt Expr Key Level LevelParam BinderMeta ConstantInfo ConstantVal
  IndCaps RecRule ClassGen ClassCtor ClassSlot ClassField TargetMajor ClassRead
  openPisAtFvars instPisWith targetPiDomsWith closeTelescope closeLams classBinder
  classGenRecTy classGenRule)
open Ix.Kernel.Semantics (WrapRel WrapDom consumeWrapper)
open Ix.Kernel.Model.Uniform (ExprEqPW UniformRecSpec consRecs)

/-! ## Section 1: Exact-`BinderMeta` load extraction & level scoping -/

/-- Any closed `TmC` representation and any `TmOExact` representation of the same heap pointer
under the same keying satisfy `ExprLvEq` (preserving literal `BinderMeta` on `.lam`/`.forallE`). -/
theorem tmC_tmOExact_exprLvEq {κ : _root_.Address → KKey} {h : Heap F} {e₁ e₂ : KExpr}
    {p : SourceValue F} (h₁ : TmC κ h e₁ p) (h₂ : TmOExact κ h e₂ p) : ExprLvEq e₁ e₂ := by
  obtain ⟨k, h₂k⟩ := h₂
  have ht1 : Tm κ 0 ghost0 h k e₁ p := tm_weaken_k_zero (Nat.zero_le k) (h₁ 0 ghost0)
  have ht2 : Tm κ 0 ghost0 h k e₂ p := h₂k.toTm
  exact Tm.det ht1 ht2

/-- Extract `ExprLvEq cvM.type pInfoTy` from `e.paddr_load_obs` and `ScopedLoadFacts.getCI`. -/
theorem ind_exprLvEq_of_paddr_load_obs {calls : List (Call F)} {t : Ix.Kernel.RoleTable}
    {Ec : Ixon.Env} {env : Env .anon} {lim : Option Nat}
    (hloads : ScopedLoadFacts (Core.Ctx.mk Ec env t lim).stored)
    (hgood : Core.Good ⟨Ec, env, t, lim⟩ calls)
    {paddr : _root_.Address} {pInfoTy : KExpr} {cvM : ConstantVal .anon} {capsM : IndCaps .anon}
    (hfind : env.find? (Core.keyOf t paddr) = some (.indInfo cvM capsM))
    (hlps : cvM.levelParams = List.range cvM.levelParams.length)
    (hobs : ∃ (h₁ h₂ : Heap F) (a_b : Bytes.Address) (ap ptr : SourceValue F)
      (cs₁ : List (Call F)) (nl ty_p np_v ni_v nc_v u_v blk_v idx_v : SourceValue F),
      (∀ cl ∈ cs₁, cl ∈ calls) ∧
      Bytes.RepAddressRef addrTy h₁ a_b ap ∧
      ixAddr a_b = paddr ∧
      ObsFn W "Ingress::get_ci" [ap] h₁ ptr h₂ cs₁ ∧
      loadValue h₂ ptr = .ok (.construct kciEnum "Induct"
        [nl, ty_p, np_v, ni_v, nc_v, u_v, blk_v, idx_v]) ∧
      TmOExact (Core.keyOf t) h₂ pInfoTy ty_p) :
    ExprLvEq cvM.type pInfoTy := by
  obtain ⟨h₁, h₂, a_b, ap, ptr, cs₁, nl, ty_p, np_v, ni_v, nc_v, u_v, blk_v, idx_v,
    hsub, ha_b, hax, hev, hld, htmO⟩ := hobs
  set c : Core.Ctx := ⟨Ec, env, t, lim⟩
  have hκ : c.stored.κ (ixAddr a_b) = Core.keyOf t paddr := by
    rw [hax]; exact Core.Ctx.stored_key_of_find (c := c) hfind
  have hne : c.stored.κ (ixAddr a_b) ≠ unresolvedKey := by
    rw [hκ]; exact Core.Resolved.ne
  have hcg : CoreGood c.stored cs₁ :=
    CoreGood.ofRaw (hgood.sub hsub) (fun _ _ => trivial)
  obtain ⟨ci, hfci, hrep⟩ := hloads.getCI ap ptr h₁ h₂ cs₁ a_b hev trivial hne hcg ha_b
  rw [hκ] at hfci
  have hci_eq : ci = .indInfo cvM capsM := Option.some.inj (hfci.symm.trans hfind)
  subst hci_eq
  obtain ⟨v, hv_ld, hv_rep⟩ := hrep
  rw [hld] at hv_ld
  injection hv_ld with hv_eq
  cases hv_rep with
  | induct hval _ _ =>
    injection hv_eq with _ _ hargs
    simp only [List.cons.injEq] at hargs
    obtain ⟨-, rfl, -⟩ := hargs
    have htm : TmC c.stored.κ h₂ cvM.type ty_p := by
      have h1 := hval.2.2.2
      rw [hlps, Decl.posOf_range] at h1
      exact h1
    exact tmC_tmOExact_exprLvEq (tmC_rekey_to_keyOf (c := c) htm) htmO
  | quot _ _ => simp at hv_eq

/-- Extract `ExprLvEq cvC.type cty` from `e.rules_ctor_load` and `ScopedLoadFacts.getCprj`. -/
theorem ctor_exprLvEq_of_rules_ctor_load {calls : List (Call F)} {t : Ix.Kernel.RoleTable}
    {Ec : Ixon.Env} {env : Env .anon} {lim : Option Nat}
    (hloads : ScopedLoadFacts (Core.Ctx.mk Ec env t lim).stored)
    (hgood : Core.Good ⟨Ec, env, t, lim⟩ calls)
    {blk : _root_.Address} {idx j : Nat} {cty : KExpr}
    {cvM : ConstantVal .anon} {capsM : IndCaps .anon}
    {cvC : ConstantVal .anon} {nPc nFj : Nat}
    (hfindM : env.find? (Core.keyOf t (Core.iprjAddr blk idx)) = some (.indInfo cvM capsM))
    (hfindC : env.find? (Core.keyOf t (Core.cprjAddr blk idx j)) = some (.ctorInfo cvC nPc nFj))
    (hlps : cvC.levelParams = List.range cvC.levelParams.length)
    (hobs : ∃ (h₁ h₂ : Heap F) (b_b : Bytes.Address) (bp ptr : SourceValue F)
      (cs₁ : List (Call F)) (cnl cnp cnf : Nat)
      (xty xblk' xcidx xuns : SourceValue F),
      (∀ cl ∈ cs₁, cl ∈ calls) ∧
      Bytes.RepAddressRef addrTy h₁ b_b bp ∧
      ixAddr b_b = blk ∧
      idx < 18446744069414584321 ∧ j < 18446744069414584321 ∧
      ObsFn W "Ingress::get_ci_cprj" [bp, .field (idx : F), .field (j : F)] h₁ ptr h₂ cs₁ ∧
      loadValue h₂ ptr = .ok (.construct kciEnum "Ctor"
        [.field (cnl : F), xty, xblk', .field (idx : F), xcidx, .field (cnp : F),
          .field (cnf : F), xuns]) ∧
      TmOExact (Core.keyOf t) h₂ cty xty) :
    ExprLvEq cvC.type cty := by
  obtain ⟨h₁, h₂, b_b, bp, ptr, cs₁, cnl, cnp, cnf, xty, xblk', xcidx, xuns,
    hsub, hb_b, hbx, hidx_lt, hj_lt, hev, hld, htmO⟩ := hobs
  set c : Core.Ctx := ⟨Ec, env, t, lim⟩
  have hval_i : ZMod.val (idx : F) = idx := ZMod.val_natCast_of_lt hidx_lt
  have hval_j : ZMod.val (j : F) = j := ZMod.val_natCast_of_lt hj_lt
  have hfam : c.stored.FamAt (ixAddr b_b) (ZMod.val (idx : F)) := by
    left
    rw [hbx, hval_i, Core.Ctx.stored_key_of_find (c := c) hfindM]
    exact ⟨cvM, capsM, hfindM⟩
  have hcg : CoreGood c.stored cs₁ :=
    CoreGood.ofRaw (hgood.sub hsub) (fun _ _ => trivial)
  have ⟨_, hall⟩ := hloads.getCprj bp ptr (idx : F) (j : F) h₁ h₂ cs₁ b_b hev trivial hfam hcg hb_b
  have hfindC' : c.stored.env.find? (c.stored.κ (Core.cprjAddr (ixAddr b_b) (ZMod.val (idx : F))
      (ZMod.val (j : F)))) = some (.ctorInfo cvC nPc nFj) := by
    rw [hbx, hval_i, hval_j, Core.Ctx.stored_key_of_find (c := c) hfindC]
    exact hfindC
  obtain ⟨v, hv_ld, hv_rep⟩ := hall cvC nPc nFj hfindC'
  rw [hld] at hv_ld
  injection hv_ld with hv_eq
  cases hv_rep with
  | ctor hval _ _ _ _ =>
    injection hv_eq with _ _ hargs
    simp only [List.cons.injEq] at hargs
    obtain ⟨-, rfl, -⟩ := hargs
    have htm : TmC c.stored.κ h₂ cvC.type xty := by
      have h1 := hval.2.2.2
      rw [hlps, Decl.posOf_range] at h1
      exact h1
    exact tmC_tmOExact_exprLvEq (tmC_rekey_to_keyOf (c := c) htm) htmO
  | quot _ _ => simp at hv_eq

/-- Level-parameter scoping ignoring `BinderMeta.pw` (preserved by any `applyBinderTrace` plan). -/
def exprNonPwLpd (lps : List LevelParam) : KExpr → Bool
  | .bvar _ | .lit _ => true
  | .fvar _ ty => exprNonPwLpd lps ty
  | .sort u => u.allParamsDefined lps
  | .const _ us => us.all (Level.allParamsDefined lps)
  | .app f a => exprNonPwLpd lps f && exprNonPwLpd lps a
  | .lam t b _ => exprNonPwLpd lps t && exprNonPwLpd lps b
  | .forallE t b _ => exprNonPwLpd lps t && exprNonPwLpd lps b
  | .letE t v b _ => exprNonPwLpd lps t && exprNonPwLpd lps v && exprNonPwLpd lps b
  | .proj _ _ e => exprNonPwLpd lps e

theorem exprNonPwLpd_of_allLevelParamsDefined {lps : List LevelParam} :
    ∀ {e : KExpr}, e.allLevelParamsDefined lps = true → exprNonPwLpd lps e = true := by
  intro e
  induction e with
  | bvar _ | lit _ => intro _; rfl
  | fvar _ _ ih => exact ih
  | sort _ => intro h; exact h
  | const _ _ => intro h; exact h
  | app _ _ ihf iha =>
    intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp [exprNonPwLpd, ihf h.1, iha h.2]
  | lam _ _ _ iht ihb | forallE _ _ _ iht ihb =>
    intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp [exprNonPwLpd, iht h.1.1, ihb h.1.2]
  | letE _ _ _ _ iht ihv ihb =>
    intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp [exprNonPwLpd, iht h.1.1, ihv h.1.2, ihb h.2]
  | proj _ _ _ ih => exact ih

private theorem exprNonPwLpd_liftLooseBVars {lps : List LevelParam} (s : Nat) :
    ∀ (e : KExpr) (c : Nat), exprNonPwLpd lps e = true →
      exprNonPwLpd lps (e.liftLooseBVars s c) = true
  | .bvar _, _, _ => by simp only [Expr.liftLooseBVars]; split <;> rfl
  | .lit _, _, _ => rfl
  | .fvar _ _, _, h | .sort _, _, h | .const _ _, _, h => h
  | .app f a, c, h => by
    simp only [exprNonPwLpd, Bool.and_eq_true] at h
    simp [Expr.liftLooseBVars, exprNonPwLpd,
      exprNonPwLpd_liftLooseBVars s f c h.1, exprNonPwLpd_liftLooseBVars s a c h.2]
  | .lam t b _, c, h | .forallE t b _, c, h => by
    simp only [exprNonPwLpd, Bool.and_eq_true] at h
    simp [Expr.liftLooseBVars, exprNonPwLpd,
      exprNonPwLpd_liftLooseBVars s t c h.1, exprNonPwLpd_liftLooseBVars s b (c + 1) h.2]
  | .letE t v b _, c, h => by
    simp only [exprNonPwLpd, Bool.and_eq_true] at h
    simp [Expr.liftLooseBVars, exprNonPwLpd, exprNonPwLpd_liftLooseBVars s t c h.1.1,
      exprNonPwLpd_liftLooseBVars s v c h.1.2, exprNonPwLpd_liftLooseBVars s b (c + 1) h.2]
  | .proj _ _ e, c, h => exprNonPwLpd_liftLooseBVars s e c h

private theorem exprNonPwLpd_instantiate1Lift {lps : List LevelParam} {v : KExpr}
    (hv : exprNonPwLpd lps v = true) :
    ∀ (e : KExpr) (c : Nat), exprNonPwLpd lps e = true →
      exprNonPwLpd lps (e.instantiate1Lift v c) = true
  | .bvar i, c, _ => by
    simp only [Expr.instantiate1Lift]
    split
    · exact exprNonPwLpd_liftLooseBVars c v 0 hv
    · split <;> rfl
  | .lit _, _, _ => rfl
  | .fvar _ _, _, h | .sort _, _, h | .const _ _, _, h => h
  | .app f a, c, h => by
    simp only [exprNonPwLpd, Bool.and_eq_true] at h
    simp [Expr.instantiate1Lift, exprNonPwLpd,
      exprNonPwLpd_instantiate1Lift hv f c h.1, exprNonPwLpd_instantiate1Lift hv a c h.2]
  | .lam t b _, c, h | .forallE t b _, c, h => by
    simp only [exprNonPwLpd, Bool.and_eq_true] at h
    simp [Expr.instantiate1Lift, exprNonPwLpd,
      exprNonPwLpd_instantiate1Lift hv t c h.1, exprNonPwLpd_instantiate1Lift hv b (c + 1) h.2]
  | .letE t v' b _, c, h => by
    simp only [exprNonPwLpd, Bool.and_eq_true] at h
    simp [Expr.instantiate1Lift, exprNonPwLpd, exprNonPwLpd_instantiate1Lift hv t c h.1.1,
      exprNonPwLpd_instantiate1Lift hv v' c h.1.2, exprNonPwLpd_instantiate1Lift hv b (c + 1) h.2]
  | .proj _ _ e, c, h => exprNonPwLpd_instantiate1Lift hv e c h

theorem applyBinderTrace_nonPwLpd {lps : List LevelParam} {mk : KLevel → BinderMeta} :
    ∀ (e : KExpr) (plan : List KLevel) {e' : KExpr} {rem : List KLevel},
      exprNonPwLpd lps e = true →
      Ingress.applyBinderTrace mk e plan = some (e', rem) →
      exprNonPwLpd lps e' = true := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ =>
    intro plan e' rem h htr
    simp only [Ingress.applyBinderTrace, Option.some.injEq, Prod.mk.injEq] at htr
    obtain ⟨rfl, rfl⟩ := htr; exact h
  | fvar _ ty ih =>
    intro plan e' rem h htr
    unfold Ingress.applyBinderTrace at htr
    simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure,
      Option.some.injEq, Prod.mk.injEq] at htr
    obtain ⟨⟨t', r1⟩, h1, rfl, rfl⟩ := htr
    simpa [exprNonPwLpd] using ih plan h h1
  | app f a ihf iha =>
    intro plan e' rem h htr
    simp only [exprNonPwLpd, Bool.and_eq_true] at h
    unfold Ingress.applyBinderTrace at htr
    simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure,
      Option.some.injEq, Prod.mk.injEq] at htr
    obtain ⟨⟨f', r1⟩, h1, ⟨a', r2⟩, h2, rfl, rfl⟩ := htr
    simp [exprNonPwLpd, ihf plan h.1 h1, iha r1 h.2 h2]
  | lam t b _ iht ihb | forallE t b _ iht ihb =>
    intro plan e' rem h htr
    simp only [exprNonPwLpd, Bool.and_eq_true] at h
    cases plan with
    | nil => simp [Ingress.applyBinderTrace] at htr
    | cons _ rest =>
      unfold Ingress.applyBinderTrace at htr
      simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure,
        Option.some.injEq, Prod.mk.injEq] at htr
      obtain ⟨⟨t', r1⟩, h1, ⟨b', r2⟩, h2, rfl, rfl⟩ := htr
      simp [exprNonPwLpd, iht rest h.1 h1, ihb r1 h.2 h2]
  | letE t v b _ _ ihv ihb =>
    intro plan e' rem h htr
    simp only [exprNonPwLpd, Bool.and_eq_true] at h
    unfold Ingress.applyBinderTrace at htr
    simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure,
      Option.some.injEq, Prod.mk.injEq] at htr
    obtain ⟨⟨_, r1⟩, _, ⟨v', r2⟩, h2, ⟨b', r3⟩, h3, rfl, rfl⟩ := htr
    exact exprNonPwLpd_instantiate1Lift (ihv r1 h.1.2 h2) b' 0 (ihb r2 h.2 h3)
  | proj _ _ e ih =>
    intro plan e' rem h htr
    unfold Ingress.applyBinderTrace at htr
    simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure,
      Option.some.injEq, Prod.mk.injEq] at htr
    obtain ⟨⟨e1, r1⟩, h1, rfl, rfl⟩ := htr
    simpa [exprNonPwLpd] using ih plan h h1

/-- Combining `ExprLvEq e₁ e₂`, `e₁.allLevelParamsDefined lps = true` (gives `BinderMeta.pw`),
and `exprNonPwLpd lps e₂ = true` (gives `.sort`/`.const` levels) yields `e₂.allLevelParamsDefined lps = true`. -/
theorem exprLvEq_allLevelParamsDefined_of_nonPwLpd {lps : List LevelParam} {e₁ e₂ : KExpr}
    (heq : ExprLvEq e₁ e₂) (h1 : e₁.allLevelParamsDefined lps = true)
    (h2 : exprNonPwLpd lps e₂ = true) : e₂.allLevelParamsDefined lps = true := by
  induction heq with
  | bvar | lit => rfl
  | fvar _ ih => exact ih h1 h2
  | sort _ => exact h2
  | const _ => exact h2
  | app _ _ ihf iha =>
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h1
    simp only [exprNonPwLpd, Bool.and_eq_true] at h2
    simp [Expr.allLevelParamsDefined, ihf h1.1 h2.1, iha h1.2 h2.2]
  | lam _ _ iht ihb | forallE _ _ iht ihb =>
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h1
    simp only [exprNonPwLpd, Bool.and_eq_true] at h2
    simp [Expr.allLevelParamsDefined, iht h1.1.1 h2.1, ihb h1.1.2 h2.2, h1.2]
  | letE _ _ _ iht ihv ihb =>
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h1
    simp only [exprNonPwLpd, Bool.and_eq_true] at h2
    simp [Expr.allLevelParamsDefined, iht h1.1.1 h2.1.1, ihv h1.1.2 h2.1.2, ihb h1.2 h2.2]
  | proj _ ih => exact ih h1 h2

/-- A `loadedAt` expression whose raw read has `allLevelParamsDefined lps` and which is `ExprLvEq`
to an `allLevelParamsDefined lps` kernel expression itself has `allLevelParamsDefined lps = true`. -/
theorem loadedAt_allLevelParamsDefined_of_exprLvEq {t : Ix.Kernel.RoleTable}
    {blob : _root_.Address → Option ByteArray} {src : Ixon.Constant}
    {self : Nat → Option (Ix.Kernel.Reader.ReadM KKey)}
    {nl : Nat} {root : F} {e_ix : Ixon.Expr} {cty e₁ : KExpr}
    (hld : loadedAt t blob src self nl root e_ix = some cty)
    (hraw : ∀ E_rd, (exprReader t blob src id self).read e_ix = .ok E_rd →
      E_rd.allLevelParamsDefined (List.range nl) = true)
    (heq : ExprLvEq e₁ cty)
    (h1 : e₁.allLevelParamsDefined (List.range nl) = true) :
    cty.allLevelParamsDefined (List.range nl) = true := by
  unfold loadedAt LoadedReads.canonAnn at hld
  cases hr : (exprReader t blob src id self).read e_ix with
  | error _ => rw [hr] at hld; simp [Except.toOption] at hld
  | ok E_rd =>
    rw [hr] at hld
    simp only [Except.toOption, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hld
    obtain ⟨plan, -, ⟨cty', rem⟩, htr, rfl⟩ := hld
    have hnpw := applyBinderTrace_nonPwLpd E_rd plan
      (exprNonPwLpd_of_allLevelParamsDefined (hraw E_rd hr)) htr
    exact exprLvEq_allLevelParamsDefined_of_nonPwLpd heq h1 hnpw

private def basisCtorLvlsCheck : Bool :=
  StoreInhabit.basisRows.all fun (_, c) =>
    match c.info with
    | .muts ms =>
      ms.toList.all fun m =>
        match m with
        | .indc ind => ind.ctors.toList.all fun ct => ct.lvls == ind.lvls
        | _ => true
    | _ => true

private theorem basisCtorLvlsCheck_true : basisCtorLvlsCheck = true := by
  decide +kernel

/-- Every constructor of every basis inductive block has `ct.lvls = ind.lvls`. -/
theorem basisStore_ctor_lvls_eq {b : _root_.Address} {cb : Ixon.Constant}
    {ms : Array Ixon.MutConst} {i j : Nat} {ind : Ixon.Inductive} {ct : Ixon.Constructor}
    (hcb : recordOf StoreInhabit.basisStore b = some cb) (hms : cb.info = .muts ms)
    (hm : ms[i]? = some (.indc ind)) (hct : ind.ctors[j]? = some ct) :
    ct.lvls = ind.lvls := by
  have hmem := StoreInhabit.store_record_inv hcb
  have hchk := List.all_eq_true.mp basisCtorLvlsCheck_true (b, cb) hmem
  dsimp only at hchk
  rw [hms] at hchk
  have hm' := List.all_eq_true.mp hchk (.indc ind) (List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact hm))
  dsimp only at hm'
  exact beq_iff_eq.mp (List.all_eq_true.mp hm' ct (List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact hct)))

private def basisRowAtLv (a : _root_.Address) : Option Ixon.ConstantInfo :=
  (StoreInhabit.basisRows.find? (·.1 == a)).map (fun p => p.2.info)

private def basisIndNlCheck : Bool :=
  TableInhabit.basisEnv.consts.all fun ci =>
    match ci with
    | .indInfo cv _ =>
      match cv.name with
      | .role r =>
        match RoleVal.committedDefaultRoleTable.addressOf? r with
        | some a =>
          match basisRowAtLv a with
          | some (.iPrj ip) =>
            match basisRowAtLv ip.block with
            | some (.muts ms) =>
              match ms[ip.idx.toNat]? with
              | some (.indc ind) => decide (cv.levelParams.length == ind.lvls.toNat)
              | _ => false
            | _ => false
          | _ => true
        | none => false
      | _ => false
    | _ => true

private theorem basisIndNlCheck_true : basisIndNlCheck = true := by
  decide +kernel

private theorem pinnedBasis_in_basisEnv_lv {ci : ConstantInfo .anon} (h : PinnedBasis ci) :
    ∃ r : Ix.Kernel.Role, r ∈ TableInhabit.basisRoleOrder ∧
      ci ∈ TableInhabit.basisEnv.consts ∧ ci.name = .role r := by
  let allKinds : List Ix.Kernel.BasisKind := [.eqK, .natK, .punitK, .emptyK, .falseK, .quotK]
  have hdec : allKinds.all (fun kind =>
      (kind.declsA : List (ConstantInfo .anon)).all fun c =>
        TableInhabit.basisEnv.consts.contains c &&
        match c.name with
        | .role r => TableInhabit.basisRoleOrder.contains r
        | _ => false) = true := by decide +kernel
  obtain ⟨kind, hmem⟩ := h
  have hk_all : kind ∈ allKinds := by cases kind <;> decide
  have hok := List.all_eq_true.mp (List.all_eq_true.mp hdec kind hk_all) ci hmem
  simp only [Bool.and_eq_true] at hok
  have hmem_be : ci ∈ TableInhabit.basisEnv.consts := List.mem_of_elem_eq_true hok.1
  cases hn : ci.name with
  | role r =>
    rw [hn] at hok
    exact ⟨r, List.mem_of_elem_eq_true hok.2, hmem_be, rfl⟩
  | id _ | aux _ _ => rw [hn] at hok; cases hok.2

/-- Every basis inductive in `TableInhabit.basisEnv` at an `iPrj` record matches `ind.lvls.toNat`. -/
theorem basisEnv_ind_nl_eq {t : Ix.Kernel.RoleTable} (htwf : t.wf = true)
    (hpin : PreludePinned t) {a : _root_.Address} {cm cb : Ixon.Constant}
    {ip : Ixon.InductiveProj} {ms : Array Ixon.MutConst} {ind : Ixon.Inductive}
    {cv : ConstantVal .anon} {caps : IndCaps .anon}
    (hpb : PinnedBasis (.indInfo cv caps))
    (hname : cv.name = Core.keyOf t a)
    (hcm : recordOf StoreInhabit.basisStore a = some cm) (hip : cm.info = .iPrj ip)
    (hcb : recordOf StoreInhabit.basisStore ip.block = some cb) (hms : cb.info = .muts ms)
    (hm : ms[ip.idx.toNat]? = some (.indc ind)) :
    cv.levelParams.length = ind.lvls.toNat := by
  obtain ⟨r, hr_bas, hmem_be, hname_r⟩ := pinnedBasis_in_basisEnv_lv hpb
  have hchk := List.all_eq_true.mp basisIndNlCheck_true (.indInfo cv caps) hmem_be
  dsimp only [ConstantInfo.name, ConstantInfo.toConstantVal] at hname_r
  dsimp only at hchk
  rw [hname_r] at hchk
  have hkey_a : Core.keyOf t a = .role r := hname.symm.trans hname_r
  have haddr_t : t.addressOf? r = some a := Core.addressOf_of_keyOf htwf hkey_a
  obtain ⟨b₀, t₀, hdef, hadm, hpre⟩ := hpin
  have ht₀ : t₀ = RoleVal.committedDefaultRoleTable :=
    RoleVal.admitBinding_committedDefault hdef hadm
  have hpre_r : r ∈ preludeRoles :=
    List.mem_of_elem_eq_true
      (List.all_eq_true.mp (by decide : TableInhabit.basisRoleOrder.all preludeRoles.contains = true) r hr_bas)
  have haddr_comm : RoleVal.committedDefaultRoleTable.addressOf? r = some a := by
    have had_eq : t.addressOf? r = RoleVal.committedDefaultRoleTable.addressOf? r := by
      rw [hpre r hpre_r, ht₀]
    exact had_eq.symm.trans haddr_t
  dsimp only at hchk
  rw [haddr_comm] at hchk
  have hrow_a : basisRowAtLv a = some cm.info := by
    unfold basisRowAtLv
    have hinv := StoreInhabit.store_record_inv hcm
    have hnd : (StoreInhabit.basisRows.map Prod.fst).Nodup := by
      have h1 := StoreInhabit.basisEntries_distinct
      have h2 : StoreInhabit.basisEntries.map Prod.fst = StoreInhabit.basisRows.map Prod.fst := by
        simp [StoreInhabit.basisEntries, List.map_map, Function.comp_def]
      rw [← h2]
      exact List.Pairwise.map Prod.fst (fun {x y} h => fun he => by
        rw [he, beq_self_eq_true] at h; cases h) h1
    cases hf : StoreInhabit.basisRows.find? (·.1 == a) with
    | none =>
      have := List.find?_eq_none.mp hf (a, cm) hinv
      simp at this
    | some p =>
      have hp_mem := List.mem_of_find?_eq_some hf
      have hp_eq : p.1 = a := eq_of_beq (by simpa using List.find?_some hf)
      have hp2 : p.2 = cm := by
        have h1 := StoreInhabit.store_record_of_mem hp_mem
        rw [hp_eq] at h1; exact Option.some.inj (h1.symm.trans hcm)
      simp [hp2]
  have hrow_b : basisRowAtLv ip.block = some cb.info := by
    unfold basisRowAtLv
    have hinv := StoreInhabit.store_record_inv hcb
    cases hf : StoreInhabit.basisRows.find? (·.1 == ip.block) with
    | none =>
      have := List.find?_eq_none.mp hf (ip.block, cb) hinv
      simp at this
    | some p =>
      have hp_mem := List.mem_of_find?_eq_some hf
      have hp_eq : p.1 = ip.block := eq_of_beq (by simpa using List.find?_some hf)
      have hp2 : p.2 = cb := by
        have h1 := StoreInhabit.store_record_of_mem hp_mem
        rw [hp_eq] at h1; exact Option.some.inj (h1.symm.trans hcb)
      simp [hp2]
  simp only [hrow_a, hip, hrow_b, hms, hm] at hchk
  simpa using hchk

/-! ## Section 2: `WrapRel` left-transport along `ExprLvEq` -/

theorem exprLvEq_getAppFn {e₁ e₂ : KExpr} (h : ExprLvEq e₁ e₂) :
    ExprLvEq e₁.getAppFn e₂.getAppFn := by
  induction h with
  | app _ _ ihf _ => exact ihf
  | bvar => exact .bvar
  | fvar ht => exact .fvar ht
  | sort hu => exact .sort hu
  | const hus => exact .const hus
  | lam ht hb => exact .lam ht hb
  | forallE ht hb => exact .forallE ht hb
  | letE ht hv hb => exact .letE ht hv hb
  | lit => exact .lit
  | proj he => exact .proj he

theorem exprLvEq_getAppArgs {e₁ e₂ : KExpr} (h : ExprLvEq e₁ e₂) :
    List.Forall₂ ExprLvEq e₁.getAppArgs e₂.getAppArgs := by
  have append_f2 : ∀ {l₁ l₂ r₁ r₂ : List KExpr},
      List.Forall₂ ExprLvEq l₁ l₂ → List.Forall₂ ExprLvEq r₁ r₂ →
      List.Forall₂ ExprLvEq (l₁ ++ r₁) (l₂ ++ r₂) := by
    intro l₁ l₂ r₁ r₂ hl hr
    induction hl with
    | nil => exact hr
    | cons hx _ ih => exact .cons hx ih
  induction h with
  | app _ ha ihf _ => exact append_f2 ihf (.cons ha .nil)
  | bvar | fvar _ | sort _ | const _ | lam _ _ | forallE _ _ | letE _ _ _ | lit | proj _ =>
    exact .nil

theorem exprLvEq_consumeWrapper {find? : KKey → Option (ConstantInfo .anon)} {t₁ t₂ a₁ : KExpr}
    (ht : ExprLvEq t₁ t₂) (hc : consumeWrapper find? t₁ = some a₁) :
    ∃ a₂, consumeWrapper find? t₂ = some a₂ ∧ ExprLvEq a₁ a₂ := by
  unfold consumeWrapper at hc ⊢
  have hfn := exprLvEq_getAppFn ht
  have hargs := exprLvEq_getAppArgs ht
  cases hf1 : t₁.getAppFn with
  | const w us =>
    rw [hf1] at hc hfn
    cases hf2 : t₂.getAppFn with
    | const w₂ us₂ =>
      rw [hf2] at hfn
      cases hfn
      cases ha1 : t₁.getAppArgs with
      | nil => rw [ha1] at hc; cases hc
      | cons a rest =>
        rw [ha1] at hc hargs
        cases ha2 : t₂.getAppArgs with
        | nil => rw [ha2] at hargs; cases hargs
        | cons a₂ rest₂ =>
          rw [ha2] at hargs
          cases hargs with
          | cons ha hrest =>
            dsimp only at hc ⊢
            rw [hrest.length_eq] at hc
            split at hc
            · rename_i hw
              injection hc with h; subst h
              simp only [hw, ↓reduceIte]
              exact ⟨a₂, rfl, ha⟩
            · cases hc
    | _ => rw [hf2] at hfn; cases hfn
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _
  | proj _ _ _ =>
    rw [hf1] at hc; cases hc

mutual

theorem wrapRel_of_exprLvEq_left {find? : KKey → Option (ConstantInfo .anon)} :
    ∀ {g₁ g₂ d : KExpr}, WrapRel find? g₁ d → ExprLvEq g₁ g₂ → WrapRel find? g₂ d
  | _, _, _, .bvar i, .bvar => .bvar i
  | _, _, _, .fvar ht, .fvar h => .fvar (wrapRel_of_exprLvEq_left ht h)
  | _, _, _, .sort hu, .sort hv => .sort fun φ => (hv φ).symm.trans (hu φ)
  | _, _, _, .const hus, .const hvs =>
    .const (by
      have hgo : ∀ {us vs ws : List KLevel},
          Ix.Kernel.Semantics.Forall₂ (fun u v => ∀ φ, u.eval φ = v.eval φ) us ws →
          LvEqList us vs →
          Ix.Kernel.Semantics.Forall₂ (fun u v => ∀ φ, u.eval φ = v.eval φ) vs ws := by
        intro us vs ws h1 h2
        induction h1 generalizing vs with
        | nil =>
          cases vs with
          | nil => exact .nil
          | cons _ _ => exact False.elim (h2 (fun _ => 0))
        | cons hu _ ih =>
          cases vs with
          | nil => exact False.elim (h2 (fun _ => 0))
          | cons v vs' =>
            exact .cons (fun φ => (h2 φ).1.symm.trans (hu φ)) (ih fun φ => (h2 φ).2)
      exact hgo hus hvs)
  | _, _, _, .lit l, .lit => .lit l
  | _, _, _, .app hf ha, .app hf' ha' =>
    .app (wrapRel_of_exprLvEq_left hf hf') (wrapRel_of_exprLvEq_left ha ha')
  | _, _, _, .lam hpw hdom hb, .lam ht hb' =>
    .lam hpw (wrapDom_of_exprLvEq_left hdom ht) (wrapRel_of_exprLvEq_left hb hb')
  | _, _, _, .forallE hpw hdom hb, .forallE ht hb' =>
    .forallE hpw (wrapDom_of_exprLvEq_left hdom ht) (wrapRel_of_exprLvEq_left hb hb')
  | _, _, _, .letE ht hv hb, .letE ht' hv' hb' =>
    .letE (wrapRel_of_exprLvEq_left ht ht') (wrapRel_of_exprLvEq_left hv hv')
      (wrapRel_of_exprLvEq_left hb hb')
  | _, _, _, .proj he, .proj he' => .proj (wrapRel_of_exprLvEq_left he he')
  | _, _, _, .zeta h, hlv => .zeta (wrapRel_of_exprLvEq_left h hlv)

theorem wrapDom_of_exprLvEq_left {find? : KKey → Option (ConstantInfo .anon)} :
    ∀ {t₁ t₂ t' : KExpr}, WrapDom find? t₁ t' → ExprLvEq t₁ t₂ → WrapDom find? t₂ t'
  | _, _, _, .keep hr, h => .keep (wrapRel_of_exprLvEq_left hr h)
  | _, _, _, .consume hc hd, h =>
    let ⟨_, hc₂, ha⟩ := exprLvEq_consumeWrapper h hc
    .consume hc₂ (wrapDom_of_exprLvEq_left hd ha)

end

/-! ## Section 3: `ClassGenLvEq` -/

theorem exprLvEq_instantiate1 {v₁ v₂ : KExpr} (hv : ExprLvEq v₁ v₂) :
    ∀ {e₁ e₂ : KExpr} (k : Nat), ExprLvEq e₁ e₂ →
      ExprLvEq (e₁.instantiate1 v₁ k) (e₂.instantiate1 v₂ k)
  | _, _, k, .bvar => by
    simp only [Expr.instantiate1]
    split
    · exact hv
    · split <;> exact .bvar
  | _, _, _, .fvar ht => .fvar ht
  | _, _, _, .sort hu => .sort hu
  | _, _, _, .const hus => .const hus
  | _, _, k, .app hf ha =>
    .app (exprLvEq_instantiate1 hv k hf) (exprLvEq_instantiate1 hv k ha)
  | _, _, k, .lam ht hb =>
    .lam (exprLvEq_instantiate1 hv k ht) (exprLvEq_instantiate1 hv (k + 1) hb)
  | _, _, k, .forallE ht hb =>
    .forallE (exprLvEq_instantiate1 hv k ht) (exprLvEq_instantiate1 hv (k + 1) hb)
  | _, _, k, .letE ht hv' hb =>
    .letE (exprLvEq_instantiate1 hv k ht) (exprLvEq_instantiate1 hv k hv')
      (exprLvEq_instantiate1 hv (k + 1) hb)
  | _, _, _, .lit => .lit
  | _, _, k, .proj he => .proj (exprLvEq_instantiate1 hv k he)

theorem exprLvEq_instPisWith :
    ∀ {as₁ as₂ : List KExpr} {e₁ e₂ r₁ : KExpr},
      List.Forall₂ ExprLvEq as₁ as₂ → ExprLvEq e₁ e₂ →
      instPisWith as₁ e₁ = some r₁ →
      ∃ r₂, instPisWith as₂ e₂ = some r₂ ∧ ExprLvEq r₁ r₂
  | [], [], _, _, _, .nil, he, h => by
    simp only [instPisWith, Option.some.injEq] at h; subst h; exact ⟨_, rfl, he⟩
  | a₁ :: as₁, a₂ :: as₂, e₁, e₂, r₁, .cons ha has, he, h => by
    cases he with
    | forallE _ hb =>
      obtain ⟨r₂, hr₂, hrel⟩ := exprLvEq_instPisWith has (exprLvEq_instantiate1 ha 0 hb) h
      exact ⟨r₂, hr₂, hrel⟩
    | bvar | fvar _ | sort _ | const _ | app _ _ | lam _ _ | letE _ _ _ | lit | proj _ =>
      simp [instPisWith] at h

theorem exprLvEq_openPisAtFvars :
    ∀ {n d : Nat} {e₁ e₂ : KExpr} {fvs₁ : List KExpr} {rest₁ : KExpr},
      ExprLvEq e₁ e₂ → openPisAtFvars n e₁ d = some (fvs₁, rest₁) →
      ∃ fvs₂ rest₂, openPisAtFvars n e₂ d = some (fvs₂, rest₂) ∧
        fvs₁.length = fvs₂.length ∧
        (∀ (i : Nat) (fv₁ fv₂ : KExpr), fvs₁[i]? = some fv₁ → fvs₂[i]? = some fv₂ →
          fv₁ = .fvar (d + i) fv₁.fvarTypeD ∧ fv₂ = .fvar (d + i) fv₂.fvarTypeD ∧
          ExprLvEq fv₁.fvarTypeD fv₂.fvarTypeD) ∧
        ExprLvEq rest₁ rest₂
  | 0, _, _, _, _, _, he, h => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], _, rfl, rfl, fun _ _ _ h1 => by simp at h1, he⟩
  | n + 1, d, _, _, _, _, he, h => by
    cases he with
    | forallE ht hb =>
      rename_i t₁ t₂ b₁ b₂ m
      unfold openPisAtFvars at h
      dsimp only at h
      cases hop₁ : openPisAtFvars n (b₁.instantiate1 (.fvar d t₁)) (d + 1) with
      | none => rw [hop₁] at h; cases h
      | some p₁ =>
        rw [hop₁] at h
        injection h with h; injection h with hfvs_eq hrest_eq
        subst hfvs_eq hrest_eq
        obtain ⟨fvs₂', rest₂', hop₂, hlen, hfvs_eq, hrest_eq⟩ :=
          exprLvEq_openPisAtFvars (exprLvEq_instantiate1 (.fvar ht) 0 hb) hop₁
        refine ⟨.fvar d t₂ :: fvs₂', rest₂', by simp [openPisAtFvars, hop₂], by simp [hlen], ?_, hrest_eq⟩
        intro i fv₁ fv₂ h1 h2
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
          subst h1 h2
          exact ⟨rfl, rfl, ht⟩
        | succ i' =>
          simp only [List.getElem?_cons_succ] at h1 h2
          obtain ⟨ha, hb', hty⟩ := hfvs_eq i' fv₁ fv₂ h1 h2
          rw [show d + 1 + i' = d + (i' + 1) by omega] at ha hb'
          exact ⟨ha, hb', hty⟩
    | bvar | fvar _ | sort _ | const _ | app _ _ | lam _ _ | letE _ _ _ | lit | proj _ =>
      simp [openPisAtFvars] at h

theorem exprLvEq_targetPiDomsWith :
    ∀ {fvs₁ fvs₂ : List KExpr} {e₁ e₂ : KExpr} {ws₁ : List KExpr},
      List.Forall₂ ExprLvEq fvs₁ fvs₂ → ExprLvEq e₁ e₂ →
      targetPiDomsWith fvs₁ e₁ = some ws₁ →
      ∃ ws₂, targetPiDomsWith fvs₂ e₂ = some ws₂ ∧ List.Forall₂ ExprLvEq ws₁ ws₂
  | [], [], _, _, _, .nil, _, h => by
    simp only [targetPiDomsWith, Option.some.injEq] at h; subst h
    exact ⟨[], rfl, .nil⟩
  | fv₁ :: fvs₁, fv₂ :: fvs₂, _, _, _, .cons hfv hfvs, he, h => by
    cases he with
    | forallE ht hb =>
      rename_i t₁ t₂ b₁ b₂ m
      unfold targetPiDomsWith at h
      cases hws₁ : targetPiDomsWith fvs₁ (b₁.instantiate1 fv₁) with
      | none => rw [hws₁] at h; cases h
      | some ws₁' =>
        rw [hws₁] at h
        injection h with h; subst h
        obtain ⟨ws₂', hws₂, hrel⟩ :=
          exprLvEq_targetPiDomsWith hfvs (exprLvEq_instantiate1 hfv 0 hb) hws₁
        exact ⟨_ :: ws₂', by simp [targetPiDomsWith, hws₂], .cons ht hrel⟩
    | bvar | fvar _ | sort _ | const _ | app _ _ | lam _ _ | letE _ _ _ | lit | proj _ =>
      simp [targetPiDomsWith] at h

theorem exprLvEq_abstract1 (k : Nat) :
    ∀ {c : Nat} {e₁ e₂ : KExpr}, ExprLvEq e₁ e₂ →
      ExprLvEq (e₁.abstract1 k c) (e₂.abstract1 k c)
  | _, _, _, .bvar => .bvar
  | c, _, _, .fvar ht => by
    simp only [Expr.abstract1]; split; exact .bvar; exact .fvar ht
  | _, _, _, .sort hu => .sort hu
  | _, _, _, .const hus => .const hus
  | c, _, _, .app hf ha => .app (exprLvEq_abstract1 k hf) (exprLvEq_abstract1 k ha)
  | c, _, _, .lam ht hb => .lam (exprLvEq_abstract1 k ht) (exprLvEq_abstract1 k hb)
  | c, _, _, .forallE ht hb => .forallE (exprLvEq_abstract1 k ht) (exprLvEq_abstract1 k hb)
  | c, _, _, .letE ht hv hb =>
    .letE (exprLvEq_abstract1 k ht) (exprLvEq_abstract1 k hv) (exprLvEq_abstract1 k hb)
  | _, _, _, .lit => .lit
  | c, _, _, .proj he => .proj (exprLvEq_abstract1 k he)

theorem exprLvEq_closeTelescope :
    ∀ (d : Nat) {bs₁ bs₂ : List (KExpr × BinderMeta)} {body₁ body₂ : KExpr},
      List.Forall₂ (fun a b => ExprLvEq a.1 b.1 ∧ a.2 = b.2) bs₁ bs₂ →
      ExprLvEq body₁ body₂ →
      ExprLvEq (closeTelescope bs₁ d body₁) (closeTelescope bs₂ d body₂)
  | _, [], [], _, _, .nil, hb => hb
  | d, (_, m₁) :: tl₁, (_, m₂) :: tl₂, _, _, .cons ⟨ht, hm⟩ htl, hb => by
    subst hm
    exact .forallE ht (exprLvEq_abstract1 d (exprLvEq_closeTelescope (d + 1) htl hb))

theorem exprLvEq_closeLams :
    ∀ (d : Nat) {bs₁ bs₂ : List (KExpr × BinderMeta)} {body₁ body₂ : KExpr},
      List.Forall₂ (fun a b => ExprLvEq a.1 b.1 ∧ a.2 = b.2) bs₁ bs₂ →
      ExprLvEq body₁ body₂ →
      ExprLvEq (closeLams bs₁ d body₁) (closeLams bs₂ d body₂)
  | _, [], [], _, _, .nil, hb => hb
  | d, (_, m₁) :: tl₁, (_, m₂) :: tl₂, _, _, .cons ⟨ht, hm⟩ htl, hb => by
    subst hm
    exact .lam ht (exprLvEq_abstract1 d (exprLvEq_closeLams (d + 1) htl hb))

theorem exprLvEq_mkAppN :
    ∀ {f₁ f₂ : KExpr} {as₁ as₂ : List KExpr},
      ExprLvEq f₁ f₂ → List.Forall₂ ExprLvEq as₁ as₂ →
      ExprLvEq (Expr.mkAppN f₁ as₁) (Expr.mkAppN f₂ as₂)
  | _, _, [], [], hf, .nil => hf
  | _, _, _ :: _, _ :: _, hf, .cons ha has => by
    simp only [Expr.mkAppN]
    exact exprLvEq_mkAppN (.app hf ha) has

theorem exprLvEq_substBVars {vs₁ vs₂ : List KExpr} (hvs : List.Forall₂ ExprLvEq vs₁ vs₂) :
    ∀ (d : Nat) (e : KExpr),
      ExprLvEq (substBVars vs₁ d e) (substBVars vs₂ d e) := by
  have hget : ∀ (k : Nat),
      match vs₁[k]?, vs₂[k]? with
      | some a, some b => ExprLvEq a b
      | none, none => True
      | _, _ => False := by
    intro k
    induction hvs generalizing k with
    | nil => simp
    | cons hx _ ih =>
      cases k with
      | zero => exact hx
      | succ k' => exact ih k'
  intro d e
  induction e generalizing d with
  | bvar i =>
    simp only [substBVars, hvs.length_eq]
    split
    · have hg := hget (d + vs₂.length - 1 - i)
      cases h1 : vs₁[d + vs₂.length - 1 - i]? with
      | none =>
        rw [h1] at hg
        cases h2 : vs₂[d + vs₂.length - 1 - i]? with
        | none => simp [List.getD_eq_getElem?_getD, h1, h2]; exact ExprLvEq.refl _
        | some _ => rw [h2] at hg; exact False.elim hg
      | some a =>
        rw [h1] at hg
        cases h2 : vs₂[d + vs₂.length - 1 - i]? with
        | none => rw [h2] at hg; exact False.elim hg
        | some b =>
          rw [h2] at hg
          simp only [List.getD_eq_getElem?_getD, h1, h2, Option.getD_some]
          exact hg
    · exact ExprLvEq.refl _
  | fvar _ _ | sort _ | const _ _ | lit _ => exact ExprLvEq.refl _
  | app f a ihf iha => exact .app (ihf d) (iha d)
  | lam t b _ iht ihb => exact .lam (iht d) (ihb (d + 1))
  | forallE t b _ iht ihb => exact .forallE (iht d) (ihb (d + 1))
  | letE t v b _ iht ihv ihb => exact .letE (iht d) (ihv d) (ihb (d + 1))
  | proj _ _ e ih => exact .proj (ih d)

private theorem level_subst_go_range (vs : List Level) (p : Nat) :
    Level.subst.go (List.range vs.length) vs p = vs.getD p (.param p) := by
  have haux : ∀ (a : Nat) (ks : List LevelParam) (vs' : List Level),
      ks = List.range' a vs'.length →
      Level.subst.go ks vs' p =
        if a ≤ p ∧ p < a + vs'.length then vs'.getD (p - a) (.param p) else .param p := by
    intro a ks vs' hks
    induction vs' generalizing a ks with
    | nil => subst hks; simp [Level.subst.go]
    | cons v vs' ih =>
      subst hks
      simp only [List.length_cons, List.range'_succ, Level.subst.go]
      by_cases hap : p = a
      · subst hap
        simp [List.getD_eq_getElem?_getD]
      · have hne : a ≠ p := Ne.symm hap
        simp only [hne, ↓reduceIte]
        rw [ih (a + 1) _ rfl]
        by_cases hlt : a + 1 ≤ p ∧ p < a + 1 + vs'.length
        · have hlt' : a ≤ p ∧ p < a + (vs'.length + 1) := by omega
          simp only [hlt, hlt', and_self, ↓reduceIte, List.getD_eq_getElem?_getD]
          have hsub : p - a = (p - (a + 1)) + 1 := by omega
          rw [hsub]; rfl
        · have hlt' : ¬ (a ≤ p ∧ p < a + (vs'.length + 1)) := by omega
          simp only [hlt, hlt', ↓reduceIte]
  have h := haux 0 (List.range vs.length) vs (by rw [List.range_eq_range'])
  rw [h]
  by_cases hp : p < vs.length
  · simp [hp]
  · simp [hp, List.getD_eq_getElem?_getD]

/-- `Level.substPW` agrees between direct `instantiateLevelParams (List.range nl) (us.map (invPosLevel lpsR))`
and `invPosOf lpsR (exprInstLevels us ...)` whenever `pw.paramsDefined (List.range nl) = true`. -/
theorem substPW_invPos_comp {lpsR : List LevelParam} {us : List Level} {pw : Ix.Kernel.PropWhen}
    (hpw : pw.paramsDefined (List.range us.length) = true) :
    Level.substPW (List.range us.length) (us.map (invPosLevel lpsR)) pw =
      Level.substPW (List.range lpsR.length) (lpsR.map .param)
        (Level.substPW (List.range us.length) us pw) := by
  apply Ix.Kernel.PropWhen.eq_of_holds
  intro φ
  rw [Ix.Kernel.Level.holds_substPW, Ix.Kernel.Level.holds_substPW, Ix.Kernel.Level.holds_substPW]
  apply Ix.Kernel.PropWhen.holds_ext hpw
  intro p hp
  have hp_lt : p < us.length := List.mem_range.mp hp
  rw [← Ix.Kernel.Level.eval_subst_go, ← Ix.Kernel.Level.eval_subst_go]
  have h1 := level_subst_go_range (us.map (invPosLevel lpsR)) p
  have h2 := level_subst_go_range us p
  rw [List.length_map] at h1
  rw [h1, h2]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hp_lt,
    Option.map_some, Option.getD_some, invPosLevel]
  exact Ix.Kernel.Level.eval_subst φ (List.range lpsR.length) (lpsR.map .param) _

/-- `ExprLvEq` between direct `e₁.instantiateLevelParams (List.range nl) (us.map (invPosLevel lpsR))`
and `invPosOf lpsR (exprInstLevels us e₂)` when `ExprLvEq e₁ e₂`, `us.length = nl`, and
`e₁.allLevelParamsDefined (List.range nl) = true`. -/
theorem exprLvEq_instantiateLevelParams_vs_invPos_exprInstLevels
    {lpsR : List LevelParam} {us : List Level} {e₁ e₂ : KExpr}
    (h1_lpd : e₁.allLevelParamsDefined (List.range us.length) = true)
    (he : ExprLvEq e₁ e₂) :
    ExprLvEq (e₁.instantiateLevelParams (List.range us.length) (us.map (invPosLevel lpsR)))
      (invPosOf lpsR (exprInstLevels us e₂)) := by
  have hEvalCongr : ∀ (l : Level) (ψ₁ ψ₂ : LevelParam → Nat),
      l.allParamsDefined (List.range us.length) = true →
      (∀ p < us.length, ψ₁ p = ψ₂ p) →
      l.eval ψ₁ = l.eval ψ₂ := by
    intro l ψ₁ ψ₂ hlpd hfg
    induction l with
    | zero => rfl
    | succ l ih => exact congrArg Nat.succ (ih hlpd)
    | max a b iha ihb =>
      simp only [Level.allParamsDefined, Bool.and_eq_true] at hlpd
      exact congrArg₂ max (iha hlpd.1) (ihb hlpd.2)
    | imax a b iha ihb =>
      simp only [Level.allParamsDefined, Bool.and_eq_true] at hlpd
      simp only [Level.eval, iha hlpd.1, ihb hlpd.2]
    | param p =>
      simp only [Level.allParamsDefined, List.contains_iff_mem, List.mem_range] at hlpd
      exact hfg p hlpd
  have hlv_eq : ∀ {l₁ l₂ : Level}, LvEq l₁ l₂ → l₁.allParamsDefined (List.range us.length) = true →
      LvEq (Level.subst (List.range us.length) (us.map (invPosLevel lpsR)) l₁)
        (invPosLevel lpsR (substLevel l₂ us)) := by
    intro l₁ l₂ hl h1_lpd_l φ
    have h1 := Ix.Kernel.Level.eval_subst φ (List.range us.length) (us.map (invPosLevel lpsR)) l₁
    have h2 : (invPosLevel lpsR (substLevel l₂ us)).eval φ =
        (substLevel l₂ us).eval
          (Level.substFn φ (List.range lpsR.length) (lpsR.map .param)) := by
      unfold invPosLevel
      exact Ix.Kernel.Level.eval_subst φ (List.range lpsR.length) (lpsR.map .param) _
    have h3 : ∀ (l : Level) (ψ : LevelParam → Nat),
        (substLevel l us).eval ψ = l.eval (fun p => (us.getD p (.param p)).eval ψ) := by
      intro l ψ
      induction l with
      | zero => rfl
      | succ l ih => simp [substLevel, Level.eval, ih]
      | max a b iha ihb => rw [substLevel, eval_levelMax, Level.eval, iha, ihb]
      | imax a b iha ihb => simp only [substLevel, eval_levelIMax, Level.eval, iha, ihb]
      | param i => simp [substLevel, Level.eval, List.getD_eq_getElem?_getD]
    rw [h1, h2, h3]
    have hfg : ∀ p < us.length,
        Level.substFn φ (List.range us.length) (us.map (invPosLevel lpsR)) p =
        (us.getD p (.param p)).eval
          (Level.substFn φ (List.range lpsR.length) (lpsR.map .param)) := by
      intro p hp
      rw [← Ix.Kernel.Level.eval_subst_go]
      have hsp1 := level_subst_go_range (us.map (invPosLevel lpsR)) p
      rw [List.length_map] at hsp1
      rw [hsp1]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hp,
        Option.map_some, Option.getD_some, invPosLevel]
      exact Ix.Kernel.Level.eval_subst φ (List.range lpsR.length) (lpsR.map .param) _
    rw [hEvalCongr l₁ _ _ h1_lpd_l hfg]
    exact hl _
  cases hus : us with
  | nil =>
    simp only [hus, List.length_nil, List.range_zero, List.map_nil, exprInstLevels, List.isEmpty_nil,
      ↓reduceIte] at h1_lpd ⊢
    have hgo : ∀ {a b : KExpr}, a.allLevelParamsDefined [] = true → ExprLvEq a b →
        ExprLvEq (a.instantiateLevelParams [] []) (invPosOf lpsR b) := by
      intro a b ha hab
      induction hab with
      | bvar => exact .bvar
      | fvar _ ih => exact .fvar (ih ha)
      | sort hl =>
        rename_i l₁ l₂
        refine .sort fun φ => ?_
        have h1 := Ix.Kernel.Level.eval_subst φ [] [] l₁
        have h2 := Ix.Kernel.Level.eval_subst φ (List.range lpsR.length) (lpsR.map .param) l₂
        change (Level.subst [] [] _).eval φ =
          (Level.subst (List.range lpsR.length) (lpsR.map .param) _).eval φ
        rw [h1, h2]
        have hnil : ∀ (l : Level) (ψ₁ ψ₂ : LevelParam → Nat),
            l.allParamsDefined [] = true → l.eval ψ₁ = l.eval ψ₂ := by
          intro l ψ₁ ψ₂ hlp
          induction l with
          | zero => rfl
          | succ _ ih => exact congrArg Nat.succ (ih hlp)
          | max _ _ iha ihb =>
            simp only [Level.allParamsDefined, Bool.and_eq_true] at hlp
            exact congrArg₂ max (iha hlp.1) (ihb hlp.2)
          | imax _ _ iha ihb =>
            simp only [Level.allParamsDefined, Bool.and_eq_true] at hlp
            simp only [Level.eval, iha hlp.1, ihb hlp.2]
          | param _ => simp [Level.allParamsDefined] at hlp
        rw [hnil l₁ _ (Level.substFn φ (List.range lpsR.length) (lpsR.map .param)) ha]
        exact hl _
      | const hls =>
        refine .const ?_
        simp only [Expr.allLevelParamsDefined, List.all_eq_true] at ha
        have hgoL : ∀ {xs ys : List Level},
            (∀ l ∈ xs, l.allParamsDefined [] = true) → LvEqList xs ys →
            LvEqList (xs.map (Level.subst [] []))
              (ys.map (Level.subst (List.range lpsR.length) (lpsR.map .param))) := by
          intro xs
          induction xs with
          | nil => intro ys _ h; cases ys; exact fun _ => trivial; exact False.elim (h (fun _ => 0))
          | cons x xs ih =>
            intro ys hx h
            cases ys with
            | nil => exact False.elim (h (fun _ => 0))
            | cons y ys =>
              intro φ
              refine ⟨?_, ih (fun l hl => hx l (List.mem_cons_of_mem _ hl)) (fun ψ => (h ψ).2) φ⟩
              rw [Ix.Kernel.Level.eval_subst, Ix.Kernel.Level.eval_subst]
              have hnil : ∀ (l : Level) (ψ₁ ψ₂ : LevelParam → Nat),
                  l.allParamsDefined [] = true → l.eval ψ₁ = l.eval ψ₂ := by
                intro l ψ₁ ψ₂ hlp
                induction l with
                | zero => rfl
                | succ _ ih => exact congrArg Nat.succ (ih hlp)
                | max _ _ iha ihb =>
                  simp only [Level.allParamsDefined, Bool.and_eq_true] at hlp
                  exact congrArg₂ max (iha hlp.1) (ihb hlp.2)
                | imax _ _ iha ihb =>
                  simp only [Level.allParamsDefined, Bool.and_eq_true] at hlp
                  simp only [Level.eval, iha hlp.1, ihb hlp.2]
                | param _ => simp [Level.allParamsDefined] at hlp
              rw [hnil x _ _ (hx x List.mem_cons_self)]
              exact (h _).1
        exact hgoL ha hls
      | app _ _ ihf iha =>
        simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at ha
        exact .app (ihf ha.1) (iha ha.2)
      | @lam t₁ t₂ b₁ b₂ m _ _ iht ihb =>
        simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at ha
        have hpw_eq : Level.substPW [] [] m.pw =
            Level.substPW (List.range lpsR.length) (lpsR.map .param) m.pw := by
          have h1 := substPW_invPos_comp (lpsR := lpsR) (us := []) ha.2
          have h2 : Level.substPW [] [] m.pw = m.pw := by
            apply Ix.Kernel.PropWhen.eq_of_holds; intro φ
            rw [Ix.Kernel.Level.holds_substPW]; rfl
          simpa [h2] using h1
        change ExprLvEq (.lam _ _ { m with pw := Level.substPW [] [] m.pw })
          (.lam _ _ { m with pw := Level.substPW (List.range lpsR.length) (lpsR.map .param) m.pw })
        rw [hpw_eq]; exact .lam (iht ha.1.1) (ihb ha.1.2)
      | @forallE t₁ t₂ b₁ b₂ m _ _ iht ihb =>
        simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at ha
        have hpw_eq : Level.substPW [] [] m.pw =
            Level.substPW (List.range lpsR.length) (lpsR.map .param) m.pw := by
          have h1 := substPW_invPos_comp (lpsR := lpsR) (us := []) ha.2
          have h2 : Level.substPW [] [] m.pw = m.pw := by
            apply Ix.Kernel.PropWhen.eq_of_holds; intro φ
            rw [Ix.Kernel.Level.holds_substPW]; rfl
          simpa [h2] using h1
        change ExprLvEq (.forallE _ _ { m with pw := Level.substPW [] [] m.pw })
          (.forallE _ _ { m with pw := Level.substPW (List.range lpsR.length) (lpsR.map .param) m.pw })
        rw [hpw_eq]; exact .forallE (iht ha.1.1) (ihb ha.1.2)
      | letE _ _ _ iht ihv ihb =>
        simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at ha
        exact .letE (iht ha.1.1) (ihv ha.1.2) (ihb ha.2)
      | lit => exact .lit
      | proj _ ih => exact .proj (ih ha)
    exact hgo h1_lpd he
  | cons u us' =>
    have hne : (u :: us').isEmpty = false := rfl
    rw [← hus] at hne ⊢
    simp only [exprInstLevels, hne, Bool.false_eq_true, ↓reduceIte]
    have hgo : ∀ {a b : KExpr}, a.allLevelParamsDefined (List.range us.length) = true →
        ExprLvEq a b →
        ExprLvEq (a.instantiateLevelParams (List.range us.length) (us.map (invPosLevel lpsR)))
          (invPosOf lpsR (exprInstLevelsWalk us b)) := by
      intro a b ha hab
      induction hab with
      | bvar => exact .bvar
      | fvar _ ih => exact .fvar (ih ha)
      | sort hl => exact .sort (hlv_eq hl ha)
      | const hls =>
        refine .const ?_
        simp only [Expr.allLevelParamsDefined, List.all_eq_true] at ha
        have hgoL : ∀ {xs ys : List Level},
            (∀ l ∈ xs, l.allParamsDefined (List.range us.length) = true) → LvEqList xs ys →
            LvEqList (xs.map (Level.subst (List.range us.length) (us.map (invPosLevel lpsR))))
              ((substLevelList ys us).map (Level.subst (List.range lpsR.length) (lpsR.map .param))) := by
          intro xs
          induction xs with
          | nil => intro ys _ h; cases ys; exact fun _ => trivial; exact False.elim (h (fun _ => 0))
          | cons x xs ih =>
            intro ys hx h
            cases ys with
            | nil => exact False.elim (h (fun _ => 0))
            | cons y ys =>
              intro φ
              exact ⟨hlv_eq (fun ψ => (h ψ).1) (hx x List.mem_cons_self) φ,
                ih (fun l hl => hx l (List.mem_cons_of_mem _ hl)) (fun ψ => (h ψ).2) φ⟩
        exact hgoL ha hls
      | app _ _ ihf iha =>
        simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at ha
        exact .app (ihf ha.1) (iha ha.2)
      | @lam t₁ t₂ b₁ b₂ m _ _ iht ihb =>
        simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at ha
        have hpw_eq := substPW_invPos_comp (lpsR := lpsR) (us := us) ha.2
        let pw₂ := Level.substPW (List.range lpsR.length) (lpsR.map .param)
          (Level.substPW (List.range us.length) us m.pw)
        change ExprLvEq (.lam _ _ { m with pw := Level.substPW (List.range us.length) (us.map (invPosLevel lpsR)) m.pw })
          (.lam _ _ { m with pw := pw₂ })
        rw [hpw_eq]; exact .lam (iht ha.1.1) (ihb ha.1.2)
      | @forallE t₁ t₂ b₁ b₂ m _ _ iht ihb =>
        simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at ha
        have hpw_eq := substPW_invPos_comp (lpsR := lpsR) (us := us) ha.2
        let pw₂ := Level.substPW (List.range lpsR.length) (lpsR.map .param)
          (Level.substPW (List.range us.length) us m.pw)
        change ExprLvEq (.forallE _ _ { m with pw := Level.substPW (List.range us.length) (us.map (invPosLevel lpsR)) m.pw })
          (.forallE _ _ { m with pw := pw₂ })
        rw [hpw_eq]; exact .forallE (iht ha.1.1) (ihb ha.1.2)
      | letE _ _ _ iht ihv ihb =>
        simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at ha
        exact .letE (iht ha.1.1) (ihv ha.1.2) (ihb ha.2)
      | lit => exact .lit
      | proj _ ih => exact .proj (ih ha)
    exact hgo h1_lpd he

/-- Exact-`BinderMeta` equivalence between two `ClassGen .anon` witnesses. -/
structure ClassGenLvEq (g₁ g₂ : ClassGen .anon) : Prop where
  nP_eq : g₁.nP = g₂.nP
  elim_eq : g₁.elim = g₂.elim
  slots_eq : g₁.slots = g₂.slots
  params_len : g₁.params.length = g₂.params.length
  params_fvar : ∀ (i : Nat) (fv₁ fv₂ : KExpr), g₁.params[i]? = some fv₁ → g₂.params[i]? = some fv₂ →
    fv₁ = .fvar i fv₁.fvarTypeD ∧ fv₂ = .fvar i fv₂.fvarTypeD ∧
    ExprLvEq fv₁.fvarTypeD fv₂.fvarTypeD
  cls_len : g₁.cls.length = g₂.cls.length
  cls_eq : ∀ (c : Nat) (ci₁ ci₂ : TargetMajor .anon), g₁.cls[c]? = some ci₁ → g₂.cls[c]? = some ci₂ →
    ci₁.ind = ci₂.ind ∧ ci₁.nPc = ci₂.nPc ∧ ci₁.nIdx = ci₂.nIdx ∧
    LvEqList ci₁.lvls ci₂.lvls ∧
    List.Forall₂ ExprLvEq ci₁.ds ci₂.ds
  formerTys_len : g₁.formerTys.length = g₂.formerTys.length
  formerTys_eq : ∀ (c : Nat) (f₁ f₂ : KExpr), g₁.formerTys[c]? = some f₁ → g₂.formerTys[c]? = some f₂ →
    ExprLvEq f₁ f₂
  ctors_len : g₁.ctors.length = g₂.ctors.length
  ctors_eq : ∀ (c : Nat) (xs₁ xs₂ : List (ClassCtor .anon)), g₁.ctors[c]? = some xs₁ → g₂.ctors[c]? = some xs₂ →
    xs₁.length = xs₂.length ∧
    ∀ (j : Nat) (x₁ x₂ : ClassCtor .anon), xs₁[j]? = some x₁ → xs₂[j]? = some x₂ →
      x₁.cv.name = x₂.cv.name ∧ x₁.nF = x₂.nF ∧ x₁.kinds = x₂.kinds ∧
      ExprLvEq x₁.tyD x₂.tyD ∧ ExprLvEq x₁.tyN x₂.tyN

private theorem list_forall₂_exprLvEq_to_exprEqPW {xs ys : List KExpr}
    (h : List.Forall₂ ExprLvEq xs ys) : List.Forall₂ ExprEqPW xs ys :=
  h.imp fun _ _ hxy => exprLvEq_to_exprEqPW hxy

private theorem lvEqList_len_eval {us vs : List Level} (h : LvEqList us vs) :
    us.length = vs.length ∧ ∀ φ : LevelParam → Nat, us.map (Level.eval φ) = vs.map (Level.eval φ) := by
  have h1 := exprLvEq_to_exprEqPW (ExprLvEq.const h : ExprLvEq (.const (Key.id default) us) (.const (Key.id default) vs))
  exact ⟨h1.2.1, h1.2.2⟩

/-- Projection from `ClassGenLvEq` to `ClassGenEqPW`. -/
theorem ClassGenLvEq.toClassGenEqPW {g₁ g₂ : ClassGen .anon} (h : ClassGenLvEq g₁ g₂) :
    ClassGenEqPW g₁ g₂ where
  nP_eq := h.nP_eq
  elim_eq := h.elim_eq
  slots_eq := h.slots_eq
  params_len := h.params_len
  params_fvar := fun i fv₁ fv₂ h1 h2 =>
    let ⟨ha, hb, hty⟩ := h.params_fvar i fv₁ fv₂ h1 h2
    ⟨ha, hb, exprLvEq_to_exprEqPW hty⟩
  cls_len := h.cls_len
  cls_eq := fun c ci₁ ci₂ h1 h2 =>
    let ⟨hi, hnp, hni, hlv, hds⟩ := h.cls_eq c ci₁ ci₂ h1 h2
    let ⟨hll, hle⟩ := lvEqList_len_eval hlv
    ⟨hi, hnp, hni, hll, hle, list_forall₂_exprLvEq_to_exprEqPW hds⟩
  formerTys_len := h.formerTys_len
  formerTys_eq := fun c f₁ f₂ h1 h2 => exprLvEq_to_exprEqPW (h.formerTys_eq c f₁ f₂ h1 h2)
  ctors_len := h.ctors_len
  ctors_eq := fun c xs₁ xs₂ h1 h2 =>
    let ⟨hlen, hct⟩ := h.ctors_eq c xs₁ xs₂ h1 h2
    ⟨hlen, fun j x₁ x₂ hx1 hx2 =>
      let ⟨hn, hnf, hk, hd, hn'⟩ := hct j x₁ x₂ hx1 hx2
      ⟨hn, hnf, hk, exprLvEq_to_exprEqPW hd, exprLvEq_to_exprEqPW hn'⟩⟩

theorem ClassGenLvEq.bm_eq {g₁ g₂ : ClassGen .anon} (h : ClassGenLvEq g₁ g₂) :
    g₁.bm = g₂.bm := by
  simp [ClassGen.bm, h.elim_eq]

theorem ClassGenLvEq.motVar_eq {g₁ g₂ : ClassGen .anon} (h : ClassGenLvEq g₁ g₂) (c : Nat) :
    g₁.motVar c = g₂.motVar c := by
  simp [ClassGen.motVar, ClassGen.slotVar, h.nP_eq, h.slots_eq]

theorem ClassGenLvEq.slotVar_eq {g₁ g₂ : ClassGen .anon} (h : ClassGenLvEq g₁ g₂) (s : Nat) :
    g₁.slotVar s = g₂.slotVar s := by
  simp [ClassGen.slotVar, h.nP_eq]

theorem ClassGenLvEq.cls_getD {g₁ g₂ : ClassGen .anon} (h : ClassGenLvEq g₁ g₂) (c : Nat) :
    let ci₁ := g₁.cls.getD c default
    let ci₂ := g₂.cls.getD c default
    ci₁.ind = ci₂.ind ∧ ci₁.nPc = ci₂.nPc ∧ ci₁.nIdx = ci₂.nIdx ∧
    LvEqList ci₁.lvls ci₂.lvls ∧
    List.Forall₂ ExprLvEq ci₁.ds ci₂.ds := by
  by_cases hc : c < g₁.cls.length
  · have hc2 : c < g₂.cls.length := h.cls_len ▸ hc
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc,
      List.getElem?_eq_getElem hc2, Option.getD_some]
    exact h.cls_eq c _ _ (List.getElem?_eq_getElem hc) (List.getElem?_eq_getElem hc2)
  · have hc2 : ¬ c < g₂.cls.length := by rw [← h.cls_len]; exact hc
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hc),
      List.getElem?_eq_none (Nat.le_of_not_lt hc2), Option.getD_none]
    exact ⟨trivial, trivial, trivial, LvEqList.refl _, List.forall₂_same.mpr fun _ _ => ExprLvEq.refl _⟩

theorem ClassGenLvEq.formerTys_getD {g₁ g₂ : ClassGen .anon} (h : ClassGenLvEq g₁ g₂) (c : Nat) :
    ExprLvEq (g₁.formerTys.getD c default) (g₂.formerTys.getD c default) := by
  by_cases hc : c < g₁.formerTys.length
  · have hc2 : c < g₂.formerTys.length := h.formerTys_len ▸ hc
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc,
      List.getElem?_eq_getElem hc2, Option.getD_some]
    exact h.formerTys_eq c _ _ (List.getElem?_eq_getElem hc) (List.getElem?_eq_getElem hc2)
  · have hc2 : ¬ c < g₂.formerTys.length := by rw [← h.formerTys_len]; exact hc
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hc),
      List.getElem?_eq_none (Nat.le_of_not_lt hc2), Option.getD_none]
    exact ExprLvEq.refl _

private theorem list_forall₂_append_gen {α β : Type _} {R : α → β → Prop}
    {xs₁ ys₁ : List α} {xs₂ ys₂ : List β}
    (hx : List.Forall₂ R xs₁ xs₂) (hy : List.Forall₂ R ys₁ ys₂) :
    List.Forall₂ R (xs₁ ++ ys₁) (xs₂ ++ ys₂) := by
  induction hx with
  | nil => exact hy
  | cons h _ ih => exact .cons h ih

private theorem mapM_option_forall₂ {α β γ : Type _} {R : β → γ → Prop}
    {f₁ : α → Option β} {f₂ : α → Option γ}
    (hstep : ∀ a b, f₁ a = some b → ∃ c, f₂ a = some c ∧ R b c) :
    ∀ {xs : List α} {ys₁ : List β}, xs.mapM f₁ = some ys₁ →
      ∃ ys₂, xs.mapM f₂ = some ys₂ ∧ List.Forall₂ R ys₁ ys₂
  | [], ys₁, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h; subst h
    exact ⟨[], rfl, .nil⟩
  | x :: xs, ys₁, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨b, hb, tl₁, htl₁, rfl⟩ := h
    obtain ⟨c, hc, hR⟩ := hstep x b hb
    obtain ⟨tl₂, htl₂, htlR⟩ := mapM_option_forall₂ hstep htl₁
    refine ⟨c :: tl₂, ?_, .cons hR htlR⟩
    simp only [List.mapM_cons, bind, Option.bind, hc, htl₂, pure]

private theorem list_forall₂_append_lv {xs₁ xs₂ ys₁ ys₂ : List KExpr}
    (hx : List.Forall₂ ExprLvEq xs₁ xs₂) (hy : List.Forall₂ ExprLvEq ys₁ ys₂) :
    List.Forall₂ ExprLvEq (xs₁ ++ ys₁) (xs₂ ++ ys₂) :=
  list_forall₂_append_gen hx hy

private theorem list_forall₂_drop_lv {xs₁ xs₂ : List KExpr} (n : Nat)
    (hx : List.Forall₂ ExprLvEq xs₁ xs₂) :
    List.Forall₂ ExprLvEq (xs₁.drop n) (xs₂.drop n) := by
  induction hx generalizing n with
  | nil => simp
  | cons h tl ih =>
    cases n with
    | zero => exact .cons h tl
    | succ n' => exact ih n'

private theorem list_forall₂_getD_lv {xs₁ xs₂ : List KExpr}
    (hx : List.Forall₂ ExprLvEq xs₁ xs₂) (i : Nat) :
    ExprLvEq (xs₁.getD i default) (xs₂.getD i default) := by
  induction hx generalizing i with
  | nil => exact ExprLvEq.refl _
  | cons h _ ih =>
    cases i with
    | zero => exact h
    | succ i' => exact ih i'

private theorem forall₂_iff_getElem_lv {α β : Type _} {R : α → β → Prop}
    {xs : List α} {ys : List β} :
    List.Forall₂ R xs ys ↔
      xs.length = ys.length ∧ ∀ (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length), R xs[i] ys[i] := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp
    | cons _ _ => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.forall₂_cons, ih, List.length_cons, Nat.succ.injEq]
      constructor
      · rintro ⟨hxy, hlen, hrest⟩
        refine ⟨hlen, fun i h1 h2 => ?_⟩
        cases i with
        | zero => exact hxy
        | succ i' => exact hrest i' (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
      · rintro ⟨hlen, hall⟩
        exact ⟨hall 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _), hlen,
          fun i h1 h2 => hall (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)⟩

private theorem filterMapM_option_forall₂ {α β γ : Type _} {R : β → γ → Prop}
    {f₁ : α → Option (Option β)} {f₂ : α → Option (Option γ)}
    (hstep : ∀ a o₁, f₁ a = some o₁ → ∃ o₂, f₂ a = some o₂ ∧
      match o₁, o₂ with
      | none, none => True
      | some b, some c => R b c
      | _, _ => False) :
    ∀ {xs : List α} {ys₁ : List β}, xs.filterMapM f₁ = some ys₁ →
      ∃ ys₂, xs.filterMapM f₂ = some ys₂ ∧ List.Forall₂ R ys₁ ys₂ := by
  have hrev : ∀ {xs : List β} {ys : List γ}, List.Forall₂ R xs ys →
      List.Forall₂ R xs.reverse ys.reverse := by
    intro xs ys h
    induction h with
    | nil => exact .nil
    | cons h _ ih => simpa only [List.reverse_cons] using list_forall₂_append_gen ih (.cons h .nil)
  have hloop : ∀ (xs : List α) (acc₁ : List β) (acc₂ : List γ) (ys₁ : List β),
      List.Forall₂ R acc₁ acc₂ →
      List.filterMapM.loop f₁ xs acc₁ = some ys₁ →
      ∃ ys₂, List.filterMapM.loop f₂ xs acc₂ = some ys₂ ∧ List.Forall₂ R ys₁ ys₂ := by
    intro xs
    induction xs with
    | nil =>
      intro acc₁ acc₂ ys₁ hacc h1
      simp only [List.filterMapM.loop, pure, Option.some.injEq] at h1 ⊢
      subst h1; exact ⟨acc₂.reverse, rfl, hrev hacc⟩
    | cons x rest ih =>
      intro acc₁ acc₂ ys₁ hacc h1
      simp only [List.filterMapM.loop, bind, Option.bind_eq_some_iff] at h1
      obtain ⟨o₁, ho₁, hrest⟩ := h1
      obtain ⟨o₂, ho₂, hoRel⟩ := hstep x o₁ ho₁
      cases o₁ with
      | none =>
        cases o₂ with
        | none =>
          obtain ⟨ys₂, hys₂, hF2⟩ := ih acc₁ acc₂ ys₁ hacc hrest
          exact ⟨ys₂, by simp only [List.filterMapM.loop, bind, Option.bind, ho₂, hys₂], hF2⟩
        | some _ => exact False.elim hoRel
      | some b =>
        cases o₂ with
        | none => exact False.elim hoRel
        | some c =>
          obtain ⟨ys₂, hys₂, hF2⟩ := ih (b :: acc₁) (c :: acc₂) ys₁ (.cons hoRel hacc) hrest
          exact ⟨ys₂, by simp only [List.filterMapM.loop, bind, Option.bind, ho₂, hys₂], hF2⟩
  intro xs ys₁ h
  exact hloop xs [] [] ys₁ .nil h

theorem ClassGenLvEq.major {g₁ g₂ : ClassGen .anon} (h : ClassGenLvEq g₁ g₂) {c rP : Nat}
    {ifs₁ : List KExpr} {maj₁ : KExpr} (hm : g₁.major c rP = some (ifs₁, maj₁)) :
    ∃ ifs₂ maj₂, g₂.major c rP = some (ifs₂, maj₂) ∧
      ifs₁.length = ifs₂.length ∧
      (∀ (i : Nat) (fv₁ fv₂ : KExpr), ifs₁[i]? = some fv₁ → ifs₂[i]? = some fv₂ →
        fv₁ = .fvar (rP + i) fv₁.fvarTypeD ∧ fv₂ = .fvar (rP + i) fv₂.fvarTypeD ∧
        ExprLvEq fv₁.fvarTypeD fv₂.fvarTypeD) ∧
      ExprLvEq maj₁ maj₂ := by
  unfold ClassGen.major at hm ⊢
  dsimp only at hm ⊢
  obtain ⟨hind, _, hnIdx, hlv, hds⟩ := h.cls_getD c
  have hftEq := h.formerTys_getD c
  cases hi₁ : instPisWith (g₁.cls.getD c default).ds (g₁.formerTys.getD c default) with
  | none => rw [hi₁] at hm; cases hm
  | some inst₁ =>
    rw [hi₁] at hm
    obtain ⟨inst₂, hi₂, hinstEq⟩ := exprLvEq_instPisWith hds hftEq hi₁
    rw [hi₂]
    simp only [bind, Option.bind] at hm ⊢
    cases hop₁ : openPisAtFvars (g₁.cls.getD c default).nIdx inst₁ rP with
    | none => rw [hop₁] at hm; cases hm
    | some p₁ =>
      rw [hop₁] at hm
      simp only [pure, Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      obtain ⟨ifs₂, res₂, hop₂, hlen, hifs, _⟩ := exprLvEq_openPisAtFvars hinstEq hop₁
      rw [← hnIdx, hop₂]
      refine ⟨ifs₂, _, rfl, hlen, hifs, ?_⟩
      apply exprLvEq_mkAppN (hind ▸ ExprLvEq.const hlv)
      have hifsF2 : List.Forall₂ ExprLvEq p₁.1 ifs₂ := by
        rw [forall₂_iff_getElem_lv]
        refine ⟨hlen, fun i h1 h2 => ?_⟩
        obtain ⟨ha, hb, hty⟩ := hifs i p₁.1[i] ifs₂[i] (List.getElem?_eq_getElem h1)
          (List.getElem?_eq_getElem h2)
        rw [ha, hb]; exact .fvar hty
      exact list_forall₂_append_lv hds hifsF2

theorem ClassGenLvEq.motiveTy {g₁ g₂ : ClassGen .anon} (h : ClassGenLvEq g₁ g₂) {c d : Nat}
    {m₁ : KExpr} (hm : g₁.motiveTy c d = some m₁) :
    ∃ m₂, g₂.motiveTy c d = some m₂ ∧ ExprLvEq m₁ m₂ := by
  unfold ClassGen.motiveTy at hm ⊢
  cases hmaj₁ : g₁.major c d with
  | none => rw [hmaj₁] at hm; cases hm
  | some p₁ =>
    rw [hmaj₁] at hm
    simp only [bind, Option.bind, pure, Option.some.injEq] at hm
    subst hm
    obtain ⟨ifs₂, maj₂, hmaj₂, hlen, hifs, hmajEq⟩ := h.major hmaj₁
    rw [hmaj₂]
    refine ⟨_, rfl, ?_⟩
    apply exprLvEq_closeTelescope d
    · rw [forall₂_iff_getElem_lv]
      refine ⟨by simp [hlen], fun i h1 h2 => ?_⟩
      simp only [List.length_map] at h1 h2
      simp only [List.getElem_map, classBinder]
      obtain ⟨_, _, hty⟩ := hifs i p₁.1[i] ifs₂[i] (List.getElem?_eq_getElem h1)
        (List.getElem?_eq_getElem h2)
      exact ⟨hty, trivial⟩
    · rw [h.elim_eq]; exact .forallE hmajEq (ExprLvEq.refl _)

theorem ClassGenLvEq.ihParts {g₁ g₂ : ClassGen .anon} (h : ClassGenLvEq g₁ g₂)
    {t tele d : Nat} {w₁ w₂ : KExpr} {xs₁ idx₁ : List KExpr}
    (hw : ExprLvEq w₁ w₂) (hp : g₁.ihParts t tele w₁ d = some (xs₁, idx₁)) :
    ∃ xs₂ idx₂, g₂.ihParts t tele w₂ d = some (xs₂, idx₂) ∧
      xs₁.length = xs₂.length ∧
      (∀ (i : Nat) (fv₁ fv₂ : KExpr), xs₁[i]? = some fv₁ → xs₂[i]? = some fv₂ →
        fv₁ = .fvar (d + i) fv₁.fvarTypeD ∧ fv₂ = .fvar (d + i) fv₂.fvarTypeD ∧
        ExprLvEq fv₁.fvarTypeD fv₂.fvarTypeD) ∧
      List.Forall₂ ExprLvEq idx₁ idx₂ := by
  unfold ClassGen.ihParts at hp ⊢
  obtain ⟨_, hnPc, _, _, _⟩ := h.cls_getD t
  cases hop₁ : openPisAtFvars tele w₁ d with
  | none => rw [hop₁] at hp; cases hp
  | some p₁ =>
    rw [hop₁] at hp
    simp only [bind, Option.bind, pure, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨xs₂, leaf₂, hop₂, hlen, hxs, hleafEq⟩ := exprLvEq_openPisAtFvars hw hop₁
    rw [hop₂]
    refine ⟨xs₂, leaf₂.getAppArgs.drop (g₂.cls.getD t default).nPc, rfl, hlen, hxs, ?_⟩
    rw [← hnPc]
    exact list_forall₂_drop_lv _ (exprLvEq_getAppArgs hleafEq)

theorem ClassGenLvEq.minorTy {g₁ g₂ : ClassGen .anon} (h : ClassGenLvEq g₁ g₂)
    {c d : Nat} {x₁ x₂ : ClassCtor .anon} {m₁ : KExpr}
    (hx : x₁.cv.name = x₂.cv.name ∧ x₁.nF = x₂.nF ∧ x₁.kinds = x₂.kinds ∧
      ExprLvEq x₁.tyD x₂.tyD ∧ ExprLvEq x₁.tyN x₂.tyN)
    (hm : g₁.minorTy c x₁ d = some m₁) :
    ∃ m₂, g₂.minorTy c x₂ d = some m₂ ∧ ExprLvEq m₁ m₂ := by
  obtain ⟨hname, hnF, hkinds, htyD, htyN⟩ := hx
  unfold ClassGen.minorTy at hm ⊢
  dsimp only at hm ⊢
  obtain ⟨_, hnPc, _, hlv, hds⟩ := h.cls_getD c
  simp only [Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.some.injEq] at hm
  obtain ⟨⟨fvs₁, res₁⟩, hop₁, ws₁, hws₁, ihs₁, hihs₁, rfl⟩ := hm
  dsimp only at hws₁ hihs₁ ⊢
  obtain ⟨fvs₂, res₂, hop₂, hfvsLen, hfvs, hresEq⟩ := exprLvEq_openPisAtFvars htyD hop₁
  have hfvsF2 : List.Forall₂ ExprLvEq fvs₁ fvs₂ := by
    rw [forall₂_iff_getElem_lv]
    refine ⟨hfvsLen, fun i h1 h2 => ?_⟩
    obtain ⟨ha, hb, hty⟩ := hfvs i fvs₁[i] fvs₂[i] (List.getElem?_eq_getElem h1)
      (List.getElem?_eq_getElem h2)
    rw [ha, hb]; exact .fvar hty
  obtain ⟨ws₂, hws₂, hwsF2⟩ := exprLvEq_targetPiDomsWith hfvsF2 htyN hws₁
  set recs := (List.range x₁.nF).filterMap fun i =>
    match x₁.kinds.getD i .ordinary with
    | .recursive t tele => some (i, t, tele)
    | .ordinary => none
  have hmapM := mapM_option_forall₂ (R := fun a b : KExpr × BinderMeta => ExprLvEq a.1 b.1 ∧ a.2 = b.2)
    (f₁ := fun l =>
      let (i, t, tele) := recs.getD l default
      let e := d + x₁.nF + l
      (g₁.ihParts t tele (ws₁.getD i default) e).bind fun p =>
        some (closeTelescope (p.1.map g₁.binder) e
          (Expr.mkAppN (g₁.motVar t) (p.2 ++ [Expr.mkAppN (fvs₁.getD i default) p.1])), g₁.bm))
    (f₂ := fun l =>
      let (i, t, tele) := recs.getD l default
      let e := d + x₁.nF + l
      (g₂.ihParts t tele (ws₂.getD i default) e).bind fun p =>
        some (closeTelescope (p.1.map g₂.binder) e
          (Expr.mkAppN (g₂.motVar t) (p.2 ++ [Expr.mkAppN (fvs₂.getD i default) p.1])), g₂.bm))
    (by
      intro l hd₁ hhd₁
      dsimp only at hhd₁ ⊢
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at hhd₁
      obtain ⟨⟨xs₁, idx₁⟩, hihp₁, rfl⟩ := hhd₁
      obtain ⟨xs₂, idx₂, hihp₂, hxsLen, hxsEq, hidxF2⟩ :=
        h.ihParts (list_forall₂_getD_lv hwsF2 _) hihp₁
      rw [hihp₂]; dsimp only [Option.bind]
      refine ⟨_, rfl, ?_, h.bm_eq⟩
      apply exprLvEq_closeTelescope
      · rw [forall₂_iff_getElem_lv]
        refine ⟨by simp [hxsLen], fun q h1 h2 => ?_⟩
        simp only [List.length_map] at h1 h2
        simp only [List.getElem_map, ClassGen.binder]
        obtain ⟨_, _, hty⟩ := hxsEq q xs₁[q] xs₂[q] (List.getElem?_eq_getElem h1)
          (List.getElem?_eq_getElem h2)
        exact ⟨hty, h.bm_eq⟩
      · rw [h.motVar_eq]
        apply exprLvEq_mkAppN (ExprLvEq.refl _)
        have hxsF2 : List.Forall₂ ExprLvEq xs₁ xs₂ := by
          rw [forall₂_iff_getElem_lv]
          refine ⟨hxsLen, fun q h1 h2 => ?_⟩
          obtain ⟨ha, hb, hty⟩ := hxsEq q xs₁[q] xs₂[q] (List.getElem?_eq_getElem h1)
            (List.getElem?_eq_getElem h2)
          rw [ha, hb]; exact .fvar hty
        exact list_forall₂_append_lv hidxF2
          (.cons (exprLvEq_mkAppN (list_forall₂_getD_lv hfvsF2 _) hxsF2) .nil))
    hihs₁
  obtain ⟨ihs₂, hihs₂, hihsF2⟩ := hmapM
  rw [← hnF, ← hkinds]
  refine ⟨closeTelescope (fvs₂.map g₂.binder ++ ihs₂) d
    (Expr.mkAppN (g₂.motVar c)
      (res₂.getAppArgs.drop (g₂.cls.getD c default).nPc ++
        [Expr.mkAppN (.const x₂.cv.name (g₂.cls.getD c default).lvls) ((g₂.cls.getD c default).ds ++ fvs₂)])),
    ?_, ?_⟩
  · simp only [Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.some.injEq]
    exact ⟨⟨fvs₂, res₂⟩, hop₂, ws₂, hws₂, ihs₂, hihs₂, rfl⟩
  · apply exprLvEq_closeTelescope d
    · have hfvsB : List.Forall₂ (fun a b => ExprLvEq a.1 b.1 ∧ a.2 = b.2)
          (fvs₁.map g₁.binder) (fvs₂.map g₂.binder) := by
        rw [forall₂_iff_getElem_lv]
        refine ⟨by simp [hfvsLen], fun q h1 h2 => ?_⟩
        simp only [List.length_map] at h1 h2
        simp only [List.getElem_map, ClassGen.binder]
        obtain ⟨_, _, hty⟩ := hfvs q fvs₁[q] fvs₂[q] (List.getElem?_eq_getElem h1)
          (List.getElem?_eq_getElem h2)
        exact ⟨hty, h.bm_eq⟩
      exact list_forall₂_append_gen hfvsB hihsF2
    · rw [h.motVar_eq, ← hnPc, ← hname]
      apply exprLvEq_mkAppN (ExprLvEq.refl _)
      exact list_forall₂_append_lv (list_forall₂_drop_lv _ (exprLvEq_getAppArgs hresEq))
        (.cons (exprLvEq_mkAppN (.const hlv) (list_forall₂_append_lv hds hfvsF2)) .nil)

theorem ClassGenLvEq.prefixBinders_eq {g₁ g₂ : ClassGen .anon} (h : ClassGenLvEq g₁ g₂)
    {pre₁ : List (KExpr × BinderMeta)} (hp : g₁.prefixBinders = some pre₁) :
    ∃ pre₂, g₂.prefixBinders = some pre₂ ∧
      List.Forall₂ (fun a b => ExprLvEq a.1 b.1 ∧ a.2 = b.2) pre₁ pre₂ := by
  unfold ClassGen.prefixBinders at hp ⊢
  dsimp only at hp ⊢
  simp only [Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.some.injEq] at hp ⊢
  obtain ⟨slotBs₁, hsb₁, rfl⟩ := hp
  have hstep : ∀ (s : Nat) (hd₁ : KExpr × BinderMeta),
      (match g₁.slots.getD s default with
       | .motive _ =>
         (g₁.motiveTy ((List.range s).filter fun s' =>
           match g₁.slots.getD s' default with | .motive _ => true | _ => false).length
           (g₁.nP + s)).bind fun a => some (a, g₁.bm)
       | .minor c C _ =>
         ((g₁.ctors.getD c []).find? (·.cv.name == C)).bind fun x =>
           (g₁.minorTy c x (g₁.nP + s)).bind fun a => some (a, g₁.bm)) = some hd₁ →
      ∃ hd₂,
        (match g₂.slots.getD s default with
         | .motive _ =>
           (g₂.motiveTy ((List.range s).filter fun s' =>
             match g₂.slots.getD s' default with | .motive _ => true | _ => false).length
             (g₂.nP + s)).bind fun a => some (a, g₂.bm)
         | .minor c C _ =>
           ((g₂.ctors.getD c []).find? (·.cv.name == C)).bind fun x =>
             (g₂.minorTy c x (g₂.nP + s)).bind fun a => some (a, g₂.bm)) = some hd₂ ∧
        (ExprLvEq hd₁.1 hd₂.1 ∧ hd₁.2 = hd₂.2) := by
    intro s hd₁ hhd₁
    rw [← h.nP_eq, ← h.slots_eq]
    cases hgs : g₁.slots.getD s default with
    | motive _ =>
      rw [hgs] at hhd₁
      dsimp only at hhd₁ ⊢
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at hhd₁
      obtain ⟨m₁, hm₁, rfl⟩ := hhd₁
      obtain ⟨m₂, hm₂, hmEq⟩ := h.motiveTy hm₁
      rw [hm₂]; exact ⟨(m₂, g₂.bm), rfl, hmEq, h.bm_eq⟩
    | minor c C _ =>
      rw [hgs] at hhd₁
      dsimp only at hhd₁ ⊢
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at hhd₁
      obtain ⟨x₁, hfind₁, m₁, hm₁, rfl⟩ := hhd₁
      have hct_get : ∃ x₂, (g₂.ctors.getD c []).find? (·.cv.name == C) = some x₂ ∧
          x₁.cv.name = x₂.cv.name ∧ x₁.nF = x₂.nF ∧ x₁.kinds = x₂.kinds ∧
          ExprLvEq x₁.tyD x₂.tyD ∧ ExprLvEq x₁.tyN x₂.tyN := by
        have hct_f2 : List.Forall₂ (fun a b : ClassCtor .anon =>
            a.cv.name = b.cv.name ∧ a.nF = b.nF ∧ a.kinds = b.kinds ∧
            ExprLvEq a.tyD b.tyD ∧ ExprLvEq a.tyN b.tyN)
            (g₁.ctors.getD c []) (g₂.ctors.getD c []) := by
          by_cases hc : c < g₁.ctors.length
          · have hc2 : c < g₂.ctors.length := h.ctors_len ▸ hc
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc,
              List.getElem?_eq_getElem hc2, Option.getD_some]
            obtain ⟨hlen, hct⟩ := h.ctors_eq c _ _ (List.getElem?_eq_getElem hc)
              (List.getElem?_eq_getElem hc2)
            rw [forall₂_iff_getElem_lv]
            exact ⟨hlen, fun j h1 h2 => hct j _ _ (List.getElem?_eq_getElem h1)
              (List.getElem?_eq_getElem h2)⟩
          · have hc2 : ¬ c < g₂.ctors.length := by rw [← h.ctors_len]; exact hc
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hc),
              List.getElem?_eq_none (Nat.le_of_not_lt hc2), Option.getD_none]
            exact .nil
        have hfind_f2 : ∀ {l₁ l₂ : List (ClassCtor .anon)},
            List.Forall₂ (fun a b : ClassCtor .anon =>
              a.cv.name = b.cv.name ∧ a.nF = b.nF ∧ a.kinds = b.kinds ∧
              ExprLvEq a.tyD b.tyD ∧ ExprLvEq a.tyN b.tyN) l₁ l₂ →
            l₁.find? (·.cv.name == C) = some x₁ →
            ∃ x₂, l₂.find? (·.cv.name == C) = some x₂ ∧
              x₁.cv.name = x₂.cv.name ∧ x₁.nF = x₂.nF ∧ x₁.kinds = x₂.kinds ∧
              ExprLvEq x₁.tyD x₂.tyD ∧ ExprLvEq x₁.tyN x₂.tyN := by
          intro l₁ l₂ hf2
          induction hf2 with
          | nil => intro hf; cases hf
          | cons hhd _ ih =>
            intro hf
            simp only [List.find?_cons] at hf ⊢
            rw [← hhd.1]
            cases h0 : (_ == C) with
            | true =>
              rw [h0] at hf; injection hf with hf; subst hf
              exact ⟨_, rfl, hhd⟩
            | false => rw [h0] at hf; exact ih hf
        exact hfind_f2 hct_f2 hfind₁
      obtain ⟨x₂, hfind₂, hx⟩ := hct_get
      obtain ⟨m₂, hm₂, hmEq⟩ := h.minorTy hx hm₁
      rw [hfind₂]; dsimp only [Option.bind]
      rw [hm₂]; dsimp only [Option.bind]
      exact ⟨(m₂, g₂.bm), rfl, hmEq, h.bm_eq⟩
  have hsb₁' : (List.range g₁.slots.length).mapM (fun s =>
      match g₁.slots.getD s default with
      | .motive _ =>
        (g₁.motiveTy ((List.range s).filter fun s' =>
          match g₁.slots.getD s' default with | .motive _ => true | _ => false).length
          (g₁.nP + s)).bind fun a => some (a, g₁.bm)
      | .minor c C _ =>
        ((g₁.ctors.getD c []).find? (·.cv.name == C)).bind fun x =>
          (g₁.minorTy c x (g₁.nP + s)).bind fun a => some (a, g₁.bm)) = some slotBs₁ := by
    convert hsb₁ using 2
    funext s
    cases g₁.slots.getD s default with
    | motive _ =>
      dsimp only
      congr 1; congr 1; congr 1; congr 1; funext s'
      cases g₁.slots.getD s' default <;> rfl
    | minor _ _ _ => rfl
  obtain ⟨slotBs₂, hsb₂, hsbF2⟩ := mapM_option_forall₂ hstep hsb₁'
  refine ⟨g₂.params.map g₂.binder ++ slotBs₂, ⟨slotBs₂, ?_, rfl⟩, ?_⟩
  · convert hsb₂ using 2
    · funext s
      cases g₂.slots.getD s default with
      | motive _ =>
        dsimp only
        congr 1; congr 1; congr 1; congr 1; funext s'
        cases g₂.slots.getD s' default <;> rfl
      | minor _ _ _ => rfl
    · rw [h.slots_eq]
  · have hpB : List.Forall₂ (fun a b => ExprLvEq a.1 b.1 ∧ a.2 = b.2)
        (g₁.params.map g₁.binder) (g₂.params.map g₂.binder) := by
      rw [forall₂_iff_getElem_lv]
      refine ⟨by simp [h.params_len], fun i h1 h2 => ?_⟩
      simp only [List.length_map] at h1 h2
      simp only [List.getElem_map, ClassGen.binder]
      obtain ⟨_, _, hty⟩ := h.params_fvar i g₁.params[i] g₂.params[i]
        (List.getElem?_eq_getElem h1) (List.getElem?_eq_getElem h2)
      exact ⟨hty, h.bm_eq⟩
    exact list_forall₂_append_gen hpB hsbF2

theorem ClassGenLvEq.classGenRecTy_eq {g₁ g₂ : ClassGen .anon} (h : ClassGenLvEq g₁ g₂)
    (hpre : List.Forall₂ (fun a b => ExprLvEq a.1 b.1 ∧ a.2 = b.2) g₁.pre g₂.pre)
    {c : Nat} {gty₁ : KExpr} (hg : classGenRecTy g₁ c = some gty₁) :
    ∃ gty₂, classGenRecTy g₂ c = some gty₂ ∧ ExprLvEq gty₁ gty₂ := by
  unfold classGenRecTy at hg ⊢
  dsimp only at hg ⊢
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hg
  obtain ⟨⟨ifs₁, maj₁⟩, hmaj₁, rfl⟩ := hg
  obtain ⟨ifs₂, maj₂, hmaj₂, hlen, hifs, hmajEq⟩ := h.major hmaj₁
  rw [← hpre.length_eq, hmaj₂]
  refine ⟨_, rfl, ?_⟩
  apply exprLvEq_closeTelescope 0
  · have hifsB : List.Forall₂ (fun a b => ExprLvEq a.1 b.1 ∧ a.2 = b.2)
        (ifs₁.map g₁.binder) (ifs₂.map g₂.binder) := by
      rw [forall₂_iff_getElem_lv]
      refine ⟨by simp [hlen], fun i h1 h2 => ?_⟩
      simp only [List.length_map] at h1 h2
      simp only [List.getElem_map, ClassGen.binder]
      obtain ⟨_, _, hty⟩ := hifs i ifs₁[i] ifs₂[i]
        (List.getElem?_eq_getElem h1) (List.getElem?_eq_getElem h2)
      exact ⟨hty, h.bm_eq⟩
    exact list_forall₂_append_gen (list_forall₂_append_gen hpre hifsB) (.cons ⟨hmajEq, h.bm_eq⟩ .nil)
  · rw [h.motVar_eq]
    apply exprLvEq_mkAppN (ExprLvEq.refl _)
    have hifsF2 : List.Forall₂ ExprLvEq ifs₁ ifs₂ := by
      rw [forall₂_iff_getElem_lv]
      refine ⟨hlen, fun i h1 h2 => ?_⟩
      obtain ⟨ha, hb, hty⟩ := hifs i ifs₁[i] ifs₂[i]
        (List.getElem?_eq_getElem h1) (List.getElem?_eq_getElem h2)
      rw [ha, hb]; exact .fvar hty
    exact list_forall₂_append_lv hifsF2 (.cons (by rw [← hlen]; exact .fvar hmajEq) .nil)

theorem ClassGenLvEq.classGenRule_eq {g₁ g₂ : ClassGen .anon} (h : ClassGenLvEq g₁ g₂)
    (hpre : List.Forall₂ (fun a b => ExprLvEq a.1 b.1 ∧ a.2 = b.2) g₁.pre g₂.pre)
    {recOf : Nat → Option KKey} {rlvls : List Level} {c : Nat}
    {x₁ x₂ : ClassCtor .anon} {gen₁ : KExpr}
    (hx : x₁.cv.name = x₂.cv.name ∧ x₁.nF = x₂.nF ∧ x₁.kinds = x₂.kinds ∧
      ExprLvEq x₁.tyD x₂.tyD ∧ ExprLvEq x₁.tyN x₂.tyN)
    (hg : classGenRule g₁ recOf rlvls c x₁ = some gen₁) :
    ∃ gen₂, classGenRule g₂ recOf rlvls c x₂ = some gen₂ ∧ ExprLvEq gen₁ gen₂ := by
  obtain ⟨hname, hnF, hkinds, htyD, htyN⟩ := hx
  unfold classGenRule at hg ⊢
  dsimp only at hg ⊢
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hg
  obtain ⟨⟨s, sl⟩, hfind, ⟨fvs₁, res₁⟩, hop₁, ws₁, hws₁, ihs₁, hihs₁, rfl⟩ := hg
  obtain ⟨fvs₂, res₂, hop₂, hfvsLen, hfvs, _⟩ := exprLvEq_openPisAtFvars htyD hop₁
  have hfvsF2 : List.Forall₂ ExprLvEq fvs₁ fvs₂ := by
    rw [forall₂_iff_getElem_lv]
    refine ⟨hfvsLen, fun i h1 h2 => ?_⟩
    obtain ⟨ha, hb, hty⟩ := hfvs i fvs₁[i] fvs₂[i]
      (List.getElem?_eq_getElem h1) (List.getElem?_eq_getElem h2)
    rw [ha, hb]; exact .fvar hty
  obtain ⟨ws₂, hws₂, hwsF2⟩ := exprLvEq_targetPiDomsWith hfvsF2 htyN hws₁
  have hpvarsF2 : List.Forall₂ ExprLvEq
      ((List.range g₁.pre.length).map fun i => if i < g₁.nP then g₁.params.getD i default else g₁.slotVar (i - g₁.nP))
      ((List.range g₂.pre.length).map fun i => if i < g₂.nP then g₂.params.getD i default else g₂.slotVar (i - g₂.nP)) := by
    rw [forall₂_iff_getElem_lv]
    refine ⟨by simp [hpre.length_eq], fun i h1 h2 => ?_⟩
    simp only [List.length_map, List.length_range] at h1 h2
    simp only [List.getElem_map, List.getElem_range, ← h.nP_eq]
    split
    · by_cases hp : i < g₁.params.length
      · have hp2 : i < g₂.params.length := h.params_len ▸ hp
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp,
          List.getElem?_eq_getElem hp2, Option.getD_some]
        obtain ⟨ha, hb, hty⟩ := h.params_fvar i _ _ (List.getElem?_eq_getElem hp)
          (List.getElem?_eq_getElem hp2)
        rw [ha, hb]; exact .fvar hty
      · have hp2 : ¬ i < g₂.params.length := by rw [← h.params_len]; exact hp
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hp),
          List.getElem?_eq_none (Nat.le_of_not_lt hp2), Option.getD_none]
        exact ExprLvEq.refl _
    · rw [h.slotVar_eq]; exact ExprLvEq.refl _
  let f₁ : Nat → Option (Option KExpr) := fun i =>
    match x₁.kinds.getD i .ordinary with
    | .ordinary => some none
    | .recursive t tele =>
      (g₁.ihParts t tele (ws₁.getD i default) (g₁.pre.length + x₁.nF)).bind fun p =>
        (recOf t).bind fun r =>
          some (some (closeLams (p.1.map g₁.binder) (g₁.pre.length + x₁.nF)
            (Expr.mkAppN (.const r rlvls)
              (((List.range g₁.pre.length).map fun i =>
                  if i < g₁.nP then g₁.params.getD i default else g₁.slotVar (i - g₁.nP)) ++
                p.2 ++ [Expr.mkAppN (fvs₁.getD i default) p.1]))))
  let f₂ : Nat → Option (Option KExpr) := fun i =>
    match x₂.kinds.getD i .ordinary with
    | .ordinary => some none
    | .recursive t tele =>
      (g₂.ihParts t tele (ws₂.getD i default) (g₂.pre.length + x₂.nF)).bind fun p =>
        (recOf t).bind fun r =>
          some (some (closeLams (p.1.map g₂.binder) (g₂.pre.length + x₂.nF)
            (Expr.mkAppN (.const r rlvls)
              (((List.range g₂.pre.length).map fun i =>
                  if i < g₂.nP then g₂.params.getD i default else g₂.slotVar (i - g₂.nP)) ++
                p.2 ++ [Expr.mkAppN (fvs₂.getD i default) p.1]))))
  have hf_step : ∀ (i : Nat) (o₁ : Option KExpr), f₁ i = some o₁ →
      ∃ o₂, f₂ i = some o₂ ∧
        match o₁, o₂ with
        | none, none => True
        | some e₁, some e₂ => ExprLvEq e₁ e₂
        | _, _ => False := by
    intro i o₁ h1
    dsimp only [f₁, f₂] at h1 ⊢
    rw [← hkinds, ← hpre.length_eq, ← hnF]
    cases hk : x₁.kinds.getD i .ordinary with
    | ordinary =>
      rw [hk] at h1; injection h1 with h1; subst h1
      exact ⟨none, rfl, trivial⟩
    | recursive t tele =>
      rw [hk] at h1
      dsimp only at h1 ⊢
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h1
      obtain ⟨⟨xs₁, idx₁⟩, hihp₁, r, hr, rfl⟩ := h1
      obtain ⟨xs₂, idx₂, hihp₂, hxsLen, hxsEq, hidxF2⟩ :=
        h.ihParts (list_forall₂_getD_lv hwsF2 i) hihp₁
      rw [hihp₂]; dsimp only [Option.bind]
      rw [hr]; dsimp only [Option.bind]
      refine ⟨some _, rfl, ?_⟩
      apply exprLvEq_closeLams
      · rw [forall₂_iff_getElem_lv]
        refine ⟨by simp [hxsLen], fun q h1 h2 => ?_⟩
        simp only [List.length_map] at h1 h2
        simp only [List.getElem_map, ClassGen.binder]
        obtain ⟨_, _, hty⟩ := hxsEq q xs₁[q] xs₂[q]
          (List.getElem?_eq_getElem h1) (List.getElem?_eq_getElem h2)
        exact ⟨hty, h.bm_eq⟩
      · apply exprLvEq_mkAppN (ExprLvEq.refl _)
        have hxsF2 : List.Forall₂ ExprLvEq xs₁ xs₂ := by
          rw [forall₂_iff_getElem_lv]
          refine ⟨hxsLen, fun q h1 h2 => ?_⟩
          obtain ⟨ha, hb, hty⟩ := hxsEq q xs₁[q] xs₂[q]
            (List.getElem?_eq_getElem h1) (List.getElem?_eq_getElem h2)
          rw [ha, hb]; exact .fvar hty
        have hpv' : List.Forall₂ ExprLvEq
            ((List.range g₁.pre.length).map fun i => if i < g₁.nP then g₁.params.getD i default else g₁.slotVar (i - g₁.nP))
            ((List.range g₁.pre.length).map fun i => if i < g₂.nP then g₂.params.getD i default else g₂.slotVar (i - g₂.nP)) := by
          simpa only [← hpre.length_eq] using hpvarsF2
        exact list_forall₂_append_lv (list_forall₂_append_lv hpv' hidxF2)
          (.cons (exprLvEq_mkAppN (list_forall₂_getD_lv hfvsF2 i) hxsF2) .nil)
  have hihs₁' : (List.range x₁.nF).filterMapM f₁ = some ihs₁ := by
    convert hihs₁ using 2
  obtain ⟨ihs₂, hihs₂, hihsF2⟩ := filterMapM_option_forall₂ (R := ExprLvEq) (f₂ := f₂)
    (fun i o₁ ho₁ => by
      obtain ⟨o₂, ho₂, hrel⟩ := hf_step i o₁ ho₁
      refine ⟨o₂, ho₂, ?_⟩
      cases o₁ <;> cases o₂ <;> exact hrel) hihs₁'
  refine ⟨closeLams (g₂.pre ++ fvs₂.map g₂.binder) 0 (Expr.mkAppN (g₂.slotVar s) (fvs₂ ++ ihs₂)), ?_, ?_⟩
  · rw [← h.slots_eq, ← hname, ← hnF, ← hpre.length_eq]
    simp only [Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.some.injEq]
    refine ⟨⟨s, sl⟩, hfind, ⟨fvs₂, res₂⟩, hop₂, ws₂, hws₂, ihs₂, ?_, rfl⟩
    convert hihs₂ using 2
    · funext i
      dsimp only [f₂]
      rw [← hpre.length_eq, ← hnF]
      cases x₂.kinds.getD i .ordinary <;> rfl
  · apply exprLvEq_closeLams 0
    · have hfvsB : List.Forall₂ (fun a b => ExprLvEq a.1 b.1 ∧ a.2 = b.2)
          (fvs₁.map g₁.binder) (fvs₂.map g₂.binder) := by
        rw [forall₂_iff_getElem_lv]
        refine ⟨by simp [hfvsLen], fun i h1 h2 => ?_⟩
        simp only [List.length_map] at h1 h2
        simp only [List.getElem_map, ClassGen.binder]
        obtain ⟨_, _, hty⟩ := hfvs i fvs₁[i] fvs₂[i]
          (List.getElem?_eq_getElem h1) (List.getElem?_eq_getElem h2)
        exact ⟨hty, h.bm_eq⟩
      exact list_forall₂_append_gen hpre hfvsB
    · rw [h.slotVar_eq]
      exact exprLvEq_mkAppN (ExprLvEq.refl _) (list_forall₂_append_lv hfvsF2 hihsF2)

/-! ## Section 4: Preparation utilities -/

/-- When `off ≤ 1` and every level parameter in `e` lies in `(List.range bnl).map (off + ·)`,
`shiftExpr off (invPosOf (recLevelParams bnl off) e) = e`. -/
theorem shiftExpr_invPosOf_of_shifted {bnl off : Nat} (hoff : off ≤ 1) :
    ∀ {e : KExpr},
      e.allLevelParamsDefined ((List.range bnl).map (off + ·)) = true →
      shiftExpr off (invPosOf (recLevelParams bnl off) e) = e := by
  have hlv : ∀ {l : Level},
      l.allParamsDefined ((List.range bnl).map (off + ·)) = true →
      shiftLevel off (invPosLevel (recLevelParams bnl off) l) = l := by
    intro l
    induction l with
    | zero => intro _; rfl
    | succ l ih => intro h; exact congrArg Level.succ (ih h)
    | max a b iha ihb =>
      intro h; simp only [Level.allParamsDefined, Bool.and_eq_true] at h
      exact congrArg₂ Level.max (iha h.1) (ihb h.2)
    | imax a b iha ihb =>
      intro h; simp only [Level.allParamsDefined, Bool.and_eq_true] at h
      exact congrArg₂ Level.imax (iha h.1) (ihb h.2)
    | param p =>
      intro h
      simp only [Level.allParamsDefined, List.contains_iff_mem, List.mem_map, List.mem_range] at h
      obtain ⟨j, hj, rfl⟩ := h
      have h1 : invPosLevel (recLevelParams bnl off) (.param (off + j)) = .param j :=
        invPosLevel_blockParam hoff hj
      rw [h1]; rfl
  have hpw : ∀ {pw : Ix.Kernel.PropWhen},
      pw.paramsDefined ((List.range bnl).map (off + ·)) = true →
      shiftPW off (Level.substPW (List.range (recLevelParams bnl off).length)
        ((recLevelParams bnl off).map .param) pw) = pw := by
    intro pw h
    apply Ix.Kernel.PropWhen.eq_of_holds
    intro φ
    rw [holds_shiftPW, Ix.Kernel.Level.holds_substPW]
    apply Ix.Kernel.PropWhen.holds_ext h
    intro p hp
    rw [List.mem_map] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    rw [List.mem_range] at hj
    rw [← Ix.Kernel.Level.eval_subst_go]
    have hinv := invPosLevel_blockParam hoff hj
    unfold invPosLevel at hinv
    have hgo : Level.subst.go (List.range (recLevelParams bnl off).length)
        ((recLevelParams bnl off).map .param) (off + j) = .param j := by
      simpa [Level.subst] using hinv
    rw [hgo]; rfl
  intro e
  induction e with
  | bvar _ | lit _ => intro _; rfl
  | fvar _ _ ih => intro h; exact congrArg (Expr.fvar _) (ih h)
  | sort _ => intro h; exact congrArg Expr.sort (hlv h)
  | const n us =>
    intro h
    simp only [Expr.allLevelParamsDefined, List.all_eq_true] at h
    simp only [invPosOf, Expr.instantiateLevelParams, shiftExpr, List.map_map]
    congr 1
    induction us with
    | nil => rfl
    | cons u rest ih =>
      simp only [List.map_cons, Function.comp_apply]
      exact congrArg₂ List.cons (hlv (h u (by simp))) (ih fun l hl => h l (by simp [hl]))
  | app _ _ ihf iha =>
    intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    exact congrArg₂ Expr.app (ihf h.1) (iha h.2)
  | lam _ _ m iht ihb =>
    intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    have h1 := iht h.1.1; have h2 := ihb h.1.2; have h3 := hpw h.2
    unfold invPosOf at h1 h2 ⊢
    simp only [Expr.instantiateLevelParams, shiftExpr]
    rw [h1, h2, h3]
  | forallE _ _ m iht ihb =>
    intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    have h1 := iht h.1.1; have h2 := ihb h.1.2; have h3 := hpw h.2
    unfold invPosOf at h1 h2 ⊢
    simp only [Expr.instantiateLevelParams, shiftExpr]
    rw [h1, h2, h3]
  | letE _ _ _ _ iht ihv ihb =>
    intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    have h1 := iht h.1.1; have h2 := ihv h.1.2; have h3 := ihb h.2
    unfold invPosOf at h1 h2 h3 ⊢
    simp only [Expr.instantiateLevelParams, shiftExpr]
    rw [h1, h2, h3]
  | proj _ _ _ ih => intro h; exact congrArg (Expr.proj _ _) (ih h)

/-! ## Section 4: Preparation utilities -/

/-- `Core.rprjAddr rb k` is injective on `k < rs.size` via the stored projection records. -/
theorem rprjAddr_inj_of_famRec {E₀ : Ixon.Env} {rb : _root_.Address} {crb : Ixon.Constant}
    {rs : Array Ixon.MutConst} (hfrr : Typing.FamRecRecord E₀ rb crb rs)
    (hrs_u64 : rs.size < UInt64.size)
    {k₁ k₂ : Nat} (hk₁ : k₁ < rs.size) (hk₂ : k₂ < rs.size)
    (heq : Core.rprjAddr rb k₁ = Core.rprjAddr rb k₂) : k₁ = k₂ := by
  obtain ⟨rc₁, hrc₁⟩ := hfrr.recrs (rs[k₁]'hk₁) (by simp)
  obtain ⟨rc₂, hrc₂⟩ := hfrr.recrs (rs[k₂]'hk₂) (by simp)
  have hm₁ : rs[k₁]? = some (.recr rc₁) := by rw [Array.getElem?_eq_getElem hk₁, hrc₁]
  have hm₂ : rs[k₂]? = some (.recr rc₂) := by rw [Array.getElem?_eq_getElem hk₂, hrc₂]
  have h1 := hfrr.members k₁ (.recr rc₁) hm₁
  have h2 := hfrr.members k₂ (.recr rc₂) hm₂
  rw [LoadedReads.memberAddr_recr] at h1 h2
  rw [heq] at h1
  have hc := Option.some.inj (h1.symm.trans h2)
  have hi := congrArg Ixon.Constant.info hc
  simp only [memberProjection] at hi
  injection hi with hp
  have hidx : k₁.toUInt64 = k₂.toUInt64 := congrArg Ixon.RecursorProj.idx hp
  have h1n : k₁.toUInt64.toNat = k₁ := by
    change (UInt64.ofNat k₁).toNat = k₁
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (Nat.lt_trans hk₁ hrs_u64)
  have h2n : k₂.toUInt64.toNat = k₂ := by
    change (UInt64.ofNat k₂).toNat = k₂
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (Nat.lt_trans hk₂ hrs_u64)
  rw [← h1n, ← h2n, hidx]

/-- `Core.cprjAddr b i j` is injective on `j < ind.ctors.size` when `R` is `UsedClosed` and holds `b`. -/
theorem cprjAddr_inj_of_usedClosed {R : Ixon.Env} {b : _root_.Address} {cb : Ixon.Constant}
    {ms : Array Ixon.MutConst} {i : Nat} {ind : Ixon.Inductive}
    (hcl : IxVM.Consistency.UsedClosed R) (hcb : recordOf R b = some cb) (hms : cb.info = .muts ms)
    (hm : ms[i]? = some (.indc ind)) (hsz_u64 : ind.ctors.size < UInt64.size)
    {j₁ j₂ : Nat} (hj₁ : j₁ < ind.ctors.size) (hj₂ : j₂ < ind.ctors.size)
    (heq : Core.cprjAddr b i j₁ = Core.cprjAddr b i j₂) : j₁ = j₂ := by
  have h1 := (hcl.2 b cb ms hcb hms i (.indc ind) hm).2 ind rfl j₁ hj₁
  have h2 := (hcl.2 b cb ms hcb hms i (.indc ind) hm).2 ind rfl j₂ hj₂
  rw [LoadedReads.ctorAddr_eq_cprjAddr, heq] at h1
  rw [LoadedReads.ctorAddr_eq_cprjAddr] at h2
  have hc := Option.some.inj (h1.symm.trans h2)
  have hi := congrArg Ixon.Constant.info hc
  simp only [constructorProjection] at hi
  injection hi with hp
  have hcj : j₁.toUInt64 = j₂.toUInt64 := congrArg Ixon.ConstructorProj.cidx hp
  have h1n : j₁.toUInt64.toNat = j₁ := by
    change (UInt64.ofNat j₁).toNat = j₁
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (Nat.lt_trans hj₁ hsz_u64)
  have h2n : j₂.toUInt64.toNat = j₂ := by
    change (UInt64.ofNat j₂).toNat = j₂
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (Nat.lt_trans hj₂ hsz_u64)
  rw [← h1n, ← h2n, hcj]

theorem key_ne_projTableName_of_isBaseKey {k T : KKey} (h : isBaseKey k = true) :
    k ≠ Ix.Kernel.projTableName T := by
  intro heq; rw [heq] at h; cases h

theorem not_natOpName_of_id {a : _root_.Address} :
    Ix.Kernel.natOpNames.contains (Key.id a : Key .anon) = false := by
  simp [Ix.Kernel.natOpNames]

theorem recRuleEtaOf_consRecs {env : Env .anon} {recs : List (UniformRecSpec .anon)}
    (hext : EnvExt env (consRecs recs env)) (recName ctor : KKey) :
    Ix.Kernel.recRuleEtaOf (consRecs recs env).find? recName ctor =
      Ix.Kernel.recRuleEtaOf env.find? recName ctor := by
  unfold Ix.Kernel.recRuleEtaOf
  cases hc : (consRecs recs env).find? ctor with
  | none =>
    cases ho : env.find? ctor with
    | none => rfl
    | some ci => rw [hext.find ho] at hc; cases hc
  | some ci =>
    cases ci with
    | ctorInfo cvj nP nF =>
      have ho : env.find? ctor = some (.ctorInfo cvj nP nF) :=
        consRecs_find?_nonRec hc (fun _ _ _ _ h => nomatch h)
      rw [ho]; dsimp only
      cases (cvj.type.piResult).getAppFn with
      | const T us =>
        dsimp only
        cases ht : (consRecs recs env).find? T with
        | none =>
          cases hto : env.find? T with
          | none => rfl
          | some ciT => rw [hext.find hto] at ht; cases ht
        | some ciT =>
          cases ciT with
          | indInfo cvT caps =>
            have hto : env.find? T = some (.indInfo cvT caps) :=
              consRecs_find?_nonRec ht (fun _ _ _ _ h => nomatch h)
            rw [hto]
          | _ =>
            cases hto : env.find? T with
            | none => rfl
            | some ciT' =>
              have := hext.find hto
              rw [ht] at this
              injection this with heq; subst heq; rfl
      | _ => rfl
    | _ =>
      cases ho : env.find? ctor with
      | none => rfl
      | some ci' =>
        have := hext.find ho
        rw [hc] at this
        injection this with heq; subst heq; rfl

theorem recLevelParams_eq_recLps {bnl off : Nat} (hoff : off ≤ 1) :
    recLevelParams bnl off =
      Ix.Kernel.Reader.recLps (decide (bnl + off = bnl + 1)) (List.range bnl) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hoff with rfl | rfl <;>
    simp [recLevelParams, Ix.Kernel.Reader.recLps]

theorem wrapAt_ind_none {t : Ix.Kernel.RoleTable} (htwf : t.wf = true)
    {E₀ : Ixon.Env} {a : _root_.Address} {c : Ixon.Constant} {ip : Ixon.InductiveProj}
    (hc : recordOf E₀ a = some c) (hip : c.info = .iPrj ip) :
    wrapAt t E₀ (Core.keyOf t a) = some none := by
  unfold wrapAt
  rw [show Core.keyOf t a = IxVM.Consistency.keyOf t a from rfl,
    Binding.FamilyFlat.keyAddr_keyOf htwf]
  dsimp only
  unfold defnAt
  rw [hc]
  dsimp only
  rw [hip]

end IxVM.Refinement.Assembly
