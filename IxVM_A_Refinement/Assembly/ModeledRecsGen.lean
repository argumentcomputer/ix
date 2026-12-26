import IxVM_A_Refinement.Assembly.ModeledRecsPrep

/-! # Checked-route `ClassGen` and `UniformRecsProof` assembly (`ModeledRecsGen`)

Stage 2 of checked-route modeled recursor block preparation: constructs `spec : UniformBlockSpec`,
`w : UniformRecsWitness`, and `UniformRecsProof rulesJW env spec (consRecs spec.recs env) w` from
`ModeledRecsObsBundle` and `ModeledRecsCertBundle`.

1. **Section 1**: Level-shift scoping, `peelMotiveParams`/`fieldsClassify` joint `constsResolve` +
   `allLevelParamsDefined` propagation, `fieldsClassify` extraction from `recTypeAt`, `lowerBVars`
   scoping for `.nested` pins, `ClassGen` congruence helpers, `loadedAt` -> `constsResolve`, and
   `reservedBasisNames` exclusion for `.rPrj` records.
2. **Section 2**: Root-constructor-only `ClassGen` transport (`recPos_change_root_ctors`) for
   `RecPosFieldD` / `RecPosContMem` / `RecPosContCtor` / `RecPosTeleD`, letting Pass 1 (`ctxL₀`)
   discharges of `RecRootCtorWalkJ` and `aux_seeds` move directly to Pass 2 (`g_env`) without
   re-running certificate lifting.
3. **Section 3**: Parameterized two-`ClassGen` builder (`g_recon` + `g_env`) proving
   `FlatClassGenAligned V f flat fop off np lpsR g_recon` and `ClassGenLvEq g_recon g_env`
   for any valid `effNorm` choice.
4. **Section 4**: `ModeledRecsGenBundle` and `build_uniform_recs_proof` (Pass 1 `ctxL₀`,
   Pass 2 `effNorm`, full `UniformRecsProof`, and constructor `piResult` head export).
-/

universe u

set_option maxHeartbeats 1600000
set_option maxRecDepth 200000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

namespace IxVM.Refinement.Assembly

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM_A (F)

private theorem forall₂_iff_getElem_mrg {α β : Type _} {R : α → β → Prop} {l₁ : List α} {l₂ : List β} :
    List.Forall₂ R l₁ l₂ ↔
      ∃ _ : l₁.length = l₂.length, ∀ i (h₁ : i < l₁.length) (h₂ : i < l₂.length), R l₁[i] l₂[i] := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp
  | cons a tl ih =>
    cases l₂ with
    | nil => simp
    | cons b tl' =>
      simp only [List.forall₂_cons, List.length_cons, Nat.add_right_cancel_iff, ih]
      constructor
      · rintro ⟨hab, hl, htl⟩
        refine ⟨hl, fun i h₁ h₂ => ?_⟩
        cases i with
        | zero => exact hab
        | succ i' => exact htl i' (Nat.lt_of_succ_lt_succ h₁) (Nat.lt_of_succ_lt_succ h₂)
      · rintro ⟨hl, h⟩
        exact ⟨h 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _), hl,
          fun i h₁ h₂ => h (i + 1) (Nat.succ_lt_succ h₁) (Nat.succ_lt_succ h₂)⟩
open IxVM.Consistency
open Ix.Kernel (Mode Env EnvExt Expr Key Level LevelParam BinderMeta PropWhen
  ConstantInfo ConstantVal IndCaps RecRule RecRuleFire openPisAtFvars instPisWith
  targetCtorAt targetPiDomsWith TargetMajor ClassField ClassCtor ClassSlot ClassRead
  ClassGen classGenRecTy classGenRule)
open Ix.Kernel.Semantics (NativeFam ConstantValCheckJ WrapRel letFree)
open Ix.Kernel.Model (rulesJ StoreArR ConstArR ArRes)
open Ix.Kernel.Model.Uniform (JudgementsW rulesJW ExprEqPW FvarLeavesMatch exprMemberFree
  PosCtx UniformBlockSpec UniformMemberSpec UniformCtorSpec UniformRecSpec
  UniformRecsWitness UniformRecsProof RecCtorCheckedJ RecRootCtorWalkJ
  RecPosFieldD RecPosContMem RecPosContCtor RecPosTeleD RecClassMatchJ RecFieldK53J
  rootMemberTargets rootHoleCls recNfBackMap recContTargets pushHoleCls
  uInstPisWith uReplaceFVars uNestCrest uNestKeyMap uNestCanonSub uReplaceApps
  consRecs consRecsBare)
open IxVM.Refinement.Core (KExpr KLevel KKey ExprLvEq LvEqList CoreGood CoreEnvFacts
  ScopedLoadFacts)

private theorem instLP_nil_mrg (us : List Level) (e : KExpr) :
    e.instantiateLevelParams [] us = e := by
  have h1 : ∀ u, Level.subst [] us u = Level.subst [] [] u := by
    intro u; induction u with
    | zero | param _ => rfl
    | succ _ ih => simp [Level.subst, ih]
    | max _ _ ih1 ih2 | imax _ _ ih1 ih2 => simp [Level.subst, ih1, ih2]
  have h2 : ∀ pw, Level.substPW [] us pw = Level.substPW [] [] pw := fun _ => rfl
  have h3 : e.instantiateLevelParams [] us = e.instantiateLevelParams [] [] := by
    induction e with
    | bvar _ | lit _ => rfl
    | fvar _ _ ih => simp [Expr.instantiateLevelParams, ih]
    | sort _ => simp [Expr.instantiateLevelParams, h1]
    | const _ _ => simp [Expr.instantiateLevelParams, List.map_congr_left fun u _ => h1 u]
    | app _ _ ihf iha => simp [Expr.instantiateLevelParams, ihf, iha]
    | lam _ _ _ iht ihb | forallE _ _ _ iht ihb => simp [Expr.instantiateLevelParams, iht, ihb, h2]
    | letE _ _ _ _ iht ihv ihb => simp [Expr.instantiateLevelParams, iht, ihv, ihb]
    | proj _ _ _ ih => simp [Expr.instantiateLevelParams, ih]
  rw [h3]; exact Expr.instantiateLevelParams_self [] e
open IxVM.Refinement.Binding
open IxVM.Refinement.Binding.FamilyFlat (FlatEntry FlatView Held derivedFlatAt loadedAt
  peelForalls exprInstLevels exprInstLevelsWalk mutsRoot)
open IxVM.Refinement.Binding.FamilyRecon (ReconView IndData StoreLevelsOk StoreIndParamsOk
  indDataAt ctorAt defnAt unfoldAt wrapAt recTypeAt ruleBodies flatOwnParams flatTotalCtors
  ctorsBefore RKeysAt elimLevel recAddrs peelAll peelMotiveParams peelCtorParams
  fieldsClassify isRecField collectDoms allMotives allMinors minorDoms minorAt
  whnfTele wrapForalls)
open IxVM.Refinement.KernelLevels (substLevel substLevelList levelMax levelIMax levelMaxGo
  levelMaxOffsets levelMaxSubsumes levelExplicitVal)
open IxVM.Refinement.Decl (ModeledRecsObsData ModeledRecEntryObs recLevelParams
  recLevelParams_length invPosLevel invPosOf ruleGenPos buildFlatSlots kindsOfFields
  FlatClassEntryAligned FlatClassGenAligned substBVars noLooseIn)
open IxVM.Refinement.Typing (FamRecRecord FoldClauseWith StepStore IndBlockFacts RecordsFor
  ModeledBlockCertData certRootHoleTargets certSubstHoles CertWsGoal)

/-! ## Section 1: Pure level, `fieldsClassify`, `lowerBVars`, and hygiene helpers -/

private theorem shiftLevel_allParamsDefined_iff {bnl off : Nat} :
    ∀ {l : Level},
      (shiftLevel off l).allParamsDefined (List.range (bnl + off)) = true ↔
        l.allParamsDefined (List.range bnl) = true
  | .zero => Iff.rfl
  | .succ l => shiftLevel_allParamsDefined_iff (l := l)
  | .max a b => by
    simp only [shiftLevel, Level.allParamsDefined, Bool.and_eq_true,
      shiftLevel_allParamsDefined_iff (l := a), shiftLevel_allParamsDefined_iff (l := b)]
  | .imax a b => by
    simp only [shiftLevel, Level.allParamsDefined, Bool.and_eq_true,
      shiftLevel_allParamsDefined_iff (l := a), shiftLevel_allParamsDefined_iff (l := b)]
  | .param i => by
    simp only [shiftLevel, Level.allParamsDefined, List.contains_iff_mem, List.mem_range]
    omega

private theorem shiftLevel_allParamsDefined_shifted {bnl off : Nat} :
    ∀ {l : Level},
      l.allParamsDefined (List.range bnl) = true →
      (shiftLevel off l).allParamsDefined ((List.range bnl).map (off + ·)) = true := by
  intro l
  induction l with
  | zero => intro _; rfl
  | succ l ih => intro h; exact ih h
  | max a b iha ihb =>
    intro h; simp only [Level.allParamsDefined, Bool.and_eq_true] at h
    simp [shiftLevel, Level.allParamsDefined, iha h.1, ihb h.2]
  | imax a b iha ihb =>
    intro h; simp only [Level.allParamsDefined, Bool.and_eq_true] at h
    simp [shiftLevel, Level.allParamsDefined, iha h.1, ihb h.2]
  | param i =>
    intro h
    simp only [Level.allParamsDefined, List.contains_iff_mem, List.mem_range] at h
    simp only [shiftLevel, Level.allParamsDefined, List.contains_iff_mem, List.mem_map, List.mem_range]
    exact ⟨i, h, rfl⟩

private theorem shiftPW_ifAllZero (off : Nat) (ps : List LevelParam) :
    shiftPW off (.ifAllZero ps) = .ifAllZero (ps.map (off + ·)) := by
  apply PropWhen.eq_of_holds
  intro φ
  rw [show (shiftPW off (.ifAllZero ps)).holds φ = (PropWhen.ifAllZero ps).holds (fun p => φ (off + p)) by
    have hgo : ∀ qs : List LevelParam,
        (PropWhen.bindZ.go (fun p => PropWhen.ifAllZero [off + p]) qs).holds φ =
          (PropWhen.ifAllZero qs).holds (fun p => φ (off + p)) := by
      intro qs
      induction qs with
      | nil => simp [PropWhen.bindZ.go]
      | cons q rest ih =>
        show ((PropWhen.ifAllZero [off + q]).inter _).holds φ = _
        rw [PropWhen.holds_inter, ih]
        simp [PropWhen.holds_ifAllZero]
    unfold shiftPW; rw [PropWhen.bindZ_ifAllZero]; exact hgo ps]
  simp [PropWhen.holds_ifAllZero, List.all_map, Function.comp_def]

private theorem shiftPW_paramsDefined_iff {bnl off : Nat} (pw : PropWhen) :
    (shiftPW off pw).paramsDefined (List.range (bnl + off)) = true ↔
      pw.paramsDefined (List.range bnl) = true := by
  cases pw with
  | never => simp [shiftPW]
  | ifAllZero ps =>
    rw [shiftPW_ifAllZero, PropWhen.paramsDefined_ifAllZero, PropWhen.paramsDefined_ifAllZero]
    simp only [List.all_eq_true, List.mem_map, List.contains_iff_mem, List.mem_range]
    constructor
    · intro h p hp; have := h (off + p) ⟨p, hp, rfl⟩; omega
    · rintro h _ ⟨p, hp, rfl⟩; have := h p hp; omega

private theorem shiftPW_paramsDefined_shifted {bnl off : Nat} {pw : PropWhen}
    (h : pw.paramsDefined (List.range bnl) = true) :
    (shiftPW off pw).paramsDefined ((List.range bnl).map (off + ·)) = true := by
  cases pw with
  | never => simp [shiftPW]
  | ifAllZero ps =>
    rw [PropWhen.paramsDefined_ifAllZero] at h
    rw [shiftPW_ifAllZero, PropWhen.paramsDefined_ifAllZero]
    simp only [List.all_eq_true, List.mem_map, List.contains_iff_mem, List.mem_range] at h ⊢
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, h p hp, rfl⟩

private theorem shiftExpr_allLevelParamsDefined_iff {bnl off : Nat} :
    ∀ {e : KExpr},
      (shiftExpr off e).allLevelParamsDefined (List.range (bnl + off)) = true ↔
        e.allLevelParamsDefined (List.range bnl) = true := by
  intro e
  induction e with
  | bvar _ | lit _ => exact Iff.rfl
  | fvar _ ty ih => exact ih
  | sort u => exact shiftLevel_allParamsDefined_iff (l := u)
  | const _ us =>
    simp only [shiftExpr, Expr.allLevelParamsDefined, List.all_eq_true, List.mem_map]
    constructor
    · intro h l hl; exact (shiftLevel_allParamsDefined_iff).mp (h _ ⟨l, hl, rfl⟩)
    · rintro h _ ⟨l, hl, rfl⟩; exact (shiftLevel_allParamsDefined_iff).mpr (h l hl)
  | app f a ihf iha =>
    simp only [shiftExpr, Expr.allLevelParamsDefined, Bool.and_eq_true, ihf, iha]
  | lam t b m iht ihb | forallE t b m iht ihb =>
    simp only [shiftExpr, Expr.allLevelParamsDefined, Bool.and_eq_true, iht, ihb,
      shiftPW_paramsDefined_iff]
  | letE t v b _ iht ihv ihb =>
    simp only [shiftExpr, Expr.allLevelParamsDefined, Bool.and_eq_true, iht, ihv, ihb]
  | proj _ _ e ih => exact ih

private theorem shiftExpr_allLevelParamsDefined_shifted {bnl off : Nat} :
    ∀ {e : KExpr},
      e.allLevelParamsDefined (List.range bnl) = true →
      (shiftExpr off e).allLevelParamsDefined ((List.range bnl).map (off + ·)) = true := by
  intro e
  induction e with
  | bvar _ | lit _ => intro _; rfl
  | fvar _ _ ih => intro h; exact ih h
  | sort _ => intro h; exact shiftLevel_allParamsDefined_shifted h
  | const _ us =>
    intro h
    simp only [Expr.allLevelParamsDefined, List.all_eq_true] at h
    simp only [shiftExpr, Expr.allLevelParamsDefined, List.all_eq_true, List.mem_map]
    rintro _ ⟨l, hl, rfl⟩; exact shiftLevel_allParamsDefined_shifted (h l hl)
  | app _ _ ihf iha =>
    intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp [shiftExpr, Expr.allLevelParamsDefined, ihf h.1, iha h.2]
  | lam _ _ _ iht ihb | forallE _ _ _ iht ihb =>
    intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp [shiftExpr, Expr.allLevelParamsDefined, iht h.1.1, ihb h.1.2,
      shiftPW_paramsDefined_shifted h.2]
  | letE _ _ _ _ iht ihv ihb =>
    intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp [shiftExpr, Expr.allLevelParamsDefined, iht h.1.1, ihv h.1.2, ihb h.2]
  | proj _ _ _ ih => intro h; exact ih h

private theorem level_allParamsDefined_mono {lps₁ lps₂ : List LevelParam}
    (hsub : ∀ x ∈ lps₁, x ∈ lps₂) :
    ∀ {l : Level}, l.allParamsDefined lps₁ = true → l.allParamsDefined lps₂ = true := by
  intro l
  induction l with
  | zero => intro _; rfl
  | succ _ ih => intro h; exact ih h
  | max _ _ iha ihb | imax _ _ iha ihb =>
    intro h; simp only [Level.allParamsDefined, Bool.and_eq_true] at h ⊢
    exact ⟨iha h.1, ihb h.2⟩
  | param _ =>
    intro h; simp only [Level.allParamsDefined, List.contains_iff_mem] at h ⊢
    exact hsub _ h

private theorem propWhen_paramsDefined_mono {lps₁ lps₂ : List LevelParam}
    (hsub : ∀ x ∈ lps₁, x ∈ lps₂) {pw : PropWhen} (h : pw.paramsDefined lps₁ = true) :
    pw.paramsDefined lps₂ = true := by
  cases pw with
  | never => simp
  | ifAllZero ps =>
    rw [PropWhen.paramsDefined_ifAllZero] at h ⊢
    simp only [List.all_eq_true, List.contains_iff_mem] at h ⊢
    exact fun p hp => hsub p (h p hp)

private theorem expr_allLevelParamsDefined_mono {lps₁ lps₂ : List LevelParam}
    (hsub : ∀ x ∈ lps₁, x ∈ lps₂) :
    ∀ {e : KExpr}, e.allLevelParamsDefined lps₁ = true → e.allLevelParamsDefined lps₂ = true := by
  intro e
  induction e with
  | bvar _ | lit _ => intro _; rfl
  | fvar _ _ ih => intro h; exact ih h
  | sort _ => intro h; exact level_allParamsDefined_mono hsub h
  | const _ _ =>
    intro h; simp only [Expr.allLevelParamsDefined, List.all_eq_true] at h ⊢
    exact fun l hl => level_allParamsDefined_mono hsub (h l hl)
  | app _ _ ihf iha =>
    intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h ⊢
    exact ⟨ihf h.1, iha h.2⟩
  | lam _ _ _ iht ihb | forallE _ _ _ iht ihb =>
    intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h ⊢
    exact ⟨⟨iht h.1.1, ihb h.1.2⟩, propWhen_paramsDefined_mono hsub h.2⟩
  | letE _ _ _ _ iht ihv ihb =>
    intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h ⊢
    exact ⟨⟨iht h.1.1, ihv h.1.2⟩, ihb h.2⟩
  | proj _ _ _ ih => intro h; exact ih h

private theorem invPosOf_allLevelParamsDefined_shifted {bnl off : Nat} (hoff : off ≤ 1)
    {e : KExpr} (h : e.allLevelParamsDefined ((List.range bnl).map (off + ·)) = true) :
    (invPosOf (recLevelParams bnl off) e).allLevelParamsDefined (List.range bnl) = true := by
  have hsh := shiftExpr_invPosOf_of_shifted hoff h
  have hsub : ∀ x ∈ (List.range bnl).map (off + ·), x ∈ List.range (bnl + off) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range] at hj ⊢; omega
  have h1 : (shiftExpr off (invPosOf (recLevelParams bnl off) e)).allLevelParamsDefined
      (List.range (bnl + off)) = true := by
    rw [hsh]; exact expr_allLevelParamsDefined_mono hsub h
  exact (shiftExpr_allLevelParamsDefined_iff).mp h1

private theorem invPosOf_allLevelParamsDefined_recLps {bnl off : Nat} (hoff : off ≤ 1)
    {e : KExpr} (h : e.allLevelParamsDefined (List.range (bnl + off)) = true) :
    (invPosOf (recLevelParams bnl off) e).allLevelParamsDefined (recLevelParams bnl off) = true := by
  have hlen : (recLevelParams bnl off).length = bnl + off := recLevelParams_length hoff
  refine Decl.allLevelParamsDefined_instantiateLevelParams (fun u hu => ?_) (by simp) (hlen ▸ h)
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
  simpa [Level.allParamsDefined, List.contains_iff_mem] using hp

private theorem invPosLevel_shift_eq {bnl off : Nat} (hoff : off ≤ 1)
    {l : Level} (h : l.allParamsDefined (List.range bnl) = true) :
    invPosLevel (recLevelParams bnl off) (shiftLevel off l) = l := by
  have h1 := shiftExpr_invPosOf_of_shifted (e := .sort (shiftLevel off l)) hoff
    (shiftLevel_allParamsDefined_shifted h)
  simp only [invPosOf, Expr.instantiateLevelParams, shiftExpr, Expr.sort.injEq] at h1
  exact shiftLevel_inj off h1

private theorem invPosLevel_blockParam {bnl off i : Nat} (hoff : off ≤ 1) (hi : i < bnl) :
    invPosLevel (recLevelParams bnl off) (.param (off + i)) = .param i :=
  invPosLevel_shift_eq hoff (l := .param i) (by simp [Level.allParamsDefined, List.mem_range, hi])

private theorem invPosOf_shift_eq {bnl off : Nat} (hoff : off ≤ 1)
    {e : KExpr} (h : e.allLevelParamsDefined (List.range bnl) = true) :
    invPosOf (recLevelParams bnl off) (shiftExpr off e) = e := by
  have h1 := shiftExpr_invPosOf_of_shifted hoff (shiftExpr_allLevelParamsDefined_shifted h)
  exact shiftExpr_inj off h1

private theorem lpd_liftLooseBVars {lps : List LevelParam} (s : Nat) :
    ∀ {e : KExpr} (c : Nat), e.allLevelParamsDefined lps = true →
      (e.liftLooseBVars s c).allLevelParamsDefined lps = true := by
  intro e
  induction e with
  | bvar _ => intro c _; simp only [Expr.liftLooseBVars]; split <;> rfl
  | lit _ => intro _ _; rfl
  | fvar _ _ _ | sort _ | const _ _ => intro _ h; exact h
  | app _ _ ihf iha =>
    intro c h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp [Expr.liftLooseBVars, Expr.allLevelParamsDefined, ihf c h.1, iha c h.2]
  | lam _ _ _ iht ihb | forallE _ _ _ iht ihb =>
    intro c h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp [Expr.liftLooseBVars, Expr.allLevelParamsDefined, iht c h.1.1, ihb (c + 1) h.1.2, h.2]
  | letE _ _ _ _ iht ihv ihb =>
    intro c h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp [Expr.liftLooseBVars, Expr.allLevelParamsDefined, iht c h.1.1, ihv c h.1.2, ihb (c + 1) h.2]
  | proj _ _ _ ih => intro c h; exact ih c h

private theorem lpd_lowerBVars {lps : List LevelParam} (s : Nat) :
    ∀ {e : KExpr} (c : Nat), e.allLevelParamsDefined lps = true →
      (e.lowerBVars s c).allLevelParamsDefined lps = true := by
  intro e
  induction e with
  | bvar _ => intro c _; simp only [Expr.lowerBVars]; split <;> rfl
  | lit _ => intro _ _; rfl
  | fvar _ _ _ | sort _ | const _ _ => intro _ h; exact h
  | app _ _ ihf iha =>
    intro c h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp [Expr.lowerBVars, Expr.allLevelParamsDefined, ihf c h.1, iha c h.2]
  | lam _ _ _ iht ihb | forallE _ _ _ iht ihb =>
    intro c h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp [Expr.lowerBVars, Expr.allLevelParamsDefined, iht c h.1.1, ihb (c + 1) h.1.2, h.2]
  | letE _ _ _ _ iht ihv ihb =>
    intro c h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp [Expr.lowerBVars, Expr.allLevelParamsDefined, iht c h.1.1, ihv c h.1.2, ihb (c + 1) h.2]
  | proj _ _ _ ih => intro c h; exact ih c h

private theorem lpd_instantiate1Lift {lps : List LevelParam} {v : KExpr}
    (hv : v.allLevelParamsDefined lps = true) :
    ∀ {e : KExpr} (c : Nat), e.allLevelParamsDefined lps = true →
      (e.instantiate1Lift v c).allLevelParamsDefined lps = true := by
  intro e
  induction e with
  | bvar _ =>
    intro c _; simp only [Expr.instantiate1Lift]; split
    · exact lpd_liftLooseBVars c 0 hv
    · split <;> rfl
  | lit _ => intro _ _; rfl
  | fvar _ _ _ | sort _ | const _ _ => intro _ h; exact h
  | app _ _ ihf iha =>
    intro c h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp [Expr.instantiate1Lift, Expr.allLevelParamsDefined, ihf c h.1, iha c h.2]
  | lam _ _ _ iht ihb | forallE _ _ _ iht ihb =>
    intro c h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp [Expr.instantiate1Lift, Expr.allLevelParamsDefined, iht c h.1.1, ihb (c + 1) h.1.2, h.2]
  | letE _ _ _ _ iht ihv ihb =>
    intro c h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp [Expr.instantiate1Lift, Expr.allLevelParamsDefined, iht c h.1.1, ihv c h.1.2, ihb (c + 1) h.2]
  | proj _ _ _ ih => intro c h; exact ih c h

private theorem lpd_stripPis {lps : List LevelParam} :
    ∀ {n : Nat} {e body : KExpr} {bs : List (KExpr × BinderMeta)},
      e.allLevelParamsDefined lps = true → e.stripPis n = some (bs, body) →
      (∀ b ∈ bs, b.1.allLevelParamsDefined lps = true ∧ b.2.pw.paramsDefined lps = true) ∧
      body.allLevelParamsDefined lps = true
  | 0, _, _, _, h, hst => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hst
    obtain ⟨rfl, rfl⟩ := hst; exact ⟨(fun _ hb => nomatch hb), h⟩
  | n + 1, .forallE d b m, body, bs, h, hst => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.stripPis] at hst
    cases hs : b.stripPis n with
    | none => rw [hs] at hst; cases hst
    | some p =>
      rcases p with ⟨pbs, pbody⟩
      rw [hs] at hst; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hst
      obtain ⟨rfl, rfl⟩ := hst
      obtain ⟨hrest, hbod⟩ := lpd_stripPis h.1.2 hs
      refine ⟨fun x hx => ?_, hbod⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨h.1.1, h.2⟩
      · exact hrest x hx'
  | _ + 1, .bvar _, _, _, _, hst | _ + 1, .fvar _ _, _, _, _, hst
  | _ + 1, .sort _, _, _, _, hst | _ + 1, .const _ _, _, _, _, hst
  | _ + 1, .app _ _, _, _, _, hst | _ + 1, .lam _ _ _, _, _, _, hst
  | _ + 1, .letE _ _ _ _, _, _, _, hst | _ + 1, .lit _, _, _, _, hst
  | _ + 1, .proj _ _ _, _, _, _, hst => by simp [Expr.stripPis] at hst

private theorem lpd_getAppFn {lps : List LevelParam} :
    ∀ {e : KExpr}, e.allLevelParamsDefined lps = true →
      e.getAppFn.allLevelParamsDefined lps = true := by
  intro e
  induction e with
  | app f _ ihf _ =>
    intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    exact ihf h.1
  | _ => intro h; exact h

private theorem lpd_getAppArgs {lps : List LevelParam} :
    ∀ {e : KExpr}, e.allLevelParamsDefined lps = true →
      ∀ a ∈ e.getAppArgs, a.allLevelParamsDefined lps = true := by
  intro e
  induction e with
  | app f x ihf _ =>
    intro h a ha
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at ha
    rcases ha with hf | rfl
    · exact ihf h.1 a hf
    · exact h.2
  | _ => intro _ _ ha; simp [Expr.getAppArgs] at ha

private theorem lpd_substBVars {lps : List LevelParam} {vs : List KExpr}
    (hvs : ∀ v ∈ vs, v.allLevelParamsDefined lps = true) :
    ∀ (c : Nat) {e : KExpr}, e.allLevelParamsDefined lps = true →
      (substBVars vs c e).allLevelParamsDefined lps = true := by
  intro c e
  induction e generalizing c with
  | bvar i =>
    intro _
    simp only [substBVars]
    split_ifs
    · rw [List.getD_eq_getElem?_getD]
      cases hg : vs[c + vs.length - 1 - i]? with
      | none => rfl
      | some v => exact hvs v (List.mem_of_getElem? hg)
    · rfl
  | lit _ => intro _; rfl
  | fvar _ _ _ | sort _ | const _ _ => intro h; exact h
  | app _ _ ihf iha =>
    intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp [substBVars, Expr.allLevelParamsDefined, ihf c h.1, iha c h.2]
  | lam _ _ _ iht ihb | forallE _ _ _ iht ihb =>
    intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp [substBVars, Expr.allLevelParamsDefined, iht c h.1.1, ihb (c + 1) h.1.2, h.2]
  | letE _ _ _ _ iht ihv ihb =>
    intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp [substBVars, Expr.allLevelParamsDefined, iht c h.1.1, ihv c h.1.2, ihb (c + 1) h.2]
  | proj _ _ _ ih => intro h; exact ih c h

private theorem lpd_wrapForalls {lps : List LevelParam} {elim : Level}
    (helim : elim.allParamsDefined lps = true) :
    ∀ {body : KExpr} {ds : List KExpr},
      body.allLevelParamsDefined lps = true →
      (∀ d ∈ ds, d.allLevelParamsDefined lps = true) →
      (wrapForalls body ds elim).allLevelParamsDefined lps = true
  | body, [], hb, _ => hb
  | body, d :: rest, hb, hds => by
    simp only [wrapForalls, List.foldr_cons, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨⟨hds d (List.mem_cons_self ..),
      lpd_wrapForalls helim hb (fun x hx => hds x (List.mem_cons_of_mem _ hx))⟩,
      Ix.Kernel.Level.zeronessOf_paramsDefined helim⟩

private theorem levelMaxOffsets_lpd_mrg {ps : List LevelParam} {a b : KLevel}
    (ha : a.allParamsDefined ps = true) (hb : b.allParamsDefined ps = true) :
    (levelMaxOffsets a b).allParamsDefined ps = true := by
  unfold levelMaxOffsets; dsimp only
  split
  · split <;> assumption
  · simp [Level.allParamsDefined, ha, hb]

private theorem levelMaxGo_lpd_mrg {ps : List LevelParam} {a b : KLevel}
    (ha : a.allParamsDefined ps = true) (hb : b.allParamsDefined ps = true) :
    (levelMaxGo a b).allParamsDefined ps = true := by
  unfold levelMaxGo
  split
  · exact ha
  · have hrest : (if levelMaxSubsumes b a = true then b
        else if levelMaxSubsumes a b = true then a else levelMaxOffsets a b).allParamsDefined ps = true := by
      split_ifs
      · exact hb
      · exact ha
      · exact levelMaxOffsets_lpd_mrg ha hb
    cases a <;> cases b <;> first | exact ha | exact hb | exact hrest

private theorem levelMax_lpd_mrg {ps : List LevelParam} {a b : KLevel}
    (ha : a.allParamsDefined ps = true) (hb : b.allParamsDefined ps = true) :
    (levelMax a b).allParamsDefined ps = true := by
  unfold levelMax
  cases levelExplicitVal a <;> cases levelExplicitVal b
  · exact levelMaxGo_lpd_mrg ha hb
  · exact levelMaxGo_lpd_mrg ha hb
  · exact levelMaxGo_lpd_mrg ha hb
  · dsimp only; split_ifs <;> assumption

private theorem levelIMax_lpd_mrg {ps : List LevelParam} {a b : KLevel}
    (ha : a.allParamsDefined ps = true) (hb : b.allParamsDefined ps = true) :
    (levelIMax a b).allParamsDefined ps = true := by
  unfold levelIMax
  cases b with
  | zero => rfl
  | succ _ => exact levelMax_lpd_mrg ha hb
  | max _ _ | imax _ _ | param _ =>
    dsimp only
    split
    · exact levelMax_lpd_mrg ha hb
    · cases a with
      | zero => exact hb
      | succ _ | max _ _ | imax _ _ | param _ =>
        dsimp only; split
        · exact ha
        · change (Level.allParamsDefined ps _ && Level.allParamsDefined ps _) = true
          rw [ha, hb]; rfl

private theorem substLevel_lpd_mrg {ps : List LevelParam} {us : List KLevel}
    (hus : ∀ u ∈ us, u.allParamsDefined ps = true) :
    ∀ {l : KLevel}, l.allParamsDefined (List.range us.length) = true →
      (substLevel l us).allParamsDefined ps = true := by
  intro l
  induction l with
  | zero => intro _; rfl
  | succ u ih => intro h; exact ih h
  | max a b iha ihb =>
    intro h; simp only [Level.allParamsDefined, Bool.and_eq_true] at h
    exact levelMax_lpd_mrg (iha h.1) (ihb h.2)
  | imax a b iha ihb =>
    intro h; simp only [Level.allParamsDefined, Bool.and_eq_true] at h
    exact levelIMax_lpd_mrg (iha h.1) (ihb h.2)
  | param i =>
    intro h; simp only [Level.allParamsDefined] at h
    have hi : i < us.length := List.mem_range.mp (List.contains_iff_mem.mp h)
    simp only [substLevel, List.getElem?_eq_getElem hi, Option.getD_some]
    exact hus (us[i]'hi) (List.getElem_mem hi)

private theorem lpd_exprInstLevels {lps : List LevelParam} {us : List Level}
    (hus : ∀ u ∈ us, u.allParamsDefined lps = true) :
    ∀ {e : KExpr}, e.allLevelParamsDefined (List.range us.length) = true →
      (exprInstLevels us e).allLevelParamsDefined lps = true := by
  intro e he
  have hwalk : ∀ (e₀ : KExpr), e₀.allLevelParamsDefined (List.range us.length) = true →
      (exprInstLevelsWalk us e₀).allLevelParamsDefined lps = true := by
    intro e₀
    induction e₀ with
    | bvar _ | lit _ => intro _; rfl
    | fvar _ _ ih => intro h; exact ih h
    | sort u => intro h; exact substLevel_lpd_mrg hus h
    | const _ vs =>
      intro h
      simp only [Expr.allLevelParamsDefined, List.all_eq_true] at h
      simp only [exprInstLevelsWalk, substLevelList, Expr.allLevelParamsDefined, List.all_eq_true, List.mem_map]
      rintro _ ⟨v, hv, rfl⟩
      exact substLevel_lpd_mrg hus (h v hv)
    | app _ _ ihf iha =>
      intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
      simp [exprInstLevelsWalk, Expr.allLevelParamsDefined, ihf h.1, iha h.2]
    | lam _ _ m iht ihb | forallE _ _ m iht ihb =>
      intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
      simp only [exprInstLevelsWalk, Expr.allLevelParamsDefined, Bool.and_eq_true]
      exact ⟨⟨iht h.1.1, ihb h.1.2⟩, Ix.Kernel.Level.substPW_paramsDefined (by simp) hus h.2⟩
    | letE _ _ _ _ iht ihv ihb =>
      intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
      simp [exprInstLevelsWalk, Expr.allLevelParamsDefined, iht h.1.1, ihv h.1.2, ihb h.2]
    | proj _ _ _ ih => intro h; exact ih h
  unfold exprInstLevels
  split
  · rename_i hemp
    have hnil : us = [] := List.isEmpty_iff.mp hemp
    rw [hnil] at he
    exact expr_allLevelParamsDefined_mono (fun _ hx => by simp at hx) he
  · exact hwalk e he

private theorem cr_exprInstLevels {env : Env .anon} (us : List Level) :
    ∀ {e : KExpr}, e.constsResolve env = true → (exprInstLevels us e).constsResolve env = true := by
  intro e he
  have hwalk : ∀ (e₀ : KExpr), e₀.constsResolve env = true →
      (exprInstLevelsWalk us e₀).constsResolve env = true := by
    intro e₀
    induction e₀ with
    | bvar _ | sort _ | const _ _ | lit _ => intro h; exact h
    | fvar _ _ ih => intro h; exact ih h
    | app _ _ ihf iha =>
      intro h; simp only [Expr.constsResolve, Bool.and_eq_true] at h
      simp [exprInstLevelsWalk, Expr.constsResolve, ihf h.1, iha h.2]
    | lam _ _ _ iht ihb | forallE _ _ _ iht ihb =>
      intro h; simp only [Expr.constsResolve, Bool.and_eq_true] at h
      simp [exprInstLevelsWalk, Expr.constsResolve, iht h.1, ihb h.2]
    | letE _ _ _ _ iht ihv ihb =>
      intro h; simp only [Expr.constsResolve, Bool.and_eq_true] at h
      simp [exprInstLevelsWalk, Expr.constsResolve, iht h.1.1, ihv h.1.2, ihb h.2]
    | proj _ _ _ ih =>
      intro h; simp only [Expr.constsResolve, Bool.and_eq_true] at h
      simp [exprInstLevelsWalk, Expr.constsResolve, h.1, ih h.2]
  unfold exprInstLevels
  split
  · exact he
  · exact hwalk e he

private theorem cr_liftLooseBVars {env : Env .anon} (s : Nat) :
    ∀ {e : KExpr} (c : Nat), e.constsResolve env = true →
      (e.liftLooseBVars s c).constsResolve env = true := by
  intro e
  induction e with
  | bvar _ => intro c _; simp only [Expr.liftLooseBVars]; split <;> rfl
  | sort _ => intro _ _; rfl
  | lit _ | fvar _ _ _ | const _ _ => intro _ h; exact h
  | app _ _ ihf iha =>
    intro c h; simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp [Expr.liftLooseBVars, Expr.constsResolve, ihf c h.1, iha c h.2]
  | lam _ _ _ iht ihb | forallE _ _ _ iht ihb =>
    intro c h; simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp [Expr.liftLooseBVars, Expr.constsResolve, iht c h.1, ihb (c + 1) h.2]
  | letE _ _ _ _ iht ihv ihb =>
    intro c h; simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp [Expr.liftLooseBVars, Expr.constsResolve, iht c h.1.1, ihv c h.1.2, ihb (c + 1) h.2]
  | proj _ _ _ ih =>
    intro c h; simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp [Expr.liftLooseBVars, Expr.constsResolve, h.1, ih c h.2]

private theorem cr_instantiate1Lift {env : Env .anon} {v : KExpr} (hv : v.constsResolve env = true) :
    ∀ {e : KExpr} (c : Nat), e.constsResolve env = true →
      (e.instantiate1Lift v c).constsResolve env = true := by
  intro e
  induction e with
  | bvar _ =>
    intro c _; simp only [Expr.instantiate1Lift]; split
    · exact cr_liftLooseBVars c 0 hv
    · split <;> rfl
  | sort _ => intro _ _; rfl
  | lit _ | fvar _ _ _ | const _ _ => intro _ h; exact h
  | app _ _ ihf iha =>
    intro c h; simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp [Expr.instantiate1Lift, Expr.constsResolve, ihf c h.1, iha c h.2]
  | lam _ _ _ iht ihb | forallE _ _ _ iht ihb =>
    intro c h; simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp [Expr.instantiate1Lift, Expr.constsResolve, iht c h.1, ihb (c + 1) h.2]
  | letE _ _ _ _ iht ihv ihb =>
    intro c h; simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp [Expr.instantiate1Lift, Expr.constsResolve, iht c h.1.1, ihv c h.1.2, ihb (c + 1) h.2]
  | proj _ _ _ ih =>
    intro c h; simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp [Expr.instantiate1Lift, Expr.constsResolve, h.1, ih c h.2]

private theorem cr_instantiate1 {env : Env .anon} {v : KExpr} (hv : v.constsResolve env = true) :
    ∀ {e : KExpr} (c : Nat), e.constsResolve env = true →
      (e.instantiate1 v c).constsResolve env = true := by
  intro e
  induction e with
  | bvar _ => intro c _; simp only [Expr.instantiate1]; split; exact hv; split <;> rfl
  | sort _ => intro _ _; rfl
  | lit _ | fvar _ _ _ | const _ _ => intro _ h; exact h
  | app _ _ ihf iha =>
    intro c h; simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp [Expr.instantiate1, Expr.constsResolve, ihf c h.1, iha c h.2]
  | lam _ _ _ iht ihb | forallE _ _ _ iht ihb =>
    intro c h; simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp [Expr.instantiate1, Expr.constsResolve, iht c h.1, ihb (c + 1) h.2]
  | letE _ _ _ _ iht ihv ihb =>
    intro c h; simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp [Expr.instantiate1, Expr.constsResolve, iht c h.1.1, ihv c h.1.2, ihb (c + 1) h.2]
  | proj _ _ _ ih =>
    intro c h; simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp [Expr.instantiate1, Expr.constsResolve, h.1, ih c h.2]

private theorem cr_instPisWith {env : Env .anon} :
    ∀ {ds : List KExpr} {e r : KExpr},
      (∀ d ∈ ds, d.constsResolve env = true) →
      e.constsResolve env = true →
      instPisWith ds e = some r →
      r.constsResolve env = true
  | [], _, _, _, he, h => by cases h; exact he
  | d :: rest, .forallE _ b _, _, hds, he, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at he
    exact cr_instPisWith (fun x hx => hds x (List.mem_cons_of_mem _ hx))
      (cr_instantiate1 (hds d (List.mem_cons_self ..)) 0 he.2) h
  | _ :: _, .bvar _, _, _, _, h | _ :: _, .fvar _ _, _, _, _, h
  | _ :: _, .sort _, _, _, _, h | _ :: _, .const _ _, _, _, _, h
  | _ :: _, .app _ _, _, _, _, h | _ :: _, .lam _ _ _, _, _, _, h
  | _ :: _, .letE _ _ _ _, _, _, _, h | _ :: _, .lit _, _, _, _, h
  | _ :: _, .proj _ _ _, _, _, _, h => by cases h

private theorem cr_openPisAtFvars {env : Env .anon} :
    ∀ (n d : Nat) {e r : KExpr} {fvs : List KExpr},
      e.constsResolve env = true →
      openPisAtFvars n e d = some (fvs, r) →
      (∀ fv ∈ fvs, fv.constsResolve env = true) ∧ r.constsResolve env = true
  | 0, _, _, _, _, he, h => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨(fun _ hx => nomatch hx), he⟩
  | n + 1, d, .forallE dm bo _, r, fvs, he, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at he
    simp only [openPisAtFvars] at h
    cases ho : openPisAtFvars n (bo.instantiate1 (.fvar d dm)) (d + 1) with
    | none => rw [ho] at h; cases h
    | some p =>
      rcases p with ⟨rest, res⟩
      rw [ho] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hrest, hres⟩ := cr_openPisAtFvars n (d + 1) (cr_instantiate1 (v := .fvar d dm) he.1 0 he.2) ho
      refine ⟨fun fv hfv => ?_, hres⟩
      rcases List.mem_cons.mp hfv with rfl | hfv'; exact he.1; exact hrest fv hfv'
  | _ + 1, _, .bvar _, _, _, _, h | _ + 1, _, .fvar _ _, _, _, _, h
  | _ + 1, _, .sort _, _, _, _, h | _ + 1, _, .const _ _, _, _, _, h
  | _ + 1, _, .app _ _, _, _, _, h | _ + 1, _, .lam _ _ _, _, _, _, h
  | _ + 1, _, .letE _ _ _ _, _, _, _, h | _ + 1, _, .lit _, _, _, _, h
  | _ + 1, _, .proj _ _ _, _, _, _, h => by simp [openPisAtFvars] at h

private theorem lpd_openPisAtFvars {lps : List LevelParam} :
    ∀ (n d : Nat) {e r : KExpr} {fvs : List KExpr},
      e.allLevelParamsDefined lps = true →
      openPisAtFvars n e d = some (fvs, r) →
      (∀ fv ∈ fvs, fv.allLevelParamsDefined lps = true) ∧ r.allLevelParamsDefined lps = true := by
  have hinst1 : ∀ {v : KExpr}, v.allLevelParamsDefined lps = true →
      ∀ {e : KExpr} (c : Nat), e.allLevelParamsDefined lps = true →
        (e.instantiate1 v c).allLevelParamsDefined lps = true := by
    intro v hv e
    induction e with
    | bvar _ => intro c _; simp only [Expr.instantiate1]; split; exact hv; split <;> rfl
    | lit _ => intro _ _; rfl
    | fvar _ _ _ | sort _ | const _ _ => intro _ h; exact h
    | app _ _ ihf iha =>
      intro c h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
      simp [Expr.instantiate1, Expr.allLevelParamsDefined, ihf c h.1, iha c h.2]
    | lam _ _ _ iht ihb | forallE _ _ _ iht ihb =>
      intro c h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
      simp [Expr.instantiate1, Expr.allLevelParamsDefined, iht c h.1.1, ihb (c + 1) h.1.2, h.2]
    | letE _ _ _ _ iht ihv ihb =>
      intro c h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
      simp [Expr.instantiate1, Expr.allLevelParamsDefined, iht c h.1.1, ihv c h.1.2, ihb (c + 1) h.2]
    | proj _ _ _ ih => intro c h; exact ih c h
  intro n
  induction n with
  | zero =>
    intro d e r fvs he h
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨(fun _ hx => nomatch hx), he⟩
  | succ n' ih =>
    intro d e r fvs he h
    cases e with
    | forallE dm bo _ =>
      simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at he
      simp only [openPisAtFvars] at h
      cases ho : openPisAtFvars n' (bo.instantiate1 (.fvar d dm)) (d + 1) with
      | none => rw [ho] at h; cases h
      | some p =>
        rcases p with ⟨rest, res⟩
        rw [ho] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hrest, hres⟩ := ih (d + 1) (hinst1 (v := .fvar d dm) he.1.1 0 he.1.2) ho
        refine ⟨fun fv hfv => ?_, hres⟩
        rcases List.mem_cons.mp hfv with rfl | hfv'; exact he.1.1; exact hrest fv hfv'
    | _ => simp [openPisAtFvars] at h

private theorem lpd_instPisWith {lps : List LevelParam} :
    ∀ {ds : List KExpr} {e r : KExpr},
      (∀ d ∈ ds, d.allLevelParamsDefined lps = true) →
      e.allLevelParamsDefined lps = true →
      instPisWith ds e = some r →
      r.allLevelParamsDefined lps = true := by
  have hinst1 : ∀ {v : KExpr}, v.allLevelParamsDefined lps = true →
      ∀ {e : KExpr} (c : Nat), e.allLevelParamsDefined lps = true →
        (e.instantiate1 v c).allLevelParamsDefined lps = true := by
    intro v hv e
    induction e with
    | bvar _ => intro c _; simp only [Expr.instantiate1]; split; exact hv; split <;> rfl
    | lit _ => intro _ _; rfl
    | fvar _ _ _ | sort _ | const _ _ => intro _ h; exact h
    | app _ _ ihf iha =>
      intro c h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
      simp [Expr.instantiate1, Expr.allLevelParamsDefined, ihf c h.1, iha c h.2]
    | lam _ _ _ iht ihb | forallE _ _ _ iht ihb =>
      intro c h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
      simp [Expr.instantiate1, Expr.allLevelParamsDefined, iht c h.1.1, ihb (c + 1) h.1.2, h.2]
    | letE _ _ _ _ iht ihv ihb =>
      intro c h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
      simp [Expr.instantiate1, Expr.allLevelParamsDefined, iht c h.1.1, ihv c h.1.2, ihb (c + 1) h.2]
    | proj _ _ _ ih => intro c h; exact ih c h
  intro ds
  induction ds with
  | nil => intro _ _ _ he h; cases h; exact he
  | cons d rest ih =>
    intro e r hds he h
    cases e with
    | forallE _ b _ =>
      simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at he
      exact ih (fun x hx => hds x (List.mem_cons_of_mem _ hx))
        (hinst1 (hds d (List.mem_cons_self ..)) 0 he.1.2) h
    | _ => cases h

private theorem peelMotiveParams_lpd_cr {env : Env .anon} {lps : List LevelParam}
    {nP : Nat} {aux : Bool} {sp : List KExpr}
    (hsp : aux = true → ∀ s ∈ sp, s.constsResolve env = true ∧ s.allLevelParamsDefined lps = true) :
    ∀ (n j : Nat) {e after : KExpr},
      e.constsResolve env = true → e.allLevelParamsDefined lps = true →
      peelMotiveParams nP aux sp n j e = some after →
      after.constsResolve env = true ∧ after.allLevelParamsDefined lps = true
  | 0, _, _, _, hcr, hlpd, h => by cases h; exact ⟨hcr, hlpd⟩
  | n + 1, j, .forallE _ b _, after, hcr, hlpd, h => by
    simp only [peelMotiveParams, FamilyRecon.isForall] at h
    simp only [Expr.constsResolve, Expr.allLevelParamsDefined, Bool.and_eq_true] at hcr hlpd
    have hsub_ok : (FamilyRecon.substParamFor j nP aux sp).constsResolve env = true ∧
        (FamilyRecon.substParamFor j nP aux sp).allLevelParamsDefined lps = true := by
      cases aux with
      | false => simp [FamilyRecon.substParamFor, Expr.constsResolve, Expr.allLevelParamsDefined]
      | true =>
        simp only [FamilyRecon.substParamFor]
        cases hg : sp[j]? with
        | none => exact ⟨rfl, rfl⟩
        | some s => exact hsp rfl s (List.mem_of_getElem? hg)
    exact peelMotiveParams_lpd_cr hsp n (j + 1)
      (cr_instantiate1Lift hsub_ok.1 0 hcr.2)
      (lpd_instantiate1Lift hsub_ok.2 0 hlpd.1.2) h
  | _ + 1, _, .bvar _, _, _, _, h | _ + 1, _, .fvar _ _, _, _, _, h
  | _ + 1, _, .sort _, _, _, _, h | _ + 1, _, .const _ _, _, _, _, h
  | _ + 1, _, .app _ _, _, _, _, h | _ + 1, _, .lam _ _ _, _, _, _, h
  | _ + 1, _, .letE _ _ _ _, _, _, _, h | _ + 1, _, .lit _, _, _, _, h
  | _ + 1, _, .proj _ _ _, _, _, _, h => by simp [peelMotiveParams, FamilyRecon.isForall] at h

private theorem fieldsClassify_lpd_cr {V : ReconView} {env : Env .anon} {lps : List LevelParam}
    {f : Nat} {flat : List FlatEntry}
    (hUnf : ∀ k us v, (env.find? k).isSome = true →
      (∀ u ∈ us, u.allParamsDefined lps = true) →
      V.unfold k us = some (some v) →
      v.constsResolve env = true ∧ v.allLevelParamsDefined lps = true) :
    ∀ {d idx : Nat} {e pfRet : KExpr} {pfDoms pfNorm : List KExpr} {ri rm : List Nat},
      e.constsResolve env = true → e.allLevelParamsDefined lps = true →
      fieldsClassify V f flat d idx e = some (pfDoms, ri, rm, pfRet, pfNorm) →
      (∀ x ∈ pfDoms, x.constsResolve env = true ∧ x.allLevelParamsDefined lps = true) ∧
      (pfRet.constsResolve env = true ∧ pfRet.allLevelParamsDefined lps = true) ∧
      (∀ x ∈ pfNorm, x.constsResolve env = true ∧ x.allLevelParamsDefined lps = true) := by
  intro d idx e
  induction e generalizing d idx with
  | forallE dom body m _ ihb =>
    intro pfRet pfDoms pfNorm ri rm hcr hlpd hfc
    simp only [Expr.constsResolve, Expr.allLevelParamsDefined, Bool.and_eq_true] at hcr hlpd
    simp only [fieldsClassify] at hfc
    cases hw : whnfTele V f f dom with
    | none => rw [hw] at hfc; cases hfc
    | some nd =>
      rw [hw] at hfc; dsimp only at hfc
      cases hr : fieldsClassify V f flat d (idx + 1) body with
      | none => rw [hr] at hfc; cases hfc
      | some res =>
        rcases res with ⟨ds, ri', rm', ret, ns⟩
        rw [hr] at hfc; dsimp only at hfc
        obtain ⟨hnd_cr, hnd_lpd⟩ := whnfTele_constsResolve_allLevelParamsDefined hUnf f hcr.1 hlpd.1.1 hw
        obtain ⟨hds, hret, hns⟩ := ihb hcr.2 hlpd.1.2 hr
        cases hir : isRecField V flat (d + idx) nd with
        | none =>
          rw [hir] at hfc; simp only [Option.some.injEq, Prod.mk.injEq] at hfc
          obtain ⟨rfl, -, -, rfl, rfl⟩ := hfc
          refine ⟨fun x hx => ?_, hret, fun x hx => ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx'; exact ⟨hcr.1, hlpd.1.1⟩; exact hds x hx'
          · rcases List.mem_cons.mp hx with rfl | hx'; exact ⟨hnd_cr, hnd_lpd⟩; exact hns x hx'
        | some t =>
          rw [hir] at hfc; simp only [Option.some.injEq, Prod.mk.injEq] at hfc
          obtain ⟨rfl, -, -, rfl, rfl⟩ := hfc
          refine ⟨fun x hx => ?_, hret, fun x hx => ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx'; exact ⟨hcr.1, hlpd.1.1⟩; exact hds x hx'
          · rcases List.mem_cons.mp hx with rfl | hx'; exact ⟨hnd_cr, hnd_lpd⟩; exact hns x hx'
  | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
    intro pfRet pfDoms pfNorm ri rm hcr hlpd hfc
    simp only [fieldsClassify, Option.some.injEq, Prod.mk.injEq] at hfc
    obtain ⟨rfl, -, -, rfl, rfl⟩ := hfc
    exact ⟨(fun _ hx => nomatch hx), ⟨hcr, hlpd⟩, (fun _ hx => nomatch hx)⟩

private theorem getAppFn_instantiate1Lift_const {v : KExpr} {cKey : KKey} {cUs : List Level} :
    ∀ {e : KExpr} (c : Nat), e.getAppFn = .const cKey cUs →
      (e.instantiate1Lift v c).getAppFn = .const cKey cUs := by
  intro e
  induction e with
  | app f _ ihf _ => intro c h; exact ihf c h
  | const _ _ => intro _ h; exact h
  | _ => intro _ h; simp [Expr.getAppFn] at h

private theorem stripPis_instantiate1Lift {v : KExpr} :
    ∀ (m : Nat) {e r : KExpr} {bs : List (KExpr × BinderMeta)} (c : Nat),
      e.stripPis m = some (bs, r) →
      ∃ bs', (e.instantiate1Lift v c).stripPis m = some (bs', r.instantiate1Lift v (c + m))
  | 0, _, _, _, c, h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h; exact ⟨[], by simp [Expr.stripPis]⟩
  | m + 1, .forallE d b mb, r, bs, c, h => by
    simp only [Expr.stripPis] at h
    cases hs : b.stripPis m with
    | none => rw [hs] at h; cases h
    | some p =>
      rcases p with ⟨pbs, pbody⟩
      rw [hs] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      obtain ⟨pbs', hp'⟩ := stripPis_instantiate1Lift m (c + 1) hs
      rw [show c + 1 + m = c + (m + 1) by omega] at hp'
      exact ⟨(d.instantiate1Lift v c, mb) :: pbs', by rw [Expr.instantiate1Lift, Expr.stripPis, hp']; rfl⟩
  | _ + 1, .bvar _, _, _, _, h | _ + 1, .fvar _ _, _, _, _, h | _ + 1, .sort _, _, _, _, h
  | _ + 1, .const _ _, _, _, _, h | _ + 1, .app _ _, _, _, _, h | _ + 1, .lam _ _ _, _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, _, h | _ + 1, .lit _, _, _, _, h | _ + 1, .proj _ _ _, _, _, _, h => by
    simp [Expr.stripPis] at h

private theorem peelAll_len_of_stripPis_const {cKey : KKey} {cUs : List Level} :
    ∀ (k : Nat) {e res : KExpr} {bs : List (KExpr × BinderMeta)},
      e.stripPis k = some (bs, res) → res.getAppFn = .const cKey cUs →
      (peelAll e).1.length = k
  | 0, e, res, _, hst, hfn => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hst
    obtain ⟨_, rfl⟩ := hst
    cases e with
    | forallE _ _ _ => simp [Expr.getAppFn] at hfn
    | _ => rfl
  | k + 1, .forallE _ b _, res, _, hst, hfn => by
    simp only [Expr.stripPis] at hst
    cases hs : b.stripPis k with
    | none => rw [hs] at hst; cases hst
    | some p =>
      rcases p with ⟨pbs, pbody⟩
      rw [hs] at hst; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hst
      obtain ⟨_, rfl⟩ := hst
      simp only [peelAll, List.length_cons, peelAll_len_of_stripPis_const k hs hfn]
  | _ + 1, .bvar _, _, _, hst, _ | _ + 1, .fvar _ _, _, _, hst, _ | _ + 1, .sort _, _, _, hst, _
  | _ + 1, .const _ _, _, _, hst, _ | _ + 1, .app _ _, _, _, hst, _ | _ + 1, .lam _ _ _, _, _, hst, _
  | _ + 1, .letE _ _ _ _, _, _, hst, _ | _ + 1, .lit _, _, _, hst, _ | _ + 1, .proj _ _ _, _, _, hst, _ => by
    simp [Expr.stripPis] at hst

private theorem stripPis_peelForalls_and_peelMotiveParams_const {nP : Nat} {aux : Bool} {sp : List KExpr} :
    ∀ (n k j : Nat) {ty res : KExpr} {bs : List (KExpr × BinderMeta)} {cKey : KKey} {cUs : List Level},
      ty.stripPis (n + k) = some (bs, res) →
      res.getAppFn = .const cKey cUs →
      ∃ raw after bsA resA,
        peelForalls n ty = some raw ∧
        peelMotiveParams nP aux sp n j ty = some after ∧
        after.stripPis k = some (bsA, resA) ∧
        resA.getAppFn = .const cKey cUs ∧
        (peelAll raw).1.length = k ∧
        (peelAll after).1.length = k
  | 0, k, _, ty, res, bs, cKey, cUs, hst, hfn => by
    rw [Nat.zero_add] at hst
    exact ⟨ty, ty, bs, res, rfl, rfl, hst, hfn,
      peelAll_len_of_stripPis_const k hst hfn, peelAll_len_of_stripPis_const k hst hfn⟩
  | n + 1, k, j, .forallE d b m, res, bs, cKey, cUs, hst, hfn => by
    rw [Nat.succ_add] at hst
    simp only [Expr.stripPis] at hst
    cases hs : b.stripPis (n + k) with
    | none => rw [hs] at hst; cases hst
    | some p =>
      rcases p with ⟨pbs, pbody⟩
      rw [hs] at hst; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hst
      obtain ⟨_, rfl⟩ := hst
      obtain ⟨raw, _, _, _, hpf, _, _, _, hlen_r, _⟩ :=
        stripPis_peelForalls_and_peelMotiveParams_const (nP := nP) (aux := aux) (sp := sp) n k (j + 1) hs hfn
      obtain ⟨pbs', hst'⟩ := stripPis_instantiate1Lift (v := FamilyRecon.substParamFor j nP aux sp) (n + k) 0 hs
      have hfn' := getAppFn_instantiate1Lift_const (v := FamilyRecon.substParamFor j nP aux sp) (0 + (n + k)) hfn
      obtain ⟨_, after, bsA, resA, _, hpm, hstA, hfnA, _, hlen_a⟩ :=
        stripPis_peelForalls_and_peelMotiveParams_const (nP := nP) (aux := aux) (sp := sp) n k (j + 1) hst' hfn'
      exact ⟨raw, after, bsA, resA, hpf,
        by simp only [peelMotiveParams, FamilyRecon.isForall]; exact hpm, hstA, hfnA, hlen_r, hlen_a⟩
  | _ + 1, _, _, .bvar _, _, _, _, _, hst, _ | _ + 1, _, _, .fvar _ _, _, _, _, _, hst, _
  | _ + 1, _, _, .sort _, _, _, _, _, hst, _ | _ + 1, _, _, .const _ _, _, _, _, _, hst, _
  | _ + 1, _, _, .app _ _, _, _, _, _, hst, _ | _ + 1, _, _, .lam _ _ _, _, _, _, _, hst, _
  | _ + 1, _, _, .letE _ _ _ _, _, _, _, _, hst, _ | _ + 1, _, _, .lit _, _, _, _, _, hst, _
  | _ + 1, _, _, .proj _ _ _, _, _, _, _, hst, _ => by
    rw [Nat.succ_add] at hst; simp [Expr.stripPis] at hst

private theorem stripPis_peelMotiveParams_sort {nP : Nat} {aux : Bool} {sp : List KExpr} :
    ∀ (n k j : Nat) {ty : KExpr} {bs : List (KExpr × BinderMeta)} {s : Level},
      ty.stripPis (n + k) = some (bs, .sort s) →
      ∃ after bsA,
        peelMotiveParams nP aux sp n j ty = some after ∧
        after.stripPis k = some (bsA, .sort s)
  | 0, k, _, ty, bs, s, hst => by
    rw [Nat.zero_add] at hst; exact ⟨ty, bs, rfl, hst⟩
  | n + 1, k, j, .forallE d b m, bs, s, hst => by
    rw [Nat.succ_add] at hst
    simp only [Expr.stripPis] at hst
    cases hs : b.stripPis (n + k) with
    | none => rw [hs] at hst; cases hst
    | some p =>
      rcases p with ⟨pbs, pbody⟩
      rw [hs] at hst; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hst
      obtain ⟨_, rfl⟩ := hst
      obtain ⟨pbs', hst'⟩ := stripPis_instantiate1Lift (v := FamilyRecon.substParamFor j nP aux sp) (n + k) 0 hs
      exact stripPis_peelMotiveParams_sort (nP := nP) (aux := aux) (sp := sp) n k (j + 1) hst'
  | _ + 1, _, _, .bvar _, _, _, hst | _ + 1, _, _, .fvar _ _, _, _, hst
  | _ + 1, _, _, .sort _, _, _, hst | _ + 1, _, _, .const _ _, _, _, hst
  | _ + 1, _, _, .app _ _, _, _, hst | _ + 1, _, _, .lam _ _ _, _, _, hst
  | _ + 1, _, _, .letE _ _ _ _, _, _, hst | _ + 1, _, _, .lit _, _, _, hst
  | _ + 1, _, _, .proj _ _ _, _, _, hst => by
    rw [Nat.succ_add] at hst; simp [Expr.stripPis] at hst

private theorem hasFvar_exprInstLevels (us : List Level) (e : KExpr) :
    (exprInstLevels us e).hasFvar = e.hasFvar := by
  have hwalk : ∀ e₀ : KExpr, (exprInstLevelsWalk us e₀).hasFvar = e₀.hasFvar := by
    intro e₀
    induction e₀ with
    | bvar _ | sort _ | const _ _ | lit _ => rfl
    | fvar _ _ _ => rfl
    | app _ _ ihf iha => simp [exprInstLevelsWalk, Expr.hasFvar, ihf, iha]
    | lam _ _ _ iht ihb | forallE _ _ _ iht ihb => simp [exprInstLevelsWalk, Expr.hasFvar, iht, ihb]
    | letE _ _ _ _ iht ihv ihb => simp [exprInstLevelsWalk, Expr.hasFvar, iht, ihv, ihb]
    | proj _ _ _ ih => simp [exprInstLevelsWalk, Expr.hasFvar, ih]
  unfold exprInstLevels; split; rfl; exact hwalk e

private theorem looseBVarsBounded_exprInstLevels (us : List Level) (k : Nat) (e : KExpr) :
    (exprInstLevels us e).looseBVarsBounded k = e.looseBVarsBounded k := by
  have hwalk : ∀ (e₀ : KExpr) (k : Nat), (exprInstLevelsWalk us e₀).looseBVarsBounded k = e₀.looseBVarsBounded k := by
    intro e₀
    induction e₀ with
    | bvar _ | fvar _ _ | sort _ | const _ _ | lit _ => intro _; rfl
    | app _ _ ihf iha => intro k; simp [exprInstLevelsWalk, Expr.looseBVarsBounded, ihf k, iha k]
    | lam _ _ _ iht ihb | forallE _ _ _ iht ihb =>
      intro k; simp [exprInstLevelsWalk, Expr.looseBVarsBounded, iht k, ihb (k + 1)]
    | letE _ _ _ _ iht ihv ihb =>
      intro k; simp [exprInstLevelsWalk, Expr.looseBVarsBounded, iht k, ihv k, ihb (k + 1)]
    | proj _ _ _ ih => intro k; simp [exprInstLevelsWalk, Expr.looseBVarsBounded, ih k]
  unfold exprInstLevels; split; rfl; exact hwalk e k

private theorem stripPis_exprInstLevels {us : List Level} :
    ∀ (n : Nat) {e body : KExpr} {bs : List (KExpr × BinderMeta)},
      e.stripPis n = some (bs, body) →
      ∃ bs', (exprInstLevels us e).stripPis n = some (bs', exprInstLevels us body) := by
  have hwalk : ∀ (n : Nat) {e body : KExpr} {bs : List (KExpr × BinderMeta)},
      e.stripPis n = some (bs, body) →
      ∃ bs', (exprInstLevelsWalk us e).stripPis n = some (bs', exprInstLevelsWalk us body) := by
    intro n
    induction n with
    | zero =>
      intro e body bs hst
      simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hst
      obtain ⟨rfl, rfl⟩ := hst; exact ⟨[], rfl⟩
    | succ n' ih =>
      intro e body bs hst
      cases e with
      | forallE d b m =>
        simp only [Expr.stripPis] at hst
        cases hs : b.stripPis n' with
        | none => rw [hs] at hst; cases hst
        | some p =>
          rcases p with ⟨pbs, pbody⟩
          rw [hs] at hst; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hst
          obtain ⟨rfl, rfl⟩ := hst
          obtain ⟨bs', hst'⟩ := ih hs
          exact ⟨(exprInstLevelsWalk us d, { m with pw := Level.substPW (List.range us.length) us m.pw }) :: bs',
            by simp only [exprInstLevelsWalk, Expr.stripPis, hst', Option.map_some]⟩
      | _ => simp [Expr.stripPis] at hst
  intro n e body bs hst
  unfold exprInstLevels
  split
  · exact ⟨bs, hst⟩
  · exact hwalk n hst

private theorem getAppFn_exprInstLevels_const {us : List Level} {e : KExpr} {cKey : KKey} {cUs : List Level}
    (h : e.getAppFn = .const cKey cUs) :
    ∃ cUs', (exprInstLevels us e).getAppFn = .const cKey cUs' := by
  have hwalk : ∀ {e₀ : KExpr}, e₀.getAppFn = .const cKey cUs →
      ∃ cUs', (exprInstLevelsWalk us e₀).getAppFn = .const cKey cUs' := by
    intro e₀
    induction e₀ with
    | app f a ihf _ => intro h'; exact ihf h'
    | const k ls =>
      intro h'; simp only [Expr.getAppFn, Expr.const.injEq] at h'
      exact ⟨substLevelList ls us, by simp [exprInstLevelsWalk, Expr.getAppFn, h'.1]⟩
    | _ => intro h'; simp [Expr.getAppFn] at h'
  unfold exprInstLevels
  split
  · exact ⟨cUs, h⟩
  · exact hwalk h

private theorem stripPis_exprLvEq_const {n : Nat} {e₁ e₂ res₁ : KExpr}
    {bs₁ : List (KExpr × BinderMeta)} {cKey : KKey} {cUs : List Level}
    (h : ExprLvEq e₁ e₂) (hst : e₁.stripPis n = some (bs₁, res₁))
    (hfn : res₁.getAppFn = .const cKey cUs) :
    ∃ bs₂ res₂ cUs₂, e₂.stripPis n = some (bs₂, res₂) ∧ res₂.getAppFn = .const cKey cUs₂ := by
  induction n generalizing e₁ e₂ bs₁ with
  | zero =>
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hst
    obtain ⟨_, rfl⟩ := hst
    have hf := exprLvEq_getAppFn h
    rw [hfn] at hf
    cases hf2 : e₂.getAppFn with
    | const k₂ us₂ =>
      rw [hf2] at hf; cases hf; exact ⟨[], e₂, us₂, rfl, hf2⟩
    | _ => rw [hf2] at hf; cases hf
  | succ n' ih =>
    cases h with
    | @forallE d₁ d₂ b₁ b₂ m _ hb =>
      simp only [Expr.stripPis] at hst
      cases hs : b₁.stripPis n' with
      | none => rw [hs] at hst; cases hst
      | some p =>
        rcases p with ⟨pbs, pbody⟩
        rw [hs] at hst; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hst
        obtain ⟨_, rfl⟩ := hst
        obtain ⟨bs₂, res₂, cUs₂, hst₂, hfn₂⟩ := ih hb hs
        exact ⟨(d₂, m) :: bs₂, res₂, cUs₂, by simp [Expr.stripPis, hst₂], hfn₂⟩
    | bvar | fvar _ | sort _ | const _ | app _ _ | lam _ _ | letE _ _ _ | lit | proj _ =>
      simp [Expr.stripPis] at hst

private theorem stripPis_exprLvEq_sort {n : Nat} {e₁ e₂ : KExpr}
    {bs₁ : List (KExpr × BinderMeta)} {s₁ : Level}
    (h : ExprLvEq e₁ e₂) (hst : e₁.stripPis n = some (bs₁, .sort s₁)) :
    ∃ bs₂ s₂, e₂.stripPis n = some (bs₂, .sort s₂) := by
  induction n generalizing e₁ e₂ bs₁ with
  | zero =>
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hst
    obtain ⟨_, rfl⟩ := hst
    cases h with
    | sort _ => exact ⟨[], _, rfl⟩
  | succ n' ih =>
    cases h with
    | @forallE d₁ d₂ b₁ b₂ m _ hb =>
      simp only [Expr.stripPis] at hst
      cases hs : b₁.stripPis n' with
      | none => rw [hs] at hst; cases hst
      | some p =>
        rcases p with ⟨pbs, pbody⟩
        rw [hs] at hst; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hst
        obtain ⟨_, rfl⟩ := hst
        obtain ⟨bs₂, s₂, hst₂⟩ := ih hb hs
        exact ⟨(d₂, m) :: bs₂, s₂, by simp [Expr.stripPis, hst₂]⟩
    | bvar | fvar _ | sort _ | const _ | app _ _ | lam _ _ | letE _ _ _ | lit | proj _ =>
      simp [Expr.stripPis] at hst

/-- Extract `fieldsClassify V f flat 0 0 after = some (...)` for every `(c, j)` from a successful
`recTypeAt V f flat off nP 0 = some Rty₀` call. -/
private theorem extract_fieldsClassify_from_recTypeAt {V : ReconView} {f : Nat}
    {flat : List FlatEntry} {off nP : Nat} {Rty₀ : KExpr}
    (hRty : recTypeAt V f flat off nP 0 = some Rty₀) :
    ∀ (c : Nat) (ek : FlatEntry) (indD : IndData) (j : Nat) (cty after : KExpr) (np : Nat),
      flat[c]? = some ek → V.ind ek.addr = some (some indD) →
      j < indD.nctors → V.ctor indD.blk indD.idx j = some (cty, np) →
      peelCtorParams V f nP 0 ek.aux ek.params np 0 (exprInstLevels ek.levels cty) = some after →
      ∃ pfDoms ri rm pfRet pfNorm,
        fieldsClassify V f flat 0 0 after = some (pfDoms, ri, rm, pfRet, pfNorm) := by
  have hminorDoms : ∀ (fop : List Nat) (aux : Bool) (sp : List KExpr) (us : List KLevel)
      (nrp nMot motiveBase selfMemIdx : Nat) (blk : _root_.Address) (idx : Nat) (elim : KLevel)
      (cs : List Nat) (prev : Nat) (ms : List KExpr),
      minorDoms V f flat fop aux sp us nrp nMot motiveBase selfMemIdx blk idx elim prev cs = some ms →
      ∀ j ∈ cs, ∀ cty np after,
        V.ctor blk idx j = some (cty, np) →
        peelCtorParams V f nrp 0 aux sp np 0 (exprInstLevels us cty) = some after →
        ∃ pfDoms ri rm pfRet pfNorm,
          fieldsClassify V f flat 0 0 after = some (pfDoms, ri, rm, pfRet, pfNorm) := by
    intro fop aux sp us nrp nMot motiveBase selfMemIdx blk idx elim cs
    induction cs with
    | nil => intro _ _ _ j hj; cases hj
    | cons hd tl ih =>
      intro prev ms hm j hj cty np after hct hp
      simp only [minorDoms] at hm
      cases hc : V.ctor blk idx hd with
      | none => rw [hc] at hm; cases hm
      | some p =>
        rcases p with ⟨cty', np'⟩
        rw [hc] at hm; dsimp only at hm
        cases hma : minorAt V f flat fop (V.key (V.ctorAddr blk idx hd)) cty' np' aux sp us nrp nMot
            prev motiveBase selfMemIdx elim with
        | none => rw [hma] at hm; cases hm
        | some m =>
          rw [hma] at hm
          cases htl : minorDoms V f flat fop aux sp us nrp nMot motiveBase selfMemIdx blk idx elim (prev + 1) tl with
          | none => rw [htl] at hm; cases hm
          | some ms' =>
            rcases List.mem_cons.mp hj with rfl | hj'
            · have heq : (cty', np') = (cty, np) := Option.some.inj (hc.symm.trans hct)
              injection heq with h1 h2; subst h1 h2
              unfold minorAt at hma; dsimp only at hma
              rw [hp] at hma; dsimp only at hma
              cases hfc : fieldsClassify V f flat 0 0 after with
              | none => rw [hfc] at hma; cases hma
              | some res => rcases res with ⟨a, b, c, d, e⟩; exact ⟨a, b, c, d, e, rfl⟩
            · exact ih (prev + 1) ms' htl j hj' cty np after hct hp
  have hallMinors : ∀ (fop : List Nat) (nrp nMot motiveBase : Nat) (elim : KLevel)
      (es : List FlatEntry) (prev pos : Nat) (ms : List KExpr),
      allMinors V f flat fop nrp nMot motiveBase elim es prev pos = some ms →
      ∀ (c : Nat) (ek : FlatEntry) (indD : IndData) (j : Nat) (cty : KExpr) (np : Nat) (after : KExpr),
        es[c]? = some ek → V.ind ek.addr = some (some indD) →
        j < indD.nctors → V.ctor indD.blk indD.idx j = some (cty, np) →
        peelCtorParams V f nrp 0 ek.aux ek.params np 0 (exprInstLevels ek.levels cty) = some after →
        ∃ pfDoms ri rm pfRet pfNorm,
          fieldsClassify V f flat 0 0 after = some (pfDoms, ri, rm, pfRet, pfNorm) := by
    intro fop nrp nMot motiveBase elim es
    induction es with
    | nil => intro _ _ _ _ c _ _ _ _ _ _ hc; cases hc
    | cons hd tl ih =>
      intro prev pos ms hm c ek indD j cty np after hc hi hj hct hp
      simp only [allMinors] at hm
      cases hi0 : V.ind hd.addr with
      | none => rw [hi0] at hm; cases hm
      | some opt =>
        rw [hi0] at hm
        cases opt with
        | none => cases hm
        | some info0 =>
          dsimp only at hm
          cases hmd : minorDoms V f flat fop hd.aux hd.params hd.levels nrp nMot motiveBase pos
              info0.blk info0.idx elim prev (List.range info0.nctors) with
          | none => rw [hmd] at hm; cases hm
          | some ms0 =>
            rw [hmd] at hm; dsimp only at hm
            cases htl : allMinors V f flat fop nrp nMot motiveBase elim tl (prev + ms0.length) (pos + 1) with
            | none => rw [htl] at hm; simp at hm
            | some ms1 =>
              cases c with
              | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hc; subst hc
                have hi_eq : info0 = indD := Option.some.inj (Option.some.inj (hi0.symm.trans hi))
                subst hi_eq
                exact hminorDoms fop hd.aux hd.params hd.levels nrp nMot motiveBase pos info0.blk info0.idx
                  elim (List.range info0.nctors) prev ms0 hmd j (List.mem_range.mpr hj) cty np after hct hp
              | succ c' =>
                exact ih (prev + ms0.length) (pos + 1) ms1 htl c' ek indD j cty np after hc hi hj hct hp
  unfold recTypeAt at hRty
  cases h0 : flat[0]? with
  | none => rw [h0] at hRty; cases hRty
  | some e0 =>
    rw [h0] at hRty; dsimp only at hRty
    cases hi0 : V.ind e0.addr with
    | none => rw [hi0] at hRty; cases hRty
    | some opt =>
      rw [hi0] at hRty
      cases opt with
      | none => cases hRty
      | some prim =>
        dsimp only at hRty
        cases hcd : collectDoms V f nP (exprInstLevels ((List.range prim.nl).map fun i => Level.param (off + i)) prim.ty) with
        | none => rw [hcd] at hRty; cases hRty
        | some pP =>
          rw [hcd] at hRty; dsimp only at hRty
          cases hmot : allMotives V f (elimLevel off) nP flat 0 with
          | none => rw [hmot] at hRty; cases hRty
          | some motDoms =>
            rw [hmot] at hRty
            cases hfop : flatOwnParams V flat with
            | none => rw [hfop] at hRty; cases hRty
            | some fop =>
              rw [hfop] at hRty; dsimp only at hRty
              cases hmin : allMinors V f flat fop nP flat.length nP (elimLevel off) flat 0 0 with
              | none => rw [hmin] at hRty; cases hRty
              | some minDoms =>
                intro c ek indD j cty after np hc hi hj hct hp
                exact hallMinors fop nP flat.length nP (elimLevel off) flat 0 0 minDoms hmin
                  c ek indD j cty np after hc hi hj hct hp

private theorem lowerBVars_hasFvar_lbb {ni rP : Nat} :
    ∀ {e : KExpr} (c : Nat),
      noLooseIn c ni e = true →
      e.hasFvar = false →
      e.looseBVarsBounded (c + rP + ni) = true →
      (e.lowerBVars ni c).hasFvar = false ∧ (e.lowerBVars ni c).looseBVarsBounded (c + rP) = true := by
  intro e
  induction e with
  | bvar i =>
    intro c hno _ hlb
    simp only [noLooseIn, decide_eq_true_eq] at hno
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hlb
    simp only [Expr.lowerBVars]
    by_cases hge : i ≥ c + ni
    · simp only [hge, ↓reduceIte, Expr.hasFvar, Expr.looseBVarsBounded, decide_eq_true_eq]
      exact ⟨trivial, by omega⟩
    · simp only [hge, ↓reduceIte, Expr.hasFvar, Expr.looseBVarsBounded, decide_eq_true_eq]
      exact ⟨trivial, by rcases hno with h1 | h2 <;> omega⟩
  | fvar _ _ _ => intro _ _ hfv _; simp [Expr.hasFvar] at hfv
  | sort _ | const _ _ | lit _ => intro _ _ _ _; exact ⟨rfl, rfl⟩
  | app f a ihf iha =>
    intro c hno hfv hlb
    simp only [noLooseIn, Expr.hasFvar, Expr.looseBVarsBounded, Bool.and_eq_true, Bool.or_eq_false_iff] at hno hfv hlb
    obtain ⟨h1, h2⟩ := ihf c hno.1 hfv.1 hlb.1
    obtain ⟨h3, h4⟩ := iha c hno.2 hfv.2 hlb.2
    exact ⟨by simp [Expr.lowerBVars, Expr.hasFvar, h1, h3],
      by simp [Expr.lowerBVars, Expr.looseBVarsBounded, h2, h4]⟩
  | lam t b _ iht ihb | forallE t b _ iht ihb =>
    intro c hno hfv hlb
    simp only [noLooseIn, Expr.hasFvar, Expr.looseBVarsBounded, Bool.and_eq_true, Bool.or_eq_false_iff] at hno hfv hlb
    obtain ⟨h1, h2⟩ := iht c hno.1 hfv.1 hlb.1
    have hadd2 : c + 1 + rP + ni = c + rP + ni + 1 := by omega
    have hadd3 : c + 1 + rP = c + rP + 1 := by omega
    obtain ⟨h3, h4⟩ := ihb (c + 1) hno.2 hfv.2 (hadd2 ▸ hlb.2)
    exact ⟨by simp [Expr.lowerBVars, Expr.hasFvar, h1, h3],
      by simp [Expr.lowerBVars, Expr.looseBVarsBounded, h2, hadd3 ▸ h4]⟩
  | letE t v b _ iht ihv ihb =>
    intro c hno hfv hlb
    simp only [noLooseIn, Expr.hasFvar, Expr.looseBVarsBounded, Bool.and_eq_true, Bool.or_eq_false_iff] at hno hfv hlb
    obtain ⟨h1, h2⟩ := iht c hno.1.1 hfv.1.1 hlb.1.1
    obtain ⟨h3, h4⟩ := ihv c hno.1.2 hfv.1.2 hlb.1.2
    have hadd2 : c + 1 + rP + ni = c + rP + ni + 1 := by omega
    have hadd3 : c + 1 + rP = c + rP + 1 := by omega
    obtain ⟨h5, h6⟩ := ihb (c + 1) hno.2 hfv.2 (hadd2 ▸ hlb.2)
    exact ⟨by simp [Expr.lowerBVars, Expr.hasFvar, h1, h3, h5],
      by simp [Expr.lowerBVars, Expr.looseBVarsBounded, h2, h4, hadd3 ▸ h6]⟩
  | proj _ _ e ihe => intro c hno hfv hlb; exact ihe c hno hfv hlb

private theorem hasFvar_lbb_stripPis :
    ∀ {n : Nat} {e body : KExpr} {bs : List (KExpr × BinderMeta)} (d : Nat),
      e.hasFvar = false → e.looseBVarsBounded d = true →
      e.stripPis n = some (bs, body) →
      body.hasFvar = false ∧ body.looseBVarsBounded (d + n) = true
  | 0, _, _, _, d, hfv, hlb, hst => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hst
    obtain ⟨_, rfl⟩ := hst; exact ⟨hfv, by simpa using hlb⟩
  | n + 1, .forallE _ b _, body, bs, d, hfv, hlb, hst => by
    simp only [Expr.hasFvar, Expr.looseBVarsBounded, Bool.or_eq_false_iff, Bool.and_eq_true] at hfv hlb
    simp only [Expr.stripPis] at hst
    cases hs : b.stripPis n with
    | none => rw [hs] at hst; cases hst
    | some p =>
      rcases p with ⟨pbs, pbody⟩
      rw [hs] at hst; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hst
      obtain ⟨_, rfl⟩ := hst
      simpa [Nat.add_assoc, Nat.add_comm 1 n] using hasFvar_lbb_stripPis (d + 1) hfv.2 hlb.2 hs
  | _ + 1, .bvar _, _, _, _, _, _, hst | _ + 1, .fvar _ _, _, _, _, _, _, hst
  | _ + 1, .sort _, _, _, _, _, _, hst | _ + 1, .const _ _, _, _, _, _, _, hst
  | _ + 1, .app _ _, _, _, _, _, _, hst | _ + 1, .lam _ _ _, _, _, _, _, _, hst
  | _ + 1, .letE _ _ _ _, _, _, _, _, _, hst | _ + 1, .lit _, _, _, _, _, _, hst
  | _ + 1, .proj _ _ _, _, _, _, _, _, hst => by simp [Expr.stripPis] at hst

private theorem hasFvar_lbb_getAppArgs {d : Nat} :
    ∀ {e : KExpr}, e.hasFvar = false → e.looseBVarsBounded d = true →
      ∀ a ∈ e.getAppArgs, a.hasFvar = false ∧ a.looseBVarsBounded d = true := by
  intro e
  induction e with
  | app f x ihf _ =>
    intro hfv hlb a ha
    simp only [Expr.hasFvar, Expr.looseBVarsBounded, Bool.or_eq_false_iff, Bool.and_eq_true] at hfv hlb
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at ha
    rcases ha with hf | rfl
    · exact ihf hfv.1 hlb.1 a hf
    · exact ⟨hfv.2, hlb.2⟩
  | _ => intro _ _ _ ha; simp [Expr.getAppArgs] at ha

private theorem cr_getAppArgs {env : Env .anon} :
    ∀ {e : KExpr}, e.constsResolve env = true → ∀ a ∈ e.getAppArgs, a.constsResolve env = true := by
  intro e
  induction e with
  | app f x ihf _ =>
    intro h a ha; simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at ha
    rcases ha with hf | rfl
    · exact ihf h.1 a hf
    · exact h.2
  | _ => intro _ _ ha; simp [Expr.getAppArgs] at ha

private theorem cr_consumeWrapper {find? : KKey → Option (ConstantInfo .anon)} {env₂ : Env .anon}
    {t a : KExpr} (hc : Ix.Kernel.Semantics.consumeWrapper find? t = some a)
    (ht : t.constsResolve env₂ = true) : a.constsResolve env₂ = true := by
  unfold Ix.Kernel.Semantics.consumeWrapper at hc
  cases hfn : t.getAppFn with
  | const w ws =>
    rw [hfn] at hc
    cases hargs : t.getAppArgs with
    | nil => rw [hargs] at hc; cases hc
    | cons hd tl =>
      rw [hargs] at hc; dsimp only at hc
      split at hc
      · injection hc with ha; subst ha
        exact cr_getAppArgs ht hd (by rw [hargs]; exact List.mem_cons_self ..)
      · cases hc
  | _ => rw [hfn] at hc; cases hc

mutual

private theorem constsResolve_of_wrapRel {find? : KKey → Option (ConstantInfo .anon)} {env₂ : Env .anon} :
    ∀ {g d : KExpr}, WrapRel find? g d → letFree d = true → d.hasFvar = false →
      g.constsResolve env₂ = true → d.constsResolve env₂ = true
  | _, _, .bvar _, _, _, hg => hg
  | _, _, .fvar _, _, hfv, _ => by simp [Expr.hasFvar] at hfv
  | _, _, .sort _, _, _, hg => hg
  | _, _, .const _, _, _, hg => hg
  | _, _, .lit _, _, _, hg => hg
  | _, _, .app hf ha, hlf, hfv, hg => by
    simp only [letFree, Expr.hasFvar, Expr.constsResolve, Bool.and_eq_true, Bool.or_eq_false_iff] at hlf hfv hg ⊢
    exact ⟨constsResolve_of_wrapRel hf hlf.1 hfv.1 hg.1, constsResolve_of_wrapRel ha hlf.2 hfv.2 hg.2⟩
  | _, _, .lam _ hd hb, hlf, hfv, hg | _, _, .forallE _ hd hb, hlf, hfv, hg => by
    simp only [letFree, Expr.hasFvar, Expr.constsResolve, Bool.and_eq_true, Bool.or_eq_false_iff] at hlf hfv hg ⊢
    exact ⟨constsResolve_of_wrapDom hd hlf.1 hfv.1 hg.1, constsResolve_of_wrapRel hb hlf.2 hfv.2 hg.2⟩
  | _, _, .letE _ _ _, hlf, _, _ => by simp [letFree] at hlf
  | .proj _ _ e, .proj _ _ e', .proj he, hlf, hfv, hg => by
    simp only [letFree, Expr.hasFvar, Expr.constsResolve, Bool.and_eq_true] at hlf hfv hg ⊢
    exact ⟨hg.1, constsResolve_of_wrapRel he hlf hfv hg.2⟩
  | _, _, .zeta _, hlf, _, _ => by simp [letFree] at hlf

private theorem constsResolve_of_wrapDom {find? : KKey → Option (ConstantInfo .anon)} {env₂ : Env .anon} :
    ∀ {g d : KExpr}, Ix.Kernel.Semantics.WrapDom find? g d → letFree d = true → d.hasFvar = false →
      g.constsResolve env₂ = true → d.constsResolve env₂ = true
  | _, _, .keep hr, hlf, hfv, hg => constsResolve_of_wrapRel hr hlf hfv hg
  | _, _, .consume hc hd, hlf, hfv, hg => constsResolve_of_wrapDom hd hlf hfv (cr_consumeWrapper hc hg)

end

private theorem consRecsBare_consts_eq (recs : List (UniformRecSpec .anon)) (env : Env .anon) :
    (consRecsBare recs env).consts = (recs.map UniformBlockSpec.recInfoBare).reverse ++ env.consts := by
  have hgo : ∀ (e : Env .anon) (l : List (ConstantInfo .anon)),
      (Ix.Kernel.Model.Uniform.consInfos e l).consts = l.reverse ++ e.consts := by
    intro e l
    induction l generalizing e with
    | nil => rfl
    | cons hd tl ih =>
      simp only [Ix.Kernel.Model.Uniform.consInfos, List.foldl_cons, List.reverse_cons, List.append_assoc]
      exact ih ⟨hd :: e.consts⟩
  exact hgo env (recs.map UniformBlockSpec.recInfoBare)

private theorem consRecsBare_find?_of_old {env : Env .anon} {recs : List (UniformRecSpec .anon)}
    (hfresh : ∀ r ∈ recs, env.find? r.cv.name = none) {k : KKey}
    (hk : (env.find? k).isSome = true) :
    ((consRecsBare recs env).find? k).isSome = true := by
  simp only [Ix.Kernel.Env.find?, consRecsBare_consts_eq]
  rw [List.find?_append]
  cases h : ((recs.map UniformBlockSpec.recInfoBare).reverse).find? (·.name == k) with
  | none => simpa [Ix.Kernel.Env.find?] using hk
  | some ci => simp

private theorem consRecsBare_find?_mem {env : Env .anon} {recs : List (UniformRecSpec .anon)}
    {r : UniformRecSpec .anon} (hr : r ∈ recs) :
    ((consRecsBare recs env).find? r.cv.name).isSome = true := by
  simp only [Ix.Kernel.Env.find?, consRecsBare_consts_eq, List.find?_append]
  have hmem : UniformBlockSpec.recInfoBare r ∈ (recs.map UniformBlockSpec.recInfoBare).reverse :=
    List.mem_reverse.mpr (List.mem_map_of_mem hr)
  cases hf : ((recs.map UniformBlockSpec.recInfoBare).reverse).find? (·.name == r.cv.name) with
  | some _ => rfl
  | none =>
    have := List.find?_eq_none.mp hf _ hmem
    simp [UniformBlockSpec.recInfoBare, ConstantInfo.name, ConstantInfo.toConstantVal] at this

private theorem consRecsBare_find?_cases {env : Env .anon} {recs : List (UniformRecSpec .anon)}
    {k : KKey} (hk : ((consRecsBare recs env).find? k).isSome = true) :
    (∃ r ∈ recs, r.cv.name = k) ∨ (env.find? k).isSome = true := by
  simp only [Ix.Kernel.Env.find?, consRecsBare_consts_eq, List.find?_append] at hk
  cases hf : ((recs.map UniformBlockSpec.recInfoBare).reverse).find? (·.name == k) with
  | some ci =>
    have hmem := List.mem_reverse.mp (List.mem_of_find?_eq_some hf)
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmem
    have hnm : r.cv.name = k := eq_of_beq (by simpa [UniformBlockSpec.recInfoBare, ConstantInfo.name, ConstantInfo.toConstantVal] using List.find?_some hf)
    exact Or.inl ⟨r, hr, hnm⟩
  | none => rw [hf] at hk; exact Or.inr (by simpa [Ix.Kernel.Env.find?] using hk)

private theorem basisStore_no_rPrj :
    StoreInhabit.basisRows.all (fun p => match p.2.info with | .rPrj _ => false | _ => true) = true := by
  decide

private theorem reservedBasisNames_role_mrg :
    Ix.Kernel.reservedBasisNames.all (fun k : KKey =>
      match k with | .role r => TableInhabit.basisRoleOrder.contains r | _ => false) = true := by
  decide

private theorem not_reservedBasisNames_of_rPrj {t : Ix.Kernel.RoleTable} {E₀ Ec : Ixon.Env}
    {rb x : _root_.Address} {idx : UInt64} {cx : Ixon.Constant}
    (htwf : t.wf = true) (hpin : PreludePinned t)
    (hE₀_Ec : ∀ y c, recordOf E₀ y = some c → recordOf Ec y = some c)
    (hEc_bas : ∀ y c, recordOf StoreInhabit.basisStore y = some c → recordOf Ec y = some c)
    (hcx : recordOf E₀ x = some cx) (hinfo : cx.info = .rPrj ⟨idx, rb⟩) :
    Ix.Kernel.reservedBasisNames.contains (Core.keyOf t x) = false := by
  cases hres : Ix.Kernel.reservedBasisNames.contains (Core.keyOf t x) with
  | false => rfl
  | true =>
    exfalso
    have hmem : Core.keyOf t x ∈ Ix.Kernel.reservedBasisNames := List.mem_of_elem_eq_true hres
    have hrb := List.all_eq_true.mp reservedBasisNames_role_mrg _ hmem
    obtain ⟨r, hr_ord, hkey_r⟩ : ∃ r ∈ TableInhabit.basisRoleOrder, Core.keyOf t x = .role r := by
      cases hk : Core.keyOf t x with
      | role r => rw [hk] at hrb; exact ⟨r, List.mem_of_elem_eq_true hrb, rfl⟩
      | id _ | aux _ _ => rw [hk] at hrb; cases hrb
    obtain ⟨a_b, c_b, _, hkb, hcb_st⟩ := basisRole_in_basisStore_mr htwf hpin hr_ord
    have ha_eq : x = a_b := Core.keyOf_inj htwf (hkey_r.trans hkb.symm)
    subst ha_eq
    have hcb_eq : c_b = cx := Option.some.inj ((hEc_bas x c_b hcb_st).symm.trans (hE₀_Ec x cx hcx))
    subst hcb_eq
    have hmem_row := StoreInhabit.store_record_inv hcb_st
    have hno := List.all_eq_true.mp basisStore_no_rPrj (x, c_b) hmem_row
    rw [hinfo] at hno; cases hno

private theorem exprLvEq_wrapForalls {elim : Level} :
    ∀ {b₁ b₂ : KExpr} {ds₁ ds₂ : List KExpr},
      ExprLvEq b₁ b₂ → List.Forall₂ ExprLvEq ds₁ ds₂ →
      ExprLvEq (wrapForalls b₁ ds₁ elim) (wrapForalls b₂ ds₂ elim)
  | _, _, _, _, hb, .nil => hb
  | _, _, _, _, hb, .cons hd htl => .forallE hd (exprLvEq_wrapForalls hb htl)

private theorem minorSlotsOf_congr {ctors₁ ctors₂ : List (List (ClassCtor .anon))}
    (hct_len : ctors₁.length = ctors₂.length)
    (hct : ∀ (c : Nat) (xs₁ xs₂ : List (ClassCtor .anon)), ctors₁[c]? = some xs₁ → ctors₂[c]? = some xs₂ →
      xs₁.length = xs₂.length ∧
      ∀ (j : Nat) (x₁ x₂ : ClassCtor .anon), xs₁[j]? = some x₁ → xs₂[j]? = some x₂ →
        x₁.cv.name = x₂.cv.name ∧ x₁.nF = x₂.nF ∧ x₁.kinds = x₂.kinds) :
    Decl.minorSlotsOf ctors₁ = Decl.minorSlotsOf ctors₂ := by
  unfold Decl.minorSlotsOf
  congr 1
  refine List.ext_getElem (by simp [hct_len]) fun c h1 h2 => ?_
  have hc1 : c < ctors₁.length := by simpa using h1
  have hc2 : c < ctors₂.length := by simpa using h2
  simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  obtain ⟨hxlen, hx⟩ := hct c (ctors₁[c]'hc1) (ctors₂[c]'hc2)
    (List.getElem?_eq_getElem hc1) (List.getElem?_eq_getElem hc2)
  refine List.ext_getElem (by simp [hxlen]) fun j hj1 hj2 => ?_
  have hj_lt1 : j < (ctors₁[c]'hc1).length := by simpa using hj1
  have hj_lt2 : j < (ctors₂[c]'hc2).length := by simpa using hj2
  simp only [List.getElem_map]
  obtain ⟨hnm, hnf, hki⟩ := hx j ((ctors₁[c]'hc1)[j]'hj_lt1) ((ctors₂[c]'hc2)[j]'hj_lt2)
    (List.getElem?_eq_getElem hj_lt1) (List.getElem?_eq_getElem hj_lt2)
  simp only [Decl.ctorIhs, hnm, hnf, hki]

private theorem buildFlatSlots_congr_ctors {cls : List (TargetMajor .anon)}
    {ctors₁ ctors₂ : List (List (ClassCtor .anon))}
    (hct_len : ctors₁.length = ctors₂.length)
    (hct : ∀ (c : Nat) (xs₁ xs₂ : List (ClassCtor .anon)), ctors₁[c]? = some xs₁ → ctors₂[c]? = some xs₂ →
      xs₁.length = xs₂.length ∧
      ∀ (j : Nat) (x₁ x₂ : ClassCtor .anon), xs₁[j]? = some x₁ → xs₂[j]? = some x₂ →
        x₁.cv.name = x₂.cv.name ∧ x₁.nF = x₂.nF ∧ x₁.kinds = x₂.kinds) :
    buildFlatSlots cls ctors₁ = buildFlatSlots cls ctors₂ := by
  simp only [buildFlatSlots, minorSlotsOf_congr hct_len hct]

private theorem openPisAtFvars_params_props :
    ∀ (n d : Nat) {e r : KExpr} {fvs : List KExpr},
      e.fvarsBelow d → e.looseBVarsBounded 0 = true →
      openPisAtFvars n e d = some (fvs, r) →
      fvs.length = n ∧
      ∀ p < n, ∃ dom, fvs[p]? = some (.fvar (d + p) dom) ∧
        dom.fvarsBelow (d + p) ∧ dom.looseBVarsBounded 0 = true
  | 0, _, _, _, _, _, _, h => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, fun _ hp => by omega⟩
  | n + 1, d, .forallE dm bo _, r, fvs, hfv, hlb, h => by
    simp only [Expr.fvarsBelow] at hfv
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [openPisAtFvars] at h
    cases ho : openPisAtFvars n (bo.instantiate1 (.fvar d dm)) (d + 1) with
    | none => rw [ho] at h; cases h
    | some q =>
      rcases q with ⟨rest, res⟩
      rw [ho] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hbo_fv : (bo.instantiate1 (.fvar d dm)).fvarsBelow (d + 1) :=
        Decl.instantiate1_fvarsBelow (d := d + 1) (show (.fvar d dm : KExpr).fvarsBelow (d + 1) from Nat.lt_succ_self d)
          0 bo (Expr.fvarsBelow_mono (Nat.le_succ d) hfv.2)
      have hbo_lb : (bo.instantiate1 (.fvar d dm)).looseBVarsBounded 0 = true :=
        Decl.instantiate1_looseBVarsBounded (a := .fvar d dm) rfl 0 bo hlb.2
      obtain ⟨hlen, hrest⟩ := openPisAtFvars_params_props n (d + 1) hbo_fv hbo_lb ho
      refine ⟨by simp [hlen], fun p hp => ?_⟩
      cases p with
      | zero => exact ⟨dm, rfl, by simpa using hfv.1, hlb.1⟩
      | succ p' =>
        obtain ⟨dom, hget, h1, h2⟩ := hrest p' (Nat.lt_of_succ_lt_succ hp)
        exact ⟨dom, by simpa [Nat.add_assoc, Nat.add_comm 1 p'] using hget,
          by simpa [Nat.add_assoc, Nat.add_comm 1 p'] using h1, h2⟩
  | _ + 1, _, .bvar _, _, _, _, _, h | _ + 1, _, .fvar _ _, _, _, _, _, h
  | _ + 1, _, .sort _, _, _, _, _, h | _ + 1, _, .const _ _, _, _, _, _, h
  | _ + 1, _, .app _ _, _, _, _, _, h | _ + 1, _, .lam _ _ _, _, _, _, _, h
  | _ + 1, _, .letE _ _ _ _, _, _, _, _, h | _ + 1, _, .lit _, _, _, _, _, h
  | _ + 1, _, .proj _ _ _, _, _, _, _, h => by simp [openPisAtFvars] at h

/-! ## Section 2: Root-constructor-only `ClassGen` transport for `RecPos*` -/

section RecPosChangeRootCtors

mutual

private theorem recPosFieldD_change_root_ctors {J : JudgementsW .anon} {env : Env .anon}
    {spec : UniformBlockSpec .anon} {g₁ g₂ : ClassGen .anon} {memberSynTys : List KExpr}
    (hg_cls : g₁.cls = g₂.cls) (hg_params : g₁.params = g₂.params)
    (hg_ctors : ∀ (c_cls : Nat) (ci' : TargetMajor .anon), g₁.cls[c_cls]? = some ci' → ci'.member = none →
      g₁.ctors[c_cls]? = g₂.ctors[c_cls]?)
    (hmem_ind : ∀ (c_cls : Nat) (ci' : TargetMajor .anon), g₁.cls[c_cls]? = some ci' → ci'.member.isSome = true →
      spec.memberNames.contains ci'.ind = true)
    (henv_disj : ∀ C cvC capsC, env.find? C = some (.indInfo cvC capsC) →
      spec.memberNames.contains C = false →
      ∀ x ∈ capsC.all, spec.memberNames.contains x = false)
    {ctx : PosCtx .anon} {targets : List KExpr} {holeCls : Nat → Nat → Prop}
    {dep : Nat} {calleeCls : Nat → Prop} {tl : Nat} {e nf : KExpr}
    (hnames : ctx.names = spec.memberNames) :
    RecPosFieldD J env spec g₁ memberSynTys ctx targets holeCls dep calleeCls tl e nf →
    RecPosFieldD J env spec g₂ memberSynTys ctx targets holeCls dep calleeCls tl e nf
  | .constSelf h1 h2 h3 => .constSelf h1 h2 h3
  | .const h1 h2 h3 h4 => .const h1 h2 h3 h4
  | .pi h1 h2 h3 hb =>
    .pi h1 h2 h3 (recPosFieldD_change_root_ctors hg_cls hg_params hg_ctors hmem_ind henv_disj hnames hb)
  | .hole h1 h2 h3 h4 h5 => .hole h1 h2 h3 h4 h5
  | .cont (ctxBase := ctxBase) (targetsBase := targetsBase) (holeClsBase := holeClsBase)
      (grpNames := grpNames) hbase hw hf hnq hnc hall hus hnp hpArgs hiArgs hsort hnd hiff hcLen hiLen hcC hC hia hcl hinf hmem =>
    .cont
      (hbase.elim Or.inl fun ⟨hb1, hb2, hb3⟩ => Or.inr ⟨hb1, by simpa [rootMemberTargets, hg_params] using hb2, hb3⟩)
      hw hf hnq hnc hall hus hnp hpArgs hiArgs hsort hnd hiff hcLen hiLen hcC hC hia hcl hinf
      (fun c hc =>
        recPosContMem_change_root_ctors hg_cls hg_params hg_ctors hmem_ind henv_disj
          (hbase.elim (fun h1 => h1.1 ▸ hnames) (fun h1 => h1.1 ▸ hnames))
          (henv_disj _ _ _ hf (hnames ▸ hnc) _ ((hiff _).mp (by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]; exact List.getElem_mem hc)))
          (hmem c hc))

private theorem recPosContMem_change_root_ctors {J : JudgementsW .anon} {env : Env .anon}
    {spec : UniformBlockSpec .anon} {g₁ g₂ : ClassGen .anon} {memberSynTys : List KExpr}
    (hg_cls : g₁.cls = g₂.cls) (hg_params : g₁.params = g₂.params)
    (hg_ctors : ∀ (c_cls : Nat) (ci' : TargetMajor .anon), g₁.cls[c_cls]? = some ci' → ci'.member = none →
      g₁.ctors[c_cls]? = g₂.ctors[c_cls]?)
    (hmem_ind : ∀ (c_cls : Nat) (ci' : TargetMajor .anon), g₁.cls[c_cls]? = some ci' → ci'.member.isSome = true →
      spec.memberNames.contains ci'.ind = true)
    (henv_disj : ∀ C cvC capsC, env.find? C = some (.indInfo cvC capsC) →
      spec.memberNames.contains C = false →
      ∀ x ∈ capsC.all, spec.memberNames.contains x = false)
    {ctx ctxBase : PosCtx .anon} {targetsBase : List KExpr}
    {holeClsBase grpClsRel : Nat → Nat → Prop}
    {lpsC : List LevelParam} {nPc : Nat} {us : List Level} {pArgs : List KExpr}
    {bs : Level} {grpNames : List KKey} {cIdxs : List Nat} {instTys : List KExpr} {c : Nat}
    (hbase_names : ctxBase.names = spec.memberNames)
    (hc_disj : spec.memberNames.contains (grpNames.getD c default) = false) :
    RecPosContMem J env spec g₁ memberSynTys ctx ctxBase targetsBase holeClsBase
      lpsC nPc us pArgs bs grpNames cIdxs instTys grpClsRel c →
    RecPosContMem J env spec g₂ memberSynTys ctx ctxBase targetsBase holeClsBase
      lpsC nPc us pArgs bs grpNames cIdxs instTys grpClsRel c
  | .mk hf hlps hinst hstrip hsM hibs hrel hclen hctors =>
    .mk hf hlps hinst hstrip hsM hibs
      (fun c_cls hrc =>
        let ⟨hlt, ci', hci', hind', hcm⟩ := hrel c_cls hrc
        ⟨hg_cls ▸ hlt, ci', hg_cls ▸ hci', hind', hg_params ▸ hcm⟩)
      hclen
      (fun j hj =>
        recPosContCtor_change_root_ctors hg_cls hg_params hg_ctors hmem_ind henv_disj hbase_names
          (fun c_cls hrc ci' hci' => by
            obtain ⟨_, ci'', hci'', hind'', _⟩ := hrel c_cls hrc
            have heq : ci'' = ci' := Option.some.inj (hci''.symm.trans hci'); subst ci''
            cases hm : ci'.member with
            | none => rfl
            | some m =>
              have h1 := hmem_ind c_cls ci' hci' (by simp [hm])
              rw [hind'', hc_disj] at h1; cases h1)
          (hctors j hj))

private theorem recPosContCtor_change_root_ctors {J : JudgementsW .anon} {env : Env .anon}
    {spec : UniformBlockSpec .anon} {g₁ g₂ : ClassGen .anon} {memberSynTys : List KExpr}
    (hg_cls : g₁.cls = g₂.cls) (hg_params : g₁.params = g₂.params)
    (hg_ctors : ∀ (c_cls : Nat) (ci' : TargetMajor .anon), g₁.cls[c_cls]? = some ci' → ci'.member = none →
      g₁.ctors[c_cls]? = g₂.ctors[c_cls]?)
    (hmem_ind : ∀ (c_cls : Nat) (ci' : TargetMajor .anon), g₁.cls[c_cls]? = some ci' → ci'.member.isSome = true →
      spec.memberNames.contains ci'.ind = true)
    (henv_disj : ∀ C cvC capsC, env.find? C = some (.indInfo cvC capsC) →
      spec.memberNames.contains C = false →
      ∀ x ∈ capsC.all, spec.memberNames.contains x = false)
    {ctxBase : PosCtx .anon} {targetsBase : List KExpr}
    {holeClsBase grpClsRel : Nat → Nat → Prop}
    {nPc : Nat} {us : List Level} {pArgs : List KExpr}
    {grpNames : List KKey} {cIdxs : List Nat} {instTys : List KExpr}
    {c j : Nat} {ctorKey : KKey} {cvCj : ConstantVal .anon} {nFj : Nat}
    (hbase_names : ctxBase.names = spec.memberNames)
    (hrel_none : ∀ (c_cls : Nat), grpClsRel c c_cls → ∀ (ci' : TargetMajor .anon), g₁.cls[c_cls]? = some ci' → ci'.member = none) :
    RecPosContCtor J env spec g₁ memberSynTys ctxBase targetsBase holeClsBase nPc us pArgs
      grpNames cIdxs instTys grpClsRel c j ctorKey cvCj nFj →
    RecPosContCtor J env spec g₂ memberSynTys ctxBase targetsBase holeClsBase nPc us pArgs
      grpNames cIdxs instTys grpClsRel c j ctorKey cvCj nFj
  | .mk hf hcr hinf hsort hpt hdm hrm hk53 =>
    .mk hf hcr hinf hsort
      (recPosTeleD_change_root_ctors hg_cls hg_params hg_ctors hmem_ind henv_disj
        (by simpa [PosCtx.pushCont] using hbase_names) hpt)
      hdm hrm
      (fun c_cls ci' xs' x' dfvs' dres' ws' hrc hci' hxs' hx' hop hws i t tl hki => by
        have hci1 : g₁.cls[c_cls]? = some ci' := hg_cls.symm ▸ hci'
        have hxs1 : g₁.ctors[c_cls]? = some xs' := (hg_ctors c_cls ci' hci1 (hrel_none c_cls hrc ci' hci1)).trans hxs'
        have hres := hk53 c_cls ci' xs' x' dfvs' dres' ws' hrc hci1 hxs1 hx' hop hws i t tl hki
        exact ⟨hres.1, by rw [← hg_params, ← hg_cls]; exact hres.2⟩)

private theorem recPosTeleD_change_root_ctors {J : JudgementsW .anon} {env : Env .anon}
    {spec : UniformBlockSpec .anon} {g₁ g₂ : ClassGen .anon} {memberSynTys : List KExpr}
    (hg_cls : g₁.cls = g₂.cls) (hg_params : g₁.params = g₂.params)
    (hg_ctors : ∀ (c_cls : Nat) (ci' : TargetMajor .anon), g₁.cls[c_cls]? = some ci' → ci'.member = none →
      g₁.ctors[c_cls]? = g₂.ctors[c_cls]?)
    (hmem_ind : ∀ (c_cls : Nat) (ci' : TargetMajor .anon), g₁.cls[c_cls]? = some ci' → ci'.member.isSome = true →
      spec.memberNames.contains ci'.ind = true)
    (henv_disj : ∀ C cvC capsC, env.find? C = some (.indInfo cvC capsC) →
      spec.memberNames.contains C = false →
      ∀ x ∈ capsC.all, spec.memberNames.contains x = false)
    {ctx : PosCtx .anon} {targets : List KExpr} {holeCls : Nat → Nat → Prop}
    {base nF j m : Nat} {cur : KExpr} {ords : List Bool} {domNfs resArgs : List KExpr}
    {fieldCalls : List ((Nat → Prop) × Nat)}
    (hnames : ctx.names = spec.memberNames) :
    RecPosTeleD J env spec g₁ memberSynTys ctx targets holeCls base nF j cur ords domNfs fieldCalls m resArgs →
    RecPosTeleD J env spec g₂ memberSynTys ctx targets holeCls base nF j cur ords domNfs fieldCalls m resArgs
  | .nil hm har hargs => .nil hm har hargs
  | .cons hfd hord hnu hrest =>
    .cons
      (recPosFieldD_change_root_ctors hg_cls hg_params hg_ctors hmem_ind henv_disj hnames hfd)
      hord hnu
      (recPosTeleD_change_root_ctors hg_cls hg_params hg_ctors hmem_ind henv_disj hnames hrest)

end

private theorem recRootCtorWalkJ_change_root_ctors {J : JudgementsW .anon} {env : Env .anon}
    {spec : UniformBlockSpec .anon} {g₁ g₂ : ClassGen .anon} {memberSynTys : List KExpr}
    (hg_cls : g₁.cls = g₂.cls) (hg_params : g₁.params = g₂.params)
    (hg_ctors : ∀ (c_cls : Nat) (ci' : TargetMajor .anon), g₁.cls[c_cls]? = some ci' → ci'.member = none →
      g₁.ctors[c_cls]? = g₂.ctors[c_cls]?)
    (hmem_ind : ∀ (c_cls : Nat) (ci' : TargetMajor .anon), g₁.cls[c_cls]? = some ci' → ci'.member.isSome = true →
      spec.memberNames.contains ci'.ind = true)
    (henv_disj : ∀ C cvC capsC, env.find? C = some (.indInfo cvC capsC) →
      spec.memberNames.contains C = false →
      ∀ x ∈ capsC.all, spec.memberNames.contains x = false)
    {c : Nat} {x₁ x₂ : ClassCtor .anon} {dfvs ws : List KExpr}
    (hx_cv : x₁.cv = x₂.cv) (hx_nF : x₁.nF = x₂.nF)
    (hx_kinds : x₁.kinds = x₂.kinds) (hx_tyD : x₁.tyD = x₂.tyD)
    (h : RecRootCtorWalkJ J env spec g₁ memberSynTys c x₁ dfvs ws) :
    RecRootCtorWalkJ J env spec g₂ memberSynTys c x₂ dfvs ws := by
  obtain ⟨holes0, openedCur, tyC, sC, ords, domNfs, resArgs, fieldCalls,
    h1, h2, h3, h4, h5, h6, h7, hinf, hso, hpt, hdm, hrm, hcalls, hback, hws⟩ := h
  refine ⟨holes0, openedCur, tyC, sC, ords, domNfs, resArgs, fieldCalls,
    h1, hg_params ▸ h2, by rw [← hx_cv, ← hg_params]; exact h3, h4, h5, h6, h7, hinf, hso,
    ?_, hdm, hrm, hx_kinds ▸ hcalls, by rw [← hx_tyD, rootMemberTargets, ← hg_params]; exact hback,
    by simpa only [rootMemberTargets, ← hg_params, ← hx_nF] using hws⟩
  rw [← hx_nF, rootMemberTargets, ← hg_params]
  exact recPosTeleD_change_root_ctors hg_cls hg_params hg_ctors hmem_ind henv_disj rfl hpt

end RecPosChangeRootCtors

/-! ## Section 3: Constructor classification extraction & parameterized two-`ClassGen` builder -/

private theorem getAppFn_instantiate1_const {v : KExpr} {cKey : KKey} {cUs : List Level} :
    ∀ {e : KExpr} (c : Nat), e.getAppFn = .const cKey cUs →
      (e.instantiate1 v c).getAppFn = .const cKey cUs := by
  intro e
  induction e with
  | app f _ ihf _ => intro c h; exact ihf c h
  | const _ _ => intro _ h; exact h
  | _ => intro _ h; simp [Expr.getAppFn] at h

private theorem stripPis_instantiate1_const {v : KExpr} {cKey : KKey} {cUs : List Level} :
    ∀ (m : Nat) {e r : KExpr} {bs : List (KExpr × BinderMeta)} (c : Nat),
      e.stripPis m = some (bs, r) → r.getAppFn = .const cKey cUs →
      ∃ bs' r', (e.instantiate1 v c).stripPis m = some (bs', r') ∧ r'.getAppFn = .const cKey cUs
  | 0, _, _, _, c, h, hfn => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact ⟨[], _, rfl, getAppFn_instantiate1_const c hfn⟩
  | m + 1, .forallE d b mb, r, bs, c, h, hfn => by
    simp only [Expr.stripPis] at h
    cases hs : b.stripPis m with
    | none => rw [hs] at h; cases h
    | some p =>
      rcases p with ⟨pbs, pbody⟩
      rw [hs] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      obtain ⟨pbs', r', hs', hfn'⟩ := stripPis_instantiate1_const m (c + 1) hs hfn
      exact ⟨(d.instantiate1 v c, mb) :: pbs', r', by rw [Expr.instantiate1, Expr.stripPis, hs']; rfl, hfn'⟩
  | _ + 1, .bvar _, _, _, _, h, _ | _ + 1, .fvar _ _, _, _, _, h, _ | _ + 1, .sort _, _, _, _, h, _
  | _ + 1, .const _ _, _, _, _, h, _ | _ + 1, .app _ _, _, _, _, h, _ | _ + 1, .lam _ _ _, _, _, _, h, _
  | _ + 1, .letE _ _ _ _, _, _, _, h, _ | _ + 1, .lit _, _, _, _, h, _ | _ + 1, .proj _ _ _, _, _, _, h, _ => by
    simp [Expr.stripPis] at h

private theorem instPisWith_stripPis_const {cKey : KKey} {cUs : List Level} :
    ∀ (ds : List KExpr) {k : Nat} {e res : KExpr} {bs : List (KExpr × BinderMeta)},
      e.stripPis (ds.length + k) = some (bs, res) →
      res.getAppFn = .const cKey cUs →
      ∃ tyD bs' res', instPisWith ds e = some tyD ∧ tyD.stripPis k = some (bs', res') ∧
        res'.getAppFn = .const cKey cUs
  | [], k, e, res, bs, hst, hfn => by
    rw [List.length_nil, Nat.zero_add] at hst
    exact ⟨e, bs, res, rfl, hst, hfn⟩
  | d :: rest, k, .forallE _ b _, res, bs, hst, hfn => by
    rw [List.length_cons, Nat.succ_add] at hst
    simp only [Expr.stripPis] at hst
    cases hs : b.stripPis (rest.length + k) with
    | none => rw [hs] at hst; cases hst
    | some p =>
      rcases p with ⟨pbs, pbody⟩
      rw [hs] at hst; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hst
      obtain ⟨_, rfl⟩ := hst
      obtain ⟨bs1, r1, hs1, hfn1⟩ := stripPis_instantiate1_const (v := d) (rest.length + k) 0 hs hfn
      exact instPisWith_stripPis_const rest hs1 hfn1
  | _ :: _, _, .bvar _, _, _, hst, _ | _ :: _, _, .fvar _ _, _, _, hst, _
  | _ :: _, _, .sort _, _, _, hst, _ | _ :: _, _, .const _ _, _, _, hst, _
  | _ :: _, _, .app _ _, _, _, hst, _ | _ :: _, _, .lam _ _ _, _, _, hst, _
  | _ :: _, _, .letE _ _ _ _, _, _, hst, _ | _ :: _, _, .lit _, _, _, hst, _
  | _ :: _, _, .proj _ _ _, _, _, hst, _ => by
    rw [List.length_cons, Nat.succ_add] at hst; simp [Expr.stripPis] at hst

private theorem openPisAtFvars_stripPis_const {cKey : KKey} {cUs : List Level} :
    ∀ (k : Nat) {e res : KExpr} {bs : List (KExpr × BinderMeta)} (start : Nat)
      {dfvs : List KExpr} {dres : KExpr},
      e.stripPis k = some (bs, res) → res.getAppFn = .const cKey cUs →
      openPisAtFvars k e start = some (dfvs, dres) →
      dres.getAppFn = .const cKey cUs
  | 0, e, res, _, _, _, dres, hst, hfn, hop => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hst
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
    obtain ⟨_, rfl⟩ := hst; obtain ⟨_, rfl⟩ := hop; exact hfn
  | k + 1, .forallE dm bo _, res, _, start, _, dres, hst, hfn, hop => by
    simp only [Expr.stripPis] at hst
    cases hs : bo.stripPis k with
    | none => rw [hs] at hst; cases hst
    | some p =>
      rcases p with ⟨pbs, pbody⟩
      rw [hs] at hst; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hst
      obtain ⟨_, rfl⟩ := hst
      simp only [openPisAtFvars] at hop
      cases ho : openPisAtFvars k (bo.instantiate1 (.fvar start dm)) (start + 1) with
      | none => rw [ho] at hop; cases hop
      | some q =>
        rcases q with ⟨qfs, qres⟩
        rw [ho] at hop; simp only [Option.some.injEq, Prod.mk.injEq] at hop
        obtain ⟨_, rfl⟩ := hop
        obtain ⟨bs', r', hs', hfn'⟩ := stripPis_instantiate1_const (v := .fvar start dm) k 0 hs hfn
        exact openPisAtFvars_stripPis_const k (start + 1) hs' hfn' ho
  | _ + 1, .bvar _, _, _, _, _, _, hst, _, _ | _ + 1, .fvar _ _, _, _, _, _, _, hst, _, _
  | _ + 1, .sort _, _, _, _, _, _, hst, _, _ | _ + 1, .const _ _, _, _, _, _, _, hst, _, _
  | _ + 1, .app _ _, _, _, _, _, _, hst, _, _ | _ + 1, .lam _ _ _, _, _, _, _, _, hst, _, _
  | _ + 1, .letE _ _ _ _, _, _, _, _, _, hst, _, _ | _ + 1, .lit _, _, _, _, _, _, hst, _, _
  | _ + 1, .proj _ _ _, _, _, _, _, _, hst, _, _ => by simp [Expr.stripPis] at hst

private theorem ctorTeleOk_inv {e : KExpr} {n : Nat} (h : Expr.ctorTeleOk e n = true) :
    ∃ bs res k us, e.stripPis n = some (bs, res) ∧ res.getAppFn = .const k us := by
  unfold Expr.ctorTeleOk at h
  cases hs : e.stripPis n with
  | none => rw [hs] at h; cases h
  | some p =>
    rcases p with ⟨bs, res⟩
    rw [hs] at h; dsimp only at h
    cases hf : res.getAppFn with
    | const k us => exact ⟨bs, res, k, us, rfl, hf⟩
    | _ => rw [hf] at h; cases h

private theorem piResult_of_stripPis_eq {n : Nat} {e res : KExpr} {bs : List (KExpr × BinderMeta)}
    {k : KKey} {us : List Level}
    (hst : e.stripPis n = some (bs, res)) (hfn : res.getAppFn = .const k us) :
    e.piResult = res := by
  induction n generalizing e bs with
  | zero =>
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hst
    obtain ⟨_, rfl⟩ := hst
    cases e with
    | forallE _ _ _ => simp [Expr.getAppFn] at hfn
    | _ => rfl
  | succ n' ih =>
    cases e with
    | forallE _ b _ =>
      simp only [Expr.stripPis] at hst
      cases hs : b.stripPis n' with
      | none => rw [hs] at hst; cases hst
      | some p =>
        rcases p with ⟨pbs, pbody⟩
        rw [hs] at hst; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hst
        obtain ⟨_, rfl⟩ := hst
        simp only [Expr.piResult]
        exact ih hs
    | _ => simp [Expr.stripPis] at hst

private theorem hasFvar_liftLooseBVars_mrg (s : Nat) :
    ∀ {e : KExpr} (c : Nat), e.hasFvar = false → (e.liftLooseBVars s c).hasFvar = false := by
  intro e
  induction e with
  | bvar _ => intro c _; simp only [Expr.liftLooseBVars]; split <;> rfl
  | fvar _ _ _ => intro _ h; simp [Expr.hasFvar] at h
  | sort _ | const _ _ | lit _ => intro _ _; rfl
  | app _ _ ihf iha =>
    intro c h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Expr.liftLooseBVars, Expr.hasFvar, ihf c h.1, iha c h.2]
  | lam _ _ _ iht ihb | forallE _ _ _ iht ihb =>
    intro c h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Expr.liftLooseBVars, Expr.hasFvar, iht c h.1, ihb (c + 1) h.2]
  | letE _ _ _ _ iht ihv ihb =>
    intro c h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Expr.liftLooseBVars, Expr.hasFvar, iht c h.1.1, ihv c h.1.2, ihb (c + 1) h.2]
  | proj _ _ _ ih => intro c h; exact ih c h

private theorem hasFvar_instantiate1Lift_mrg {v : KExpr} (hv : v.hasFvar = false) :
    ∀ {e : KExpr} (c : Nat), e.hasFvar = false → (e.instantiate1Lift v c).hasFvar = false := by
  intro e
  induction e with
  | bvar _ =>
    intro c _; simp only [Expr.instantiate1Lift]; split
    · exact hasFvar_liftLooseBVars_mrg c 0 hv
    · split <;> rfl
  | fvar _ _ _ => intro _ h; simp [Expr.hasFvar] at h
  | sort _ | const _ _ | lit _ => intro _ _; rfl
  | app _ _ ihf iha =>
    intro c h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Expr.instantiate1Lift, Expr.hasFvar, ihf c h.1, iha c h.2]
  | lam _ _ _ iht ihb | forallE _ _ _ iht ihb =>
    intro c h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Expr.instantiate1Lift, Expr.hasFvar, iht c h.1, ihb (c + 1) h.2]
  | letE _ _ _ _ iht ihv ihb =>
    intro c h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Expr.instantiate1Lift, Expr.hasFvar, iht c h.1.1, ihv c h.1.2, ihb (c + 1) h.2]
  | proj _ _ _ ih => intro c h; exact ih c h

private theorem lbb_liftLooseBVars_mrg (s : Nat) :
    ∀ {e : KExpr} (k c : Nat), e.looseBVarsBounded k = true →
      (e.liftLooseBVars s c).looseBVarsBounded (k + s) = true := by
  intro e
  induction e with
  | bvar i =>
    intro k c h; simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h
    simp only [Expr.liftLooseBVars]; split <;> simp only [Expr.looseBVarsBounded, decide_eq_true_eq] <;> omega
  | fvar _ _ _ | sort _ | const _ _ | lit _ => intro _ _ _; rfl
  | app _ _ ihf iha =>
    intro k c h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp [Expr.liftLooseBVars, Expr.looseBVarsBounded, ihf k c h.1, iha k c h.2]
  | lam _ _ _ iht ihb | forallE _ _ _ iht ihb =>
    intro k c h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    have h2 := ihb (k + 1) (c + 1) h.2
    rw [show k + 1 + s = k + s + 1 by omega] at h2
    simp [Expr.liftLooseBVars, Expr.looseBVarsBounded, iht k c h.1, h2]
  | letE _ _ _ _ iht ihv ihb =>
    intro k c h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    have h2 := ihb (k + 1) (c + 1) h.2
    rw [show k + 1 + s = k + s + 1 by omega] at h2
    simp [Expr.liftLooseBVars, Expr.looseBVarsBounded, iht k c h.1.1, ihv k c h.1.2, h2]
  | proj _ _ _ ih => intro k c h; exact ih k c h

private theorem lbb_instantiate1Lift_mrg {v : KExpr} {n : Nat} (hv : v.looseBVarsBounded n = true) :
    ∀ {e : KExpr} (c : Nat), e.looseBVarsBounded (n + c + 1) = true →
      (e.instantiate1Lift v c).looseBVarsBounded (n + c) = true := by
  intro e
  induction e with
  | bvar i =>
    intro c h; simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h
    simp only [Expr.instantiate1Lift]
    by_cases h1 : i = c
    · simp only [h1, ↓reduceIte]; exact lbb_liftLooseBVars_mrg c n 0 hv
    · by_cases h2 : i > c
      · simp only [h1, h2, ↓reduceIte, Expr.looseBVarsBounded, decide_eq_true_eq]; omega
      · simp only [h1, h2, ↓reduceIte, Expr.looseBVarsBounded, decide_eq_true_eq]; omega
  | fvar _ _ _ | sort _ | const _ _ | lit _ => intro _ _; rfl
  | app _ _ ihf iha =>
    intro c h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp [Expr.instantiate1Lift, Expr.looseBVarsBounded, ihf c h.1, iha c h.2]
  | lam _ _ _ iht ihb | forallE _ _ _ iht ihb =>
    intro c h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    have h2 := ihb (c + 1) (by rw [show n + (c + 1) + 1 = n + c + 1 + 1 by omega]; exact h.2)
    rw [show n + (c + 1) = n + c + 1 by omega] at h2
    simp [Expr.instantiate1Lift, Expr.looseBVarsBounded, iht c h.1, h2]
  | letE _ _ _ _ iht ihv ihb =>
    intro c h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    have h2 := ihb (c + 1) (by rw [show n + (c + 1) + 1 = n + c + 1 + 1 by omega]; exact h.2)
    rw [show n + (c + 1) = n + c + 1 by omega] at h2
    simp [Expr.instantiate1Lift, Expr.looseBVarsBounded, iht c h.1.1, ihv c h.1.2, h2]
  | proj _ _ _ ih => intro c h; exact ih c h

private theorem peelMotiveParams_hasFvar_lbb {nP : Nat} {aux : Bool} {sp : List KExpr}
    (hsp : aux = true → ∀ s ∈ sp, s.hasFvar = false ∧ s.looseBVarsBounded nP = true) :
    ∀ (n j : Nat) {e after : KExpr},
      (aux = false → j + n ≤ nP) →
      (aux = true → j + n ≤ sp.length) →
      e.hasFvar = false → e.looseBVarsBounded nP = true →
      peelMotiveParams nP aux sp n j e = some after →
      after.hasFvar = false ∧ after.looseBVarsBounded nP = true
  | 0, _, _, _, _, _, hfv, hlb, h => by cases h; exact ⟨hfv, hlb⟩
  | n + 1, j, .forallE _ b _, after, hjn, hsp_len, hfv, hlb, h => by
    simp only [Expr.hasFvar, Expr.looseBVarsBounded, Bool.or_eq_false_iff, Bool.and_eq_true] at hfv hlb
    simp only [peelMotiveParams, FamilyRecon.isForall] at h
    have hsub_ok : (FamilyRecon.substParamFor j nP aux sp).hasFvar = false ∧
        (FamilyRecon.substParamFor j nP aux sp).looseBVarsBounded nP = true := by
      cases aux with
      | false =>
        have hlt := hjn rfl
        simp only [FamilyRecon.substParamFor, Expr.hasFvar, Expr.looseBVarsBounded, decide_eq_true_eq]
        exact ⟨trivial, by omega⟩
      | true =>
        have hlt := hsp_len rfl
        simp only [FamilyRecon.substParamFor]
        cases hg : sp[j]? with
        | none => exfalso; have := List.getElem?_eq_none_iff.mp hg; omega
        | some s => exact hsp rfl s (List.mem_of_getElem? hg)
    have hfv' : (b.instantiate1Lift (FamilyRecon.substParamFor j nP aux sp) 0).hasFvar = false :=
      hasFvar_instantiate1Lift_mrg hsub_ok.1 0 hfv.2
    have hlb' : (b.instantiate1Lift (FamilyRecon.substParamFor j nP aux sp) 0).looseBVarsBounded nP = true :=
      lbb_instantiate1Lift_mrg hsub_ok.2 0 hlb.2
    exact peelMotiveParams_hasFvar_lbb hsp n (j + 1)
      (fun hf => by have := hjn hf; omega) (fun ht => by have := hsp_len ht; omega) hfv' hlb' h
  | _ + 1, _, .bvar _, _, _, _, _, _, h | _ + 1, _, .fvar _ _, _, _, _, _, _, h
  | _ + 1, _, .sort _, _, _, _, _, _, h | _ + 1, _, .const _ _, _, _, _, _, _, h
  | _ + 1, _, .app _ _, _, _, _, _, _, h | _ + 1, _, .lam _ _ _, _, _, _, _, _, h
  | _ + 1, _, .letE _ _ _ _, _, _, _, _, _, h | _ + 1, _, .lit _, _, _, _, _, _, h
  | _ + 1, _, .proj _ _ _, _, _, _, _, _, h => by simp [peelMotiveParams, FamilyRecon.isForall] at h

private theorem lbb_mono_mrg {a b : Nat} (hle : a ≤ b) :
    ∀ {e : KExpr}, e.looseBVarsBounded a = true → e.looseBVarsBounded b = true := by
  intro e
  induction e generalizing a b with
  | bvar i => intro h; simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h ⊢; omega
  | fvar _ _ _ | sort _ | const _ _ | lit _ => intro _; rfl
  | app _ _ ihf iha =>
    intro h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨ihf hle h.1, iha hle h.2⟩
  | lam _ _ _ iht ihb | forallE _ _ _ iht ihb =>
    intro h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨iht hle h.1, ihb (Nat.add_le_add_right hle 1) h.2⟩
  | letE _ _ _ _ iht ihv ihb =>
    intro h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨⟨iht hle h.1.1, ihv hle h.1.2⟩, ihb (Nat.add_le_add_right hle 1) h.2⟩
  | proj _ _ _ ih => intro h; exact ih hle h

private theorem hasFvar_lbb_mkAppN_mrg {k : Nat} :
    ∀ {f : KExpr} {args : List KExpr},
      f.hasFvar = false → f.looseBVarsBounded k = true →
      (∀ a ∈ args, a.hasFvar = false ∧ a.looseBVarsBounded k = true) →
      (f.mkAppN args).hasFvar = false ∧ (f.mkAppN args).looseBVarsBounded k = true := by
  intro f args
  induction args generalizing f with
  | nil => intro hfv hlb _; exact ⟨hfv, hlb⟩
  | cons a rest ih =>
    intro hfv hlb hargs
    have ha := hargs a (List.mem_cons_self ..)
    exact ih (f := .app f a) (by simp [Expr.hasFvar, hfv, ha.1]) (by simp [Expr.looseBVarsBounded, hlb, ha.2])
      (fun x hx => hargs x (List.mem_cons_of_mem _ hx))

private theorem projStep_mem_getAppArgs {V : ReconView} {s : KKey} {i : Nat} {w y : KExpr}
    (h : FamilyRecon.projStep V s i w = some (some y)) : y ∈ w.getAppArgs := by
  unfold FamilyRecon.projStep at h
  cases hfn : w.getAppFn with
  | const ck cus =>
    rw [hfn] at h; dsimp only at h
    cases ha : V.addr ck with
    | none => rw [ha] at h; cases h
    | some ca =>
      rw [ha] at h; dsimp only at h
      cases hco : V.ctorOf ca with
      | none => rw [hco] at h; cases h
      | some optc =>
        rw [hco] at h
        cases optc with
        | none => cases h
        | some cd =>
          dsimp only at h
          cases hsa : V.addr s with
          | none => rw [hsa] at h; cases h
          | some sa =>
            rw [hsa] at h; dsimp only at h
            cases hi : V.ind sa with
            | none => rw [hi] at h; cases h
            | some opti =>
              rw [hi] at h
              cases opti with
              | none => cases h
              | some sd =>
                dsimp only at h
                split at h
                · cases hm : V.modeled sd.blk with
                  | none => rw [hm] at h; cases h
                  | some b =>
                    rw [hm] at h
                    cases b with
                    | true => cases h
                    | false =>
                      dsimp only at h
                      split at h
                      · injection h with hy; exact List.mem_of_getElem? hy
                      · cases h
                · cases h
  | _ => rw [hfn] at h; cases h

private theorem hnfSpine_hasFvar_lbb_mrg {V : ReconView} {env : Env .anon}
    (hUnf : ∀ k us v, (env.find? k).isSome = true → V.unfold k us = some (some v) →
      v.constsResolve env = true ∧ v.hasFvar = false ∧ v.looseBVarsBounded 0 = true) :
    ∀ {f k : Nat} {e r : KExpr} {args : List KExpr},
      e.constsResolve env = true → e.hasFvar = false → e.looseBVarsBounded k = true →
      (∀ a ∈ args, a.constsResolve env = true ∧ a.hasFvar = false ∧ a.looseBVarsBounded k = true) →
      FamilyRecon.hnfSpine V f e args = some r →
      r.hasFvar = false ∧ r.looseBVarsBounded k = true
  | 0, _, _, _, _, _, _, _, _, h => by simp [FamilyRecon.hnfSpine] at h
  | f + 1, k, .app fn0 arg, r, args, hcr, hfv, hlb, hargs, h => by
    simp only [FamilyRecon.hnfSpine] at h
    simp only [Expr.constsResolve, Expr.hasFvar, Expr.looseBVarsBounded, Bool.or_eq_false_iff, Bool.and_eq_true] at hcr hfv hlb
    exact hnfSpine_hasFvar_lbb_mrg hUnf hcr.1 hfv.1 hlb.1
      (fun a ha => by rcases List.mem_cons.mp ha with rfl | ha'; exact ⟨hcr.2, hfv.2, hlb.2⟩; exact hargs a ha') h
  | f + 1, k, .lam _ body _, r, [], _, hfv, hlb, _, h => by
    simp only [FamilyRecon.hnfSpine, Option.some.injEq] at h; subst h; exact ⟨hfv, hlb⟩
  | f + 1, k, .lam _ body _, r, a :: rest, hcr, hfv, hlb, hargs, h => by
    simp only [FamilyRecon.hnfSpine] at h
    simp only [Expr.constsResolve, Expr.hasFvar, Expr.looseBVarsBounded, Bool.or_eq_false_iff, Bool.and_eq_true] at hcr hfv hlb
    have ha := hargs a (List.mem_cons_self ..)
    exact hnfSpine_hasFvar_lbb_mrg hUnf
      (cr_instantiate1Lift ha.1 0 hcr.2)
      (hasFvar_instantiate1Lift_mrg ha.2.1 0 hfv.2)
      (lbb_instantiate1Lift_mrg ha.2.2 0 hlb.2)
      (fun x hx => hargs x (List.mem_cons_of_mem _ hx)) h
  | f + 1, k, .const c us, r, args, hcr, hfv, hlb, hargs, h => by
    simp only [FamilyRecon.hnfSpine] at h
    cases hu : V.unfold c us with
    | none => rw [hu] at h; cases h
    | some opt =>
      rw [hu] at h
      cases opt with
      | none =>
        injection h with h; subst h
        exact hasFvar_lbb_mkAppN_mrg hfv hlb fun a ha => (hargs a ha).2
      | some v =>
        have hfc : (env.find? c).isSome = true := by simpa [Expr.constsResolve] using hcr
        obtain ⟨hvcr, hvf, hvl⟩ := hUnf c us v hfc hu
        exact hnfSpine_hasFvar_lbb_mrg hUnf hvcr hvf (lbb_mono_mrg (Nat.zero_le k) hvl) hargs h
  | f + 1, k, .proj s i x, r, args, hcr, hfv, hlb, hargs, h => by
    simp only [FamilyRecon.hnfSpine] at h
    simp only [Expr.constsResolve, Expr.hasFvar, Expr.looseBVarsBounded, Bool.and_eq_true] at hcr hfv hlb
    cases hx : FamilyRecon.hnfSpine V f x [] with
    | none => rw [hx] at h; cases h
    | some w =>
      rw [hx] at h; dsimp only at h
      have hwcr : w.constsResolve env = true :=
        hnfSpine_constsResolve (fun c us v hf hu => (hUnf c us v hf hu).1) hcr.2 (fun _ hmem => by cases hmem) hx
      obtain ⟨hwf, hwl⟩ := hnfSpine_hasFvar_lbb_mrg hUnf hcr.2 hfv hlb (fun _ hmem => by cases hmem) hx
      cases hp : FamilyRecon.projStep V s i w with
      | none => rw [hp] at h; cases h
      | some opt =>
        rw [hp] at h
        cases opt with
        | none =>
          injection h with h; subst h
          exact hasFvar_lbb_mkAppN_mrg hwf hwl fun a ha => (hargs a ha).2
        | some y =>
          have hy_mem := projStep_mem_getAppArgs hp
          obtain ⟨hyf, hyl⟩ := hasFvar_lbb_getAppArgs hwf hwl y hy_mem
          exact hnfSpine_hasFvar_lbb_mrg hUnf (cr_getAppArgs hwcr y hy_mem) hyf hyl hargs h
  | f + 1, k, .bvar _, r, args, _, hfv, hlb, hargs, h
  | f + 1, k, .fvar _ _, r, args, _, hfv, hlb, hargs, h
  | f + 1, k, .sort _, r, args, _, hfv, hlb, hargs, h
  | f + 1, k, .forallE _ _ _, r, args, _, hfv, hlb, hargs, h
  | f + 1, k, .letE _ _ _ _, r, args, _, hfv, hlb, hargs, h
  | f + 1, k, .lit _, r, args, _, hfv, hlb, hargs, h => by
    simp only [FamilyRecon.hnfSpine, Option.some.injEq] at h; subst h
    exact hasFvar_lbb_mkAppN_mrg hfv hlb fun a ha => (hargs a ha).2

private theorem fieldsClassify_hasFvar_lbb {V : ReconView} {env : Env .anon} {f : Nat} {flat : List FlatEntry}
    (hUnf : ∀ k us v, (env.find? k).isSome = true → V.unfold k us = some (some v) →
      v.constsResolve env = true ∧ v.hasFvar = false ∧ v.looseBVarsBounded 0 = true) :
    ∀ {d idx nP : Nat} {e pfRet : KExpr} {pfDoms pfNorm : List KExpr} {ri rm : List Nat},
      e.constsResolve env = true → e.hasFvar = false → e.looseBVarsBounded (nP + idx) = true →
      fieldsClassify V f flat d idx e = some (pfDoms, ri, rm, pfRet, pfNorm) →
      (∀ (i : Nat) (dm : KExpr), pfDoms[i]? = some dm → dm.hasFvar = false ∧ dm.looseBVarsBounded (nP + idx + i) = true) ∧
      (pfRet.hasFvar = false ∧ pfRet.looseBVarsBounded (nP + idx + pfDoms.length) = true) ∧
      (∀ (i : Nat) (nd : KExpr), pfNorm[i]? = some nd → nd.hasFvar = false ∧ nd.looseBVarsBounded (nP + idx + i) = true) := by
  have hwt_ok : ∀ {k n : Nat} {e r : KExpr},
      e.constsResolve env = true → e.hasFvar = false → e.looseBVarsBounded k = true →
      whnfTele V f n e = some r → r.hasFvar = false ∧ r.looseBVarsBounded k = true := by
    intro k n
    induction n generalizing k with
    | zero => intro _ _ _ _ _ h; simp [whnfTele] at h
    | succ n' ih =>
      intro e r hcr hfv hlb h
      simp only [whnfTele] at h
      cases hh : FamilyRecon.hnf V f e with
      | none => rw [hh] at h; cases h
      | some w =>
        rw [hh] at h; dsimp only at h
        have hwcr : w.constsResolve env = true :=
          hnfSpine_constsResolve (fun k us v hf hu => (hUnf k us v hf hu).1) hcr (fun _ hx => by cases hx) hh
        obtain ⟨hwf, hwl⟩ := hnfSpine_hasFvar_lbb_mrg hUnf hcr hfv hlb (fun _ hx => by cases hx) hh
        cases hi : FamilyRecon.isForall w with
        | none => rw [hi] at h; injection h with h; subst h; exact ⟨hwf, hwl⟩
        | some p =>
          rw [hi] at h; dsimp only at h
          cases w with
          | forallE d b m =>
            simp only [FamilyRecon.isForall, Option.some.injEq] at hi; subst hi
            simp only [Expr.constsResolve, Expr.hasFvar, Expr.looseBVarsBounded, Bool.or_eq_false_iff, Bool.and_eq_true] at hwcr hwf hwl
            cases hb : whnfTele V f n' b with
            | none => rw [hb] at h; cases h
            | some b' =>
              rw [hb] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
              obtain ⟨hbf, hbl⟩ := ih hwcr.2 hwf.2 hwl.2 hb
              exact ⟨by simp [Expr.hasFvar, hwf.1, hbf], by simp [Expr.looseBVarsBounded, hwl.1, hbl]⟩
          | _ => simp [FamilyRecon.isForall] at hi
  intro d idx nP e
  induction e generalizing d idx with
  | forallE dom body m _ ihb =>
    intro pfRet pfDoms pfNorm ri rm hcr hfv hlb hfc
    simp only [Expr.constsResolve, Expr.hasFvar, Expr.looseBVarsBounded, Bool.or_eq_false_iff, Bool.and_eq_true] at hcr hfv hlb
    simp only [fieldsClassify] at hfc
    cases hw : whnfTele V f f dom with
    | none => rw [hw] at hfc; cases hfc
    | some nd =>
      rw [hw] at hfc; dsimp only at hfc
      cases hr : fieldsClassify V f flat d (idx + 1) body with
      | none => rw [hr] at hfc; cases hfc
      | some res =>
        rcases res with ⟨ds, ri', rm', ret, ns⟩
        rw [hr] at hfc; dsimp only at hfc
        obtain ⟨hnd_fv, hnd_lb⟩ := hwt_ok hcr.1 hfv.1 hlb.1 hw
        have hadd : nP + (idx + 1) = nP + idx + 1 := by omega
        obtain ⟨hds, hret, hns⟩ := ihb hcr.2 hfv.2 (hadd ▸ hlb.2) hr
        have hret' : ret.hasFvar = false ∧ ret.looseBVarsBounded (nP + idx + (ds.length + 1)) = true :=
          ⟨hret.1, by rw [show nP + idx + (ds.length + 1) = nP + (idx + 1) + ds.length by omega]; exact hret.2⟩
        cases hir : isRecField V flat (d + idx) nd with
        | none =>
          rw [hir] at hfc; simp only [Option.some.injEq, Prod.mk.injEq] at hfc
          obtain ⟨rfl, -, -, rfl, rfl⟩ := hfc
          refine ⟨fun i x hx => ?_, hret', fun i x hx => ?_⟩
          · cases i with
            | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hx; subst hx; exact ⟨hfv.1, hlb.1⟩
            | succ i' =>
              simp only [List.getElem?_cons_succ] at hx
              simpa only [show nP + idx + (i' + 1) = nP + (idx + 1) + i' by omega] using hds i' x hx
          · cases i with
            | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hx; subst hx; exact ⟨hnd_fv, hnd_lb⟩
            | succ i' =>
              simp only [List.getElem?_cons_succ] at hx
              simpa only [show nP + idx + (i' + 1) = nP + (idx + 1) + i' by omega] using hns i' x hx
        | some t =>
          rw [hir] at hfc; simp only [Option.some.injEq, Prod.mk.injEq] at hfc
          obtain ⟨rfl, -, -, rfl, rfl⟩ := hfc
          refine ⟨fun i x hx => ?_, hret', fun i x hx => ?_⟩
          · cases i with
            | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hx; subst hx; exact ⟨hfv.1, hlb.1⟩
            | succ i' =>
              simp only [List.getElem?_cons_succ] at hx
              simpa only [show nP + idx + (i' + 1) = nP + (idx + 1) + i' by omega] using hds i' x hx
          · cases i with
            | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hx; subst hx; exact ⟨hnd_fv, hnd_lb⟩
            | succ i' =>
              simp only [List.getElem?_cons_succ] at hx
              simpa only [show nP + idx + (i' + 1) = nP + (idx + 1) + i' by omega] using hns i' x hx
  | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
    intro pfRet pfDoms pfNorm ri rm _ hfv hlb hfc
    simp only [fieldsClassify, Option.some.injEq, Prod.mk.injEq] at hfc
    obtain ⟨rfl, -, -, rfl, rfl⟩ := hfc
    exact ⟨(fun _ _ hx => by cases hx), ⟨hfv, by simpa using hlb⟩, (fun _ _ hx => by cases hx)⟩

private theorem hasFvar_lbb_of_annotates_pair :
    ∀ {a b r : KExpr} {d : Nat}, Annotates a r → Annotates b r →
      b.hasFvar = false → b.looseBVarsBounded d = true →
      a.hasFvar = false ∧ a.looseBVarsBounded d = true := by
  intro a b r d h1
  induction h1 generalizing b d with
  | bvar => intro h2 _ hb; cases h2; exact ⟨rfl, hb⟩
  | fvar _ => intro h2 hf _; cases h2; simp [Expr.hasFvar] at hf
  | sort => intro h2 _ _; cases h2; exact ⟨rfl, rfl⟩
  | const => intro h2 _ _; cases h2; exact ⟨rfl, rfl⟩
  | lit => intro h2 _ _; cases h2; exact ⟨rfl, rfl⟩
  | app _ _ ih1 ih2 =>
    intro h2 hf hb; cases h2 with
    | app h3 h4 =>
      simp only [Expr.hasFvar, Expr.looseBVarsBounded, Bool.or_eq_false_iff, Bool.and_eq_true] at hf hb
      obtain ⟨a1, a2⟩ := ih1 h3 hf.1 hb.1
      obtain ⟨a3, a4⟩ := ih2 h4 hf.2 hb.2
      exact ⟨by simp [Expr.hasFvar, a1, a3], by simp [Expr.looseBVarsBounded, a2, a4]⟩
  | lam _ _ ih1 ih2 =>
    intro h2 hf hb; cases h2 with
    | lam h3 h4 =>
      simp only [Expr.hasFvar, Expr.looseBVarsBounded, Bool.or_eq_false_iff, Bool.and_eq_true] at hf hb
      obtain ⟨a1, a2⟩ := ih1 h3 hf.1 hb.1
      obtain ⟨a3, a4⟩ := ih2 h4 hf.2 hb.2
      exact ⟨by simp [Expr.hasFvar, a1, a3], by simp [Expr.looseBVarsBounded, a2, a4]⟩
  | forallE _ _ ih1 ih2 =>
    intro h2 hf hb; cases h2 with
    | forallE h3 h4 =>
      simp only [Expr.hasFvar, Expr.looseBVarsBounded, Bool.or_eq_false_iff, Bool.and_eq_true] at hf hb
      obtain ⟨a1, a2⟩ := ih1 h3 hf.1 hb.1
      obtain ⟨a3, a4⟩ := ih2 h4 hf.2 hb.2
      exact ⟨by simp [Expr.hasFvar, a1, a3], by simp [Expr.looseBVarsBounded, a2, a4]⟩
  | proj _ ih =>
    intro h2 hf hb; cases h2 with
    | proj h3 => exact ih h3 hf hb
  | letE _ ih =>
    intro h2 hf hb; cases h2 with
    | letE h3 => exact ih h3 hf hb

private theorem pinnedBasis_role_mrg {ci : ConstantInfo .anon} (h : PinnedBasis ci) :
    ∃ r : Ix.Kernel.Role, ci.name = .role r ∧ r ∈ TableInhabit.basisRoleOrder := by
  let allKinds : List Ix.Kernel.BasisKind := [.eqK, .natK, .punitK, .emptyK, .falseK, .quotK]
  have hdec : allKinds.all (fun kind =>
      (kind.declsA : List (ConstantInfo .anon)).all fun c => match c.name with
        | .role r => TableInhabit.basisRoleOrder.contains r
        | _ => false) = true := by decide +kernel
  obtain ⟨kind, hmem⟩ := h
  have hk_all : kind ∈ allKinds := by cases kind <;> decide
  have hok := List.all_eq_true.mp (List.all_eq_true.mp hdec kind hk_all) ci hmem
  cases hn : ci.name with
  | role r => rw [hn] at hok; exact ⟨r, rfl, List.mem_of_elem_eq_true hok⟩
  | id _ | aux _ _ => rw [hn] at hok; cases hok

private theorem unfold_closed_of_prov_mr {t : Ix.Kernel.RoleTable} {E₀ R_use : Ixon.Env}
    {env : Env .anon} (htwf : t.wf = true) (hpin : PreludePinned t)
    (hwf : Ix.Kernel.EnvWF env)
    (hR_agree : ∀ y c₁ c₂, recordOf R_use y = some c₁ → recordOf E₀ y = some c₂ → c₁ = c₂)
    (hR_blob : ∀ y b, E₀.blobs.get? y = some b → R_use.blobs.get? y = some b)
    (hR_bas : ∀ a c', recordOf StoreInhabit.basisStore a = some c' → recordOf R_use a = some c')
    (hprov : ∀ ci ∈ (claimedEnv env).consts,
      (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨
      ∃ a, KeptIn t (recordOf R_use) (fun y => R_use.blobs.get? y) a ci) :
    ∀ k us v, (env.find? k).isSome = true →
      (ReconView.ofStore t E₀).unfold k us = some (some v) →
      v.constsResolve env = true ∧ v.hasFvar = false ∧ v.looseBVarsBounded 0 = true := by
  intro k us v hfk hunf
  refine ⟨unfold_constsResolve_of_prov_mr htwf hpin hwf hR_agree hR_blob hR_bas hprov k us v hfk hunf, ?_⟩
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hfk
  have hname : ci.name = k := Ix.Kernel.Semantics.Env.find?_name hci
  unfold ReconView.ofStore unfoldAt at hunf; dsimp only at hunf
  cases ha : Binding.FamilyFlat.keyAddr t k with
  | none => rw [ha] at hunf; cases hunf
  | some a =>
    rw [ha] at hunf; dsimp only at hunf
    cases hdef : defnAt t E₀ a with
    | none => rw [hdef] at hunf; cases hunf
    | some opt_d =>
      rw [hdef] at hunf
      cases opt_d with
      | none => cases hunf
      | some pd =>
        rcases pd with ⟨n_d, w_d⟩; dsimp only at hunf
        split at hunf
        · injection hunf with h1; injection h1 with hv_eq
          have hnot_aux : isModelAux ci = false := by
            unfold isModelAux; rw [hname]
            cases hk : k with
            | role _ | id _ => rfl
            | aux _ _ => simp [hk, Binding.FamilyFlat.keyAddr] at ha
          have hmem_cl : ci ∈ (claimedEnv env).consts := by
            rw [claimedEnv, List.mem_filter]
            exact ⟨Ix.Kernel.Semantics.Env.find?_mem hci, by simp [hnot_aux]⟩
          have hka : Core.keyOf t a = k := by
            cases hk : k with
            | role r => simp only [hk, Binding.FamilyFlat.keyAddr] at ha; exact Core.keyOf_of_addressOf htwf ha
            | id x =>
              simp only [hk, Binding.FamilyFlat.keyAddr, Option.some.injEq] at ha; subst ha
              rcases hprov ci hmem_cl with ⟨tbl, rfl⟩ | hpb | ⟨a', -, ci₀, hr₀, hst⟩
              · simp [ConstantInfo.name, ConstantInfo.toConstantVal, Ix.Kernel.projTableName] at hname
                rw [hk] at hname; cases hname
              · obtain ⟨r, hr, -⟩ := pinnedBasis_role_mrg hpb; rw [hname, hk] at hr; cases hr
              · have hkn := Typing.readsIn_name hr₀
                rw [hst.name_eq.symm, hname, hk] at hkn
                change Consistency.keyOf t x = .id x
                unfold Consistency.keyOf at hkn ⊢
                cases hr? : t.bound.find? (·.2 == a') with
                | none => rw [hr?] at hkn; cases hkn; rw [hr?]
                | some p => rw [hr?] at hkn; cases hkn
            | aux _ _ => simp [hk, Binding.FamilyFlat.keyAddr] at ha
          have hfinish : ∀ {w w₀ val : KExpr} {blob : _root_.Address → Option ByteArray}
              {src : Ixon.Constant} {self : Nat → Option (Ix.Kernel.Reader.ReadM KKey)}
              {nl : Nat} {root : F} {e_ix : Ixon.Expr},
              loadedAt t blob src self nl root e_ix = some w →
              (exprReader t blob src id self).read e_ix = .ok w₀ →
              Annotates val w₀ →
              val.hasFvar = false → val.looseBVarsBounded 0 = true →
              v = exprInstLevels us w →
              v.hasFvar = false ∧ v.looseBVarsBounded 0 = true := by
            intro w w₀ val blob src self nl root e_ix hld hr hann_val hfv_val hlb_val hv_eq'
            have hann_w : Annotates w w₀ := by
              unfold loadedAt at hld; rw [hr] at hld; exact Typing.canonAnn_annotates hld
            obtain ⟨hwf', hwl'⟩ := hasFvar_lbb_of_annotates_pair hann_w hann_val hfv_val hlb_val
            rw [hv_eq', hasFvar_exprInstLevels, looseBVarsBounded_exprInstLevels]
            exact ⟨hwf', hwl'⟩
          rcases hprov ci hmem_cl with ⟨tbl, rfl⟩ | hpb | ⟨a', -, ci₀, hr₀, hst⟩
          · simp [ConstantInfo.name, ConstantInfo.toConstantVal, Ix.Kernel.projTableName] at hname
            rw [← hname] at ha; cases ha
          · obtain ⟨r, hr_name, hr_ord⟩ := pinnedBasis_role_mrg hpb
            rw [hname] at hr_name; subst hr_name
            obtain ⟨a_b, c_b, _, hkb, hcb_st⟩ := basisRole_in_basisStore_mr htwf hpin hr_ord
            have ha_eq : a = a_b := Core.keyOf_inj htwf (hka.trans hkb.symm)
            subst ha_eq
            have hok := basisStore_no_defn hcb_st
            unfold defnAt at hdef
            cases hca : recordOf E₀ a with
            | none => rw [hca] at hdef; cases hdef
            | some ca =>
              have hceq : ca = c_b := (hR_agree a c_b ca (hR_bas a c_b hcb_st) hca).symm
              subst ca; rw [hca] at hdef; dsimp only at hdef
              cases hinfo : c_b.info with
              | defn d => exact (hok.1 d hinfo).elim
              | dPrj p => exact (hok.2 p hinfo).elim
              | _ => rw [hinfo] at hdef; cases hdef
          · have hkn : ci₀.name = Core.keyOf t a' := Typing.readsIn_name hr₀
            have ha_eq : a = a' := Core.keyOf_inj htwf (hka.trans (hname.symm.trans (hst.name_eq.trans hkn)))
            subst ha_eq
            obtain ⟨ca', hcaR, hbody⟩ := hr₀
            unfold defnAt at hdef
            cases hca : recordOf E₀ a with
            | none => rw [hca] at hdef; cases hdef
            | some ca =>
              have hceq : ca' = ca := hR_agree a ca' ca hcaR hca; subst ca'
              rw [hca] at hdef; dsimp only at hdef
              cases hinfo : ca.info with
              | defn d =>
                rw [hinfo] at hdef hbody; dsimp only [ReadsRecord] at hdef hbody
                obtain ⟨-, ty₀, val₀, -, hvalR, hshape⟩ := hbody
                cases hdk : d.kind with
                | defn =>
                  rw [hdk] at hdef hshape; dsimp only [DefnShape] at hdef hshape
                  obtain ⟨hint₀, rfl⟩ := hshape
                  cases hld : loadedAt t (fun x => E₀.blobs.get? x) ca (soloSelf t a) d.lvls.toNat 1 d.value with
                  | none => rw [hld] at hdef; cases hdef
                  | some w =>
                    rw [hld] at hdef; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hdef
                    obtain ⟨-, rfl⟩ := hdef
                    cases ci with
                    | defnInfo cv val hint =>
                      have hcw := hwf _ (Ix.Kernel.Semantics.Env.find?_mem hci)
                      have hld_r := hld; unfold loadedAt at hld_r
                      cases hrE : (exprReader t (fun x => E₀.blobs.get? x) ca id (soloSelf t a)).read d.value with
                      | error _ => rw [hrE] at hld_r; cases hld_r
                      | ok w₀ =>
                        have hrR := ReaderReads.exprReader_mono hR_blob hrE
                        have hw₀ : w₀ = val₀ := Except.ok.inj (hrR.symm.trans hvalR); subst hw₀
                        have hvd := hcw.2.2.2.2.1 cv val hint rfl
                        exact hfinish hld hrE hst.2.1 hvd.1 hvd.2.2.2 hv_eq.symm
                    | _ => cases hst.2
                | thm | opaq => rw [hdk] at hdef; cases hdef
              | dPrj p =>
                rw [hinfo] at hdef hbody; dsimp only [ReadsRecord] at hdef hbody
                cases hcb : recordOf E₀ p.block with
                | none => rw [hcb] at hdef; cases hdef
                | some cb =>
                  rw [hcb] at hdef; dsimp only at hdef
                  obtain ⟨cb', ms', d', ⟨hcbR, hms', hd', -, -, -⟩, ty₀, val₀, -, hvalR, hshape⟩ := hbody
                  have hcb_eq : cb' = cb := hR_agree p.block cb' cb hcbR hcb; subst cb'
                  rw [hms'] at hdef; dsimp only at hdef
                  cases hd_get : ms'[p.idx.toNat]? with
                  | none => rw [hd_get] at hd'; cases hd'
                  | some m =>
                    rw [hd_get] at hdef hd'
                    cases m with
                    | defn d =>
                      injection Option.some.inj hd' with hd_eq; subst hd_eq
                      dsimp only at hdef
                      cases hdk : d.kind with
                      | defn =>
                        rw [hdk] at hdef hshape; dsimp only [DefnShape] at hdef hshape
                        obtain ⟨hint₀, rfl⟩ := hshape
                        cases hld : loadedAt t (fun x => E₀.blobs.get? x) cb (blockSelf t p.block ms')
                            d.lvls.toNat (mutsRoot ms' p.idx.toNat + 1) d.value with
                        | none => rw [hld] at hdef; cases hdef
                        | some w =>
                          rw [hld] at hdef; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hdef
                          obtain ⟨-, rfl⟩ := hdef
                          cases ci with
                          | defnInfo cv val hint =>
                            have hcw := hwf _ (Ix.Kernel.Semantics.Env.find?_mem hci)
                            have hld_r := hld; unfold loadedAt at hld_r
                            cases hrE : (exprReader t (fun x => E₀.blobs.get? x) cb id (blockSelf t p.block ms')).read d.value with
                            | error _ => rw [hrE] at hld_r; cases hld_r
                            | ok w₀ =>
                              have hrR := ReaderReads.exprReader_mono hR_blob hrE
                              have hw₀ : w₀ = val₀ := Except.ok.inj (hrR.symm.trans hvalR); subst hw₀
                              have hvd := hcw.2.2.2.2.1 cv val hint rfl
                              exact hfinish hld hrE hst.2.1 hvd.1 hvd.2.2.2 hv_eq.symm
                          | _ => cases hst.2
                      | thm | opaq => rw [hdk] at hdef; cases hdef
                    | _ => cases hd'
              | _ => rw [hinfo] at hdef; cases hdef
        · cases hunf

/-- Per-constructor classification and telescope data at `V := ReconView.ofStore t Ec` and fuel `B.f`. -/
private structure CtorClassifyData (t : Ix.Kernel.RoleTable) (E₀ Ec : Ixon.Env) (env : Env .anon)
    (flat : List FlatEntry) (f np bnl off : Nat)
    (ek : FlatEntry) (paddr : _root_.Address) (pInfo : IndData) (j : Nat)
    (cvC : ConstantVal .anon) (cty : KExpr) (nPc nFj : Nat) : Type where
  raw : KExpr
  after : KExpr
  pfDoms : List KExpr
  ri : List Nat
  rm : List Nat
  pfRet : KExpr
  pfNorm : List KExpr
  hpeel_raw : peelForalls nPc (exprInstLevels ek.levels cty) = some raw
  hpeel_m : peelMotiveParams np ek.aux ek.params nPc 0 (exprInstLevels ek.levels cty) = some after
  hfc : fieldsClassify (ReconView.ofStore t Ec) f flat 0 0 after = some (pfDoms, ri, rm, pfRet, pfNorm)
  hpfd_len_raw : pfDoms.length = (peelAll raw).1.length
  hpfd_len_nF : pfDoms.length = nFj
  hpfNorm_len : pfNorm.length = nFj
  hpfDoms_ok : ∀ (i : Nat) (d : KExpr), pfDoms[i]? = some d →
    d.hasFvar = false ∧ d.looseBVarsBounded (np + i) = true ∧
    d.constsResolve env = true ∧ d.allLevelParamsDefined ((List.range bnl).map (off + ·)) = true
  hpfRet_ok : pfRet.hasFvar = false ∧ pfRet.looseBVarsBounded (np + nFj) = true ∧
    pfRet.constsResolve env = true ∧ pfRet.allLevelParamsDefined ((List.range bnl).map (off + ·)) = true
  hpfNorm_ok : ∀ (i : Nat) (nd : KExpr), pfNorm[i]? = some nd →
    nd.hasFvar = false ∧ nd.looseBVarsBounded (np + i) = true ∧
    nd.constsResolve env = true ∧ nd.allLevelParamsDefined ((List.range bnl).map (off + ·)) = true
  hctor_teleOk : Expr.ctorTeleOk cvC.type (nPc + nFj) = true
  hctor_piRes : ∃ tus, cvC.type.piResult.getAppFn = .const (Core.keyOf t paddr) tus
  hcvC_strip : ∃ bs res,
    (cvC.type.instantiateLevelParams cvC.levelParams (ek.levels.map (invPosLevel (recLevelParams bnl off)))).stripPis
      (nPc + nFj) = some (bs, res) ∧
    res.getAppFn = .const (Core.keyOf t paddr) (ek.levels.map (invPosLevel (recLevelParams bnl off)))

/-- Per-entry alignment metadata extracted from `B` and `C` across all `c < rs.size`. -/
private structure FlatEntryMeta (t : Ix.Kernel.RoleTable) (E₀ Ec : Ixon.Env) (env : Env .anon)
    (ib : _root_.Address) (msB : Array Ixon.MutConst) (flat : List FlatEntry) (f np bnl off : Nat)
    (ek : FlatEntry) (eF : FlatEntry) (paddr : _root_.Address) (pInfo : IndData)
    (cvM : ConstantVal .anon) (capsM : IndCaps .anon) (c : Nat) : Prop where
  heF_at : shiftFlatEntry off eF = ek
  heF_lvls_lpd : ∀ l ∈ eF.levels, l.allParamsDefined (List.range bnl) = true
  hek_lvls_inv : ek.levels.map (invPosLevel (recLevelParams bnl off)) = eF.levels
  heF_params_ok : eF.aux = true →
    eF.params.length = pInfo.np ∧
    ∀ s ∈ eF.params,
      s.hasFvar = false ∧ s.looseBVarsBounded np = true ∧
      s.allLevelParamsDefined (List.range bnl) = true ∧
      (shiftExpr off s).constsResolve env = true ∧
      (shiftExpr off s).allLevelParamsDefined ((List.range bnl).map (off + ·)) = true
  hformer_strip : ∃ bs s,
    (cvM.type.instantiateLevelParams cvM.levelParams eF.levels).stripPis (pInfo.np + pInfo.ni) = some (bs, .sort s)
  hcaps_nparams : capsM.nparams = pInfo.np
  hcaps_ctors_len : capsM.ctors.length = pInfo.nctors
  hcaps_ctors_at : ∀ j < pInfo.nctors, capsM.ctors.getD j default = Core.keyOf t (Core.cprjAddr pInfo.blk pInfo.idx j)

/-- Output bundle of the parameterized two-`ClassGen` builder (`build_classGens`). -/
private structure BuiltClassGens (calls : List (Call F)) (t : Ix.Kernel.RoleTable)
    (E₀ R_use Ec : Ixon.Env) (env : Env .anon)
    (rb : _root_.Address) (crb : Ixon.Constant) (rs : Array Ixon.MutConst) (lim : Option Nat)
    (B : ModeledRecsObsBundle calls t E₀ R_use Ec env rb crb rs lim)
    (C : ModeledRecsCertBundle calls t E₀ R_use Ec env rb crb rs lim B)
    (hclsD : ∀ (c : Nat) (rc : Ixon.Recursor) (hrc : rs[c]? = some (.recr rc))
      (j : Nat) (ru : Ixon.RecursorRule) (hru : rc.rules[j]? = some ru),
      let T := B.entries c rc hrc
      let R := T.hrule_typed j ru hru
      CtorClassifyData t E₀ Ec env B.obs.flat B.f B.obs.np B.obs.bnl B.obs.off
        T.e.ek T.e.paddr T.e.pInfo j R.cvC R.cty R.nPc R.nFj)
    (effNormFn : ∀ (c : Nat) (rc : Ixon.Recursor) (hrc : rs[c]? = some (.recr rc))
      (j : Nat) (ru : Ixon.RecursorRule) (hru : rc.rules[j]? = some ru), List KExpr) : Type where
  g_recon : ClassGen .anon
  g_env : ClassGen .anon
  hAlign : FlatClassGenAligned (ReconView.ofStore t Ec) B.f B.obs.flat B.obs.fop B.obs.off B.obs.np
    (recLevelParams B.obs.bnl B.obs.off) g_recon
  hLvEq : ClassGenLvEq g_recon g_env
  hpre_lvEq : List.Forall₂ (fun a b => ExprLvEq a.1 b.1 ∧ a.2 = b.2) g_recon.pre g_env.pre
  hg_recon_pre : g_recon.prefixBinders = some g_recon.pre
  hg_env_pre : g_env.prefixBinders = some g_env.pre
  hg_env_nP : g_env.nP = B.obs.np
  hg_env_elim : g_env.elim = invPosLevel (recLevelParams B.obs.bnl B.obs.off) (elimLevel B.obs.off)
  hg_env_params : g_env.params = C.cert.fvsP
  hg_env_pre_len : g_env.pre.length = B.obs.np + rs.size + B.obs.tot
  hg_env_pre_bm : ∀ bm ∈ g_env.pre, bm.2 = g_env.bm
  hg_env_slots : g_env.slots = buildFlatSlots g_recon.cls g_env.ctors
  hg_env_cls_len : g_env.cls.length = rs.size
  hg_env_formerTys_len : g_env.formerTys.length = rs.size
  hg_env_ctors_len : g_env.ctors.length = rs.size
  hg_recon_ctors_sum : (g_recon.ctors.map List.length).sum = B.obs.tot
  hg_env_ctors_sum : (g_env.ctors.map List.length).sum = B.obs.tot
  hg_recon_take_sum : ∀ (c : Nat) (rc : Ixon.Recursor) (hrc : rs[c]? = some (.recr rc)),
    ((g_recon.ctors.take c).map List.length).sum = (B.entries c rc hrc).e.selfOff
  hrecon_params_flm : ∀ p ∈ g_recon.params, FvarLeavesMatch g_recon.params p
  henv_params_flm : ∀ p ∈ g_env.params, FvarLeavesMatch g_env.params p
  hcls_env_at : ∀ (c : Nat) (rc : Ixon.Recursor) (hrc : rs[c]? = some (.recr rc)),
    let hc : c < rs.size := (Array.getElem?_eq_some_iff.mp hrc).1
    let T := B.entries c rc hrc
    let eF := C.cert.derivedF[c]'(by have := B.obs.flat_len; rw [C.hflat_eq, List.length_map] at this; exact this ▸ hc)
    ∃ ci_env,
      g_env.cls[c]? = some ci_env ∧
      ci_env.ind = Core.keyOf t T.e.paddr ∧
      ci_env.lvls = eF.levels ∧
      ci_env.nPc = T.e.pInfo.np ∧
      ci_env.nIdx = T.e.pInfo.ni ∧
      ci_env.member = (if c < B.msB.size then some c else none) ∧
      ci_env.ds = (if eF.aux then eF.params.map (substBVars C.cert.fvsP 0) else C.cert.fvsP) ∧
      ci_env.ctors.length = rc.rules.size ∧
      (∀ (j : Nat) (ru : Ixon.RecursorRule) (hru : rc.rules[j]? = some ru),
        let R := T.hrule_typed j ru hru
        ci_env.ctors[j]? = some (R.cvC, R.nFj)) ∧
      g_env.formerTys[c]? = some (T.cvM.type.instantiateLevelParams T.cvM.levelParams eF.levels)
  hcls_env_pfvs_nfs : ∀ ci ∈ g_env.cls, ci.pfvs = C.cert.fvsP ∧ ci.nfs = []
  hctors_env_at : ∀ (c : Nat) (rc : Ixon.Recursor) (hrc : rs[c]? = some (.recr rc)),
    let hc : c < rs.size := (Array.getElem?_eq_some_iff.mp hrc).1
    let T := B.entries c rc hrc
    let eF := C.cert.derivedF[c]'(by have := B.obs.flat_len; rw [C.hflat_eq, List.length_map] at this; exact this ▸ hc)
    ∃ xs_env,
      g_env.ctors[c]? = some xs_env ∧
      xs_env.length = rc.rules.size ∧
      ∀ (j : Nat) (ru : Ixon.RecursorRule) (hru : rc.rules[j]? = some ru),
        let R := T.hrule_typed j ru hru
        let D := hclsD c rc hrc j ru hru
        let en := effNormFn c rc hrc j ru hru
        let lpsR := recLevelParams B.obs.bnl B.obs.off
        ∃ x_env,
          xs_env[j]? = some x_env ∧
          x_env.cv = R.cvC ∧
          x_env.nF = R.nFj ∧
          x_env.kinds = kindsOfFields (ReconView.ofStore t Ec) B.obs.flat 0 D.pfNorm ∧
          instPisWith (if eF.aux then eF.params.map (substBVars C.cert.fvsP 0) else C.cert.fvsP)
            (R.cvC.type.instantiateLevelParams R.cvC.levelParams eF.levels) = some x_env.tyD ∧
          x_env.tyN = wrapForalls (substBVars C.cert.fvsP R.nFj (invPosOf lpsR D.pfRet))
            (en.zipIdx.map fun p => substBVars C.cert.fvsP p.2 (invPosOf lpsR p.1)) g_env.elim
  hg_env_tyD_cr : ∀ c < rs.size, ∀ xs x, g_env.ctors[c]? = some xs → x ∈ xs → x.tyD.constsResolve env = true
  hg_env_lpd :
    (∀ p ∈ g_env.params, p.allLevelParamsDefined (recLevelParams B.obs.bnl B.obs.off) = true) ∧
    (∀ c < g_env.cls.length,
      (g_env.formerTys.getD c default).allLevelParamsDefined (recLevelParams B.obs.bnl B.obs.off) = true ∧
      (∀ l ∈ (g_env.cls.getD c default).lvls, l.allParamsDefined (recLevelParams B.obs.bnl B.obs.off) = true) ∧
      (∀ d ∈ (g_env.cls.getD c default).ds, d.allLevelParamsDefined (recLevelParams B.obs.bnl B.obs.off) = true)) ∧
    (∀ c < g_env.cls.length, ∀ x ∈ g_env.ctors.getD c [],
      x.tyD.allLevelParamsDefined (recLevelParams B.obs.bnl B.obs.off) = true ∧
      x.tyN.allLevelParamsDefined (recLevelParams B.obs.bnl B.obs.off) = true)

/-- For any stored inductive (basis or non-basis) at an `iPrj` record, whenever its
level-and-parameter instantiated type strips `k` syntactic `Π`-binders to a sort, the stored
former is itself a syntactic `(ind.params + ind.indices)`-`Π` telescope ending in a sort and
`k = ind.indices`. -/
private def basisIndFormerSortCheck : Bool :=
  let t := RoleVal.committedDefaultRoleTable
  let basisRowAt (a : _root_.Address) : Option Ixon.Constant :=
    (StoreInhabit.basisRows.find? fun p => p.1 == a).map Prod.snd
  TableInhabit.basisEnv.consts.all fun ci =>
    match ci with
    | .indInfo cv _ =>
      match cv.name with
      | .role r =>
        match t.addressOf? r with
        | some a =>
          match basisRowAt a with
          | some cm =>
            match cm.info with
            | .iPrj ip =>
              match basisRowAt ip.block with
              | some cb =>
                match cb.info with
                | .muts ms =>
                  match ms[ip.idx.toNat]? with
                  | some (.indc ind) =>
                    match cv.type.stripPis (ind.params.toNat + ind.indices.toNat) with
                    | some (_, .sort _) => true
                    | _ => false
                  | _ => false
                | _ => false
              | none => false
            | _ => true
          | none => false
        | none => false
      | _ => false
    | _ => true

private theorem basisInd_former_sort_check : basisIndFormerSortCheck = true := by
  decide +kernel

private theorem basisRoleOrder_sub_prelude_mrg :
    TableInhabit.basisRoleOrder.all (fun r => preludeRoles.contains r) = true := by
  decide +kernel

private theorem basisRows_iprj_idx0_mrg :
    StoreInhabit.basisRows.all (fun p => match p.2.info with
      | .iPrj ip => ip.idx.toNat == 0 | _ => true) = true := by
  decide +kernel

private theorem basisRows_iprj_blk_in_mrg :
    StoreInhabit.basisRows.all (fun p => match p.2.info with
      | .iPrj ip => StoreInhabit.basisRows.any (fun q => q.1 == ip.block) | _ => true) = true := by
  decide +kernel

private theorem basisRows_muts_sz1_mrg :
    StoreInhabit.basisRows.all (fun p => match p.2.info with
      | .muts ms => ms.size == 1 | _ => true) = true := by
  decide +kernel

private theorem basisEnv_ind_all_pos_mrg :
    (TableInhabit.basisEnv.consts.all fun ci =>
      match ci with
      | .indInfo cv caps => cv.name == Ix.Kernel.quotName || decide (caps.all.length > 0)
      | _ => true) = true := by
  decide +kernel

private theorem basisEnv_ind_all_sing_mrg :
    (TableInhabit.basisEnv.consts.all fun ci =>
      match ci with
      | .indInfo cv caps => cv.name == Ix.Kernel.quotName || caps.all == [cv.name]
      | _ => true) = true := by
  decide +kernel

private theorem stripPis_instLP_sort_mrg (lps : List LevelParam) (us : List Level) :
    ∀ {n : Nat} {e : KExpr} {bs : List (KExpr × BinderMeta)} {s : Level},
      e.stripPis n = some (bs, .sort s) →
      ∃ bs', (e.instantiateLevelParams lps us).stripPis n = some (bs', .sort (Level.subst lps us s))
  | 0, e, _, _, h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    cases h.2; exact ⟨[], rfl⟩
  | n + 1, .forallE t b m, _, _, h => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs₁, r₁⟩, hb, heq⟩ := h
    cases heq
    obtain ⟨bs', hb'⟩ := stripPis_instLP_sort_mrg lps us hb
    exact ⟨(t.instantiateLevelParams lps us, { m with pw := Level.substPW lps us m.pw }) :: bs',
      by simp [Expr.instantiateLevelParams, Expr.stripPis, hb']⟩
  | _ + 1, .bvar _, _, _, h | _ + 1, .fvar _ _, _, _, h | _ + 1, .sort _, _, _, h
  | _ + 1, .const _ _, _, _, h | _ + 1, .app _ _, _, _, h | _ + 1, .lam _ _ _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, h | _ + 1, .lit _, _, _, h | _ + 1, .proj _ _ _, _, _, h => by
    simp [Expr.stripPis] at h

private theorem stripPis_instantiate1_sort_mrg (a : KExpr) :
    ∀ {n : Nat} {e : KExpr} (c : Nat) {bs : List (KExpr × BinderMeta)} {s : Level},
      e.stripPis n = some (bs, .sort s) →
      ∃ bs', (e.instantiate1 a c).stripPis n = some (bs', .sort s)
  | 0, e, _, _, _, h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    cases h.2; exact ⟨[], rfl⟩
  | n + 1, .forallE t b m, c, _, _, h => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs₁, r₁⟩, hb, heq⟩ := h
    cases heq
    obtain ⟨bs', hb'⟩ := stripPis_instantiate1_sort_mrg a (c + 1) hb
    exact ⟨(t.instantiate1 a c, m) :: bs', by simp [Expr.instantiate1, Expr.stripPis, hb']⟩
  | _ + 1, .bvar _, _, _, _, h | _ + 1, .fvar _ _, _, _, _, h | _ + 1, .sort _, _, _, _, h
  | _ + 1, .const _ _, _, _, _, h | _ + 1, .app _ _, _, _, _, h | _ + 1, .lam _ _ _, _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, _, h | _ + 1, .lit _, _, _, _, h | _ + 1, .proj _ _ _, _, _, _, h => by
    simp [Expr.stripPis] at h

private theorem stripPis_uInstPisWith_sort_mrg :
    ∀ {args : List KExpr} {k : Nat} {e inst : KExpr} {bs : List (KExpr × BinderMeta)} {s : Level},
      e.stripPis (args.length + k) = some (bs, .sort s) →
      uInstPisWith args e = some inst →
      ∃ ibs', inst.stripPis k = some (ibs', .sort s)
  | [], _, _, _, bs, _, hst, hu => by cases hu; exact ⟨bs, by simpa using hst⟩
  | a :: rest, k, .forallE _ b _, _, _, _, hst, hu => by
    simp only [List.length_cons, Nat.succ_add, Expr.stripPis, Option.map_eq_some_iff] at hst
    obtain ⟨⟨_, _⟩, hb, heq⟩ := hst; cases heq
    obtain ⟨bs', hb'⟩ := stripPis_instantiate1_sort_mrg a 0 hb
    exact stripPis_uInstPisWith_sort_mrg hb' hu
  | _ :: _, _, .bvar _, _, _, _, _, hu | _ :: _, _, .fvar _ _, _, _, _, _, hu
  | _ :: _, _, .sort _, _, _, _, _, hu | _ :: _, _, .const _ _, _, _, _, _, hu
  | _ :: _, _, .app _ _, _, _, _, _, hu | _ :: _, _, .lam _ _ _, _, _, _, _, hu
  | _ :: _, _, .letE _ _ _ _, _, _, _, _, hu | _ :: _, _, .lit _, _, _, _, _, hu
  | _ :: _, _, .proj _ _ _, _, _, _, _, hu => by simp [uInstPisWith] at hu

private theorem stripPis_of_invPosOf_sort_mrg (lpsR : List LevelParam) :
    ∀ {n : Nat} {e : KExpr} {bs : List (KExpr × BinderMeta)} {s : Level},
      (invPosOf lpsR e).stripPis n = some (bs, .sort s) →
      ∃ bs₀ s₀, e.stripPis n = some (bs₀, .sort s₀)
  | 0, e, _, _, h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    cases e with
    | sort s₀ => exact ⟨[], s₀, rfl⟩
    | _ => simp [invPosOf, Expr.instantiateLevelParams] at h
  | n + 1, e, _, _, h => by
    cases e with
    | forallE t b m =>
      simp only [invPosOf, Expr.instantiateLevelParams, Expr.stripPis, Option.map_eq_some_iff] at h
      obtain ⟨⟨bs₁, r₁⟩, hb, heq⟩ := h
      cases heq
      obtain ⟨bs₀, s₀, hb₀⟩ := stripPis_of_invPosOf_sort_mrg lpsR hb
      exact ⟨(t, m) :: bs₀, s₀, by simp [Expr.stripPis, hb₀]⟩
    | _ => simp [invPosOf, Expr.instantiateLevelParams, Expr.stripPis] at h

private theorem basisEnv_find_mem {k : KKey} {ci : ConstantInfo .anon}
    (hf : TableInhabit.basisEnv.find? k = some ci) : ci ∈ TableInhabit.basisEnv.consts ∧ ci.name = k :=
  ⟨Ix.Kernel.Semantics.Env.find?_mem hf, Core.WhnfAux.name_of_find hf⟩

private theorem stored_ind_former_sort {t : Ix.Kernel.RoleTable} {Ec : Ixon.Env} {env : Env .anon}
    (htwf : t.wf = true) (hpin : PreludePinned t)
    (hdec : Ingress.EnvDecoded Ec)
    (hEc_bas : ∀ y c, recordOf StoreInhabit.basisStore y = some c → recordOf Ec y = some c)
    (hnd : (env.consts.map ConstantInfo.name).Nodup)
    (hpins : ∀ k : Ix.Kernel.BasisKind, ∀ ci ∈ k.declsA, ci ∈ env.consts)
    (hInd : IndBlockFacts t Ec env)
    {a : _root_.Address} {cm : Ixon.Constant} {ip : Ixon.InductiveProj}
    {cb : Ixon.Constant} {ms : Array Ixon.MutConst} {ind : Ixon.Inductive}
    {cv : ConstantVal .anon} {caps : IndCaps .anon}
    (hfind : env.find? (Core.keyOf t a) = some (.indInfo cv caps))
    (hcm : recordOf Ec a = some cm) (hinfo : cm.info = .iPrj ip)
    (hcb : recordOf Ec ip.block = some cb) (hms : cb.info = .muts ms)
    (hind : ms[ip.idx.toNat]? = some (.indc ind)) :
    ∀ us pArgs instTy k ibs sM,
      uInstPisWith pArgs (cv.type.instantiateLevelParams cv.levelParams us) = some instTy →
      instTy.stripPis k = some (ibs, .sort sM) →
      pArgs.length = ind.params.toNat →
      (∃ bs₀ s₀, cv.type.stripPis (ind.params.toNat + ind.indices.toNat) = some (bs₀, .sort s₀)) ∧
      k = ind.indices.toNat := by
  cases hres : Ix.Kernel.reservedBasisNames.contains (Core.keyOf t a) with
  | false =>
    have hcmAt : Ix.Cert.recordAt Ec a = some cm :=
      (Typing.recordOf_eq_recordAt_of_decoded hdec a).symm.trans hcm
    have hcbAt : Ix.Cert.recordAt Ec ip.block = some cb :=
      (Typing.recordOf_eq_recordAt_of_decoded hdec ip.block).symm.trans hcb
    exact hInd.ind_former_sort hfind hres hcmAt hinfo hcbAt hms hind
  | true =>
    have hmem_res : Core.keyOf t a ∈ Ix.Kernel.reservedBasisNames := List.mem_of_elem_eq_true hres
    have hrole_b := List.all_eq_true.mp reservedBasisNames_role_mrg _ hmem_res
    obtain ⟨r, hr_ord, hkey_r⟩ : ∃ r ∈ TableInhabit.basisRoleOrder, Core.keyOf t a = .role r := by
      cases hk : Core.keyOf t a with
      | role r => rw [hk] at hrole_b; exact ⟨r, List.mem_of_elem_eq_true hrole_b, rfl⟩
      | id _ => rw [hk] at hrole_b; cases hrole_b
      | aux _ _ => rw [hk] at hrole_b; cases hrole_b
    obtain ⟨a_b, c_b, had_t, hkb, hcb_st⟩ := basisRole_in_basisStore_mr htwf hpin hr_ord
    have ha_eq : a = a_b := Core.keyOf_inj htwf (hkey_r.trans hkb.symm)
    subst ha_eq
    have hcm_eq : cm = c_b := Option.some.inj (hcm.symm.trans (hEc_bas a c_b hcb_st))
    subst hcm_eq
    have hfind_b : TableInhabit.basisEnv.find? (.role r) = some (.indInfo cv caps) := by
      obtain ⟨ci_b, hf_b, ⟨kind, hmem_k⟩⟩ := StoreInhabit.basisEnv_find hr_ord
      have hname_b : ci_b.name = .role r := Core.WhnfAux.name_of_find hf_b
      have hf_e : env.find? (.role r) = some ci_b := by
        rw [← hname_b]; exact Ix.Cert.AcceptedKeys.find?_name_of_nodup hnd ci_b (hpins kind ci_b hmem_k)
      rw [hkey_r] at hfind
      have hci_eq : ci_b = .indInfo cv caps := Option.some.inj (hf_e.symm.trans hfind)
      rwa [← hci_eq]
    obtain ⟨hmem_b, hname_b⟩ := basisEnv_find_mem hfind_b
    have hchk := List.all_eq_true.mp basisInd_former_sort_check (.indInfo cv caps) hmem_b
    have hcv_name : cv.name = .role r := hname_b
    obtain ⟨b₀, t₀, hdef, hadm, hpre⟩ := hpin
    have ht₀ : t₀ = RoleVal.committedDefaultRoleTable :=
      RoleVal.admitBinding_committedDefault hdef hadm
    have hpre_r : r ∈ preludeRoles :=
      List.mem_of_elem_eq_true (List.all_eq_true.mp basisRoleOrder_sub_prelude_mrg r hr_ord)
    have had₀ : RoleVal.committedDefaultRoleTable.addressOf? r = some a :=
      (by rw [← ht₀, ← hpre r hpre_r]; exact had_t)
    have hrow_a : (StoreInhabit.basisRows.find? fun p => p.1 == a).map Prod.snd = some cm := by
      have hmem_a := StoreInhabit.store_record_inv hcb_st
      cases hfa : StoreInhabit.basisRows.find? (fun p => p.1 == a) with
      | none =>
        have := List.find?_eq_none.mp hfa (a, cm) hmem_a
        simp at this
      | some q =>
        rcases q with ⟨qa, qc⟩
        have hq_mem := List.mem_of_find?_eq_some hfa
        have hq_key : qa = a := eq_of_beq (by simpa using List.find?_some hfa)
        subst hq_key
        have hq_rec := StoreInhabit.store_record_of_mem hq_mem
        have hq_eq : qc = cm := Option.some.inj (hq_rec.symm.trans hcb_st)
        simp [hq_eq]
    dsimp only at hchk
    rw [hcv_name] at hchk; dsimp only at hchk
    rw [had₀] at hchk; dsimp only at hchk
    rw [hrow_a] at hchk; dsimp only at hchk
    rw [hinfo] at hchk; dsimp only at hchk
    cases hrow_b : (StoreInhabit.basisRows.find? fun p => p.1 == ip.block).map Prod.snd with
    | none => rw [hrow_b] at hchk; cases hchk
    | some cb_b =>
      rw [hrow_b] at hchk; dsimp only at hchk
      have hcb_st_b : recordOf StoreInhabit.basisStore ip.block = some cb_b := by
        obtain ⟨⟨qb, qc⟩, hqf, hq2⟩ := Option.map_eq_some_iff.mp hrow_b
        have hq_key : qb = ip.block := eq_of_beq (by simpa using List.find?_some hqf)
        dsimp only at hq2; subst hq_key; subst hq2
        exact StoreInhabit.store_record_of_mem (List.mem_of_find?_eq_some hqf)
      have hcb_eq : cb_b = cb := Option.some.inj ((hEc_bas ip.block cb_b hcb_st_b).symm.trans hcb)
      subst hcb_eq
      rw [hms] at hchk; dsimp only at hchk
      rw [hind] at hchk; dsimp only at hchk
      cases hst : cv.type.stripPis (ind.params.toNat + ind.indices.toNat) with
      | none => rw [hst] at hchk; cases hchk
      | some p =>
        rcases p with ⟨bs₀, res₀⟩
        cases res₀ with
        | sort s₀ =>
          intro us pArgs instTy k ibs sM hu hstK hlen
          obtain ⟨bs1, hst1⟩ := stripPis_instLP_sort_mrg cv.levelParams us (hlen ▸ hst)
          obtain ⟨ibs', hst2⟩ := stripPis_uInstPisWith_sort_mrg hst1 hu
          exact ⟨⟨bs₀, s₀, rfl⟩, stripPis_sort_unique hstK hst2⟩
        | _ => rw [hst] at hchk; cases hchk

private theorem peelForalls_of_stripPis_mrg :
    ∀ {n : Nat} {e r : KExpr} {bs : List (KExpr × BinderMeta)},
      e.stripPis n = some (bs, r) → FamilyFlat.peelForalls n e = some r
  | 0, _, _, _, h => by simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h; rw [h.2]; rfl
  | n + 1, .forallE _ b _, _, _, h => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', r'⟩, h1, hp⟩ := h; injection hp with _ hr; subst hr
    simpa only [FamilyFlat.peelForalls] using peelForalls_of_stripPis_mrg h1
  | n + 1, .bvar _, _, _, h | n + 1, .fvar _ _, _, _, h | n + 1, .sort _, _, _, h
  | n + 1, .const _ _, _, _, h | n + 1, .app _ _, _, _, h | n + 1, .lam _ _ _, _, _, h
  | n + 1, .letE _ _ _ _, _, _, h | n + 1, .lit _, _, _, h | n + 1, .proj _ _ _, _, _, h => by
    simp [Expr.stripPis] at h

private theorem constsResolve_getAppArgs_mrg {env : Env .anon} :
    ∀ {e : KExpr}, e.constsResolve env = true → ∀ a ∈ e.getAppArgs, a.constsResolve env = true
  | .app f x, h, a, ha => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at ha
    rcases ha with hf | rfl
    · exact constsResolve_getAppArgs_mrg h.1 a hf
    · exact h.2
  | .bvar _, _, _, ha | .fvar _ _, _, _, ha | .sort _, _, _, ha | .const _ _, _, _, ha
  | .lam _ _ _, _, _, ha | .forallE _ _ _, _, _, ha | .letE _ _ _ _, _, _, ha | .lit _, _, _, ha
  | .proj _ _ _, _, _, ha => by simp [Expr.getAppArgs] at ha

private theorem constsResolve_stripPis_mrg {env : Env .anon} :
    ∀ {n : Nat} {e r : KExpr} {bs : List (KExpr × BinderMeta)},
      e.constsResolve env = true → e.stripPis n = some (bs, r) → r.constsResolve env = true
  | 0, _, _, _, hcr, h => by simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h; exact h.2 ▸ hcr
  | n + 1, .forallE _ b _, _, _, hcr, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at hcr
    simp only [Expr.stripPis, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', r'⟩, h1, hp⟩ := h; injection hp with _ hr; subst hr
    exact constsResolve_stripPis_mrg hcr.2 h1
  | n + 1, .bvar _, _, _, _, h | n + 1, .fvar _ _, _, _, _, h | n + 1, .sort _, _, _, _, h
  | n + 1, .const _ _, _, _, _, h | n + 1, .app _ _, _, _, _, h | n + 1, .lam _ _ _, _, _, _, h
  | n + 1, .letE _ _ _ _, _, _, _, h | n + 1, .lit _, _, _, _, h | n + 1, .proj _ _ _, _, _, _, h => by
    simp [Expr.stripPis] at h

private theorem constsResolve_lowerBVars_mrg {env : Env .anon} (s : Nat) :
    ∀ (c : Nat) {e : KExpr}, e.constsResolve env = true → (e.lowerBVars s c).constsResolve env = true
  | _, .bvar _, _ => by simp only [Expr.lowerBVars]; split <;> rfl
  | _, .fvar _ _, h | _, .sort _, h | _, .const _ _, h | _, .lit _, h => h
  | c, .app _ _, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp [Expr.lowerBVars, Expr.constsResolve, constsResolve_lowerBVars_mrg s c h.1, constsResolve_lowerBVars_mrg s c h.2]
  | c, .lam _ _ _, h | c, .forallE _ _ _, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp [Expr.lowerBVars, Expr.constsResolve, constsResolve_lowerBVars_mrg s c h.1, constsResolve_lowerBVars_mrg s (c + 1) h.2]
  | c, .letE _ _ _ _, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp [Expr.lowerBVars, Expr.constsResolve, constsResolve_lowerBVars_mrg s c h.1.1, constsResolve_lowerBVars_mrg s c h.1.2, constsResolve_lowerBVars_mrg s (c + 1) h.2]
  | c, .proj _ _ _, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp [Expr.lowerBVars, Expr.constsResolve, h.1, constsResolve_lowerBVars_mrg s c h.2]

/-- Extract `FlatEntryMeta` and `CtorClassifyData` for every class `c < rs.size` and constructor `j`. -/
private theorem extract_entryMeta_and_classify {L : Env .anon → NativeFam .anon → Prop}
    {calls : List (Call F)} {t : Ix.Kernel.RoleTable}
    {E₀ R_use Ec : Ixon.Env} {lim : Option Nat}
    {env : Env .anon} {Reg : NativeFam .anon → Prop}
    {rb : _root_.Address} {crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    (B : ModeledRecsObsBundle calls t E₀ R_use Ec env rb crb rs lim)
    (C : ModeledRecsCertBundle calls t E₀ R_use Ec env rb crb rs lim B)
    (ht : t.check = .ok ()) (htwf : t.wf = true)
    (hC : FoldClauseWith.{u} L t Ec lim env Reg)
    (hpin : PreludePinned t) (hRc : RecordsFor R_use Ec)
    (hpins : ∀ (kind : Ix.Kernel.BasisKind),
      ∀ ci ∈ (kind.declsA : List (ConstantInfo .anon)), ci ∈ env.consts)
    (hnd : (env.consts.map ConstantInfo.name).Nodup)
    (hst : StepStore calls t E₀ Ec)
    (hfr : FamRecRecord E₀ rb crb rs)
    (hR_agree : ∀ y c₁ c₂, recordOf R_use y = some c₁ → recordOf E₀ y = some c₂ → c₁ = c₂)
    (hR_le_Ec : ∀ y c, recordOf R_use y = some c → recordOf Ec y = some c)
    (hR_blob : ∀ y b, E₀.blobs.get? y = some b → R_use.blobs.get? y = some b)
    (hR_lv : StoreLevelsOk t E₀ (Held R_use))
    (hR_env : ∀ x : _root_.Address, (env.find? (Core.keyOf t x)).isSome = true → Held R_use x)
    (hR_bas : ∀ a c', recordOf StoreInhabit.basisStore a = some c' → recordOf R_use a = some c')
    (hprov : ∀ ci ∈ (claimedEnv env).consts,
      (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨
      ∃ a, KeptIn t (recordOf R_use) (fun y => R_use.blobs.get? y) a ci) :
    ∀ (c : Nat) (rc : Ixon.Recursor) (hrc : rs[c]? = some (.recr rc)),
      let hc : c < rs.size := (Array.getElem?_eq_some_iff.mp hrc).1
      let T := B.entries c rc hrc
      let eF := C.cert.derivedF[c]'(by have := B.obs.flat_len; rw [C.hflat_eq, List.length_map] at this; exact this ▸ hc)
      FlatEntryMeta t E₀ Ec env B.ib B.msB B.obs.flat B.f B.obs.np B.obs.bnl B.obs.off
        T.e.ek eF T.e.paddr T.e.pInfo T.cvM T.capsM c ∧
      ∀ (j : Nat) (ru : Ixon.RecursorRule) (hru : rc.rules[j]? = some ru),
        let R := T.hrule_typed j ru hru
        Nonempty (CtorClassifyData t E₀ Ec env B.obs.flat B.f B.obs.np B.obs.bnl B.obs.off
          T.e.ek T.e.paddr T.e.pInfo j R.cvC R.cty R.nPc R.nFj) := by
  have hE₀_Ec : ∀ y c, recordOf E₀ y = some c → recordOf Ec y = some c := fun y c hy => hst.held hy
  have hE₀_Ec_blob : ∀ y b, E₀.blobs.get? y = some b → Ec.blobs.get? y = some b := fun y b hb => hst.runBlob y b hb
  have hEc_bas : ∀ y c, recordOf StoreInhabit.basisStore y = some c → recordOf Ec y = some c :=
    fun y c hy => hR_le_Ec y c (hR_bas y c hy)
  have hV_le : (ReconView.ofStore t E₀).LeOn (fun _ => True) (ReconView.ofStore t Ec) :=
    FamilyRecon.reconOfStore_le hE₀_Ec hE₀_Ec_blob
  have hV_cl₀ : (ReconView.ofStore t E₀).ClosedOn (fun _ => True) :=
    FamilyRecon.ReconView.closedOn_true _
  have hV_refl_Ec : (ReconView.ofStore t Ec).LeOn (fun _ => True) (ReconView.ofStore t Ec) :=
    FamilyRecon.reconOfStore_le (fun _ _ h => h) (fun _ _ h => h)
  have hV_clEc : (ReconView.ofStore t Ec).ClosedOn (fun _ => True) :=
    FamilyRecon.ReconView.closedOn_true _
  have derLen : C.cert.derivedF.length = rs.size := by
    have := B.obs.flat_len; rw [C.hflat_eq, List.length_map] at this; exact this
  have hfvsP_ok : ∀ d ∈ C.cert.fvsP, d.looseBVarsBounded 0 = true ∧ d.fvarsBelow C.cert.nP := by
    obtain ⟨cv0, caps0, _, _, _, hf0, -, -, -, -, -⟩ := C.cert.member_syn 0 C.cert.ms_pos
    obtain ⟨rest0, hop0⟩ := C.cert.fvsP_open cv0 caps0 hf0
    have hwf0 := hC.store.wf _ (Ix.Kernel.Semantics.Env.find?_mem hf0)
    obtain ⟨hlen0, hprops0⟩ := openPisAtFvars_params_props C.cert.nP 0
      (Decl.fvarsBelow_of_hasFvar_false _ hwf0.1) hwf0.2.2.2.1 hop0
    intro d hd
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hd
    obtain ⟨dom, hget, -, -⟩ := hprops0 p (hlen0 ▸ hp)
    have heq : C.cert.fvsP[p]'hp = .fvar p dom :=
      Option.some.inj ((List.getElem?_eq_getElem hp).symm.trans (by simpa using hget))
    rw [heq]; exact ⟨rfl, hlen0 ▸ hp⟩
  have hrs_pos : 0 < rs.size := by have := B.obs.rs_gt_one; omega
  obtain ⟨rc0, hrc0_eq⟩ := hfr.recrs (rs[0]'hrs_pos) (by simp)
  have hrc0 : rs[0]? = some (.recr rc0) := by rw [Array.getElem?_eq_getElem hrs_pos, hrc0_eq]
  set T0 := B.entries 0 rc0 hrc0
  obtain ⟨f0, hf0_ev⟩ := T0.e.Rty_ev
  have hRty0_E₀ := hf0_ev f0 (Nat.le_refl f0)
  have hRty0_Ec := T0.hRty_Ec
  have hUnf_E₀_lpd : ∀ k us v, (env.find? k).isSome = true →
      (∀ u ∈ us, u.allParamsDefined ((List.range B.obs.bnl).map (B.obs.off + ·)) = true) →
      (ReconView.ofStore t E₀).unfold k us = some (some v) →
      v.constsResolve env = true ∧ v.allLevelParamsDefined ((List.range B.obs.bnl).map (B.obs.off + ·)) = true :=
    unfold_constsResolve_allLevelParamsDefined_of_prov_mr htwf hpin hC.store.wf hR_agree hR_blob
      hR_bas hR_env hR_lv hprov
  have hUnf_E₀_cl : ∀ k us v, (env.find? k).isSome = true →
      (ReconView.ofStore t E₀).unfold k us = some (some v) →
      v.constsResolve env = true ∧ v.hasFvar = false ∧ v.looseBVarsBounded 0 = true :=
    unfold_closed_of_prov_mr htwf hpin hC.store.wf hR_agree hR_blob hR_bas hprov
  intro c rc hrc
  have hc : c < rs.size := (Array.getElem?_eq_some_iff.mp hrc).1
  set T := B.entries c rc hrc
  set eF := C.cert.derivedF[c]'(derLen ▸ hc)
  have heF_mem : eF ∈ C.cert.derivedF := List.getElem_mem (derLen ▸ hc)
  have heF_sh : shiftFlatEntry B.obs.off eF = T.e.ek := by
    have h1 : B.obs.flat[c]? = some (shiftFlatEntry B.obs.off eF) := by
      rw [C.hflat_eq, List.getElem?_map, List.getElem?_eq_getElem (derLen ▸ hc)]; rfl
    exact Option.some.inj (h1.symm.trans T.e.ek_at)
  have haddr_eF : eF.addr = T.e.paddr := by rw [← T.e.ek_addr, ← heF_sh]; rfl
  -- Level scoping on `eF.levels` and `T.e.ek.levels`
  have hmaj_lpd : T.e.maj_dom.allLevelParamsDefined (List.range (B.obs.bnl + B.obs.off)) = true := by
    have h1 := (lpd_stripPis T.e.ty_lvls T.e.maj_strip).2
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h1; exact h1.1.1
  have hek_lvls_lpd : ∀ l ∈ T.e.ek.levels, l.allParamsDefined (List.range (B.obs.bnl + B.obs.off)) = true := by
    have h1 := lpd_getAppFn hmaj_lpd
    rw [T.e.maj_fn] at h1
    simp only [Expr.allLevelParamsDefined, List.all_eq_true] at h1
    rwa [T.e.ek_levels]
  have heF_lvls_lpd : ∀ l ∈ eF.levels, l.allParamsDefined (List.range B.obs.bnl) = true := by
    intro l hl
    have hsh_in : shiftLevel B.obs.off l ∈ T.e.ek.levels := by
      rw [← heF_sh]; exact List.mem_map_of_mem hl
    exact (shiftLevel_allParamsDefined_iff).mp (hek_lvls_lpd _ hsh_in)
  have hek_lvls_shifted : ∀ l ∈ T.e.ek.levels, l.allParamsDefined ((List.range B.obs.bnl).map (B.obs.off + ·)) = true := by
    intro l hl
    rw [← heF_sh] at hl
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
    exact shiftLevel_allParamsDefined_shifted (heF_lvls_lpd l₀ hl₀)
  have hek_lvls_inv : T.e.ek.levels.map (invPosLevel (recLevelParams B.obs.bnl B.obs.off)) = eF.levels := by
    rw [← heF_sh, shiftFlatEntry, List.map_map]
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp only [List.getElem_map, Function.comp_apply]
    exact invPosLevel_shift_eq B.obs.off_le (heF_lvls_lpd _ (List.getElem_mem hi2))
  -- Stored container metadata (`capsM.nparams`, `capsM.ctors`) via `stored_ind_block_meta`
  obtain ⟨cb_s, ms_s, ak_s, hcb_s, hms_s, hak_s_pos, -, hip_lt_ak, -, hmems_s⟩ :=
    stored_ind_block_meta htwf hpin hRc.1 hEc_bas hnd hpins hC.indBlocks
      T.hfindM T.hcmEc T.hcm_info
      (fun cb2 ms2 hcb2 hms2 => by
        have hc2 : cb2 = T.cbM := Option.some.inj (hcb2.symm.trans (T.hblk_eq ▸ T.hcbMEc)); subst cb2
        have hm2 : ms2 = T.msM := Ixon.ConstantInfo.muts.inj (hms2.symm.trans T.hcbM_muts); subst ms2
        exact ⟨T.indM, T.hidx_eq ▸ T.hmsM_at⟩)
  have hcb_s_eq : cb_s = T.cbM := Option.some.inj (hcb_s.symm.trans (T.hblk_eq ▸ T.hcbMEc)); subst cb_s
  have hms_s_eq : ms_s = T.msM := Ixon.ConstantInfo.muts.inj (hms_s.symm.trans T.hcbM_muts); subst ms_s
  obtain ⟨ind_s, hind_s, ⟨cvMs, capsMs, hfMs, -, hcapsMs_np, hcapsMs_ctors⟩, -⟩ := hmems_s T.ip.idx.toNat hip_lt_ak
  have hind_s_eq : ind_s = T.indM :=
    Ixon.MutConst.indc.inj (Option.some.inj (hind_s.symm.trans (T.hidx_eq ▸ T.hmsM_at))); subst hind_s_eq
  have hfM_eq : ConstantInfo.indInfo cvMs capsMs = .indInfo T.cvM T.capsM := by
    have hfM' : env.find? (Core.keyOf t (Core.iprjAddr T.ip.block T.ip.idx.toNat)) = some (.indInfo T.cvM T.capsM) := by
      rw [← T.hblk_eq, ← T.hidx_eq, ← T.hpaddr_canon]; exact T.hfindM
    exact Option.some.inj (hfMs.symm.trans hfM')
  injection hfM_eq with hcvMs_eq hcapsMs_eq
  have hcaps_np : T.capsM.nparams = T.e.pInfo.np := by rw [← hcapsMs_eq, hcapsMs_np, T.hpInfo_np]
  have hcaps_clen : T.capsM.ctors.length = T.e.pInfo.nctors := by
    rw [← hcapsMs_eq, hcapsMs_ctors, List.length_map, List.length_range, T.hpInfo_nctors]
  have hcaps_cat : ∀ j < T.e.pInfo.nctors,
      T.capsM.ctors.getD j default = Core.keyOf t (Core.cprjAddr T.e.pInfo.blk T.e.pInfo.idx j) := by
    intro j hj
    rw [← hcapsMs_eq, hcapsMs_ctors, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (T.hpInfo_nctors ▸ hj), T.hblk_eq, T.hidx_eq]; rfl
  -- Auxiliary parameter properties (`eF.aux = true`)
  have heF_params_ok : eF.aux = true →
      eF.params.length = T.e.pInfo.np ∧
      ∀ s ∈ eF.params,
        s.hasFvar = false ∧ s.looseBVarsBounded B.obs.np = true ∧
        s.allLevelParamsDefined (List.range B.obs.bnl) = true ∧
        (shiftExpr B.obs.off s).constsResolve env = true ∧
        (shiftExpr B.obs.off s).allLevelParamsDefined ((List.range B.obs.bnl).map (B.obs.off + ·)) = true := by
    intro haux
    obtain ⟨eSp, _, _, cvC_a, capsC_a, nPc_a, heSp_len, heSp_at, hfC_a, -, -, -, -, -, heSp_np, -⟩ :=
      C.cert.aux_pos eF heF_mem haux
    have hcapsC_a_eq : capsC_a = T.capsM :=
      (ConstantInfo.indInfo.inj (Option.some.inj ((haddr_eF ▸ hfC_a).symm.trans T.hfindM))).2
    have hpar_len : eF.params.length = T.e.pInfo.np := by
      have h1 : T.e.ek.params.length = eF.params.length := by rw [← heF_sh, shiftFlatEntry, List.length_map]
      obtain ⟨ty_r, d_r, info_r, hty_r, hd_r, -, hinfo_r, hpar_r⟩ :=
        B.obs.flat_record_aux.2.2 c rc T.e.ek hrc T.e.ek_at
      have hty_eq : ty_r = T.e.ty := Option.some.inj (hty_r.symm.trans T.e.ty_loaded); subst hty_eq
      have hsum_eq : rc.params.toNat + rc.motives.toNat + rc.minors.toNat + rc.indices.toNat =
          B.obs.np + rs.size + B.obs.tot + T.e.pInfo.ni := by
        rw [T.e.params_eq, T.e.motives_eq, T.e.minors_eq, T.e.indices_eq]
      rw [hsum_eq] at hd_r
      have hd_eq : d_r = T.e.maj_dom :=
        Option.some.inj (hd_r.symm.trans (by unfold FamilyFlat.binderDomAfter; rw [peelForalls_of_stripPis_mrg T.e.maj_strip]))
      subst hd_eq
      have hinfo_eq : info_r.np = T.e.pInfo.np := by
        obtain ⟨ca', pr', cb', ms', ind', hca', hpr', hcb', hms', hget', hinf'⟩ := FamilyFlat.indInfoAt_inv hinfo_r
        have := Option.some.inj (hca'.symm.trans (T.e.ek_addr ▸ T.hcm₀)); subst ca'
        have := Ixon.ConstantInfo.iPrj.inj (hpr'.symm.trans T.hcm_info); subst pr'
        have := Option.some.inj (hcb'.symm.trans (T.hblk_eq ▸ T.hcbM₀)); subst cb'
        have := Ixon.ConstantInfo.muts.inj (hms'.symm.trans T.hcbM_muts); subst ms'
        have := Ixon.MutConst.indc.inj (Option.some.inj (hget'.symm.trans (T.hidx_eq ▸ T.hmsM_at))); subst ind'
        rw [hinf', T.hpInfo_np]
      have hek_aux : T.e.ek.aux = true := by rw [← heF_sh]; exact haux
      have hlen_ek : T.e.ek.params.length = T.e.pInfo.np := by
        rw [← hpar_r hek_aux, List.length_map, List.length_take, T.e.maj_args_eq, T.e.maj_args_len, hinfo_eq]
        omega
      omega
    refine ⟨hpar_len, fun s hs => ?_⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hs
    have hp_eSp : p < eSp.length := heSp_len.symm ▸ hp
    obtain ⟨hlb_s, hfv_s, -, -⟩ := heSp_at p (eSp[p]'hp_eSp) (eF.params[p]'hp)
      (List.getElem?_eq_getElem hp_eSp) (List.getElem?_eq_getElem hp)
    obtain ⟨ty_r, d_r, info_r, hty_r, hd_r, -, -, hpar_r⟩ :=
      B.obs.flat_record_aux.2.2 c rc T.e.ek hrc T.e.ek_at
    have hty_eq : ty_r = T.e.ty := Option.some.inj (hty_r.symm.trans T.e.ty_loaded); subst hty_eq
    have hsum_eq : rc.params.toNat + rc.motives.toNat + rc.minors.toNat + rc.indices.toNat =
        B.obs.np + rs.size + B.obs.tot + T.e.pInfo.ni := by
      rw [T.e.params_eq, T.e.motives_eq, T.e.minors_eq, T.e.indices_eq]
    rw [hsum_eq] at hd_r
    have hd_eq : d_r = T.e.maj_dom :=
      Option.some.inj (hd_r.symm.trans (by unfold FamilyFlat.binderDomAfter; rw [peelForalls_of_stripPis_mrg T.e.maj_strip]))
    subst hd_eq
    have hek_aux : T.e.ek.aux = true := by rw [← heF_sh]; exact haux
    have hsh_in : shiftExpr B.obs.off (eF.params[p]'hp) ∈ T.e.ek.params := by
      rw [← heF_sh]; exact List.mem_map_of_mem (List.getElem_mem hp)
    rw [← hpar_r hek_aux] at hsh_in
    obtain ⟨q, hq_take, hq_eq⟩ := List.mem_map.mp hsh_in
    have hq_arg : q ∈ T.e.maj_dom.getAppArgs := List.mem_of_mem_take hq_take
    have hmaj_cr : T.e.maj_dom.constsResolve env = true := by
      have h1 := constsResolve_stripPis_mrg T.hty_cr T.e.maj_strip
      simp only [Expr.constsResolve, Bool.and_eq_true] at h1; exact h1.1
    have hsh_cr : (shiftExpr B.obs.off (eF.params[p]'hp)).constsResolve env = true := by
      rw [← hq_eq]; exact constsResolve_lowerBVars_mrg _ 0 (constsResolve_getAppArgs_mrg hmaj_cr q hq_arg)
    have hsh_lpd_r : (shiftExpr B.obs.off (eF.params[p]'hp)).allLevelParamsDefined
        (List.range (B.obs.bnl + B.obs.off)) = true := by
      rw [← hq_eq]; exact lpd_lowerBVars _ _ (lpd_getAppArgs hmaj_lpd q hq_arg)
    have hs_lpd : (eF.params[p]'hp).allLevelParamsDefined (List.range B.obs.bnl) = true :=
      (shiftExpr_allLevelParamsDefined_iff).mp hsh_lpd_r
    exact ⟨hfv_s, C.hnp_eq ▸ hlb_s, hs_lpd, hsh_cr, shiftExpr_allLevelParamsDefined_shifted hs_lpd⟩
  -- Former stripPis & per-constructor `ctorTeleOk`/`piResult`/`hcvC_strip` via `cert.member_syn` + `cert.root_pos` / `cert.aux_pos`
  have hformer_and_ctors :
      (∃ bs s, (T.cvM.type.instantiateLevelParams T.cvM.levelParams eF.levels).stripPis (T.e.pInfo.np + T.e.pInfo.ni) =
        some (bs, .sort s)) ∧
      (eF.aux = false → T.e.pInfo.np = B.obs.np) ∧
      ∀ (j : Nat) (ru : Ixon.RecursorRule) (hru : rc.rules[j]? = some ru),
        let R := T.hrule_typed j ru hru
        Expr.ctorTeleOk R.cvC.type (R.nPc + R.nFj) = true ∧
        (∃ tus, R.cvC.type.piResult.getAppFn = .const (Core.keyOf t T.e.paddr) tus) ∧
        ∃ bs res,
          (R.cvC.type.instantiateLevelParams R.cvC.levelParams eF.levels).stripPis (R.nPc + R.nFj) = some (bs, res) ∧
          res.getAppFn = .const (Core.keyOf t T.e.paddr) eF.levels := by
    cases haux : eF.aux with
    | false =>
      have hc_os : c < B.obs.os.length :=
        (B.obs.flat_aux_iff c T.e.ek T.e.ek_at).mp (by rw [← heF_sh]; exact haux)
      have hc_msB : c < B.msB.size := B.obs.os_len ▸ hc_os
      obtain ⟨indc, hmsBc, hnp_c, hbnl_c, hnidx_c⟩ := C.cert.ms_indc c hc_msB
      obtain ⟨ek_o, hek_o, -, -, hek_o_addr, hek_o_lvls⟩ := B.obs.flat_orig_at c indc hmsBc
      have hek_o_eq : ek_o = T.e.ek := Option.some.inj (hek_o.symm.trans T.e.ek_at)
      have hpaddr_c : T.e.paddr = Core.iprjAddr B.ib c := by
        rw [← T.e.ek_addr, ← hek_o_eq, hek_o_addr, LoadedReads.memberAddr_indc]
      have heF_lvls_c : eF.levels = (List.range B.obs.bnl).map .param := by
        rw [← hek_lvls_inv, ← hek_o_eq, hek_o_lvls]
        have hnl_c : indc.lvls.toNat = B.obs.bnl := hbnl_c.trans C.hbnl_eq
        rw [hnl_c, List.map_map]
        refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
        simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
        exact invPosLevel_blockParam B.obs.off_le (by simpa using hi1)
      have hcb_eq : T.cbM = B.cib := by
        have hmc : recordOf B.obs.R' (Core.iprjAddr B.ib c) = some (memberProjection B.ib c (.indc indc)) := by
          have hcibR' := Typing.held_of_agree B.obs.R'_agree (B.obs.R'_held_mono B.ib B.hib_held) B.hcib₀
          simpa [LoadedReads.memberAddr_indc] using
            (B.obs.R'_usedClosed.2 B.ib B.cib B.msB hcibR' B.hmsB c (.indc indc) hmsBc).1
        have hcm_eq : T.cm = memberProjection B.ib c (.indc indc) :=
          (B.obs.R'_agree _ _ _ hmc (hpaddr_c ▸ T.hcm₀)).symm
        have hcm_i := congrArg Ixon.Constant.info hcm_eq
        rw [T.hcm_info] at hcm_i
        have hip_eq : T.ip = ⟨c.toUInt64, B.ib⟩ := Ixon.ConstantInfo.iPrj.inj hcm_i
        have hcb₀' : recordOf E₀ B.ib = some T.cbM := by have h := T.hcbM₀; rwa [T.hblk_eq, hip_eq] at h
        exact Option.some.inj (hcb₀'.symm.trans B.hcib₀)
      have hTc_blk_idx : T.e.pInfo.blk = B.ib ∧ T.e.pInfo.idx = c ∧ T.indM = indc := by
        have hmc : recordOf B.obs.R' (Core.iprjAddr B.ib c) = some (memberProjection B.ib c (.indc indc)) := by
          have hcibR' := Typing.held_of_agree B.obs.R'_agree (B.obs.R'_held_mono B.ib B.hib_held) B.hcib₀
          simpa [LoadedReads.memberAddr_indc] using
            (B.obs.R'_usedClosed.2 B.ib B.cib B.msB hcibR' B.hmsB c (.indc indc) hmsBc).1
        have hcm_eq : T.cm = memberProjection B.ib c (.indc indc) :=
          (B.obs.R'_agree _ _ _ hmc (hpaddr_c ▸ T.hcm₀)).symm
        have hcm_i := congrArg Ixon.Constant.info hcm_eq
        rw [T.hcm_info] at hcm_i
        have hip_eq : T.ip = ⟨c.toUInt64, B.ib⟩ := Ixon.ConstantInfo.iPrj.inj hcm_i
        have hc_u64 : c.toUInt64.toNat = c :=
          UInt64.toNat_ofNat_of_lt (by change c < 2 ^ 64; have := B.obs.msB_lt; omega)
        have hblk : T.e.pInfo.blk = B.ib := by rw [T.hblk_eq, hip_eq]
        have hidx : T.e.pInfo.idx = c := by rw [T.hidx_eq, hip_eq, hc_u64]
        have hms_eq : T.msM = B.msB := Ixon.ConstantInfo.muts.inj ((hcb_eq ▸ T.hcbM_muts).symm.trans B.hmsB)
        have hind : T.indM = indc := Ixon.MutConst.indc.inj (Option.some.inj ((hms_eq ▸ hidx ▸ T.hmsM_at).symm.trans hmsBc))
        exact ⟨hblk, hidx, hind⟩
      obtain ⟨cvMc, capsMc, bsM, sM, _, hfMc, -, hstM, -, -, -⟩ := C.cert.member_syn c hc_msB
      have hcvMc_eq : cvMc = T.cvM :=
        (ConstantInfo.indInfo.inj (Option.some.inj (hfMc.symm.trans (hpaddr_c ▸ T.hfindM)))).1
      have hcvM_lps_c : T.cvM.levelParams = List.range B.obs.bnl := by
        rw [T.hcvM_lps, T.hpInfo_nl, hTc_blk_idx.2.2, hbnl_c, C.hbnl_eq]
      have hinst_self : T.cvM.type.instantiateLevelParams T.cvM.levelParams eF.levels = T.cvM.type := by
        rw [hcvM_lps_c, heF_lvls_c]; exact Ix.Kernel.Expr.instantiateLevelParams_self _ _
      have hni_c : C.cert.nIdxs.getD c 0 = T.e.pInfo.ni := by
        rw [List.getD_eq_getElem?_getD, hnidx_c, Option.getD_some, T.hpInfo_ni, hTc_blk_idx.2.2]
      have hnp_c' : C.cert.nP = T.e.pInfo.np := by rw [C.hnp_eq, T.hpInfo_np, hTc_blk_idx.2.2, hnp_c, C.hnp_eq]
      refine ⟨⟨bsM, sM, by rw [hinst_self, ← hcvMc_eq, ← hnp_c', ← hni_c]; exact hstM⟩,
        (fun _ => hnp_c'.symm.trans C.hnp_eq), fun j ru hru => ?_⟩
      set R := T.hrule_typed j ru hru
      have hj_lt : j < indc.ctors.size := hTc_blk_idx.2.2 ▸ (Array.getElem?_eq_some_iff.mp R.hct).1
      obtain ⟨cvC', nFj', openedCur, tyC, sC, ords, domNfs, resArgs, hfC', hcr', -, -, htele'⟩ :=
        C.cert.root_pos c hc_msB indc hmsBc j hj_lt
      have hfC_R : env.find? (Core.keyOf t (Core.cprjAddr B.ib c j)) = some (.ctorInfo R.cvC R.nPc R.nFj) := by
        have h1 := R.hfindC; rw [hTc_blk_idx.1, hTc_blk_idx.2.1] at h1; exact h1
      have hceq : ConstantInfo.ctorInfo cvC' C.cert.nP nFj' = .ctorInfo R.cvC R.nPc R.nFj :=
        Option.some.inj (hfC'.symm.trans hfC_R)
      injection hceq with hcvC_eq hnPc_eq hnFj_eq
      have hwfC := hC.store.wf _ (Ix.Kernel.Semantics.Env.find?_mem hfC')
      obtain ⟨htele_ok, hpi_fn⟩ := ctorTeleOk_and_piResult_of_uNestCrest_raw (mLoc := c) (base := C.cert.nP)
        hwfC.1 (by rw [C.cert.holes0_len, List.length_map, List.length_range]) hfvsP_ok
        (fun m hm => by
          obtain ⟨_, _, _, _, instM, _, -, -, -, -, hget⟩ := C.cert.member_syn m (C.cert.holes0_len ▸ hm)
          exact ⟨instM, hget⟩)
        (by simp [hc_msB]) rfl (by simp [PosCtx.hi, PosCtx.totalHoles, PosCtx.k, hc_msB]) hcr' htele'
      have hget_m : ((List.range B.msB.size).map fun i => Core.keyOf t (Core.iprjAddr B.ib i)).getD c default =
          Core.keyOf t T.e.paddr := by
        rw [hpaddr_c, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc_msB]; rfl
      rw [C.cert.fvsP_len, hcvC_eq, hnPc_eq, hnFj_eq] at htele_ok
      rw [hget_m, C.hbnl_eq, hcvC_eq, hnPc_eq, hnFj_eq] at hpi_fn
      obtain ⟨bsC, resC, kC, usC, hstC, hfnC⟩ := ctorTeleOk_inv htele_ok
      have hpiC := piResult_of_stripPis_eq hstC hfnC
      rw [hpiC] at hpi_fn
      have hcvC_lps_c : R.cvC.levelParams = List.range B.obs.bnl := by
        have h1 := (C.hctor_lpd c rc hrc j ru hru).1
        rw [h1, T.hpInfo_nl, hTc_blk_idx.2.2, hbnl_c, C.hbnl_eq]
      have hinst_selfC : R.cvC.type.instantiateLevelParams R.cvC.levelParams eF.levels = R.cvC.type := by
        rw [hcvC_lps_c, heF_lvls_c]; exact Ix.Kernel.Expr.instantiateLevelParams_self _ _
      exact ⟨htele_ok, ⟨_, hpiC ▸ hpi_fn⟩, bsC, resC, hinst_selfC.symm ▸ hstC, heF_lvls_c.symm ▸ hpi_fn⟩
    | true =>
      obtain ⟨eSp, bCblk, aidx, cvC_a, capsC_a, nPc_a, -, -, hfC_a, -, haddr_a,
        ⟨cmC, hcmC_Ec, hcmC_info, haidx_u64⟩, -, hlvl_len_a, -, -⟩ := C.cert.aux_pos eF heF_mem haux
      have hcm_eq : cmC = T.cm := Option.some.inj (hcmC_Ec.symm.trans (haddr_eF ▸ T.hcmEc)); subst hcm_eq
      have hip_i : T.ip = ⟨aidx.toUInt64, bCblk⟩ := Ixon.ConstantInfo.iPrj.inj (T.hcm_info.symm.trans hcmC_info)
      have haidx_toNat : aidx.toUInt64.toNat = aidx := UInt64.toNat_ofNat_of_lt haidx_u64
      have hT_blk : T.e.pInfo.blk = bCblk := by rw [T.hblk_eq, hip_i]
      have hT_idx : T.e.pInfo.idx = aidx := by rw [T.hidx_eq, hip_i, haidx_toNat]
      have heF0_mem : (⟨Core.iprjAddr bCblk 0, true, eF.params, eF.levels⟩ : FlatEntry) ∈ C.cert.derivedF :=
        C.haux_head eF heF_mem haux bCblk aidx T.cm haddr_a (haddr_eF ▸ T.hcmEc) hcmC_info
      obtain ⟨eSp0, bCblk0, aidx0, cvC0, capsC0, nPc0, -, -, hfC0, -, -,
        ⟨cmC0, hcmC0_Ec, hcmC0_info, haidx0_u64⟩, -, -, -, hhead0⟩ :=
        C.cert.aux_pos ⟨Core.iprjAddr bCblk 0, true, eF.params, eF.levels⟩ heF0_mem rfl
      obtain ⟨ind_s0, hind_s0, ⟨cvM0', capsM0', hfM0', hcapsM0'_all, -, -⟩, -⟩ := hmems_s 0 hak_s_pos
      have hm0_R' : recordOf B.obs.R' (Core.iprjAddr bCblk 0) = some (memberProjection bCblk 0 (.indc ind_s0)) := by
        have hcbR' := Typing.held_of_agree B.obs.R'_agree T.e.pblk_held T.hcbM₀
        simpa [LoadedReads.memberAddr_indc, hT_blk] using
          (B.obs.R'_usedClosed.2 T.e.pInfo.blk T.cbM T.msM hcbR' T.hcbM_muts 0 (.indc ind_s0) hind_s0).1
      have hcmC0_eq : cmC0 = memberProjection bCblk 0 (.indc ind_s0) :=
        Option.some.inj (hcmC0_Ec.symm.trans (B.hR'_Ec _ _ hm0_R'))
      have hpair0 : aidx0 = 0 ∧ bCblk0 = bCblk := by
        rw [hcmC0_eq] at hcmC0_info
        have h1 := (Ixon.ConstantInfo.iPrj.inj hcmC0_info).symm
        have hi0 : (UInt64.ofNat aidx0).toNat = 0 := congrArg (fun x => x.idx.toNat) h1
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt haidx0_u64] at hi0
        exact ⟨hi0, congrArg Ixon.InductiveProj.block h1⟩
      obtain ⟨haidx0_eq, hbCblk0_eq⟩ := hpair0; subst aidx0; subst bCblk0
      obtain ⟨ak0, cIdxs0, instTys0, -, -, hcaps0_all, hcaps0_np, hcIdxs0_len, -, -, hpArgs0_ok, -, hcmem0⟩ := hhead0 rfl
      have hcapsC0_eq : capsC0 = capsM0' := by
        have hfM0'' : env.find? (Core.keyOf t (Core.iprjAddr bCblk 0)) = some (.indInfo cvM0' capsM0') := by
          rw [hip_i] at hfM0'; exact hfM0'
        exact (ConstantInfo.indInfo.inj (Option.some.inj (hfC0.symm.trans hfM0''))).2
      have hak0_eq : ak0 = ak_s := by
        have h := congrArg List.length (hcaps0_all.symm.trans (hcapsC0_eq ▸ hcapsM0'_all))
        simpa [List.length_map, List.length_range] using h
      have haidx_lt_ak0 : aidx < ak0 := by
        rw [hak0_eq, ← haidx_toNat]; rw [hip_i] at hip_lt_ak; exact hip_lt_ak
      match hcmem0 aidx haidx_lt_ak0 with
      | .mk (cvCm := cvCm) (capsCm := capsCm) (ibs := ibs_cm) (sM := sM_cm) (ctors := ctors_cm)
          hf_cm hlps_cm hinst_cm hstrip_cm _ _ hclen hctors_cm =>
        have hget_a : ((List.range ak0).map fun m => Core.keyOf t (Core.iprjAddr bCblk m)).getD aidx default =
            Core.keyOf t T.e.paddr := by
          rw [T.hpaddr_canon, hT_blk, hT_idx, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range haidx_lt_ak0]; rfl
        rw [hget_a] at hf_cm
        have hcm_eq_T : ConstantInfo.indInfo cvCm capsCm = .indInfo T.cvM T.capsM :=
          Option.some.inj (hf_cm.symm.trans T.hfindM)
        injection hcm_eq_T with hcvCm_eq hcapsCm_eq
        -- Former stripPis: from `stored_ind_former_sort` applied to `hinst_cm` + `hstrip_cm`!
        have hst_former : ∃ bs s,
            (T.cvM.type.instantiateLevelParams T.cvM.levelParams eF.levels).stripPis (T.e.pInfo.np + T.e.pInfo.ni) =
              some (bs, .sort s) := by
          have hplen : (List.map (fun s => uReplaceFVars (uNestKeyMap C.cert.fvsP C.cert.holes0)
              (uReplaceApps (uNestCanonSub ((List.range B.msB.size).map fun i => Core.keyOf t (Core.iprjAddr B.ib i))
                ((List.range C.cert.bnl).map .param) C.cert.nP) 0 C.cert.nP s)) eSp0).length = T.indM.params.toNat := by
            rw [List.length_map, ← hcaps0_np, hcapsC0_eq]
            have hnp0_eq : ind_s0.params.toNat = T.indM.params.toNat := by
              have h1 := B.obs.R'_params.blockParams T.e.pInfo.blk T.cbM T.msM 0 T.e.pInfo.idx ind_s0 T.indM
                T.e.pblk_held T.hcbM₀ T.hcbM_muts hind_s0 T.hmsM_at
              exact congrArg UInt64.toNat h1
            have hcapsM0_np : capsM0'.nparams = ind_s0.params.toNat := by
              obtain ⟨ind_x, hind_x, ⟨cvX, capsX, hfX, -, hnpX, -⟩, -⟩ := hmems_s 0 hak_s_pos
              have hind_eq := Ixon.MutConst.indc.inj (Option.some.inj (hind_x.symm.trans hind_s0)); subst hind_eq
              have hceq := (ConstantInfo.indInfo.inj (Option.some.inj (hfX.symm.trans hfM0'))).2
              rw [← hceq, hnpX]
            rw [hcapsM0_np, hnp0_eq]
          have hfs := stored_ind_former_sort htwf hpin hRc.1 hEc_bas hnd hpins hC.indBlocks
            T.hfindM T.hcmEc T.hcm_info (T.hblk_eq ▸ T.hcbMEc) T.hcbM_muts (T.hidx_eq ▸ T.hmsM_at)
            eF.levels _ (instTys0.getD aidx default) (cIdxs0.getD aidx 0) ibs_cm sM_cm
            (by rw [← hcvCm_eq, hlps_cm]; exact hinst_cm) hstrip_cm hplen
          obtain ⟨bs₀, s₀, hst₀⟩ := hfs.1
          obtain ⟨bs', hst'⟩ := stripPis_instLP_sort_mrg T.cvM.levelParams eF.levels hst₀
          exact ⟨bs', _, by rw [T.hpInfo_np, T.hpInfo_ni]; exact hst'⟩
        refine ⟨hst_former, (fun h => nomatch h), fun j ru hru => ?_⟩
        set R := T.hrule_typed j ru hru
        have hj_lt : j < T.indM.ctors.size := (Array.getElem?_eq_some_iff.mp R.hct).1
        have hj_cm : j < ctors_cm.length := by rw [hclen, hcapsCm_eq, hcaps_clen, T.hpInfo_nctors]; exact hj_lt
        match hctors_cm j hj_cm with
        | .mk (cvCj := cvCj) (nFj := nFj_cm) (instCur := openedCur_cj) hf_cj hcr_cj _ _ htele_cj =>
          have hget_c : capsCm.ctors.getD j default = Core.keyOf t (Core.cprjAddr bCblk aidx j) := by
            rw [hcapsCm_eq, hcaps_cat j (T.hpInfo_nctors ▸ hj_lt), hT_blk, hT_idx]
          rw [hget_c] at hf_cj
          have hfC' : env.find? (Core.keyOf t (Core.cprjAddr bCblk aidx j)) = some (.ctorInfo R.cvC R.nPc R.nFj) := by
            rw [← hT_blk, ← hT_idx]; exact R.hfindC
          have hcj_eq : ConstantInfo.ctorInfo cvCj _ nFj_cm = .ctorInfo R.cvC R.nPc R.nFj :=
            Option.some.inj (hf_cj.symm.trans hfC')
          injection hcj_eq with h1 h2 h3
          have hwfCj := hC.store.wf _ (Ix.Kernel.Semantics.Env.find?_mem hf_cj)
          have hgrp_len : ((List.range ak0).map fun m => Core.keyOf t (Core.iprjAddr bCblk m)).length = ak0 := by simp
          have hhi_eq : (PosCtx.mk (md := .anon)
              ((List.range B.msB.size).map fun i => Core.keyOf t (Core.iprjAddr B.ib i))
              C.cert.nP C.cert.nIdxs [] (some C.cert.resSort)).hi =
              C.cert.nP + B.msB.size := by simp [PosCtx.hi, PosCtx.totalHoles, PosCtx.k]
          have hds_ok : ∀ d ∈ List.map (fun s => uReplaceFVars (uNestKeyMap C.cert.fvsP C.cert.holes0)
              (uReplaceApps (uNestCanonSub ((List.range B.msB.size).map fun i => Core.keyOf t (Core.iprjAddr B.ib i))
                ((List.range C.cert.bnl).map .param) C.cert.nP) 0 C.cert.nP s)) eSp0,
              d.looseBVarsBounded 0 = true ∧ d.fvarsBelow (C.cert.nP + B.msB.size) :=
            fun d hd => ⟨(hpArgs0_ok d hd).1, (hpArgs0_ok d hd).2.1⟩
          have hholes_ok : ∀ m < ((List.range ak0).map fun c' => Expr.fvar (C.cert.nP + B.msB.size + c') (instTys0.getD c' default)).length,
              ∃ hty, ((List.range ak0).map fun c' => Expr.fvar (C.cert.nP + B.msB.size + c') (instTys0.getD c' default))[m]? =
                some (.fvar (C.cert.nP + B.msB.size + m) hty) := by
            intro m hm; simp only [List.length_map, List.length_range] at hm
            exact ⟨instTys0.getD m default, by rw [List.getElem?_map, List.getElem?_range hm]; rfl⟩
          let rootCtx0 : PosCtx .anon := PosCtx.mk (md := .anon)
            ((List.range B.msB.size).map fun i => Core.keyOf t (Core.iprjAddr B.ib i))
            C.cert.nP C.cert.nIdxs [] (some C.cert.resSort)
          let pushedCtx0 : PosCtx .anon := PosCtx.pushCont rootCtx0 cIdxs0
          have hidx_eq : pushedCtx0.nP + (B.msB.size + aidx) = C.cert.nP + B.msB.size + aidx := by
            simp only [pushedCtx0, rootCtx0, PosCtx.pushCont]; omega
          have hdep_lt : C.cert.nP + B.msB.size + aidx < pushedCtx0.hi := by
            simp only [pushedCtx0, rootCtx0, PosCtx.pushCont, PosCtx.hi, PosCtx.totalHoles, PosCtx.k,
              List.length_map, List.length_range, List.length_append, List.length_nil, Nat.zero_add, hcIdxs0_len]
            omega
          have hcr_cj' : uNestCrest ((List.range ak0).map fun m => Core.keyOf t (Core.iprjAddr bCblk m)) eF.levels
              (List.map (fun s => uReplaceFVars (uNestKeyMap C.cert.fvsP C.cert.holes0)
                (uReplaceApps (uNestCanonSub ((List.range B.msB.size).map fun i => Core.keyOf t (Core.iprjAddr B.ib i))
                  ((List.range C.cert.bnl).map .param) C.cert.nP) 0 C.cert.nP s)) eSp0)
              ((List.range ak0).map fun c' => Expr.fvar (C.cert.nP + B.msB.size + c') (instTys0.getD c' default))
              (cvCj.type.instantiateLevelParams cvCj.levelParams eF.levels) = some openedCur_cj := by
            simpa [hhi_eq] using hcr_cj
          have htele_hi : rootCtx0.hi + ak0 = pushedCtx0.hi := by
            simp only [pushedCtx0, rootCtx0, PosCtx.pushCont, PosCtx.hi, PosCtx.totalHoles, PosCtx.k,
              List.length_map, List.length_range, List.length_append, List.length_nil, Nat.zero_add, hcIdxs0_len]
            omega
          simp only [PosCtx.totalHoles, PosCtx.k, List.length_map, List.length_range, List.length_nil, Nat.add_zero] at htele_cj
          rw [show (PosCtx.mk ((List.range B.msB.size).map fun i => Core.keyOf t (Core.iprjAddr B.ib i))
              C.cert.nP C.cert.nIdxs [] (some C.cert.resSort)).hi + ak0 = pushedCtx0.hi from htele_hi] at htele_cj
          obtain ⟨htele_ok, hpi_fn⟩ := ctorTeleOk_and_piResult_of_uNestCrest_inst
            (ctx := pushedCtx0) (mHole := B.msB.size + aidx) (mLoc := aidx)
            (base := C.cert.nP + B.msB.size) (dep := pushedCtx0.hi)
            hwfCj.1 (by simp) hds_ok hholes_ok
            (by simp [haidx_lt_ak0]) hidx_eq hdep_lt hcr_cj' htele_cj
          obtain ⟨htele_inst, hpi_inst⟩ := ctorTeleOk_and_piResult_of_uNestCrest_raw
            (ctx := pushedCtx0) (mHole := B.msB.size + aidx) (mLoc := aidx)
            (base := C.cert.nP + B.msB.size) (dep := pushedCtx0.hi)
            (by rw [Expr.hasFvar_instantiateLevelParams]; exact hwfCj.1)
            (by simp) hds_ok hholes_ok
            (by simp [haidx_lt_ak0]) hidx_eq hdep_lt hcr_cj' htele_cj
          rw [h1] at htele_ok hpi_fn htele_inst hpi_inst
          rw [h2, h3] at htele_ok htele_inst
          rw [hget_a] at hpi_fn hpi_inst
          obtain ⟨bsI, resI, kI, usI, hstI, hfnI⟩ := ctorTeleOk_inv htele_inst
          have hpiI := piResult_of_stripPis_eq hstI hfnI
          rw [hpiI] at hpi_inst
          exact ⟨htele_ok, hpi_fn, bsI, resI, hstI, hpi_inst⟩
  refine ⟨⟨heF_sh, heF_lvls_lpd, hek_lvls_inv, heF_params_ok, hformer_and_ctors.1,
    hcaps_np, hcaps_clen, hcaps_cat⟩, fun j ru hru => ?_⟩
  set R := T.hrule_typed j ru hru
  obtain ⟨htele_ok, hpi_res, bsI, resI, hstI, hfnI⟩ := hformer_and_ctors.2.2 j ru hru
  have hcvC_lps := (C.hctor_lpd c rc hrc j ru hru).1
  have hcty_lpd := (C.hctor_lpd c rc hrc j ru hru).2
  -- Relate `R.cvC.type.instantiateLevelParams R.cvC.levelParams eF.levels` to `exprInstLevels T.e.ek.levels R.cty`
  have hlv_inst : ExprLvEq (R.cvC.type.instantiateLevelParams R.cvC.levelParams eF.levels)
      (invPosOf (recLevelParams B.obs.bnl B.obs.off) (exprInstLevels T.e.ek.levels R.cty)) := by
    have hwfC := hC.store.wf _ (Ix.Kernel.Semantics.Env.find?_mem R.hfindC)
    have h1_lpd : R.cvC.type.allLevelParamsDefined (List.range T.e.ek.levels.length) = true := by
      rw [T.hek_lvls_len, ← hcvC_lps]; exact hwfC.2.1
    have h := exprLvEq_instantiateLevelParams_vs_invPos_exprInstLevels
      (lpsR := recLevelParams B.obs.bnl B.obs.off) h1_lpd R.hcvC_lvEq
    rwa [T.hek_lvls_len, ← hcvC_lps, hek_lvls_inv] at h
  obtain ⟨bs2, res2, cUs2, hst2, hfn2⟩ := stripPis_exprLvEq_const hlv_inst hstI hfnI
  have hcty_inst_lpd : (exprInstLevels T.e.ek.levels R.cty).allLevelParamsDefined
      ((List.range B.obs.bnl).map (B.obs.off + ·)) = true :=
    lpd_exprInstLevels hek_lvls_shifted (T.hek_lvls_len.symm ▸ hcty_lpd)
  have hcty_inst_eq : shiftExpr B.obs.off (invPosOf (recLevelParams B.obs.bnl B.obs.off)
      (exprInstLevels T.e.ek.levels R.cty)) = exprInstLevels T.e.ek.levels R.cty :=
    shiftExpr_invPosOf_of_shifted B.obs.off_le hcty_inst_lpd
  have hst_ctyI : ∃ bs3 res3 cUs3, (exprInstLevels T.e.ek.levels R.cty).stripPis (R.nPc + R.nFj) = some (bs3, res3) ∧
      res3.getAppFn = .const (Core.keyOf t T.e.paddr) cUs3 := by
    -- `shiftExpr off` preserves `stripPis` and `.getAppFn = .const k _`
    rw [← hcty_inst_eq]
    have hsh_st : ∀ (n : Nat) {e r : KExpr} {bs : List (KExpr × BinderMeta)} {k : KKey} {us : List Level},
        e.stripPis n = some (bs, r) → r.getAppFn = .const k us →
        ∃ bs' r' us', (shiftExpr B.obs.off e).stripPis n = some (bs', r') ∧ r'.getAppFn = .const k us' := by
      intro n
      induction n with
      | zero =>
        intro e r bs k us hs hf
        simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨_, rfl⟩ := hs
        have hfn_sh : ∀ {x : KExpr} {k' : KKey} {us' : List Level},
            x.getAppFn = .const k' us' → (shiftExpr B.obs.off x).getAppFn = .const k' (us'.map (shiftLevel B.obs.off)) := by
          intro x; induction x with
          | app f _ ihf _ => intro k' us' h; exact ihf h
          | const _ _ => intro k' us' h; simp only [Expr.getAppFn, Expr.const.injEq] at h; simp [shiftExpr, Expr.getAppFn, h.1, h.2]
          | _ => intro _ _ h; simp [Expr.getAppFn] at h
        exact ⟨[], _, _, rfl, hfn_sh hf⟩
      | succ n' ih =>
        intro e r bs k us hs hf
        cases e with
        | forallE d b m =>
          simp only [Expr.stripPis] at hs
          cases h1 : b.stripPis n' with
          | none => rw [h1] at hs; cases hs
          | some p =>
            rcases p with ⟨pbs, pbody⟩
            rw [h1] at hs; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
            obtain ⟨_, rfl⟩ := hs
            obtain ⟨pbs', r', us', hs', hf'⟩ := ih h1 hf
            exact ⟨(shiftExpr B.obs.off d, { m with pw := shiftPW B.obs.off m.pw }) :: pbs', r', us',
              by simp [shiftExpr, Expr.stripPis, hs'], hf'⟩
        | _ => simp [Expr.stripPis] at hs
    exact hsh_st (R.nPc + R.nFj) hst2 hfn2
  obtain ⟨bs3, res3, cUs3, hst3, hfn3⟩ := hst_ctyI
  obtain ⟨raw, after, bsA, resA, hpeel_raw, hpeel_m, -, -, hlen_raw, hlen_after⟩ :=
    stripPis_peelForalls_and_peelMotiveParams_const (nP := B.obs.np) (aux := T.e.ek.aux) (sp := T.e.ek.params)
      R.nPc R.nFj 0 hst3 hfn3
  -- `peelCtorParams` = `peelMotiveParams` at both `E₀` and `Ec`
  have hsp_len_ok : T.e.ek.aux = true → 0 + R.nPc ≤ T.e.ek.params.length := by
    intro haux
    have heF_aux : eF.aux = true := by rw [← heF_sh] at haux; exact haux
    have hlen_eF := (heF_params_ok heF_aux).1
    rw [← heF_sh, shiftFlatEntry, List.length_map, hlen_eF, R.hnPc_eq]; omega
  have hpeel_ctor_E₀ : peelCtorParams (ReconView.ofStore t E₀) f0 B.obs.np 0 T.e.ek.aux T.e.ek.params R.nPc 0
      (exprInstLevels T.e.ek.levels R.cty) = some after :=
    Decl.peelCtorParams_eq_peelMotiveParams (fun _ => rfl) R.nPc 0 hsp_len_ok hpeel_m
  have hpeel_ctor_Ec : peelCtorParams (ReconView.ofStore t Ec) B.f B.obs.np 0 T.e.ek.aux T.e.ek.params R.nPc 0
      (exprInstLevels T.e.ek.levels R.cty) = some after :=
    Decl.peelCtorParams_eq_peelMotiveParams (fun _ => rfl) R.nPc 0 hsp_len_ok hpeel_m
  have hj_nctors : j < T.e.pInfo.nctors := T.hpInfo_nctors.symm ▸ (Array.getElem?_eq_some_iff.mp R.hct).1
  -- Extract `fieldsClassify` at `E₀` (fuel `f0`) AND at `Ec` (fuel `B.f`), then equate them via `fieldsClassify_leOn`!
  obtain ⟨pfDoms₀, ri₀, rm₀, pfRet₀, pfNorm₀, hfc_E₀⟩ :=
    extract_fieldsClassify_from_recTypeAt hRty0_E₀ c T.e.ek T.e.pInfo j R.cty after R.nPc
      T.e.ek_at (T.e.ek_addr ▸ T.e.pInfo_at) hj_nctors (by rw [R.hnPc_eq, ← R.hcnp_eq]; exact R.hctor_E₀) hpeel_ctor_E₀
  obtain ⟨pfDoms, ri, rm, pfRet, pfNorm, hfc_Ec⟩ :=
    extract_fieldsClassify_from_recTypeAt hRty0_Ec c T.e.ek T.e.pInfo j R.cty after R.nPc
      T.e.ek_at (T.e.ek_addr ▸ T.hpInfo_Ec) hj_nctors (by rw [R.hnPc_eq, ← R.hcnp_eq]; exact R.hctor_Ec) hpeel_ctor_Ec
  have hfc_eq : (pfDoms₀, ri₀, rm₀, pfRet₀, pfNorm₀) = (pfDoms, ri, rm, pfRet, pfNorm) := by
    have h1 := FamilyRecon.fieldsClassify_leOn hV_le hV_cl₀ (Nat.le_max_left f0 B.f) B.obs.flat 0 after 0 _
      (FamilyRecon.rKeysAt_univ _ _) hfc_E₀
    have h2 := FamilyRecon.fieldsClassify_leOn hV_refl_Ec hV_clEc (Nat.le_max_right f0 B.f) B.obs.flat 0 after 0 _
      (FamilyRecon.rKeysAt_univ _ _) hfc_Ec
    exact Option.some.inj (h1.symm.trans h2)
  simp only [Prod.mk.injEq] at hfc_eq
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hfc_eq
  -- Scoping, `constsResolve`, and shifted `allLevelParamsDefined` on `after`, `pfDoms`, `pfRet`, `pfNorm`
  have hsp_cr_lpd : T.e.ek.aux = true → ∀ s ∈ T.e.ek.params,
      s.constsResolve env = true ∧ s.allLevelParamsDefined ((List.range B.obs.bnl).map (B.obs.off + ·)) = true := by
    intro haux s hs
    have heF_aux : eF.aux = true := by rw [← heF_sh] at haux; exact haux
    rw [← heF_sh] at hs
    obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
    exact ⟨((heF_params_ok heF_aux).2 s₀ hs₀).2.2.2.1, ((heF_params_ok heF_aux).2 s₀ hs₀).2.2.2.2⟩
  have hsp_fv_lb : T.e.ek.aux = true → ∀ s ∈ T.e.ek.params,
      s.hasFvar = false ∧ s.looseBVarsBounded B.obs.np = true := by
    intro haux s hs
    have heF_aux : eF.aux = true := by rw [← heF_sh] at haux; exact haux
    rw [← heF_sh] at hs
    obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
    have hok := (heF_params_ok heF_aux).2 s₀ hs₀
    exact ⟨by rw [shiftExpr_hasFvar]; exact hok.1, by rw [shiftExpr_looseBVarsBounded]; exact hok.2.1⟩
  have hctyI_fv : (exprInstLevels T.e.ek.levels R.cty).hasFvar = false := by
    rw [hasFvar_exprInstLevels]; exact R.hcty_fv
  have hctyI_lb : (exprInstLevels T.e.ek.levels R.cty).looseBVarsBounded B.obs.np = true := by
    rw [looseBVarsBounded_exprInstLevels]
    exact lbb_mono_mrg (Nat.zero_le B.obs.np) R.hcty_lb
  obtain ⟨hafter_cr, hafter_lpd⟩ := peelMotiveParams_lpd_cr hsp_cr_lpd R.nPc 0
    (cr_exprInstLevels T.e.ek.levels R.hcty_cr) hcty_inst_lpd hpeel_m
  have hjn_ok : T.e.ek.aux = false → 0 + R.nPc ≤ B.obs.np := by
    intro haux
    have heF_false : eF.aux = false := by rw [← heF_sh] at haux; exact haux
    rw [Nat.zero_add, R.hnPc_eq, hformer_and_ctors.2.1 heF_false]
  obtain ⟨hafter_fv, hafter_lb⟩ := peelMotiveParams_hasFvar_lbb hsp_fv_lb R.nPc 0 hjn_ok hsp_len_ok hctyI_fv hctyI_lb hpeel_m
  obtain ⟨hds_cr, hret_cr, hns_cr⟩ := fieldsClassify_lpd_cr hUnf_E₀_lpd hafter_cr hafter_lpd hfc_E₀
  obtain ⟨hds_fv, hret_fv, hns_fv⟩ := fieldsClassify_hasFvar_lbb hUnf_E₀_cl hafter_cr hafter_fv (by simpa using hafter_lb) hfc_E₀
  obtain ⟨hpfd_peel, -, hnorm_len, -, -, -, -⟩ := Decl.fieldsClassify_spec 0 hfc_Ec
  have hpfd_nF : pfDoms₀.length = R.nFj := by rw [hpfd_peel, hlen_after]
  exact ⟨{
    raw := raw, after := after, pfDoms := pfDoms₀, ri := ri₀, rm := rm₀, pfRet := pfRet₀, pfNorm := pfNorm₀
    hpeel_raw := hpeel_raw, hpeel_m := hpeel_m, hfc := hfc_Ec
    hpfd_len_raw := by rw [hpfd_nF, hlen_raw]
    hpfd_len_nF := hpfd_nF
    hpfNorm_len := by rw [hnorm_len, hpfd_nF]
    hpfDoms_ok := fun i d hd =>
      let ⟨h1, h2⟩ := hds_fv i d hd
      let ⟨h3, h4⟩ := hds_cr d (List.mem_of_getElem? hd)
      ⟨h1, by simpa using h2, h3, h4⟩
    hpfRet_ok := ⟨hret_fv.1, by simpa [hpfd_nF] using hret_fv.2, hret_cr.1, hret_cr.2⟩
    hpfNorm_ok := fun i nd hnd' =>
      let ⟨h1, h2⟩ := hns_fv i nd hnd'
      let ⟨h3, h4⟩ := hns_cr nd (List.mem_of_getElem? hnd')
      ⟨h1, by simpa using h2, h3, h4⟩
    hctor_teleOk := htele_ok
    hctor_piRes := hpi_res
    hcvC_strip := ⟨bsI, resI, hek_lvls_inv.symm ▸ hstI, hek_lvls_inv.symm ▸ hfnI⟩
  }⟩

/-! ### Helper lemmas for `build_classGens`, `ctors_ok`, and `recs_ok` -/

private theorem flatTotalCtors_eq_sum {V : ReconView} :
    ∀ {es : List FlatEntry} {cs : List (List (ClassCtor .anon))} {tot : Nat},
      flatTotalCtors V es = some tot →
      cs.length = es.length →
      (∀ i (h1 : i < es.length) (h2 : i < cs.length),
        ∃ indD, V.ind (es[i]'h1).addr = some (some indD) ∧ (cs[i]'h2).length = indD.nctors) →
      (cs.map List.length).sum = tot
  | [], [], tot, htot, _, _ => by
    simp only [flatTotalCtors, Option.some.injEq] at htot; exact htot
  | e :: es, xs :: cs, tot, htot, hlen, hmatch => by
    simp only [flatTotalCtors] at htot
    obtain ⟨indD, hind, hxlen⟩ := hmatch 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    simp only [List.getElem_cons_zero] at hind hxlen
    rw [hind] at htot
    cases hr : flatTotalCtors V es with
    | none => rw [hr] at htot; cases htot
    | some tot' =>
      rw [hr] at htot; simp only [Option.map_some, Option.some.injEq] at htot
      have ih := flatTotalCtors_eq_sum hr (Nat.succ.inj hlen) fun i h1 h2 =>
        hmatch (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
      simp only [List.map_cons, List.sum_cons, hxlen, ih, htot]
  | [], _ :: _, _, _, hlen, _ | _ :: _, [], _, _, hlen, _ => by simp at hlen

private theorem ctorsBefore_eq_take_sum {V : ReconView} :
    ∀ {es : List FlatEntry} {cs : List (List (ClassCtor .anon))} (k : Nat) {off : Nat},
      ctorsBefore V es k = some off →
      cs.length = es.length →
      (∀ i (h1 : i < es.length) (h2 : i < cs.length),
        ∃ indD, V.ind (es[i]'h1).addr = some (some indD) ∧ (cs[i]'h2).length = indD.nctors) →
      ((cs.take k).map List.length).sum = off
  | _, _, 0, off, hcb, _, _ => by
    simp only [ctorsBefore, Option.some.injEq] at hcb; exact hcb
  | [], [], _ + 1, off, hcb, _, _ => by simpa [ctorsBefore] using hcb
  | e :: es, xs :: cs, k + 1, off, hcb, hlen, hmatch => by
    simp only [ctorsBefore] at hcb
    obtain ⟨indD, hind, hxlen⟩ := hmatch 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    simp only [List.getElem_cons_zero] at hind hxlen
    rw [hind] at hcb
    cases hr : ctorsBefore V es k with
    | none => rw [hr] at hcb; cases hcb
    | some off' =>
      rw [hr] at hcb; simp only [Option.map_some, Option.some.injEq] at hcb
      have ih := ctorsBefore_eq_take_sum k hr (Nat.succ.inj hlen) fun i h1 h2 =>
        hmatch (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, hxlen, ih, hcb]
  | [], _ :: _, _ + 1, _, _, hlen, _ | _ :: _, [], _ + 1, _, _, hlen, _ => by simp at hlen

private theorem fvarLeavesMatch_instPisWith_mrg {fvs : List KExpr} :
    ∀ {args : List KExpr} {e inst : KExpr},
      (∀ a ∈ args, FvarLeavesMatch fvs a) →
      FvarLeavesMatch fvs e →
      instPisWith args e = some inst →
      FvarLeavesMatch fvs inst
  | [], _, _, _, he, hi => by cases hi; exact he
  | a :: rest, .forallE _ b _, _, ha, he, hi => by
    have hb : FvarLeavesMatch fvs b := fun l hl => he l (by simp [Expr.fvarLeaves, hl])
    exact fvarLeavesMatch_instPisWith_mrg (fun x hx => ha x (List.mem_cons_of_mem _ hx))
      (Decl.fvarLeavesMatch_instantiate1 (ha a (List.mem_cons_self ..)) 0 b hb) hi
  | _ :: _, .bvar _, _, _, _, hi | _ :: _, .fvar _ _, _, _, _, hi | _ :: _, .sort _, _, _, _, hi
  | _ :: _, .const _ _, _, _, _, hi | _ :: _, .app _ _, _, _, _, hi | _ :: _, .lam _ _ _, _, _, _, hi
  | _ :: _, .letE _ _ _ _, _, _, _, hi | _ :: _, .lit _, _, _, _, hi | _ :: _, .proj _ _ _, _, _, _, hi => by
    cases hi

private theorem fvarLeavesMatch_openPisAtFvars_mrg :
    ∀ (n d : Nat) {fvs : List KExpr} {e res : KExpr} {dfvs : List KExpr},
      fvs.length = d →
      FvarLeavesMatch fvs e →
      openPisAtFvars n e d = some (dfvs, res) →
      FvarLeavesMatch (fvs ++ dfvs) res ∧ ∀ v ∈ dfvs, ∃ j ty, v = .fvar j ty ∧ d ≤ j
  | 0, _, fvs, _, _, _, _, he, hop => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
    obtain ⟨rfl, rfl⟩ := hop
    exact ⟨by simpa using he, fun _ h => nomatch h⟩
  | n + 1, d, fvs, .forallE dm bo _, res, dfvs, hlen, he, hop => by
    simp only [openPisAtFvars] at hop
    cases h1 : openPisAtFvars n (bo.instantiate1 (.fvar d dm)) (d + 1) with
    | none => rw [h1] at hop; cases hop
    | some p =>
      rcases p with ⟨rest, r⟩
      rw [h1] at hop; simp only [Option.some.injEq, Prod.mk.injEq] at hop
      obtain ⟨rfl, rfl⟩ := hop
      have hdm : FvarLeavesMatch fvs dm := fun l hl => he l (by simp [Expr.fvarLeaves, hl])
      have hbo : FvarLeavesMatch fvs bo := fun l hl => he l (by simp [Expr.fvarLeaves, hl])
      have hfv_d : FvarLeavesMatch (fvs ++ [.fvar d dm]) (.fvar d dm) := by
        intro l hl
        simp only [Expr.fvarLeaves, List.mem_cons] at hl
        rcases hl with rfl | hl
        · refine ⟨.fvar d dm, ?_, rfl⟩
          rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]; rfl
        · exact Decl.fvarLeavesMatch_append_right hdm l hl
      have hinst : FvarLeavesMatch (fvs ++ [.fvar d dm]) (bo.instantiate1 (.fvar d dm)) :=
        Decl.fvarLeavesMatch_instantiate1 hfv_d 0 bo (Decl.fvarLeavesMatch_append_right hbo)
      obtain ⟨hres, hrest⟩ := fvarLeavesMatch_openPisAtFvars_mrg n (d + 1) (by simp [hlen]) hinst h1
      refine ⟨by simpa [List.append_assoc] using hres, fun v hv => ?_⟩
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact ⟨d, dm, rfl, Nat.le_refl d⟩
      · obtain ⟨j, ty, rfl, hge⟩ := hrest v hv'; exact ⟨j, ty, rfl, by omega⟩
  | _ + 1, _, _, .bvar _, _, _, _, _, hop | _ + 1, _, _, .fvar _ _, _, _, _, _, hop
  | _ + 1, _, _, .sort _, _, _, _, _, hop | _ + 1, _, _, .const _ _, _, _, _, _, hop
  | _ + 1, _, _, .app _ _, _, _, _, _, hop | _ + 1, _, _, .lam _ _ _, _, _, _, _, hop
  | _ + 1, _, _, .letE _ _ _ _, _, _, _, _, hop | _ + 1, _, _, .lit _, _, _, _, _, hop
  | _ + 1, _, _, .proj _ _ _, _, _, _, _, hop => by simp [openPisAtFvars] at hop

private theorem fvarLeaves_getAppArgs_sub {e a : KExpr} (ha : a ∈ e.getAppArgs) :
    ∀ l ∈ a.fvarLeaves, l ∈ e.fvarLeaves := by
  induction e with
  | app f arg ihf _ =>
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at ha
    intro l hl
    simp only [Expr.fvarLeaves, List.mem_append]
    rcases ha with ha | rfl
    · exact Or.inl (ihf ha l hl)
    · exact Or.inr hl
  | _ => simp [Expr.getAppArgs] at ha

private theorem take_params_eq_of_exprLvEq_flm {nP : Nat}
    {params₁ params₂ dfvs₂ : List KExpr} {dres₁ dres₂ : KExpr}
    (hlen1 : params₁.length = nP) (hlen2 : params₂.length = nP)
    (hp1 : ∀ p < nP, ∃ d, params₁[p]? = some (.fvar p d))
    (hp2 : ∀ p < nP, ∃ d, params₂[p]? = some (.fvar p d))
    (hdfvs : ∀ v ∈ dfvs₂, ∃ j ty, v = .fvar j ty ∧ nP ≤ j)
    (hflm : FvarLeavesMatch (params₂ ++ dfvs₂) dres₂)
    (hlv : ExprLvEq dres₁ dres₂)
    (htake1 : dres₁.getAppArgs.take nP = params₁) :
    dres₂.getAppArgs.take nP = params₂ := by
  have hargs := exprLvEq_getAppArgs hlv
  have hlen_a : dres₁.getAppArgs.length = dres₂.getAppArgs.length := hargs.length_eq
  have hlen_t1 : (dres₁.getAppArgs.take nP).length = nP := by rw [htake1, hlen1]
  have hnP_le : nP ≤ dres₁.getAppArgs.length := by rw [List.length_take] at hlen_t1; omega
  apply List.ext_getElem
  · rw [List.length_take, hlen2, Nat.min_eq_left (by omega)]
  · intro p hp1' hp2'
    have hp : p < nP := by rwa [hlen2] at hp2'
    have hp_a1 : p < dres₁.getAppArgs.length := Nat.lt_of_lt_of_le hp hnP_le
    have hp_a2 : p < dres₂.getAppArgs.length := hlen_a ▸ hp_a1
    obtain ⟨d₁, hd₁⟩ := hp1 p hp
    obtain ⟨d₂, hd₂⟩ := hp2 p hp
    have hget1 : dres₁.getAppArgs[p]'hp_a1 = .fvar p d₁ := by
      have h1 : (dres₁.getAppArgs.take nP)[p]? = some (.fvar p d₁) := by rw [htake1]; exact hd₁
      rw [List.getElem?_take_of_lt hp, List.getElem?_eq_getElem hp_a1] at h1
      exact Option.some.inj h1
    have hlv_p : ExprLvEq (dres₁.getAppArgs[p]'hp_a1) (dres₂.getAppArgs[p]'hp_a2) := by
      have hget_f2 : ∀ {l₁ l₂ : List KExpr}, List.Forall₂ ExprLvEq l₁ l₂ →
          ∀ (i : Nat) (h1 : i < l₁.length) (h2 : i < l₂.length), ExprLvEq (l₁[i]'h1) (l₂[i]'h2) := by
        intro l₁ l₂ hf; induction hf with
        | nil => intro _ h1; cases h1
        | cons hhd _ ih =>
          intro i h1 h2
          cases i with
          | zero => exact hhd
          | succ i' => exact ih i' (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
      exact hget_f2 hargs p hp_a1 hp_a2
    rw [hget1] at hlv_p
    cases hget2 : dres₂.getAppArgs[p]'hp_a2 with
    | fvar q ty =>
      rw [hget2] at hlv_p
      cases hlv_p
      have hmem_leaf : (p, ty) ∈ dres₂.fvarLeaves :=
        fvarLeaves_getAppArgs_sub (hget2 ▸ List.getElem_mem hp_a2) (p, ty) (by simp [Expr.fvarLeaves])
      obtain ⟨fv, hfv_get, hty_eq⟩ := hflm (p, ty) hmem_leaf
      rw [List.getElem?_append_left (hlen2.symm ▸ hp), hd₂] at hfv_get
      injection hfv_get with hfv_eq; subst hfv_eq
      have hty_d2 : ty = d₂ := hty_eq
      subst hty_d2
      simp only [List.getElem_take, hget2]
      exact (Option.some.inj ((List.getElem?_eq_getElem hp2').symm.trans hd₂)).symm
    | _ => rw [hget2] at hlv_p; cases hlv_p

private theorem stripPis_wrapForalls_mrg (elim : Level) :
    ∀ (ds : List KExpr) (body : KExpr),
      ∃ bs, (wrapForalls body ds elim).stripPis ds.length = some (bs, body)
  | [], body => ⟨[], rfl⟩
  | d :: ds, body => by
    obtain ⟨bs, hb⟩ := stripPis_wrapForalls_mrg elim ds body
    refine ⟨(d, Core.bmeta elim) :: bs, ?_⟩
    change (Expr.forallE d (wrapForalls body ds elim) (Core.bmeta elim)).stripPis (ds.length + 1) = _
    rw [Expr.stripPis, hb]; rfl

private theorem getAppFn_mkAppN_mrg :
    ∀ (args : List KExpr) (head : KExpr), (head.mkAppN args).getAppFn = head.getAppFn
  | [], _ => rfl
  | a :: rest, head => getAppFn_mkAppN_mrg rest (.app head a)

private theorem getAppArgs_mkAppN_mrg :
    ∀ (args : List KExpr) (head : KExpr), (head.mkAppN args).getAppArgs = head.getAppArgs ++ args
  | [], head => by simp [Expr.mkAppN]
  | a :: rest, head => by
    simp only [Expr.mkAppN, getAppArgs_mkAppN_mrg rest (.app head a), Expr.getAppArgs, List.append_assoc,
      List.cons_append, List.nil_append]

private theorem appBVarsDec_getAppFn (n start : Nat) (head : KExpr) :
    (FamilyRecon.appBVarsDec head n start).getAppFn = head.getAppFn := by
  rw [FamilyRecon.appBVarsDec, Decl.appSpine_eq_mkAppN, getAppFn_mkAppN_mrg]

private theorem appBVarsDec_getAppArgs (n start : Nat) (head : KExpr) :
    (FamilyRecon.appBVarsDec head n start).getAppArgs =
      head.getAppArgs ++ (List.range n).map fun i => Expr.bvar (start - i) := by
  rw [FamilyRecon.appBVarsDec, Decl.appSpine_eq_mkAppN, getAppArgs_mkAppN_mrg]

private theorem appBVarsDown_getAppFn (n : Nat) (head : KExpr) :
    (FamilyRecon.appBVarsDown head n).getAppFn = head.getAppFn := by
  rw [FamilyRecon.appBVarsDown, Decl.appSpine_eq_mkAppN, getAppFn_mkAppN_mrg]

private theorem appBVarsDown_getAppArgs (n : Nat) (head : KExpr) :
    (FamilyRecon.appBVarsDown head n).getAppArgs =
      head.getAppArgs ++ (List.range n).map fun i => Expr.bvar (n - 1 - i) := by
  rw [FamilyRecon.appBVarsDown, Decl.appSpine_eq_mkAppN, getAppArgs_mkAppN_mrg]

private theorem recTypeAt_aux_false_major {V : ReconView} {f off nP k : Nat}
    {es : List FlatEntry} {ek : FlatEntry} {self : IndData} {Rty : KExpr} {nMin : Nat}
    (hek : es[k]? = some ek) (hself : V.ind ek.addr = some (some self))
    (haux : ek.aux = false)
    (hRty : recTypeAt V f es off nP k = some Rty)
    (hpd_len_ok : ∀ e0 prim paramDoms rest,
      es[0]? = some e0 → V.ind e0.addr = some (some prim) →
      collectDoms V f nP (exprInstLevels ((List.range prim.nl).map fun i => Level.param (off + i)) prim.ty) =
        some (paramDoms, rest) →
      paramDoms.length = nP)
    (hidx_len_ok : ∀ selfAfter idxRaw rest,
      peelMotiveParams nP ek.aux ek.params self.np 0 (exprInstLevels ek.levels self.ty) = some selfAfter →
      collectDoms V f self.ni selfAfter = some (idxRaw, rest) →
      idxRaw.length = self.ni)
    (hmin_len : ∀ fop minDoms, flatOwnParams V es = some fop →
      allMinors V f es fop nP es.length nP (elimLevel off) es 0 0 = some minDoms →
      minDoms.length = nMin) :
    ∃ bs dom body bm,
      Rty.stripPis (nP + es.length + nMin + self.ni) = some (bs, .forallE dom body bm) ∧
      dom.getAppFn = .const (V.key ek.addr) ek.levels ∧
      dom.getAppArgs.take nP = (List.range nP).map fun p => Expr.bvar (nP + es.length + nMin + self.ni - 1 - p) := by
  unfold recTypeAt at hRty
  cases he0 : es[0]? with
  | none => rw [he0] at hRty; cases hRty
  | some e0 =>
    rw [he0, hek] at hRty; dsimp only at hRty
    cases hprim : V.ind e0.addr with
    | none => rw [hprim] at hRty; cases hRty
    | some opt0 =>
      cases opt0 with
      | none => rw [hprim] at hRty; cases hRty
      | some prim =>
        rw [hprim, hself] at hRty; dsimp only at hRty
        cases hcolP : collectDoms V f nP (exprInstLevels ((List.range prim.nl).map fun i => Level.param (off + i)) prim.ty) with
        | none => rw [hcolP] at hRty; cases hRty
        | some pP =>
          rcases pP with ⟨paramDoms, rest0⟩
          rw [hcolP] at hRty; dsimp only at hRty
          cases hmot : allMotives V f (elimLevel off) nP es 0 with
          | none => rw [hmot] at hRty; cases hRty
          | some motDoms =>
            cases hfop : flatOwnParams V es with
            | none => rw [hmot, hfop] at hRty; cases hRty
            | some fop =>
              rw [hmot, hfop] at hRty; dsimp only at hRty
              cases hmin : allMinors V f es fop nP es.length nP (elimLevel off) es 0 0 with
              | none => rw [hmin] at hRty; cases hRty
              | some minDoms =>
                rw [hmin] at hRty; dsimp only at hRty
                cases hpS : peelMotiveParams nP ek.aux ek.params self.np 0 (exprInstLevels ek.levels self.ty) with
                | none => rw [hpS] at hRty; cases hRty
                | some selfAfter =>
                  rw [hpS] at hRty; dsimp only at hRty
                  cases hcolI : collectDoms V f self.ni selfAfter with
                  | none => rw [hcolI] at hRty; cases hRty
                  | some pI =>
                    rcases pI with ⟨idxRaw, restI⟩
                    rw [hcolI] at hRty; simp only [Option.some.injEq] at hRty
                    have hpd_len : paramDoms.length = nP := hpd_len_ok e0 prim paramDoms rest0 he0 hprim hcolP
                    have hmot_len : motDoms.length = es.length := (Decl.allMotives_spec es 0 hmot).1
                    have hmin_eq : minDoms.length = nMin := hmin_len fop minDoms hfop hmin
                    have hidx_len : (FamilyRecon.liftIndices idxRaw (es.length + minDoms.length)).length = self.ni := by
                      have h1 := hidx_len_ok selfAfter idxRaw restI hpS hcolI
                      have hli : ∀ l s, (FamilyRecon.liftIndices l s).length = l.length := by
                        intro l; induction l with | nil => intro _; rfl | cons _ tl ih => intro s; simp [FamilyRecon.liftIndices, ih]
                      rw [hli, h1]
                    have hwf_app : ∀ (ds₁ ds₂ : List KExpr) (b : KExpr),
                        wrapForalls (wrapForalls b ds₂ (elimLevel off)) ds₁ (elimLevel off) =
                          wrapForalls b (ds₁ ++ ds₂) (elimLevel off) := by
                      intro ds₁ ds₂ b; induction ds₁ with
                      | nil => rfl | cons _ tl ih => simp [wrapForalls, ih]
                    rw [← hRty, hwf_app, hwf_app, hwf_app, haux]
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    let allDs := ((paramDoms ++ motDoms) ++ minDoms) ++ FamilyRecon.liftIndices idxRaw (es.length + minDoms.length)
                    have hall_len : allDs.length = nP + es.length + nMin + self.ni := by
                      show (((paramDoms ++ motDoms) ++ minDoms) ++
                        FamilyRecon.liftIndices idxRaw (es.length + minDoms.length)).length = _
                      rw [List.length_append, List.length_append, List.length_append,
                        hpd_len, hmot_len, hidx_len, hmin_eq]
                    let bodyE := Expr.forallE
                      (FamilyRecon.appBVarsDown
                        (FamilyRecon.appBVarsDec (Expr.const (V.key ek.addr) ek.levels) nP
                          (nP + es.length + minDoms.length + self.ni - 1))
                        self.ni)
                      (Expr.app
                        (FamilyRecon.conclIndices (Expr.bvar (nP + es.length + minDoms.length + self.ni - (nP + k))) self.ni)
                        (Expr.bvar 0))
                      (Core.bmeta (elimLevel off))
                    obtain ⟨bs, hbs⟩ := stripPis_wrapForalls_mrg (elimLevel off) allDs bodyE
                    rw [hall_len] at hbs
                    refine ⟨bs, _, _, _, hbs, ?_, ?_⟩
                    · rw [appBVarsDown_getAppFn, appBVarsDec_getAppFn]; rfl
                    · rw [appBVarsDown_getAppArgs, appBVarsDec_getAppArgs]
                      simp only [Expr.getAppArgs, List.nil_append]
                      rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp), hmin_eq]

private structure ClassGenEntry where
  ci_r : TargetMajor .anon
  ci_e : TargetMajor .anon
  ft_r : KExpr
  ft_e : KExpr
  cs_r : List (ClassCtor .anon)
  cs_e : List (ClassCtor .anon)

/-- Parameterized two-`ClassGen` builder (`g_recon` and `g_env`) for any valid `effNormFn`. -/
private theorem build_classGens {L : Env .anon → NativeFam .anon → Prop}
    {calls : List (Call F)} {t : Ix.Kernel.RoleTable}
    {E₀ R_use Ec : Ixon.Env} {lim : Option Nat}
    {env : Env .anon} {Reg : NativeFam .anon → Prop}
    {rb : _root_.Address} {crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    (B : ModeledRecsObsBundle calls t E₀ R_use Ec env rb crb rs lim)
    (C : ModeledRecsCertBundle calls t E₀ R_use Ec env rb crb rs lim B)
    (htwf : t.wf = true)
    (hC : FoldClauseWith.{u} L t Ec lim env Reg)
    (hfr : FamRecRecord E₀ rb crb rs)
    (hmeta : ∀ (c : Nat) (rc : Ixon.Recursor) (hrc : rs[c]? = some (.recr rc)),
      let hc : c < rs.size := (Array.getElem?_eq_some_iff.mp hrc).1
      let T := B.entries c rc hrc
      let eF := C.cert.derivedF[c]'(by have := B.obs.flat_len; rw [C.hflat_eq, List.length_map] at this; exact this ▸ hc)
      FlatEntryMeta t E₀ Ec env B.ib B.msB B.obs.flat B.f B.obs.np B.obs.bnl B.obs.off
        T.e.ek eF T.e.paddr T.e.pInfo T.cvM T.capsM c)
    (hclsD : ∀ (c : Nat) (rc : Ixon.Recursor) (hrc : rs[c]? = some (.recr rc))
      (j : Nat) (ru : Ixon.RecursorRule) (hru : rc.rules[j]? = some ru),
      let T := B.entries c rc hrc
      let R := T.hrule_typed j ru hru
      CtorClassifyData t E₀ Ec env B.obs.flat B.f B.obs.np B.obs.bnl B.obs.off
        T.e.ek T.e.paddr T.e.pInfo j R.cvC R.cty R.nPc R.nFj)
    (effNormFn : ∀ (c : Nat) (rc : Ixon.Recursor) (hrc : rs[c]? = some (.recr rc))
      (j : Nat) (ru : Ixon.RecursorRule) (hru : rc.rules[j]? = some ru), List KExpr)
    (heff_ok : ∀ (c : Nat) (rc : Ixon.Recursor) (hrc : rs[c]? = some (.recr rc))
      (j : Nat) (ru : Ixon.RecursorRule) (hru : rc.rules[j]? = some ru),
      let D := hclsD c rc hrc j ru hru
      let en := effNormFn c rc hrc j ru hru
      en.length = D.pfNorm.length ∧
      ∀ (i : Nat) (nd ed : KExpr), D.pfNorm[i]? = some nd → en[i]? = some ed →
        ed.hasFvar = false ∧ ed.looseBVarsBounded (B.obs.np + i) = true ∧
        ed.constsResolve env = true ∧
        ed.allLevelParamsDefined ((List.range B.obs.bnl).map (B.obs.off + ·)) = true ∧
        ((isRecField (ReconView.ofStore t Ec) B.obs.flat i nd).isSome = true → ed = nd)) :
    Nonempty (BuiltClassGens calls t E₀ R_use Ec env rb crb rs lim B C hclsD effNormFn) := by
  have derLen : C.cert.derivedF.length = rs.size := by
    have := B.obs.flat_len; rw [C.hflat_eq, List.length_map] at this; exact this
  set V := ReconView.ofStore t Ec
  set lpsR := recLevelParams B.obs.bnl B.obs.off
  set elimLv := invPosLevel lpsR (elimLevel B.obs.off)
  -- Helper to extract `rc` for any `c < rs.size`
  have hrc_of_lt : ∀ c (hc : c < rs.size), ∃ rc, rs[c]? = some (.recr rc) := fun c hc => by
    obtain ⟨rc, hrc⟩ := hfr.recrs (rs[c]'hc) (by simp)
    exact ⟨rc, by rw [Array.getElem?_eq_getElem hc, hrc]⟩
  -- Member 0 for opening `fvsP_recon` and `C.cert.fvsP`
  have hrs_pos : 0 < rs.size := by have := B.obs.rs_gt_one; omega
  obtain ⟨rc0, hrc0⟩ := hrc_of_lt 0 hrs_pos
  set T0 := B.entries 0 rc0 hrc0
  set eF0 := C.cert.derivedF[0]'(derLen ▸ hrs_pos)
  set M0 := hmeta 0 rc0 hrc0
  obtain ⟨ind0, hmsB0, hnp0, hbnl0, _⟩ := C.cert.ms_indc 0 C.cert.ms_pos
  obtain ⟨ek0_o, hek0_o, -, -, hek0_addr, hek0_lvls⟩ := B.obs.flat_orig_at 0 ind0 hmsB0
  have hek0_eq : ek0_o = T0.e.ek := Option.some.inj (hek0_o.symm.trans T0.e.ek_at)
  have hpaddr0 : T0.e.paddr = Core.iprjAddr B.ib 0 := by
    rw [← T0.e.ek_addr, ← hek0_eq, hek0_addr, LoadedReads.memberAddr_indc]
  have hwfM0 := hC.store.wf _ (Ix.Kernel.Semantics.Env.find?_mem T0.hfindM)
  obtain ⟨rest0_env, hop0_env⟩ := C.cert.fvsP_open T0.cvM T0.capsM (hpaddr0 ▸ T0.hfindM)
  have hT0_nl : T0.e.pInfo.nl = B.obs.bnl := by
    have h1 : T0.e.ek.levels.length = T0.e.pInfo.nl := T0.hek_lvls_len
    have h2 : T0.e.ek.levels.length = ind0.lvls.toNat := by rw [← hek0_eq, hek0_lvls]; simp
    have h3 : ind0.lvls.toNat = B.obs.bnl := hbnl0.trans C.hbnl_eq
    omega
  have heF0_lvls : eF0.levels = (List.range B.obs.bnl).map .param := by
    rw [← M0.hek_lvls_inv, ← hek0_eq, hek0_lvls, hbnl0.trans C.hbnl_eq, List.map_map]
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
    exact invPosLevel_blockParam B.obs.off_le (by simpa using hi1)
  have hT0_self : T0.cvM.type.instantiateLevelParams T0.cvM.levelParams eF0.levels = T0.cvM.type := by
    rw [T0.hcvM_lps, hT0_nl, heF0_lvls]; exact Expr.instantiateLevelParams_self _ _
  have hlv0 : ExprLvEq T0.cvM.type (invPosOf lpsR (exprInstLevels T0.e.ek.levels T0.e.pInfo.ty)) := by
    have h1_lpd : T0.cvM.type.allLevelParamsDefined (List.range T0.e.ek.levels.length) = true := by
      rw [T0.hek_lvls_len, ← T0.hcvM_lps]; exact hwfM0.2.1
    have h := exprLvEq_instantiateLevelParams_vs_invPos_exprInstLevels (lpsR := lpsR) h1_lpd T0.hcvM_lvEq
    rwa [T0.hek_lvls_len, ← T0.hcvM_lps, M0.hek_lvls_inv, hT0_self] at h
  obtain ⟨fvsP_recon, rest0_recon, hop0_recon, hfvsP_len, hfvsP_at, -⟩ :=
    exprLvEq_openPisAtFvars hlv0 (C.hnp_eq ▸ hop0_env)
  have hfvsP_f2 : List.Forall₂ ExprLvEq fvsP_recon C.cert.fvsP := by
    rw [forall₂_iff_getElem_mrg]
    refine ⟨hfvsP_len.symm, fun i hi1 hi2 => ?_⟩
    obtain ⟨he1, he2, hty⟩ := hfvsP_at i _ _ (List.getElem?_eq_getElem hi2) (List.getElem?_eq_getElem hi1)
    rw [he2, he1]; exact ExprLvEq.fvar hty.symm
  have hfvsP_recon_len : fvsP_recon.length = B.obs.np := by
    rw [hfvsP_f2.length_eq, C.cert.fvsP_len, C.hnp_eq]
  have hfvsP_env_len : C.cert.fvsP.length = B.obs.np := by rw [C.cert.fvsP_len, C.hnp_eq]
  have hprim_fv : (exprInstLevels T0.e.ek.levels T0.e.pInfo.ty).hasFvar = false := by
    rw [hasFvar_exprInstLevels]
    exact (exprEqPW_hasFvar (exprLvEq_to_exprEqPW T0.hcvM_lvEq)).symm.trans hwfM0.1
  have hprim_lb : (exprInstLevels T0.e.ek.levels T0.e.pInfo.ty).looseBVarsBounded 0 = true := by
    rw [looseBVarsBounded_exprInstLevels]
    exact (exprEqPW_looseBVarsBounded (exprLvEq_to_exprEqPW T0.hcvM_lvEq) 0).symm.trans hwfM0.2.2.2.1
  obtain ⟨_, hrecon_p_props⟩ := openPisAtFvars_params_props B.obs.np 0
    (Decl.fvarsBelow_of_hasFvar_false _ (by rw [Decl.invPosOf_hasFvar]; exact hprim_fv))
    (by rw [Decl.invPosOf_looseBVarsBounded]; exact hprim_lb) hop0_recon
  obtain ⟨_, henv_p_props⟩ := openPisAtFvars_params_props B.obs.np 0
    (Decl.fvarsBelow_of_hasFvar_false _ hwfM0.1) hwfM0.2.2.2.1 (C.hnp_eq ▸ hop0_env)
  have hrecon_params_flm : ∀ p ∈ fvsP_recon, FvarLeavesMatch fvsP_recon p :=
    Decl.openPisAtFvars_params_fvarLeavesMatch (by rw [Decl.invPosOf_hasFvar]; exact hprim_fv) hop0_recon
  have henv_params_flm : ∀ p ∈ C.cert.fvsP, FvarLeavesMatch C.cert.fvsP p :=
    Decl.openPisAtFvars_params_fvarLeavesMatch hwfM0.1 (C.hnp_eq ▸ hop0_env)
  -- Per-class and per-ctor deterministic data via single-level `Classical.choose`
  have hbuild_c : ∀ (c : Nat) (hc : c < rs.size),
      ∃ (p : ClassGenEntry),
      ∀ (rc : Ixon.Recursor) (hrc : rs[c]? = some (.recr rc)),
        let T := B.entries c rc hrc
        let eF := C.cert.derivedF[c]'(derLen ▸ hc)
        p.ci_r = TargetMajor.mk (Core.keyOf t T.e.paddr) eF.levels
          (if eF.aux then T.e.ek.params.map (fun s => substBVars fvsP_recon 0 (invPosOf lpsR s)) else fvsP_recon)
          T.e.pInfo.np T.e.pInfo.ni
          (List.ofFn fun j : Fin rc.rules.size =>
            let hru : rc.rules[j.1]? = some (rc.rules[j.1]'j.2) := Array.getElem?_eq_getElem j.2
            let R := T.hrule_typed j.1 (rc.rules[j.1]'j.2) hru
            (R.cvC, R.nFj))
          (if c < B.msB.size then some c else none) fvsP_recon [] ∧
        p.ci_e = { p.ci_r with
                   ds := if eF.aux then eF.params.map (substBVars C.cert.fvsP 0) else C.cert.fvsP,
                   pfvs := C.cert.fvsP } ∧
        p.ft_r = invPosOf lpsR (exprInstLevels T.e.ek.levels T.e.pInfo.ty) ∧
        p.ft_e = T.cvM.type.instantiateLevelParams T.cvM.levelParams eF.levels ∧
        ExprLvEq p.ft_r p.ft_e ∧
        List.Forall₂ ExprLvEq p.ci_r.ds p.ci_e.ds ∧
        p.cs_r.length = rc.rules.size ∧ p.cs_e.length = rc.rules.size ∧
        ∀ (j : Nat) (ru : Ixon.RecursorRule) (hru : rc.rules[j]? = some ru),
          let R := T.hrule_typed j ru hru
          let D := hclsD c rc hrc j ru hru
          let en := effNormFn c rc hrc j ru hru
          ∃ x_r x_e,
            p.cs_r[j]? = some x_r ∧ p.cs_e[j]? = some x_e ∧
            x_r.cv = ⟨R.cvC.name, [], invPosOf lpsR (exprInstLevels T.e.ek.levels R.cty)⟩ ∧
            x_e.cv = R.cvC ∧
            x_r.nF = R.nFj ∧ x_e.nF = R.nFj ∧
            x_r.kinds = kindsOfFields V B.obs.flat 0 D.pfNorm ∧ x_e.kinds = x_r.kinds ∧
            instPisWith p.ci_r.ds (targetCtorAt p.ci_r x_r.cv) = some x_r.tyD ∧
            instPisWith p.ci_e.ds (targetCtorAt p.ci_e x_e.cv) = some x_e.tyD ∧
            targetCtorAt p.ci_e R.cvC = R.cvC.type.instantiateLevelParams R.cvC.levelParams eF.levels ∧
            ExprLvEq x_r.tyD x_e.tyD ∧
            x_r.tyN = wrapForalls (substBVars fvsP_recon R.nFj (invPosOf lpsR D.pfRet))
              (en.zipIdx.map fun p => substBVars fvsP_recon p.2 (invPosOf lpsR p.1)) elimLv ∧
            x_e.tyN = wrapForalls (substBVars C.cert.fvsP R.nFj (invPosOf lpsR D.pfRet))
              (en.zipIdx.map fun p => substBVars C.cert.fvsP p.2 (invPosOf lpsR p.1)) elimLv ∧
            ExprLvEq x_r.tyN x_e.tyN := by
    intro c hc
    obtain ⟨rc, hrc⟩ := hrc_of_lt c hc
    set T := B.entries c rc hrc
    set eF := C.cert.derivedF[c]'(derLen ▸ hc)
    set M := hmeta c rc hrc
    set ds_r : List KExpr := if eF.aux then T.e.ek.params.map (fun s => substBVars fvsP_recon 0 (invPosOf lpsR s)) else fvsP_recon
    set ds_e : List KExpr := if eF.aux then eF.params.map (substBVars C.cert.fvsP 0) else C.cert.fvsP
    set ctors_c : List (ConstantVal .anon × Nat) := List.ofFn fun j : Fin rc.rules.size =>
      let hru : rc.rules[j.1]? = some (rc.rules[j.1]'j.2) := Array.getElem?_eq_getElem j.2
      let R := T.hrule_typed j.1 (rc.rules[j.1]'j.2) hru
      (R.cvC, R.nFj)
    set ci_r : TargetMajor .anon := TargetMajor.mk (Core.keyOf t T.e.paddr) eF.levels ds_r
      T.e.pInfo.np T.e.pInfo.ni ctors_c (if c < B.msB.size then some c else none) fvsP_recon []
    set ci_e : TargetMajor .anon := TargetMajor.mk (Core.keyOf t T.e.paddr) eF.levels ds_e
      T.e.pInfo.np T.e.pInfo.ni ctors_c (if c < B.msB.size then some c else none) C.cert.fvsP []
    set ft_r := invPosOf lpsR (exprInstLevels T.e.ek.levels T.e.pInfo.ty)
    set ft_e := T.cvM.type.instantiateLevelParams T.cvM.levelParams eF.levels
    have hft_lv : ExprLvEq ft_r ft_e := by
      have hwfM := hC.store.wf _ (Ix.Kernel.Semantics.Env.find?_mem T.hfindM)
      have h1_lpd : T.cvM.type.allLevelParamsDefined (List.range T.e.ek.levels.length) = true := by
        rw [T.hek_lvls_len, ← T.hcvM_lps]; exact hwfM.2.1
      have h := exprLvEq_instantiateLevelParams_vs_invPos_exprInstLevels (lpsR := lpsR) h1_lpd T.hcvM_lvEq
      rw [T.hek_lvls_len, ← T.hcvM_lps, M.hek_lvls_inv] at h
      exact h.symm
    have hds_f2 : List.Forall₂ ExprLvEq ds_r ds_e := by
      cases haux : eF.aux with
      | false => simp only [ds_r, ds_e, haux, Bool.false_eq_true, ↓reduceIte]; exact hfvsP_f2
      | true =>
        simp only [ds_r, ds_e, haux, ↓reduceIte]
        have hek_p : T.e.ek.params = eF.params.map (shiftExpr B.obs.off) := by rw [← M.heF_at]; rfl
        rw [hek_p, List.map_map]
        have hpar_ok := M.heF_params_ok haux
        rw [forall₂_iff_getElem_mrg]
        refine ⟨by simp, fun i hi1 hi2 => ?_⟩
        simp only [List.getElem_map, Function.comp_apply]
        have hs_lpd := (hpar_ok.2 _ (List.getElem_mem (by simpa using hi2))).2.2.1
        rw [invPosOf_shift_eq B.obs.off_le hs_lpd]
        exact exprLvEq_substBVars hfvsP_f2 0 _
    have hds_e_len : ds_e.length = T.e.pInfo.np := by
      cases haux : eF.aux with
      | false =>
        simp only [ds_e, haux, Bool.false_eq_true, ↓reduceIte, hfvsP_env_len]
        have hc_os : c < B.obs.os.length :=
          (B.obs.flat_aux_iff c T.e.ek T.e.ek_at).mp (by rw [← M.heF_at]; exact haux)
        have hc_msB : c < B.msB.size := B.obs.os_len ▸ hc_os
        obtain ⟨indc, hmsBc, hnp_c, _, _⟩ := C.cert.ms_indc c hc_msB
        obtain ⟨ek_o, hek_o, -, -, hek_o_addr, -⟩ := B.obs.flat_orig_at c indc hmsBc
        have hp_c : T.e.paddr = Core.iprjAddr B.ib c := by
          rw [← T.e.ek_addr, ← Option.some.inj (hek_o.symm.trans T.e.ek_at), hek_o_addr, LoadedReads.memberAddr_indc]
        have hmc : recordOf B.obs.R' (Core.iprjAddr B.ib c) = some (memberProjection B.ib c (.indc indc)) := by
          have hcibR' := Typing.held_of_agree B.obs.R'_agree (B.obs.R'_held_mono B.ib B.hib_held) B.hcib₀
          simpa [LoadedReads.memberAddr_indc] using
            (B.obs.R'_usedClosed.2 B.ib B.cib B.msB hcibR' B.hmsB c (.indc indc) hmsBc).1
        have hcm_eq : T.cm = memberProjection B.ib c (.indc indc) :=
          (B.obs.R'_agree _ _ _ hmc (hp_c ▸ T.hcm₀)).symm
        have hcm_i := congrArg Ixon.Constant.info hcm_eq
        rw [T.hcm_info] at hcm_i
        have hip_eq : T.ip = ⟨c.toUInt64, B.ib⟩ := Ixon.ConstantInfo.iPrj.inj hcm_i
        have hc_u64 : c.toUInt64.toNat = c := UInt64.toNat_ofNat_of_lt (by change c < 2 ^ 64; have := B.obs.msB_lt; omega)
        have hcb₀' : recordOf E₀ B.ib = some T.cbM := by have h := T.hcbM₀; rwa [T.hblk_eq, hip_eq] at h
        have hcb_eq : T.cbM = B.cib := Option.some.inj (hcb₀'.symm.trans B.hcib₀)
        have hms_eq : T.msM = B.msB := Ixon.ConstantInfo.muts.inj ((hcb_eq ▸ T.hcbM_muts).symm.trans B.hmsB)
        have hind_eq : T.indM = indc := Ixon.MutConst.indc.inj (Option.some.inj ((hms_eq ▸ (by rw [T.hidx_eq, hip_eq, hc_u64] : T.e.pInfo.idx = c) ▸ T.hmsM_at).symm.trans hmsBc))
        rw [T.hpInfo_np, hind_eq, hnp_c, C.hnp_eq]
      | true => simp only [ds_e, haux, ↓reduceIte, List.length_map]; exact (M.heF_params_ok haux).1
    have hctor_pair : ∀ j (hj : j < rc.rules.size),
        let hru : rc.rules[j]? = some (rc.rules[j]'hj) := Array.getElem?_eq_getElem hj
        let R := T.hrule_typed j (rc.rules[j]'hj) hru
        let D := hclsD c rc hrc j (rc.rules[j]'hj) hru
        let en := effNormFn c rc hrc j (rc.rules[j]'hj) hru
        ∃ xp : ClassCtor .anon × ClassCtor .anon,
          xp.1.cv = ⟨R.cvC.name, [], invPosOf lpsR (exprInstLevels T.e.ek.levels R.cty)⟩ ∧
          xp.2.cv = R.cvC ∧
          xp.1.nF = R.nFj ∧ xp.2.nF = R.nFj ∧
          xp.1.kinds = kindsOfFields V B.obs.flat 0 D.pfNorm ∧ xp.2.kinds = xp.1.kinds ∧
          instPisWith ci_r.ds (targetCtorAt ci_r xp.1.cv) = some xp.1.tyD ∧
          instPisWith ci_e.ds (targetCtorAt ci_e xp.2.cv) = some xp.2.tyD ∧
          targetCtorAt ci_e R.cvC = R.cvC.type.instantiateLevelParams R.cvC.levelParams eF.levels ∧
          ExprLvEq xp.1.tyD xp.2.tyD ∧
          xp.1.tyN = wrapForalls (substBVars fvsP_recon R.nFj (invPosOf lpsR D.pfRet))
            (en.zipIdx.map fun p => substBVars fvsP_recon p.2 (invPosOf lpsR p.1)) elimLv ∧
          xp.2.tyN = wrapForalls (substBVars C.cert.fvsP R.nFj (invPosOf lpsR D.pfRet))
            (en.zipIdx.map fun p => substBVars C.cert.fvsP p.2 (invPosOf lpsR p.1)) elimLv ∧
          ExprLvEq xp.1.tyN xp.2.tyN := by
      intro j hj
      let hru : rc.rules[j]? = some (rc.rules[j]'hj) := Array.getElem?_eq_getElem hj
      let R := T.hrule_typed j (rc.rules[j]'hj) hru
      let D := hclsD c rc hrc j (rc.rules[j]'hj) hru
      let en := effNormFn c rc hrc j (rc.rules[j]'hj) hru
      obtain ⟨bsI, resI, hstI, hfnI⟩ := D.hcvC_strip
      rw [M.hek_lvls_inv] at hstI hfnI
      have htc_e : targetCtorAt ci_e R.cvC = R.cvC.type.instantiateLevelParams R.cvC.levelParams eF.levels := by
        unfold targetCtorAt; dsimp only [ci_e]; split
        · rename_i m' hm'
          have hc_lt : c < B.msB.size := by
            by_contra hnot; simp only [hnot, ↓reduceIte] at hm'; cases hm'
          obtain ⟨indc, hmsBc, _, hbnl_c, _⟩ := C.cert.ms_indc c hc_lt
          obtain ⟨ek_o, hek_o, -, -, -, hek_o_lvls⟩ := B.obs.flat_orig_at c indc hmsBc
          have hek_eq : ek_o = T.e.ek := Option.some.inj (hek_o.symm.trans T.e.ek_at)
          have heF_lv : eF.levels = (List.range B.obs.bnl).map .param := by
            rw [← M.hek_lvls_inv, ← hek_eq, hek_o_lvls, hbnl_c.trans C.hbnl_eq, List.map_map]
            refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
            simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
            exact invPosLevel_blockParam B.obs.off_le (by simpa using hi1)
          have hcvC_lps : R.cvC.levelParams = List.range B.obs.bnl := by
            rw [(C.hctor_lpd c rc hrc j _ hru).1, ← T.hek_lvls_len, ← hek_eq, hek_o_lvls, List.length_map,
              List.length_range, hbnl_c, C.hbnl_eq]
          rw [hcvC_lps, heF_lv, Expr.instantiateLevelParams_self]
        · rfl
      have htc_r : targetCtorAt ci_r ⟨R.cvC.name, [], invPosOf lpsR (exprInstLevels T.e.ek.levels R.cty)⟩ =
          invPosOf lpsR (exprInstLevels T.e.ek.levels R.cty) := by
        unfold targetCtorAt; dsimp only [ci_r]; split
        · rfl
        · exact instLP_nil_mrg _ _
      obtain ⟨tyD_e, _, _, hinst_e, _, _⟩ := instPisWith_stripPis_const ds_e (by rw [hds_e_len, ← R.hnPc_eq]; exact hstI) hfnI
      have hlv_tc : ExprLvEq (invPosOf lpsR (exprInstLevels T.e.ek.levels R.cty))
          (R.cvC.type.instantiateLevelParams R.cvC.levelParams eF.levels) := by
        have hwfC := hC.store.wf _ (Ix.Kernel.Semantics.Env.find?_mem R.hfindC)
        have hcvC_lps := (C.hctor_lpd c rc hrc j (rc.rules[j]'hj) hru).1
        have h1_lpd : R.cvC.type.allLevelParamsDefined (List.range T.e.ek.levels.length) = true := by
          rw [T.hek_lvls_len, ← hcvC_lps]; exact hwfC.2.1
        have h := exprLvEq_instantiateLevelParams_vs_invPos_exprInstLevels (lpsR := lpsR) h1_lpd R.hcvC_lvEq
        rw [T.hek_lvls_len, ← hcvC_lps, M.hek_lvls_inv] at h
        exact h.symm
      have hds_f2_symm : List.Forall₂ ExprLvEq ds_e ds_r := by
        rw [forall₂_iff_getElem_mrg]
        exact ⟨hds_f2.length_eq.symm, fun i h1 h2 => ((forall₂_iff_getElem_mrg.mp hds_f2).2 i h2 h1).symm⟩
      obtain ⟨tyD_r, hinst_r, htyD_lv⟩ := exprLvEq_instPisWith hds_f2_symm hlv_tc.symm hinst_e
      set tyN_r := wrapForalls (substBVars fvsP_recon R.nFj (invPosOf lpsR D.pfRet))
        (en.zipIdx.map fun p => substBVars fvsP_recon p.2 (invPosOf lpsR p.1)) elimLv
      set tyN_e := wrapForalls (substBVars C.cert.fvsP R.nFj (invPosOf lpsR D.pfRet))
        (en.zipIdx.map fun p => substBVars C.cert.fvsP p.2 (invPosOf lpsR p.1)) elimLv
      have htyN_lv : ExprLvEq tyN_r tyN_e := by
        refine exprLvEq_wrapForalls (exprLvEq_substBVars hfvsP_f2 R.nFj _) ?_
        rw [forall₂_iff_getElem_mrg]
        refine ⟨by simp, fun i hi1 hi2 => ?_⟩
        simp only [List.getElem_map]
        exact exprLvEq_substBVars hfvsP_f2 _ _
      exact ⟨(⟨⟨R.cvC.name, [], invPosOf lpsR (exprInstLevels T.e.ek.levels R.cty)⟩,
          R.nFj, kindsOfFields V B.obs.flat 0 D.pfNorm, tyD_r, tyN_r⟩,
        ⟨R.cvC, R.nFj, kindsOfFields V B.obs.flat 0 D.pfNorm, tyD_e, tyN_e⟩),
        rfl, rfl, rfl, rfl, rfl, rfl, htc_r.symm ▸ hinst_r, htc_e.symm ▸ hinst_e, htc_e, htyD_lv.symm, rfl, rfl, htyN_lv⟩
    let cs_r : List (ClassCtor .anon) := List.ofFn fun j : Fin rc.rules.size => (Classical.choose (hctor_pair j.1 j.2)).1
    let cs_e : List (ClassCtor .anon) := List.ofFn fun j : Fin rc.rules.size => (Classical.choose (hctor_pair j.1 j.2)).2
    refine ⟨⟨ci_r, ci_e, ft_r, ft_e, cs_r, cs_e⟩, fun rc' hrc' => ?_⟩
    have hrc_eq : rc' = rc := Ixon.MutConst.recr.inj (Option.some.inj (hrc'.symm.trans hrc))
    subst rc'
    refine ⟨rfl, rfl, rfl, rfl, hft_lv, hds_f2, by simp [cs_r], by simp [cs_e], fun j ru hru => ?_⟩
    have hj : j < rc.rules.size := (Array.getElem?_eq_some_iff.mp hru).1
    have hru_eq : ru = rc.rules[j]'hj := Option.some.inj (hru.symm.trans (Array.getElem?_eq_getElem hj))
    subst hru_eq
    have hsp := Classical.choose_spec (hctor_pair j hj)
    exact ⟨_, _, by simp [cs_r, hj], by simp [cs_e, hj], hsp⟩
  -- Assemble `cls`, `formerTys`, `ctors`, `slots` for both `g_recon₀` and `g_env₀`
  let pairOf : Fin rs.size → ClassGenEntry := fun c => Classical.choose (hbuild_c c.1 c.2)
  let cls_r := List.ofFn fun c : Fin rs.size => (pairOf c).ci_r
  let cls_e := List.ofFn fun c : Fin rs.size => (pairOf c).ci_e
  let fts_r := List.ofFn fun c : Fin rs.size => (pairOf c).ft_r
  let fts_e := List.ofFn fun c : Fin rs.size => (pairOf c).ft_e
  let ctors_r := List.ofFn fun c : Fin rs.size => (pairOf c).cs_r
  let ctors_e := List.ofFn fun c : Fin rs.size => (pairOf c).cs_e
  have hspec_c : ∀ (c : Nat) (rc : Ixon.Recursor) (hrc : rs[c]? = some (.recr rc)),
      let hc : c < rs.size := (Array.getElem?_eq_some_iff.mp hrc).1
      let T := B.entries c rc hrc
      let eF := C.cert.derivedF[c]'(derLen ▸ hc)
      let ci_r := cls_r[c]'(by simp [cls_r, hc])
      let ci_e := cls_e[c]'(by simp [cls_e, hc])
      let ft_r := fts_r[c]'(by simp [fts_r, hc])
      let ft_e := fts_e[c]'(by simp [fts_e, hc])
      let cs_r := ctors_r[c]'(by simp [ctors_r, hc])
      let cs_e := ctors_e[c]'(by simp [ctors_e, hc])
      ci_r = TargetMajor.mk (Core.keyOf t T.e.paddr) eF.levels
        (if eF.aux then T.e.ek.params.map (fun s => substBVars fvsP_recon 0 (invPosOf lpsR s)) else fvsP_recon)
        T.e.pInfo.np T.e.pInfo.ni
        (List.ofFn fun j : Fin rc.rules.size =>
          let hru : rc.rules[j.1]? = some (rc.rules[j.1]'j.2) := Array.getElem?_eq_getElem j.2
          let R := T.hrule_typed j.1 (rc.rules[j.1]'j.2) hru
          (R.cvC, R.nFj))
        (if c < B.msB.size then some c else none) fvsP_recon [] ∧
      ci_e = { ci_r with
        ds := if eF.aux then eF.params.map (substBVars C.cert.fvsP 0) else C.cert.fvsP,
        pfvs := C.cert.fvsP } ∧
      ft_r = invPosOf lpsR (exprInstLevels T.e.ek.levels T.e.pInfo.ty) ∧
      ft_e = T.cvM.type.instantiateLevelParams T.cvM.levelParams eF.levels ∧
      ExprLvEq ft_r ft_e ∧
      List.Forall₂ ExprLvEq ci_r.ds ci_e.ds ∧
      cs_r.length = rc.rules.size ∧ cs_e.length = rc.rules.size ∧
      ∀ (j : Nat) (ru : Ixon.RecursorRule) (hru : rc.rules[j]? = some ru),
        let R := T.hrule_typed j ru hru
        let D := hclsD c rc hrc j ru hru
        let en := effNormFn c rc hrc j ru hru
        ∃ x_r x_e,
          cs_r[j]? = some x_r ∧ cs_e[j]? = some x_e ∧
          x_r.cv = ⟨R.cvC.name, [], invPosOf lpsR (exprInstLevels T.e.ek.levels R.cty)⟩ ∧
          x_e.cv = R.cvC ∧
          x_r.nF = R.nFj ∧ x_e.nF = R.nFj ∧
          x_r.kinds = kindsOfFields V B.obs.flat 0 D.pfNorm ∧ x_e.kinds = x_r.kinds ∧
          instPisWith ci_r.ds (targetCtorAt ci_r x_r.cv) = some x_r.tyD ∧
          instPisWith ci_e.ds (targetCtorAt ci_e x_e.cv) = some x_e.tyD ∧
          targetCtorAt ci_e R.cvC = R.cvC.type.instantiateLevelParams R.cvC.levelParams eF.levels ∧
          ExprLvEq x_r.tyD x_e.tyD ∧
          x_r.tyN = wrapForalls (substBVars fvsP_recon R.nFj (invPosOf lpsR D.pfRet))
            (en.zipIdx.map fun p => substBVars fvsP_recon p.2 (invPosOf lpsR p.1)) elimLv ∧
          x_e.tyN = wrapForalls (substBVars C.cert.fvsP R.nFj (invPosOf lpsR D.pfRet))
            (en.zipIdx.map fun p => substBVars C.cert.fvsP p.2 (invPosOf lpsR p.1)) elimLv ∧
          ExprLvEq x_r.tyN x_e.tyN := fun c rc hrc => by
    have hc : c < rs.size := (Array.getElem?_eq_some_iff.mp hrc).1
    have hsp := Classical.choose_spec (hbuild_c c hc) rc hrc
    simpa only [cls_r, cls_e, fts_r, fts_e, ctors_r, ctors_e, pairOf, List.getElem_ofFn] using hsp
  have hslots_eq : buildFlatSlots cls_r ctors_r = buildFlatSlots cls_r ctors_e := by
    refine buildFlatSlots_congr_ctors (by simp [ctors_r, ctors_e]) ?_
    intro c xs₁ xs₂ h1 h2
    have hc1 : c < rs.size := by simpa [ctors_r] using (List.getElem?_eq_some_iff.mp h1).1
    obtain ⟨rc, hrc⟩ := hrc_of_lt c hc1
    obtain ⟨_, _, _, _, _, _, hlr, hle, hall⟩ := hspec_c c rc hrc
    have hxs1 : xs₁ = ctors_r[c]'(by simp [ctors_r, hc1]) := Option.some.inj (h1.symm.trans (List.getElem?_eq_getElem _))
    have hxs2 : xs₂ = ctors_e[c]'(by simp [ctors_e, hc1]) := Option.some.inj (h2.symm.trans (List.getElem?_eq_getElem _))
    subst hxs1; subst hxs2
    refine ⟨hlr.trans hle.symm, fun j x₁ x₂ hx1 hx2 => ?_⟩
    have hj : j < rc.rules.size := hlr ▸ (List.getElem?_eq_some_iff.mp hx1).1
    obtain ⟨x_r, x_e, hxr, hxe, hcv_r, hcv_e, hnf_r, hnf_e, hk_r, hk_e, -⟩ := hall j _ (Array.getElem?_eq_getElem hj)
    have hx1' : x₁ = x_r := Option.some.inj (hx1.symm.trans hxr)
    have hx2' : x₂ = x_e := Option.some.inj (hx2.symm.trans hxe)
    rw [hx1', hx2', hcv_r, hcv_e, hnf_r, hnf_e, hk_e]; exact ⟨rfl, rfl, rfl⟩
  let g_r0 : ClassGen .anon := ClassGen.mk B.obs.np fvsP_recon cls_r fts_r
    (buildFlatSlots cls_r ctors_r) ctors_r elimLv []
  let g_e0 : ClassGen .anon := ClassGen.mk B.obs.np C.cert.fvsP cls_e fts_e
    (buildFlatSlots cls_r ctors_e) ctors_e elimLv []
  -- Prove `FlatClassGenAligned` for `g_r0` (independent of `.pre`)
  have hfop_spec := Decl.flatOwnParams_spec B.obs.flat B.hfop_Ec
  have hAlign0 : FlatClassGenAligned V B.f B.obs.flat B.obs.fop B.obs.off B.obs.np lpsR g_r0 := {
    g_nP := rfl
    g_elim := rfl
    g_cls_len := by simp [g_r0, cls_r, B.obs.flat_len]
    g_formerTys_len := by simp [g_r0, fts_r, B.obs.flat_len]
    g_ctors_len := by simp [g_r0, ctors_r, B.obs.flat_len]
    fop_eq := B.hfop_Ec
    g_slots_eq := rfl
    g_params_len := hfvsP_recon_len
    g_params_fvar := fun p hp => by simpa only [Nat.zero_add] using hrecon_p_props p hp
    prim_paramDoms := by
      intro e0 prim pUs paramDoms rest he0 hprim hpUs hcol
      have he0_eq : e0 = T0.e.ek := Option.some.inj (he0.symm.trans T0.e.ek_at)
      subst he0_eq
      have hprim_eq : prim = T0.e.pInfo := Option.some.inj (Option.some.inj (hprim.symm.trans (T0.e.ek_addr ▸ T0.hpInfo_Ec)))
      subst hprim_eq
      have hpUs_eq : pUs = T0.e.ek.levels := by
        rw [hpUs, ← hek0_eq, hek0_lvls, hT0_nl, hbnl0.trans C.hbnl_eq]
      rw [hpUs_eq] at hcol
      exact Decl.prim_paramDoms_of_openPisAtFvars (off := B.obs.off) ⟨hprim_fv, hprim_lb⟩ hop0_recon paramDoms rest hcol
    entry := fun c hc_fl => by
      have hc : c < rs.size := B.obs.flat_len ▸ hc_fl
      let rc := Classical.choose (hrc_of_lt c hc)
      let hrc := Classical.choose_spec (hrc_of_lt c hc)
      set T := B.entries c rc hrc
      set eF := C.cert.derivedF[c]'(derLen ▸ hc)
      set M := hmeta c rc hrc
      obtain ⟨hci_r, _, hft_r, hft_e, hft_lv, _, hlr, _, hall_j⟩ := hspec_c c rc hrc
      have hwfM := hC.store.wf _ (Ix.Kernel.Semantics.Env.find?_mem T.hfindM)
      have hty_fv : (exprInstLevels T.e.ek.levels T.e.pInfo.ty).hasFvar = false := by
        rw [hasFvar_exprInstLevels]
        exact (exprEqPW_hasFvar (exprLvEq_to_exprEqPW T.hcvM_lvEq)).symm.trans hwfM.1
      have hty_lb : (exprInstLevels T.e.ek.levels T.e.pInfo.ty).looseBVarsBounded 0 = true := by
        rw [looseBVarsBounded_exprInstLevels]
        exact (exprEqPW_looseBVarsBounded (exprLvEq_to_exprEqPW T.hcvM_lvEq) 0).symm.trans hwfM.2.2.2.1
      have hfop_c : B.obs.fop[c]? = some T.e.pInfo.np := by
        obtain ⟨indD', hindD', hfop'⟩ := hfop_spec.2 c T.e.ek T.e.ek_at
        have hind_eq : indD' = T.e.pInfo :=
          Option.some.inj (Option.some.inj (hindD'.symm.trans (T.e.ek_addr ▸ T.hpInfo_Ec)))
        rwa [hind_eq] at hfop'
      have hformer_after : ∃ after idxBs idxRest,
          peelMotiveParams B.obs.np T.e.ek.aux T.e.ek.params T.e.pInfo.np 0
            (exprInstLevels T.e.ek.levels T.e.pInfo.ty) = some after ∧
          after.stripPis T.e.pInfo.ni = some (idxBs, idxRest) := by
        obtain ⟨bs1, s1, hst1⟩ := M.hformer_strip
        obtain ⟨bs2, s2, hst2⟩ := stripPis_exprLvEq_sort hft_lv.symm (hft_e ▸ hst1)
        obtain ⟨bs3, s3, hst3⟩ := stripPis_of_invPosOf_sort_mrg lpsR (hft_r ▸ hst2)
        obtain ⟨after, idxBs, hpm, hst_a⟩ :=
          stripPis_peelMotiveParams_sort (nP := B.obs.np) (aux := T.e.ek.aux) (sp := T.e.ek.params)
            T.e.pInfo.np T.e.pInfo.ni 0 hst3
        exact ⟨after, idxBs, .sort s3, hpm, hst_a⟩
      have hctors_nodup : ((ctors_r[c]'(by simp [ctors_r, hc])).map (·.cv.name)).Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ hname_eq
        simp only [List.length_map, hlr] at hj₁ hj₂
        obtain ⟨x₁, _, hx₁, _, hcv₁, -⟩ := hall_j j₁ _ (Array.getElem?_eq_getElem hj₁)
        obtain ⟨x₂, _, hx₂, _, hcv₂, -⟩ := hall_j j₂ _ (Array.getElem?_eq_getElem hj₂)
        have h1 : (ctors_r[c]'(by simp [ctors_r, hc]))[j₁]'(hlr.symm ▸ hj₁) = x₁ :=
          Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hx₁)
        have h2 : (ctors_r[c]'(by simp [ctors_r, hc]))[j₂]'(hlr.symm ▸ hj₂) = x₂ :=
          Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hx₂)
        simp only [List.getElem_map, h1, h2, hcv₁, hcv₂] at hname_eq
        have hnm1 : (T.hrule_typed j₁ _ (Array.getElem?_eq_getElem hj₁)).cvC.name =
            Core.keyOf t (Core.cprjAddr T.e.pInfo.blk T.e.pInfo.idx j₁) :=
          Core.WhnfAux.name_of_find (T.hrule_typed j₁ _ (Array.getElem?_eq_getElem hj₁)).hfindC
        have hnm2 : (T.hrule_typed j₂ _ (Array.getElem?_eq_getElem hj₂)).cvC.name =
            Core.keyOf t (Core.cprjAddr T.e.pInfo.blk T.e.pInfo.idx j₂) :=
          Core.WhnfAux.name_of_find (T.hrule_typed j₂ _ (Array.getElem?_eq_getElem hj₂)).hfindC
        rw [hnm1, hnm2] at hname_eq
        have haddr_eq := Core.keyOf_inj htwf hname_eq
        have hcbM_R' : recordOf B.obs.R' T.e.pInfo.blk = some T.cbM :=
          Typing.held_of_agree B.obs.R'_agree T.e.pblk_held T.hcbM₀
        have hsz_u64 : T.indM.ctors.size < UInt64.size := by
          have h1 := T.e.selfOff_le; have h2 := B.obs.tot_lt; have h3 := T.hpInfo_nctors
          change T.indM.ctors.size < 2 ^ 64; omega
        have hj_eq := cprjAddr_inj_of_usedClosed B.obs.R'_usedClosed hcbM_R' T.hcbM_muts T.hmsM_at hsz_u64
          (T.hpInfo_nctors ▸ T.e.rules_len ▸ hj₁) (T.hpInfo_nctors ▸ T.e.rules_len ▸ hj₂) haddr_eq
        exact Fin.ext hj_eq
      exact {
        ek := T.e.ek
        ek_at := T.e.ek_at
        ci := cls_r[c]'(by simp [cls_r, hc])
        ci_at := List.getElem?_eq_getElem (by simp [g_r0, cls_r, hc])
        indD := T.e.pInfo
        ind_at := T.e.ek_addr ▸ T.hpInfo_Ec
        fop_at := hfop_c
        ind_key := by rw [hci_r]; show Core.keyOf t T.e.paddr = Core.keyOf t T.e.ek.addr; rw [T.e.ek_addr]
        lvls_eq := by rw [hci_r]; exact M.hek_lvls_inv.symm
        nPc_eq := by rw [hci_r]
        nIdx_eq := by rw [hci_r]
        aux_false_eq := fun haux_ek => by
          have haux : eF.aux = false := by rw [← M.heF_at] at haux_ek; exact haux_ek
          have hnp_c : T.e.pInfo.np = B.obs.np := by
            have hc_os : c < B.obs.os.length := (B.obs.flat_aux_iff c T.e.ek T.e.ek_at).mp haux_ek
            have hc_msB : c < B.msB.size := B.obs.os_len ▸ hc_os
            obtain ⟨indc, hmsBc, hnp_c', _, _⟩ := C.cert.ms_indc c hc_msB
            obtain ⟨ek_o, hek_o, -, -, hek_o_addr, -⟩ := B.obs.flat_orig_at c indc hmsBc
            have hp_c : T.e.paddr = Core.iprjAddr B.ib c := by
              rw [← T.e.ek_addr, ← Option.some.inj (hek_o.symm.trans T.e.ek_at), hek_o_addr, LoadedReads.memberAddr_indc]
            have hmc : recordOf B.obs.R' (Core.iprjAddr B.ib c) = some (memberProjection B.ib c (.indc indc)) := by
              have hcibR' := Typing.held_of_agree B.obs.R'_agree (B.obs.R'_held_mono B.ib B.hib_held) B.hcib₀
              simpa [LoadedReads.memberAddr_indc] using
                (B.obs.R'_usedClosed.2 B.ib B.cib B.msB hcibR' B.hmsB c (.indc indc) hmsBc).1
            have hcm_eq : T.cm = memberProjection B.ib c (.indc indc) :=
              (B.obs.R'_agree _ _ _ hmc (hp_c ▸ T.hcm₀)).symm
            have hcm_i := congrArg Ixon.Constant.info hcm_eq
            rw [T.hcm_info] at hcm_i
            have hip_eq : T.ip = ⟨c.toUInt64, B.ib⟩ := Ixon.ConstantInfo.iPrj.inj hcm_i
            have hc_u64 : c.toUInt64.toNat = c := UInt64.toNat_ofNat_of_lt (by change c < 2 ^ 64; have := B.obs.msB_lt; omega)
            have hcb₀' : recordOf E₀ B.ib = some T.cbM := by have h := T.hcbM₀; rwa [T.hblk_eq, hip_eq] at h
            have hcb_eq : T.cbM = B.cib := Option.some.inj (hcb₀'.symm.trans B.hcib₀)
            have hms_eq : T.msM = B.msB := Ixon.ConstantInfo.muts.inj ((hcb_eq ▸ T.hcbM_muts).symm.trans B.hmsB)
            have hind_eq : T.indM = indc := Ixon.MutConst.indc.inj (Option.some.inj ((hms_eq ▸ (by rw [T.hidx_eq, hip_eq, hc_u64] : T.e.pInfo.idx = c) ▸ T.hmsM_at).symm.trans hmsBc))
            rw [T.hpInfo_np, hind_eq, hnp_c', C.hnp_eq]
          exact ⟨hnp_c, by dsimp only [eF] at haux; rw [hci_r]; simp [haux, g_r0]⟩
        aux_true_eq := fun haux_ek => by
          have haux : eF.aux = true := by rw [← M.heF_at] at haux_ek; exact haux_ek
          have hpar := M.heF_params_ok haux
          have hek_p : T.e.ek.params = eF.params.map (shiftExpr B.obs.off) := by rw [← M.heF_at]; rfl
          refine ⟨by rw [hek_p, List.length_map, hpar.1], fun s hs => ?_, by dsimp only [eF] at haux; rw [hci_r]; simp [haux, g_r0]; rfl⟩
          rw [hek_p] at hs; obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
          exact ⟨by rw [shiftExpr_hasFvar]; exact (hpar.2 s₀ hs₀).1,
            by rw [shiftExpr_looseBVarsBounded]; exact (hpar.2 s₀ hs₀).2.1⟩
        formerTy := fts_r[c]'(by simp [fts_r, hc])
        formerTy_at := List.getElem?_eq_getElem (by simp [g_r0, fts_r, hc])
        formerTy_eq := hft_r
        formerTy_closed := ⟨hty_fv, hty_lb⟩
        former_after := hformer_after
        cs := ctors_r[c]'(by simp [ctors_r, hc])
        ctors_at := List.getElem?_eq_getElem (by simp [g_r0, ctors_r, hc])
        ctors_len := hlr.trans T.e.rules_len
        ctors_nodup := hctors_nodup
        ctor_aligned := fun j x hx => by
          have hj : j < rc.rules.size := hlr ▸ (List.getElem?_eq_some_iff.mp hx).1
          let hru : rc.rules[j]? = some (rc.rules[j]'hj) := Array.getElem?_eq_getElem hj
          let R := T.hrule_typed j (rc.rules[j]'hj) hru
          let D := hclsD c rc hrc j (rc.rules[j]'hj) hru
          let en := effNormFn c rc hrc j (rc.rules[j]'hj) hru
          obtain ⟨x_r, _, hxr, _, hcv_r, _, hnF_r, _, hk_r, _, hinst_r, _, _, _, htyN_r, -⟩ := hall_j j _ hru
          have hx_eq : x = x_r := Option.some.inj (hx.symm.trans hxr); subst hx_eq
          have heff := heff_ok c rc hrc j _ hru
          have hcty_fv : (exprInstLevels T.e.ek.levels R.cty).hasFvar = false := by
            rw [hasFvar_exprInstLevels]; exact R.hcty_fv
          have hcty_lb : (exprInstLevels T.e.ek.levels R.cty).looseBVarsBounded 0 = true := by
            rw [looseBVarsBounded_exprInstLevels]; exact R.hcty_lb
          refine ⟨R.cty, R.cnp, D.raw, D.after, D.pfDoms, D.ri, D.rm, D.pfRet, D.pfNorm, en,
            R.hctor_Ec, R.hcnp_eq, ?_, ?_, hcty_fv, hcty_lb,
            R.hcnp_eq.symm ▸ R.hnPc_eq ▸ D.hpeel_raw, R.hcnp_eq.symm ▸ R.hnPc_eq ▸ D.hpeel_m, D.hfc,
            D.hpfd_len_raw, hnF_r.trans D.hpfd_len_nF.symm, hk_r, hinst_r, heff.1,
            fun i nd ed hnd' hed' => let h := heff.2 i nd ed hnd' hed'; ⟨h.1, h.2.1, h.2.2.2.2⟩,
            by rw [htyN_r, hnF_r], fun i nd hnd' => let h := D.hpfNorm_ok i nd hnd'; ⟨h.1, h.2.1⟩⟩
          · rw [hcv_r]; exact Core.WhnfAux.name_of_find R.hfindC
          · rw [hcv_r]; unfold targetCtorAt; rw [hci_r]; split
            · rfl
            · exact instLP_nil_mrg _ _
      }
  }
  -- Prove `ClassGenLvEq g_r0 g_e0`
  have hLvEq0 : ClassGenLvEq g_r0 g_e0 := {
    nP_eq := rfl
    elim_eq := rfl
    slots_eq := hslots_eq
    params_len := hfvsP_f2.length_eq
    params_fvar := fun i fv₁ fv₂ h1 h2 => by
      have hi : i < B.obs.np := by rw [← hfvsP_recon_len]; exact (List.getElem?_eq_some_iff.mp h1).1
      obtain ⟨d₁, hd₁, _, _⟩ := hrecon_p_props i hi
      obtain ⟨d₂, hd₂, _, _⟩ := henv_p_props i hi
      have hf1 : fv₁ = .fvar i d₁ := Option.some.inj (h1.symm.trans (by simpa only [Nat.zero_add] using hd₁))
      have hf2 : fv₂ = .fvar i d₂ := Option.some.inj (h2.symm.trans (by simpa only [Nat.zero_add] using hd₂))
      have hlv : ExprLvEq fv₁ fv₂ := by
        have h1' : fvsP_recon[i]'(hfvsP_recon_len.symm ▸ hi) = fv₁ :=
          Option.some.inj ((List.getElem?_eq_getElem _).symm.trans h1)
        have h2' : C.cert.fvsP[i]'(hfvsP_env_len.symm ▸ hi) = fv₂ :=
          Option.some.inj ((List.getElem?_eq_getElem _).symm.trans h2)
        rw [← h1', ← h2']
        exact (forall₂_iff_getElem_mrg.mp hfvsP_f2).2 i _ _
      rw [hf1, hf2] at hlv ⊢
      exact ⟨rfl, rfl, by cases hlv with | fvar h => exact h⟩
    cls_len := by simp [g_r0, g_e0, cls_r, cls_e]
    cls_eq := fun c ci₁ ci₂ h1 h2 => by
      have hc : c < rs.size := by simpa [g_r0, cls_r] using (List.getElem?_eq_some_iff.mp h1).1
      obtain ⟨rc, hrc⟩ := hrc_of_lt c hc
      obtain ⟨hci_r, hci_e, _, _, _, hds_f2, -⟩ := hspec_c c rc hrc
      have e1 : ci₁ = cls_r[c]'(by simp [cls_r, hc]) := Option.some.inj (h1.symm.trans (List.getElem?_eq_getElem _))
      have e2 : ci₂ = cls_e[c]'(by simp [cls_e, hc]) := Option.some.inj (h2.symm.trans (List.getElem?_eq_getElem _))
      rw [e1, e2, hci_e]
      exact ⟨rfl, rfl, rfl, LvEqList.refl _, by rw [← hci_e]; exact hds_f2⟩
    formerTys_len := by simp [g_r0, g_e0, fts_r, fts_e]
    formerTys_eq := fun c f₁ f₂ h1 h2 => by
      have hc : c < rs.size := by simpa [g_r0, fts_r] using (List.getElem?_eq_some_iff.mp h1).1
      obtain ⟨rc, hrc⟩ := hrc_of_lt c hc
      obtain ⟨_, _, _, _, hft_lv, -⟩ := hspec_c c rc hrc
      have e1 : f₁ = fts_r[c]'(by simp [fts_r, hc]) := Option.some.inj (h1.symm.trans (List.getElem?_eq_getElem _))
      have e2 : f₂ = fts_e[c]'(by simp [fts_e, hc]) := Option.some.inj (h2.symm.trans (List.getElem?_eq_getElem _))
      rwa [e1, e2]
    ctors_len := by simp [g_r0, g_e0, ctors_r, ctors_e]
    ctors_eq := fun c xs₁ xs₂ h1 h2 => by
      have hc : c < rs.size := by simpa [g_r0, ctors_r] using (List.getElem?_eq_some_iff.mp h1).1
      obtain ⟨rc, hrc⟩ := hrc_of_lt c hc
      obtain ⟨_, _, _, _, _, _, hlr, hle, hall_j⟩ := hspec_c c rc hrc
      have e1 : xs₁ = ctors_r[c]'(by simp [ctors_r, hc]) := Option.some.inj (h1.symm.trans (List.getElem?_eq_getElem _))
      have e2 : xs₂ = ctors_e[c]'(by simp [ctors_e, hc]) := Option.some.inj (h2.symm.trans (List.getElem?_eq_getElem _))
      subst e1; subst e2
      refine ⟨hlr.trans hle.symm, fun j x₁ x₂ hx₁ hx₂ => ?_⟩
      have hj : j < rc.rules.size := hlr ▸ (List.getElem?_eq_some_iff.mp hx₁).1
      obtain ⟨x_r, x_e, hxr, hxe, hcv_r, hcv_e, hnF_r, hnF_e, hk_r, hk_e, _, _, _, htyD_lv, _, _, htyN_lv⟩ :=
        hall_j j _ (Array.getElem?_eq_getElem hj)
      have ex1 : x₁ = x_r := Option.some.inj (hx₁.symm.trans hxr)
      have ex2 : x₂ = x_e := Option.some.inj (hx₂.symm.trans hxe)
      rw [ex1, ex2, hcv_r, hcv_e, hnF_r, hnF_e, hk_e]
      exact ⟨rfl, rfl, rfl, htyD_lv, htyN_lv⟩
  }
  -- Compute `pre_r` and `pre_e` via `FlatClassGenAligned.prefixBinders_eq` and `ClassGenLvEq.prefixBinders_eq`
  have hrec0 := T0.hRty_Ec
  unfold recTypeAt at hrec0
  rw [T0.e.ek_at] at hrec0; dsimp only at hrec0
  have hp0_V : V.ind T0.e.ek.addr = some (some T0.e.pInfo) := by rw [T0.e.ek_addr]; exact T0.hpInfo_Ec
  rw [hp0_V] at hrec0; dsimp only at hrec0
  cases hcolP : collectDoms V B.f B.obs.np
      (exprInstLevels ((List.range T0.e.pInfo.nl).map fun i => Level.param (B.obs.off + i)) T0.e.pInfo.ty) with
  | none => rw [hcolP] at hrec0; cases hrec0
  | some pP =>
    rcases pP with ⟨paramDoms, restP⟩
    rw [hcolP] at hrec0; dsimp only at hrec0
    cases hmot : allMotives V B.f (elimLevel B.obs.off) B.obs.np B.obs.flat 0 with
    | none => rw [hmot] at hrec0; cases hrec0
    | some motDoms =>
      rw [hmot, B.hfop_Ec] at hrec0; dsimp only at hrec0
      cases hmin : allMinors V B.f B.obs.flat B.obs.fop B.obs.np B.obs.flat.length B.obs.np
          (elimLevel B.obs.off) B.obs.flat 0 0 with
      | none => rw [hmin] at hrec0; cases hrec0
      | some minDoms =>
        obtain ⟨pre_r, hpre_r, hpre_r_len, hpre_r_bm, _, _⟩ :=
          hAlign0.prefixBinders_eq T0.e.ek_at (T0.e.ek_addr ▸ T0.hpInfo_Ec) hcolP hmot hmin
        obtain ⟨pre_e, hpre_e, hpre_f2⟩ := hLvEq0.prefixBinders_eq hpre_r
        let g_r : ClassGen .anon := { g_r0 with pre := pre_r }
        let g_e : ClassGen .anon := { g_e0 with pre := pre_e }
        have hctors_r_sum : (ctors_r.map List.length).sum = B.obs.tot := by
          refine flatTotalCtors_eq_sum B.htot_Ec (by simp [ctors_r, B.obs.flat_len]) fun i h1 h2 => ?_
          have hi : i < rs.size := B.obs.flat_len ▸ h1
          obtain ⟨rci, hrci⟩ := hrc_of_lt i hi
          set Ti := B.entries i rci hrci
          obtain ⟨_, _, _, _, _, _, hlr_i, -⟩ := hspec_c i rci hrci
          have hek_eq : B.obs.flat[i]'h1 = Ti.e.ek := Option.some.inj ((List.getElem?_eq_getElem h1).symm.trans Ti.e.ek_at)
          exact ⟨Ti.e.pInfo, by rw [hek_eq, Ti.e.ek_addr]; exact Ti.hpInfo_Ec, hlr_i.trans Ti.e.rules_len⟩
        have hctors_e_sum : (ctors_e.map List.length).sum = B.obs.tot := by
          have hmap : ctors_e.map List.length = ctors_r.map List.length := by
            refine List.ext_getElem (by simp [ctors_r, ctors_e]) fun i h1 h2 => ?_
            obtain ⟨rci, hrci⟩ := hrc_of_lt i (by simpa [ctors_e] using h1)
            obtain ⟨_, _, _, _, _, _, hlr_i, hle_i, -⟩ := hspec_c i rci hrci
            simp only [List.getElem_map]; exact hle_i.trans hlr_i.symm
          rw [hmap]; exact hctors_r_sum
        have hmin_len : minDoms.length = B.obs.tot := by
          have h1 := (Decl.allMinors_spec B.obs.flat ctors_r 0 0 (by simp [ctors_r, B.obs.flat_len])
            (fun i ei cs hei hcs => by
              have hi : i < rs.size := B.obs.flat_len ▸ (List.getElem?_eq_some_iff.mp hei).1
              obtain ⟨rci, hrci⟩ := hrc_of_lt i hi
              set Ti := B.entries i rci hrci
              obtain ⟨_, _, _, _, _, _, hlr_i, -⟩ := hspec_c i rci hrci
              have hek_eq : ei = Ti.e.ek := Option.some.inj (hei.symm.trans Ti.e.ek_at)
              have hcs_eq : cs = ctors_r[i]'(by simp [ctors_r, hi]) :=
                Option.some.inj (hcs.symm.trans (List.getElem?_eq_getElem _))
              exact ⟨Ti.e.pInfo, by rw [hek_eq, Ti.e.ek_addr]; exact Ti.hpInfo_Ec, by rw [hcs_eq, hlr_i, Ti.e.rules_len]⟩)
            hmin).1
          rw [h1, hctors_r_sum]
        have hpre_e_bm : ∀ bm ∈ pre_e, bm.2 = g_e.bm := by
          intro bm hbm
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hbm
          have hi1 : i < pre_r.length := hpre_f2.length_eq.symm ▸ hi
          have h2 := ((forall₂_iff_getElem_mrg.mp hpre_f2).2 i hi1 hi).2
          rw [← h2]; exact hpre_r_bm _ (List.getElem_mem hi1)
        -- Scoping (`constsResolve` & `allLevelParamsDefined`) on `g_e`
        have hbnl_sub_rec : ∀ q ∈ List.range B.obs.bnl, q ∈ lpsR := fun q hq => by
          dsimp only [lpsR]
          rw [recLevelParams_eq_recLps B.obs.off_le]
          cases hof : B.obs.off with
          | zero => simpa [Ix.Kernel.Reader.recLps] using hq
          | succ n =>
            have hn : n = 0 := by have := B.obs.off_le; omega
            subst hn; simp only [Ix.Kernel.Reader.recLps, ↓reduceIte]; exact List.mem_cons_of_mem _ hq
        have hfvsP_lpd : ∀ p ∈ C.cert.fvsP, p.allLevelParamsDefined lpsR = true := by
          have h1 := lpd_openPisAtFvars B.obs.np 0
            (expr_allLevelParamsDefined_mono hbnl_sub_rec (by
              have hw := hwfM0.2.1
              dsimp only [ConstantInfo.toConstantVal] at hw
              rwa [T0.hcvM_lps, hT0_nl] at hw))
            (C.hnp_eq ▸ hop0_env)
          exact h1.1
        have hfvsP_cr : ∀ p ∈ C.cert.fvsP, p.constsResolve env = true :=
          (cr_openPisAtFvars B.obs.np 0 hwfM0.2.2.1 (C.hnp_eq ▸ hop0_env)).1
        have hg_e_lpd_and_cr :
            (∀ c < rs.size, ∀ xs x, ctors_e[c]? = some xs → x ∈ xs → x.tyD.constsResolve env = true) ∧
            (∀ c < cls_e.length,
              (fts_e.getD c default).allLevelParamsDefined lpsR = true ∧
              (∀ l ∈ (cls_e.getD c default).lvls, l.allParamsDefined lpsR = true) ∧
              (∀ d ∈ (cls_e.getD c default).ds, d.allLevelParamsDefined lpsR = true)) ∧
            (∀ c < cls_e.length, ∀ x ∈ ctors_e.getD c [],
              x.tyD.allLevelParamsDefined lpsR = true ∧ x.tyN.allLevelParamsDefined lpsR = true) := by
          have hper : ∀ c (hc : c < rs.size),
              let ci_e := cls_e[c]'(by simp [cls_e, hc])
              let ft_e := fts_e[c]'(by simp [fts_e, hc])
              let cs_e := ctors_e[c]'(by simp [ctors_e, hc])
              ft_e.allLevelParamsDefined lpsR = true ∧
              (∀ l ∈ ci_e.lvls, l.allParamsDefined lpsR = true) ∧
              (∀ d ∈ ci_e.ds, d.allLevelParamsDefined lpsR = true) ∧
              (∀ d ∈ ci_e.ds, d.constsResolve env = true) ∧
              ∀ x ∈ cs_e, x.tyD.constsResolve env = true ∧
                x.tyD.allLevelParamsDefined lpsR = true ∧ x.tyN.allLevelParamsDefined lpsR = true := by
            intro c hc
            obtain ⟨rc, hrc⟩ := hrc_of_lt c hc
            set T := B.entries c rc hrc
            set eF := C.cert.derivedF[c]'(derLen ▸ hc)
            set M := hmeta c rc hrc
            obtain ⟨hci_r, hci_e, _, hft_e, _, _, _, hle, hall_j⟩ := hspec_c c rc hrc
            have hwfM := hC.store.wf _ (Ix.Kernel.Semantics.Env.find?_mem T.hfindM)
            have hlv_lpd : ∀ l ∈ eF.levels, l.allParamsDefined lpsR = true := fun l hl =>
              level_allParamsDefined_mono hbnl_sub_rec (M.heF_lvls_lpd l hl)
            have hft_lpd : (fts_e[c]'(by simp [fts_e, hc])).allLevelParamsDefined lpsR = true := by
              rw [hft_e]
              exact Decl.allLevelParamsDefined_instantiateLevelParams hlv_lpd
                (by rw [T.hcvM_lps, ← T.hek_lvls_len, ← M.hek_lvls_inv, List.length_map, List.length_range]) hwfM.2.1
            have hds_lpd : ∀ d ∈ (cls_e[c]'(by simp [cls_e, hc])).ds, d.allLevelParamsDefined lpsR = true := by
              rw [hci_e]; dsimp only
              cases haux : eF.aux with
              | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hfvsP_lpd
              | true =>
                simp only [↓reduceIte]; intro d hd
                obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hd
                exact lpd_substBVars hfvsP_lpd 0
                  (expr_allLevelParamsDefined_mono hbnl_sub_rec ((M.heF_params_ok haux).2 s hs).2.2.1)
            have hds_cr : ∀ d ∈ (cls_e[c]'(by simp [cls_e, hc])).ds, d.constsResolve env = true := by
              rw [hci_e]; dsimp only
              cases haux : eF.aux with
              | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hfvsP_cr
              | true =>
                simp only [↓reduceIte]; intro d hd
                obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hd
                have hs_cr : s.constsResolve env = true := by
                  have h1 := ((M.heF_params_ok haux).2 s hs).2.2.2.1
                  have hsh_cr : ∀ e : KExpr, (shiftExpr B.obs.off e).constsResolve env = e.constsResolve env := by
                    intro e; induction e with
                    | bvar _ | sort _ | const _ _ | lit _ => rfl
                    | fvar _ ty iht => simp [shiftExpr, Expr.constsResolve, iht]
                    | app f a ihf iha => simp [shiftExpr, Expr.constsResolve, ihf, iha]
                    | lam t b _ iht ihb | forallE t b _ iht ihb => simp [shiftExpr, Expr.constsResolve, iht, ihb]
                    | letE t v b _ iht ihv ihb => simp [shiftExpr, Expr.constsResolve, iht, ihv, ihb]
                    | proj _ _ e ihe => simp [shiftExpr, Expr.constsResolve, ihe]
                  rwa [hsh_cr] at h1
                have hsub_cr : ∀ (vs : List KExpr), (∀ v ∈ vs, v.constsResolve env = true) →
                    ∀ (k : Nat) (e : KExpr), e.constsResolve env = true →
                      (substBVars vs k e).constsResolve env = true := by
                  intro vs hvs k e
                  induction e generalizing k with
                  | bvar j =>
                    intro _; simp only [substBVars]; split
                    · rw [List.getD_eq_getElem?_getD]
                      cases hg : vs[k + vs.length - 1 - j]? with
                      | none => rfl | some v => exact hvs v (List.mem_of_getElem? hg)
                    · rfl
                  | fvar _ ty iht => intro h; exact h
                  | sort _ | const _ _ | lit _ => intro h; exact h
                  | app f a ihf iha =>
                    intro h; simp only [Expr.constsResolve, Bool.and_eq_true] at h
                    simp [substBVars, Expr.constsResolve, ihf k h.1, iha k h.2]
                  | lam t b _ iht ihb | forallE t b _ iht ihb =>
                    intro h; simp only [Expr.constsResolve, Bool.and_eq_true] at h
                    simp [substBVars, Expr.constsResolve, iht k h.1, ihb (k + 1) h.2]
                  | letE t v b _ iht ihv ihb =>
                    intro h; simp only [Expr.constsResolve, Bool.and_eq_true] at h
                    simp [substBVars, Expr.constsResolve, iht k h.1.1, ihv k h.1.2, ihb (k + 1) h.2]
                  | proj _ _ e ihe =>
                    intro h; simp only [Expr.constsResolve, Bool.and_eq_true] at h
                    simp [substBVars, Expr.constsResolve, h.1, ihe k h.2]
                exact hsub_cr C.cert.fvsP hfvsP_cr 0 s hs_cr
            refine ⟨hft_lpd, by rw [hci_e, hci_r]; exact hlv_lpd, hds_lpd, hds_cr, fun x hx => ?_⟩
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
            have hj_r : j < rc.rules.size := hle ▸ hj
            let hru : rc.rules[j]? = some (rc.rules[j]'hj_r) := Array.getElem?_eq_getElem hj_r
            let R := T.hrule_typed j _ hru
            let D := hclsD c rc hrc j _ hru
            let en := effNormFn c rc hrc j _ hru
            obtain ⟨_, x_e, _, hxe, _, hcv_e, _, hnF_e, _, _, _, hinst_e, htc_e_at, _, _, htyN_e, _⟩ := hall_j j _ hru
            have hx_eq : (ctors_e[c]'(by simp [ctors_e, hc]))[j]'hj = x_e :=
              Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hxe)
            rw [hx_eq]
            have hwfC := hC.store.wf _ (Ix.Kernel.Semantics.Env.find?_mem R.hfindC)
            have htc_cr : (targetCtorAt (cls_e[c]'(by simp [cls_e, hc])) x_e.cv).constsResolve env = true := by
              rw [hcv_e, htc_e_at, Expr.constsResolve_instantiateLevelParams]; exact hwfC.2.2.1
            have htc_lpd : (targetCtorAt (cls_e[c]'(by simp [cls_e, hc])) x_e.cv).allLevelParamsDefined lpsR = true := by
              rw [hcv_e, htc_e_at]
              have hcvC_lps := (C.hctor_lpd c rc hrc j _ hru).1
              have hwC := hwfC.2.1; dsimp only [ConstantInfo.toConstantVal] at hwC
              exact Decl.allLevelParamsDefined_instantiateLevelParams hlv_lpd
                (by rw [hcvC_lps, ← T.hek_lvls_len, ← M.hek_lvls_inv, List.length_map, List.length_range]) hwC
            have helim_lpd : elimLv.allParamsDefined lpsR = true := by
              cases hof : B.obs.off with
              | zero => simp [elimLv, invPosLevel, elimLevel, hof, Level.subst, Level.allParamsDefined]
              | succ n =>
                have hn : n = 0 := by have := B.obs.off_le; omega
                subst hn
                have hgo0 : Level.subst.go (List.range (B.obs.bnl + 1))
                    (Level.param B.obs.bnl :: (List.range B.obs.bnl).map .param) 0 = .param B.obs.bnl := by
                  cases B.obs.bnl with
                  | zero => rfl
                  | succ m => simp [List.range_succ_eq_map, Level.subst.go]
                simp [elimLv, invPosLevel, elimLevel, hof, lpsR, recLevelParams,
                  Level.subst, hgo0, Level.allParamsDefined, List.contains_iff_mem]
            have heff := heff_ok c rc hrc j _ hru
            refine ⟨cr_instPisWith hds_cr htc_cr hinst_e, lpd_instPisWith hds_lpd htc_lpd hinst_e, ?_⟩
            rw [htyN_e]
            refine lpd_wrapForalls helim_lpd (lpd_substBVars hfvsP_lpd R.nFj
              (expr_allLevelParamsDefined_mono hbnl_sub_rec
                (invPosOf_allLevelParamsDefined_shifted B.obs.off_le D.hpfRet_ok.2.2.2))) ?_
            intro d hd
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
            obtain ⟨i, hi_z⟩ := List.getElem?_of_mem hp
            rw [List.getElem?_zipIdx] at hi_z
            cases hge : en[i]? with
            | none => rw [hge] at hi_z; cases hi_z
            | some ed =>
              rw [hge] at hi_z; simp only [Option.map_some, Option.some.injEq] at hi_z
              rw [← hi_z]
              have hi_pn : i < D.pfNorm.length := by rw [← heff.1]; exact (List.getElem?_eq_some_iff.mp hge).1
              have hed_lpd := (heff.2 i (D.pfNorm[i]'hi_pn) ed (List.getElem?_eq_getElem hi_pn) hge).2.2.2.1
              simp only [Nat.zero_add]
              exact lpd_substBVars hfvsP_lpd i
                (expr_allLevelParamsDefined_mono hbnl_sub_rec
                  (invPosOf_allLevelParamsDefined_shifted B.obs.off_le hed_lpd))
          refine ⟨fun c hc xs x hxs hx => ?_, fun c hc => ?_, fun c hc x hx => ?_⟩
          · have hxs_eq : xs = ctors_e[c]'(by simp [ctors_e, hc]) :=
              Option.some.inj (hxs.symm.trans (List.getElem?_eq_getElem _))
            exact ((hper c hc).2.2.2.2 x (hxs_eq ▸ hx)).1
          · have hc' : c < rs.size := by simpa [cls_e] using hc
            have h1 := hper c hc'
            have hft_at : fts_e[c]? = some (fts_e[c]'(by simp [fts_e, hc'])) := List.getElem?_eq_getElem _
            have hcl_at : cls_e[c]? = some (cls_e[c]'(by simp [cls_e, hc'])) := List.getElem?_eq_getElem _
            simp only [List.getD_eq_getElem?_getD, hft_at, hcl_at, Option.getD_some]
            exact ⟨h1.1, h1.2.1, h1.2.2.1⟩
          · have hc' : c < rs.size := by simpa [cls_e] using hc
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [ctors_e, hc'])] at hx
            exact ((hper c hc').2.2.2.2 x hx).2
        have hAlign_r : FlatClassGenAligned V B.f B.obs.flat B.obs.fop B.obs.off B.obs.np lpsR g_r :=
          { hAlign0 with entry := fun c hc => { hAlign0.entry c hc with } }
        have hLvEq_re : ClassGenLvEq g_r g_e :=
          { hLvEq0 with }
        exact ⟨{
          g_recon := g_r
          g_env := g_e
          hAlign := hAlign_r
          hLvEq := hLvEq_re
          hpre_lvEq := hpre_f2
          hg_recon_pre := hpre_r
          hg_env_pre := hpre_e
          hg_env_nP := rfl
          hg_env_elim := rfl
          hg_env_params := rfl
          hg_env_pre_len := by rw [← hpre_f2.length_eq, hpre_r_len, B.obs.flat_len, hmin_len]
          hg_env_pre_bm := hpre_e_bm
          hg_env_slots := rfl
          hg_env_cls_len := by simp [g_e, g_e0, cls_e]
          hg_env_formerTys_len := by simp [g_e, g_e0, fts_e]
          hg_env_ctors_len := by simp [g_e, g_e0, ctors_e]
          hg_recon_ctors_sum := hctors_r_sum
          hg_env_ctors_sum := hctors_e_sum
          hg_recon_take_sum := fun c rc hrc => by
            refine ctorsBefore_eq_take_sum c (B.entries c rc hrc).hselfOff_Ec
              (by simp [g_r, g_r0, ctors_r, B.obs.flat_len]) fun i h1 h2 => ?_
            have hi : i < rs.size := B.obs.flat_len ▸ h1
            obtain ⟨rci, hrci⟩ := hrc_of_lt i hi
            set Ti := B.entries i rci hrci
            obtain ⟨_, _, _, _, _, _, hlr_i, -⟩ := hspec_c i rci hrci
            have hek_eq : B.obs.flat[i]'h1 = Ti.e.ek :=
              Option.some.inj ((List.getElem?_eq_getElem h1).symm.trans Ti.e.ek_at)
            exact ⟨Ti.e.pInfo, by rw [hek_eq, Ti.e.ek_addr]; exact Ti.hpInfo_Ec, hlr_i.trans Ti.e.rules_len⟩
          hrecon_params_flm := hrecon_params_flm
          henv_params_flm := henv_params_flm
          hcls_env_at := fun c rc hrc => by
            have hc : c < rs.size := (Array.getElem?_eq_some_iff.mp hrc).1
            obtain ⟨hci_r, hci_e, _, hft_e, -⟩ := hspec_c c rc hrc
            refine ⟨cls_e[c]'(by simp [cls_e, hc]), List.getElem?_eq_getElem _,
              by rw [hci_e, hci_r], by rw [hci_e, hci_r], by rw [hci_e, hci_r], by rw [hci_e, hci_r],
              by rw [hci_e, hci_r], by rw [hci_e], by simp [hci_e, hci_r], fun j ru hru => ?_,
              by rw [List.getElem?_eq_getElem (by simp [g_e, g_e0, fts_e, hc]), hft_e]⟩
            have hj : j < rc.rules.size := (Array.getElem?_eq_some_iff.mp hru).1
            have hru_eq : ru = rc.rules[j]'hj := Option.some.inj (hru.symm.trans (Array.getElem?_eq_getElem hj))
            subst hru_eq
            simp [hci_e, hci_r, hj]
          hcls_env_pfvs_nfs := fun ci hci => by
            obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hci
            have hc_rs : c < rs.size := by simpa [g_e, g_e0, cls_e] using hc
            obtain ⟨rc, hrc⟩ := hrc_of_lt c hc_rs
            obtain ⟨hci_r, hci_e, -⟩ := hspec_c c rc hrc
            have hget : g_e.cls[c]'hc = cls_e[c]'(by simp [cls_e, hc_rs]) := rfl
            rw [hget, hci_e, hci_r]; exact ⟨rfl, rfl⟩
          hctors_env_at := fun c rc hrc => by
            have hc : c < rs.size := (Array.getElem?_eq_some_iff.mp hrc).1
            obtain ⟨_, _, _, _, _, _, _, hle, hall_j⟩ := hspec_c c rc hrc
            refine ⟨ctors_e[c]'(by simp [ctors_e, hc]), List.getElem?_eq_getElem _, hle, fun j ru hru => ?_⟩
            obtain ⟨_, x_e, _, hxe, _, hcv_e, _, hnF_e, hk_r, hk_e, _, hinst_e, htc_e_at, _, _, htyN_e, _⟩ := hall_j j ru hru
            obtain ⟨hci_r, hci_e, -⟩ := hspec_c c rc hrc
            rw [hcv_e, htc_e_at] at hinst_e
            rw [hci_e] at hinst_e
            exact ⟨x_e, hxe, hcv_e, hnF_e, hk_e.trans hk_r, hinst_e, htyN_e⟩
          hg_env_tyD_cr := hg_e_lpd_and_cr.1
          hg_env_lpd := ⟨hfvsP_lpd, hg_e_lpd_and_cr.2.1, hg_e_lpd_and_cr.2.2⟩
        }⟩

/-! ## Section 4: `ModeledRecsGenBundle` and `build_uniform_recs_proof` -/

private theorem ruleBodies_getElem?_go {V : ReconView} {f : Nat} {es : List FlatEntry}
    {fop : List Nat} {peers : List _root_.Address} {nP nMot nMin : Nat}
    {us recLvls : List KLevel} {aux : Bool} {sp : List KExpr} {elim : KLevel}
    {blk : _root_.Address} {idx off : Nat} :
    ∀ (cs : List Nat) (bodies : List KExpr),
      ruleBodies V f es fop peers nP nMot nMin us recLvls aux sp elim blk idx off cs = some bodies →
      bodies.length = cs.length ∧
      ∀ (j c : Nat) (cb_r : KExpr), cs[j]? = some c → bodies[j]? = some cb_r →
        ∃ cty np, V.ctor blk idx c = some (cty, np) ∧
          FamilyRecon.ruleBody V f es fop peers cty (off + c) nP nMot nMin np us recLvls aux sp elim = some cb_r
  | [], bodies, h => by
    simp only [ruleBodies, Option.some.injEq] at h; subst h
    exact ⟨rfl, fun _ _ _ hc => by simp at hc⟩
  | c :: cs, bodies, h => by
    simp only [ruleBodies] at h
    cases hc : V.ctor blk idx c with
    | none => rw [hc] at h; cases h
    | some p =>
      rcases p with ⟨cty, np⟩
      rw [hc] at h; dsimp only at h
      cases hb : FamilyRecon.ruleBody V f es fop peers cty (off + c) nP nMot nMin np us recLvls aux sp elim with
      | none => rw [hb] at h; cases h
      | some b =>
        rw [hb] at h; dsimp only at h
        cases hr : ruleBodies V f es fop peers nP nMot nMin us recLvls aux sp elim blk idx off cs with
        | none => rw [hr] at h; simp at h
        | some rest =>
          rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          obtain ⟨hlen, hspec⟩ := ruleBodies_getElem?_go cs rest hr
          refine ⟨by simp [hlen], fun j c' cb_r hj hcb => ?_⟩
          cases j with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hj hcb
            subst hj; subst hcb; exact ⟨cty, np, hc, hb⟩
          | succ j' => exact hspec j' c' cb_r hj hcb

private theorem exprEqPW_substBVars_abstractRange {nP : Nat} {params : List KExpr}
    (hlen : params.length = nP) (hp : ∀ p < nP, ∃ d, params[p]? = some (.fvar p d)) :
    ∀ (k : Nat) (e : KExpr), e.looseBVarsBounded k = true → e.fvarsBelow nP →
      ExprEqPW (substBVars params k (e.abstractRange 0 nP k)) e
  | k, .bvar i, hlb, _ => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hlb
    simp only [Expr.abstractRange, substBVars]
    have hnot : ¬ (k ≤ i ∧ i < k + params.length) := by omega
    simp only [hnot, ↓reduceIte]; rfl
  | k, .fvar idx ty, _, hfv => by
    have hlt : idx < nP := hfv
    simp only [Expr.abstractRange, Nat.zero_le, Nat.zero_add, hlt, and_self, ↓reduceIte, Nat.sub_zero, substBVars]
    have hcond : k ≤ k + (nP - 1 - idx) ∧ k + (nP - 1 - idx) < k + params.length := by omega
    simp only [hcond, ↓reduceIte]
    have hpos : k + params.length - 1 - (k + (nP - 1 - idx)) = idx := by omega
    rw [hpos, List.getD_eq_getElem?_getD]
    obtain ⟨d, hd⟩ := hp idx hlt
    rw [hd]; rfl
  | _, .sort _, _, _ => ExprEqPW.refl _
  | _, .const _ _, _, _ => ExprEqPW.refl _
  | _, .lit _, _, _ => rfl
  | k, .app f a, hlb, hfv => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    exact ⟨exprEqPW_substBVars_abstractRange hlen hp k f hlb.1 hfv.1,
      exprEqPW_substBVars_abstractRange hlen hp k a hlb.2 hfv.2⟩
  | k, .lam t b _, hlb, hfv => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    exact ⟨exprEqPW_substBVars_abstractRange hlen hp k t hlb.1 hfv.1,
      exprEqPW_substBVars_abstractRange hlen hp (k + 1) b hlb.2 hfv.2, fun _ => rfl⟩
  | k, .forallE t b _, hlb, hfv => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    exact ⟨exprEqPW_substBVars_abstractRange hlen hp k t hlb.1 hfv.1,
      exprEqPW_substBVars_abstractRange hlen hp (k + 1) b hlb.2 hfv.2, fun _ => rfl⟩
  | k, .letE t v b _, hlb, hfv => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    exact ⟨exprEqPW_substBVars_abstractRange hlen hp k t hlb.1.1 hfv.1,
      exprEqPW_substBVars_abstractRange hlen hp k v hlb.1.2 hfv.2.1,
      exprEqPW_substBVars_abstractRange hlen hp (k + 1) b hlb.2 hfv.2.2⟩
  | k, .proj _ _ e, hlb, hfv =>
    ⟨rfl, rfl, exprEqPW_substBVars_abstractRange hlen hp k e hlb hfv⟩

private theorem uNestCrest_recNfBackMap_eqPW {spec : UniformBlockSpec .anon} {g : ClassGen .anon}
    {holes0 : List KExpr} {cvTy openedCur tyD : KExpr}
    (hgpLen : g.params.length = spec.nP)
    (hgpOk : ∀ p < spec.nP, ∃ d, g.params[p]? = some (.fvar p d) ∧ d.fvarsBelow p ∧ d.looseBVarsBounded 0 = true)
    (hmnLen : spec.memberNames.length = spec.members.length)
    (hholesLen : holes0.length = spec.members.length)
    (hholesFv : ∀ m < spec.members.length, ∃ ty, holes0[m]? = some (.fvar (spec.nP + m) ty))
    (hcvFv : cvTy.hasFvar = false) (hcvLb : cvTy.looseBVarsBounded 0 = true)
    (hcrest : uNestCrest spec.memberNames (spec.lps.map .param) g.params holes0 cvTy = some openedCur)
    (hinst : instPisWith g.params cvTy = some tyD) :
    ExprEqPW (uReplaceFVars (recNfBackMap spec.nP spec.posCtx.hi (rootMemberTargets spec g) []) openedCur) tyD := by
  have hhi : spec.posCtx.hi = spec.nP + spec.members.length := by
    simp [UniformBlockSpec.posCtx, PosCtx.hi, PosCtx.totalHoles, PosCtx.k, hmnLen]
  let rootTargets := certRootHoleTargets spec.memberNames (spec.lps.map .param) spec.nP
  have hrt_len : rootTargets.length = spec.members.length := by simp [rootTargets, certRootHoleTargets, hmnLen]
  have hrmt_len : (rootMemberTargets spec g).length = spec.members.length := by
    simp [rootMemberTargets, hmnLen]
  have hparams_ok : ∀ d ∈ g.params, d.looseBVarsBounded 0 = true ∧ d.fvarsBelow spec.nP := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hd
    obtain ⟨ty, hget, _, _⟩ := hgpOk p (hgpLen ▸ hp)
    have heq : g.params[p]'hp = .fvar p ty := Option.some.inj ((List.getElem?_eq_getElem hp).symm.trans hget)
    rw [heq]; exact ⟨rfl, hgpLen ▸ hp⟩
  have hcur_sc : openedCur.looseBVarsBounded 0 = true ∧ openedCur.fvarsBelow spec.posCtx.hi := by
    refine uNestCrest_scoping (by rw [hholesLen, hmnLen]) (by rw [hhi, hmnLen]; omega)
      (fun d hd => let ⟨h1, h2⟩ := hparams_ok d hd; ⟨h1, Expr.fvarsBelow_mono (by rw [hhi]; omega) h2⟩)
      (fun h hh => by
        obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hh
        obtain ⟨ty, hget⟩ := hholesFv m (hholesLen ▸ hm)
        have heq : holes0[m]'hm = .fvar (spec.nP + m) ty :=
          Option.some.inj ((List.getElem?_eq_getElem hm).symm.trans hget)
        rw [heq]; exact ⟨rfl, by rw [hhi]; show spec.nP + m < spec.nP + spec.members.length; omega⟩)
      hcvFv hcvLb hcrest
  have hconc_args : g.params.map (·.abstractRange 0 spec.nP 0) = Typing.certBvarsDesc (md := .anon) spec.nP spec.nP := by
    have hcbd : Typing.certBvarsDesc (md := .anon) spec.nP spec.nP = (List.range spec.nP).map fun p => Expr.bvar (spec.nP - 1 - p) := by
      have hgo : ∀ (top n : Nat), n ≤ top →
          Typing.certBvarsDesc (md := .anon) top n = (List.range n).map fun p => Expr.bvar (top - 1 - p) := by
        intro top n; induction n generalizing top with
        | zero => intro _; rfl
        | succ n ih =>
          intro hle
          simp only [Typing.certBvarsDesc, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.sub_zero]
          congr 1
          rw [ih (top - 1) (by omega)]
          apply List.map_congr_left; intro p _
          simp only [Function.comp_apply]; congr 1; omega
      exact hgo spec.nP spec.nP (Nat.le_refl _)
    rw [hcbd]
    refine List.ext_getElem (by simp [hgpLen]) fun p hp1 hp2 => ?_
    have hp : p < spec.nP := by simpa using hp2
    obtain ⟨d, hd, _, _⟩ := hgpOk p hp
    have hgp : g.params[p]'(hgpLen.symm ▸ hp) = .fvar p d :=
      Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hd)
    simp only [List.getElem_map, hgp, Expr.abstractRange, Nat.zero_le, Nat.zero_add, hp, and_self, ↓reduceIte,
      Nat.sub_zero, List.getElem_range]
  have hinst_conc : Ix.Kernel.Expr.instPisAtLift (Typing.certBvarsDesc spec.nP spec.nP) cvTy =
      some (certSubstHoles spec.nP spec.posCtx.hi rootTargets 0 0 openedCur) := by
    refine certSubstHoles_uNestCrest (Nat.le_refl spec.nP) (by rw [hhi, hmnLen])
      (by rw [certBvarsDesc_length, hgpLen]) (fun m hm => hholesFv m (hmnLen ▸ hm))
      (fun m hm => by
        have hm' : m < spec.members.length := hmnLen ▸ hm
        simp only [rootTargets, certRootHoleTargets, Nat.sub_self, Nat.zero_add, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_range (hmnLen.symm ▸ hm'), Option.map_some, Option.getD_some])
      (fun k i d hd => by
        have hi_lt : i < spec.nP := hgpLen ▸ (List.getElem?_eq_some_iff.mp hd).1
        obtain ⟨ty, hty, _, _⟩ := hgpOk i hi_lt
        have hd_eq : d = .fvar i ty := Option.some.inj (hd.symm.trans hty)
        simp only [hd_eq, certSubstHoles, hi_lt, ↓reduceIte]
        have hget_c : (Typing.certBvarsDesc (md := .anon) spec.nP spec.nP).getD i (.sort .zero) =
            (.bvar (spec.nP - 1 - i) : KExpr) := by
          rw [← hconc_args, List.getD_eq_getElem?_getD, List.getElem?_map, hd, hd_eq]
          simp [Expr.abstractRange, hi_lt]
        rw [hget_c, Expr.liftLooseBVars]; simp only [Nat.zero_le, ↓reduceIte]; congr 1; omega)
      hcvFv hcrest
  have hback : ExprEqPW (uReplaceFVars (recNfBackMap spec.nP spec.posCtx.hi (rootMemberTargets spec g) []) openedCur)
      (substBVars g.params 0 (certSubstHoles spec.nP spec.posCtx.hi rootTargets 0 0 openedCur)) := by
    have h := exprEqPW_uReplaceFVars_recNfBackMap_certSubstHoles
      (nP := spec.nP) (hi := spec.posCtx.hi) (loc := 0) (gParams := g.params) (dfvs := [])
      (concTargets := rootTargets) (fvarTargets := rootMemberTargets spec g)
      (by rw [hhi]; omega) hgpLen (fun p hp => let ⟨d, hd, _, _⟩ := hgpOk p hp; ⟨d, hd⟩)
      (Nat.le_refl 0) (by rw [hrt_len, hhi]; omega) (by rw [hrmt_len, hhi]; omega)
      (fun m hm => by
        have hm' : m < spec.members.length := by rw [hhi] at hm; omega
        have hrt_m : rootTargets.getD m (.sort .zero) =
            Expr.mkAppN (.const (spec.memberNames.getD m default) (spec.lps.map .param))
              (Typing.certBvarsDesc spec.nP spec.nP) := by
          simp only [rootTargets, certRootHoleTargets, List.getD_eq_getElem?_getD,
            List.getElem?_map, List.getElem?_range (hmnLen.symm ▸ hm'), Option.map_some, Option.getD_some]
        have hrmt_m : (rootMemberTargets spec g).getD m default =
            Expr.mkAppN (.const (spec.memberNames.getD m default) (spec.lps.map .param)) g.params := by
          simp only [rootMemberTargets, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range hm', Option.map_some, Option.getD_some]
        rw [hrt_m, hrmt_m]
        refine ⟨(hasFvar_lbb_mkAppN_mrg rfl rfl fun a ha => ?_).2, ?_⟩
        · rw [← hconc_args] at ha
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
          obtain ⟨d, hd, _, _⟩ := hgpOk i (hgpLen ▸ hi)
          have hgp : g.params[i]'hi = .fvar i d := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hd)
          rw [hgp]; simp [Expr.abstractRange, hgpLen ▸ hi, Expr.hasFvar, Expr.looseBVarsBounded]; omega
        · rw [Decl.substBVars_mkAppN]
          apply ExprEqPW.of_eq; congr 1
          rw [← hconc_args, List.map_map]
          refine List.ext_getElem (by simp) fun p hp1 hp2 => ?_
          have hp : p < spec.nP := hgpLen ▸ hp1
          obtain ⟨d, hd, _, _⟩ := hgpOk p hp
          have hgp : g.params[p]'hp1 = .fvar p d := Option.some.inj ((List.getElem?_eq_getElem hp1).symm.trans hd)
          simp only [List.getElem_map, Function.comp_apply, hgp, Expr.abstractRange, Nat.zero_le, Nat.zero_add, hp,
            and_self, ↓reduceIte, Nat.sub_zero, substBVars]
          have hcond : spec.nP - 1 - p < g.params.length := by omega
          simp only [hcond, and_self, ↓reduceIte]
          have hidx : g.params.length - 1 - (spec.nP - 1 - p) = p := by omega
          rw [hidx, List.getD_eq_getElem?_getD, hd]; rfl)
      0 openedCur hcur_sc.1 (by simpa using hcur_sc.2)
    simpa using h
  have hcv_ab : cvTy.abstractRange 0 spec.nP 0 = cvTy := Decl.abstractRange_of_hasFvar_false hcvFv
  rw [← hconc_args, ← hcv_ab] at hinst_conc
  obtain ⟨res', hinst', hres'_fv, hres'_ab⟩ := Decl.instPisWith_of_instPisAtLift g.params
    (Decl.fvarsBelow_of_hasFvar_false _ hcvFv) hparams_ok hinst_conc
  have hres'_eq : res' = tyD := Option.some.inj (hinst'.symm.trans hinst)
  rw [hres'_eq] at hres'_fv hres'_ab
  have htyD_lb : tyD.looseBVarsBounded 0 = true :=
    Decl.instPisWith_looseBVarsBounded g.params hcvLb (fun a ha => (hparams_ok a ha).1) hinst
  rw [← hres'_ab] at hback
  exact Ix.Kernel.Model.Uniform.ExprEqPW.trans hback
    (exprEqPW_substBVars_abstractRange hgpLen (fun p hp => let ⟨d, hd, _, _⟩ := hgpOk p hp; ⟨d, hd⟩) 0 tyD htyD_lb hres'_fv)

private theorem env_ind_block_disj_mrg {t : Ix.Kernel.RoleTable} {R_use Ec : Ixon.Env}
    {env : Env .anon} {ib : _root_.Address} {cib : Ixon.Constant} {msB : Array Ixon.MutConst}
    (htwf : t.wf = true) (hpin : PreludePinned t) (hdec : Ingress.EnvDecoded Ec)
    (hnd : (env.consts.map ConstantInfo.name).Nodup)
    (hpins : ∀ k : Ix.Kernel.BasisKind, ∀ ci ∈ k.declsA, ci ∈ env.consts)
    (hInd : IndBlockFacts t Ec env)
    (hR_le_Ec : ∀ y c, recordOf R_use y = some c → recordOf Ec y = some c)
    (hR_cl : UsedClosed R_use)
    (hR_bas : ∀ a c', recordOf StoreInhabit.basisStore a = some c' → recordOf R_use a = some c')
    (hprov : ∀ ci ∈ (claimedEnv env).consts,
      (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨
      ∃ a, KeptIn t (recordOf R_use) (fun y => R_use.blobs.get? y) a ci)
    (hcibEc : recordOf Ec ib = some cib) (hmsB : cib.info = .muts msB)
    (hmem_rec : ∀ m < msB.size, ∃ cm, recordOf Ec (Core.iprjAddr ib m) = some cm ∧
      cm.info = .iPrj ⟨m.toUInt64, ib⟩) :
    let memberNames := (List.range msB.size).map fun i => Core.keyOf t (Core.iprjAddr ib i)
    ∀ C cvC capsC, env.find? C = some (.indInfo cvC capsC) →
      memberNames.contains C = false →
      ∀ x ∈ capsC.all, memberNames.contains x = false ∧
        ∀ cvX capsX, env.find? x = some (.indInfo cvX capsX) → capsX.nparams = capsC.nparams := by
  intro memberNames C cvC capsC hfind hnotM x hx
  cases hres : Ix.Kernel.reservedBasisNames.contains C with
  | true =>
    have hmem_res : C ∈ Ix.Kernel.reservedBasisNames := List.mem_of_elem_eq_true hres
    have hrole_b := List.all_eq_true.mp reservedBasisNames_role_mrg _ hmem_res
    obtain ⟨r, hr_ord, hC_r⟩ : ∃ r ∈ TableInhabit.basisRoleOrder, C = .role r := by
      cases hk : C with
      | role r => rw [hk] at hrole_b; exact ⟨r, List.mem_of_elem_eq_true hrole_b, rfl⟩
      | id _ => rw [hk] at hrole_b; cases hrole_b
      | aux _ _ => rw [hk] at hrole_b; cases hrole_b
    have hall_sing : capsC.all = [C] ∨ capsC.all = [] := by
      have h1 : (TableInhabit.basisEnv.consts.all fun ci =>
          match ci with | .indInfo cv caps => caps.all == [cv.name] || caps.all == [] | _ => true) = true := by
        decide +kernel
      obtain ⟨ci_b, hf_b, ⟨kind, hmem_k⟩⟩ := StoreInhabit.basisEnv_find hr_ord
      have hname_b : ci_b.name = .role r := Core.WhnfAux.name_of_find hf_b
      have hf_e : env.find? (.role r) = some ci_b := by
        rw [← hname_b]; exact Ix.Cert.AcceptedKeys.find?_name_of_nodup hnd ci_b (hpins kind ci_b hmem_k)
      rw [hC_r] at hfind
      have hci_eq : ci_b = .indInfo cvC capsC := Option.some.inj (hf_e.symm.trans hfind)
      obtain ⟨hmb, _⟩ := basisEnv_find_mem (hci_eq ▸ hf_b)
      have h2 := List.all_eq_true.mp h1 (.indInfo cvC capsC) hmb
      simp only [Bool.or_eq_true, beq_iff_eq] at h2
      rcases h2 with h2 | h2
      · have hcvC_nm : cvC.name = C := (Core.WhnfAux.name_of_find hfind).trans hC_r.symm
        left; rw [h2, hcvC_nm]
      · right; exact h2
    rcases hall_sing with hs | he
    · rw [hs, List.mem_singleton] at hx; subst hx
      refine ⟨hnotM, fun cvX capsX hfx => ?_⟩
      exact (ConstantInfo.indInfo.inj (Option.some.inj (hfx.symm.trans hfind))).2 ▸ rfl
    · rw [he] at hx; cases hx
  | false =>
    have hmem_env : ConstantInfo.indInfo cvC capsC ∈ (claimedEnv env).consts := by
      rw [claimedEnv, List.mem_filter]
      refine ⟨Ix.Kernel.Semantics.Env.find?_mem hfind, ?_⟩
      have hnmC : (ConstantInfo.indInfo cvC capsC).name = C := Core.WhnfAux.name_of_find hfind
      unfold isModelAux; rw [hnmC]
      cases hCk : C with
      | aux b d => exact (hInd.ind_not_aux (hCk ▸ hfind)).elim
      | role _ | id _ => rfl
    have hbr_mrg : ∀ k : Ix.Kernel.BasisKind, ∀ ci ∈ (k.declsA : List (ConstantInfo .anon)),
        Ix.Kernel.reservedBasisNames.contains ci.name = true := by
      intro k; cases k <;> decide +kernel
    have hkept : ∃ a, KeptIn t (recordOf R_use) (fun y => R_use.blobs.get? y) a (.indInfo cvC capsC) := by
      rcases hprov _ hmem_env with ⟨_, h⟩ | ⟨kind, hk⟩ | h
      · cases h
      · exfalso
        have hkn : (ConstantInfo.indInfo cvC capsC).name = C := Core.WhnfAux.name_of_find hfind
        have h1 := hbr_mrg kind _ hk; rw [hkn, hres] at h1; cases h1
      · exact h
    obtain ⟨a, _, ci₀, hr₀, hst⟩ := hkept
    have hkn : ci₀.name = Core.keyOf t a := Typing.readsIn_name hr₀
    have hC_a : C = Core.keyOf t a := (Core.WhnfAux.name_of_find hfind).symm.trans (hst.name_eq.trans hkn)
    subst hC_a
    obtain ⟨cm, hcmR, hbody⟩ := hr₀
    have hcmEc : recordOf Ec a = some cm := hR_le_Ec a cm hcmR
    have hcmAt : Ix.Cert.recordAt Ec a = some cm := (Typing.recordOf_eq_recordAt_of_decoded hdec a).symm.trans hcmEc
    have hip_ex : ∃ ip, cm.info = .iPrj ip := by
      cases hci : cm.info with
      | iPrj ip => exact ⟨ip, rfl⟩
      | defn d =>
        rw [hci] at hbody; dsimp only [ReadsRecord, DefnReads] at hbody
        rcases hbody with ⟨-, _, _, -, -, hsh⟩
        cases hdk : d.kind <;> (rw [hdk] at hsh; dsimp only [DefnShape] at hsh)
        · rcases hsh with ⟨_, hci₀⟩; rw [hci₀] at hst; cases hst.2
        · rw [hsh] at hst; cases hst.2
        · rw [hsh] at hst; cases hst.2
      | axio _ =>
        rw [hci] at hbody; dsimp only [ReadsRecord, AxiomReads] at hbody
        rcases hbody with ⟨-, -, _, -, hci₀⟩; rw [hci₀] at hst; cases hst.2
      | quot _ =>
        exfalso
        rw [hci] at hbody; dsimp only [ReadsRecord, QuotReads] at hbody
        obtain ⟨_, -, -, hslot⟩ := hbody
        have hmem_q := List.mem_of_getElem? hslot
        have h1 := hbr_mrg .quotK ci₀ hmem_q
        rw [hkn, hres] at h1; cases h1
      | recr _ =>
        rw [hci] at hbody; dsimp only [ReadsRecord, RecReads] at hbody
        rcases hbody with ⟨-, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hci₀⟩
        rw [hci₀] at hst; cases hst.2
      | dPrj _ =>
        rw [hci] at hbody; dsimp only [ReadsRecord, DefnReads] at hbody
        rcases hbody with ⟨_, _, d, -, _, _, -, -, hsh⟩
        cases hdk : d.kind <;> (rw [hdk] at hsh; dsimp only [DefnShape] at hsh)
        · rcases hsh with ⟨_, hci₀⟩; rw [hci₀] at hst; cases hst.2
        · rw [hsh] at hst; cases hst.2
        · rw [hsh] at hst; cases hst.2
      | cPrj _ =>
        rw [hci] at hbody; dsimp only [ReadsRecord, CtorReads] at hbody
        obtain ⟨_, _, _, _, -, -, -, -, -, -, -, -, _, -, hci₀⟩ := hbody
        rw [hci₀] at hst; cases hst.2
      | rPrj _ =>
        rw [hci] at hbody; dsimp only [ReadsRecord, RecReads] at hbody
        obtain ⟨_, _, _, -, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hci₀⟩ := hbody
        rw [hci₀] at hst; cases hst.2
      | muts _ =>
        rw [hci] at hbody; exact False.elim hbody
    obtain ⟨ip, hip⟩ := hip_ex
    obtain ⟨cb, ms, ak, hcbAt, hcb_i, hak_pos, hak_le, hak_lt, hpref, hmems, hkind⟩ :=
      hInd.nonBasisBlocks hfind hres hcmAt hip
    have hcbEc : recordOf Ec ip.block = some cb := (Typing.recordOf_eq_recordAt_of_decoded hdec ip.block).trans hcbAt
    rw [hip] at hbody; dsimp only [ReadsRecord] at hbody
    obtain ⟨cb', ms', ind_self, ⟨hcb'R, hms', hind_self, -, ha_mem, -⟩, -⟩ := hbody
    have hcb_eq : cb' = cb := Option.some.inj ((hR_le_Ec ip.block cb' hcb'R).symm.trans hcbEc); subst cb'
    have hms_eq : ms' = ms := Ixon.ConstantInfo.muts.inj (hms'.symm.trans hcb_i); subst ms'
    have ha_can : a = Core.iprjAddr ip.block ip.idx.toNat := by
      rw [ha_mem]; exact LoadedReads.memberAddr_indc ip.block ip.idx.toNat ind_self
    have hip_lt : ip.idx.toNat < ak :=
      (hpref ip.idx.toNat (Array.getElem?_eq_some_iff.mp hind_self).1).mp ⟨ind_self, hind_self⟩
    obtain ⟨⟨cvS, capsS, hfS, hS_all, hS_np, -⟩, -⟩ := hmems ip.idx.toNat hip_lt ind_self hind_self
    have hcapsC_eq : capsC = capsS :=
      (ConstantInfo.indInfo.inj (Option.some.inj ((ha_can ▸ hfind).symm.trans hfS))).2
    rw [hcapsC_eq, hS_all] at hx
    obtain ⟨m, hm_r, rfl⟩ := List.mem_map.mp hx
    have hm_ak : m < ak := List.mem_range.mp hm_r
    obtain ⟨ind_m, hind_m⟩ := (hpref m (Nat.lt_of_lt_of_le hm_ak hak_le)).mpr hm_ak
    obtain ⟨⟨cvM, capsM, hfM, _, hM_np, -⟩, -⟩ := hmems m hm_ak ind_m hind_m
    refine ⟨?_, fun cvX capsX hfX => ?_⟩
    · cases hcont : memberNames.contains (Core.keyOf t (Core.iprjAddr ip.block m)) with
      | false => rfl
      | true =>
        exfalso
        have hmem_mn : Core.keyOf t (Core.iprjAddr ip.block m) ∈ memberNames := List.mem_of_elem_eq_true hcont
        obtain ⟨m', hm'_r, hm'_eq⟩ := List.mem_map.mp hmem_mn
        have hm'_lt : m' < msB.size := List.mem_range.mp hm'_r
        have haddr_eq : Core.iprjAddr ib m' = Core.iprjAddr ip.block m := Core.keyOf_inj htwf hm'_eq
        have hrec_m : recordOf R_use (Core.iprjAddr ip.block m) = some (memberProjection ip.block m (.indc ind_m)) := by
          simpa [LoadedReads.memberAddr_indc] using (hR_cl.2 ip.block cb ms hcb'R hcb_i m (.indc ind_m) hind_m).1
        obtain ⟨cm', hcm'_Ec, hcm'_info⟩ := hmem_rec m' hm'_lt
        have hrec_m_Ec : recordOf Ec (Core.iprjAddr ib m') = some (memberProjection ip.block m (.indc ind_m)) := by
          rw [haddr_eq]; exact hR_le_Ec _ _ hrec_m
        have hcm_eq : cm' = memberProjection ip.block m (.indc ind_m) :=
          Option.some.inj (hcm'_Ec.symm.trans hrec_m_Ec)
        rw [hcm_eq] at hcm'_info
        have hblk_eq : ib = ip.block := (congrArg Ixon.InductiveProj.block (Ixon.ConstantInfo.iPrj.inj hcm'_info)).symm
        subst hblk_eq
        have hcb_ib : cb = cib := Option.some.inj (hcbEc.symm.trans hcibEc); subst cb
        have hms_ib : ms = msB := Ixon.ConstantInfo.muts.inj (hcb_i.symm.trans hmsB); subst ms
        have hip_lt_msB : ip.idx.toNat < msB.size := Nat.lt_of_lt_of_le hip_lt hak_le
        have hself_in : Core.keyOf t a ∈ memberNames := by
          rw [ha_can]; exact List.mem_map.mpr ⟨ip.idx.toNat, List.mem_range.mpr hip_lt_msB, rfl⟩
        have hself_c : memberNames.contains (Core.keyOf t a) = true := List.elem_eq_true_of_mem hself_in
        rw [hself_c] at hnotM; cases hnotM
    · have hcapsX_eq : capsX = capsM :=
        (ConstantInfo.indInfo.inj (Option.some.inj (hfX.symm.trans hfM))).2
      rw [hcapsX_eq, hM_np, hcapsC_eq, hS_np]
      rcases hkind with ⟨hak1, -⟩ | ⟨_, hcert⟩
      · have hm0 : m = 0 := by omega
        have hi0 : ip.idx.toNat = 0 := by omega
        subst hm0; rw [hi0] at hind_self
        have hind_eq : ind_m = ind_self := Ixon.MutConst.indc.inj (Option.some.inj (hind_m.symm.trans hind_self))
        rw [hind_eq]
      · exact hcert.elim fun d => by
          obtain ⟨ind1, h1, hnp1, _, _⟩ := d.ms_indc m (Nat.lt_of_lt_of_le hm_ak hak_le)
          obtain ⟨ind2, h2, hnp2, _, _⟩ := d.ms_indc ip.idx.toNat (Nat.lt_of_lt_of_le hip_lt hak_le)
          have e1 : ind_m = ind1 := Ixon.MutConst.indc.inj (Option.some.inj (hind_m.symm.trans h1))
          have e2 : ind_self = ind2 := Ixon.MutConst.indc.inj (Option.some.inj (hind_self.symm.trans h2))
          rw [e1, e2, hnp1, hnp2]

private theorem constsResolve_of_exprLvEq_mrg {env : Env .anon} :
    ∀ {e₁ e₂ : KExpr}, ExprLvEq e₁ e₂ → e₁.constsResolve env = e₂.constsResolve env := by
  intro e₁ e₂ h
  induction h with
  | bvar | sort _ | lit | const _ => rfl
  | fvar _ ih => exact ih
  | app _ _ ihf iha => simp [Expr.constsResolve, ihf, iha]
  | lam _ _ iht ihb | forallE _ _ iht ihb => simp [Expr.constsResolve, iht, ihb]
  | letE _ _ _ iht ihv ihb => simp [Expr.constsResolve, iht, ihv, ihb]
  | proj _ ih => simp [Expr.constsResolve, ih]

private theorem hasFvar_of_exprLvEq_mrg :
    ∀ {e₁ e₂ : KExpr}, ExprLvEq e₁ e₂ → e₁.hasFvar = e₂.hasFvar := by
  intro e₁ e₂ h
  induction h with
  | bvar | fvar _ | sort _ | const _ | lit => rfl
  | app _ _ ihf iha => simp [Expr.hasFvar, ihf, iha]
  | lam _ _ iht ihb | forallE _ _ iht ihb => simp [Expr.hasFvar, iht, ihb]
  | letE _ _ _ iht ihv ihb => simp [Expr.hasFvar, iht, ihv, ihb]
  | proj _ ih => exact ih

private theorem lbb_of_exprLvEq_mrg :
    ∀ {e₁ e₂ : KExpr}, ExprLvEq e₁ e₂ → ∀ k, e₁.looseBVarsBounded k = e₂.looseBVarsBounded k := by
  intro e₁ e₂ h
  induction h with
  | bvar | fvar _ | sort _ | const _ | lit => intro _; rfl
  | app _ _ ihf iha => intro k; simp [Expr.looseBVarsBounded, ihf k, iha k]
  | lam _ _ iht ihb | forallE _ _ iht ihb => intro k; simp [Expr.looseBVarsBounded, iht k, ihb (k + 1)]
  | letE _ _ _ iht ihv ihb => intro k; simp [Expr.looseBVarsBounded, iht k, ihv k, ihb (k + 1)]
  | proj _ ih => intro k; exact ih k

private theorem wscoped_mono_mrg {d₁ d₂ : Nat} (hle : d₁ ≤ d₂) :
    ∀ {e : KExpr}, Expr.WScoped d₁ e → Expr.WScoped d₂ e := by
  intro e
  induction e with
  | fvar idx ty _ =>
    intro h; simp only [Expr.WScoped] at h ⊢; exact ⟨Nat.lt_of_lt_of_le h.1 hle, h.2⟩
  | app _ _ ihf iha =>
    intro h; simp only [Expr.WScoped] at h ⊢; exact ⟨ihf h.1, iha h.2⟩
  | lam _ _ _ iht ihb | forallE _ _ _ iht ihb =>
    intro h; simp only [Expr.WScoped] at h ⊢; exact ⟨iht h.1, ihb h.2⟩
  | letE _ _ _ _ iht ihv ihb =>
    intro h; simp only [Expr.WScoped] at h ⊢; exact ⟨iht h.1, ihv h.2.1, ihb h.2.2⟩
  | proj _ _ _ ih =>
    intro h; simp only [Expr.WScoped] at h ⊢; exact ih h
  | bvar _ | sort _ | const _ _ | lit _ =>
    intro _; simp [Expr.WScoped]

private theorem wscoped_instantiate1_mrg {d : Nat} {v : KExpr} (hv : Expr.WScoped d v) :
    ∀ (c : Nat) {e : KExpr}, Expr.WScoped d e → Expr.WScoped d (e.instantiate1 v c) := by
  intro c e
  induction e generalizing c with
  | bvar i =>
    intro _; simp only [Expr.instantiate1]
    split; exact hv; split <;> simp [Expr.WScoped]
  | fvar idx ty _ => intro h; exact h
  | sort _ | const _ _ | lit _ => intro _; simp [Expr.instantiate1, Expr.WScoped]
  | app _ _ ihf iha =>
    intro h; simp only [Expr.WScoped] at h; simp only [Expr.instantiate1, Expr.WScoped]; exact ⟨ihf c h.1, iha c h.2⟩
  | lam _ _ _ iht ihb | forallE _ _ _ iht ihb =>
    intro h; simp only [Expr.WScoped] at h; simp only [Expr.instantiate1, Expr.WScoped]; exact ⟨iht c h.1, ihb (c + 1) h.2⟩
  | letE _ _ _ _ iht ihv ihb =>
    intro h; simp only [Expr.WScoped] at h; simp only [Expr.instantiate1, Expr.WScoped]; exact ⟨iht c h.1, ihv c h.2.1, ihb (c + 1) h.2.2⟩
  | proj _ _ _ ih =>
    intro h; simp only [Expr.WScoped] at h; simp only [Expr.instantiate1, Expr.WScoped]; exact ih c h

private theorem lpd_instantiate1_mrg {lps : List LevelParam} {v : KExpr}
    (hv : v.allLevelParamsDefined lps = true) :
    ∀ (c : Nat) {e : KExpr}, e.allLevelParamsDefined lps = true →
      (e.instantiate1 v c).allLevelParamsDefined lps = true := by
  intro c e
  induction e generalizing c with
  | bvar i =>
    intro _; simp only [Expr.instantiate1]
    split; exact hv; split <;> rfl
  | fvar _ _ _ | sort _ | const _ _ | lit _ => intro h; exact h
  | app _ _ ihf iha =>
    intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨ihf c h.1, iha c h.2⟩
  | lam _ _ _ iht ihb | forallE _ _ _ iht ihb =>
    intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨⟨iht c h.1.1, ihb (c + 1) h.1.2⟩, h.2⟩
  | letE _ _ _ _ iht ihv ihb =>
    intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨⟨iht c h.1.1, ihv c h.1.2⟩, ihb (c + 1) h.2⟩
  | proj _ _ _ ih => intro h; exact ih c h

private theorem cr_instantiate1_mrg {env : Env .anon} {v : KExpr}
    (hv : v.constsResolve env = true) :
    ∀ (c : Nat) {e : KExpr}, e.constsResolve env = true →
      (e.instantiate1 v c).constsResolve env = true := by
  intro c e
  induction e generalizing c with
  | bvar i =>
    intro _; simp only [Expr.instantiate1]
    split; exact hv; split <;> rfl
  | fvar _ _ _ | sort _ | const _ _ | lit _ => intro h; exact h
  | app _ _ ihf iha =>
    intro h; simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨ihf c h.1, iha c h.2⟩
  | lam _ _ _ iht ihb | forallE _ _ _ iht ihb =>
    intro h; simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨iht c h.1, ihb (c + 1) h.2⟩
  | letE _ _ _ _ iht ihv ihb =>
    intro h; simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨⟨iht c h.1.1, ihv c h.1.2⟩, ihb (c + 1) h.2⟩
  | proj _ _ _ ih =>
    intro h; simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨h.1, ih c h.2⟩

private theorem wscoped_substBVars_mrg {d : Nat} {vs : List KExpr}
    (hvs : ∀ v ∈ vs, Expr.WScoped d v) :
    ∀ (k : Nat) {e : KExpr}, e.hasFvar = false → Expr.WScoped d (substBVars vs k e) := by
  intro k e
  induction e generalizing k with
  | bvar i =>
    intro _; simp only [substBVars]
    split
    · rename_i h
      have hlt : k + vs.length - 1 - i < vs.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact hvs _ (List.getElem_mem hlt)
    · simp [Expr.WScoped]
  | fvar _ _ _ => intro h; simp [Expr.hasFvar] at h
  | sort _ | const _ _ | lit _ => intro _; simp [substBVars, Expr.WScoped]
  | app _ _ ihf iha =>
    intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [substBVars, Expr.WScoped]; exact ⟨ihf k h.1, iha k h.2⟩
  | lam _ _ _ iht ihb | forallE _ _ _ iht ihb =>
    intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [substBVars, Expr.WScoped]; exact ⟨iht k h.1, ihb (k + 1) h.2⟩
  | letE _ _ _ _ iht ihv ihb =>
    intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [substBVars, Expr.WScoped]; exact ⟨iht k h.1.1, ihv k h.1.2, ihb (k + 1) h.2⟩
  | proj _ _ _ ih =>
    intro h; simp only [substBVars, Expr.WScoped]; exact ih k h

private theorem fvarLeavesMatch_substBVars_mrg {fvs vs : List KExpr}
    (hvs : ∀ v ∈ vs, FvarLeavesMatch fvs v) :
    ∀ (k : Nat) {e : KExpr}, e.hasFvar = false → FvarLeavesMatch fvs (substBVars vs k e) := by
  intro k e
  induction e generalizing k with
  | bvar i =>
    intro _; simp only [substBVars]
    split
    · rename_i h
      have hlt : k + vs.length - 1 - i < vs.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact hvs _ (List.getElem_mem hlt)
    · intro _ hl; simp [Expr.fvarLeaves] at hl
  | fvar _ _ _ => intro h; simp [Expr.hasFvar] at h
  | sort _ | const _ _ | lit _ => intro _ _ hl; simp [substBVars, Expr.fvarLeaves] at hl
  | app _ _ ihf iha =>
    intro h l hl; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [substBVars, Expr.fvarLeaves, List.mem_append] at hl
    rcases hl with hl | hl; exact ihf k h.1 l hl; exact iha k h.2 l hl
  | lam _ _ _ iht ihb | forallE _ _ _ iht ihb =>
    intro h l hl; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [substBVars, Expr.fvarLeaves, List.mem_append] at hl
    rcases hl with hl | hl; exact iht k h.1 l hl; exact ihb (k + 1) h.2 l hl
  | letE _ _ _ _ iht ihv ihb =>
    intro h l hl; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [substBVars, Expr.fvarLeaves, List.mem_append] at hl
    rcases hl with (hl | hl) | hl
    exact iht k h.1.1 l hl; exact ihv k h.1.2 l hl; exact ihb (k + 1) h.2 l hl
  | proj _ _ _ ih =>
    intro h l hl; simp only [substBVars, Expr.fvarLeaves] at hl; exact ih k h l hl

private theorem cr_substBVars_mrg {env : Env .anon} {vs : List KExpr}
    (hvs : ∀ v ∈ vs, v.constsResolve env = true) :
    ∀ (k : Nat) {e : KExpr}, e.constsResolve env = true →
      (substBVars vs k e).constsResolve env = true := by
  intro k e
  induction e generalizing k with
  | bvar i =>
    intro _; simp only [substBVars]
    split
    · rename_i h
      have hlt : k + vs.length - 1 - i < vs.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact hvs _ (List.getElem_mem hlt)
    · rfl
  | fvar _ _ _ | sort _ | const _ _ | lit _ => intro h; exact h
  | app _ _ ihf iha =>
    intro h; simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp [substBVars, Expr.constsResolve, ihf k h.1, iha k h.2]
  | lam _ _ _ iht ihb | forallE _ _ _ iht ihb =>
    intro h; simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp [substBVars, Expr.constsResolve, iht k h.1, ihb (k + 1) h.2]
  | letE _ _ _ _ iht ihv ihb =>
    intro h; simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp [substBVars, Expr.constsResolve, iht k h.1.1, ihv k h.1.2, ihb (k + 1) h.2]
  | proj _ _ _ ih =>
    intro h; simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp [substBVars, Expr.constsResolve, h.1, ih k h.2]

private theorem uInstPisWith_lpd_ws_cr_mrg {env : Env .anon} {lps : List LevelParam} {d : Nat} :
    ∀ {args : List KExpr} {e inst : KExpr},
      (∀ a ∈ args, a.allLevelParamsDefined lps = true ∧ Expr.WScoped d a ∧ a.constsResolve env = true) →
      e.allLevelParamsDefined lps = true → Expr.WScoped d e → e.constsResolve env = true →
      uInstPisWith args e = some inst →
      inst.allLevelParamsDefined lps = true ∧ Expr.WScoped d inst ∧ inst.constsResolve env = true
  | [], _, _, _, hl, hw, hc, hi => by cases hi; exact ⟨hl, hw, hc⟩
  | a :: rest, .forallE _ b _, _, ha, hl, hw, hc, hi => by
    simp only [Expr.allLevelParamsDefined, Expr.constsResolve, Bool.and_eq_true] at hl hc
    simp only [Expr.WScoped] at hw
    obtain ⟨hal, haw, hac⟩ := ha a (List.mem_cons_self ..)
    exact uInstPisWith_lpd_ws_cr_mrg
      (fun x hx => ha x (List.mem_cons_of_mem _ hx))
      (lpd_instantiate1_mrg hal 0 hl.1.2)
      (wscoped_instantiate1_mrg haw 0 hw.2)
      (cr_instantiate1_mrg hac 0 hc.2) hi
  | _ :: _, .bvar _, _, _, _, _, _, hi | _ :: _, .fvar _ _, _, _, _, _, _, hi
  | _ :: _, .sort _, _, _, _, _, _, hi | _ :: _, .const _ _, _, _, _, _, _, hi
  | _ :: _, .app _ _, _, _, _, _, _, hi | _ :: _, .lam _ _ _, _, _, _, _, _, hi
  | _ :: _, .letE _ _ _ _, _, _, _, _, _, hi | _ :: _, .lit _, _, _, _, _, _, hi
  | _ :: _, .proj _ _ _, _, _, _, _, _, hi => by cases hi

private theorem uReplaceApps_lpd_cr_mrg {env : Env .anon} {lps : List LevelParam}
    {names : List KKey} {us : List Level} {nPh : Nat} :
    ∀ {e : KExpr},
      e.allLevelParamsDefined lps = true → e.constsResolve env = true →
      (uReplaceApps (uNestCanonSub names us nPh) 0 nPh e).allLevelParamsDefined lps = true ∧
      (uReplaceApps (uNestCanonSub names us nPh) 0 nPh e).constsResolve env = true := by
  have hhole : ∀ {e h : KExpr},
      Ix.Kernel.Model.Uniform.uAppHole? (uNestCanonSub names us nPh) 0 nPh e = some h →
      h.allLevelParamsDefined lps = true ∧ h.constsResolve env = true := by
    intro e h hu
    unfold Ix.Kernel.Model.Uniform.uAppHole? at hu
    cases hp : Ix.Kernel.Model.Uniform.uPhApp? 0 e nPh with
    | none => rw [hp] at hu; cases hu
    | some p =>
      rw [hp] at hu; simp only [Option.bind_some, uNestCanonSub] at hu
      split at hu
      · cases hfi : names.findIdx? (· == p.1) with
        | none => rw [hfi] at hu; cases hu
        | some m => rw [hfi] at hu; injection hu with hh; subst hh; exact ⟨rfl, rfl⟩
      · cases hu
  intro e
  induction e with
  | bvar _ | fvar _ _ _ | sort _ | lit _ => intro hl hc; exact ⟨hl, hc⟩
  | const c ls =>
    intro hl hc; simp only [uReplaceApps]
    cases hu : Ix.Kernel.Model.Uniform.uAppHole? (uNestCanonSub names us nPh) 0 nPh (.const c ls) with
    | none => exact ⟨hl, hc⟩
    | some h => exact hhole hu
  | app f a ihf iha =>
    intro hl hc
    simp only [Expr.allLevelParamsDefined, Expr.constsResolve, Bool.and_eq_true] at hl hc
    simp only [uReplaceApps]
    cases hu : Ix.Kernel.Model.Uniform.uAppHole? (uNestCanonSub names us nPh) 0 nPh (.app f a) with
    | none =>
      obtain ⟨h1, h2⟩ := ihf hl.1 hc.1; obtain ⟨h3, h4⟩ := iha hl.2 hc.2
      exact ⟨by simp [Expr.allLevelParamsDefined, h1, h3], by simp [Expr.constsResolve, h2, h4]⟩
    | some h => exact hhole hu
  | lam _ _ _ iht ihb | forallE _ _ _ iht ihb =>
    intro hl hc
    simp only [Expr.allLevelParamsDefined, Expr.constsResolve, Bool.and_eq_true] at hl hc
    obtain ⟨h1, h2⟩ := iht hl.1.1 hc.1; obtain ⟨h3, h4⟩ := ihb hl.1.2 hc.2
    exact ⟨by simp [uReplaceApps, Expr.allLevelParamsDefined, h1, h3, hl.2],
      by simp [uReplaceApps, Expr.constsResolve, h2, h4]⟩
  | letE _ _ _ _ iht ihv ihb =>
    intro hl hc
    simp only [Expr.allLevelParamsDefined, Expr.constsResolve, Bool.and_eq_true] at hl hc
    obtain ⟨h1, h2⟩ := iht hl.1.1 hc.1.1; obtain ⟨h3, h4⟩ := ihv hl.1.2 hc.1.2
    obtain ⟨h5, h6⟩ := ihb hl.2 hc.2
    exact ⟨by simp [uReplaceApps, Expr.allLevelParamsDefined, h1, h3, h5],
      by simp [uReplaceApps, Expr.constsResolve, h2, h4, h6]⟩
  | proj _ _ _ ih =>
    intro hl hc; simp only [Expr.constsResolve, Bool.and_eq_true] at hc
    obtain ⟨h1, h2⟩ := ih hl hc.2
    exact ⟨h1, by simp [uReplaceApps, Expr.constsResolve, hc.1, h2]⟩

private theorem uReplaceFVars_uNestKeyMap_lpd_ws_cr {env : Env .anon} {lps : List LevelParam} {hi : Nat}
    {ds holes : List KExpr}
    (hds : ∀ d ∈ ds, d.allLevelParamsDefined lps = true ∧ Expr.WScoped hi d ∧ d.constsResolve env = true)
    (hholes : ∀ h ∈ holes, h.allLevelParamsDefined lps = true ∧ Expr.WScoped hi h ∧ h.constsResolve env = true) :
    ∀ {e : KExpr},
      e.fvarsBelow (ds.length + holes.length) →
      e.allLevelParamsDefined lps = true → e.constsResolve env = true →
      (uReplaceFVars (uNestKeyMap ds holes) e).allLevelParamsDefined lps = true ∧
      Expr.WScoped hi (uReplaceFVars (uNestKeyMap ds holes) e) ∧
      (uReplaceFVars (uNestKeyMap ds holes) e).constsResolve env = true := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ =>
    intro _ hl hc; exact ⟨hl, by simp [uReplaceFVars, Expr.WScoped], hc⟩
  | fvar idx _ _ =>
    intro hfb _ _
    have hlt : idx < ds.length + holes.length := hfb
    simp only [uReplaceFVars, uNestKeyMap]
    by_cases h1 : idx < ds.length
    · simp only [h1, ↓reduceIte, List.getElem?_eq_getElem h1, Option.getD_some]
      exact hds _ (List.getElem_mem h1)
    · have h2 : idx - ds.length < holes.length := by omega
      simp only [h1, ↓reduceIte, List.getElem?_eq_getElem h2, Option.getD_some]
      exact hholes _ (List.getElem_mem h2)
  | app _ _ ihf iha =>
    intro hfb hl hc
    simp only [Expr.allLevelParamsDefined, Expr.constsResolve, Bool.and_eq_true] at hl hc
    obtain ⟨h1, h2, h3⟩ := ihf hfb.1 hl.1 hc.1
    obtain ⟨h4, h5, h6⟩ := iha hfb.2 hl.2 hc.2
    exact ⟨by simp [uReplaceFVars, Expr.allLevelParamsDefined, h1, h4],
      by simp [uReplaceFVars, Expr.WScoped]; exact ⟨h2, h5⟩,
      by simp [uReplaceFVars, Expr.constsResolve, h3, h6]⟩
  | lam _ _ _ iht ihb | forallE _ _ _ iht ihb =>
    intro hfb hl hc
    simp only [Expr.allLevelParamsDefined, Expr.constsResolve, Bool.and_eq_true] at hl hc
    obtain ⟨h1, h2, h3⟩ := iht hfb.1 hl.1.1 hc.1
    obtain ⟨h4, h5, h6⟩ := ihb hfb.2 hl.1.2 hc.2
    exact ⟨by simp [uReplaceFVars, Expr.allLevelParamsDefined, h1, h4, hl.2],
      by simp [uReplaceFVars, Expr.WScoped]; exact ⟨h2, h5⟩,
      by simp [uReplaceFVars, Expr.constsResolve, h3, h6]⟩
  | letE _ _ _ _ iht ihv ihb =>
    intro hfb hl hc
    simp only [Expr.allLevelParamsDefined, Expr.constsResolve, Bool.and_eq_true] at hl hc
    obtain ⟨h1, h2, h3⟩ := iht hfb.1 hl.1.1 hc.1.1
    obtain ⟨h4, h5, h6⟩ := ihv hfb.2.1 hl.1.2 hc.1.2
    obtain ⟨h7, h8, h9⟩ := ihb hfb.2.2 hl.2 hc.2
    exact ⟨by simp [uReplaceFVars, Expr.allLevelParamsDefined, h1, h4, h7],
      by simp [uReplaceFVars, Expr.WScoped]; exact ⟨h2, h5, h8⟩,
      by simp [uReplaceFVars, Expr.constsResolve, h3, h6, h9]⟩
  | proj _ _ _ ih =>
    intro hfb hl hc
    simp only [Expr.constsResolve, Bool.and_eq_true] at hc
    obtain ⟨h1, h2, h3⟩ := ih hfb hl hc.2
    exact ⟨h1, by simp [uReplaceFVars, Expr.WScoped]; exact h2,
      by simp [uReplaceFVars, Expr.constsResolve, hc.1, h3]⟩

private theorem uNestCrest_lpd_ws_cr {env : Env .anon} {lps : List LevelParam} {hi : Nat}
    {names : List KKey} {us : List Level} {ds holes : List KExpr} {cty openedCur : KExpr}
    (hholes_len : holes.length = names.length)
    (hds : ∀ d ∈ ds, d.allLevelParamsDefined lps = true ∧ Expr.WScoped hi d ∧ d.constsResolve env = true)
    (hholes : ∀ h ∈ holes, h.allLevelParamsDefined lps = true ∧ Expr.WScoped hi h ∧ h.constsResolve env = true)
    (hcty_fv : cty.hasFvar = false) (hcty_lpd : cty.allLevelParamsDefined lps = true)
    (hcty_cr : cty.constsResolve env = true)
    (hcrest : uNestCrest names us ds holes cty = some openedCur) :
    openedCur.allLevelParamsDefined lps = true ∧ Expr.WScoped hi openedCur ∧ openedCur.constsResolve env = true := by
  unfold uNestCrest Ix.Kernel.Model.Uniform.uNestCanonCrest at hcrest
  cases hi1 : uInstPisWith (Ix.Kernel.Model.Uniform.uNestPhs ds.length) cty with
  | none => rw [hi1] at hcrest; cases hcrest
  | some e1 =>
    rw [hi1] at hcrest; simp only [Option.map_some, Option.some.injEq] at hcrest; subst hcrest
    have hphs_ok : ∀ a ∈ Ix.Kernel.Model.Uniform.uNestPhs (md := .anon) ds.length,
        a.allLevelParamsDefined lps = true ∧ Expr.WScoped ds.length a ∧ a.constsResolve env = true := by
      intro a ha
      obtain ⟨i, hi', rfl⟩ := List.mem_map.mp ha
      exact ⟨rfl, by simp [Expr.WScoped, List.mem_range.mp hi'], rfl⟩
    obtain ⟨he1_lpd, he1_ws, he1_cr⟩ := uInstPisWith_lpd_ws_cr_mrg hphs_ok hcty_lpd
      (Ix.Kernel.Expr.WScoped.of_not_hasFvar hcty_fv) hcty_cr hi1
    have he2_fb : (uReplaceApps (uNestCanonSub names us ds.length) 0 ds.length e1).fvarsBelow (ds.length + holes.length) := by
      rw [hholes_len]
      exact uReplaceApps_uNestCanonSub_fvarsBelow he1_ws.fvarsBelow
    obtain ⟨he2_lpd, he2_cr⟩ := uReplaceApps_lpd_cr_mrg (names := names) (us := us) (nPh := ds.length) he1_lpd he1_cr
    exact uReplaceFVars_uNestKeyMap_lpd_ws_cr hds hholes he2_fb he2_lpd he2_cr

private theorem lbb_instantiate1_mrg {v : KExpr} (hv : v.looseBVarsBounded 0 = true) :
    ∀ {e : KExpr} (c : Nat), e.looseBVarsBounded (c + 1) = true →
      (e.instantiate1 v c).looseBVarsBounded c = true := by
  intro e
  induction e with
  | bvar i =>
    intro c h
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h
    simp only [Expr.instantiate1]
    by_cases h1 : i = c
    · simp only [h1, ↓reduceIte]; exact lbb_mono_mrg (Nat.zero_le c) hv
    · by_cases h2 : i > c
      · simp only [h1, h2, ↓reduceIte, Expr.looseBVarsBounded, decide_eq_true_eq]; omega
      · simp only [h1, h2, ↓reduceIte, Expr.looseBVarsBounded, decide_eq_true_eq]; omega
  | fvar _ _ _ | sort _ | const _ _ | lit _ => intro _ _; rfl
  | app _ _ ihf iha =>
    intro c h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp [Expr.instantiate1, Expr.looseBVarsBounded, ihf c h.1, iha c h.2]
  | lam _ _ _ iht ihb | forallE _ _ _ iht ihb =>
    intro c h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp [Expr.instantiate1, Expr.looseBVarsBounded, iht c h.1, ihb (c + 1) h.2]
  | letE _ _ _ _ iht ihv ihb =>
    intro c h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp [Expr.instantiate1, Expr.looseBVarsBounded, iht c h.1.1, ihv c h.1.2, ihb (c + 1) h.2]
  | proj _ _ _ ih => intro c h; exact ih c h

private theorem openPisAtFvars_lpd_ws_cr_mrg {env : Env .anon} {lps : List LevelParam} :
    ∀ (n d : Nat) {e rest : KExpr} {fvs : List KExpr},
      Expr.WScoped d e → e.looseBVarsBounded 0 = true →
      e.allLevelParamsDefined lps = true → e.constsResolve env = true →
      openPisAtFvars n e d = some (fvs, rest) →
      fvs.length = n ∧
      (∀ i fv, fvs[i]? = some fv →
        ∃ ty, fv = .fvar (d + i) ty ∧ Expr.WScoped (d + i) ty ∧ ty.fvarsBelow (d + i) ∧
          ty.looseBVarsBounded 0 = true ∧ ty.allLevelParamsDefined lps = true ∧ ty.constsResolve env = true) ∧
      Expr.WScoped (d + n) rest ∧ rest.looseBVarsBounded 0 = true ∧
      rest.allLevelParamsDefined lps = true ∧ rest.constsResolve env = true
  | 0, d, _, _, _, hw, hlb, hl, hc, hop => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
    obtain ⟨rfl, rfl⟩ := hop
    exact ⟨rfl, (fun _ _ h => by cases h), hw, hlb, hl, hc⟩
  | n + 1, d, .forallE dm bo _, rest, fvs, hw, hlb, hl, hc, hop => by
    simp only [openPisAtFvars] at hop
    cases ho : openPisAtFvars n (bo.instantiate1 (.fvar d dm)) (d + 1) with
    | none => rw [ho] at hop; cases hop
    | some p =>
      rcases p with ⟨restFvs, r⟩
      rw [ho] at hop; simp only [Option.some.injEq, Prod.mk.injEq] at hop
      obtain ⟨rfl, rfl⟩ := hop
      simp only [Expr.WScoped] at hw
      simp only [Expr.looseBVarsBounded, Expr.allLevelParamsDefined, Expr.constsResolve, Bool.and_eq_true] at hlb hl hc
      have hfv_ws : Expr.WScoped (d + 1) (.fvar d dm) := by simp [Expr.WScoped, hw.1]
      have hbi_ws : Expr.WScoped (d + 1) (bo.instantiate1 (.fvar d dm)) :=
        wscoped_instantiate1_mrg hfv_ws 0 (wscoped_mono_mrg (Nat.le_succ d) hw.2)
      have hbi_lb : (bo.instantiate1 (.fvar d dm)).looseBVarsBounded 0 = true :=
        lbb_instantiate1_mrg (v := .fvar d dm) rfl 0 hlb.2
      have hbi_lpd : (bo.instantiate1 (.fvar d dm)).allLevelParamsDefined lps = true :=
        lpd_instantiate1_mrg (v := .fvar d dm) hl.1.1 0 hl.1.2
      have hbi_cr : (bo.instantiate1 (.fvar d dm)).constsResolve env = true :=
        cr_instantiate1_mrg (v := .fvar d dm) hc.1 0 hc.2
      obtain ⟨hlen, hspec, hr_ws, hr_lb, hr_lpd, hr_cr⟩ :=
        openPisAtFvars_lpd_ws_cr_mrg n (d + 1) hbi_ws hbi_lb hbi_lpd hbi_cr ho
      refine ⟨by simp [hlen], fun i fv hi => ?_,
        by rwa [Nat.add_assoc, Nat.add_comm 1 n] at hr_ws, hr_lb, hr_lpd, hr_cr⟩
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
        exact ⟨dm, rfl, hw.1, hw.1.fvarsBelow, hlb.1, hl.1.1, hc.1⟩
      | succ i' =>
        simp only [List.getElem?_cons_succ] at hi
        obtain ⟨ty, rfl, h1, h2, h3, h4, h5⟩ := hspec i' fv hi
        exact ⟨ty, by rw [Nat.add_assoc, Nat.add_comm 1 i'],
          by rwa [Nat.add_assoc, Nat.add_comm 1 i'] at h1,
          by rwa [Nat.add_assoc, Nat.add_comm 1 i'] at h2, h3, h4, h5⟩
  | _ + 1, _, .bvar _, _, _, _, _, _, _, hop | _ + 1, _, .fvar _ _, _, _, _, _, _, _, hop
  | _ + 1, _, .sort _, _, _, _, _, _, _, hop | _ + 1, _, .const _ _, _, _, _, _, _, _, hop
  | _ + 1, _, .app _ _, _, _, _, _, _, _, hop | _ + 1, _, .lam _ _ _, _, _, _, _, _, _, hop
  | _ + 1, _, .letE _ _ _ _, _, _, _, _, _, _, hop | _ + 1, _, .lit _, _, _, _, _, _, _, hop
  | _ + 1, _, .proj _ _ _, _, _, _, _, _, _, hop => by simp [openPisAtFvars] at hop

private theorem mentions_true_not_memberFree_cr {env : Env .anon} {V : FlatView} {B : _root_.Address}
    {memberNames : List KKey}
    (hpeer : ∀ k, (env.find? k).isSome = true → Binding.FamilyFlat.peer V B k = some true → k ∈ memberNames) :
    ∀ {e : KExpr}, e.constsResolve env = true →
      Binding.FamilyFlat.mentions V B e = some true → exprMemberFree memberNames e = false
  | .bvar _, _, h | .fvar _ _, _, h | .sort _, _, h | .lit _, _, h => by simp [Binding.FamilyFlat.mentions] at h
  | .const k _, hc, hm => by
    simp only [exprMemberFree, Bool.not_eq_false', List.contains_iff_mem]
    exact hpeer k (by simpa [Expr.constsResolve] using hc) hm
  | .app _ _, hc, hm => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at hc
    simp only [Binding.FamilyFlat.mentions] at hm
    simp only [exprMemberFree, Bool.and_eq_false_iff]
    cases h1 : Binding.FamilyFlat.mentions V B _ with
    | none => rw [h1] at hm; cases hm
    | some b =>
      rw [h1] at hm
      cases b with
      | true => exact Or.inl (mentions_true_not_memberFree_cr hpeer hc.1 h1)
      | false => exact Or.inr (mentions_true_not_memberFree_cr hpeer hc.2 hm)
  | .lam _ _ _, hc, hm | .forallE _ _ _, hc, hm => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at hc
    simp only [Binding.FamilyFlat.mentions] at hm
    simp only [exprMemberFree, Bool.and_eq_false_iff]
    cases h1 : Binding.FamilyFlat.mentions V B _ with
    | none => rw [h1] at hm; cases hm
    | some b =>
      rw [h1] at hm
      cases b with
      | true => exact Or.inl (mentions_true_not_memberFree_cr hpeer hc.1 h1)
      | false => exact Or.inr (mentions_true_not_memberFree_cr hpeer hc.2 hm)
  | .letE _ _ _ _, hc, hm => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at hc
    simp only [Binding.FamilyFlat.mentions] at hm
    simp only [exprMemberFree, Bool.and_eq_false_iff]
    cases h1 : Binding.FamilyFlat.mentions V B _ with
    | none => rw [h1] at hm; cases hm
    | some b1 =>
      rw [h1] at hm
      cases b1 with
      | true => exact Or.inl (Or.inl (mentions_true_not_memberFree_cr hpeer hc.1.1 h1))
      | false =>
        dsimp only [Binding.FamilyFlat.orB] at hm
        cases h2 : Binding.FamilyFlat.mentions V B _ with
        | none => rw [h2] at hm; cases hm
        | some b2 =>
          rw [h2] at hm
          cases b2 with
          | true => exact Or.inl (Or.inr (mentions_true_not_memberFree_cr hpeer hc.1.2 h2))
          | false => exact Or.inr (mentions_true_not_memberFree_cr hpeer hc.2 hm)
  | .proj _ _ _, hc, hm => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at hc
    simp only [exprMemberFree, Bool.and_eq_false_iff]
    exact Or.inr (mentions_true_not_memberFree_cr hpeer hc.2 hm)

private theorem keyAddr_eq_keyOf_of_find_mrg {t : Ix.Kernel.RoleTable} {R_use : Ixon.Env}
    {env : Env .anon} (htwf : t.wf = true)
    (hprov : ∀ ci ∈ (claimedEnv env).consts,
      (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨
      ∃ a, KeptIn t (recordOf R_use) (fun y => R_use.blobs.get? y) a ci) :
    ∀ k a, (env.find? k).isSome = true → Binding.FamilyFlat.keyAddr t k = some a → k = Core.keyOf t a := by
  intro k a hfk ha
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hfk
  have hname : ci.name = k := Ix.Kernel.Semantics.Env.find?_name hci
  cases hk : k with
  | role r =>
    simp only [hk, Binding.FamilyFlat.keyAddr] at ha
    exact (Core.keyOf_of_addressOf htwf ha).symm
  | aux _ _ => simp [hk, Binding.FamilyFlat.keyAddr] at ha
  | id x =>
    simp only [hk, Binding.FamilyFlat.keyAddr, Option.some.injEq] at ha; subst ha
    have hnot_aux : isModelAux ci = false := by simp [isModelAux, hname, hk]
    have hmem_cl : ci ∈ (claimedEnv env).consts := by
      rw [claimedEnv, List.mem_filter]
      exact ⟨Ix.Kernel.Semantics.Env.find?_mem hci, by simp [hnot_aux]⟩
    rcases hprov ci hmem_cl with ⟨tbl, rfl⟩ | hpb | ⟨a', -, ci₀, hr₀, hst⟩
    · simp [ConstantInfo.name, ConstantInfo.toConstantVal, Ix.Kernel.projTableName] at hname
      rw [hk] at hname; cases hname
    · obtain ⟨r, hr, -⟩ := pinnedBasis_role_mrg hpb; rw [hname, hk] at hr; cases hr
    · have hkn := Typing.readsIn_name hr₀
      rw [hst.name_eq.symm, hname, hk] at hkn
      have hka' := Binding.FamilyFlat.keyAddr_keyOf htwf a'
      rw [← hkn, Binding.FamilyFlat.keyAddr] at hka'
      injection hka' with ha_eq; subst ha_eq
      exact hkn

private theorem certSubstHoles_of_fvarsBelow_nP {nP hi : Nat} {targets : List KExpr} :
    ∀ (k : Nat) {e : KExpr}, e.fvarsBelow nP →
      certSubstHoles nP hi targets 0 k e = e.abstractRange 0 nP k := by
  intro k e
  induction e generalizing k with
  | bvar _ | sort _ | const _ _ | lit _ => intro _; rfl
  | fvar idx _ _ =>
    intro hfb; have hlt : idx < nP := hfb
    simp [certSubstHoles, Expr.abstractRange, hlt, Nat.zero_le]
  | app _ _ ihf iha =>
    intro hfb; simp [certSubstHoles, Expr.abstractRange, ihf k hfb.1, iha k hfb.2]
  | lam _ _ _ iht ihb | forallE _ _ _ iht ihb =>
    intro hfb; simp [certSubstHoles, Expr.abstractRange, iht k hfb.1, ihb (k + 1) hfb.2]
  | letE _ _ _ _ iht ihv ihb =>
    intro hfb; simp [certSubstHoles, Expr.abstractRange, iht k hfb.1, ihv k hfb.2.1, ihb (k + 1) hfb.2.2]
  | proj _ _ _ ih =>
    intro hfb; simp [certSubstHoles, Expr.abstractRange, ih k hfb]

private theorem uReplaceFVars_uNestKeyMap_of_fvarsBelow_nP {ds holes : List KExpr}
    (hp : ∀ p < ds.length, ∃ d, ds[p]? = some (.fvar p d)) :
    ∀ {e : KExpr}, e.fvarsBelow ds.length →
      ExprEqPW (uReplaceFVars (uNestKeyMap ds holes) e) e
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => ExprEqPW.refl _
  | .fvar idx _, hfb => by
    have hlt : idx < ds.length := hfb
    obtain ⟨d, hd⟩ := hp idx hlt
    simp only [uReplaceFVars, uNestKeyMap, hlt, ↓reduceIte, hd, Option.getD_some]
    exact rfl
  | .app _ _, hfb =>
    ⟨uReplaceFVars_uNestKeyMap_of_fvarsBelow_nP hp hfb.1,
      uReplaceFVars_uNestKeyMap_of_fvarsBelow_nP hp hfb.2⟩
  | .lam _ _ _, hfb | .forallE _ _ _, hfb =>
    ⟨uReplaceFVars_uNestKeyMap_of_fvarsBelow_nP hp hfb.1,
      uReplaceFVars_uNestKeyMap_of_fvarsBelow_nP hp hfb.2, fun _ => rfl⟩
  | .letE _ _ _ _, hfb =>
    ⟨uReplaceFVars_uNestKeyMap_of_fvarsBelow_nP hp hfb.1,
      uReplaceFVars_uNestKeyMap_of_fvarsBelow_nP hp hfb.2.1,
      uReplaceFVars_uNestKeyMap_of_fvarsBelow_nP hp hfb.2.2⟩
  | .proj _ _ _, hfb => ⟨rfl, rfl, uReplaceFVars_uNestKeyMap_of_fvarsBelow_nP hp hfb⟩

private theorem abstractRange_substBVarsPh_mrg (nP : Nat) :
    ∀ (k : Nat) {e : KExpr}, e.hasFvar = false → e.looseBVarsBounded (nP + k) = true →
      (Typing.substBVarsPh nP k e).abstractRange 0 nP k = e := by
  intro k e
  induction e generalizing k with
  | bvar i =>
    intro _ hlb
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hlb
    simp only [Typing.substBVarsPh]
    by_cases h1 : k ≤ i ∧ i < k + nP
    · simp only [h1, and_self, ↓reduceIte, Expr.abstractRange, Nat.zero_le, Nat.zero_add,
        show k + nP - 1 - i < nP by omega, Nat.sub_zero]
      congr 1; omega
    · simp only [h1, ↓reduceIte, Expr.abstractRange]
  | fvar _ _ _ => intro hfv _; simp [Expr.hasFvar] at hfv
  | sort _ | const _ _ | lit _ => intro _ _; rfl
  | app _ _ ihf iha =>
    intro hfv hlb
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp [Typing.substBVarsPh, Expr.abstractRange, ihf k hfv.1 hlb.1, iha k hfv.2 hlb.2]
  | lam _ b _ iht ihb | forallE _ b _ iht ihb =>
    intro hfv hlb
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    have hlb2 : b.looseBVarsBounded (nP + (k + 1)) = true := by rw [show nP + (k + 1) = nP + k + 1 by omega]; exact hlb.2
    simp [Typing.substBVarsPh, Expr.abstractRange, iht k hfv.1 hlb.1, ihb (k + 1) hfv.2 hlb2]
  | letE _ _ b _ iht ihv ihb =>
    intro hfv hlb
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    have hlb2 : b.looseBVarsBounded (nP + (k + 1)) = true := by rw [show nP + (k + 1) = nP + k + 1 by omega]; exact hlb.2
    simp [Typing.substBVarsPh, Expr.abstractRange, iht k hfv.1.1 hlb.1.1, ihv k hfv.1.2 hlb.1.2, ihb (k + 1) hfv.2 hlb2]
  | proj _ _ _ ih =>
    intro hfv hlb; simp [Typing.substBVarsPh, Expr.abstractRange, ih k hfv hlb]

private theorem exprEqPW_abstractRange_mrg (d n : Nat) :
    ∀ (k : Nat) {e₁ e₂ : KExpr}, ExprEqPW e₁ e₂ →
      ExprEqPW (e₁.abstractRange d n k) (e₂.abstractRange d n k)
  | _, .bvar _, .bvar _, h => h
  | k, .fvar i _, .fvar j _, h => by
    have hij : i = j := h; subst hij
    simp only [Expr.abstractRange]; split <;> rfl
  | _, .sort _, .sort _, h => h
  | _, .const _ _, .const _ _, h => h
  | _, .lit _, .lit _, h => h
  | k, .app _ _, .app _ _, ⟨hf, ha⟩ =>
    ⟨exprEqPW_abstractRange_mrg d n k hf, exprEqPW_abstractRange_mrg d n k ha⟩
  | k, .lam _ _ _, .lam _ _ _, ⟨ht, hb, hp⟩ | k, .forallE _ _ _, .forallE _ _ _, ⟨ht, hb, hp⟩ =>
    ⟨exprEqPW_abstractRange_mrg d n k ht, exprEqPW_abstractRange_mrg d n (k + 1) hb, hp⟩
  | k, .letE _ _ _ _, .letE _ _ _ _, ⟨ht, hv, hb⟩ =>
    ⟨exprEqPW_abstractRange_mrg d n k ht, exprEqPW_abstractRange_mrg d n k hv,
      exprEqPW_abstractRange_mrg d n (k + 1) hb⟩
  | k, .proj _ _ _, .proj _ _ _, ⟨h1, h2, hx⟩ => ⟨h1, h2, exprEqPW_abstractRange_mrg d n k hx⟩
  | _, .bvar _, .fvar _ _, h | _, .bvar _, .sort _, h | _, .bvar _, .const _ _, h | _, .bvar _, .app _ _, h
  | _, .bvar _, .lam _ _ _, h | _, .bvar _, .forallE _ _ _, h | _, .bvar _, .letE _ _ _ _, h | _, .bvar _, .lit _, h | _, .bvar _, .proj _ _ _, h
  | _, .fvar _ _, .bvar _, h | _, .fvar _ _, .sort _, h | _, .fvar _ _, .const _ _, h | _, .fvar _ _, .app _ _, h
  | _, .fvar _ _, .lam _ _ _, h | _, .fvar _ _, .forallE _ _ _, h | _, .fvar _ _, .letE _ _ _ _, h | _, .fvar _ _, .lit _, h | _, .fvar _ _, .proj _ _ _, h
  | _, .sort _, .bvar _, h | _, .sort _, .fvar _ _, h | _, .sort _, .const _ _, h | _, .sort _, .app _ _, h
  | _, .sort _, .lam _ _ _, h | _, .sort _, .forallE _ _ _, h | _, .sort _, .letE _ _ _ _, h | _, .sort _, .lit _, h | _, .sort _, .proj _ _ _, h
  | _, .const _ _, .bvar _, h | _, .const _ _, .fvar _ _, h | _, .const _ _, .sort _, h | _, .const _ _, .app _ _, h
  | _, .const _ _, .lam _ _ _, h | _, .const _ _, .forallE _ _ _, h | _, .const _ _, .letE _ _ _ _, h | _, .const _ _, .lit _, h | _, .const _ _, .proj _ _ _, h
  | _, .app _ _, .bvar _, h | _, .app _ _, .fvar _ _, h | _, .app _ _, .sort _, h | _, .app _ _, .const _ _, h
  | _, .app _ _, .lam _ _ _, h | _, .app _ _, .forallE _ _ _, h | _, .app _ _, .letE _ _ _ _, h | _, .app _ _, .lit _, h | _, .app _ _, .proj _ _ _, h
  | _, .lam _ _ _, .bvar _, h | _, .lam _ _ _, .fvar _ _, h | _, .lam _ _ _, .sort _, h | _, .lam _ _ _, .const _ _, h
  | _, .lam _ _ _, .app _ _, h | _, .lam _ _ _, .forallE _ _ _, h | _, .lam _ _ _, .letE _ _ _ _, h | _, .lam _ _ _, .lit _, h | _, .lam _ _ _, .proj _ _ _, h
  | _, .forallE _ _ _, .bvar _, h | _, .forallE _ _ _, .fvar _ _, h | _, .forallE _ _ _, .sort _, h | _, .forallE _ _ _, .const _ _, h
  | _, .forallE _ _ _, .app _ _, h | _, .forallE _ _ _, .lam _ _ _, h | _, .forallE _ _ _, .letE _ _ _ _, h | _, .forallE _ _ _, .lit _, h | _, .forallE _ _ _, .proj _ _ _, h
  | _, .letE _ _ _ _, .bvar _, h | _, .letE _ _ _ _, .fvar _ _, h | _, .letE _ _ _ _, .sort _, h | _, .letE _ _ _ _, .const _ _, h
  | _, .letE _ _ _ _, .app _ _, h | _, .letE _ _ _ _, .lam _ _ _, h | _, .letE _ _ _ _, .forallE _ _ _, h | _, .letE _ _ _ _, .lit _, h | _, .letE _ _ _ _, .proj _ _ _, h
  | _, .lit _, .bvar _, h | _, .lit _, .fvar _ _, h | _, .lit _, .sort _, h | _, .lit _, .const _ _, h
  | _, .lit _, .app _ _, h | _, .lit _, .lam _ _ _, h | _, .lit _, .forallE _ _ _, h | _, .lit _, .letE _ _ _ _, h | _, .lit _, .proj _ _ _, h
  | _, .proj _ _ _, .bvar _, h | _, .proj _ _ _, .fvar _ _, h | _, .proj _ _ _, .sort _, h | _, .proj _ _ _, .const _ _, h
  | _, .proj _ _ _, .app _ _, h | _, .proj _ _ _, .lam _ _ _, h | _, .proj _ _ _, .forallE _ _ _, h | _, .proj _ _ _, .letE _ _ _ _, h | _, .proj _ _ _, .lit _, h =>
    False.elim h

private theorem certSubstHoles_exprEqPW_mrg {nP hi : Nat} {targets : List KExpr} :
    ∀ (loc k : Nat) {e₁ e₂ : KExpr}, ExprEqPW e₁ e₂ →
      ExprEqPW (certSubstHoles nP hi targets loc k e₁) (certSubstHoles nP hi targets loc k e₂)
  | _, _, .bvar _, .bvar _, h => h
  | loc, k, .fvar i _, .fvar j _, h => by
    have hij : i = j := h; subst hij
    simp only [certSubstHoles]; split
    · exact ExprEqPW.refl _
    · split
      · exact ExprEqPW.refl _
      · split
        · exact ExprEqPW.refl _
        · rfl
  | _, _, .sort _, .sort _, h => h
  | _, _, .const _ _, .const _ _, h => h
  | _, _, .lit _, .lit _, h => h
  | loc, k, .app _ _, .app _ _, ⟨hf, ha⟩ =>
    ⟨certSubstHoles_exprEqPW_mrg loc k hf, certSubstHoles_exprEqPW_mrg loc k ha⟩
  | loc, k, .lam _ _ _, .lam _ _ _, ⟨ht, hb, hp⟩ | loc, k, .forallE _ _ _, .forallE _ _ _, ⟨ht, hb, hp⟩ =>
    ⟨certSubstHoles_exprEqPW_mrg loc k ht, certSubstHoles_exprEqPW_mrg loc (k + 1) hb, hp⟩
  | loc, k, .letE _ _ _ _, .letE _ _ _ _, ⟨ht, hv, hb⟩ =>
    ⟨certSubstHoles_exprEqPW_mrg loc k ht, certSubstHoles_exprEqPW_mrg loc k hv,
      certSubstHoles_exprEqPW_mrg loc (k + 1) hb⟩
  | loc, k, .proj _ _ _, .proj _ _ _, ⟨h1, h2, hx⟩ => ⟨h1, h2, certSubstHoles_exprEqPW_mrg loc k hx⟩
  | _, _, .bvar _, .fvar _ _, h | _, _, .bvar _, .sort _, h | _, _, .bvar _, .const _ _, h | _, _, .bvar _, .app _ _, h
  | _, _, .bvar _, .lam _ _ _, h | _, _, .bvar _, .forallE _ _ _, h | _, _, .bvar _, .letE _ _ _ _, h | _, _, .bvar _, .lit _, h | _, _, .bvar _, .proj _ _ _, h
  | _, _, .fvar _ _, .bvar _, h | _, _, .fvar _ _, .sort _, h | _, _, .fvar _ _, .const _ _, h | _, _, .fvar _ _, .app _ _, h
  | _, _, .fvar _ _, .lam _ _ _, h | _, _, .fvar _ _, .forallE _ _ _, h | _, _, .fvar _ _, .letE _ _ _ _, h | _, _, .fvar _ _, .lit _, h | _, _, .fvar _ _, .proj _ _ _, h
  | _, _, .sort _, .bvar _, h | _, _, .sort _, .fvar _ _, h | _, _, .sort _, .const _ _, h | _, _, .sort _, .app _ _, h
  | _, _, .sort _, .lam _ _ _, h | _, _, .sort _, .forallE _ _ _, h | _, _, .sort _, .letE _ _ _ _, h | _, _, .sort _, .lit _, h | _, _, .sort _, .proj _ _ _, h
  | _, _, .const _ _, .bvar _, h | _, _, .const _ _, .fvar _ _, h | _, _, .const _ _, .sort _, h | _, _, .const _ _, .app _ _, h
  | _, _, .const _ _, .lam _ _ _, h | _, _, .const _ _, .forallE _ _ _, h | _, _, .const _ _, .letE _ _ _ _, h | _, _, .const _ _, .lit _, h | _, _, .const _ _, .proj _ _ _, h
  | _, _, .app _ _, .bvar _, h | _, _, .app _ _, .fvar _ _, h | _, _, .app _ _, .sort _, h | _, _, .app _ _, .const _ _, h
  | _, _, .app _ _, .lam _ _ _, h | _, _, .app _ _, .forallE _ _ _, h | _, _, .app _ _, .letE _ _ _ _, h | _, _, .app _ _, .lit _, h | _, _, .app _ _, .proj _ _ _, h
  | _, _, .lam _ _ _, .bvar _, h | _, _, .lam _ _ _, .fvar _ _, h | _, _, .lam _ _ _, .sort _, h | _, _, .lam _ _ _, .const _ _, h
  | _, _, .lam _ _ _, .app _ _, h | _, _, .lam _ _ _, .forallE _ _ _, h | _, _, .lam _ _ _, .letE _ _ _ _, h | _, _, .lam _ _ _, .lit _, h | _, _, .lam _ _ _, .proj _ _ _, h
  | _, _, .forallE _ _ _, .bvar _, h | _, _, .forallE _ _ _, .fvar _ _, h | _, _, .forallE _ _ _, .sort _, h | _, _, .forallE _ _ _, .const _ _, h
  | _, _, .forallE _ _ _, .app _ _, h | _, _, .forallE _ _ _, .lam _ _ _, h | _, _, .forallE _ _ _, .letE _ _ _ _, h | _, _, .forallE _ _ _, .lit _, h | _, _, .forallE _ _ _, .proj _ _ _, h
  | _, _, .letE _ _ _ _, .bvar _, h | _, _, .letE _ _ _ _, .fvar _ _, h | _, _, .letE _ _ _ _, .sort _, h | _, _, .letE _ _ _ _, .const _ _, h
  | _, _, .letE _ _ _ _, .app _ _, h | _, _, .letE _ _ _ _, .lam _ _ _, h | _, _, .letE _ _ _ _, .forallE _ _ _, h | _, _, .letE _ _ _ _, .lit _, h | _, _, .letE _ _ _ _, .proj _ _ _, h
  | _, _, .lit _, .bvar _, h | _, _, .lit _, .fvar _ _, h | _, _, .lit _, .sort _, h | _, _, .lit _, .const _ _, h
  | _, _, .lit _, .app _ _, h | _, _, .lit _, .lam _ _ _, h | _, _, .lit _, .forallE _ _ _, h | _, _, .lit _, .letE _ _ _ _, h | _, _, .lit _, .proj _ _ _, h
  | _, _, .proj _ _ _, .bvar _, h | _, _, .proj _ _ _, .fvar _ _, h | _, _, .proj _ _ _, .sort _, h | _, _, .proj _ _ _, .const _ _, h
  | _, _, .proj _ _ _, .app _ _, h | _, _, .proj _ _ _, .lam _ _ _, h | _, _, .proj _ _ _, .forallE _ _ _, h | _, _, .proj _ _ _, .letE _ _ _ _, h | _, _, .proj _ _ _, .lit _, h =>
    False.elim h

private theorem buildFlatSlots_slots_lpd_cond {cls : List (TargetMajor .anon)}
    {ctors : List (List (ClassCtor .anon))} (hlen : ctors.length = cls.length) :
    let slots := buildFlatSlots cls ctors
    ∀ s < slots.length, match slots.getD s default with
      | .motive _ =>
        ((List.range s).filter fun s' => match slots.getD s' default with
          | .motive _ => true | _ => false).length < cls.length
      | .minor c _ _ => c < cls.length := by
  intro slots s hs
  by_cases hlt : s < cls.length
  · have hget := Decl.buildFlatSlots_getElem?_motive (ctors := ctors) (List.getElem?_eq_getElem hlt)
    rw [List.getD_eq_getElem?_getD, hget, Option.getD_some]
    exact Nat.lt_of_le_of_lt (by simpa using List.length_filter_le _ (List.range s)) hlt
  · have hge : cls.length ≤ s := Nat.le_of_not_lt hlt
    have hs_at : slots[s]? = some (slots[s]'hs) := List.getElem?_eq_getElem hs
    have hmin := Decl.buildFlatSlots_getElem?_ge_isMinor (cls := cls) (ctors := ctors) hge hs_at
    rw [List.getD_eq_getElem?_getD, hs_at, Option.getD_some]
    cases hslot : slots[s]'hs with
    | motive _ =>
      rw [hslot] at hmin; cases hmin
    | minor c C ihs =>
      -- `s ≥ cls.length` implies `slots[s]` comes from `ctors.zipIdx.flatMap`, so `c < ctors.length = cls.length`
      have hmem : ClassSlot.minor c C ihs ∈ slots.drop cls.length := by
        have h1 : slots[s]'hs = (slots.drop cls.length)[s - cls.length]'(by simp; omega) := by
          simp [List.getElem_drop, show cls.length + (s - cls.length) = s by omega]
        rw [← hslot, h1]; exact List.getElem_mem _
      have hdrop : slots.drop cls.length = Decl.minorSlotsOf ctors := by
        simp only [slots, buildFlatSlots, Decl.motiveSlotsOf, List.drop_append, List.length_map,
          Nat.sub_self, List.drop_zero,
          List.drop_eq_nil_of_le (by simp : (List.map _ cls).length ≤ cls.length),
          List.nil_append]
      rw [hdrop, Decl.minorSlotsOf, List.mem_flatten] at hmem
      obtain ⟨l, hl, hx_in⟩ := hmem
      obtain ⟨⟨xs, c'⟩, hc'_in, rfl⟩ := List.mem_map.mp hl
      obtain ⟨x, _, hxeq⟩ := List.mem_map.mp hx_in
      injection hxeq with hceq _ _
      rw [← hceq, ← hlen]
      have hzip := List.mem_zipIdx hc'_in
      omega

/-- Stage-2 output bundle containing `spec`, `w`, `UniformRecsProof rulesJW`, and per-recursor
and per-rule specs + constructor `piResult` heads for `ModeledRecsHelpers`. -/
structure ModeledRecsGenBundle (calls : List (Call F)) (t : Ix.Kernel.RoleTable)
    (E₀ R_use Ec : Ixon.Env) (env : Env .anon)
    (rb : _root_.Address) (crb : Ixon.Constant) (rs : Array Ixon.MutConst)
    (lim : Option Nat)
    (B : ModeledRecsObsBundle calls t E₀ R_use Ec env rb crb rs lim) : Type where
  spec : UniformBlockSpec .anon
  w : UniformRecsWitness .anon
  hproof : UniformRecsProof rulesJW env spec (consRecs spec.recs env) w
  hrecs_len : spec.recs.length = rs.size
  hrec_at : ∀ (k : Nat) (rc : Ixon.Recursor) (hrc : rs[k]? = some (.recr rc)),
    let T := B.entries k rc hrc
    let lpsR := recLevelParams B.obs.bnl B.obs.off
    ∃ r,
      spec.recs[k]? = some r ∧
      r.cv = ⟨Core.keyOf t (IxVM.V05.memberAddr rb k (.recr rc)), lpsR, invPosOf lpsR T.e.ty⟩ ∧
      r.rawType = invPosOf lpsR T.e.ty ∧
      r.numRecParams = B.obs.np + rs.size + B.obs.tot ∧
      r.majorIdx = B.obs.np + rs.size + B.obs.tot + T.e.pInfo.ni ∧
      r.rules.length = rc.rules.size ∧
      ∀ (j : Nat) (ru : Ixon.RecursorRule) (hru : rc.rules[j]? = some ru),
        let R := T.hrule_typed j ru hru
        ∃ rl,
          r.rules[j]? = some rl ∧
          rl.ctor = R.cvC.name ∧
          rl.nfields = R.nFj ∧
          rl.ctorParams = R.nPc ∧
          rl.rhs = invPosOf lpsR R.rhs ∧
          rl.k = false ∧
          rl.eta = Ix.Kernel.recRuleEtaOf env.find? r.cv.name rl.ctor ∧
          (∃ tus, R.cvC.type.piResult.getAppFn = .const (Core.keyOf t T.e.paddr) tus)

set_option maxHeartbeats 6400000 in
/-- **Stage 2**: Assemble `spec`, `w`, and `UniformRecsProof rulesJW env spec (consRecs spec.recs env) w`
using single-pass `CertRecLiftCtx` (`Pass 1`) + root-ctor transport (`Pass 2`). -/
theorem build_uniform_recs_proof {L : Env .anon → NativeFam .anon → Prop}
    {calls : List (Call F)} {t : Ix.Kernel.RoleTable}
    {E₀ R_use Ec : Ixon.Env} {lim : Option Nat}
    {env : Env .anon} {Reg : NativeFam .anon → Prop}
    {rb : _root_.Address} {crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    (B : ModeledRecsObsBundle calls t E₀ R_use Ec env rb crb rs lim)
    (C : ModeledRecsCertBundle calls t E₀ R_use Ec env rb crb rs lim B)
    (ht : t.check = .ok ()) (htwf : t.wf = true)
    (hC : FoldClauseWith.{u} L t Ec lim env Reg)
    (hpin : PreludePinned t) (hRc : RecordsFor R_use Ec)
    (hpins : ∀ (kind : Ix.Kernel.BasisKind),
      ∀ ci ∈ (kind.declsA : List (ConstantInfo .anon)), ci ∈ env.consts)
    (hnd : (env.consts.map ConstantInfo.name).Nodup)
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hst : StepStore calls t E₀ Ec)
    (hfr : FamRecRecord E₀ rb crb rs)
    (hused₀ : Decl.UsedRefsStored t env crb)
    (hfresh : ∀ x, Typing.ConstAddrOf rb crb x → env.find? (Core.keyOf t x) = none)
    (hR_agree : ∀ y c₁ c₂, recordOf R_use y = some c₁ → recordOf E₀ y = some c₂ → c₁ = c₂)
    (hR_le_Ec : ∀ y c, recordOf R_use y = some c → recordOf Ec y = some c)
    (hR_cl : UsedClosed R_use)
    (hR_blob : ∀ y b, E₀.blobs.get? y = some b → R_use.blobs.get? y = some b)
    (hR_lv : StoreLevelsOk t E₀ (Held R_use))
    (hR_lv_Ec : StoreLevelsOk t Ec (Held R_use))
    (hR_env : ∀ x : _root_.Address, (env.find? (Core.keyOf t x)).isSome = true → Held R_use x)
    (hR_bas : ∀ a c', recordOf StoreInhabit.basisStore a = some c' → recordOf R_use a = some c')
    (hprov : ∀ ci ∈ (claimedEnv env).consts,
      (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨
      ∃ a, KeptIn t (recordOf R_use) (fun y => R_use.blobs.get? y) a ci) :
    Nonempty (ModeledRecsGenBundle calls t E₀ R_use Ec env rb crb rs lim B) := by
  have derLen : C.cert.derivedF.length = rs.size := by
    have := B.obs.flat_len; rw [C.hflat_eq, List.length_map] at this; exact this
  have hE₀_Ec : ∀ y c, recordOf E₀ y = some c → recordOf Ec y = some c := fun y c hy => hst.held hy
  have hE₀_Ec_blob : ∀ y b, E₀.blobs.get? y = some b → Ec.blobs.get? y = some b := fun y b hb => hst.runBlob y b hb
  have hEc_bas : ∀ y c, recordOf StoreInhabit.basisStore y = some c → recordOf Ec y = some c :=
    fun y c hy => hR_le_Ec y c (hR_bas y c hy)
  set V := ReconView.ofStore t Ec
  set lpsR := recLevelParams B.obs.bnl B.obs.off
  set elimLv := invPosLevel lpsR (elimLevel B.obs.off)
  have hrc_of_lt : ∀ c (hc : c < rs.size), ∃ rc, rs[c]? = some (.recr rc) := fun c hc => by
    obtain ⟨rc, hrc⟩ := hfr.recrs (rs[c]'hc) (by simp)
    exact ⟨rc, by rw [Array.getElem?_eq_getElem hc, hrc]⟩
  -- Stage 2A: Extract per-entry metadata and `CtorClassifyData`
  have hall_mc := extract_entryMeta_and_classify B C ht htwf hC hpin hRc hpins hnd hst hfr
    hR_agree hR_le_Ec hR_blob hR_lv hR_env hR_bas hprov
  let hmeta : ∀ c rc (hrc : rs[c]? = some (.recr rc)),
      let hc : c < rs.size := (Array.getElem?_eq_some_iff.mp hrc).1
      let T := B.entries c rc hrc
      let eF := C.cert.derivedF[c]'(derLen ▸ hc)
      FlatEntryMeta t E₀ Ec env B.ib B.msB B.obs.flat B.f B.obs.np B.obs.bnl B.obs.off
        T.e.ek eF T.e.paddr T.e.pInfo T.cvM T.capsM c :=
    fun c rc hrc => (hall_mc c rc hrc).1
  let hclsD : ∀ c rc (hrc : rs[c]? = some (.recr rc)) j ru (hru : rc.rules[j]? = some ru),
      let T := B.entries c rc hrc
      let R := T.hrule_typed j ru hru
      CtorClassifyData t E₀ Ec env B.obs.flat B.f B.obs.np B.obs.bnl B.obs.off
        T.e.ek T.e.paddr T.e.pInfo j R.cvC R.cty R.nPc R.nFj :=
    fun c rc hrc j ru hru => Classical.choice ((hall_mc c rc hrc).2 j ru hru)
  -- Helper facts for root members `m < B.msB.size`
  have hroot_meta : ∀ (m : Nat) (hm : m < B.msB.size) (rc : Ixon.Recursor) (hrc : rs[m]? = some (.recr rc)),
      let hm_rs : m < rs.size := Nat.lt_of_lt_of_le hm B.obs.msB_le_rs
      let T := B.entries m rc hrc
      let eF := C.cert.derivedF[m]'(derLen ▸ hm_rs)
      T.e.paddr = Core.iprjAddr B.ib m ∧
      eF.aux = false ∧
      eF.params = [] ∧
      eF.levels = (List.range B.obs.bnl).map .param ∧
      T.cvM.levelParams = List.range B.obs.bnl ∧
      T.e.pInfo.np = B.obs.np ∧
      T.e.pInfo.ni = C.cert.nIdxs.getD m 0 ∧
      T.e.pInfo.blk = B.ib ∧ T.e.pInfo.idx = m := by
    intro m hm rc hrc
    have hm_rs : m < rs.size := Nat.lt_of_lt_of_le hm B.obs.msB_le_rs
    set T := B.entries m rc hrc
    set eF := C.cert.derivedF[m]'(derLen ▸ hm_rs)
    set M := hmeta m rc hrc
    obtain ⟨indc, hmsBc, hnp_c, hbnl_c, hnidx_c⟩ := C.cert.ms_indc m hm
    obtain ⟨ek_o, hek_o, hek_aux, hek_par, hek_addr, hek_lvls⟩ := B.obs.flat_orig_at m indc hmsBc
    have hek_eq : ek_o = T.e.ek := Option.some.inj (hek_o.symm.trans T.e.ek_at)
    have hpaddr_m : T.e.paddr = Core.iprjAddr B.ib m := by
      rw [← T.e.ek_addr, ← hek_eq, hek_addr, LoadedReads.memberAddr_indc]
    have heF_aux : eF.aux = false := by
      have : (shiftFlatEntry B.obs.off eF).aux = false := by rw [M.heF_at, ← hek_eq]; exact hek_aux
      exact this
    have heF_par : eF.params = [] := by
      have h1 : (eF.params.map (shiftExpr B.obs.off)) = [] := by
        change (shiftFlatEntry B.obs.off eF).params = []; rw [M.heF_at, ← hek_eq]; exact hek_par
      exact List.map_eq_nil_iff.mp h1
    have heF_lvls : eF.levels = (List.range B.obs.bnl).map .param := by
      rw [← M.hek_lvls_inv, ← hek_eq, hek_lvls, hbnl_c.trans C.hbnl_eq, List.map_map]
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
      exact invPosLevel_blockParam B.obs.off_le (by simpa using hi1)
    have hmc : recordOf B.obs.R' (Core.iprjAddr B.ib m) = some (memberProjection B.ib m (.indc indc)) := by
      have hcibR' : recordOf B.obs.R' B.ib = some B.cib := by
        obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp (B.obs.R'_held_mono B.ib B.hib_held)
        exact (B.obs.R'_agree B.ib c' B.cib hc' B.hcib₀) ▸ hc'
      simpa [LoadedReads.memberAddr_indc] using
        (B.obs.R'_usedClosed.2 B.ib B.cib B.msB hcibR' B.hmsB m (.indc indc) hmsBc).1
    have hcm_eq : T.cm = memberProjection B.ib m (.indc indc) :=
      (B.obs.R'_agree _ _ _ hmc (hpaddr_m ▸ T.hcm₀)).symm
    have hip_eq : T.ip = ⟨m.toUInt64, B.ib⟩ := Ixon.ConstantInfo.iPrj.inj (by rw [← T.hcm_info, hcm_eq]; rfl)
    have hm_u64 : m.toUInt64.toNat = m := UInt64.toNat_ofNat_of_lt (by change m < 2 ^ 64; have := B.obs.msB_lt; omega)
    have hblk : T.e.pInfo.blk = B.ib := by rw [T.hblk_eq, hip_eq]
    have hidx : T.e.pInfo.idx = m := by rw [T.hidx_eq, hip_eq, hm_u64]
    have hcb_eq : T.cbM = B.cib := Option.some.inj ((hblk ▸ T.hcbM₀).symm.trans B.hcib₀)
    have hms_eq : T.msM = B.msB := Ixon.ConstantInfo.muts.inj ((hcb_eq ▸ T.hcbM_muts).symm.trans B.hmsB)
    have hind_eq : T.indM = indc := Ixon.MutConst.indc.inj (Option.some.inj ((hms_eq ▸ hidx ▸ T.hmsM_at).symm.trans hmsBc))
    refine ⟨hpaddr_m, heF_aux, heF_par, heF_lvls,
      by rw [T.hcvM_lps, T.hpInfo_nl, hind_eq, hbnl_c, C.hbnl_eq],
      by rw [T.hpInfo_np, hind_eq, hnp_c, C.hnp_eq],
      by rw [T.hpInfo_ni, hind_eq, List.getD_eq_getElem?_getD, hnidx_c]; rfl,
      hblk, hidx⟩
  -- Build `spec : UniformBlockSpec .anon`
  let membersList : List (UniformMemberSpec .anon) := List.ofFn fun m : Fin B.msB.size =>
    let hm_rs : m.1 < rs.size := Nat.lt_of_lt_of_le m.2 B.obs.msB_le_rs
    let rc := Classical.choose (hrc_of_lt m.1 hm_rs)
    let hrc := Classical.choose_spec (hrc_of_lt m.1 hm_rs)
    let T := B.entries m.1 rc hrc
    { cv := T.cvM, rawType := T.cvM.type, caps := T.capsM, nIdx := T.e.pInfo.ni, idxSort := .zero
      ctors := List.ofFn fun j : Fin rc.rules.size =>
        let hru : rc.rules[j.1]? = some (rc.rules[j.1]'j.2) := Array.getElem?_eq_getElem j.2
        let R := T.hrule_typed j.1 (rc.rules[j.1]'j.2) hru
        { cv := R.cvC, rawType := R.cvC.type, nF := R.nFj, ords := [], domNfs := [], resArgs := [],
          openedCur := default } }
  let recsList : List (UniformRecSpec .anon) := List.ofFn fun c : Fin rs.size =>
    let rc := Classical.choose (hrc_of_lt c.1 c.2)
    let hrc := Classical.choose_spec (hrc_of_lt c.1 c.2)
    let T := B.entries c.1 rc hrc
    let rKey := Core.keyOf t (IxVM.V05.memberAddr rb c.1 (.recr rc))
    let rTy := invPosOf lpsR T.e.ty
    let rP := B.obs.np + rs.size + B.obs.tot
    let mI := rP + T.e.pInfo.ni
    let fire_c : RecRuleFire .anon :=
      if c.1 < B.msB.size then .plain
      else .nested (T.e.maj_lvls.map (invPosLevel lpsR))
        (((T.e.maj_args.take T.e.pInfo.np).map (Expr.lowerBVars T.e.pInfo.ni 0)).map (invPosOf lpsR))
    { cv := ⟨rKey, lpsR, rTy⟩, rawType := rTy, majorIdx := mI, numRecParams := rP
      rules := List.ofFn fun j : Fin rc.rules.size =>
        let hru : rc.rules[j.1]? = some (rc.rules[j.1]'j.2) := Array.getElem?_eq_getElem j.2
        let R := T.hrule_typed j.1 (rc.rules[j.1]'j.2) hru
        { ctor := R.cvC.name, nfields := R.nFj, ctorParams := R.nPc, fire := fire_c,
          rhs := invPosOf lpsR R.rhs, k := false, eta := Ix.Kernel.recRuleEtaOf env.find? rKey R.cvC.name } }
  let spec : UniformBlockSpec .anon := {
    lps := List.range B.obs.bnl, nP := B.obs.np, resSort := C.cert.resSort,
    isProp := (Ix.Kernel.Level.isEquiv C.cert.resSort .zero == some true),
    largeElim := decide (B.obs.off = 1), members := membersList, recs := recsList, tables := [] }
  have hmem_at : ∀ (m : Nat) (hm : m < B.msB.size) (rc : Ixon.Recursor) (hrc : rs[m]? = some (.recr rc)),
      let T := B.entries m rc hrc
      ∃ mem, spec.members[m]? = some mem ∧ mem.cv = T.cvM ∧ mem.caps = T.capsM ∧ mem.nIdx = T.e.pInfo.ni ∧
        mem.ctors.length = rc.rules.size ∧
        ∀ (j : Nat) (ru : Ixon.RecursorRule) (hru : rc.rules[j]? = some ru),
          let R := T.hrule_typed j ru hru
          ∃ cs, mem.ctors[j]? = some cs ∧ cs.cv = R.cvC ∧ cs.nF = R.nFj := by
    intro m hm rc hrc
    have hm_rs : m < rs.size := Nat.lt_of_lt_of_le hm B.obs.msB_le_rs
    have haux : ∀ (rc₁ : Ixon.Recursor) (h₁ : rs[m]? = some (.recr rc₁)),
        let T₁ := B.entries m rc₁ h₁
        let mem : UniformMemberSpec .anon := {
          cv := T₁.cvM, rawType := T₁.cvM.type, caps := T₁.capsM, nIdx := T₁.e.pInfo.ni, idxSort := .zero,
          ctors := List.ofFn fun j : Fin rc₁.rules.size =>
            let hru : rc₁.rules[j.1]? = some (rc₁.rules[j.1]'j.2) := Array.getElem?_eq_getElem j.2
            let R := T₁.hrule_typed j.1 (rc₁.rules[j.1]'j.2) hru
            { cv := R.cvC, rawType := R.cvC.type, nF := R.nFj, ords := [], domNfs := [], resArgs := [],
              openedCur := default } }
        let T := B.entries m rc hrc
        mem.cv = T.cvM ∧ mem.caps = T.capsM ∧ mem.nIdx = T.e.pInfo.ni ∧
          mem.ctors.length = rc.rules.size ∧
          ∀ (j : Nat) (ru : Ixon.RecursorRule) (hru : rc.rules[j]? = some ru),
            let R := T.hrule_typed j ru hru
            ∃ cs, mem.ctors[j]? = some cs ∧ cs.cv = R.cvC ∧ cs.nF = R.nFj := by
      intro rc₁ h₁
      have heq : rc₁ = rc := Ixon.MutConst.recr.inj (Option.some.inj (h₁.symm.trans hrc))
      cases heq
      refine ⟨rfl, rfl, rfl, by simp, fun j ru hru => ?_⟩
      have hj : j < rc.rules.size := (Array.getElem?_eq_some_iff.mp hru).1
      have hru_eq : ru = rc.rules[j]'hj := Option.some.inj (hru.symm.trans (Array.getElem?_eq_getElem hj))
      cases hru_eq
      exact ⟨{ cv := ((B.entries m rc hrc).hrule_typed j (rc.rules[j]'hj) hru).cvC,
               rawType := ((B.entries m rc hrc).hrule_typed j (rc.rules[j]'hj) hru).cvC.type,
               nF := ((B.entries m rc hrc).hrule_typed j (rc.rules[j]'hj) hru).nFj,
               ords := [], domNfs := [], resArgs := [], openedCur := default },
        by dsimp only; simp only [List.getElem?_ofFn, hj, ↓reduceDIte], rfl, rfl⟩
    refine ⟨membersList[m]'(by simp [membersList, hm]), List.getElem?_eq_getElem (by simp [spec, membersList, hm]), ?_⟩
    simpa only [membersList, List.getElem_ofFn] using
      haux (Classical.choose (hrc_of_lt m hm_rs)) (Classical.choose_spec (hrc_of_lt m hm_rs))
  have hrec_spec_at : ∀ (c : Nat) (rc : Ixon.Recursor) (hrc : rs[c]? = some (.recr rc)),
      let T := B.entries c rc hrc
      ∃ r, spec.recs[c]? = some r ∧
        r.cv = ⟨Core.keyOf t (IxVM.V05.memberAddr rb c (.recr rc)), lpsR, invPosOf lpsR T.e.ty⟩ ∧
        r.rawType = invPosOf lpsR T.e.ty ∧
        r.numRecParams = B.obs.np + rs.size + B.obs.tot ∧
        r.majorIdx = B.obs.np + rs.size + B.obs.tot + T.e.pInfo.ni ∧
        r.rules.length = rc.rules.size ∧
        ∀ (j : Nat) (ru : Ixon.RecursorRule) (hru : rc.rules[j]? = some ru),
          let R := T.hrule_typed j ru hru
          ∃ rl, r.rules[j]? = some rl ∧ rl.ctor = R.cvC.name ∧ rl.nfields = R.nFj ∧
            rl.ctorParams = R.nPc ∧
            rl.fire = (if c < B.msB.size then .plain else .nested (T.e.maj_lvls.map (invPosLevel lpsR))
              (((T.e.maj_args.take T.e.pInfo.np).map (Expr.lowerBVars T.e.pInfo.ni 0)).map (invPosOf lpsR))) ∧
            rl.rhs = invPosOf lpsR R.rhs ∧ rl.k = false ∧
            rl.eta = Ix.Kernel.recRuleEtaOf env.find? r.cv.name rl.ctor := by
    intro c rc hrc
    have hc : c < rs.size := (Array.getElem?_eq_some_iff.mp hrc).1
    have haux : ∀ (rc₁ : Ixon.Recursor) (h₁ : rs[c]? = some (.recr rc₁)),
        let T₁ := B.entries c rc₁ h₁
        let rKey := Core.keyOf t (IxVM.V05.memberAddr rb c (.recr rc₁))
        let fire_c : RecRuleFire .anon :=
          if c < B.msB.size then .plain
          else .nested (T₁.e.maj_lvls.map (invPosLevel lpsR))
            (((T₁.e.maj_args.take T₁.e.pInfo.np).map (Expr.lowerBVars T₁.e.pInfo.ni 0)).map (invPosOf lpsR))
        let r : UniformRecSpec .anon := {
          cv := ⟨rKey, lpsR, invPosOf lpsR T₁.e.ty⟩, rawType := invPosOf lpsR T₁.e.ty,
          numRecParams := B.obs.np + rs.size + B.obs.tot,
          majorIdx := B.obs.np + rs.size + B.obs.tot + T₁.e.pInfo.ni,
          rules := List.ofFn fun j : Fin rc₁.rules.size =>
            let hru : rc₁.rules[j.1]? = some (rc₁.rules[j.1]'j.2) := Array.getElem?_eq_getElem j.2
            let R := T₁.hrule_typed j.1 (rc₁.rules[j.1]'j.2) hru
            { ctor := R.cvC.name, nfields := R.nFj, ctorParams := R.nPc, fire := fire_c,
              rhs := invPosOf lpsR R.rhs, k := false, eta := Ix.Kernel.recRuleEtaOf env.find? rKey R.cvC.name } }
        let T := B.entries c rc hrc
        r.cv = ⟨Core.keyOf t (IxVM.V05.memberAddr rb c (.recr rc)), lpsR, invPosOf lpsR T.e.ty⟩ ∧
        r.rawType = invPosOf lpsR T.e.ty ∧
        r.numRecParams = B.obs.np + rs.size + B.obs.tot ∧
        r.majorIdx = B.obs.np + rs.size + B.obs.tot + T.e.pInfo.ni ∧
        r.rules.length = rc.rules.size ∧
        ∀ (j : Nat) (ru : Ixon.RecursorRule) (hru : rc.rules[j]? = some ru),
          let R := T.hrule_typed j ru hru
          ∃ rl, r.rules[j]? = some rl ∧ rl.ctor = R.cvC.name ∧ rl.nfields = R.nFj ∧
            rl.ctorParams = R.nPc ∧
            rl.fire = (if c < B.msB.size then .plain else .nested (T.e.maj_lvls.map (invPosLevel lpsR))
              (((T.e.maj_args.take T.e.pInfo.np).map (Expr.lowerBVars T.e.pInfo.ni 0)).map (invPosOf lpsR))) ∧
            rl.rhs = invPosOf lpsR R.rhs ∧ rl.k = false ∧
            rl.eta = Ix.Kernel.recRuleEtaOf env.find? r.cv.name rl.ctor := by
      intro rc₁ h₁
      have heq : rc₁ = rc := Ixon.MutConst.recr.inj (Option.some.inj (h₁.symm.trans hrc))
      cases heq
      refine ⟨rfl, rfl, rfl, rfl, by simp, fun j ru hru => ?_⟩
      have hj : j < rc.rules.size := (Array.getElem?_eq_some_iff.mp hru).1
      have hru_eq : ru = rc.rules[j]'hj := Option.some.inj (hru.symm.trans (Array.getElem?_eq_getElem hj))
      cases hru_eq
      exact ⟨{ ctor := ((B.entries c rc hrc).hrule_typed j (rc.rules[j]'hj) hru).cvC.name,
               nfields := ((B.entries c rc hrc).hrule_typed j (rc.rules[j]'hj) hru).nFj,
               ctorParams := ((B.entries c rc hrc).hrule_typed j (rc.rules[j]'hj) hru).nPc,
               fire := if c < B.msB.size then .plain
                 else .nested ((B.entries c rc hrc).e.maj_lvls.map (invPosLevel lpsR))
                   ((((B.entries c rc hrc).e.maj_args.take (B.entries c rc hrc).e.pInfo.np).map
                     (Expr.lowerBVars (B.entries c rc hrc).e.pInfo.ni 0)).map (invPosOf lpsR)),
               rhs := invPosOf lpsR ((B.entries c rc hrc).hrule_typed j (rc.rules[j]'hj) hru).rhs,
               k := false,
               eta := Ix.Kernel.recRuleEtaOf env.find? (Core.keyOf t (IxVM.V05.memberAddr rb c (.recr rc)))
                 ((B.entries c rc hrc).hrule_typed j (rc.rules[j]'hj) hru).cvC.name },
        by dsimp only; simp only [List.getElem?_ofFn, hj, ↓reduceDIte],
        rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨recsList[c]'(by simp [recsList, hc]), List.getElem?_eq_getElem (by simp [spec, recsList, hc]), ?_⟩
    simpa only [recsList, List.getElem_ofFn] using
      haux (Classical.choose (hrc_of_lt c hc)) (Classical.choose_spec (hrc_of_lt c hc))
  have hspec_mems_len : spec.members.length = B.msB.size := by simp [spec, membersList]
  have hspec_recs_len : spec.recs.length = rs.size := by simp [spec, recsList]
  have hspec_mnames : spec.memberNames = (List.range B.msB.size).map fun i => Core.keyOf t (Core.iprjAddr B.ib i) := by
    refine List.ext_getElem (by simp [UniformBlockSpec.memberNames, hspec_mems_len]) fun m h1 h2 => ?_
    have hm : m < B.msB.size := by simpa using h2
    obtain ⟨rc, hrc⟩ := hrc_of_lt m (Nat.lt_of_lt_of_le hm B.obs.msB_le_rs)
    obtain ⟨mem, hmem, hcv, -⟩ := hmem_at m hm rc hrc
    have hget : spec.members[m]'(hspec_mems_len.symm ▸ hm) = mem :=
      Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hmem)
    simp only [UniformBlockSpec.memberNames, List.getElem_map, hget, hcv, List.getElem_range]
    have hnm : (B.entries m rc hrc).cvM.name = Core.keyOf t (B.entries m rc hrc).e.paddr :=
      Core.WhnfAux.name_of_find (B.entries m rc hrc).hfindM
    rw [hnm, (hroot_meta m hm rc hrc).1]
  have hspec_nIdxs : spec.memberNIdxs = C.cert.nIdxs := by
    refine List.ext_getElem (by simp [UniformBlockSpec.memberNIdxs, hspec_mems_len, C.cert.nIdxs_len]) fun m h1 h2 => ?_
    have hm : m < B.msB.size := C.cert.nIdxs_len ▸ h2
    obtain ⟨rc, hrc⟩ := hrc_of_lt m (Nat.lt_of_lt_of_le hm B.obs.msB_le_rs)
    obtain ⟨mem, hmem, -, -, hni, -⟩ := hmem_at m hm rc hrc
    have hget : spec.members[m]'(hspec_mems_len.symm ▸ hm) = mem :=
      Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hmem)
    simp only [UniformBlockSpec.memberNIdxs, List.getElem_map, hget, hni]
    have hrm := (hroot_meta m hm rc hrc).2.2.2.2.2.2.1
    rw [hrm, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl
  have hposCtx_eq : spec.posCtx = ⟨(List.range B.msB.size).map fun i => Core.keyOf t (Core.iprjAddr B.ib i),
      C.cert.nP, C.cert.nIdxs, [], some C.cert.resSort⟩ := by
    simp [UniformBlockSpec.posCtx, hspec_mnames, hspec_nIdxs, C.hnp_eq, spec]
  let memberSynTys : List KExpr := spec.members.map (·.cv.type)
  -- Stage 2B: Pass 1 `build_classGens` with `effNorm := pfNorm`
  let G1 := Classical.choice (build_classGens B C htwf hC hfr hmeta hclsD
    (fun c rc hrc j ru hru => (hclsD c rc hrc j ru hru).pfNorm)
    (fun c rc hrc j ru hru => ⟨rfl, fun i nd ed h1 h2 => by
      have heq : ed = nd := Option.some.inj (h2.symm.trans h1); subst heq
      have hok := (hclsD c rc hrc j ru hru).hpfNorm_ok i ed h1
      exact ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2, fun _ => rfl⟩⟩))
  -- Basic facts about `fvsP`, `holes0`, `memberNames`, `env`, and `V`
  have hV_addr_key : ∀ k a, (env.find? k).isSome = true → V.addr k = some a → k = V.key a :=
    keyAddr_eq_keyOf_of_find_mrg htwf hprov
  have hspec_mem_stored : ∀ k ∈ spec.memberNames, (env.find? k).isSome = true := by
    intro k hk
    rw [hspec_mnames] at hk
    obtain ⟨m, hm_r, rfl⟩ := List.mem_map.mp hk
    have hm : m < B.msB.size := List.mem_range.mp hm_r
    obtain ⟨rc, hrc⟩ := hrc_of_lt m (Nat.lt_of_lt_of_le hm B.obs.msB_le_rs)
    have hrm := hroot_meta m hm rc hrc
    have hf := (B.entries m rc hrc).hfindM
    rw [hrm.1] at hf; rw [hf]; rfl
  have hfvsP_spec : ∀ p fv, C.cert.fvsP[p]? = some fv →
      ∃ ty, fv = .fvar p ty ∧ Expr.WScoped p ty ∧ ty.fvarsBelow p ∧
        ty.looseBVarsBounded 0 = true ∧ ty.allLevelParamsDefined spec.lps = true ∧
        ty.constsResolve env = true := by
    obtain ⟨rc0, hrc0⟩ := hrc_of_lt 0 (Nat.lt_of_lt_of_le B.obs.msB_pos B.obs.msB_le_rs)
    set T0 := B.entries 0 rc0 hrc0
    have hrm0 := hroot_meta 0 B.obs.msB_pos rc0 hrc0
    have hf0 : env.find? (Core.keyOf t (Core.iprjAddr B.ib 0)) = some (.indInfo T0.cvM T0.capsM) :=
      hrm0.1 ▸ T0.hfindM
    obtain ⟨rest0, hop0⟩ := C.cert.fvsP_open T0.cvM T0.capsM hf0
    have hwf0 := hC.store.wf _ (Ix.Kernel.Semantics.Env.find?_mem hf0)
    have hlps0 : T0.cvM.levelParams = spec.lps := hrm0.2.2.2.2.1
    obtain ⟨_, hspec, -⟩ := openPisAtFvars_lpd_ws_cr_mrg C.cert.nP 0
      (Ix.Kernel.Expr.WScoped.of_not_hasFvar hwf0.1) hwf0.2.2.2.1 (hlps0 ▸ hwf0.2.1) hwf0.2.2.1 hop0
    intro p fv hp
    simpa only [Nat.zero_add] using hspec p fv hp
  have hfvsP_fvar : ∀ p < B.obs.np, ∃ ty, C.cert.fvsP[p]? = some (.fvar p ty) ∧
      Expr.WScoped p ty ∧ ty.fvarsBelow p ∧ ty.looseBVarsBounded 0 = true ∧
      ty.allLevelParamsDefined spec.lps = true ∧ ty.constsResolve env = true := by
    intro p hp
    have hp' : p < C.cert.fvsP.length := by rw [C.cert.fvsP_len, C.hnp_eq]; exact hp
    obtain ⟨ty, heq, h1, h2, h3, h4, h5⟩ := hfvsP_spec p _ (List.getElem?_eq_getElem hp')
    exact ⟨ty, by rw [List.getElem?_eq_getElem hp', heq], h1, h2, h3, h4, h5⟩
  have hfvsP_ws_lpd_cr : ∀ d ∈ C.cert.fvsP,
      d.allLevelParamsDefined spec.lps = true ∧ Expr.WScoped B.obs.np d ∧ d.constsResolve env = true ∧
      d.looseBVarsBounded 0 = true := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hd
    have hp_nP : p < B.obs.np := by rw [C.cert.fvsP_len, C.hnp_eq] at hp; exact hp
    obtain ⟨ty, hget, hws, _, _, hlpd, hcr⟩ := hfvsP_fvar p hp_nP
    have heq : C.cert.fvsP[p]'hp = .fvar p ty := Option.some.inj ((List.getElem?_eq_getElem hp).symm.trans hget)
    rw [heq]; exact ⟨hlpd, by simp [Expr.WScoped, hp_nP, hws], hcr, rfl⟩
  have hholes0_ok : ∀ m < spec.members.length, ∃ synM instM,
      memberSynTys[m]? = some synM ∧
      uInstPisWith C.cert.fvsP synM = some instM ∧
      C.cert.holes0[m]? = some (.fvar (spec.nP + m) instM) ∧
      instM.allLevelParamsDefined spec.lps = true ∧
      Expr.WScoped spec.nP instM ∧
      instM.constsResolve env = true ∧
      FvarLeavesMatch C.cert.fvsP instM := by
    intro m hm
    have hm_msB : m < B.msB.size := hspec_mems_len ▸ hm
    obtain ⟨rc, hrc⟩ := hrc_of_lt m (Nat.lt_of_lt_of_le hm_msB B.obs.msB_le_rs)
    obtain ⟨mem, hmem, hcv, -⟩ := hmem_at m hm_msB rc hrc
    have hrm := hroot_meta m hm_msB rc hrc
    obtain ⟨cvM', capsM', bs', s', instM, hfM', _, _, _, hinst, hhol⟩ := C.cert.member_syn m hm_msB
    have hfM : env.find? (Core.keyOf t (Core.iprjAddr B.ib m)) = some (.indInfo (B.entries m rc hrc).cvM (B.entries m rc hrc).capsM) :=
      hrm.1 ▸ (B.entries m rc hrc).hfindM
    obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj (Option.some.inj (hfM'.symm.trans hfM))
    have hwfM := hC.store.wf _ (Ix.Kernel.Semantics.Env.find?_mem hfM)
    have hlpsM : (B.entries m rc hrc).cvM.levelParams = spec.lps := hrm.2.2.2.2.1
    obtain ⟨hi_lpd, hi_ws, hi_cr⟩ := uInstPisWith_lpd_ws_cr_mrg (d := spec.nP) (lps := spec.lps) (env := env)
      (fun a ha => let ⟨h1, h2, h3, _⟩ := hfvsP_ws_lpd_cr a ha; ⟨h1, h2, h3⟩)
      (hlpsM ▸ hwfM.2.1) (Ix.Kernel.Expr.WScoped.of_not_hasFvar hwfM.1) hwfM.2.2.1 hinst
    have hi_flm : FvarLeavesMatch C.cert.fvsP instM :=
      fvarLeavesMatch_uInstPisWith (Decl.FvarLeavesMatch.of_hasFvar_false hwfM.1)
        (G1.hg_env_params ▸ G1.henv_params_flm) hinst
    exact ⟨(B.entries m rc hrc).cvM.type, instM, by simp [memberSynTys, hmem, hcv], hinst,
      by rwa [C.hnp_eq] at hhol, hi_lpd, hi_ws, hi_cr, hi_flm⟩
  have hmem_rec : ∀ m < B.msB.size, ∃ cm, recordOf Ec (Core.iprjAddr B.ib m) = some cm ∧
      cm.info = .iPrj ⟨m.toUInt64, B.ib⟩ := by
    intro m hm
    obtain ⟨rc, hrc⟩ := hrc_of_lt m (Nat.lt_of_lt_of_le hm B.obs.msB_le_rs)
    have hrm := hroot_meta m hm rc hrc
    have hm_u64 : m.toUInt64.toNat = m := UInt64.toNat_ofNat_of_lt (by change m < 2 ^ 64; have := B.obs.msB_lt; omega)
    have hcm := (B.entries m rc hrc).hcmEc; rw [hrm.1] at hcm
    have hip_eq : (B.entries m rc hrc).ip = ⟨m.toUInt64, B.ib⟩ := by
      cases hip : (B.entries m rc hrc).ip with
      | mk idx blk =>
        have h1 : blk = B.ib := by
          have hb := (B.entries m rc hrc).hblk_eq; rw [hip] at hb; exact hb.symm.trans hrm.2.2.2.2.2.2.2.1
        have h2 : idx.toNat = m := by
          have hi := (B.entries m rc hrc).hidx_eq; rw [hip] at hi; exact hi.symm.trans hrm.2.2.2.2.2.2.2.2
        subst h1; congr 1; exact UInt64.ext (by rw [h2, hm_u64])
    exact ⟨(B.entries m rc hrc).cm, hcm, hip_eq ▸ (B.entries m rc hrc).hcm_info⟩
  have henv_ind_disj : ∀ C_k cvC capsC,
      env.find? C_k = some (.indInfo cvC capsC) →
      spec.memberNames.contains C_k = false →
      ∀ x ∈ capsC.all, spec.memberNames.contains x = false ∧
        ∀ cvX capsX, env.find? x = some (.indInfo cvX capsX) → capsX.nparams = capsC.nparams := by
    rw [hspec_mnames]
    exact env_ind_block_disj_mrg htwf hpin hst.decoded hnd hpins hC.indBlocks hR_le_Ec hR_cl hR_bas hprov
      B.hcibEc B.hmsB hmem_rec
  -- Build `ctxL₀ : CertRecLiftCtx Decl.rulesJWFramed` on Pass 1 `G1.g_env`
  have hV_shift_closed : V.ClosedOn (Held B.obs.R') :=
    FamilyRecon.reconOfStore_closedOn_sub ht htwf B.hR'_Ec B.obs.R'_usedClosed
  have hflat_aux_mentions : ∀ e ∈ B.obs.flat, e.aux = true →
      ∃ s ∈ e.params, exprMemberFree spec.memberNames s = false := by
    obtain ⟨n_der, hder⟩ := B.obs.flat_derived
    have hpeer : ∀ k, (env.find? k).isSome = true →
        Binding.FamilyFlat.peer (FlatView.ofStore t E₀) B.ib k = some true → k ∈ spec.memberNames := by
      intro k hfk hp
      unfold Binding.FamilyFlat.peer FlatView.ofStore at hp; dsimp only at hp
      cases ha : Binding.FamilyFlat.keyAddr t k with
      | none => rw [ha] at hp; cases hp
      | some a =>
        rw [ha] at hp; dsimp only at hp
        cases hci : Binding.FamilyFlat.indInfoAt E₀ a with
        | none => rw [hci] at hp; cases hp
        | some opt =>
          rw [hci] at hp
          cases opt with
          | none => cases hp
          | some info =>
            simp only [Option.some.injEq, beq_iff_eq] at hp
            obtain ⟨ca, ip, cb, ms, ind, hca, hip, hcb, hms, hind, hinfo_eq⟩ :=
              Binding.FamilyFlat.indInfoAt_inv hci
            have hblk_eq : ip.block = B.ib := by rw [hinfo_eq] at hp; exact hp
            have hcb_eq : cb = B.cib := Option.some.inj ((hblk_eq ▸ hcb).symm.trans B.hcib₀); subst cb
            have hms_eq : ms = B.msB := Ixon.ConstantInfo.muts.inj (hms.symm.trans B.hmsB); subst ms
            obtain ⟨ha_can, hka, _⟩ := iprj_canon_and_indKeyAt_of_prov_mr htwf hpin hR_agree hR_bas hprov
              hfk ha hca hip hcb hms hind
            have hip_lt : ip.idx.toNat < B.msB.size := (Array.getElem?_eq_some_iff.mp hind).1
            rw [hspec_mnames, ← hka, ha_can, hblk_eq]
            exact List.mem_map.mpr ⟨ip.idx.toNat, List.mem_range.mpr hip_lt, rfl⟩
    intro e he haux
    obtain ⟨c, hc_fl, hc_eq⟩ := List.getElem_of_mem he
    have hc : c < rs.size := B.obs.flat_len ▸ hc_fl
    obtain ⟨rc, hrc⟩ := hrc_of_lt c hc
    set M := hmeta c rc hrc
    have hek_eq : (B.entries c rc hrc).e.ek = e :=
      Option.some.inj ((B.entries c rc hrc).e.ek_at.symm.trans (by rw [List.getElem?_eq_getElem hc_fl, hc_eq]))
    have heF_aux : (C.cert.derivedF[c]'(derLen ▸ hc)).aux = true := by
      have h1 : (shiftFlatEntry B.obs.off (C.cert.derivedF[c]'(derLen ▸ hc))).aux = true := by
        rw [M.heF_at, hek_eq]; exact haux
      exact h1
    obtain ⟨s, hs_in, hms⟩ := derivedFlatAt_aux_mentions_raw hder e he haux
    have hs_cr : s.constsResolve env = true := by
      have hsp : e.params = (C.cert.derivedF[c]'(derLen ▸ hc)).params.map (shiftExpr B.obs.off) := by
        rw [← hek_eq, ← M.heF_at]; rfl
      rw [hsp] at hs_in
      obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hs_in
      exact ((M.heF_params_ok heF_aux).2 s0 hs0).2.2.2.1
    exact ⟨s, hs_in, mentions_true_not_memberFree_cr hpeer hs_cr hms⟩
  have hflat_entry_ctxL : ∀ c < B.obs.flat.length, ∃ eF ci indD,
      C.cert.derivedF[c]? = some eF ∧ G1.g_env.cls[c]? = some ci ∧ V.ind eF.addr = some (some indD) ∧
      ci.ind = V.key eF.addr ∧ ci.nPc = indD.np ∧ ci.nIdx = indD.ni ∧ ci.lvls = eF.levels ∧
      (∀ l ∈ eF.levels, l.allParamsDefined (List.range B.obs.bnl) = true) ∧
      (eF.aux = false → ci.nPc = spec.nP ∧ ci.ds = G1.g_env.params ∧ indD.ni = spec.memberNIdxs.getD c 0) ∧
      (eF.aux = true → eF.params.length = indD.np ∧
        (∀ s ∈ eF.params, s.hasFvar = false ∧ s.looseBVarsBounded spec.nP = true ∧
          s.allLevelParamsDefined (List.range B.obs.bnl) = true ∧
          RKeysAt V (Held B.obs.R') s ∧
          (∀ k, KeyIn k s → k ∉ spec.memberNames → ∀ a, V.addr k = some a → C.cert.before_set a)) ∧
        ci.ds = eF.params.map (substBVars G1.g_env.params 0)) := by
    intro c hc_fl
    have hc : c < rs.size := B.obs.flat_len ▸ hc_fl
    obtain ⟨rc, hrc⟩ := hrc_of_lt c hc
    set T := B.entries c rc hrc
    set eF := C.cert.derivedF[c]'(derLen ▸ hc)
    set M := hmeta c rc hrc
    obtain ⟨ci, hci, hci_ind, hci_lvls, hci_nPc, hci_nIdx, _, hci_ds, _⟩ := G1.hcls_env_at c rc hrc
    have heF_addr : eF.addr = T.e.paddr := by
      have : (shiftFlatEntry B.obs.off eF).addr = T.e.ek.addr := congrArg FlatEntry.addr M.heF_at
      exact this.trans T.e.ek_addr
    refine ⟨eF, ci, T.e.pInfo, List.getElem?_eq_getElem (derLen ▸ hc), hci,
      by rw [heF_addr]; exact T.hpInfo_Ec, by rw [hci_ind, heF_addr]; rfl, hci_nPc, hci_nIdx,
      hci_lvls, M.heF_lvls_lpd, ?_, ?_⟩
    · intro haxF
      have hc_lt : c < B.msB.size :=
        B.obs.os_len ▸ (B.obs.flat_aux_iff c T.e.ek T.e.ek_at).mp (by rw [← M.heF_at]; exact haxF)
      have hrm := hroot_meta c hc_lt rc hrc
      refine ⟨by rw [hci_nPc]; exact hrm.2.2.2.2.2.1, by rw [hci_ds, haxF, G1.hg_env_params]; rfl,
        by rw [hspec_nIdxs]; exact hrm.2.2.2.2.2.2.1⟩
    · intro haxT
      obtain ⟨hplen, hs_ok⟩ := M.heF_params_ok haxT
      refine ⟨hplen, fun s hs => ?_, by rw [hci_ds, haxT, G1.hg_env_params]; rfl⟩
      obtain ⟨hs_fv, hs_lb, hs_lpd, hs_sh_cr, _⟩ := hs_ok s hs
      have hs_rk : RKeysAt V (Held B.obs.R') s := by
        intro k hk a ha
        have hk_sh : KeyIn k (shiftExpr B.obs.off s) := (keyIn_shiftExpr B.obs.off k s).mpr hk
        have hfk : (env.find? k).isSome = true := by
          have hgo : ∀ {e : KExpr}, e.constsResolve env = true → KeyIn k e → (env.find? k).isSome = true := by
            intro e
            induction e with
            | fvar _ _ ih => intro h hki; cases hki with | fvarTy hki => exact ih h hki
            | const _ _ => intro h hki; cases hki; simpa [Expr.constsResolve] using h
            | app _ _ ihf iha =>
              intro h hki; simp only [Expr.constsResolve, Bool.and_eq_true] at h
              cases hki with | appFn h1 => exact ihf h.1 h1 | appArg h1 => exact iha h.2 h1
            | lam _ _ _ iht ihb =>
              intro h hki; simp only [Expr.constsResolve, Bool.and_eq_true] at h
              cases hki with | lamTy h1 => exact iht h.1 h1 | lamBody h1 => exact ihb h.2 h1
            | forallE _ _ _ iht ihb =>
              intro h hki; simp only [Expr.constsResolve, Bool.and_eq_true] at h
              cases hki with | allTy h1 => exact iht h.1 h1 | allBody h1 => exact ihb h.2 h1
            | letE _ _ _ _ iht ihv ihb =>
              intro h hki; simp only [Expr.constsResolve, Bool.and_eq_true] at h
              cases hki with
              | letTy h1 => exact iht h.1.1 h1
              | letVal h1 => exact ihv h.1.2 h1
              | letBody h1 => exact ihb h.2 h1
            | proj _ _ _ ih =>
              intro h hki; simp only [Expr.constsResolve, Bool.and_eq_true] at h
              cases hki with | proj => exact h.1 | projBody h1 => exact ih h.2 h1
            | bvar _ | sort _ | lit _ => intro _ hki; cases hki
          exact hgo hs_sh_cr hk_sh
        have hka : k = Core.keyOf t a := hV_addr_key k a hfk ha
        have hsh_in : shiftExpr B.obs.off s ∈ T.e.ek.params := by
          rw [← M.heF_at]; exact List.mem_map_of_mem hs
        have haddr_in := (B.obs.flat_indData T.e.ek (List.mem_of_getElem? T.e.ek_at)).2.2 _ hsh_in
        have hgo_ai : ∀ {e : KExpr}, FamilyRecon.AddrIn (Held B.obs.R') (Core.keyOf t) e →
            KeyIn k e → Held B.obs.R' a := by
          intro e
          induction e with
          | fvar _ _ ih => intro hai hki; cases hki with | fvarTy h1 => exact ih hai h1
          | const _ _ => intro hai hki; cases hki; exact hai a hka.symm
          | app _ _ ihf iha =>
            intro hai hki; cases hki with | appFn h1 => exact ihf hai.1 h1 | appArg h1 => exact iha hai.2 h1
          | lam _ _ _ iht ihb =>
            intro hai hki; cases hki with | lamTy h1 => exact iht hai.1 h1 | lamBody h1 => exact ihb hai.2 h1
          | forallE _ _ _ iht ihb =>
            intro hai hki; cases hki with | allTy h1 => exact iht hai.1 h1 | allBody h1 => exact ihb hai.2 h1
          | letE _ _ _ _ iht ihv ihb =>
            intro hai hki; cases hki with
            | letTy h1 => exact iht hai.1 h1 | letVal h1 => exact ihv hai.2.1 h1 | letBody h1 => exact ihb hai.2.2 h1
          | proj _ _ _ ih =>
            intro hai hki; cases hki with | proj => exact hai.1 a hka.symm | projBody h1 => exact ih hai.2 h1
          | bvar _ | sort _ | lit _ => intro _ hki; cases hki
        exact hgo_ai haddr_in hk_sh
      refine ⟨hs_fv, hs_lb, hs_lpd, hs_rk, fun k hk hnm a ha => ?_⟩
      exact C.cert.before_aux_params eF (List.getElem_mem (derLen ▸ hc)) haxT s hs k hk (hspec_mnames ▸ hnm) a ha
  let ctxL₀ : CertRecLiftCtx Decl.rulesJWFramed := {
    V := V, f := B.f, env := env, spec := spec, g := G1.g_env, memberSynTys := memberSynTys,
    off := B.obs.off, bnl := B.obs.bnl, hoff := B.obs.off_le, flat := B.obs.flat,
    derivedF := C.cert.derivedF, S_before := C.cert.before_set, S_shift := Held B.obs.R',
    WsGoal := CertWsGoal t Ec,
    hJ_hom := Decl.rulesJWFramed_to_rulesJW,
    hJ_framed := fun hw => ⟨hw.2.1, hw.2.2⟩,
    hWsGoal := fun _ _ ⟨a, ha⟩ => ⟨a, ha a a (Nat.le_refl a) (Nat.le_refl a)⟩,
    hV_unfold := unfoldAt_levelEq_exprEqPW,
    hV_shift_closed := hV_shift_closed,
    hV_unfold_shift := unfoldAt_shift_exprEqPW_of_held hfr.muts (fun m hm => hfr.recrs m hm)
      B.obs.R'_rec_cases hR_cl hR_le_Ec hR_lv_Ec B.hR'_Ec,
    hV_unfold_closed := C.cert.before_unfold Ec (fun _ _ h => h) (fun _ _ h => h),
    hV_disj := fun k hk a ha => by
      rw [hspec_mnames] at hk
      obtain ⟨m, hm_r, rfl⟩ := List.mem_map.mp hk
      have ha_eq : a = Core.iprjAddr B.ib m :=
        Option.some.inj (ha.symm.trans (Binding.FamilyFlat.keyAddr_keyOf htwf _))
      exact ha_eq ▸ C.cert.before_disjoint m (List.mem_range.mp hm_r),
    hV_addr_key := hV_addr_key,
    hspec_mem_stored := hspec_mem_stored,
    hV_key_addr := fun _ _ _ _ => Binding.FamilyFlat.keyAddr_keyOf htwf _,
    henv_ctor_closed := fun _ _ _ _ hf =>
      let hwf := hC.store.wf _ (Ix.Kernel.Semantics.Env.find?_mem hf); ⟨hwf.1, hwf.2.2.2.1⟩,
    hflat_eq := C.hflat_eq,
    hspec_lps := rfl,
    hspec_k_len := by simp [UniformBlockSpec.memberNames],
    hspec_k_le := by rw [B.obs.flat_len, hspec_mems_len]; exact B.obs.msB_le_rs,
    hspec_nIdxs_len := by simp [UniformBlockSpec.memberNIdxs],
    hg_cls_len := G1.hg_env_cls_len.trans B.obs.flat_len.symm,
    hg_ctors_len := G1.hg_env_ctors_len.trans B.obs.flat_len.symm,
    hg_nP := G1.hg_env_nP,
    hg_params_len := G1.hg_env_params ▸ C.cert.fvsP_len.trans C.hnp_eq,
    hg_params_fvar := fun p hp => by
      rw [G1.hg_env_params]; obtain ⟨ty, hget, -⟩ := hfvsP_fvar p hp; exact ⟨ty, hget⟩,
    hflat_nonaux_lt := fun c _ et het => by
      rw [hspec_mems_len, ← B.obs.os_len]; exact B.obs.flat_aux_iff c et het,
    hflat_member := fun m hm => by
      have hm_msB : m < B.msB.size := hspec_mems_len ▸ hm
      have hm_rs : m < rs.size := Nat.lt_of_lt_of_le hm_msB B.obs.msB_le_rs
      obtain ⟨rc, hrc⟩ := hrc_of_lt m hm_rs
      have hrm := hroot_meta m hm_msB rc hrc
      set eF := C.cert.derivedF[m]'(derLen ▸ hm_rs)
      have heF_addr : eF.addr = Core.iprjAddr B.ib m := by
        have : (shiftFlatEntry B.obs.off eF).addr = (B.entries m rc hrc).e.ek.addr :=
          congrArg FlatEntry.addr (hmeta m rc hrc).heF_at
        exact this.trans ((B.entries m rc hrc).e.ek_addr.trans hrm.1)
      refine ⟨eF, List.getElem?_eq_getElem (derLen ▸ hm_rs), hrm.2.1, hrm.2.2.1, hrm.2.2.2.1, ?_, ?_⟩
      · have hm_mn : m < spec.memberNames.length := by rw [UniformBlockSpec.memberNames, List.length_map, hspec_mems_len]; exact hm_msB
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_mn, Option.getD_some]
        simp only [hspec_mnames, List.getElem_map, List.getElem_range, heF_addr]; rfl
      · intro t ht et het haddr
        have hm_fl : m < B.obs.flat.length := B.obs.flat_len.symm ▸ hm_rs
        have hem_at : B.obs.flat[m]? = some (B.entries m rc hrc).e.ek := (B.entries m rc hrc).e.ek_at
        have hem_aux : (B.entries m rc hrc).e.ek.aux = false := by
          rw [← (hmeta m rc hrc).heF_at]; exact hrm.2.1
        have hem_addr : (B.entries m rc hrc).e.ek.addr = eF.addr :=
          (B.entries m rc hrc).e.ek_addr.trans (hrm.1.trans heF_addr.symm)
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have hd := B.obs.flat_peer_distinct t m et (B.entries m rc hrc).e.ek hlt het hem_at
          rw [hem_aux] at hd; exact hd (haddr.trans hem_addr.symm)
        · have hd := B.obs.flat_peer_distinct m t (B.entries m rc hrc).e.ek et hgt hem_at het
          cases hta : et.aux with
          | false => rw [hta] at hd; exact hd (hem_addr.trans haddr.symm)
          | true =>
            rw [hta] at hd
            rcases hd with h1 | ⟨h2, _⟩
            · exact h1 (hem_addr.trans haddr.symm)
            · rw [hem_aux] at h2; cases h2
    hflat_aux_mentions := hflat_aux_mentions,
    hflat_entry := hflat_entry_ctxL,
    henv_ind_block_disj := henv_ind_disj,
    henv_ind_eq := fun c hc_fl eF ci indD cvC capsC heF hci hind hfC => by
      have hc : c < rs.size := B.obs.flat_len ▸ hc_fl
      obtain ⟨rc, hrc⟩ := hrc_of_lt c hc
      set T := B.entries c rc hrc
      set M := hmeta c rc hrc
      obtain ⟨ci', hci', hci_ind, _, _, _, _, _, _, _, _⟩ := G1.hcls_env_at c rc hrc
      have hci_eq : ci' = ci := Option.some.inj (hci'.symm.trans hci); subst ci'
      have heF_eq : eF = C.cert.derivedF[c]'(derLen ▸ hc) :=
        Option.some.inj (heF.symm.trans (List.getElem?_eq_getElem (derLen ▸ hc)))
      have heF_addr : eF.addr = T.e.paddr := by
        have : (shiftFlatEntry B.obs.off (C.cert.derivedF[c]'(derLen ▸ hc))).addr = T.e.ek.addr :=
          congrArg FlatEntry.addr M.heF_at
        exact (congrArg FlatEntry.addr heF_eq).trans (this.trans T.e.ek_addr)
      have hind_eq : indD = T.e.pInfo :=
        Option.some.inj (Option.some.inj (hind.symm.trans (heF_addr ▸ T.hpInfo_Ec)))
      subst indD
      have hcv_eq : ConstantInfo.indInfo cvC capsC = .indInfo T.cvM T.capsM :=
        Option.some.inj (hfC.symm.trans (hci_ind ▸ T.hfindM))
      injection hcv_eq with h1 h2; subst h1 h2
      refine ⟨M.hcaps_nparams, fun us pArgs instTy k ibs sM hinst hstrip hplen => ?_⟩
      have hfs := stored_ind_former_sort htwf hpin hst.decoded hEc_bas hnd hpins hC.indBlocks
        T.hfindM T.hcmEc T.hcm_info (T.hblk_eq ▸ T.hcbMEc) T.hcbM_muts (T.hidx_eq ▸ T.hmsM_at)
        us pArgs instTy k ibs sM hinst hstrip (by rw [hplen, M.hcaps_nparams, T.hpInfo_np])
      exact hfs.2.trans T.hpInfo_ni.symm,
    henv_ctor_eq := fun c hc_fl eF ci indD cvCm capsCm heF hci hind hfCm => by
      have hc : c < rs.size := B.obs.flat_len ▸ hc_fl
      obtain ⟨rc, hrc⟩ := hrc_of_lt c hc
      set T := B.entries c rc hrc
      set M := hmeta c rc hrc
      obtain ⟨ci', hci', hci_ind, -⟩ := G1.hcls_env_at c rc hrc
      have hci_eq : ci' = ci := Option.some.inj (hci'.symm.trans hci); subst ci'
      have heF_eq : eF = C.cert.derivedF[c]'(derLen ▸ hc) :=
        Option.some.inj (heF.symm.trans (List.getElem?_eq_getElem (derLen ▸ hc)))
      have heF_addr : eF.addr = T.e.paddr := by
        have : (shiftFlatEntry B.obs.off (C.cert.derivedF[c]'(derLen ▸ hc))).addr = T.e.ek.addr :=
          congrArg FlatEntry.addr M.heF_at
        exact (congrArg FlatEntry.addr heF_eq).trans (this.trans T.e.ek_addr)
      have hind_eq : indD = T.e.pInfo :=
        Option.some.inj (Option.some.inj (hind.symm.trans (heF_addr ▸ T.hpInfo_Ec)))
      subst indD
      have hcv_eq : ConstantInfo.indInfo cvCm capsCm = .indInfo T.cvM T.capsM :=
        Option.some.inj (hfCm.symm.trans (hci_ind ▸ T.hfindM))
      injection hcv_eq with h1 h2; subst h1 h2
      refine ⟨M.hcaps_ctors_len, fun j hj => ⟨M.hcaps_ctors_at j hj, fun xs' x' hxs' hxj' => ?_⟩⟩
      have hj_ru : j < rc.rules.size := by rw [T.e.rules_len]; exact hj
      have hru : rc.rules[j]? = some (rc.rules[j]'hj_ru) := Array.getElem?_eq_getElem hj_ru
      obtain ⟨xs_e, hxs_e, _, hall_j⟩ := G1.hctors_env_at c rc hrc
      have hxs_eq : xs' = xs_e := Option.some.inj (hxs'.symm.trans hxs_e); subst xs'
      obtain ⟨x_e, hx_e, hcv_e, hnF_e, -⟩ := hall_j j _ hru
      have hx_eq : x' = x_e := Option.some.inj (hxj'.symm.trans hx_e); subst x'
      set R := T.hrule_typed j _ hru
      rw [M.hcaps_ctors_at j hj, hcv_e, hnF_e, ← R.hnPc_eq]
      exact R.hfindC,
    hflat_ctor_len := fun c hc_fl eF indD xs' heF hind hxs' => by
      have hc : c < rs.size := B.obs.flat_len ▸ hc_fl
      obtain ⟨rc, hrc⟩ := hrc_of_lt c hc
      set T := B.entries c rc hrc
      have heF_eq : eF = C.cert.derivedF[c]'(derLen ▸ hc) :=
        Option.some.inj (heF.symm.trans (List.getElem?_eq_getElem (derLen ▸ hc)))
      have heF_addr : eF.addr = T.e.paddr := by
        have : (shiftFlatEntry B.obs.off (C.cert.derivedF[c]'(derLen ▸ hc))).addr = T.e.ek.addr :=
          congrArg FlatEntry.addr (hmeta c rc hrc).heF_at
        exact (congrArg FlatEntry.addr heF_eq).trans (this.trans T.e.ek_addr)
      have hind_eq : indD = T.e.pInfo :=
        Option.some.inj (Option.some.inj (hind.symm.trans (heF_addr ▸ T.hpInfo_Ec)))
      subst indD
      obtain ⟨xs_e, hxs_e, hxs_len, _⟩ := G1.hctors_env_at c rc hrc
      have hxs_eq : xs' = xs_e := Option.some.inj (hxs'.symm.trans hxs_e); subst xs'
      rw [hxs_len, T.e.rules_len, T.hpInfo_nctors],
    hflat_ctor := fun c hc_fl eF ci indD xs' j x' heF hci hind hxs' hxj' => by
      have hc : c < rs.size := B.obs.flat_len ▸ hc_fl
      obtain ⟨rc, hrc⟩ := hrc_of_lt c hc
      set T := B.entries c rc hrc
      set M := hmeta c rc hrc
      have heF_eq : eF = C.cert.derivedF[c]'(derLen ▸ hc) :=
        Option.some.inj (heF.symm.trans (List.getElem?_eq_getElem (derLen ▸ hc)))
      have heF_addr : eF.addr = T.e.paddr := by
        have : (shiftFlatEntry B.obs.off (C.cert.derivedF[c]'(derLen ▸ hc))).addr = T.e.ek.addr :=
          congrArg FlatEntry.addr M.heF_at
        exact (congrArg FlatEntry.addr heF_eq).trans (this.trans T.e.ek_addr)
      have hind_eq : indD = T.e.pInfo :=
        Option.some.inj (Option.some.inj (hind.symm.trans (heF_addr ▸ T.hpInfo_Ec)))
      subst indD
      obtain ⟨xs_e, hxs_e, hxs_len, hall_j⟩ := G1.hctors_env_at c rc hrc
      have hxs_eq : xs' = xs_e := Option.some.inj (hxs'.symm.trans hxs_e); subst xs'
      have hj_ru : j < rc.rules.size := hxs_len ▸ (List.getElem?_eq_some_iff.mp hxj').1
      have hru : rc.rules[j]? = some (rc.rules[j]'hj_ru) := Array.getElem?_eq_getElem hj_ru
      obtain ⟨x_e, hx_e, hcv_e, hnF_e, hkinds_e, _, htyN_e⟩ := hall_j j _ hru
      have hx_eq : x' = x_e := Option.some.inj (hxj'.symm.trans hx_e); subst x'
      set R := T.hrule_typed j _ hru
      set D := hclsD c rc hrc j _ hru
      have hcty_shift : RKeysAt V (Held B.obs.R') R.cty :=
        hV_shift_closed.ctorTy T.e.pInfo.blk T.e.pInfo.idx j R.cty R.cnp T.e.pblk_held R.hctor_Ec
      have hcty_keys : ∀ k, KeyIn k R.cty → k ∉ spec.memberNames → ∀ a, V.addr k = some a → C.cert.before_set a := by
        cases hax : eF.aux with
        | false =>
          have hc_msB : c < B.msB.size := by
            have := (B.obs.flat_aux_iff c T.e.ek T.e.ek_at).mp (by rw [← M.heF_at, ← heF_eq]; exact hax)
            rw [← B.obs.os_len]; exact this
          have hrm := hroot_meta c hc_msB rc hrc
          obtain ⟨indc, hmsBc, -⟩ := C.cert.ms_indc c hc_msB
          have hind_c : T.indM = indc := by
            have hcb : T.cbM = B.cib := Option.some.inj ((hrm.2.2.2.2.2.2.2.1 ▸ T.hcbM₀).symm.trans B.hcib₀)
            have hms : T.msM = B.msB := Ixon.ConstantInfo.muts.inj ((hcb ▸ T.hcbM_muts).symm.trans B.hmsB)
            exact Ixon.MutConst.indc.inj (Option.some.inj ((hms ▸ hrm.2.2.2.2.2.2.2.2 ▸ T.hmsM_at).symm.trans hmsBc))
          have hj_ct : j < indc.ctors.size := by rw [← hind_c, ← T.hpInfo_nctors, ← T.e.rules_len]; exact hj_ru
          have hct_Ec : V.ctor B.ib c j = some (R.cty, R.cnp) := by
            have h1 := R.hctor_Ec
            rw [hrm.2.2.2.2.2.2.2.1, hrm.2.2.2.2.2.2.2.2] at h1; exact h1
          intro k hk hnm a ha
          exact C.cert.before_root_ctors Ec (fun _ _ h => h) c hc_msB indc hmsBc j hj_ct R.cty R.cnp hct_Ec
            k hk (hspec_mnames ▸ hnm) a ha
        | true =>
          have hj_u64 : j < UInt64.size := by
            have h1 := R.hct; have h2 := (Array.getElem?_eq_some_iff.mp h1).1
            have h3 : T.e.pInfo.nctors = T.indM.ctors.size := T.hpInfo_nctors
            -- `j < T.indM.ctors.size < 2^64` via `T.e.rules_len` and `B.obs.tot_lt`
            have h4 : rc.rules.size ≤ B.obs.tot := by
              have hsum := G1.hg_recon_ctors_sum
              have hle : (G1.g_recon.ctors[c]'(G1.hLvEq.ctors_len ▸ G1.hg_env_ctors_len ▸ hc)).length ≤
                  (G1.g_recon.ctors.map List.length).sum :=
                List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem _))
              have hlen_c : (G1.g_recon.ctors[c]'(G1.hLvEq.ctors_len ▸ G1.hg_env_ctors_len ▸ hc)).length = rc.rules.size :=
                (G1.hLvEq.ctors_eq c (G1.g_recon.ctors[c]'(G1.hLvEq.ctors_len ▸ G1.hg_env_ctors_len ▸ hc)) xs_e
                  (List.getElem?_eq_getElem _) hxs_e).1.trans hxs_len
              omega
            have := B.obs.tot_lt; change j < 2 ^ 64; omega
          intro k hk hnm a ha
          exact C.cert.before_aux_ctors Ec (fun _ _ h => h) (fun _ _ h => h) eF
            (heF_eq ▸ List.getElem_mem (derLen ▸ hc)) hax T.e.pInfo hind j R.cty R.cnp hj_u64 R.hctor_Ec
            k hk (hspec_mnames ▸ hnm) a ha
      have hsh_ek : shiftFlatEntry B.obs.off eF = T.e.ek := heF_eq ▸ M.heF_at
      refine ⟨R.cty, R.cnp, D.after, D.pfDoms, D.ri, D.rm, D.pfRet, D.pfNorm,
        R.hctor_Ec, R.hcnp_eq, R.hcty_fv, R.hcty_lb, (C.hctor_lpd c rc hrc j _ hru).2,
        by have : (shiftFlatEntry B.obs.off eF).levels.length = T.e.ek.levels.length := congrArg (fun x => x.levels.length) hsh_ek
           simpa [shiftFlatEntry] using this.trans T.hek_lvls_len,
        hcty_shift, hcty_keys, hcv_e ▸ exprLvEq_to_exprEqPW R.hcvC_lvEq,
        hcv_e ▸ (C.hctor_lpd c rc hrc j _ hru).1,
        (by rw [R.hcnp_eq, ← R.hnPc_eq]
            change peelMotiveParams B.obs.np eF.aux (eF.params.map (shiftExpr B.obs.off)) R.nPc 0
              (exprInstLevels (eF.levels.map (shiftLevel B.obs.off)) R.cty) = some D.after
            have h1 : eF.aux = T.e.ek.aux := by simpa [shiftFlatEntry] using congrArg FlatEntry.aux hsh_ek
            have h2 : eF.params.map (shiftExpr B.obs.off) = T.e.ek.params := by
              simpa [shiftFlatEntry] using congrArg FlatEntry.params hsh_ek
            have h3 : eF.levels.map (shiftLevel B.obs.off) = T.e.ek.levels := by
              simpa [shiftFlatEntry] using congrArg FlatEntry.levels hsh_ek
            rw [h1, h2, h3]; exact D.hpeel_m),
        D.hfc,
        (fun d hd => by obtain ⟨i, hi⟩ := List.getElem?_of_mem hd; exact (D.hpfDoms_ok i d hi).2.2.1),
        (fun nd hnd => by obtain ⟨i, hi⟩ := List.getElem?_of_mem hnd; exact (D.hpfNorm_ok i nd hi).2.2.1),
        hnF_e.trans D.hpfd_len_nF.symm, hkinds_e, fun dfvs' dres' ws' hop' hws' i nd hnd_at hir => ?_⟩
      -- Compute `ws'` via `Decl.targetPiDomsWith_wrapForalls_substBVars_aux` on Pass 1 `x_e.tyN`
      have hpfNorm_lbb : ∀ (k' : Nat) (e' : KExpr), (D.pfNorm.map (invPosOf lpsR))[k']? = some e' →
          e'.looseBVarsBounded (G1.g_env.params.length + k') = true := by
        intro k' e' hk'
        rw [List.getElem?_map] at hk'
        cases hget : D.pfNorm[k']? with
        | none => rw [hget] at hk'; cases hk'
        | some nd' =>
          rw [hget, Option.map_some, Option.some.injEq] at hk'; subst hk'
          rw [G1.hg_env_params, C.cert.fvsP_len, C.hnp_eq, Decl.invPosOf_looseBVarsBounded]
          exact (D.hpfNorm_ok k' nd' hget).2.1
      have hdfvs'_len : dfvs'.length = (D.pfNorm.map (invPosOf lpsR)).length := by
        rw [List.length_map, D.hpfNorm_len, ← hnF_e]; exact Decl.openPisAtFvars_len _ hop'
      have hdfvs'_lb : ∀ v ∈ dfvs', v.looseBVarsBounded 0 = true := by
        have hgo : ∀ (n d : Nat) {e r : KExpr} {fs : List KExpr},
            openPisAtFvars n e d = some (fs, r) → ∀ v ∈ fs, v.looseBVarsBounded 0 = true := by
          intro n
          induction n with
          | zero => intro _ _ _ _ h v hv; simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1] at hv; cases hv
          | succ n' ih =>
            intro d e r fs h v hv
            cases e with
            | forallE dm bo _ =>
              simp only [openPisAtFvars] at h
              cases ho : openPisAtFvars n' (bo.instantiate1 (.fvar d dm)) (d + 1) with
              | none => rw [ho] at h; cases h
              | some p =>
                rw [ho] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1] at hv
                rcases List.mem_cons.mp hv with rfl | hv'
                · rfl
                · exact ih (d + 1) ho v hv'
            | _ => simp [openPisAtFvars] at h
        exact hgo _ _ hop'
      have hws_comp := Decl.targetPiDomsWith_wrapForalls_substBVars_aux (invPosOf lpsR D.pfRet) G1.g_env.elim
        (D.pfNorm.map (invPosOf lpsR)) dfvs' G1.g_env.params hdfvs'_len
        (fun v hv => (hfvsP_ws_lpd_cr v (G1.hg_env_params ▸ hv)).2.2.2) hdfvs'_lb hpfNorm_lbb
        (by rw [G1.hg_env_params, C.cert.fvsP_len, C.hnp_eq, List.length_map, D.hpfNorm_len,
              Decl.invPosOf_looseBVarsBounded]; exact D.hpfRet_ok.2.1)
      have htyN_map : x_e.tyN = wrapForalls (substBVars G1.g_env.params (D.pfNorm.map (invPosOf lpsR)).length (invPosOf lpsR D.pfRet))
          (((D.pfNorm.map (invPosOf lpsR)).zipIdx).map fun p => substBVars G1.g_env.params p.2 p.1) G1.g_env.elim := by
        dsimp only [lpsR]; rw [htyN_e, List.length_map, D.hpfNorm_len, G1.hg_env_params]
        congr 1
        refine List.ext_getElem (by simp) fun k' h1 h2 => ?_
        simp [List.getElem_map, List.getElem_zipIdx]
      rw [htyN_map] at hws'
      have hws'_eq : ws' = ((D.pfNorm.map (invPosOf lpsR)).zipIdx).map fun p =>
          substBVars (G1.g_env.params ++ dfvs'.take p.2) 0 p.1 :=
        Option.some.inj (hws'.symm.trans hws_comp)
      have hi_lt : i < D.pfNorm.length := (List.getElem?_eq_some_iff.mp hnd_at).1
      have hnd_eq : D.pfNorm[i]'hi_lt = nd := Option.some.inj ((List.getElem?_eq_getElem hi_lt).symm.trans hnd_at)
      refine ⟨invPosOf lpsR nd, (shiftExpr_invPosOf_of_shifted B.obs.off_le (D.hpfNorm_ok i nd hnd_at).2.2.2).symm, ?_⟩
      rw [hws'_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi_lt]), Option.getD_some]
      simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, hnd_eq]
      exact ExprEqPW.refl _
  }
  -- Stage 2D: Run Pass 1 `recRootCtorWalkJ_of_cert ctxL₀` for every root `(m, j)`
  let rootTargets := certRootHoleTargets spec.memberNames ((List.range B.obs.bnl).map .param) B.obs.np
  have hroot_cert_all : ∀ (m : Nat) (hm : m < B.msB.size) (rc : Ixon.Recursor) (hrc : rs[m]? = some (.recr rc))
      (j : Nat) (ru : Ixon.RecursorRule) (hru : rc.rules[j]? = some ru),
      let T := B.entries m rc hrc
      let R := T.hrule_typed j ru hru
      let D := hclsD m rc hrc j ru hru
      let ci := Classical.choose (G1.hcls_env_at m rc hrc)
      let xs := Classical.choose (G1.hctors_env_at m rc hrc)
      let x := Classical.choose ((Classical.choose_spec (G1.hctors_env_at m rc hrc)).2.2 j ru hru)
      ∃ (domNfs' : List KExpr) (fieldCalls : List ((Nat → Prop) × Nat)),
        domNfs'.length = x.nF ∧
        (∀ i < x.nF,
          (isRecField V B.obs.flat i (D.pfNorm.getD i default) = none ∧
            ExprEqPW (shiftExpr B.obs.off (certSubstHoles B.obs.np spec.posCtx.hi rootTargets i 0 (domNfs'.getD i default)))
              (D.pfDoms.getD i default)) ∨
          ExprEqPW (shiftExpr B.obs.off (certSubstHoles B.obs.np spec.posCtx.hi rootTargets i 0 (domNfs'.getD i default)))
            (D.pfNorm.getD i default)) ∧
        D.pfRet.getAppArgs.length = ci.nPc + ci.nIdx ∧
        (∀ a ∈ D.pfRet.getAppArgs.drop ci.nPc, exprMemberFree spec.memberNames a = true) ∧
        D.pfRet.getAppArgs.take B.obs.np =
          ((List.range B.obs.np).map fun p => (Expr.bvar (B.obs.np + D.pfDoms.length - 1 - p) : KExpr)) ∧
        (∀ i nd t, D.pfNorm[i]? = some nd → isRecField V B.obs.flat i nd = some t →
          ∃ hlt : t < B.obs.flat.length,
            let et := B.obs.flat[t]'hlt
            let ct := G1.g_env.cls.getD t default
            let leafR := (peelAll nd).2
            let tele := (peelAll nd).1.length
            (∀ d ∈ (peelAll nd).1, exprMemberFree spec.memberNames d = true) ∧
            leafR.getAppArgs.length = ct.nPc + ct.nIdx ∧
            (∀ a ∈ leafR.getAppArgs.drop ct.nPc, exprMemberFree spec.memberNames a = true) ∧
            (et.aux = false →
              (∀ k_fn us_fn, leafR.getAppFn = .const k_fn us_fn →
                us_fn.length = et.levels.length ∧
                ∀ φ : LevelParam → Nat,
                  (us_fn.map (invPosLevel lpsR)).map (Level.eval φ) = ct.lvls.map (Level.eval φ)) ∧
              leafR.getAppArgs.take ct.nPc =
                (List.range ct.nPc).map fun p => .bvar (B.obs.np + i + tele - 1 - p)) ∧
            (et.aux = true → tele = 0 ∨ ∀ s ∈ et.params, s.looseBVarsBounded 0 = true)) ∧
        (∀ dfvs ws,
          dfvs.length = x.nF →
          (∀ i < x.nF, ∃ e0,
            ExprEqPW (shiftExpr B.obs.off (certSubstHoles B.obs.np spec.posCtx.hi rootTargets i 0 (domNfs'.getD i default)))
              (shiftExpr B.obs.off e0) ∧
            ExprEqPW (substBVars (G1.g_env.params ++ dfvs.take i) 0 e0) (ws.getD i default)) →
          RecRootCtorWalkJ rulesJW env spec G1.g_env memberSynTys m x dfvs ws) := by
    intro m hm rc hrc j ru hru
    have hm_rs : m < rs.size := Nat.lt_of_lt_of_le hm B.obs.msB_le_rs
    set T := B.entries m rc hrc
    set R := T.hrule_typed j ru hru
    set D := hclsD m rc hrc j ru hru
    set eF := C.cert.derivedF[m]'(derLen ▸ hm_rs)
    have hrm := hroot_meta m hm rc hrc
    have hci_spec := Classical.choose_spec (G1.hcls_env_at m rc hrc)
    have hxs_spec := Classical.choose_spec (G1.hctors_env_at m rc hrc)
    have hx_spec := Classical.choose_spec (hxs_spec.2.2 j ru hru)
    set ci := Classical.choose (G1.hcls_env_at m rc hrc)
    set xs := Classical.choose (G1.hctors_env_at m rc hrc)
    set x := Classical.choose (hxs_spec.2.2 j ru hru)
    obtain ⟨indc, hmsBc, -⟩ := C.cert.ms_indc m hm
    have hind_c : T.indM = indc := by
      have hcb : T.cbM = B.cib := Option.some.inj ((hrm.2.2.2.2.2.2.2.1 ▸ T.hcbM₀).symm.trans B.hcib₀)
      have hms : T.msM = B.msB := Ixon.ConstantInfo.muts.inj ((hcb ▸ T.hcbM_muts).symm.trans B.hmsB)
      exact Ixon.MutConst.indc.inj (Option.some.inj ((hms ▸ hrm.2.2.2.2.2.2.2.2 ▸ T.hmsM_at).symm.trans hmsBc))
    have hj_ru : j < rc.rules.size := (Array.getElem?_eq_some_iff.mp hru).1
    have hj_ct : j < indc.ctors.size := by rw [← hind_c, ← T.hpInfo_nctors, ← T.e.rules_len]; exact hj_ru
    obtain ⟨cvC', nFj', openedCur, tyC, sC, ords, domNfs, resArgs, hfC', hcrest', hinf', hsort', htele'⟩ :=
      C.cert.root_pos m hm indc hmsBc j hj_ct
    have hfC_R : env.find? (Core.keyOf t (Core.cprjAddr B.ib m j)) = some (.ctorInfo R.cvC B.obs.np R.nFj) := by
      have h1 := R.hfindC
      rw [hrm.2.2.2.2.2.2.2.1, hrm.2.2.2.2.2.2.2.2, R.hnPc_eq, hrm.2.2.2.2.2.1] at h1; exact h1
    have hciC_eq : ConstantInfo.ctorInfo cvC' C.cert.nP nFj' = .ctorInfo R.cvC B.obs.np R.nFj :=
      Option.some.inj (hfC'.symm.trans hfC_R)
    injection hciC_eq with hcv_eq' _ hnFj_eq'
    subst cvC'; subst nFj'
    have hcv_lps : R.cvC.levelParams = spec.lps := by
      rw [(C.hctor_lpd m rc hrc j ru hru).1, ← T.hcvM_lps, hrm.2.2.2.2.1]
    have hinst_self : R.cvC.type.instantiateLevelParams R.cvC.levelParams (spec.lps.map .param) = R.cvC.type := by
      rw [hcv_lps, Ix.Kernel.Expr.instantiateLevelParams_self]
    have hwfC := hC.store.wf _ (Ix.Kernel.Semantics.Env.find?_mem hfC_R)
    have hhi_eq : spec.posCtx.hi = C.cert.nP + B.msB.size := by
      simp [UniformBlockSpec.posCtx, PosCtx.hi, PosCtx.totalHoles, PosCtx.k, hspec_mnames, C.hnp_eq, spec]
    have hopen_ok := uNestCrest_lpd_ws_cr (env := env) (lps := spec.lps) (hi := spec.posCtx.hi)
      (by rw [C.cert.holes0_len, List.length_map, List.length_range])
      (fun d hd => let ⟨h1, h2, h3, _⟩ := hfvsP_ws_lpd_cr d hd
        ⟨h1, wscoped_mono_mrg (by rw [hhi_eq, C.hnp_eq]; omega) h2, h3⟩)
      (fun h hh => by
        obtain ⟨m', hm', rfl⟩ := List.mem_iff_getElem.mp hh
        have hm'_m : m' < spec.members.length := by rw [hspec_mems_len, ← C.cert.holes0_len]; exact hm'
        obtain ⟨_, instM, _, _, hhol, hlpd, hws, hcr, _⟩ := hholes0_ok m' hm'_m
        have heq : C.cert.holes0[m']'hm' = .fvar (spec.nP + m') instM :=
          Option.some.inj ((List.getElem?_eq_getElem hm').symm.trans hhol)
        rw [heq]
        have hm'_b : m' < B.msB.size := hspec_mems_len ▸ hm'_m
        refine ⟨hlpd, ?_, hcr⟩
        simp only [Expr.WScoped, hhi_eq, C.hnp_eq]
        exact ⟨by change B.obs.np + m' < B.obs.np + B.msB.size; omega,
          wscoped_mono_mrg (Nat.le_add_right spec.nP m') hws⟩)
      hwfC.1 (hcv_lps ▸ hwfC.2.1) hwfC.2.2.1 hcrest'
    have hinst_tyD : instPisWith G1.g_env.params R.cvC.type = some x.tyD := by
      have h1 := hx_spec.2.2.2.2.1
      have hds_eq : (if C.cert.derivedF[m]'(derLen ▸ hm_rs) |>.aux then
          List.map (substBVars C.cert.fvsP 0) (C.cert.derivedF[m]'(derLen ▸ hm_rs)).params
        else C.cert.fvsP) = G1.g_env.params := by
        rw [hrm.2.1, G1.hg_env_params]; rfl
      rw [hrm.2.2.2.1, hinst_self, hds_eq] at h1; exact h1
    have htyD_eq : ExprEqPW (uReplaceFVars (recNfBackMap spec.nP spec.posCtx.hi
        (rootMemberTargets spec G1.g_env) []) openedCur) x.tyD :=
      uNestCrest_recNfBackMap_eqPW (spec := spec) (g := G1.g_env) (holes0 := C.cert.holes0)
        (G1.hg_env_params ▸ C.cert.fvsP_len.trans C.hnp_eq)
        (fun p hp => by
          rw [G1.hg_env_params]; obtain ⟨ty, hg, _, hfb, hlb, -⟩ := hfvsP_fvar p hp; exact ⟨ty, hg, hfb, hlb⟩)
        (by simp [UniformBlockSpec.memberNames]) (C.cert.holes0_len.trans hspec_mems_len.symm)
        (fun m' hm' => by obtain ⟨_, instM, _, _, hhol, -⟩ := hholes0_ok m' hm'; exact ⟨instM, hhol⟩)
        hwfC.1 hwfC.2.2.2.1 (by rw [hspec_mnames, G1.hg_env_params]; simpa only [spec, C.hbnl_eq, ConstantInfo.toConstantVal] using hcrest') hinst_tyD
    have hsh_ek : shiftFlatEntry B.obs.off eF = T.e.ek := (hmeta m rc hrc).heF_at
    have heF_addr : eF.addr = T.e.paddr := (congrArg FlatEntry.addr hsh_ek).trans T.e.ek_addr
    have hcty_shift : RKeysAt V (Held B.obs.R') R.cty :=
      hV_shift_closed.ctorTy T.e.pInfo.blk T.e.pInfo.idx j R.cty R.cnp T.e.pblk_held R.hctor_Ec
    have hcty_keys : ∀ k, KeyIn k R.cty → k ∉ spec.memberNames → ∀ a, V.addr k = some a → C.cert.before_set a := by
      have hct_Ec : V.ctor B.ib m j = some (R.cty, R.cnp) := by
        have h1 := R.hctor_Ec
        rw [hrm.2.2.2.2.2.2.2.1, hrm.2.2.2.2.2.2.2.2] at h1; exact h1
      intro k hk hnm a ha
      exact C.cert.before_root_ctors Ec (fun _ _ h => h) m hm indc hmsBc j hj_ct R.cty R.cnp hct_Ec
        k hk (hspec_mnames ▸ hnm) a ha
    have hres := recRootCtorWalkJ_of_cert ctxL₀ (m := m) (j := j) (eF := eF) (ci := ci) (indD := T.e.pInfo)
      (xs := xs) (x := x) (holes0 := C.cert.holes0) (openedCur := openedCur) (tyC := tyC) (sC := sC)
      (ords := ords) (domNfs := domNfs) (resArgs := resArgs)
      (cty := R.cty) (after := D.after) (pfRet := D.pfRet) (pfDoms := D.pfDoms) (pfNorm := D.pfNorm)
      (ri := D.ri) (rm := D.rm) (np := R.cnp)
      (hspec_mems_len.symm ▸ hm) (List.getElem?_eq_getElem (derLen ▸ hm_rs))
      hci_spec.1 (heF_addr ▸ T.hpInfo_Ec) hxs_spec.1 hx_spec.1
      (C.cert.holes0_len.trans hspec_mems_len.symm)
      (fun m' hm' => by
        obtain ⟨synM, instM, h1, h2, h3, -⟩ := hholes0_ok m' hm'
        exact ⟨synM, instM, h1, G1.hg_env_params.symm ▸ h2, h3⟩)
      (by rw [hx_spec.2.1, hinst_self, hspec_mnames, G1.hg_env_params]; simpa only [spec, C.hbnl_eq] using hcrest')
      hopen_ok.1 hopen_ok.2.1 hopen_ok.2.2
      (by rw [hposCtx_eq]; exact hinf') (by rw [hposCtx_eq]; exact hsort')
      (by rw [hposCtx_eq, hx_spec.2.2.1]; dsimp only [ctxL₀]; rw [hspec_mnames]; simpa only [C.hnp_eq, C.hbnl_eq] using htele')
      R.hctor_Ec R.hcnp_eq R.hcty_fv R.hcty_lb (C.hctor_lpd m rc hrc j ru hru).2
      (by have : (shiftFlatEntry B.obs.off eF).levels.length = T.e.ek.levels.length := congrArg (fun x => x.levels.length) hsh_ek
          simpa [shiftFlatEntry] using this.trans T.hek_lvls_len)
      hcty_shift hcty_keys (hx_spec.2.1 ▸ exprLvEq_to_exprEqPW R.hcvC_lvEq)
      (hx_spec.2.1 ▸ (C.hctor_lpd m rc hrc j ru hru).1)
      (by rw [R.hcnp_eq, ← R.hnPc_eq]
          change peelMotiveParams B.obs.np eF.aux (eF.params.map (shiftExpr B.obs.off)) R.nPc 0
            (exprInstLevels (eF.levels.map (shiftLevel B.obs.off)) R.cty) = some D.after
          have h1 : eF.aux = T.e.ek.aux := by simpa [shiftFlatEntry] using congrArg FlatEntry.aux hsh_ek
          have h2 : eF.params.map (shiftExpr B.obs.off) = T.e.ek.params := by
            simpa [shiftFlatEntry] using congrArg FlatEntry.params hsh_ek
          have h3 : eF.levels.map (shiftLevel B.obs.off) = T.e.ek.levels := by
            simpa [shiftFlatEntry] using congrArg FlatEntry.levels hsh_ek
          rw [h1, h2, h3]; exact D.hpeel_m)
      D.hfc
      (fun d hd => by obtain ⟨i, hi⟩ := List.getElem?_of_mem hd; exact (D.hpfDoms_ok i d hi).2.2.1)
      (fun nd hnd => by obtain ⟨i, hi⟩ := List.getElem?_of_mem hnd; exact (D.hpfNorm_ok i nd hi).2.2.1)
      (hx_spec.2.2.1.trans D.hpfd_len_nF.symm) hx_spec.2.2.2.1 htyD_eq
    exact hres
  -- Stage 2D′: Run Pass 1 `auxSeed_of_cert ctxL₀` for every aux `c` (`B.msB.size ≤ c < rs.size`)
  have haux_cert_all : ∀ (c : Nat) (hc_ge : B.msB.size ≤ c) (rc : Ixon.Recursor) (hrc : rs[c]? = some (.recr rc)),
      let hc : c < rs.size := (Array.getElem?_eq_some_iff.mp hrc).1
      let T := B.entries c rc hrc
      let eF := C.cert.derivedF[c]'(derLen ▸ hc)
      let ci := Classical.choose (G1.hcls_env_at c rc hrc)
      ∃ (pArgs : List KExpr) (grpNames : List KKey) (cIdxs : List Nat) (instTys : List KExpr)
        (grpClsRel : Nat → Nat → Prop) (cLoc : Nat),
        T.capsM.all ≠ [] ∧
        spec.memberNames.contains ci.ind = false ∧
        ci.ind ≠ Ix.Kernel.quotName ∧
        ci.lvls.length = T.cvM.levelParams.length ∧
        pArgs.length = T.capsM.nparams ∧
        (∀ d ∈ pArgs, d.looseBVarsBounded 0 = true ∧ d.fvarsBelow spec.posCtx.hi ∧
          FvarLeavesMatch (G1.g_env.params ++ C.cert.holes0) d ∧ exprMemberFree spec.memberNames d = true) ∧
        pArgs.length = ci.ds.length ∧
        (∀ p < ci.ds.length,
          ExprEqPW (uReplaceFVars (recNfBackMap spec.nP spec.posCtx.hi
            (rootMemberTargets spec G1.g_env) []) (pArgs.getD p default)) (ci.ds.getD p default)) ∧
        grpNames.Nodup ∧ (∀ x, x ∈ grpNames ↔ x ∈ T.capsM.all) ∧
        cIdxs.length = grpNames.length ∧ instTys.length = grpNames.length ∧
        cLoc < grpNames.length ∧ grpNames.getD cLoc default = ci.ind ∧ grpClsRel cLoc c ∧
        (∃ tyF, rulesJW.infer env spec.posCtx.hi
          (Expr.mkAppN (.const (grpNames.getD 0 default) ci.lvls) pArgs) tyF) ∧
        (∀ cL < grpNames.length,
          RecPosContMem rulesJW env spec G1.g_env memberSynTys
            spec.posCtx spec.posCtx (rootMemberTargets spec G1.g_env)
            (rootHoleCls spec.members.length)
            T.cvM.levelParams T.capsM.nparams ci.lvls pArgs spec.resSort
            grpNames cIdxs instTys grpClsRel cL) ∧
        (∃ instAbs ibsAbs sM,
          uInstPisWith pArgs (T.cvM.type.instantiateLevelParams T.cvM.levelParams ci.lvls) = some instAbs ∧
          instAbs.stripPis ci.nIdx = some (ibsAbs, .sort sM) ∧
          ∀ φ : LevelParam → Nat, Level.eval φ sM = Level.eval φ spec.resSort) ∧
        (∀ (j : Nat) (ru : Ixon.RecursorRule) (hru : rc.rules[j]? = some ru),
          let D := hclsD c rc hrc j ru hru
          D.pfRet.getAppArgs.length = ci.nPc + ci.nIdx ∧
          (∀ a ∈ D.pfRet.getAppArgs.drop ci.nPc, exprMemberFree spec.memberNames a = true) ∧
          ∀ i nd t, D.pfNorm[i]? = some nd → isRecField V B.obs.flat i nd = some t →
            ∃ hlt : t < B.obs.flat.length,
              let et := B.obs.flat[t]'hlt
              let ct := G1.g_env.cls.getD t default
              let leafR := (peelAll nd).2
              let tele := (peelAll nd).1.length
              (∀ d ∈ (peelAll nd).1, exprMemberFree spec.memberNames d = true) ∧
              leafR.getAppArgs.length = ct.nPc + ct.nIdx ∧
              (∀ a ∈ leafR.getAppArgs.drop ct.nPc, exprMemberFree spec.memberNames a = true) ∧
              (et.aux = false →
                (∀ k_fn us_fn, leafR.getAppFn = .const k_fn us_fn →
                  us_fn.length = et.levels.length ∧
                  ∀ φ : LevelParam → Nat,
                    (us_fn.map (invPosLevel lpsR)).map (Level.eval φ) = ct.lvls.map (Level.eval φ)) ∧
                leafR.getAppArgs.take ct.nPc =
                  (List.range ct.nPc).map fun p => .bvar (B.obs.np + i + tele - 1 - p)) ∧
              (et.aux = true → tele = 0 ∨ ∀ s ∈ et.params, s.looseBVarsBounded 0 = true)) := by
    intro c hc_ge rc hrc
    have hc : c < rs.size := (Array.getElem?_eq_some_iff.mp hrc).1
    set T := B.entries c rc hrc
    set M := hmeta c rc hrc
    set eF := C.cert.derivedF[c]'(derLen ▸ hc)
    have hci_spec := Classical.choose_spec (G1.hcls_env_at c rc hrc)
    set ci := Classical.choose (G1.hcls_env_at c rc hrc)
    have heF_aux : eF.aux = true := by
      cases hax : eF.aux with
      | true => rfl
      | false =>
        have := (B.obs.flat_aux_iff c T.e.ek T.e.ek_at).mp (by rw [← M.heF_at]; exact hax)
        rw [B.obs.os_len] at this; omega
    have heF_addr : eF.addr = T.e.paddr := (congrArg FlatEntry.addr M.heF_at).trans T.e.ek_addr
    obtain ⟨eSp, bCblk, aidx, cvC', capsC', nPc', heSp_len, heSp_ok, hfC', hnqC', heF_ip,
      ⟨cmC, hcmC_Ec, hcmC_info, haidx_u64⟩, hbCblk_ne, hlvl_len, heSp_nPc, _⟩ :=
      C.cert.aux_pos eF (List.getElem_mem (derLen ▸ hc)) heF_aux
    have hfC_T : ConstantInfo.indInfo cvC' capsC' = .indInfo T.cvM T.capsM :=
      Option.some.inj (hfC'.symm.trans (heF_addr ▸ T.hfindM))
    injection hfC_T with hcvC_eq hcapsC_eq; subst cvC'; subst capsC'
    have heF0_mem : (⟨Core.iprjAddr bCblk 0, true, eF.params, eF.levels⟩ : FlatEntry) ∈ C.cert.derivedF :=
      C.haux_head eF (List.getElem_mem (derLen ▸ hc)) heF_aux bCblk aidx cmC heF_ip hcmC_Ec hcmC_info
    obtain ⟨eSp0, bCblk0, aidx0, cvC0, capsC0, nPc0, heSp0_len, heSp0_ok, hfC0, _, heF0_ip,
      ⟨cmC0, hcmC0_Ec, hcmC0_info, haidx0_u64⟩, _, hlvl0_len, _, hhead0⟩ :=
      C.cert.aux_pos _ heF0_mem rfl
    have hcm_T : cmC = T.cm := Option.some.inj (hcmC_Ec.symm.trans (heF_addr ▸ T.hcmEc)); subst cmC
    have hip_T : T.ip = ⟨aidx.toUInt64, bCblk⟩ := Ixon.ConstantInfo.iPrj.inj (T.hcm_info.symm.trans hcmC_info)
    have haidx_eq : aidx = T.e.pInfo.idx := by
      rw [T.hidx_eq, hip_T]; dsimp only
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt haidx_u64]
    have hbCblk_eq : bCblk = T.e.pInfo.blk := by rw [T.hblk_eq, hip_T]
    -- Show `bCblk0 = bCblk`, `aidx0 = 0`, and `T.capsM.all = capsC0.all` + `aidx < T.capsM.all.length`
    have hblk0_and_all : bCblk0 = bCblk ∧ aidx0 = 0 ∧ T.capsM.all = capsC0.all ∧
        T.capsM.nparams = capsC0.nparams ∧ aidx < capsC0.all.length := by
      have hcb_R' : recordOf B.obs.R' T.e.pInfo.blk = some T.cbM :=
        Typing.held_of_agree B.obs.R'_agree T.e.pblk_held T.hcbM₀
      cases hres : Ix.Kernel.reservedBasisNames.contains (Core.keyOf t T.e.paddr) with
      | true =>
        have hmem_res := List.mem_of_elem_eq_true hres
        have hrole_b := List.all_eq_true.mp reservedBasisNames_role_mrg _ hmem_res
        obtain ⟨r, hr_ord, hr_eq⟩ : ∃ r ∈ TableInhabit.basisRoleOrder, Core.keyOf t T.e.paddr = .role r := by
          cases hk : Core.keyOf t T.e.paddr with
          | role r => rw [hk] at hrole_b; exact ⟨r, List.mem_of_elem_eq_true hrole_b, rfl⟩
          | id _ | aux _ _ => rw [hk] at hrole_b; cases hrole_b
        obtain ⟨ab, cb, _, hkb, hcb_st⟩ := basisRole_in_basisStore_mr htwf hpin hr_ord
        have ha_eq : T.e.paddr = ab := Core.keyOf_inj htwf (hr_eq.trans hkb.symm)
        have hcm_ab : recordOf Ec ab = some T.cm := by rw [← ha_eq]; exact T.hcmEc
        have hcm_cb : T.cm = cb := Option.some.inj (hcm_ab.symm.trans (hEc_bas ab cb hcb_st))
        have hmem_cb : (ab, cb) ∈ StoreInhabit.basisRows := StoreInhabit.store_record_inv hcb_st
        have ha0 : aidx = 0 := by
          have h0 := beq_iff_eq.mp (by
            have h1 := List.all_eq_true.mp basisRows_iprj_idx0_mrg (ab, cb) hmem_cb
            rw [← hcm_cb, T.hcm_info] at h1; exact h1)
          rw [hip_T] at h0; dsimp only at h0
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt haidx_u64] at h0; exact h0
        subst ha0
        have hcm_ip0 : recordOf Ec (Core.iprjAddr bCblk 0) = some T.cm := by
          rw [← heF_ip, heF_addr]; exact T.hcmEc
        have hcm_eq : cmC0 = T.cm := Option.some.inj (hcmC0_Ec.symm.trans hcm_ip0)
        have hip_eq := Ixon.ConstantInfo.iPrj.inj ((hcm_eq ▸ hcmC0_info).symm.trans hcmC_info)
        have haidx0_eq : aidx0 = 0 := by
          have h1 := congrArg UInt64.toNat (congrArg Ixon.InductiveProj.idx hip_eq)
          dsimp only at h1
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt haidx0_u64] at h1; exact h1
        have hf_ip0 : env.find? (Core.keyOf t (Core.iprjAddr bCblk 0)) = some (.indInfo T.cvM T.capsM) := by
          rw [← heF_ip, heF_addr]; exact T.hfindM
        have hfind_eq : ConstantInfo.indInfo cvC0 capsC0 = .indInfo T.cvM T.capsM :=
          Option.some.inj (hfC0.symm.trans hf_ip0)
        injection hfind_eq with _ hcaps_eq
        have hcaps_ne : T.capsM.all.length > 0 := by
          obtain ⟨ci_b, hf_b, ⟨kind, hmem_k⟩⟩ := StoreInhabit.basisEnv_find hr_ord
          have hname_b : ci_b.name = .role r := Core.WhnfAux.name_of_find hf_b
          have hf_e : env.find? (.role r) = some ci_b := by
            rw [← hname_b]; exact Ix.Cert.AcceptedKeys.find?_name_of_nodup hnd ci_b (hpins kind ci_b hmem_k)
          have hci_eq : ci_b = .indInfo T.cvM T.capsM := Option.some.inj (hf_e.symm.trans (hr_eq ▸ T.hfindM))
          obtain ⟨hmb, _⟩ := basisEnv_find_mem (hci_eq ▸ hf_b)
          have h2 := List.all_eq_true.mp basisEnv_ind_all_pos_mrg (.indInfo T.cvM T.capsM) hmb
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
          rcases h2 with hq | hpos
          · have hnmT : T.cvM.name = Core.keyOf t eF.addr := (Core.WhnfAux.name_of_find T.hfindM).trans (heF_addr ▸ rfl)
            exact absurd (hnmT.symm.trans hq) hnqC'
          · exact hpos
        exact ⟨congrArg Ixon.InductiveProj.block hip_eq, haidx0_eq, congrArg IndCaps.all hcaps_eq.symm,
          congrArg IndCaps.nparams hcaps_eq.symm, hcaps_eq ▸ hcaps_ne⟩
      | false =>
        have hcm_at : Ix.Cert.recordAt Ec T.e.paddr = some T.cm :=
          (Typing.recordOf_eq_recordAt_of_decoded hst.decoded _).symm.trans T.hcmEc
        obtain ⟨cb_nb, ms_nb, ak_nb, hcb_nb_at, hcb_nb_muts, hak_pos, hak_le, _, hpref, hmems, -⟩ :=
          hC.indBlocks.nonBasisBlocks T.hfindM hres hcm_at T.hcm_info
        have hcb_nb_Ec : recordOf Ec T.ip.block = some cb_nb :=
          (Typing.recordOf_eq_recordAt_of_decoded hst.decoded _).trans hcb_nb_at
        have hcb_nb_eq : cb_nb = T.cbM := Option.some.inj (hcb_nb_Ec.symm.trans (T.hblk_eq ▸ T.hcbMEc))
        subst cb_nb
        have hms_nb_eq : ms_nb = T.msM := Ixon.ConstantInfo.muts.inj (hcb_nb_muts.symm.trans T.hcbM_muts)
        subst ms_nb
        obtain ⟨ind0, hind0⟩ := (hpref 0 (Nat.lt_of_lt_of_le hak_pos hak_le)).mpr hak_pos
        have hm0_R : recordOf B.obs.R' (Core.iprjAddr bCblk 0) = some (memberProjection bCblk 0 (.indc ind0)) := by
          simpa [LoadedReads.memberAddr_indc, hbCblk_eq] using
            (B.obs.R'_usedClosed.2 _ _ _ hcb_R' T.hcbM_muts 0 (.indc ind0) hind0).1
        have hcm0_eq : cmC0 = memberProjection bCblk 0 (.indc ind0) :=
          Option.some.inj (hcmC0_Ec.symm.trans (B.hR'_Ec _ _ hm0_R))
        have hip_eq : (⟨aidx0.toUInt64, bCblk0⟩ : Ixon.InductiveProj) = ⟨(0 : Nat).toUInt64, bCblk⟩ :=
          Ixon.ConstantInfo.iPrj.inj (hcmC0_info.symm.trans (hcm0_eq ▸ rfl))
        have haidx0_eq : aidx0 = 0 := by
          have h1 := congrArg UInt64.toNat (congrArg Ixon.InductiveProj.idx hip_eq)
          dsimp only at h1
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt haidx0_u64] at h1; exact h1
        have haidx_lt_ak : aidx < ak_nb := by
          rw [haidx_eq]
          exact (hpref T.e.pInfo.idx (Array.getElem?_eq_some_iff.mp T.hmsM_at).1).mp ⟨T.indM, T.hmsM_at⟩
        obtain ⟨⟨cvA, capsA, hfA, hA_all, hA_np, -⟩, -⟩ := hmems T.e.pInfo.idx (haidx_eq ▸ haidx_lt_ak) T.indM T.hmsM_at
        obtain ⟨⟨cv0, caps0, hf0, h0_all, h0_np, -⟩, -⟩ := hmems 0 hak_pos ind0 hind0
        have hfA' : env.find? (Core.keyOf t T.e.paddr) = some (.indInfo cvA capsA) := by
          rw [T.hpaddr_canon, T.hblk_eq]; exact hfA
        have hf0' : env.find? (Core.keyOf t (Core.iprjAddr bCblk 0)) = some (.indInfo cv0 caps0) := by
          rw [hbCblk_eq, T.hblk_eq]; exact hf0
        have hT_eq : ConstantInfo.indInfo T.cvM T.capsM = .indInfo cvA capsA :=
          Option.some.inj (T.hfindM.symm.trans hfA')
        have h0_eq : ConstantInfo.indInfo cvC0 capsC0 = .indInfo cv0 caps0 :=
          Option.some.inj (hfC0.symm.trans hf0')
        injection hT_eq with _ hT_caps; injection h0_eq with _ h0_caps
        have hnp_eq : capsA.nparams = caps0.nparams := by
          have hnm0 : spec.memberNames.contains (Core.keyOf t (Core.iprjAddr bCblk 0)) = false := by
            cases hc0 : spec.memberNames.contains (Core.keyOf t (Core.iprjAddr bCblk 0)) with
            | false => rfl
            | true =>
              exfalso
              have hm_in := List.mem_of_elem_eq_true hc0
              rw [hspec_mnames] at hm_in
              obtain ⟨m', hm'_r, hm'_eq⟩ := List.mem_map.mp hm_in
              have ha_eq := Core.keyOf_inj htwf hm'_eq
              obtain ⟨cm', hcm'_Ec, hcm'_info⟩ := hmem_rec m' (List.mem_range.mp hm'_r)
              have hrec_m' : recordOf Ec (Core.iprjAddr B.ib m') = some (memberProjection bCblk 0 (.indc ind0)) := by
                rw [ha_eq]; exact B.hR'_Ec _ _ hm0_R
              have hcm_eq' := Option.some.inj (hcm'_Ec.symm.trans hrec_m')
              rw [hcm_eq'] at hcm'_info
              exact hbCblk_ne (congrArg Ixon.InductiveProj.block (Ixon.ConstantInfo.iPrj.inj hcm'_info))
          have hmem_in : Core.keyOf t (Core.iprjAddr T.ip.block T.e.pInfo.idx) ∈ caps0.all := by
            rw [h0_all]; exact List.mem_map.mpr ⟨T.e.pInfo.idx, List.mem_range.mpr (haidx_eq ▸ haidx_lt_ak), rfl⟩
          exact (henv_ind_disj _ cv0 caps0 hf0' hnm0 _ hmem_in).2 cvA capsA hfA
        exact ⟨congrArg Ixon.InductiveProj.block hip_eq, haidx0_eq,
          by rw [hT_caps, h0_caps, hA_all, h0_all],
          by rw [hT_caps, h0_caps, hnp_eq],
          by rw [h0_caps, h0_all, List.length_map, List.length_range]; exact haidx_lt_ak⟩
    obtain ⟨hbCblk0_eq, haidx0_eq, hcaps_all_eq, hcaps_np_eq, haidx_lt_all⟩ := hblk0_and_all
    subst bCblk0; subst aidx0
    obtain ⟨ak, cIdxs, instTys, hak_pos, hgrp_nd, hcaps0_all, hcaps0_np, hcIdxs_len, hinstTys_len,
      hgrp0, hpArgs_basic, hinf0, hmem_all⟩ := hhead0 rfl
    let grpNames := (List.range ak).map fun m => Core.keyOf t (Core.iprjAddr bCblk m)
    let pArgs_abs := eSp0.map fun s =>
      uReplaceFVars (uNestKeyMap C.cert.fvsP C.cert.holes0)
        (uReplaceApps (uNestCanonSub ((List.range B.msB.size).map fun i => Core.keyOf t (Core.iprjAddr B.ib i))
          ((List.range C.cert.bnl).map .param) C.cert.nP) 0 C.cert.nP s)
    have hhi_eq : spec.posCtx.hi = C.cert.nP + B.msB.size := by
      simp [UniformBlockSpec.posCtx, PosCtx.hi, PosCtx.totalHoles, PosCtx.k, hspec_mnames, C.hnp_eq, spec]
    have hci_nm : spec.memberNames.contains ci.ind = false := by
      cases hct : spec.memberNames.contains ci.ind with
      | false => rfl
      | true =>
        exfalso
        have hm_in := List.mem_of_elem_eq_true hct
        rw [hspec_mnames, hci_spec.2.1, ← heF_addr, heF_ip] at hm_in
        obtain ⟨m', hm'_r, hm'_eq⟩ := List.mem_map.mp hm_in
        have ha_eq := Core.keyOf_inj htwf hm'_eq
        obtain ⟨cm', hcm'_Ec, hcm'_info⟩ := hmem_rec m' (List.mem_range.mp hm'_r)
        have hrec_m' : recordOf Ec (Core.iprjAddr B.ib m') = some T.cm := by
          rw [ha_eq, ← heF_ip, heF_addr]; exact T.hcmEc
        have hcm_eq' := Option.some.inj (hcm'_Ec.symm.trans hrec_m')
        have hip_eq := Ixon.ConstantInfo.iPrj.inj ((hcm_eq' ▸ hcm'_info).symm.trans hcmC_info)
        exact hbCblk_ne (congrArg Ixon.InductiveProj.block hip_eq).symm
    have hflm_fvsP : ∀ d ∈ C.cert.fvsP, FvarLeavesMatch (C.cert.fvsP ++ C.cert.holes0) d :=
      fun d hd => Decl.fvarLeavesMatch_append_right (G1.hg_env_params ▸ G1.henv_params_flm d (G1.hg_env_params.symm ▸ hd))
    have hflm_holes0 : ∀ h ∈ C.cert.holes0, FvarLeavesMatch (C.cert.fvsP ++ C.cert.holes0) h := by
      intro h hh
      obtain ⟨m', hm', rfl⟩ := List.mem_iff_getElem.mp hh
      have hm'_m : m' < spec.members.length := by rw [hspec_mems_len, ← C.cert.holes0_len]; exact hm'
      obtain ⟨_, instM, _, _, hhol, _, _, _, hflm_i⟩ := hholes0_ok m' hm'_m
      have heq : C.cert.holes0[m']'hm' = .fvar (spec.nP + m') instM :=
        Option.some.inj ((List.getElem?_eq_getElem hm').symm.trans hhol)
      rw [heq]
      intro l hl
      simp only [Expr.fvarLeaves, List.mem_cons] at hl
      rcases hl with rfl | hl
      · exact ⟨.fvar (spec.nP + m') instM, by
          rw [List.getElem?_append_right (by rw [C.cert.fvsP_len, C.hnp_eq]; dsimp only [spec]; omega),
            C.cert.fvsP_len, C.hnp_eq, Nat.add_sub_cancel_left]
          exact hhol, rfl⟩
      · exact Decl.fvarLeavesMatch_append_right hflm_i l hl
    have hpArgs_ok : ∀ d ∈ pArgs_abs, d.looseBVarsBounded 0 = true ∧ d.fvarsBelow spec.posCtx.hi ∧
        FvarLeavesMatch (G1.g_env.params ++ C.cert.holes0) d ∧ exprMemberFree spec.memberNames d = true := by
      intro d hd
      obtain ⟨hlb, hfb, hmf⟩ := hpArgs_basic d hd
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hd
      obtain ⟨p, hp⟩ := List.getElem?_of_mem hs
      have hp_ef : p < eF.params.length := by rw [← heSp0_len]; exact (List.getElem?_eq_some_iff.mp hp).1
      have hs_fb : s.fvarsBelow C.cert.nP := (heSp0_ok p s _ hp (List.getElem?_eq_getElem hp_ef)).2.2.1
      have hrep_fb : (uReplaceApps (uNestCanonSub ((List.range B.msB.size).map fun i => Core.keyOf t (Core.iprjAddr B.ib i))
          ((List.range C.cert.bnl).map .param) C.cert.nP) 0 C.cert.nP s).fvarsBelow
          (C.cert.fvsP.length + C.cert.holes0.length) := by
        rw [C.cert.fvsP_len, C.cert.holes0_len]
        have h1 := uReplaceApps_uNestCanonSub_fvarsBelow
          (names := (List.range B.msB.size).map fun i => Core.keyOf t (Core.iprjAddr B.ib i))
          (us := (List.range C.cert.bnl).map .param) hs_fb
        simpa [List.length_map, List.length_range] using h1
      refine ⟨hlb, hhi_eq.symm ▸ hfb, ?_, hspec_mnames.symm ▸ hmf⟩
      rw [G1.hg_env_params]
      exact fvarLeavesMatch_uReplaceFVars_uNestKeyMap hflm_fvsP hflm_holes0 hrep_fb
    have hpArgs_align : ∀ p < eF.params.length,
        ExprEqPW (certSubstHoles spec.nP spec.posCtx.hi rootTargets 0 0 (pArgs_abs.getD p default))
          (eF.params.getD p default) := by
      intro p hp
      have hp_sp : p < eSp0.length := heSp0_len.symm ▸ hp
      have hp_abs : p < pArgs_abs.length := by simp [pArgs_abs, hp_sp]
      set s := eSp0[p]'hp_sp
      set sF := eF.params[p]'hp
      obtain ⟨hsF_lb, hsF_fv, hs_fb, hs_eq⟩ := heSp0_ok p s sF (List.getElem?_eq_getElem hp_sp) (List.getElem?_eq_getElem hp)
      have hget_p : pArgs_abs.getD p default = uReplaceFVars (uNestKeyMap C.cert.fvsP C.cert.holes0)
          (uReplaceApps (uNestCanonSub spec.memberNames ((List.range B.obs.bnl).map .param) B.obs.np) 0 B.obs.np s) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp_abs, Option.getD_some]
        simp only [pArgs_abs, List.getElem_map, hspec_mnames, C.hnp_eq, C.hbnl_eq, s]
      have hget_sF : eF.params.getD p default = sF := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
      rw [hget_p, hget_sF]
      have hcancel := certSubstHoles_uReplaceApps_cancel (nP := spec.nP) (baseHi := spec.nP)
        (hi := spec.posCtx.hi) (targets := rootTargets)
        (names := spec.memberNames) (us := (List.range B.obs.bnl).map .param)
        (ds := C.cert.fvsP) (holes := C.cert.holes0) (concArgs := Typing.certBvarsDesc spec.nP spec.nP)
        (Nat.le_refl _) (by rw [hhi_eq, C.hnp_eq, hspec_mnames, List.length_map, List.length_range])
        (by rw [certBvarsDesc_length, C.cert.fvsP_len, C.hnp_eq])
        (fun m' hm' => by
          have hm'_m : m' < spec.members.length := by rwa [UniformBlockSpec.memberNames, List.length_map] at hm'
          obtain ⟨_, instM, _, _, hhol, -⟩ := hholes0_ok m' hm'_m; exact ⟨instM, hhol⟩)
        (fun m' hm' => by
          simp only [Nat.sub_self, Nat.zero_add, rootTargets, certRootHoleTargets,
            List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hm', Option.map_some, Option.getD_some]; rfl)
        (fun k' r d hrd => by
          have hr_nP : r < B.obs.np := by rw [← C.hnp_eq, ← C.cert.fvsP_len]; exact (List.getElem?_eq_some_iff.mp hrd).1
          obtain ⟨ty, hty, -⟩ := hfvsP_fvar r hr_nP
          have hd_eq : d = .fvar r ty := Option.some.inj (hrd.symm.trans hty)
          rw [hd_eq, certSubstHoles]
          simp only [show r < spec.nP from hr_nP, ↓reduceIte, Nat.add_zero, List.getD_eq_getElem?_getD,
            certBvarsDesc_getElem? spec.nP spec.nP r hr_nP, Option.getD_some,
            Expr.liftLooseBVars, Nat.zero_le, ↓reduceIte]
          congr 1; dsimp only [spec]; omega)
        0 s
      rw [C.cert.fvsP_len, C.hnp_eq] at hcancel
      rw [hcancel]
      have hrep_eq : ExprEqPW (uReplaceFVars (uNestKeyMap C.cert.fvsP C.cert.holes0) s) s :=
        uReplaceFVars_uNestKeyMap_of_fvarsBelow_nP
          (fun q hq => by
            have hq' : q < B.obs.np := by rw [← C.hnp_eq, ← C.cert.fvsP_len]; exact hq
            obtain ⟨ty, hty, -⟩ := hfvsP_fvar q hq'; exact ⟨ty, hty⟩)
          (by rw [C.cert.fvsP_len]; exact hs_fb)
      have h1 : ExprEqPW (certSubstHoles spec.nP spec.posCtx.hi rootTargets 0 0
          (uReplaceFVars (uNestKeyMap C.cert.fvsP C.cert.holes0) s))
          (certSubstHoles spec.nP spec.posCtx.hi rootTargets 0 0 s) :=
        certSubstHoles_exprEqPW_mrg 0 0 hrep_eq
      have h2 : certSubstHoles spec.nP spec.posCtx.hi rootTargets 0 0 s = s.abstractRange 0 spec.nP 0 :=
        certSubstHoles_of_fvarsBelow_nP 0 (by simpa only [spec, ← C.hnp_eq] using hs_fb)
      have h3 : ExprEqPW (s.abstractRange 0 spec.nP 0) ((Typing.substBVarsPh spec.nP 0 sF).abstractRange 0 spec.nP 0) :=
        exprEqPW_abstractRange_mrg 0 spec.nP 0 (by simpa only [spec, ← C.hnp_eq] using hs_eq)
      have h4 : (Typing.substBVarsPh spec.nP 0 sF).abstractRange 0 spec.nP 0 = sF :=
        abstractRange_substBVarsPh_mrg spec.nP 0 hsF_fv (by simpa [C.hnp_eq] using hsF_lb)
      exact h1.trans (h2 ▸ h4 ▸ h3)
    have haidx_lt_grp : aidx < grpNames.length := by
      have : grpNames = capsC0.all := hcaps0_all.symm; rw [this]; exact haidx_lt_all
    have haidx_lt_ak : aidx < ak := by simpa [grpNames] using haidx_lt_grp
    have hgrp_aidx : grpNames.getD aidx default = ci.ind := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem haidx_lt_grp, Option.getD_some]
      simp only [grpNames, List.getElem_map, List.getElem_range, hci_spec.2.1]
      rw [← heF_addr, heF_ip]
    have hnp_all : pArgs_abs.length = T.capsM.nparams := by
      simp only [pArgs_abs, List.length_map, hcaps_np_eq, hcaps0_np]
    have hcv_lps_eq : T.cvM.levelParams = List.range eF.levels.length := by
      rw [T.hcvM_lps, ← T.hek_lvls_len, ← M.heF_at]; simp only [shiftFlatEntry, List.length_map]; rfl
    have haux_res := auxSeed_of_cert ctxL₀ (c := c) (cLoc := aidx) (eF := eF) (ci := ci)
      (indD := T.e.pInfo) (cvC := T.cvM) (capsC := T.capsM)
      (holes0 := C.cert.holes0) (pArgs := pArgs_abs) (grpNames := grpNames)
      (cIdxs := cIdxs) (instTys := instTys)
      (hspec_mems_len.symm ▸ hc_ge) (B.obs.flat_len.symm ▸ hc)
      (List.getElem?_eq_getElem (derLen ▸ hc)) hci_spec.1 (heF_addr ▸ T.hpInfo_Ec)
      (hci_spec.2.1.symm ▸ T.hfindM) (hci_spec.2.1.symm ▸ heF_addr ▸ hnqC') hci_nm
      (by rw [hcaps_all_eq, hcaps0_all]; intro h; have := congrArg List.length h; simp at this; omega)
      (C.cert.holes0_len.trans hspec_mems_len.symm)
      (fun m' hm' => by
        obtain ⟨synM, instM, h1, h2, h3, -⟩ := hholes0_ok m' hm'
        exact ⟨synM, instM, h1, G1.hg_env_params.symm ▸ h2, h3⟩)
      hnp_all hpArgs_ok hpArgs_align hgrp_nd
      (fun x => by rw [hcaps_all_eq, hcaps0_all])
      (by simp [grpNames, hcIdxs_len]) (by simp [grpNames, hinstTys_len])
      haidx_lt_grp hgrp_aidx
      (by rw [hhi_eq, hci_spec.2.2.1]; exact hinf0)
      (fun cL hcL => by
        have hcL_ak : cL < ak := by simpa [grpNames] using hcL
        have hm := hmem_all cL hcL_ak
        dsimp only [ctxL₀, pArgs_abs, grpNames]
        rw [hspec_mnames]
        rw [← hposCtx_eq, ← hcv_lps_eq, hnp_all, ← hci_spec.2.2.1] at hm
        simpa only [C.hnp_eq, C.hbnl_eq, ← hposCtx_eq] using hm)
    -- Extract `instAbs`, `ibsAbs`, `sM` from `hmem_all aidx haidx_lt_ak`
    have hinstAbs_ex : ∃ instAbs ibsAbs sM,
        uInstPisWith pArgs_abs (T.cvM.type.instantiateLevelParams T.cvM.levelParams ci.lvls) = some instAbs ∧
        instAbs.stripPis ci.nIdx = some (ibsAbs, .sort sM) ∧
        ∀ φ : LevelParam → Nat, Level.eval φ sM = Level.eval φ spec.resSort := by
      match hmem_all aidx haidx_lt_ak with
      | .mk (cvCm := cvCm) (capsCm := capsCm) (ibs := ibsAbs) (sM := sM) hf_cm hlps_cm hinst_cm hstrip_cm hsM_cm _ _ _ =>
        have hfind_aidx : env.find? (grpNames.getD aidx default) = some (.indInfo T.cvM T.capsM) := by
          rw [hgrp_aidx, hci_spec.2.1]; exact T.hfindM
        obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj (Option.some.inj (hf_cm.symm.trans hfind_aidx))
        have hcIdx_eq : cIdxs.getD aidx 0 = ci.nIdx := by
          have hind_eq := ctxL₀.henv_ind_eq c (B.obs.flat_len.symm ▸ hc) eF ci T.e.pInfo T.cvM T.capsM
            (List.getElem?_eq_getElem (derLen ▸ hc)) hci_spec.1 (heF_addr ▸ T.hpInfo_Ec) (hci_spec.2.1.symm ▸ T.hfindM)
          rw [hci_spec.2.2.2.2.1]
          exact hind_eq.2 eF.levels pArgs_abs (instTys.getD aidx default) (cIdxs.getD aidx 0) ibsAbs sM
            (hlps_cm ▸ hinst_cm) hstrip_cm hnp_all
        exact ⟨instTys.getD aidx default, ibsAbs, sM,
          by rw [hci_spec.2.2.1]; simpa only [← hlps_cm] using hinst_cm,
          hcIdx_eq ▸ hstrip_cm, hsM_cm⟩
    refine ⟨pArgs_abs, grpNames, cIdxs, instTys,
      mkGrpClsRel ctxL₀ spec.posCtx.hi rootTargets grpNames ci.lvls pArgs_abs, aidx,
      by rw [hcaps_all_eq, hcaps0_all]; intro h; have := congrArg List.length h; simp at this; omega,
      hci_nm, hci_spec.2.1.symm ▸ heF_addr ▸ hnqC',
      by rw [hci_spec.2.2.1, hlvl_len], hnp_all, hpArgs_ok, haux_res.1.1, haux_res.1.2.1,
      hgrp_nd, (fun x => by rw [hcaps_all_eq, hcaps0_all]),
      by simp [grpNames, hcIdxs_len], by simp [grpNames, hinstTys_len],
      haidx_lt_grp, hgrp_aidx, haux_res.1.2.2.1, haux_res.1.2.2.2.1, haux_res.1.2.2.2.2,
      hinstAbs_ex, fun j ru hru => ?_⟩
    obtain ⟨xs_e, hxs_e, hxs_len, hall_j⟩ := G1.hctors_env_at c rc hrc
    obtain ⟨x_e, hx_e, hcv_e, hnF_e, hkinds_e, -⟩ := hall_j j ru hru
    set R := T.hrule_typed j ru hru
    set D := hclsD c rc hrc j ru hru
    have hj_ru : j < rc.rules.size := (Array.getElem?_eq_some_iff.mp hru).1
    have hj_caps : j < T.capsM.ctors.length := by rw [M.hcaps_ctors_len, ← T.e.rules_len]; exact hj_ru
    have hj_u64 : j < UInt64.size := by
      have hsum := G1.hg_recon_ctors_sum
      have hle : (G1.g_recon.ctors[c]'(G1.hLvEq.ctors_len ▸ G1.hg_env_ctors_len ▸ hc)).length ≤
          (G1.g_recon.ctors.map List.length).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem _))
      have hlen_c : (G1.g_recon.ctors[c]'(G1.hLvEq.ctors_len ▸ G1.hg_env_ctors_len ▸ hc)).length = rc.rules.size :=
        (G1.hLvEq.ctors_eq c _ xs_e (List.getElem?_eq_getElem _) hxs_e).1.trans hxs_len
      have := B.obs.tot_lt; change j < 2 ^ 64; omega
    have hcty_shift : RKeysAt V (Held B.obs.R') R.cty :=
      hV_shift_closed.ctorTy T.e.pInfo.blk T.e.pInfo.idx j R.cty R.cnp T.e.pblk_held R.hctor_Ec
    have hcty_keys : ∀ k, KeyIn k R.cty → k ∉ spec.memberNames → ∀ a, V.addr k = some a → C.cert.before_set a :=
      fun k hk hnm a ha =>
        C.cert.before_aux_ctors Ec (fun _ _ h => h) (fun _ _ h => h) eF
          (List.getElem_mem (derLen ▸ hc)) heF_aux T.e.pInfo (heF_addr ▸ T.hpInfo_Ec) j R.cty R.cnp hj_u64
          R.hctor_Ec k hk (hspec_mnames ▸ hnm) a ha
    exact haux_res.2 j xs_e x_e R.cty D.after D.pfRet D.pfDoms D.pfNorm D.ri D.rm R.cnp
      hxs_e hx_e hj_caps R.hctor_Ec R.hcnp_eq R.hcty_fv R.hcty_lb (C.hctor_lpd c rc hrc j ru hru).2
      (by have : (shiftFlatEntry B.obs.off eF).levels.length = T.e.ek.levels.length := congrArg (fun x => x.levels.length) M.heF_at
          simpa [shiftFlatEntry] using this.trans T.hek_lvls_len)
      hcty_shift hcty_keys (hcv_e ▸ exprLvEq_to_exprEqPW R.hcvC_lvEq)
      (hcv_e ▸ (C.hctor_lpd c rc hrc j ru hru).1)
      (by dsimp only [ctxL₀, spec]; rw [R.hcnp_eq, ← R.hnPc_eq]
          have h1 : eF.aux = T.e.ek.aux := by simpa [shiftFlatEntry] using congrArg FlatEntry.aux M.heF_at
          have h2 : eF.params.map (shiftExpr B.obs.off) = T.e.ek.params := by
            simpa [shiftFlatEntry] using congrArg FlatEntry.params M.heF_at
          have h3 : eF.levels.map (shiftLevel B.obs.off) = T.e.ek.levels := by
            simpa [shiftFlatEntry] using congrArg FlatEntry.levels M.heF_at
          rw [h1, h2, h3]; exact D.hpeel_m)
      D.hfc
      (fun d hd => by obtain ⟨i, hi⟩ := List.getElem?_of_mem hd; exact (D.hpfDoms_ok i d hi).2.2.1)
      (fun nd hnd => by obtain ⟨i, hi⟩ := List.getElem?_of_mem hnd; exact (D.hpfNorm_ok i nd hi).2.2.1)
      (hnF_e.trans D.hpfd_len_nF.symm) hkinds_e
  -- Stage 2E: Pass 2 `build_classGens` with `effNormFn2` (Arm 1 -> `pfDoms`, Arm 2 & aux -> `pfNorm`)
  classical
  let rootDomNfs : ∀ (c : Nat) (hc : c < B.msB.size) (rc : Ixon.Recursor) (hrc : rs[c]? = some (.recr rc))
      (j : Nat) (ru : Ixon.RecursorRule) (hru : rc.rules[j]? = some ru), List KExpr :=
    fun c hc rc hrc j ru hru => Classical.choose (hroot_cert_all c hc rc hrc j ru hru)
  have hroot_domNfs_ok : ∀ (c : Nat) (hc : c < B.msB.size) (rc : Ixon.Recursor) (hrc : rs[c]? = some (.recr rc))
      (j : Nat) (ru : Ixon.RecursorRule) (hru : rc.rules[j]? = some ru)
      (xs1e : List (ClassCtor .anon)) (x1e : ClassCtor .anon),
      G1.g_env.ctors[c]? = some xs1e → xs1e[j]? = some x1e →
      let D := hclsD c rc hrc j ru hru
      let domNfs' := rootDomNfs c hc rc hrc j ru hru
      (∀ i < x1e.nF,
        (isRecField V B.obs.flat i (D.pfNorm.getD i default) = none ∧
          ExprEqPW (shiftExpr B.obs.off (certSubstHoles B.obs.np spec.posCtx.hi rootTargets i 0 (domNfs'.getD i default)))
            (D.pfDoms.getD i default)) ∨
        ExprEqPW (shiftExpr B.obs.off (certSubstHoles B.obs.np spec.posCtx.hi rootTargets i 0 (domNfs'.getD i default)))
          (D.pfNorm.getD i default)) ∧
      (∀ (dfvs ws : List KExpr), dfvs.length = x1e.nF →
        (∀ i < x1e.nF, ∃ e0,
          ExprEqPW (shiftExpr B.obs.off (certSubstHoles B.obs.np spec.posCtx.hi rootTargets i 0 (domNfs'.getD i default)))
            (shiftExpr B.obs.off e0) ∧
          ExprEqPW (substBVars (G1.g_env.params ++ dfvs.take i) 0 e0) (ws.getD i default)) →
        RecRootCtorWalkJ rulesJW env spec G1.g_env memberSynTys c x1e dfvs ws) := by
    intro c hc rc hrc j ru hru xs1e x1e hxs1e hx1e
    have hx1e_eq : Classical.choose ((Classical.choose_spec (G1.hctors_env_at c rc hrc)).2.2 j ru hru) = x1e := by
      have hxs_eq : Classical.choose (G1.hctors_env_at c rc hrc) = xs1e :=
        Option.some.inj ((Classical.choose_spec (G1.hctors_env_at c rc hrc)).1.symm.trans hxs1e)
      have h1 := (Classical.choose_spec ((Classical.choose_spec (G1.hctors_env_at c rc hrc)).2.2 j ru hru)).1
      exact Option.some.inj (((congrArg (·[j]?) hxs_eq).symm.trans h1).symm.trans hx1e)
    obtain ⟨_, hArm12, _, _, _, _, hwalk_G1⟩ := Classical.choose_spec (Classical.choose_spec (hroot_cert_all c hc rc hrc j ru hru))
    have hlen_x : (Classical.choose ((Classical.choose_spec (G1.hctors_env_at c rc hrc)).2.2 j ru hru)).nF = x1e.nF :=
      congrArg ClassCtor.nF hx1e_eq
    exact ⟨fun i hi => hArm12 i (hlen_x.symm ▸ hi),
      fun dfvs ws hdl hws => hx1e_eq ▸ hwalk_G1 dfvs ws (hdl.trans hlen_x.symm)
        (fun i hi => hws i (hlen_x ▸ hi))⟩
  let effNormFn2 : ∀ (c : Nat) (rc : Ixon.Recursor) (hrc : rs[c]? = some (.recr rc))
      (j : Nat) (ru : Ixon.RecursorRule) (hru : rc.rules[j]? = some ru), List KExpr :=
    fun c rc hrc j ru hru =>
      let D := hclsD c rc hrc j ru hru
      if hc_lt : c < B.msB.size then
        let domNfs' := rootDomNfs c hc_lt rc hrc j ru hru
        List.ofFn fun i : Fin D.pfNorm.length =>
          if isRecField V B.obs.flat i.1 (D.pfNorm[i.1]'i.2) = none ∧
             ExprEqPW (shiftExpr B.obs.off (certSubstHoles B.obs.np spec.posCtx.hi rootTargets i.1 0 (domNfs'.getD i.1 default)))
               (D.pfDoms.getD i.1 default)
          then D.pfDoms.getD i.1 default
          else D.pfNorm[i.1]'i.2
      else D.pfNorm
  let G2 := Classical.choice (build_classGens B C htwf hC hfr hmeta hclsD effNormFn2
    (fun c rc hrc j ru hru => by
      set D := hclsD c rc hrc j ru hru
      by_cases hc_lt : c < B.msB.size
      · dsimp only [effNormFn2]; simp only [hc_lt, ↓reduceDIte]
        refine ⟨by simp only [List.length_ofFn]; rfl, fun i nd ed hnd hed => ?_⟩
        have hi : i < (hclsD c rc hrc j ru hru).pfNorm.length := (List.getElem?_eq_some_iff.mp hnd).1
        have hnd_eq : (hclsD c rc hrc j ru hru).pfNorm[i]'hi = nd := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hnd)
        have hi_d : i < D.pfDoms.length := by rw [D.hpfd_len_nF, ← D.hpfNorm_len]; exact hi
        rw [List.getElem?_ofFn] at hed
        simp only [hi, ↓reduceDIte, Option.some.injEq] at hed
        split at hed
        · rename_i hcond
          subst ed
          have hd_at : D.pfDoms[i]? = some (D.pfDoms.getD i default) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_d]; rfl
          have hok := D.hpfDoms_ok i _ hd_at
          exact ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2, fun hbad => by
            rw [hnd_eq] at hcond; rw [hcond.1] at hbad; cases hbad⟩
        · subst ed
          have hok := D.hpfNorm_ok i nd hnd
          rw [hnd_eq]
          exact ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2, fun _ => rfl⟩
      · dsimp only [effNormFn2]; simp only [hc_lt, ↓reduceDIte]
        refine ⟨rfl, fun i nd ed h1 h2 => ?_⟩
        have heq : ed = nd := Option.some.inj (h2.symm.trans h1); subst ed
        have hok := D.hpfNorm_ok i nd h1
        exact ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2, fun _ => rfl⟩))
  -- Structural equality between `G1.g_env` and `G2.g_env` on `cls`, `params`, and aux `ctors`
  have hG12_cls : G1.g_env.cls = G2.g_env.cls := by
    refine List.ext_getElem (G1.hg_env_cls_len.trans G2.hg_env_cls_len.symm) fun c h1 h2 => ?_
    have hc : c < rs.size := G1.hg_env_cls_len ▸ h1
    obtain ⟨rc, hrc⟩ := hrc_of_lt c hc
    obtain ⟨ci1, hci1, h1_ind, h1_lvls, h1_nPc, h1_nIdx, h1_mem, h1_ds, h1_clen, h1_cat, _⟩ := G1.hcls_env_at c rc hrc
    obtain ⟨ci2, hci2, h2_ind, h2_lvls, h2_nPc, h2_nIdx, h2_mem, h2_ds, h2_clen, h2_cat, _⟩ := G2.hcls_env_at c rc hrc
    have he1 : G1.g_env.cls[c]'h1 = ci1 := Option.some.inj ((List.getElem?_eq_getElem h1).symm.trans hci1)
    have he2 : G2.g_env.cls[c]'h2 = ci2 := Option.some.inj ((List.getElem?_eq_getElem h2).symm.trans hci2)
    rw [he1, he2]
    have hct_eq : ci1.ctors = ci2.ctors := List.ext_getElem (h1_clen.trans h2_clen.symm) fun j hj1 hj2 => by
      have hj : j < rc.rules.size := h1_clen ▸ hj1
      have hru : rc.rules[j]? = some (rc.rules[j]'hj) := Array.getElem?_eq_getElem hj
      exact Option.some.inj (((List.getElem?_eq_getElem hj1).symm.trans (h1_cat j _ hru)).trans
        ((h2_cat j _ hru).symm.trans (List.getElem?_eq_getElem hj2)))
    obtain ⟨h1_pfvs, h1_nfs⟩ := G1.hcls_env_pfvs_nfs ci1 (List.mem_of_getElem? hci1)
    obtain ⟨h2_pfvs, h2_nfs⟩ := G2.hcls_env_pfvs_nfs ci2 (List.mem_of_getElem? hci2)
    cases ci1; cases ci2
    simp only [TargetMajor.mk.injEq]
    exact ⟨h1_ind.trans h2_ind.symm, h1_lvls.trans h2_lvls.symm, h1_ds.trans h2_ds.symm,
      h1_nPc.trans h2_nPc.symm, h1_nIdx.trans h2_nIdx.symm, hct_eq,
      h1_mem.trans h2_mem.symm, h1_pfvs.trans h2_pfvs.symm, h1_nfs.trans h2_nfs.symm⟩
  have hG12_params : G1.g_env.params = G2.g_env.params := G1.hg_env_params.trans G2.hg_env_params.symm
  have hG12_aux_ctors : ∀ (c_cls : Nat) (ci' : TargetMajor .anon), G1.g_env.cls[c_cls]? = some ci' → ci'.member = none →
      G1.g_env.ctors[c_cls]? = G2.g_env.ctors[c_cls]? := by
    intro c_cls ci' hci' hmem_none
    have hc : c_cls < rs.size := by rw [← G1.hg_env_cls_len]; exact (List.getElem?_eq_some_iff.mp hci').1
    obtain ⟨rc, hrc⟩ := hrc_of_lt c_cls hc
    obtain ⟨ci1, hci1, _, _, _, _, hmem1, _⟩ := G1.hcls_env_at c_cls rc hrc
    have hci_eq : ci' = ci1 := Option.some.inj (hci'.symm.trans hci1); subst ci'
    have hc_ge : ¬ (c_cls < B.msB.size) := by
      intro hbad; rw [ite_eq_left hbad] at hmem1; rw [hmem1] at hmem_none; cases hmem_none
    obtain ⟨xs1, hxs1, hl1, hall1⟩ := G1.hctors_env_at c_cls rc hrc
    obtain ⟨xs2, hxs2, hl2, hall2⟩ := G2.hctors_env_at c_cls rc hrc
    rw [hxs1, hxs2]; congr 1
    refine List.ext_getElem (hl1.trans hl2.symm) fun j hj1 hj2 => ?_
    have hj : j < rc.rules.size := hl1 ▸ hj1
    have hru : rc.rules[j]? = some (rc.rules[j]'hj) := Array.getElem?_eq_getElem hj
    obtain ⟨x1, hx1, hcv1, hnF1, hk1, hinst1, htyN1⟩ := hall1 j _ hru
    obtain ⟨x2, hx2, hcv2, hnF2, hk2, hinst2, htyN2⟩ := hall2 j _ hru
    have he1 : xs1[j]'hj1 = x1 := Option.some.inj ((List.getElem?_eq_getElem hj1).symm.trans hx1)
    have he2 : xs2[j]'hj2 = x2 := Option.some.inj ((List.getElem?_eq_getElem hj2).symm.trans hx2)
    rw [he1, he2]
    have htyD_eq : x1.tyD = x2.tyD := Option.some.inj (hinst1.symm.trans hinst2)
    have htyN_eq : x1.tyN = x2.tyN := by
      rw [htyN1, htyN2, G1.hg_env_elim, G2.hg_env_elim]; simp [effNormFn2, hc_ge]
    cases x1; cases x2; simp only [ClassCtor.mk.injEq]
    exact ⟨hcv1.trans hcv2.symm, hnF1.trans hnF2.symm, hk1.trans hk2.symm, htyD_eq, htyN_eq⟩
  have hmem_ind_G1 : ∀ (c_cls : Nat) (ci' : TargetMajor .anon), G1.g_env.cls[c_cls]? = some ci' → ci'.member.isSome = true →
      spec.memberNames.contains ci'.ind = true := by
    intro c_cls ci' hci' hms
    have hc : c_cls < rs.size := by rw [← G1.hg_env_cls_len]; exact (List.getElem?_eq_some_iff.mp hci').1
    obtain ⟨rc, hrc⟩ := hrc_of_lt c_cls hc
    obtain ⟨ci1, hci1, hind1, _, _, _, hmem1, _⟩ := G1.hcls_env_at c_cls rc hrc
    have hci_eq : ci' = ci1 := Option.some.inj (hci'.symm.trans hci1); subst ci'
    by_cases hlt : c_cls < B.msB.size
    · have hrm := hroot_meta c_cls hlt rc hrc
      rw [hind1, hrm.1, hspec_mnames]
      exact List.elem_eq_true_of_mem (List.mem_map.mpr ⟨c_cls, List.mem_range.mpr hlt, rfl⟩)
    · simp only [hlt, ↓reduceIte] at hmem1; rw [hmem1] at hms; cases hms
  -- Stage 2F: Assemble `w : UniformRecsWitness .anon` and prove `UniformRecsProof`
  let w : UniformRecsWitness .anon := {
    g := G2.g_env, memberSynTys := memberSynTys, cvGs := [], cvRis := spec.recs.map (·.cv),
    genRhss := [], elimLp := if B.obs.off = 1 then some B.obs.bnl else none }
  have hrecs_nodup : (spec.recs.map (·.cv.name)).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi : i.1 < rs.size := by simpa [hspec_recs_len] using i.2
    have hj : j.1 < rs.size := by simpa [hspec_recs_len] using j.2
    obtain ⟨rc_i, hrc_i⟩ := hrc_of_lt i.1 hi
    obtain ⟨rc_j, hrc_j⟩ := hrc_of_lt j.1 hj
    obtain ⟨r_i, hr_i, hcv_i, -⟩ := hrec_spec_at i.1 rc_i hrc_i
    obtain ⟨r_j, hr_j, hcv_j, -⟩ := hrec_spec_at j.1 rc_j hrc_j
    have hgi : (spec.recs.map (·.cv.name))[i.1]'i.2 = Core.keyOf t (IxVM.V05.memberAddr rb i.1 (.recr rc_i)) := by
      have h1 : spec.recs[i.1]'(hspec_recs_len.symm ▸ hi) = r_i := Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hr_i)
      simp only [List.getElem_map, h1, hcv_i]
    have hgj : (spec.recs.map (·.cv.name))[j.1]'j.2 = Core.keyOf t (IxVM.V05.memberAddr rb j.1 (.recr rc_j)) := by
      have h1 : spec.recs[j.1]'(hspec_recs_len.symm ▸ hj) = r_j := Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hr_j)
      simp only [List.getElem_map, h1, hcv_j]
    dsimp only at hij
    rw [hgi, hgj] at hij
    have haddr := Core.keyOf_inj htwf hij
    have hrs_u64 : rs.size < UInt64.size := by have := B.obs.rs_lt; change rs.size < 2 ^ 64; omega
    have heq_ij : i.1 = j.1 := rprjAddr_inj_of_famRec hfr hrs_u64 hi hj
      (by simpa [LoadedReads.memberAddr_recr] using haddr)
    exact Fin.ext heq_ij
  have hrecs_fresh : ∀ r ∈ spec.recs, env.find? r.cv.name = none := by
    intro r hr
    obtain ⟨c, hc_lt, rfl⟩ := List.mem_iff_getElem.mp hr
    have hc : c < rs.size := hspec_recs_len ▸ hc_lt
    obtain ⟨rc, hrc⟩ := hrc_of_lt c hc
    obtain ⟨r', hr', hcv', -⟩ := hrec_spec_at c rc hrc
    have heq : spec.recs[c]'hc_lt = r' := Option.some.inj ((List.getElem?_eq_getElem hc_lt).symm.trans hr')
    rw [heq, hcv']
    exact hfresh (IxVM.V05.memberAddr rb c (.recr rc)) (Or.inr ⟨rs, c, .recr rc, hfr.muts, hrc, Or.inl rfl⟩)
  have hctors_nodup : ∀ c < G2.g_env.cls.length, ((G2.g_env.ctors.getD c []).map (·.cv.name)).Nodup := by
    intro c hc_cls
    have hc : c < rs.size := G2.hg_env_cls_len ▸ hc_cls
    obtain ⟨rc, hrc⟩ := hrc_of_lt c hc
    set T := B.entries c rc hrc
    obtain ⟨xs, hxs, hxs_len, hall_j⟩ := G2.hctors_env_at c rc hrc
    rw [List.getD_eq_getElem?_getD, hxs, Option.getD_some, List.nodup_iff_injective_getElem]
    intro i j hij
    have hi : i.1 < rc.rules.size := by simpa [hxs_len] using i.2
    have hj : j.1 < rc.rules.size := by simpa [hxs_len] using j.2
    have hru_i : rc.rules[i.1]? = some (rc.rules[i.1]'hi) := Array.getElem?_eq_getElem hi
    have hru_j : rc.rules[j.1]? = some (rc.rules[j.1]'hj) := Array.getElem?_eq_getElem hj
    obtain ⟨x_i, hx_i, hcv_i, -⟩ := hall_j i.1 _ hru_i
    obtain ⟨x_j, hx_j, hcv_j, -⟩ := hall_j j.1 _ hru_j
    have hgi : (xs.map (·.cv.name))[i.1]'i.2 = Core.keyOf t (Core.cprjAddr T.e.pInfo.blk T.e.pInfo.idx i.1) := by
      have h1 : xs[i.1]'(hxs_len.symm ▸ hi) = x_i := Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hx_i)
      simp only [List.getElem_map, h1, hcv_i]
      exact Core.WhnfAux.name_of_find (T.hrule_typed i.1 _ hru_i).hfindC
    have hgj : (xs.map (·.cv.name))[j.1]'j.2 = Core.keyOf t (Core.cprjAddr T.e.pInfo.blk T.e.pInfo.idx j.1) := by
      have h1 : xs[j.1]'(hxs_len.symm ▸ hj) = x_j := Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hx_j)
      simp only [List.getElem_map, h1, hcv_j]
      exact Core.WhnfAux.name_of_find (T.hrule_typed j.1 _ hru_j).hfindC
    dsimp only at hij
    rw [hgi, hgj] at hij
    have haddr := Core.keyOf_inj htwf hij
    have hcb_R' : recordOf B.obs.R' T.e.pInfo.blk = some T.cbM :=
      Typing.held_of_agree B.obs.R'_agree T.e.pblk_held T.hcbM₀
    have hc_i := (B.obs.R'_usedClosed.2 _ _ _ hcb_R' T.hcbM_muts T.e.pInfo.idx (.indc T.indM) T.hmsM_at).2
      T.indM rfl i.1 (Array.getElem?_eq_some_iff.mp (T.hrule_typed i.1 _ hru_i).hct).1
    have hc_j := (B.obs.R'_usedClosed.2 _ _ _ hcb_R' T.hcbM_muts T.e.pInfo.idx (.indc T.indM) T.hmsM_at).2
      T.indM rfl j.1 (Array.getElem?_eq_some_iff.mp (T.hrule_typed j.1 _ hru_j).hct).1
    rw [LoadedReads.ctorAddr_eq_cprjAddr] at hc_i hc_j
    have hc_i' : recordOf B.obs.R' (Core.cprjAddr T.e.pInfo.blk T.e.pInfo.idx j.1) =
        some (constructorProjection T.e.pInfo.blk T.e.pInfo.idx i.1) := by
      rw [← haddr]; exact hc_i
    have hcm_eq := Option.some.inj (hc_i'.symm.trans hc_j)
    have hcidx_eq := congrArg (fun c : Ixon.Constant => match c.info with | .cPrj cp => cp.cidx.toNat | _ => 0) hcm_eq
    have hi_u64 : i.1 < UInt64.size := by
      have := B.obs.tot_lt
      have hle : rc.rules.size ≤ B.obs.tot := by
        have h1 : (G2.g_env.ctors[c]'(G2.hg_env_ctors_len ▸ hc)).length ≤ (G2.g_env.ctors.map List.length).sum :=
          List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem _))
        have h2 : G2.g_env.ctors[c]'(G2.hg_env_ctors_len ▸ hc) = xs := Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hxs)
        rw [h2, hxs_len, G2.hg_env_ctors_sum] at h1; exact h1
      change i.1 < 2 ^ 64; omega
    have hj_u64 : j.1 < UInt64.size := by
      have := B.obs.tot_lt
      have hle : rc.rules.size ≤ B.obs.tot := by
        have h1 : (G2.g_env.ctors[c]'(G2.hg_env_ctors_len ▸ hc)).length ≤ (G2.g_env.ctors.map List.length).sum :=
          List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem _))
        have h2 : G2.g_env.ctors[c]'(G2.hg_env_ctors_len ▸ hc) = xs := Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hxs)
        rw [h2, hxs_len, G2.hg_env_ctors_sum] at h1; exact h1
      change j.1 < 2 ^ 64; omega
    have hi_tn : i.1.toUInt64.toNat = i.1 := UInt64.toNat_ofNat_of_lt hi_u64
    have hj_tn : j.1.toUInt64.toNat = j.1 := UInt64.toNat_ofNat_of_lt hj_u64
    simp only [constructorProjection] at hcidx_eq
    rw [hi_tn, hj_tn] at hcidx_eq
    exact Fin.ext hcidx_eq
  -- `UniformRecsProof.aux_classes`
  have haux_classes : ∀ c, spec.members.length ≤ c → c < w.g.cls.length →
      ∃ ci cvC capsC instTy ibs sC,
        w.g.cls[c]? = some ci ∧ ci.member = none ∧ ci.ind ≠ Ix.Kernel.quotName ∧
        spec.memberNames.contains ci.ind = false ∧ env.find? ci.ind = some (.indInfo cvC capsC) ∧
        ci.lvls.length = cvC.levelParams.length ∧ ci.nPc = capsC.nparams ∧ ci.ds.length = ci.nPc ∧
        (∀ d ∈ ci.ds, d.looseBVarsBounded 0 = true ∧ Expr.WScoped spec.nP d ∧
          FvarLeavesMatch w.g.params d ∧ d.constsResolve env = true) ∧
        w.g.formerTys[c]? = some (cvC.type.instantiateLevelParams cvC.levelParams ci.lvls) ∧
        uInstPisWith ci.ds (cvC.type.instantiateLevelParams cvC.levelParams ci.lvls) = some instTy ∧
        instTy.stripPis ci.nIdx = some (ibs, .sort sC) ∧
        (∀ φ : LevelParam → Nat, Level.eval φ sC = Level.eval φ spec.resSort) ∧
        ci.ctors.length = capsC.ctors.length ∧
        (∀ j < ci.ctors.length, ∃ cA cn,
          capsC.ctors[j]? = some cn ∧ ci.ctors[j]? = some cA ∧
          cA.1.name = cn ∧ env.find? cn = some (.ctorInfo cA.1 ci.nPc cA.2)) ∧
        (∀ I' ∈ capsC.all, ∃ c', spec.members.length ≤ c' ∧ c' < w.g.cls.length ∧ ∃ ci',
          w.g.cls[c']? = some ci' ∧ ci'.ind = I' ∧
          ci'.lvls.length = ci.lvls.length ∧
          (∀ φ, ci'.lvls.map (Level.eval φ) = ci.lvls.map (Level.eval φ)) ∧
          ci'.ds.length = ci.ds.length ∧
          ∀ p < ci.ds.length, ∃ d d',
            ci.ds[p]? = some d ∧ ci'.ds[p]? = some d' ∧
            (ExprEqPW d' d ∨ Ix.Kernel.exprEqGeran d' d = true ∨ rulesJW.defeq env spec.nP d' d)) := by
    intro c hc_ge hc_lt
    have hc : c < rs.size := G2.hg_env_cls_len ▸ hc_lt
    have hc_ge_msB : B.msB.size ≤ c := hspec_mems_len ▸ hc_ge
    obtain ⟨rc, hrc⟩ := hrc_of_lt c hc
    set T := B.entries c rc hrc
    set M := hmeta c rc hrc
    set eF := C.cert.derivedF[c]'(derLen ▸ hc)
    obtain ⟨ci, hci, hci_ind, hci_lvls, hci_nPc, hci_nIdx, hci_mem, hci_ds, hci_clen, hci_cat, hft_c⟩ := G2.hcls_env_at c rc hrc
    have hci1_eq : Classical.choose (G1.hcls_env_at c rc hrc) = ci := by
      have h1 := (Classical.choose_spec (G1.hcls_env_at c rc hrc)).1
      exact Option.some.inj (((congrArg (·[c]?) hG12_cls).symm.trans h1).symm.trans hci)
    obtain ⟨pArgs, grpNames, cIdxs, instTys, grpClsRel, cLoc, _, hci_nm, hci_nq, hci_llen,
      hpArgs_len, _, hds_len, hds_back, _, _, _, _, _, _, _, _, _, ⟨instAbs, ibsAbs, sM, huAbs, hstAbs, hsM⟩, _⟩ :=
      haux_cert_all c hc_ge_msB rc hrc
    rw [hci1_eq] at hci_nm hci_nq hci_llen hds_len hds_back huAbs hstAbs
    have heF_aux : eF.aux = true := by
      cases hax : eF.aux with
      | true => rfl
      | false =>
        have := (B.obs.flat_aux_iff c T.e.ek T.e.ek_at).mp (by rw [← M.heF_at]; exact hax)
        have := B.obs.os_len; omega
    -- `ci.ds` scoping, `WScoped`, `FvarLeavesMatch`, `constsResolve`
    have hds_props : ∀ d ∈ ci.ds, d.looseBVarsBounded 0 = true ∧ Expr.WScoped spec.nP d ∧
        FvarLeavesMatch w.g.params d ∧ d.constsResolve env = true := by
      intro d hd
      rw [hci_ds, heF_aux] at hd
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hd
      obtain ⟨hs_fv, hs_lb, _, hs_sh_cr, _⟩ := (M.heF_params_ok heF_aux).2 s hs
      have hs_cr : s.constsResolve env = true := by
        have hgo : ∀ {e : KExpr}, (shiftExpr B.obs.off e).constsResolve env = e.constsResolve env := by
          intro e; induction e with
          | bvar _ | sort _ | const _ _ | lit _ => rfl
          | fvar _ _ ih => exact ih
          | app _ _ ihf iha => simp [shiftExpr, Expr.constsResolve, ihf, iha]
          | lam _ _ _ iht ihb | forallE _ _ _ iht ihb => simp [shiftExpr, Expr.constsResolve, iht, ihb]
          | letE _ _ _ _ iht ihv ihb => simp [shiftExpr, Expr.constsResolve, iht, ihv, ihb]
          | proj _ _ _ ih => simp [shiftExpr, Expr.constsResolve, ih]
        rwa [hgo] at hs_sh_cr
      refine ⟨Decl.substBVars_looseBVarsBounded (fun v hv => (hfvsP_ws_lpd_cr v hv).2.2.2) 0 s
          (by rw [Nat.zero_add, C.cert.fvsP_len, C.hnp_eq]; exact hs_lb),
        wscoped_substBVars_mrg (fun v hv => (hfvsP_ws_lpd_cr v hv).2.1) 0 hs_fv,
        fvarLeavesMatch_substBVars_mrg (G2.hg_env_params ▸ G2.henv_params_flm) 0 hs_fv,
        cr_substBVars_mrg (fun v hv => (hfvsP_ws_lpd_cr v hv).2.2.1) 0 hs_cr⟩
    -- Transport `uInstPisWith` + `stripPis` from `pArgs` to `ci.ds` via `aux_class_instTy_of_certPosContMem`
    have hback_lbb : ∀ i x, recNfBackMap spec.nP spec.posCtx.hi (rootMemberTargets spec G1.g_env) [] i = some x →
        x.looseBVarsBounded 0 = true := by
      intro i x hx
      unfold recNfBackMap at hx
      split at hx
      · cases hx
      · split at hx
        · have hlt : i - spec.nP < (rootMemberTargets spec G1.g_env).length := (List.getElem?_eq_some_iff.mp hx).1
          have hx_eq : x = (rootMemberTargets spec G1.g_env)[i - spec.nP]'hlt :=
            Option.some.inj (hx.symm.trans (List.getElem?_eq_getElem hlt))
          rw [hx_eq]
          simp only [rootMemberTargets, List.getElem_map]
          have hgo : ∀ (f : KExpr) (args : List KExpr), f.looseBVarsBounded 0 = true →
              (∀ a ∈ args, a.looseBVarsBounded 0 = true) → (Expr.mkAppN f args).looseBVarsBounded 0 = true := by
            intro f args; induction args generalizing f with
            | nil => intro hf _; exact hf
            | cons a rest ih =>
              intro hf ha; exact ih (.app f a) (by simp [Expr.looseBVarsBounded, hf, ha a (List.mem_cons_self ..)])
                (fun b hb => ha b (List.mem_cons_of_mem _ hb))
          exact hgo _ _ rfl (fun a ha => (hfvsP_ws_lpd_cr a (G1.hg_env_params ▸ ha)).2.2.2)
        · cases hx
    have hrel_f2 : List.Forall₂ (fun a d => ExprEqPW (uReplaceFVars (recNfBackMap spec.nP spec.posCtx.hi
        (rootMemberTargets spec G1.g_env) []) a) d) pArgs ci.ds := by
      rw [forall₂_iff_getElem_mrg]
      refine ⟨hds_len, fun p h1 h2 => ?_⟩
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
        Option.getD_some] using hds_back p h2
    have hwfM := hC.store.wf _ (Ix.Kernel.Semantics.Env.find?_mem T.hfindM)
    obtain ⟨instTy, ibs, sC, huConc, hstConc, hsC⟩ := aux_class_instTy_of_certPosContMem hback_lbb
      (by rw [Expr.hasFvar_instantiateLevelParams]; exact hwfM.1) hrel_f2 huAbs hstAbs hsM
    -- Mutual container group closure via `derivedFlatAt_aux_group_closed_on`
    have hgroup : ∀ I' ∈ T.capsM.all, ∃ c', spec.members.length ≤ c' ∧ c' < w.g.cls.length ∧ ∃ ci',
        w.g.cls[c']? = some ci' ∧ ci'.ind = I' ∧
        ci'.lvls.length = ci.lvls.length ∧
        (∀ φ, ci'.lvls.map (Level.eval φ) = ci.lvls.map (Level.eval φ)) ∧
        ci'.ds.length = ci.ds.length ∧
        ∀ p < ci.ds.length, ∃ d d',
          ci.ds[p]? = some d ∧ ci'.ds[p]? = some d' ∧
          (ExprEqPW d' d ∨ Ix.Kernel.exprEqGeran d' d = true ∨ rulesJW.defeq env spec.nP d' d) := by
      intro I' hI'
      cases hres : Ix.Kernel.reservedBasisNames.contains (Core.keyOf t T.e.paddr) with
      | true =>
        have hmem_res := List.mem_of_elem_eq_true hres
        have hrole_b := List.all_eq_true.mp reservedBasisNames_role_mrg _ hmem_res
        obtain ⟨r, hr_ord, hr_eq⟩ : ∃ r ∈ TableInhabit.basisRoleOrder, Core.keyOf t T.e.paddr = .role r := by
          cases hk : Core.keyOf t T.e.paddr with
          | role r => rw [hk] at hrole_b; exact ⟨r, List.mem_of_elem_eq_true hrole_b, rfl⟩
          | id _ | aux _ _ => rw [hk] at hrole_b; cases hrole_b
        have hall_sing : T.capsM.all = [ci.ind] := by
          obtain ⟨ci_b, hf_b, ⟨kind, hmem_k⟩⟩ := StoreInhabit.basisEnv_find hr_ord
          have hname_b : ci_b.name = .role r := Core.WhnfAux.name_of_find hf_b
          have hf_e : env.find? (.role r) = some ci_b := by
            rw [← hname_b]; exact Ix.Cert.AcceptedKeys.find?_name_of_nodup hnd ci_b (hpins kind ci_b hmem_k)
          have hci_eq : ci_b = .indInfo T.cvM T.capsM := Option.some.inj (hf_e.symm.trans (hr_eq ▸ T.hfindM))
          obtain ⟨hmb, _⟩ := basisEnv_find_mem (hci_eq ▸ hf_b)
          have h2 := List.all_eq_true.mp basisEnv_ind_all_sing_mrg (.indInfo T.cvM T.capsM) hmb
          simp only [Bool.or_eq_true, beq_iff_eq] at h2
          rcases h2 with hq | hall
          · exact absurd ((Core.WhnfAux.name_of_find T.hfindM).symm.trans hq) (hci_ind ▸ hci_nq)
          · have hnmM : T.cvM.name = Core.keyOf t T.e.paddr := Core.WhnfAux.name_of_find T.hfindM
            rw [hall, hnmM, ← hci_ind]
        rw [hall_sing, List.mem_singleton] at hI'; subst hI'
        exact ⟨c, hc_ge, hc_lt, ci, hci, rfl, rfl, fun _ => rfl, rfl,
          fun p hp => ⟨ci.ds[p]'hp, ci.ds[p]'hp, List.getElem?_eq_getElem hp, List.getElem?_eq_getElem hp, Or.inl (ExprEqPW.refl _)⟩⟩
      | false =>
        have hcm_at : Ix.Cert.recordAt Ec T.e.paddr = some T.cm := hst.runRecord T.e.paddr T.cm T.hcm₀
        obtain ⟨cb', ms', ak_nb, hcb'_at, hcb'_muts, hak_pos, hak_le, _, hpref, hmems, -⟩ :=
          hC.indBlocks.nonBasisBlocks T.hfindM hres hcm_at T.hcm_info
        have hcb'_eq : cb' = T.cbM := Option.some.inj
          (((Typing.recordOf_eq_recordAt_of_decoded hst.decoded _).trans hcb'_at).symm.trans (T.hblk_eq ▸ T.hcbMEc))
        subst cb'
        have hms'_eq : ms' = T.msM := Ixon.ConstantInfo.muts.inj (hcb'_muts.symm.trans T.hcbM_muts)
        subst ms'
        have hidx_lt : T.ip.idx.toNat < ak_nb :=
          (hpref T.ip.idx.toNat (Array.getElem?_eq_some_iff.mp (T.hidx_eq ▸ T.hmsM_at)).1).mp ⟨T.indM, T.hidx_eq ▸ T.hmsM_at⟩
        obtain ⟨⟨cvA, capsA, hfA, hA_all, -⟩, -⟩ := hmems T.ip.idx.toNat hidx_lt T.indM (T.hidx_eq ▸ T.hmsM_at)
        have hfindM' : env.find? (Core.keyOf t (Core.iprjAddr T.ip.block T.ip.idx.toNat)) = some (.indInfo T.cvM T.capsM) := by
          rw [← T.hblk_eq, ← T.hidx_eq, ← T.hpaddr_canon]; exact T.hfindM
        have hcaps_eq : T.capsM = capsA :=
          (ConstantInfo.indInfo.inj (Option.some.inj (hfindM'.symm.trans hfA))).2
        rw [hcaps_eq, hA_all] at hI'
        simp only [← T.hblk_eq] at hI'
        obtain ⟨m', hm'_r, rfl⟩ := List.mem_map.mp hI'
        have hm'_ak : m' < ak_nb := List.mem_range.mp hm'_r
        obtain ⟨ind_m', hind_m'⟩ := (hpref m' (Nat.lt_of_lt_of_le hm'_ak hak_le)).mpr hm'_ak
        -- Use `derivedFlatAt_aux_group_closed_on` on `B.obs.flat_derived`
        obtain ⟨n_d, hder⟩ := B.obs.flat_derived
        have hV_fl_cl : (FlatView.ofStore t E₀).ClosedOn (Held B.obs.R') :=
          Typing.flatView_ofStore_closedOn_agree ht htwf B.obs.R'_agree B.obs.R'_usedClosed
        have hib_R' : Held B.obs.R' B.ib := B.obs.R'_held_mono B.ib B.hib_held
        have hsh_mem : shiftFlatEntry B.obs.off eF ∈ B.obs.flat := by rw [C.hflat_eq]; exact List.mem_map_of_mem (List.getElem_mem (derLen ▸ hc))
        obtain ⟨blk', ms_a, hSblk', hmb', heF_in, hall_ms⟩ :=
          derivedFlatAt_aux_group_closed_on hV_fl_cl hib_R' hder (shiftFlatEntry B.obs.off eF) hsh_mem heF_aux
        obtain ⟨cb', arr', hcb'_E₀, hcb'_muts, rfl⟩ := Binding.FamilyFlat.membersAt_inv hmb'
        obtain ⟨i', m_i, hm_i, heF_mi⟩ := Binding.FamilyFlat.mem_indcAddrs arr'.toList 0 heF_in
        rw [Array.getElem?_toList] at hm_i; rw [Nat.zero_add] at heF_mi
        have hcb'_R' : recordOf B.obs.R' blk' = some cb' := Typing.held_of_agree B.obs.R'_agree hSblk' hcb'_E₀
        have hm_i_R' : recordOf B.obs.R' (IxVM.V05.memberAddr blk' i' m_i) = some (memberProjection blk' i' m_i) :=
          (B.obs.R'_usedClosed.2 blk' cb' arr' hcb'_R' hcb'_muts i' m_i hm_i).1
        have heF_addr : eF.addr = T.e.paddr := (congrArg FlatEntry.addr M.heF_at).trans T.e.ek_addr
        have hm_i_R'_eF : recordOf B.obs.R' eF.addr = some (memberProjection blk' i' m_i) := by
          dsimp only [shiftFlatEntry] at heF_mi
          rw [heF_mi]; exact hm_i_R'
        have hcm₀_eF : recordOf E₀ eF.addr = some T.cm := by
          rw [heF_addr]; exact T.hcm₀
        have hcm_mi : T.cm = memberProjection blk' i' m_i :=
          (B.obs.R'_agree eF.addr _ _ hm_i_R'_eF hcm₀_eF).symm
        have hblk'_eq : blk' = T.e.pInfo.blk := by
          cases m_i with
          | indc ind_i =>
            have h1 := T.hcm_info; rw [hcm_mi] at h1
            exact (congrArg Ixon.InductiveProj.block (Ixon.ConstantInfo.iPrj.inj h1)).trans T.hblk_eq.symm
          | defn _ | recr _ => have h1 := T.hcm_info; rw [hcm_mi] at h1; simp [memberProjection] at h1
        subst blk'
        have hcb'_eq : cb' = T.cbM := Option.some.inj (hcb'_E₀.symm.trans T.hcbM₀); subst cb'
        have harr'_eq : arr' = T.msM := Ixon.ConstantInfo.muts.inj (hcb'_muts.symm.trans T.hcbM_muts); subst arr'
        have hm'_in_ms : Core.iprjAddr T.e.pInfo.blk m' ∈ Binding.FamilyFlat.indcAddrs T.e.pInfo.blk 0 T.msM.toList := by
          have hgo : ∀ (pos : Nat) (l : List Ixon.MutConst) (k : Nat) (ind_k : Ixon.Inductive),
              l[k]? = some (.indc ind_k) → Core.iprjAddr T.e.pInfo.blk (pos + k) ∈ Binding.FamilyFlat.indcAddrs T.e.pInfo.blk pos l := by
            intro pos l; induction l generalizing pos with
            | nil => intro _ _ h; cases h
            | cons hd tl ih =>
              intro k ind_k hk
              cases hd with
              | indc ind_h =>
                simp only [Binding.FamilyFlat.indcAddrs, List.mem_cons]
                cases k with
                | zero => exact Or.inl (by simp [LoadedReads.memberAddr_indc])
                | succ k' =>
                  right; simpa only [Nat.add_assoc, Nat.add_comm 1 k'] using ih (pos + 1) k' ind_k hk
              | defn _ | recr _ =>
                simp only [Binding.FamilyFlat.indcAddrs]
                cases k with
                | zero => cases hk
                | succ k' => simpa only [Nat.add_assoc, Nat.add_comm 1 k'] using ih (pos + 1) k' ind_k hk
          simpa using hgo 0 T.msM.toList m' ind_m' (by rwa [Array.getElem?_toList])
        have hmem_sh := hall_ms _ hm'_in_ms
        obtain ⟨c', hc'_fl, hc'_eq⟩ := List.getElem_of_mem hmem_sh
        have hc' : c' < rs.size := B.obs.flat_len ▸ hc'_fl
        have hc'_ge : spec.members.length ≤ c' := by
          have hnot_lt : ¬ (c' < B.obs.os.length) := by
            intro hlt
            have h1 := (B.obs.flat_aux_iff c' _ (List.getElem?_eq_getElem hc'_fl)).mpr hlt
            rw [hc'_eq] at h1; cases h1
          rw [hspec_mems_len, ← B.obs.os_len]; omega
        obtain ⟨rc', hrc'⟩ := hrc_of_lt c' hc'
        set T' := B.entries c' rc' hrc'
        set eF' := C.cert.derivedF[c']'(derLen ▸ hc')
        obtain ⟨ci', hci', hci'_ind, hci'_lvls, _, _, _, hci'_ds, -⟩ := G2.hcls_env_at c' rc' hrc'
        have heF'_eq : eF' = ⟨Core.iprjAddr T.e.pInfo.blk m', true, eF.params, eF.levels⟩ := by
          apply shiftFlatEntry_inj B.obs.off
          have h1 := (hmeta c' rc' hrc').heF_at
          have h2 : T'.e.ek = B.obs.flat[c']'hc'_fl := Option.some.inj (T'.e.ek_at.symm.trans (List.getElem?_eq_getElem hc'_fl))
          rw [h1, h2, hc'_eq]; rfl
        have hpaddr' : T'.e.paddr = Core.iprjAddr T.e.pInfo.blk m' := by
          have h1 := congrArg FlatEntry.addr (hmeta c' rc' hrc').heF_at
          dsimp only [eF', eF] at heF'_eq
          rw [heF'_eq, shiftFlatEntry] at h1; exact T'.e.ek_addr.symm.trans h1.symm
        have hds'_eq : ci'.ds = ci.ds := by
          dsimp only [eF', eF] at heF'_eq heF_aux
          rw [hci'_ds, hci_ds, heF'_eq, heF_aux]
        have hlvls'_eq : ci'.lvls = ci.lvls := by
          dsimp only [eF', eF] at heF'_eq
          rw [hci'_lvls, hci_lvls, heF'_eq]
        exact ⟨c', hc'_ge, G2.hg_env_cls_len.symm ▸ hc', ci', hci', hci'_ind.trans (by rw [hpaddr']),
          by rw [hlvls'_eq], fun _ => by rw [hlvls'_eq], by rw [hds'_eq],
          fun p hp => ⟨ci.ds[p]'hp, ci'.ds[p]'(hds'_eq ▸ hp), List.getElem?_eq_getElem hp,
            List.getElem?_eq_getElem (hds'_eq ▸ hp), Or.inl (by simp [hds'_eq, ExprEqPW.refl])⟩⟩
    refine ⟨ci, T.cvM, T.capsM, instTy, ibs, sC, hci,
      by rw [hci_mem]; simp only [show ¬(c < B.msB.size) by omega, ↓reduceIte], hci_nq, hci_nm, hci_ind.symm ▸ T.hfindM, hci_llen,
      hci_nPc.trans M.hcaps_nparams.symm, by rw [hci_ds, heF_aux]; simp only [↓reduceIte, List.length_map]; rw [(M.heF_params_ok heF_aux).1, hci_nPc],
      hds_props, by rw [hft_c, hci_lvls], huConc, hstConc, hsC,
      by rw [hci_clen, T.e.rules_len, ← M.hcaps_ctors_len], fun j hj => ?_, hgroup⟩
    have hj_ru : j < rc.rules.size := hci_clen ▸ hj
    have hru : rc.rules[j]? = some (rc.rules[j]'hj_ru) := Array.getElem?_eq_getElem hj_ru
    have hj_nc : j < T.e.pInfo.nctors := by rw [← T.e.rules_len]; exact hj_ru
    have hj_cap : j < T.capsM.ctors.length := M.hcaps_ctors_len.symm ▸ hj_nc
    set R := T.hrule_typed j _ hru
    have hcn_eq : T.capsM.ctors[j]'hj_cap = Core.keyOf t (Core.cprjAddr T.e.pInfo.blk T.e.pInfo.idx j) := by
      have h1 := M.hcaps_ctors_at j hj_nc
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_cap, Option.getD_some] at h1
    exact ⟨(R.cvC, R.nFj), T.capsM.ctors[j]'hj_cap, List.getElem?_eq_getElem hj_cap, hci_cat j _ hru,
      (Core.WhnfAux.name_of_find R.hfindC).trans hcn_eq.symm,
      by rw [hcn_eq, hci_nPc, ← R.hnPc_eq]; exact R.hfindC⟩
  -- `UniformRecsProof.ctors_ok`
  have hctors_ok : ∀ c < w.g.cls.length, ∃ ci xs,
      w.g.cls[c]? = some ci ∧ w.g.ctors[c]? = some xs ∧ xs.length = ci.ctors.length ∧
      ∀ j < xs.length, ∃ cA x,
        ci.ctors[j]? = some cA ∧ xs[j]? = some x ∧ x.cv = cA.1 ∧ x.nF = cA.2 ∧
        RecCtorCheckedJ rulesJW env spec w.g w.memberSynTys c ci x := by
    intro c hc_cls
    have hc : c < rs.size := G2.hg_env_cls_len ▸ hc_cls
    have hc_fl : c < B.obs.flat.length := B.obs.flat_len.symm ▸ hc
    obtain ⟨rc, hrc⟩ := hrc_of_lt c hc
    set T := B.entries c rc hrc
    set M := hmeta c rc hrc
    obtain ⟨ci2, hci2, hci2_ind, hci2_lvls, _, _, hci2_mem, hci2_ds, hci2_clen, hci2_cat, _⟩ := G2.hcls_env_at c rc hrc
    obtain ⟨xs2, hxs2, hxs2_len, hall2⟩ := G2.hctors_env_at c rc hrc
    refine ⟨ci2, xs2, hci2, hxs2, hxs2_len.trans hci2_clen.symm, fun j hj => ?_⟩
    have hj_ru : j < rc.rules.size := hxs2_len ▸ hj
    have hru : rc.rules[j]? = some (rc.rules[j]'hj_ru) := Array.getElem?_eq_getElem hj_ru
    obtain ⟨x2, hx2, hcv2, hnF2, hk2, hinst2, htyN2⟩ := hall2 j _ hru
    set R := T.hrule_typed j _ hru
    set D := hclsD c rc hrc j _ hru
    refine ⟨(R.cvC, R.nFj), x2, hci2_cat j _ hru, hx2, hcv2, hnF2, ?_⟩
    -- Obtain matching `(ci1, x1)` in `G2.g_recon`
    set hE := G2.hAlign.entry c hc_fl
    have hci1 : G2.g_recon.cls[c]? = some hE.ci := hE.ci_at
    have hxs1_len : hE.cs.length = xs2.length := (G2.hLvEq.ctors_eq c hE.cs xs2 hE.ctors_at hxs2).1
    have hj_1 : j < hE.cs.length := hxs1_len.symm ▸ hj
    set x1 := hE.cs[j]'hj_1
    have hx1 : hE.cs[j]? = some x1 := List.getElem?_eq_getElem hj_1
    have hx12_lv := (G2.hLvEq.ctors_eq c hE.cs xs2 hE.ctors_at hxs2).2 j x1 x2 hx1 hx2
    -- Shared `hdres_ok` for `fieldsClassify_recCtorChecked` (from Pass 1 `hroot_cert_all` / `haux_cert_all`)
    have hdres_ok : ∀ cty np after pfDoms ri rm pfRet pfNorm (effNorm : List KExpr),
        V.ctor hE.indD.blk hE.indD.idx j = some (cty, np) →
        peelMotiveParams spec.nP hE.ek.aux hE.ek.params np 0 (exprInstLevels hE.ek.levels cty) = some after →
        fieldsClassify V B.f B.obs.flat 0 0 after = some (pfDoms, ri, rm, pfRet, pfNorm) →
        x1.tyN = wrapForalls (substBVars G2.g_recon.params x1.nF (invPosOf lpsR pfRet))
          (effNorm.zipIdx.map fun p => substBVars G2.g_recon.params p.2 (invPosOf lpsR p.1)) G2.g_recon.elim →
        (∃ us_r, pfRet.getAppFn = .const (V.key hE.ek.addr) us_r) ∧
        pfRet.getAppArgs.length = hE.ci.nPc + hE.ci.nIdx ∧
        (∀ a ∈ pfRet.getAppArgs.drop hE.ci.nPc, exprMemberFree spec.memberNames (invPosOf lpsR a) = true) ∧
        (c < spec.members.length → pfRet.getAppArgs.take spec.nP =
          (List.range spec.nP).map fun p => .bvar (spec.nP + pfDoms.length - 1 - p)) ∧
        (∀ i nd, pfNorm[i]? = some nd →
          match isRecField V B.obs.flat i nd with
          | none => True
          | some t =>
            nd.constsResolve env = true ∧
            ∃ hlt : t < B.obs.flat.length,
              let et := (G2.hAlign.entry t hlt).ek
              let ct := (G2.hAlign.entry t hlt).ci
              let leafR := (peelAll nd).2
              let tele := (peelAll nd).1.length
              (∀ d ∈ (peelAll nd).1, exprMemberFree spec.memberNames (invPosOf lpsR d) = true) ∧
              leafR.getAppArgs.length = ct.nPc + ct.nIdx ∧
              (∀ a ∈ leafR.getAppArgs.drop ct.nPc, exprMemberFree spec.memberNames (invPosOf lpsR a) = true) ∧
              (et.aux = false →
                (∀ k_fn us_fn, leafR.getAppFn = .const k_fn us_fn →
                  us_fn.length = et.levels.length ∧
                  ∀ φ : LevelParam → Nat,
                    (us_fn.map (invPosLevel lpsR)).map (Level.eval φ) = ct.lvls.map (Level.eval φ)) ∧
                leafR.getAppArgs.take ct.nPc =
                  (List.range ct.nPc).map fun p => .bvar (spec.nP + i + tele - 1 - p)) ∧
              (et.aux = true → tele = 0 ∨ ∀ s ∈ et.params, s.looseBVarsBounded 0 = true)) := by
      intro cty np after pfDoms ri rm pfRet pfNorm _ hctor hpeel hfc _
      have hek_eq : hE.ek = T.e.ek := Option.some.inj (hE.ek_at.symm.trans T.e.ek_at)
      have hind_eq : hE.indD = T.e.pInfo :=
        Option.some.inj (Option.some.inj (hE.ind_at.symm.trans (by rw [hek_eq, T.e.ek_addr]; exact T.hpInfo_Ec)))
      have hcp_eq : (cty, np) = (R.cty, R.cnp) :=
        Option.some.inj (hctor.symm.trans (by rw [hind_eq]; exact R.hctor_Ec))
      injection hcp_eq with hcty_eq hnp_eq; subst hcty_eq; subst hnp_eq
      have hafter_eq : after = D.after :=
        Option.some.inj (hpeel.symm.trans (by rw [hek_eq, R.hcnp_eq, ← R.hnPc_eq]; exact D.hpeel_m))
      subst hafter_eq
      have hfc_eq := Option.some.inj (hfc.symm.trans D.hfc)
      simp only [Prod.mk.injEq] at hfc_eq
      rcases hfc_eq with ⟨rfl, rfl, rfl, rfl, rfl⟩
      have hci1_nPc : hE.ci.nPc = ci2.nPc := (G2.hLvEq.cls_eq c _ _ hci1 hci2).2.1
      have hci1_nIdx : hE.ci.nIdx = ci2.nIdx := (G2.hLvEq.cls_eq c _ _ hci1 hci2).2.2.1
      have hci1_G1 : Classical.choose (G1.hcls_env_at c rc hrc) = ci2 := by
        have h1 := (Classical.choose_spec (G1.hcls_env_at c rc hrc)).1
        exact Option.some.inj (((congrArg (·[c]?) hG12_cls).symm.trans h1).symm.trans hci2)
      -- `∃ us_r, D.pfRet.getAppFn = .const (V.key hE.ek.addr) us_r` from `D.hcvC_strip` + `R.hcvC_lvEq`
      have hret_fn : ∃ us_r, D.pfRet.getAppFn = .const (V.key hE.ek.addr) us_r := by
        obtain ⟨bsI, resI, hstI, hfnI⟩ := D.hcvC_strip
        have hwfC := hC.store.wf _ (Ix.Kernel.Semantics.Env.find?_mem R.hfindC)
        have hcvC_lps := (C.hctor_lpd c rc hrc j _ hru).1
        have h1_lpd : R.cvC.type.allLevelParamsDefined (List.range T.e.ek.levels.length) = true := by
          rw [T.hek_lvls_len, ← hcvC_lps]; exact hwfC.2.1
        have hlv_inst : ExprLvEq (R.cvC.type.instantiateLevelParams R.cvC.levelParams
            (T.e.ek.levels.map (invPosLevel lpsR))) (invPosOf lpsR (exprInstLevels T.e.ek.levels R.cty)) := by
          have h := exprLvEq_instantiateLevelParams_vs_invPos_exprInstLevels (lpsR := lpsR) h1_lpd R.hcvC_lvEq
          rwa [T.hek_lvls_len, ← hcvC_lps] at h
        obtain ⟨bs_a, res_a, us_a, hst_a, hfn_a⟩ := stripPis_exprLvEq_const hlv_inst hstI hfnI
        have hget_inst1Lift : ∀ {v : KExpr} {c0 : Nat} {e : KExpr} {k0 : KKey} {us0 : List Level},
            e.getAppFn = .const k0 us0 → (e.instantiate1Lift v c0).getAppFn = .const k0 us0 := by
          intro v c0 e k0 us0
          induction e with
          | app f _ ihf _ => intro h; exact ihf h
          | const _ _ => intro h; exact h
          | _ => intro h; simp [Expr.getAppFn] at h
        have hstrip_inst1Lift : ∀ (m0 : Nat) {v : KExpr} {c0 : Nat} {e r : KExpr} {bs : List (KExpr × BinderMeta)}
            {k0 : KKey} {us0 : List Level},
            e.stripPis m0 = some (bs, r) → r.getAppFn = .const k0 us0 →
            ∃ bs' r', (e.instantiate1Lift v c0).stripPis m0 = some (bs', r') ∧ r'.getAppFn = .const k0 us0 := by
          intro m0; induction m0 with
          | zero =>
            intro v c0 e r bs k0 us0 hs hf
            simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨_, rfl⟩ := hs
            exact ⟨[], _, rfl, hget_inst1Lift hf⟩
          | succ m' ih =>
            intro v c0 e r bs k0 us0 hs hf
            cases e with
            | forallE dm bo mb =>
              simp only [Expr.stripPis] at hs
              cases h1 : bo.stripPis m' with
              | none => rw [h1] at hs; cases hs
              | some p =>
                rw [h1] at hs; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
                obtain ⟨_, rfl⟩ := hs
                obtain ⟨bs', r', hs', hf'⟩ := ih (v := v) (c0 := c0 + 1) h1 hf
                exact ⟨(dm.instantiate1Lift v c0, mb) :: bs', r', by simp [Expr.instantiate1Lift, Expr.stripPis, hs'], hf'⟩
            | _ => simp [Expr.stripPis] at hs
        have hstrip_peel : ∀ (args : List KExpr) {m0 : Nat} {e r resP : KExpr} {bs : List (KExpr × BinderMeta)}
            {k0 : KKey} {us0 : List Level},
            e.stripPis (args.length + m0) = some (bs, r) → r.getAppFn = .const k0 us0 →
            Ix.Kernel.Expr.instPisAtLift args e = some resP →
            ∃ bs' r', resP.stripPis m0 = some (bs', r') ∧ r'.getAppFn = .const k0 us0 := by
          intro args; induction args with
          | nil =>
            intro m0 e r resP bs k0 us0 hs hf hp
            simp only [Ix.Kernel.Expr.instPisAtLift, Option.some.injEq] at hp; subst hp
            exact ⟨bs, r, by simpa using hs, hf⟩
          | cons a rest ih =>
            intro m0 e r resP bs k0 us0 hs hf hp
            cases e with
            | forallE _ bo _ =>
              simp only [List.length_cons, Nat.succ_add, Expr.stripPis] at hs
              cases h1 : bo.stripPis (rest.length + m0) with
              | none => rw [h1] at hs; cases hs
              | some p =>
                rw [h1] at hs; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
                obtain ⟨_, rfl⟩ := hs
                obtain ⟨bs1, r1, hs1, hf1⟩ := hstrip_inst1Lift (rest.length + m0) (v := a) (c0 := 0) h1 hf
                exact ih hs1 hf1 hp
            | _ => simp [Ix.Kernel.Expr.instPisAtLift] at hp
        have hpeel_inv : Ix.Kernel.Expr.instPisAtLift ((List.range R.nPc).map fun i =>
            invPosOf lpsR (FamilyRecon.substParamFor (0 + i) B.obs.np T.e.ek.aux T.e.ek.params))
            (invPosOf lpsR (exprInstLevels T.e.ek.levels R.cty)) = some (invPosOf lpsR D.after) := by
          have h1 := D.hpeel_m
          rw [Decl.peelMotiveParams_eq_instPisAtLift] at h1
          have h2 := Decl.invPosOf_instPisAtLift lpsR _ _ _ h1
          simpa [List.map_map, Function.comp_def, Nat.zero_add] using h2
        have hlen_args : ((List.range R.nPc).map fun i =>
            invPosOf lpsR (FamilyRecon.substParamFor (0 + i) B.obs.np T.e.ek.aux T.e.ek.params)).length = R.nPc := by
          simp
        obtain ⟨bs_af, res_af, hst_af, hfn_af⟩ := hstrip_peel _ (hlen_args.symm ▸ hst_a) hfn_a hpeel_inv
        -- `D.after` peels `R.nFj` Pis to `D.pfRet`
        obtain ⟨hpfd_peel, hpfr_peel, _⟩ := Decl.fieldsClassify_spec 0 D.hfc
        obtain ⟨bs_p, hst_p, _⟩ := Decl.stripPis_eq_of_peelAll D.after
        rw [← hpfd_peel, ← hpfr_peel, D.hpfd_len_nF] at hst_p
        have hst_p_inv : ∃ bs_pi, (invPosOf lpsR D.after).stripPis R.nFj = some (bs_pi, invPosOf lpsR D.pfRet) := by
          have hgo : ∀ (m0 : Nat) {e r : KExpr} {bs : List (KExpr × BinderMeta)},
              e.stripPis m0 = some (bs, r) → ∃ bs', (invPosOf lpsR e).stripPis m0 = some (bs', invPosOf lpsR r) := by
            intro m0; induction m0 with
            | zero =>
              intro e r bs hs; simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hs
              obtain ⟨_, rfl⟩ := hs; exact ⟨[], rfl⟩
            | succ m' ih =>
              intro e r bs hs; cases e with
              | forallE dm bo mb =>
                simp only [Expr.stripPis] at hs
                cases h1 : bo.stripPis m' with
                | none => rw [h1] at hs; cases hs
                | some p =>
                  rw [h1] at hs; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
                  obtain ⟨_, rfl⟩ := hs; obtain ⟨bs', hs'⟩ := ih h1
                  refine ⟨(invPosOf lpsR dm, { pw := Level.substPW (List.range lpsR.length) (lpsR.map .param) mb.pw, display := mb.display }) :: bs', ?_⟩
                  simp only [invPosOf, Expr.instantiateLevelParams, Expr.stripPis]
                  change Option.map (fun p => ((invPosOf lpsR dm, { pw := Level.substPW (List.range lpsR.length) (lpsR.map .param) mb.pw, display := mb.display }) :: p.1, p.2))
                    ((invPosOf lpsR bo).stripPis m') = _
                  rw [hs']; rfl
              | _ => simp [Expr.stripPis] at hs
          exact hgo R.nFj hst_p
        obtain ⟨_, hst_pi⟩ := hst_p_inv
        have hres_eq : res_af = invPosOf lpsR D.pfRet := (Prod.mk.inj (Option.some.inj (hst_af.symm.trans hst_pi))).2
        rw [hres_eq, Decl.invPosOf_getAppFn] at hfn_af
        cases hpf : D.pfRet.getAppFn with
        | const k_r us_r =>
          rw [hpf] at hfn_af
          simp only [invPosOf, Expr.instantiateLevelParams, Expr.const.injEq] at hfn_af
          exact ⟨us_r, by rw [hfn_af.1, hek_eq, T.e.ek_addr]; rfl⟩
        | _ => rw [hpf] at hfn_af; simp [invPosOf, Expr.instantiateLevelParams] at hfn_af
      -- Combine with Pass 1 extraction (`hroot_cert_all` for `c < B.msB.size`, `haux_cert_all` for `c ≥ B.msB.size`)
      have hmf_invPos : ∀ {e : KExpr}, exprMemberFree spec.memberNames e = true →
          exprMemberFree spec.memberNames (invPosOf lpsR e) = true := by
        intro e; induction e with
        | bvar _ | fvar _ _ | sort _ | const _ _ | lit _ => intro h; exact h
        | app _ _ ihf iha =>
          intro h; simp only [exprMemberFree, Bool.and_eq_true] at h
          simp only [invPosOf, Expr.instantiateLevelParams, exprMemberFree, Bool.and_eq_true]
          exact ⟨ihf h.1, iha h.2⟩
        | lam _ _ _ iht ihb | forallE _ _ _ iht ihb =>
          intro h; simp only [exprMemberFree, Bool.and_eq_true] at h
          simp only [invPosOf, Expr.instantiateLevelParams, exprMemberFree, Bool.and_eq_true]
          exact ⟨iht h.1, ihb h.2⟩
        | letE _ _ _ _ iht ihv ihb =>
          intro h; simp only [exprMemberFree, Bool.and_eq_true] at h
          simp only [invPosOf, Expr.instantiateLevelParams, exprMemberFree, Bool.and_eq_true]
          exact ⟨⟨iht h.1.1, ihv h.1.2⟩, ihb h.2⟩
        | proj _ _ _ ihe =>
          intro h; simp only [exprMemberFree, Bool.and_eq_true] at h
          simp only [invPosOf, Expr.instantiateLevelParams, exprMemberFree, Bool.and_eq_true]
          exact ⟨h.1, ihe h.2⟩
      have hlv_eval : ∀ {us vs : List Level}, LvEqList us vs → ∀ φ, us.map (Level.eval φ) = vs.map (Level.eval φ) := by
        intro us; induction us with
        | nil => intro vs h φ; cases vs with | nil => rfl | cons _ _ => exact False.elim (h φ)
        | cons u us ih =>
          intro vs h φ; cases vs with
          | nil => exact False.elim (h φ)
          | cons v vs => exact congrArg₂ List.cons (h φ).1 (ih (fun ψ => (h ψ).2) φ)
      have hct_eq_t : ∀ t (hlt : t < B.obs.flat.length),
          (G2.hAlign.entry t hlt).ci.nPc = (G1.g_env.cls.getD t default).nPc ∧
          (G2.hAlign.entry t hlt).ci.nIdx = (G1.g_env.cls.getD t default).nIdx ∧
          LvEqList (G2.hAlign.entry t hlt).ci.lvls (G1.g_env.cls.getD t default).lvls ∧
          (G2.hAlign.entry t hlt).ek = B.obs.flat[t]'hlt := by
        intro t hlt
        have ht_rs : t < rs.size := B.obs.flat_len ▸ hlt
        have h1 : G1.g_env.cls.getD t default = G2.g_env.cls[t]'(G2.hg_env_cls_len.symm ▸ ht_rs) := by
          rw [hG12_cls, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (G2.hg_env_cls_len.symm ▸ ht_rs)]; rfl
        have h2 := G2.hLvEq.cls_eq t (G2.hAlign.entry t hlt).ci (G2.g_env.cls[t]'(G2.hg_env_cls_len.symm ▸ ht_rs))
          (G2.hAlign.entry t hlt).ci_at (List.getElem?_eq_getElem _)
        have h3 : (G2.hAlign.entry t hlt).ek = B.obs.flat[t]'hlt :=
          Option.some.inj ((G2.hAlign.entry t hlt).ek_at.symm.trans (List.getElem?_eq_getElem hlt))
        exact ⟨h1 ▸ h2.2.1, h1 ▸ h2.2.2.1, h1 ▸ h2.2.2.2.1, h3⟩
      by_cases hc_lt : c < B.msB.size
      · obtain ⟨_, _, _, _, halen, hidxmf, hpar, hrf, _⟩ := hroot_cert_all c hc_lt rc hrc j _ hru
        rw [hci1_G1] at halen hidxmf
        refine ⟨hret_fn, by rw [hci1_nPc, hci1_nIdx]; exact halen,
          fun a ha => hmf_invPos (hidxmf a (hci1_nPc ▸ ha)),
          fun _ => hpar, fun i nd hnd => ?_⟩
        cases hir : isRecField V B.obs.flat i nd with
        | none => trivial
        | some t =>
          obtain ⟨hlt, htele_mf, hl_alen, hl_idxmf, hauxF_ok, hauxT_ok⟩ := hrf i nd t hnd hir
          obtain ⟨hnPc_t, hnIdx_t, hlvls_t, hek_t⟩ := hct_eq_t t hlt
          refine ⟨(D.hpfNorm_ok i nd hnd).2.2.1, hlt,
            fun d hd => hmf_invPos (htele_mf d hd),
            by rw [hnPc_t, hnIdx_t]; exact hl_alen,
            fun a ha => hmf_invPos (hl_idxmf a (hnPc_t ▸ ha)),
            fun haxF => by
              obtain ⟨hfn_t, htake_t⟩ := hauxF_ok (hek_t ▸ haxF)
              exact ⟨fun k_fn us_fn hfn => by
                  obtain ⟨h1, h2⟩ := hfn_t k_fn us_fn hfn
                  exact ⟨hek_t ▸ h1, fun φ => (h2 φ).trans (hlv_eval hlvls_t φ).symm⟩,
                by rw [hnPc_t]; exact htake_t⟩,
            fun haxT => by simpa only [hek_t] using hauxT_ok (hek_t ▸ haxT)⟩
      · have hc_ge : B.msB.size ≤ c := Nat.le_of_not_lt hc_lt
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, haux_ctors⟩ :=
          haux_cert_all c hc_ge rc hrc
        obtain ⟨halen, hidxmf, hrf⟩ := haux_ctors j _ hru
        rw [hci1_G1] at halen hidxmf
        refine ⟨hret_fn, by rw [hci1_nPc, hci1_nIdx]; exact halen,
          fun a ha => hmf_invPos (hidxmf a (hci1_nPc ▸ ha)),
          fun hbad => absurd (hspec_mems_len ▸ hbad) hc_lt, fun i nd hnd => ?_⟩
        cases hir : isRecField V B.obs.flat i nd with
        | none => trivial
        | some t =>
          obtain ⟨hlt, htele_mf, hl_alen, hl_idxmf, hauxF_ok, hauxT_ok⟩ := hrf i nd t hnd hir
          obtain ⟨hnPc_t, hnIdx_t, hlvls_t, hek_t⟩ := hct_eq_t t hlt
          refine ⟨(D.hpfNorm_ok i nd hnd).2.2.1, hlt,
            fun d hd => hmf_invPos (htele_mf d hd),
            by rw [hnPc_t, hnIdx_t]; exact hl_alen,
            fun a ha => hmf_invPos (hl_idxmf a (hnPc_t ▸ ha)),
            fun haxF => by
              obtain ⟨hfn_t, htake_t⟩ := hauxF_ok (hek_t ▸ haxF)
              exact ⟨fun k_fn us_fn hfn => by
                  obtain ⟨h1, h2⟩ := hfn_t k_fn us_fn hfn
                  exact ⟨hek_t ▸ h1, fun φ => (h2 φ).trans (hlv_eval hlvls_t φ).symm⟩,
                by rw [hnPc_t]; exact htake_t⟩,
            fun haxT => by simpa only [hek_t] using hauxT_ok (hek_t ▸ haxT)⟩
    -- 1. Run `fieldsClassify_recCtorChecked` at `J_false` to obtain `hK53_eqPW`!
    let J_false : JudgementsW .anon := { rulesJW with defeq := fun _ _ _ _ => False }
    have h1_false := Decl.fieldsClassify_recCtorChecked (J := J_false) (env := env) (spec := spec)
      (memberSynTys := memberSynTys) (link := fun _ _ => True) G2.hAlign G2.hrecon_params_flm
      hc_fl hci1 hx1 hV_addr_key hdres_ok (fun _ _ _ _ _ => trivial)
    have hK53_eqPW : ∀ dfvs₁ dres₁ ws₁,
        openPisAtFvars x1.nF x1.tyD spec.nP = some (dfvs₁, dres₁) →
        targetPiDomsWith dfvs₁ x1.tyN = some ws₁ →
        ∀ i < x1.nF,
          match x1.kinds.getD i .ordinary with
          | .ordinary => True
          | .recursive t tele =>
            let ct₁ := G2.g_recon.cls.getD t default
            ∀ xs₁ leaf₁, openPisAtFvars tele (ws₁.getD i default) (spec.nP + i) = some (xs₁, leaf₁) →
              ∀ p < ct₁.nPc, ∃ d₁ d₂, ct₁.ds[p]? = some d₁ ∧ leaf₁.getAppArgs[p]? = some d₂ ∧ ExprEqPW d₁ d₂ := by
      obtain ⟨_, _, _, dfvs₁', dres₁', ws₁', hop₁', hws₁', _, _, _, _, _, _, hfields₁'⟩ := h1_false
      intro dfvs₁ dres₁ ws₁ hop₁ hws₁ i hi
      have hdp := Option.some.inj (hop₁.symm.trans hop₁')
      injection hdp with hdfvs_eq _; subst hdfvs_eq
      have hws_eq := Option.some.inj (hws₁.symm.trans hws₁'); subst hws_eq
      have hf := hfields₁' i hi
      dsimp only at hf ⊢
      cases hk : x1.kinds.getD i .ordinary with
      | ordinary => trivial
      | recursive t tele =>
        rw [hk] at hf
        obtain ⟨_, xs₁', leaf₁', _, _, hox', _, _, _, _, _, _, _, hds'⟩ := hf
        intro xs₁ leaf₁ hox p hp
        have hxl := Option.some.inj (hox.symm.trans hox')
        injection hxl with _ hlf_eq; subst hlf_eq
        obtain ⟨d₁, d₂, hd1, hd2, hrel⟩ := hds' p hp
        rcases hrel with h1 | ⟨_, _, _, _, h2⟩ | ⟨_, _, _, _, _, _, _, h3⟩
        · exact ⟨d₁, d₂, hd1, hd2, h1⟩
        · exact False.elim h2
        · exact False.elim h3
    -- 2. Run `fieldsClassify_recCtorChecked` at `rulesJW`
    have h1_jw := Decl.fieldsClassify_recCtorChecked (J := rulesJW) (env := env) (spec := spec)
      (memberSynTys := memberSynTys) (link := fun _ _ => True) G2.hAlign G2.hrecon_params_flm
      hc_fl hci1 hx1 hV_addr_key hdres_ok (fun _ _ _ _ _ => trivial)
    -- 3. `hfn2`: exact head + root parameter spine for `G2.g_env`
    have htc2 : targetCtorAt ci2 x2.cv = R.cvC.type.instantiateLevelParams R.cvC.levelParams
        (C.cert.derivedF[c]'(derLen ▸ hc)).levels := by
      rw [hcv2]; unfold targetCtorAt; rw [hci2_mem]
      by_cases hc_lt : c < B.msB.size
      · simp only [hc_lt, ↓reduceIte]
        have hrm := hroot_meta c hc_lt rc hrc
        have hclps : R.cvC.levelParams = List.range B.obs.bnl := by
          rw [(C.hctor_lpd c rc hrc j _ hru).1, ← T.hcvM_lps, hrm.2.2.2.2.1]
        rw [hclps, hrm.2.2.2.1, Ix.Kernel.Expr.instantiateLevelParams_self]
      · simp only [hc_lt, ↓reduceIte, hci2_lvls]
    have hinst2_tc : instPisWith ci2.ds (targetCtorAt ci2 x2.cv) = some x2.tyD := by
      rw [hci2_ds, htc2]; exact hinst2
    have hfn2 : ∀ dfvs₂ dres₂, openPisAtFvars x2.nF x2.tyD spec.nP = some (dfvs₂, dres₂) →
        dres₂.getAppFn = .const ci2.ind ci2.lvls ∧
        (c < spec.members.length → dres₂.getAppArgs.take spec.nP = G2.g_env.params) := by
      intro dfvs₂ dres₂ hop₂
      obtain ⟨bsI, resI, hstI, hfnI⟩ := D.hcvC_strip
      have hds_len_ci2 : ci2.ds.length = R.nPc := by
        rw [hci2_ds, R.hnPc_eq]
        cases hax : (C.cert.derivedF[c]'(derLen ▸ hc)).aux with
        | false =>
          have hc_lt : c < B.msB.size := by
            have := (B.obs.flat_aux_iff c T.e.ek T.e.ek_at).mp (by rw [← M.heF_at]; exact hax)
            have := B.obs.os_len; omega
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [C.cert.fvsP_len, C.hnp_eq, (hroot_meta c hc_lt rc hrc).2.2.2.2.2.1]
        | true =>
          simp only [↓reduceIte, List.length_map]
          exact (M.heF_params_ok hax).1
      have hlvls_eq : T.e.ek.levels.map (invPosLevel lpsR) = ci2.lvls := M.hek_lvls_inv.trans hci2_lvls.symm
      rw [hlvls_eq] at hstI hfnI
      rw [← hci2_ind] at hfnI
      have hinst_c := instPisWith_stripPis_const ci2.ds (hds_len_ci2.symm ▸ hstI) hfnI
      obtain ⟨tyD', bs', res', hinst', hst', hfn'⟩ := hinst_c
      have htyD_eq : x2.tyD = tyD' := Option.some.inj (hinst2.symm.trans (by
        rw [← hci2_ds, ← hci2_lvls]; exact hinst'))
      have hfn2_res : dres₂.getAppFn = .const ci2.ind ci2.lvls :=
        openPisAtFvars_stripPis_const x2.nF spec.nP (hnF2 ▸ hst') hfn' (htyD_eq ▸ hop₂)
      refine ⟨hfn2_res, fun hc_mem => ?_⟩
      -- Root parameter spine via `take_params_eq_of_exprLvEq_flm`!
      obtain ⟨_, _, _, dfvs₁, dres₁, _, hop₁, _, _, _, _, _, htake₁, _, _⟩ := h1_jw
      obtain ⟨dfvs₂', dres₂', hop₂', _, _, hdres_lv⟩ := exprLvEq_openPisAtFvars hx12_lv.2.2.2.1 hop₁
      have hdp := Option.some.inj ((hx12_lv.2.1 ▸ hop₂).symm.trans hop₂')
      injection hdp with _ hdres_eq; subst hdres_eq
      have hwfC := hC.store.wf _ (Ix.Kernel.Semantics.Env.find?_mem R.hfindC)
      have htyD_flm : FvarLeavesMatch G2.g_env.params x2.tyD := by
        have hds_flm : ∀ a ∈ ci2.ds, FvarLeavesMatch G2.g_env.params a := by
          have hc_lt : c < B.msB.size := hspec_mems_len ▸ hc_mem
          have haxF := (hroot_meta c hc_lt rc hrc).2.1
          rw [hci2_ds, haxF]; simp only [Bool.false_eq_true, ↓reduceIte, ← G2.hg_env_params]; exact G2.henv_params_flm
        exact fvarLeavesMatch_instPisWith_mrg hds_flm
          (Decl.FvarLeavesMatch.of_hasFvar_false (by rw [Expr.hasFvar_instantiateLevelParams]; exact hwfC.1))
          (hci2_ds.symm ▸ hinst2)
      obtain ⟨hdres_flm, hdfvs_ge⟩ := fvarLeavesMatch_openPisAtFvars_mrg x2.nF spec.nP
        (G2.hg_env_params ▸ C.cert.fvsP_len.trans C.hnp_eq) htyD_flm hop₂
      exact take_params_eq_of_exprLvEq_flm G2.hAlign.g_params_len
        (G2.hg_env_params ▸ C.cert.fvsP_len.trans C.hnp_eq)
        (fun p hp => let ⟨ty, hty, _, _⟩ := G2.hAlign.g_params_fvar p hp; ⟨ty, hty⟩)
        (fun p hp => by rw [G2.hg_env_params]; obtain ⟨ty, hty, -⟩ := hfvsP_fvar p hp; exact ⟨ty, hty⟩)
        hdfvs_ge hdres_flm hdres_lv (htake₁ hc_mem)
    -- 4. `hlink2`: `RecRootCtorWalkJ` (transported from Pass 1) on root, `Or.inr (Or.inr hc_ge)` on aux
    have hlink2 : ∀ dfvs₂ dres₂ ws₂,
        openPisAtFvars x2.nF x2.tyD spec.nP = some (dfvs₂, dres₂) →
        targetPiDomsWith dfvs₂ x2.tyN = some ws₂ →
        (G2.g_env.cls.length = spec.members.length ∧
          ∀ i < x2.nF, ExprEqPW (dfvs₂.getD i default).fvarTypeD (ws₂.getD i default)) ∨
        (c < spec.members.length ∧ RecRootCtorWalkJ rulesJW env spec G2.g_env memberSynTys c x2 dfvs₂ ws₂) ∨
        spec.members.length ≤ c := by
      intro dfvs₂ dres₂ ws₂ hop₂ hws₂
      by_cases hc_lt : c < B.msB.size
      · right; left
        refine ⟨hspec_mems_len.symm ▸ hc_lt, ?_⟩
        obtain ⟨xs1e, hxs1e, _, hall1e⟩ := G1.hctors_env_at c rc hrc
        obtain ⟨x1e, hx1e, hcv1e, hnF1e, hk1e, hinst1e, _⟩ := hall1e j _ hru
        obtain ⟨hArm12, hwalk_G1⟩ := hroot_domNfs_ok c hc_lt rc hrc j _ hru xs1e x1e hxs1e hx1e
        set domNfs' := rootDomNfs c hc_lt rc hrc j _ hru
        have hcv_12 : x1e.cv = x2.cv := hcv1e.trans hcv2.symm
        have hnF_12 : x1e.nF = x2.nF := hnF1e.trans hnF2.symm
        have hk_12 : x1e.kinds = x2.kinds := hk1e.trans hk2.symm
        have htyD_12 : x1e.tyD = x2.tyD := Option.some.inj (hinst1e.symm.trans hinst2)
        -- Compute `ws₂` via `Decl.targetPiDomsWith_wrapForalls_substBVars_aux` on `effNormFn2`
        set eff2 := effNormFn2 c rc hrc j _ hru
        have heff2_len : eff2.length = D.pfNorm.length := by simp [eff2, effNormFn2, hc_lt]; rfl
        have hdfvs2_len : dfvs₂.length = (eff2.map (invPosOf lpsR)).length := by
          rw [List.length_map, heff2_len, D.hpfNorm_len, ← hnF2]; exact Decl.openPisAtFvars_len _ hop₂
        have hdfvs2_lb : ∀ v ∈ dfvs₂, v.looseBVarsBounded 0 = true := by
          have hgo : ∀ (n d : Nat) {e r : KExpr} {fs : List KExpr},
              openPisAtFvars n e d = some (fs, r) → ∀ v ∈ fs, v.looseBVarsBounded 0 = true := by
            intro n; induction n with
            | zero => intro _ _ _ _ h v hv; simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1] at hv; cases hv
            | succ n' ih =>
              intro d e r fs h v hv; cases e with
              | forallE dm bo _ =>
                simp only [openPisAtFvars] at h
                cases ho : openPisAtFvars n' (bo.instantiate1 (.fvar d dm)) (d + 1) with
                | none => rw [ho] at h; cases h
                | some p =>
                  rw [ho] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1] at hv
                  rcases List.mem_cons.mp hv with rfl | hv'; rfl; exact ih (d + 1) ho v hv'
              | _ => simp [openPisAtFvars] at h
          exact hgo _ _ hop₂
        have heff2_ok : ∀ i (hi : i < eff2.length),
            let e := eff2[i]'hi
            e.looseBVarsBounded (B.obs.np + i) = true ∧
            e.allLevelParamsDefined ((List.range B.obs.bnl).map (B.obs.off + ·)) = true ∧
            ExprEqPW (shiftExpr B.obs.off (certSubstHoles B.obs.np spec.posCtx.hi rootTargets i 0 (domNfs'.getD i default))) e := by
          intro i hi
          have hi_n : i < (hclsD c rc hrc j _ hru).pfNorm.length := heff2_len ▸ hi
          have hi_d : i < D.pfDoms.length := by rw [D.hpfd_len_nF, ← D.hpfNorm_len]; exact hi_n
          have hi_x : i < x1e.nF := by rw [hnF1e, ← D.hpfNorm_len]; exact hi_n
          set e := eff2[i]'hi
          have he_eq : e =
              if isRecField V B.obs.flat i ((hclsD c rc hrc j _ hru).pfNorm[i]'hi_n) = none ∧
                 ExprEqPW (shiftExpr B.obs.off (certSubstHoles B.obs.np spec.posCtx.hi rootTargets i 0 (domNfs'.getD i default)))
                   ((hclsD c rc hrc j _ hru).pfDoms.getD i default)
              then (hclsD c rc hrc j _ hru).pfDoms.getD i default
              else (hclsD c rc hrc j _ hru).pfNorm[i]'hi_n := by
            simp only [e, eff2, effNormFn2, hc_lt, ↓reduceDIte, List.getElem_ofFn]; rfl
          split at he_eq
          · rename_i hcond
            rw [he_eq]
            have hd_at : D.pfDoms[i]? = some (D.pfDoms.getD i default) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_d]; rfl
            have hok := D.hpfDoms_ok i _ hd_at
            exact ⟨hok.2.1, hok.2.2.2, hcond.2⟩
          · rename_i hcond
            rw [he_eq]
            have hok := D.hpfNorm_ok i _ (List.getElem?_eq_getElem hi_n)
            refine ⟨hok.2.1, hok.2.2.2, ?_⟩
            rcases hArm12 i hi_x with h1 | h2
            · exfalso
              have hget_n : D.pfNorm.getD i default = D.pfNorm[i]'hi_n := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_n]; rfl
              exact hcond ⟨hget_n ▸ h1.1, h1.2⟩
            · have hget_n : (hclsD c rc hrc j _ hru).pfNorm.getD i default = (hclsD c rc hrc j _ hru).pfNorm[i]'hi_n := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_n]; rfl
              rwa [hget_n] at h2
        have hws_comp := Decl.targetPiDomsWith_wrapForalls_substBVars_aux (invPosOf lpsR D.pfRet) G2.g_env.elim
          (eff2.map (invPosOf lpsR)) dfvs₂ G2.g_env.params hdfvs2_len
          (fun v hv => (hfvsP_ws_lpd_cr v (G2.hg_env_params ▸ hv)).2.2.2) hdfvs2_lb
          (fun k' e' hk' => by
            rw [List.getElem?_map] at hk'
            cases hget : eff2[k']? with
            | none => rw [hget] at hk'; cases hk'
            | some ek' =>
              have hk_lt : k' < eff2.length := (List.getElem?_eq_some_iff.mp hget).1
              have hek_eq : eff2[k']'hk_lt = ek' := Option.some.inj ((List.getElem?_eq_getElem hk_lt).symm.trans hget)
              rw [hget, Option.map_some, Option.some.injEq] at hk'; subst hk'
              rw [G2.hg_env_params, C.cert.fvsP_len, C.hnp_eq, Decl.invPosOf_looseBVarsBounded, ← hek_eq]
              exact (heff2_ok k' hk_lt).1)
          (by rw [G2.hg_env_params, C.cert.fvsP_len, C.hnp_eq, List.length_map, heff2_len, D.hpfNorm_len,
                Decl.invPosOf_looseBVarsBounded]; exact D.hpfRet_ok.2.1)
        have htyN2_map : x2.tyN = wrapForalls (substBVars G2.g_env.params (eff2.map (invPosOf lpsR)).length (invPosOf lpsR D.pfRet))
            (((eff2.map (invPosOf lpsR)).zipIdx).map fun p => substBVars G2.g_env.params p.2 p.1) G2.g_env.elim := by
          dsimp only [lpsR]; rw [htyN2, List.length_map, heff2_len, D.hpfNorm_len, G2.hg_env_params]
          congr 1
          refine List.ext_getElem (by simp) fun k' h1 h2 => ?_
          simp [List.getElem_map, List.getElem_zipIdx]
        rw [htyN2_map] at hws₂
        have hws₂_eq : ws₂ = ((eff2.map (invPosOf lpsR)).zipIdx).map fun p =>
            substBVars (G2.g_env.params ++ dfvs₂.take p.2) 0 p.1 :=
          Option.some.inj (hws₂.symm.trans hws_comp)
        have hwalk1 := hwalk_G1 dfvs₂ ws₂ (by rw [Decl.openPisAtFvars_len _ hop₂, hnF_12]) (fun i hi => by
          have hi_e : i < eff2.length := by rw [heff2_len, D.hpfNorm_len, ← hnF1e]; exact hi
          obtain ⟨_, hlpd_e, heq_e⟩ := heff2_ok i hi_e
          refine ⟨invPosOf lpsR (eff2[i]'hi_e), ?_, ?_⟩
          · rw [shiftExpr_invPosOf_of_shifted B.obs.off_le hlpd_e]; exact heq_e
          · rw [hws₂_eq, hG12_params, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by simp [hi_e]), Option.getD_some]
            simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
            exact ExprEqPW.refl _)
        exact recRootCtorWalkJ_change_root_ctors hG12_cls hG12_params hG12_aux_ctors hmem_ind_G1
          (fun C_k cvC capsC hf hnm x hx => (henv_ind_disj C_k cvC capsC hf hnm x hx).1)
          hcv_12 hnF_12 hk_12 htyD_12 hwalk1
      · right; right; rw [hspec_mems_len]; omega
    exact (recCtorFieldsCheckedJ_of_classGenEqPW G2.hLvEq.toClassGenEqPW G2.hAlign.g_nP hci1 hci2
      ⟨hx12_lv.1, hx12_lv.2.1, hx12_lv.2.2.1, exprLvEq_to_exprEqPW hx12_lv.2.2.2.1,
        exprLvEq_to_exprEqPW hx12_lv.2.2.2.2⟩
      hinst2_tc h1_jw hfn2 hlink2 hK53_eqPW).toRecCtorCheckedJ (fun dfvs dres hop => (hfn2 dfvs dres hop).1)
  -- `UniformRecsProof.recs_ok`
  have hrecs_ok : ∀ c < w.g.cls.length, ∃ r ci cvRi xs gty,
      spec.recs[c]? = some r ∧ w.g.cls[c]? = some ci ∧ w.cvRis[c]? = some cvRi ∧ w.g.ctors[c]? = some xs ∧
      r.numRecParams = w.g.pre.length ∧ r.majorIdx = w.g.pre.length + ci.nIdx ∧
      cvRi.name = r.cv.name ∧ cvRi.levelParams = r.cv.levelParams ∧
      ConstantValCheckJ rulesJW.toJudgements env ⟨r.cv.name, r.cv.levelParams, r.rawType⟩ cvRi ∧
      classGenRecTy w.g c = some gty ∧
      ((∃ cvG, w.cvGs[c]? = some cvG ∧ cvG.name = r.cv.name ∧ cvG.levelParams = r.cv.levelParams ∧
          ConstantValCheckJ rulesJW.toJudgements env ⟨r.cv.name, r.cv.levelParams, gty⟩ cvG ∧
          (ExprEqPW gty cvG.type ∨
           (rulesJW.defeq env 0 gty cvG.type ∧
            (ci.member = none → ∀ rl ∈ r.rules, ∀ lvls pins, rl.fire = .nested lvls pins →
              lvls.length = ci.lvls.length ∧
              (∀ φ : LevelParam → Nat, lvls.map (Level.eval φ) = ci.lvls.map (Level.eval φ)) ∧
              pins.length = ci.nPc ∧
              ∃ os restPre, openPisAtFvars r.numRecParams cvG.type 0 = some (os, restPre) ∧
                ∀ i < ci.nPc, ∃ d pin, ci.ds[i]? = some d ∧ pins[i]? = some pin ∧
                  (ExprEqPW (Expr.instSpine os (r.numRecParams - 1) pin) d ∨
                   rulesJW.defeq env r.numRecParams (Expr.instSpine os (r.numRecParams - 1) pin) d)))) ∧
          rulesJW.defeq env 0 cvRi.type cvG.type ∧ r.cv.type = cvG.type) ∨
       (gty.hasFvar = false ∧ gty.looseBVarsBounded 0 = true ∧
        gty.allLevelParamsDefined r.cv.levelParams = true ∧ gty.constsResolve env = true ∧
        WrapRel env.find? gty cvRi.type ∧ letFree cvRi.type = true ∧ r.cv.type = cvRi.type)) ∧
      r.rules.length = xs.length ∧
      ∀ j < xs.length, ∃ x rl gen,
        xs[j]? = some x ∧ r.rules[j]? = some rl ∧
        let envBare := consRecsBare spec.recs env
        let recOf : Nat → Option KKey := fun t => (spec.recs[t]?).map (·.cv.name)
        rl.ctor = x.cv.name ∧ rl.nfields = x.nF ∧
        classGenRule w.g recOf (r.cv.levelParams.map .param) c x = some gen ∧
        gen.looseBVarsBounded 0 = true ∧ gen.hasFvar = false ∧
        ((∃ grhss genA tyG rbs rbody,
            w.genRhss[c]? = some grhss ∧ grhss[j]? = some genA ∧
            rulesJW.annot envBare 0 gen genA ∧
            (ExprEqPW gen genA ∨ rulesJW.defeq envBare 0 gen genA) ∧
            genA.allLevelParamsDefined r.cv.levelParams = true ∧
            genA.constsResolve envBare = true ∧
            rulesJW.infer envBare 0 genA tyG ∧
            genA.stripLams (r.numRecParams + x.nF) = some (rbs, rbody) ∧
            (∀ b ∈ rbs, b.1.constsResolve env = true ∧ b.2.pw = Level.zeronessOf w.g.elim) ∧
            (rl.rhs = genA ∨
              (rl.rhs.hasFvar = false ∧ rl.rhs.looseBVarsBounded 0 = true ∧
               rl.rhs.allLevelParamsDefined r.cv.levelParams = true ∧
               rl.rhs.constsResolve envBare = true ∧
               ∃ s sTy, rulesJW.annot envBare 0 s rl.rhs ∧ rulesJW.infer envBare 0 rl.rhs sTy ∧
                 rulesJW.defeq envBare 0 rl.rhs genA))) ∨
         (gen.allLevelParamsDefined r.cv.levelParams = true ∧
          gen.constsResolve envBare = true ∧
          (∃ rbs rbody,
            gen.stripLams (r.numRecParams + x.nF) = some (rbs, rbody) ∧
            ∀ b ∈ rbs, b.1.constsResolve env = true ∧ b.2.pw = Level.zeronessOf w.g.elim) ∧
          rl.rhs.hasFvar = false ∧ rl.rhs.looseBVarsBounded 0 = true ∧
          rl.rhs.allLevelParamsDefined r.cv.levelParams = true ∧
          rl.rhs.constsResolve envBare = true ∧
          WrapRel env.find? gen rl.rhs ∧ letFree rl.rhs = true ∧
          ∃ s, rulesJW.annot envBare 0 s rl.rhs)) ∧
        Ix.Kernel.RuleCtorOk env.find? r.cv r.majorIdx r.numRecParams rl ∧
        (rl.k = true → Ix.Kernel.recRuleKOf env.find? rl.ctor = true ∧ ci.member.isSome = true) ∧
        (rl.eta = true → Ix.Kernel.recRuleEtaOf env.find? r.cv.name rl.ctor = true) ∧
        (ci.member.isSome = true → rl.fire = .plain) ∧
        (ci.member.isNone = true →
          rl.fire = .inert ∨
          ∃ lvls pins, rl.fire = .nested lvls pins ∧
            r.numRecParams ≤ r.majorIdx ∧
            (∀ l ∈ lvls, l.allParamsDefined r.cv.levelParams = true) ∧
            (∀ pin ∈ pins, pin.hasFvar = false ∧
              pin.allLevelParamsDefined r.cv.levelParams = true ∧
              pin.constsResolve env = true ∧
              pin.looseBVarsBounded r.numRecParams = true) ∧
            ∃ pre dom body bm D,
              r.cv.type.stripPis r.majorIdx = some (pre, .forallE dom body bm) ∧
              dom.getAppFn = .const D lvls ∧
              dom.getAppArgs =
                pins.map (Expr.liftLooseBVars (r.majorIdx - r.numRecParams) 0) ++
                  (List.range (r.majorIdx - r.numRecParams)).map
                    (fun i => Expr.bvar (r.majorIdx - r.numRecParams - 1 - i))) := by
    -- Shared `unfold` `constsResolve` at `E₀` (matching `T.e.Rty_ev` and `T.e.bodies_ev`!)
    have hUnf_cr_E₀ : ∀ k us v, (env.find? k).isSome = true → (ReconView.ofStore t E₀).unfold k us = some (some v) →
        v.constsResolve env = true :=
      unfold_constsResolve_of_prov_mr htwf hpin hC.store.wf hR_agree hR_blob hR_bas hprov
    -- `classGen_allLevelParamsDefined` at `lpsR`
    have hg2_lpd_all := classGen_allLevelParamsDefined (g := G2.g_env) (lps := lpsR)
      (by rw [G2.hg_env_elim, Decl.invPosLevel_elimLevel B.obs.off_le]
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp B.obs.off_le with h0 | h1
          · simp [h0, lpsR, recLevelParams, Level.allParamsDefined]
          · simp [h1, lpsR, recLevelParams, Level.allParamsDefined, List.contains_iff_mem])
      G2.hg_env_lpd.1 G2.hg_env_pre G2.hg_env_lpd.2.1 G2.hg_env_lpd.2.2
      (by rw [G2.hg_env_slots, ← G2.hLvEq.cls_len]; exact buildFlatSlots_slots_lpd_cond (G2.hg_env_ctors_len.trans (G2.hLvEq.cls_len.trans G2.hg_env_cls_len).symm))
    intro c hc_cls
    have hc : c < rs.size := G2.hg_env_cls_len ▸ hc_cls
    have hc_fl : c < B.obs.flat.length := B.obs.flat_len.symm ▸ hc
    obtain ⟨rc, hrc⟩ := hrc_of_lt c hc
    set T := B.entries c rc hrc
    set M := hmeta c rc hrc
    obtain ⟨r, hr, hrcv, hrraw, hrP, hmI, hrrlen, hrrules⟩ := hrec_spec_at c rc hrc
    obtain ⟨ci2, hci2, hci2_ind, hci2_lvls, hci2_nPc, hci2_nIdx, hci2_mem, _, _, _, _⟩ := G2.hcls_env_at c rc hrc
    obtain ⟨xs2, hxs2, hxs2_len, hall2⟩ := G2.hctors_env_at c rc hrc
    obtain ⟨hgty_recon, hRty_inv_fv, hRty_inv_lb⟩ :=
      Decl.recTypeAt_eq_classGenRecTy G2.hAlign G2.hg_recon_pre hc_fl T.hRty_Ec
    obtain ⟨gty, hgty, hgty_lv⟩ := G2.hLvEq.classGenRecTy_eq G2.hpre_lvEq hgty_recon
    have hRty_cr : T.e.Rty.constsResolve env = true := by
      obtain ⟨f₀, hf₀⟩ := T.e.Rty_ev
      refine recTypeAt_constsResolve hUnf_cr_E₀ (fun e he => ?_) (hf₀ f₀ (Nat.le_refl f₀))
      obtain ⟨c', hc'_fl, hc'_eq⟩ := List.getElem_of_mem he
      have hc' : c' < rs.size := B.obs.flat_len ▸ hc'_fl
      obtain ⟨rc', hrc'⟩ := hrc_of_lt c' hc'
      set T' := B.entries c' rc' hrc'
      set M' := hmeta c' rc' hrc'
      have hek_eq : T'.e.ek = e := Option.some.inj (T'.e.ek_at.symm.trans (by rw [List.getElem?_eq_getElem hc'_fl, hc'_eq]))
      have haddr : e.addr = T'.e.paddr := hek_eq ▸ T'.e.ek_addr
      refine ⟨by rw [haddr]; change (env.find? (Core.keyOf t T'.e.paddr)).isSome = true; rw [T'.hfindM]; rfl,
        fun s hs => ?_, fun indD hindD => ?_⟩
      · cases hax : (C.cert.derivedF[c']'(derLen ▸ hc')).aux with
        | false =>
          have hpar_nil : e.params = [] := by
            rw [← hek_eq, ← M'.heF_at, shiftFlatEntry]
            have hc'_lt : c' < B.msB.size := by
              have := (B.obs.flat_aux_iff c' T'.e.ek T'.e.ek_at).mp (by rw [← M'.heF_at]; exact hax)
              have := B.obs.os_len; omega
            rw [(hroot_meta c' hc'_lt rc' hrc').2.2.1]; rfl
          rw [hpar_nil] at hs; cases hs
        | true =>
          have hpar_eq : e.params = (C.cert.derivedF[c']'(derLen ▸ hc')).params.map (shiftExpr B.obs.off) := by
            rw [← hek_eq, ← M'.heF_at]; rfl
          rw [hpar_eq] at hs; obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hs
          exact ((M'.heF_params_ok hax).2 s0 hs0).2.2.2.1
      · have hind_eq : indD = T'.e.pInfo := Option.some.inj (Option.some.inj (hindD.symm.trans (haddr ▸ T'.e.pInfo_at)))
        subst indD
        refine ⟨T'.hpInfo_cr, fun j' cty' np' hct' => ?_⟩
        have hj'_lt : j' < T'.indM.ctors.size := by
          unfold ReconView.ofStore ctorAt at hct'; dsimp only at hct'
          rw [T'.hcbM₀] at hct'; dsimp only at hct'
          rw [T'.hcbM_muts] at hct'; dsimp only at hct'
          rw [T'.hmsM_at] at hct'; dsimp only at hct'
          cases hcj : T'.indM.ctors[j']? with
          | none => rw [hcj] at hct'; cases hct'
          | some _ => exact (Array.getElem?_eq_some_iff.mp hcj).1
        have hj'_ru : j' < rc'.rules.size := by rw [T'.e.rules_len, T'.hpInfo_nctors]; exact hj'_lt
        have hru' : rc'.rules[j']? = some (rc'.rules[j']'hj'_ru) := Array.getElem?_eq_getElem hj'_ru
        set R' := T'.hrule_typed j' _ hru'
        have hcty_eq : cty' = R'.cty := (Prod.mk.inj (Option.some.inj (hct'.symm.trans R'.hctor_E₀))).1
        exact ⟨by change (env.find? (Core.keyOf t (Core.cprjAddr T'.e.pInfo.blk T'.e.pInfo.idx j'))).isSome = true
                  rw [R'.hfindC]; rfl, hcty_eq ▸ R'.hcty_cr⟩
    have hgty_fv : gty.hasFvar = false := by rw [← hasFvar_of_exprLvEq_mrg hgty_lv]; exact hRty_inv_fv
    have hgty_lb : gty.looseBVarsBounded 0 = true := by rw [← lbb_of_exprLvEq_mrg hgty_lv 0]; exact hRty_inv_lb
    have hgty_cr : gty.constsResolve env = true := by
      rw [← constsResolve_of_exprLvEq_mrg hgty_lv, Decl.invPosOf_constsResolve]; exact hRty_cr
    have hgty_lpd : gty.allLevelParamsDefined r.cv.levelParams = true := by
      rw [hrcv]; exact hg2_lpd_all.2.1 c hc_cls gty hgty
    have hgty_wrap : WrapRel env.find? gty r.cv.type := by
      rw [hrcv]; exact wrapRel_of_exprLvEq_left T.hwrap_ty hgty_lv
    refine ⟨r, ci2, r.cv, xs2, gty, hr, hci2, by simp [w, hr], hxs2,
      hrP.trans G2.hg_env_pre_len.symm, by rw [hmI, G2.hg_env_pre_len, hci2_nIdx], rfl, rfl,
      by rw [hrcv, hrraw]; exact T.hcv_check, hgty,
      Or.inr ⟨hgty_fv, hgty_lb, hgty_lpd, hgty_cr, hgty_wrap, hrcv ▸ T.hlet_ty, rfl⟩,
      hrrlen.trans hxs2_len.symm, fun j hj => ?_⟩
    have hj_ru : j < rc.rules.size := hxs2_len ▸ hj
    have hru : rc.rules[j]? = some (rc.rules[j]'hj_ru) := Array.getElem?_eq_getElem hj_ru
    obtain ⟨x2, hx2, hcv2, hnF2, hk2, _, _⟩ := hall2 j _ hru
    obtain ⟨rl, hrl, hrl_ctor, hrl_nf, hrl_cp, hrl_fire, hrl_rhs, hrl_k, hrl_eta⟩ := hrrules j _ hru
    set R := T.hrule_typed j _ hru
    set envBare := consRecsBare spec.recs env
    let recOf : Nat → Option KKey := fun t => (spec.recs[t]?).map (·.cv.name)
    -- Obtain `x1` in `G2.g_recon` and `classGenRule G2.g_env` via `ruleBody_eq_classGenRule` + `G2.hLvEq.classGenRule_eq`
    set hE := G2.hAlign.entry c hc_fl
    have hxs1_len : hE.cs.length = xs2.length := (G2.hLvEq.ctors_eq c hE.cs xs2 hE.ctors_at hxs2).1
    have hj_1 : j < hE.cs.length := hxs1_len.symm ▸ hj
    set x1 := hE.cs[j]'hj_1
    have hx1 : hE.cs[j]? = some x1 := List.getElem?_eq_getElem hj_1
    have hx12_lv := (G2.hLvEq.ctors_eq c hE.cs xs2 hE.ctors_at hxs2).2 j x1 x2 hx1 hx2
    have hbody_j : FamilyRecon.ruleBody V B.f B.obs.flat B.obs.fop (recAddrs rb rs) R.cty (T.e.selfOff + j)
        B.obs.np rs.size B.obs.tot R.cnp T.e.ek.levels ((List.range rc.lvls.toNat).map .param)
        T.e.ek.aux T.e.ek.params (elimLevel B.obs.off) = some R.cb_r := by
      have hgo := ruleBodies_getElem?_go (List.range T.e.pInfo.nctors) T.e.bodies T.hbodies_Ec
      have hj_nc : j < T.e.pInfo.nctors := by rw [← T.e.rules_len]; exact hj_ru
      obtain ⟨cty', np', hct', hrb'⟩ := hgo.2 j j R.cb_r (List.getElem?_range hj_nc) R.hcb
      have hcp := Option.some.inj (hct'.symm.trans R.hctor_Ec)
      injection hcp with h1 h2; subst h1; subst h2; exact hrb'
    have hrc_lvls : rc.lvls.toNat = lpsR.length := by
      rw [Decl.recLevelParams_length B.obs.off_le]; exact T.e.lvls_eq
    have hrc_minors : rc.minors.toNat = B.obs.tot := T.e.minors_eq
    have hgen_recon_all : classGenRule G2.g_recon recOf (lpsR.map .param) c x1 = some (invPosOf lpsR R.gen) ∧
        (invPosOf lpsR R.gen).hasFvar = false ∧ (invPosOf lpsR R.gen).looseBVarsBounded 0 = true := by
      have hek_eq : hE.ek = T.e.ek := Option.some.inj (hE.ek_at.symm.trans T.e.ek_at)
      have hind_eq : hE.indD = T.e.pInfo :=
        Option.some.inj (Option.some.inj (hE.ind_at.symm.trans (by rw [hek_eq, T.e.ek_addr]; exact T.hpInfo_Ec)))
      refine Decl.ruleBody_eq_classGenRule G2.hAlign G2.hg_recon_pre hc_fl hE.ctors_at hx1 T.hRty_Ec
        G2.hg_recon_ctors_sum.symm (fun t' ht' => ?_) (by rw [hind_eq]; exact R.hctor_Ec)
        (by rw [G2.hg_recon_take_sum c rc hrc, B.obs.flat_len, hek_eq, ← hrc_lvls]; exact hbody_j)
        (by have hgen' := R.hgen
            rw [hrc_minors, R.hru_nf, ← R.hnFj_eq, ← hnF2, ← hx12_lv.2.1] at hgen'
            rw [G2.hg_recon_take_sum c rc hrc, B.obs.flat_len]
            exact hgen')
      have ht'_rs : t' < rs.size := B.obs.flat_len ▸ ht'
      obtain ⟨rc', hrc'⟩ := hrc_of_lt t' ht'_rs
      obtain ⟨r', hr', hcv', -⟩ := hrec_spec_at t' rc' hrc'
      have hpeer_at : (recAddrs rb rs)[t']? = some (IxVM.V05.memberAddr rb t' (.recr rc')) := by
        have ht'_l : t' < rs.toList.length := by simpa using ht'_rs
        have hget : rs.toList[t']'ht'_l = .recr rc' :=
          Option.some.inj ((List.getElem?_eq_getElem ht'_l).symm.trans (by rwa [Array.getElem?_toList]))
        simp only [recAddrs, List.getElem?_map, List.getElem?_zipIdx, List.getElem?_eq_getElem ht'_l,
          Option.map_some, Nat.zero_add, hget]
      exact ⟨IxVM.V05.memberAddr rb t' (.recr rc'), hpeer_at, by simp [recOf, hr', hcv', ReconView.ofStore]; rfl⟩
    obtain ⟨gen, hgen, hgen_lv⟩ := G2.hLvEq.classGenRule_eq G2.hpre_lvEq
      ⟨hx12_lv.1, hx12_lv.2.1, hx12_lv.2.2.1, hx12_lv.2.2.2.1, hx12_lv.2.2.2.2⟩ hgen_recon_all.1
    have hgen_fv : gen.hasFvar = false := by rw [← hasFvar_of_exprLvEq_mrg hgen_lv]; exact hgen_recon_all.2.1
    have hgen_lb : gen.looseBVarsBounded 0 = true := by rw [← lbb_of_exprLvEq_mrg hgen_lv 0]; exact hgen_recon_all.2.2
    have hgen_lpd : gen.allLevelParamsDefined r.cv.levelParams = true := by
      rw [hrcv]
      exact hg2_lpd_all.2.2 c hc_cls x2 (by rw [List.getD_eq_getElem?_getD, hxs2, Option.getD_some]; exact List.mem_of_getElem? hx2)
        recOf (lpsR.map .param) gen (fun l hl => by obtain ⟨lp, hlp, rfl⟩ := List.mem_map.mp hl; simp [Level.allParamsDefined, hlp]) hgen
    have hgen_cr : gen.constsResolve envBare = true := by
      have hbody_j_E₀ : ∃ f₁, FamilyRecon.ruleBody (ReconView.ofStore t E₀) f₁ B.obs.flat B.obs.fop (recAddrs rb rs) R.cty
          (T.e.selfOff + j) B.obs.np rs.size B.obs.tot R.cnp T.e.ek.levels ((List.range rc.lvls.toNat).map .param)
          T.e.ek.aux T.e.ek.params (elimLevel B.obs.off) = some R.cb_r := by
        obtain ⟨f₁, hf₁⟩ := T.e.bodies_ev
        have hgo := ruleBodies_getElem?_go (List.range T.e.pInfo.nctors) T.e.bodies (hf₁ f₁ (Nat.le_refl f₁))
        have hj_nc : j < T.e.pInfo.nctors := by rw [← T.e.rules_len]; exact hj_ru
        obtain ⟨cty', np', hct', hrb'⟩ := hgo.2 j j R.cb_r (List.getElem?_range hj_nc) R.hcb
        have hcp := Option.some.inj (hct'.symm.trans R.hctor_E₀)
        injection hcp with h1 h2; subst h1; subst h2; exact ⟨f₁, hrb'⟩
      obtain ⟨f₁, hbody_E₀⟩ := hbody_j_E₀
      have hcb_cr : R.cb_r.constsResolve envBare = true := by
        refine ruleBody_constsResolve (V := ReconView.ofStore t E₀) (env := envBare)
          (fun k us v hfk hunf => ?_)
          (fun p hp => ?_)
          (fun s hs => ?_)
          (Expr.constsResolve_of_find (fun n hn => consRecsBare_find?_of_old hrecs_fresh hn) R.hcty_cr)
          hbody_E₀
        · -- `unfold` at `E₀` on `envBare`: if `k` is a new rec, it's an `.rPrj` so `unfold = some none`; else in `env`!
          rcases consRecsBare_find?_cases hfk with ⟨r', hr', rfl⟩ | hfk_old
          · exfalso
            obtain ⟨t', ht'_lt, rfl⟩ := List.mem_iff_getElem.mp hr'
            have ht' : t' < rs.size := hspec_recs_len ▸ ht'_lt
            obtain ⟨rc', hrc'⟩ := hrc_of_lt t' ht'
            obtain ⟨r'', hr'', hcv'', -⟩ := hrec_spec_at t' rc' hrc'
            have heq : spec.recs[t']'ht'_lt = r'' := Option.some.inj ((List.getElem?_eq_getElem ht'_lt).symm.trans hr'')
            rw [heq, hcv''] at hunf
            change unfoldAt t E₀ (keyOf t (IxVM.V05.memberAddr rb t' (.recr rc'))) us = some (some v) at hunf
            unfold unfoldAt at hunf
            rw [Binding.FamilyFlat.keyAddr_keyOf htwf] at hunf; dsimp only at hunf
            have hrec_E₀ : recordOf E₀ (IxVM.V05.memberAddr rb t' (.recr rc')) = some (memberProjection rb t' (.recr rc')) :=
              hfr.members t' (.recr rc') hrc'
            unfold defnAt at hunf; rw [hrec_E₀] at hunf; simp [memberProjection] at hunf
          · exact Expr.constsResolve_of_find (fun n hn => consRecsBare_find?_of_old hrecs_fresh hn)
              (hUnf_cr_E₀ k us v hfk_old hunf)
        · -- `p ∈ recAddrs rb rs` -> `Core.keyOf t p` is in `spec.recs` -> `consRecsBare_find?_mem`!
          obtain ⟨t', ht', ht'_eq⟩ := List.getElem_of_mem hp
          have ht'_rs : t' < rs.size := by simpa [recAddrs] using ht'
          obtain ⟨rc', hrc'⟩ := hrc_of_lt t' ht'_rs
          obtain ⟨r', hr', hcv', -⟩ := hrec_spec_at t' rc' hrc'
          have hp_eq : p = IxVM.V05.memberAddr rb t' (.recr rc') := by
            have ht'_l : t' < rs.toList.length := by simpa using ht'_rs
            have hget : rs.toList[t']'ht'_l = .recr rc' :=
              Option.some.inj ((List.getElem?_eq_getElem ht'_l).symm.trans (by rwa [Array.getElem?_toList]))
            rw [← ht'_eq]; simp only [recAddrs, List.getElem_map, List.getElem_zipIdx, Nat.zero_add, hget]
          rw [hp_eq]
          change (envBare.find? (Core.keyOf t (IxVM.V05.memberAddr rb t' (.recr rc')))).isSome = true
          have hnm' : r'.cv.name = Core.keyOf t (IxVM.V05.memberAddr rb t' (.recr rc')) := congrArg ConstantVal.name hcv'
          rw [← hnm']; exact consRecsBare_find?_mem (List.mem_of_getElem? hr')
        · -- `s ∈ T.e.ek.params` -> `s.constsResolve env = true` -> `s.constsResolve envBare = true`
          have hs_cr : s.constsResolve env = true := by
            cases hax : (C.cert.derivedF[c]'(derLen ▸ hc)).aux with
            | false =>
              have hpar_nil : T.e.ek.params = [] := by
                rw [← M.heF_at, shiftFlatEntry]
                have hc_lt : c < B.msB.size := by
                  have := (B.obs.flat_aux_iff c T.e.ek T.e.ek_at).mp (by rw [← M.heF_at]; exact hax)
                  have := B.obs.os_len; omega
                rw [(hroot_meta c hc_lt rc hrc).2.2.1]; rfl
              rw [hpar_nil] at hs; cases hs
            | true =>
              rw [← M.heF_at, shiftFlatEntry] at hs
              obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hs
              exact ((M.heF_params_ok hax).2 s0 hs0).2.2.2.1
          exact Expr.constsResolve_of_find (fun n hn => consRecsBare_find?_of_old hrecs_fresh hn) hs_cr
      have hRty_bare : T.e.Rty.constsResolve envBare = true :=
        Expr.constsResolve_of_find (fun n hn => consRecsBare_find?_of_old hrecs_fresh hn) hRty_cr
      have hgen_pos_cr : R.gen.constsResolve envBare = true := ruleGenPos_constsResolve hRty_bare hcb_cr R.hgen
      rw [← constsResolve_of_exprLvEq_mrg hgen_lv, Decl.invPosOf_constsResolve]; exact hgen_pos_cr
    have hgen_strip := classGenRule_stripLams_constsResolve_pw G2.hg_env_pre_bm hgty hgty_cr
      (G2.hg_env_tyD_cr c hc xs2 x2 hxs2 (List.mem_of_getElem? hx2)) hgen
    have hrhs_cr : rl.rhs.constsResolve envBare = true :=
      constsResolve_of_wrapRel (by rw [hrl_rhs]; exact wrapRel_of_exprLvEq_left R.hwrap_rule hgen_lv)
        (hrl_rhs ▸ R.hlet_rhs)
        (by rw [hrl_rhs, invPosOf, Expr.hasFvar_instantiateLevelParams]; exact R.hrhs_fv)
        hgen_cr
    have hrhs_lpd : rl.rhs.allLevelParamsDefined r.cv.levelParams = true := by
      rw [hrl_rhs, hrcv, Decl.invPosOf_allLevelParamsDefined]
      exact R.hrhs_lpd.symm ▸ (by rw [Decl.recLevelParams_length B.obs.off_le])
    have hrule_ctor_ok : Ix.Kernel.RuleCtorOk env.find? r.cv r.majorIdx r.numRecParams rl := by
      have hnmC_j : R.cvC.name = Core.keyOf t (Core.cprjAddr T.e.pInfo.blk T.e.pInfo.idx j) :=
        Core.WhnfAux.name_of_find R.hfindC
      refine ⟨R.cvC, by rw [hrl_ctor, hrl_cp, hrl_nf, hnmC_j]; exact R.hfindC,
        fun hpl => ?_, fun lvls pins hnst => ?_, ?_, by rw [hrl_cp, hrl_nf]; exact (hclsD c rc hrc j _ hru).hctor_teleOk⟩
      · -- `rl.fire = .plain` -> `c < B.msB.size` -> `recRulePlain_of_wrapConsEqObs`
        have hc_lt : c < B.msB.size := by
          by_contra hge; rw [hrl_fire] at hpl; simp only [hge, ↓reduceIte] at hpl; cases hpl
        have hrm := hroot_meta c hc_lt rc hrc
        have hI_nw : wrapAt t E₀ (Core.keyOf t T.e.paddr) = some none :=
          wrapAt_ind_none htwf T.hcm₀ T.hcm_info
        have hmaj := recTypeAt_aux_false_major T.e.ek_at (T.e.ek_addr.symm ▸ T.hpInfo_Ec)
          (by rw [← M.heF_at]; exact hrm.2.1) T.hRty_Ec
          (fun e0 prim paramDoms rest h0 hpr hcd =>
            (G2.hAlign.prim_paramDoms e0 prim _ paramDoms rest h0 hpr rfl hcd).1)
          (fun selfAfter idxRaw rest hpS hcolI => by
            set hEc := G2.hAlign.entry c (B.obs.flat_len ▸ hc)
            have hek_e : hEc.ek = T.e.ek := Option.some.inj (hEc.ek_at.symm.trans T.e.ek_at)
            have hind_e : hEc.indD = T.e.pInfo := Option.some.inj (Option.some.inj (hEc.ind_at.symm.trans (hek_e ▸ T.e.ek_addr.symm ▸ T.hpInfo_Ec)))
            obtain ⟨after', idxBs, idxRest, hpS', hst'⟩ := hEc.former_after
            rw [hek_e] at hpS'
            rw [hind_e] at hpS' hst'
            have ha_eq : after' = selfAfter := Option.some.inj (hpS'.symm.trans hpS); subst ha_eq
            have hcd' := Decl.collectDoms_of_stripPis (V := V) (f := B.f) T.e.pInfo.ni hst'
            have heq := Option.some.inj (hcolI.symm.trans hcd')
            have hfst : idxRaw = idxBs.map Prod.fst := congrArg Prod.fst heq
            rw [hfst, List.length_map, Ix.Kernel.Expr.stripPis_length _ hst'])
          (fun fop' minDoms' hfop' hmin' => by
            have hfop_eq : fop' = B.obs.fop := Option.some.inj (hfop'.symm.trans B.hfop_Ec); subst hfop_eq
            have h1 := (Decl.allMinors_spec B.obs.flat G2.g_recon.ctors 0 0
              G2.hAlign.g_ctors_len (fun i ei cs hei hcs => by
                have hi : i < B.obs.flat.length := (List.getElem?_eq_some_iff.mp hei).1
                set hEi := G2.hAlign.entry i hi
                have hei_eq : ei = hEi.ek := Option.some.inj (hei.symm.trans hEi.ek_at)
                have hcs_eq : cs = hEi.cs := Option.some.inj (hcs.symm.trans hEi.ctors_at)
                subst hei_eq hcs_eq
                exact ⟨hEi.indD, hEi.ind_at, hEi.ctors_len.symm⟩) hmin').1
            exact h1.trans G2.hg_recon_ctors_sum)
        have hnp_eq : R.nPc = B.obs.np := R.hnPc_eq.trans hrm.2.2.2.2.2.1
        rw [hrcv, hrP, hmI, hrl_cp, hnp_eq]
        refine Decl.recRulePlain_of_wrapConsEqObs (by omega) (by omega) hI_nw T.e.Rty_wrap
          (by rw [B.obs.flat_len, T.e.ek_addr] at hmaj; exact hmaj)
          (by rw [M.hek_lvls_inv, hrm.2.2.2.1, (C.hctor_lpd c rc hrc j _ hru).1, ← T.hcvM_lps, hrm.2.2.2.2.1])
      · have hc_ge : ¬ (c < B.msB.size) := by
          intro hlt; rw [hrl_fire] at hnst; simp only [hlt, ↓reduceIte] at hnst; cases hnst
        rw [hrl_fire] at hnst; simp only [hc_ge, ↓reduceIte] at hnst; injection hnst with _ hpins_eq; subst hpins_eq
        rw [hrl_cp, R.hnPc_eq, List.length_map, List.length_map, List.length_take, T.e.maj_args_len]
        exact Nat.min_eq_left (Nat.le_add_right _ _)
      · rw [hrl_fire]; split <;> intro h <;> cases h
    refine ⟨x2, rl, gen, hx2, hrl, hrl_ctor.trans (by rw [hcv2]), hrl_nf.trans hnF2.symm,
      by rw [hrcv]; exact hgen, hgen_lb, hgen_fv,
      Or.inr ⟨hgen_lpd, hgen_cr, by rw [hrP, ← G2.hg_env_pre_len]; exact hgen_strip,
        by rw [hrl_rhs, Decl.invPosOf_hasFvar]; exact R.hrhs_fv,
        by rw [hrl_rhs, Decl.invPosOf_looseBVarsBounded]; exact R.hrhs_lb,
        hrhs_lpd, hrhs_cr,
        by rw [hrl_rhs]; exact wrapRel_of_exprLvEq_left R.hwrap_rule hgen_lv,
        hrl_rhs ▸ R.hlet_rhs, ⟨rl.rhs, hrl_rhs ▸ R.hannot_rhs⟩⟩,
      hrule_ctor_ok,
      (fun hk => by rw [hrl_k] at hk; cases hk),
      (fun heta => by rw [← hrl_eta]; exact heta),
      fun hm => by
        have hc_lt : c < B.msB.size := by
          by_contra hge; rw [hci2_mem] at hm; simp only [hge, ↓reduceIte] at hm; cases hm
        rw [hrl_fire]; simp only [hc_lt, ↓reduceIte],
      fun hn => by
        have hc_ge : ¬ (c < B.msB.size) := by
          intro hlt; rw [hci2_mem] at hn; simp only [hlt, ↓reduceIte] at hn; cases hn
        right
        refine ⟨T.e.maj_lvls.map (invPosLevel lpsR),
          (((T.e.maj_args.take T.e.pInfo.np).map (Expr.lowerBVars T.e.pInfo.ni 0)).map (invPosOf lpsR)),
          by rw [hrl_fire]; simp only [hc_ge, ↓reduceIte]; rfl, ?_⟩
        have hnf := Decl.nested_fire_of_rec_major_pins (env := env) (lpsR := lpsR)
          (by rw [Decl.recLevelParams_length B.obs.off_le]; exact T.e.ty_lvls)
          T.hty_cr T.e.maj_strip T.e.maj_fn T.e.maj_args_eq T.e.maj_args_len T.e.maj_args_drop
          (fun P hP => (T.e.maj_pins_noLoose P hP).1)
          (fun P hP => by
            obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hP
            have hQ_fv_lb : Q.hasFvar = false ∧ Q.looseBVarsBounded (B.obs.np + rs.size + B.obs.tot + T.e.pInfo.ni) = true := by
              have hdom := hasFvar_lbb_stripPis 0 T.e.ty_hasFvar T.e.ty_loose T.e.maj_strip
              simp only [Nat.zero_add, Expr.hasFvar, Expr.looseBVarsBounded, Bool.or_eq_false_iff, Bool.and_eq_true] at hdom
              have hQ_in : Q ∈ T.e.maj_dom.getAppArgs := by
                rw [T.e.maj_args_eq]; exact List.mem_of_mem_take hQ
              exact hasFvar_lbb_getAppArgs hdom.1.1 hdom.2.1 Q hQ_in
            simpa only [Nat.zero_add] using
              lowerBVars_hasFvar_lbb (ni := T.e.pInfo.ni) (rP := B.obs.np + rs.size + B.obs.tot) 0
                (T.e.maj_pins_noLoose Q hQ).1 hQ_fv_lb.1 (by simpa only [Nat.zero_add] using hQ_fv_lb.2))
        rw [hrcv, hrP, hmI]
        refine ⟨hnf.1, hnf.2.2.1, hnf.2.2.2.1, ?_⟩
        obtain ⟨pre', dom', body', bm', hst', hfn', hargs'⟩ := hnf.2.2.2.2
        exact ⟨pre', dom', body', bm', Core.keyOf t T.e.paddr, hst', hfn', by simpa only [Nat.add_sub_cancel_left] using hargs'⟩⟩
  -- Finally assemble `UniformRecsProof` and `ModeledRecsGenBundle`!
  have hproof : UniformRecsProof rulesJW env spec (consRecs spec.recs env) w := {
    k_pos := hspec_mems_len.symm ▸ B.obs.msB_pos,
    recs_nodup := hrecs_nodup,
    recs_fresh := hrecs_fresh,
    recs_notReserved := fun r hr => by
      obtain ⟨c, hc_lt, rfl⟩ := List.mem_iff_getElem.mp hr
      have hc : c < rs.size := hspec_recs_len ▸ hc_lt
      obtain ⟨rc, hrc⟩ := hrc_of_lt c hc
      obtain ⟨r', hr', hcv', -⟩ := hrec_spec_at c rc hrc
      have heq : spec.recs[c]'hc_lt = r' := Option.some.inj ((List.getElem?_eq_getElem hc_lt).symm.trans hr')
      rw [heq, hcv']; exact (B.obs.no_role c rc hrc).2.2.1,
    recs_notProjShape := fun r hr => by
      obtain ⟨c, hc_lt, rfl⟩ := List.mem_iff_getElem.mp hr
      have hc : c < rs.size := hspec_recs_len ▸ hc_lt
      obtain ⟨rc, hrc⟩ := hrc_of_lt c hc
      obtain ⟨r', hr', hcv', -⟩ := hrec_spec_at c rc hrc
      have heq : spec.recs[c]'hc_lt = r' := Option.some.inj ((List.getElem?_eq_getElem hc_lt).symm.trans hr')
      rw [heq, hcv']; exact (B.obs.no_role c rc hrc).2.2.2.1,
    recs_noOldTables := fun r hr _ _ _ _ => by
      obtain ⟨c, hc_lt, rfl⟩ := List.mem_iff_getElem.mp hr
      have hc : c < rs.size := hspec_recs_len ▸ hc_lt
      obtain ⟨rc, hrc⟩ := hrc_of_lt c hc
      obtain ⟨r', hr', hcv', -⟩ := hrec_spec_at c rc hrc
      have heq : spec.recs[c]'hc_lt = r' := Option.some.inj ((List.getElem?_eq_getElem hc_lt).symm.trans hr')
      rw [heq, hcv']; exact key_ne_projTableName_of_isBaseKey (B.obs.no_role c rc hrc).2.2.2.2,
    member_lps := fun mem hmem => by
      obtain ⟨m, hm_lt, rfl⟩ := List.mem_iff_getElem.mp hmem
      have hm : m < B.msB.size := hspec_mems_len ▸ hm_lt
      obtain ⟨rc, hrc⟩ := hrc_of_lt m (Nat.lt_of_lt_of_le hm B.obs.msB_le_rs)
      obtain ⟨mem', hmem', hcv', -⟩ := hmem_at m hm rc hrc
      have heq : spec.members[m]'hm_lt = mem' := Option.some.inj ((List.getElem?_eq_getElem hm_lt).symm.trans hmem')
      rw [heq, hcv']; exact (hroot_meta m hm rc hrc).2.2.2.2.1,
    members_stored := fun m hm => by
      have hm_msB : m < B.msB.size := hspec_mems_len ▸ hm
      obtain ⟨rc, hrc⟩ := hrc_of_lt m (Nat.lt_of_lt_of_le hm_msB B.obs.msB_le_rs)
      obtain ⟨mem, hmem, hcv, hcaps, _, hclen, hctors⟩ := hmem_at m hm_msB rc hrc
      set T := B.entries m rc hrc
      set M := hmeta m rc hrc
      have hrm := hroot_meta m hm_msB rc hrc
      obtain ⟨cvM', capsM', _, _, _, hfM', hnqM', -⟩ := C.cert.member_syn m hm_msB
      have hfM_T : env.find? (Core.keyOf t (Core.iprjAddr B.ib m)) = some (.indInfo T.cvM T.capsM) := by
        rw [← hrm.1]; exact T.hfindM
      have hnm_T : T.cvM.name = Core.keyOf t (Core.iprjAddr B.ib m) := Core.WhnfAux.name_of_find hfM_T
      -- `T.capsM.all = spec.memberNames`: from `hC.indBlocks.nonBasisBlocks` (or basis check)
      have hall_eq : T.capsM.all = spec.memberNames := by
        cases hres : Ix.Kernel.reservedBasisNames.contains (Core.keyOf t (Core.iprjAddr B.ib m)) with
        | true =>
          have hmem_res := List.mem_of_elem_eq_true hres
          have hrole_b := List.all_eq_true.mp reservedBasisNames_role_mrg _ hmem_res
          obtain ⟨r, hr_ord, hr_eq⟩ : ∃ r ∈ TableInhabit.basisRoleOrder, Core.keyOf t (Core.iprjAddr B.ib m) = .role r := by
            cases hk : Core.keyOf t (Core.iprjAddr B.ib m) with
            | role r => rw [hk] at hrole_b; exact ⟨r, List.mem_of_elem_eq_true hrole_b, rfl⟩
            | id _ | aux _ _ => rw [hk] at hrole_b; cases hrole_b
          obtain ⟨ab, cb_st, _, hkb, hcb_st⟩ := basisRole_in_basisStore_mr htwf hpin hr_ord
          have ha_eq : Core.iprjAddr B.ib m = ab := Core.keyOf_inj htwf (hr_eq.trans hkb.symm)
          have hcm_ab : recordOf Ec ab = some T.cm := by rw [← ha_eq, ← hrm.1]; exact T.hcmEc
          have hcm_cb : T.cm = cb_st := Option.some.inj (hcm_ab.symm.trans (hEc_bas ab cb_st hcb_st))
          obtain ⟨ci_b, hf_b, ⟨kind, hmem_k⟩⟩ := StoreInhabit.basisEnv_find hr_ord
          have hname_b : ci_b.name = .role r := Core.WhnfAux.name_of_find hf_b
          have hf_e : env.find? (.role r) = some ci_b := by
            rw [← hname_b]; exact Ix.Cert.AcceptedKeys.find?_name_of_nodup hnd ci_b (hpins kind ci_b hmem_k)
          have hfM_r : env.find? (.role r) = some (.indInfo T.cvM T.capsM) := by rw [← hr_eq]; exact hfM_T
          have hci_eq : ci_b = .indInfo T.cvM T.capsM := Option.some.inj (hf_e.symm.trans hfM_r)
          obtain ⟨hmb, _⟩ := basisEnv_find_mem (hci_eq ▸ hf_b)
          have hcaps_sing : T.capsM.all = [Core.keyOf t (Core.iprjAddr B.ib m)] := by
            have h2 := List.all_eq_true.mp basisEnv_ind_all_sing_mrg (.indInfo T.cvM T.capsM) hmb
            simp only [Bool.or_eq_true, beq_iff_eq] at h2
            rcases h2 with hq | hall
            · exact absurd (hnm_T.symm.trans hq) hnqM'
            · rw [hall, hnm_T]
          have hmem_cb : (ab, cb_st) ∈ StoreInhabit.basisRows := StoreInhabit.store_record_inv hcb_st
          have hm0 : m = 0 := by
            have h0 := beq_iff_eq.mp (by
              have h2 := List.all_eq_true.mp basisRows_iprj_idx0_mrg (ab, cb_st) hmem_cb
              rw [← hcm_cb, T.hcm_info] at h2; exact h2)
            rw [← T.hidx_eq, hrm.2.2.2.2.2.2.2.2] at h0; exact h0
          have hcb_in_bas : ∃ cb_b, recordOf StoreInhabit.basisStore B.ib = some cb_b := by
            have h2 := List.all_eq_true.mp basisRows_iprj_blk_in_mrg (ab, cb_st) hmem_cb
            rw [← hcm_cb, T.hcm_info] at h2
            rw [List.any_eq_true] at h2
            obtain ⟨⟨q1, q2⟩, hq_mem, hq_eq⟩ := h2
            have hq1 : q1 = B.ib := (beq_iff_eq.mp hq_eq).trans (T.hblk_eq.symm.trans hrm.2.2.2.2.2.2.2.1)
            subst hq1
            exact ⟨q2, StoreInhabit.store_record_of_mem hq_mem⟩
          obtain ⟨cb_b, hcb_b⟩ := hcb_in_bas
          have hcb_eq : cb_b = B.cib := Option.some.inj ((hEc_bas B.ib cb_b hcb_b).symm.trans B.hcibEc); subst cb_b
          have hmem_cib : (B.ib, B.cib) ∈ StoreInhabit.basisRows := StoreInhabit.store_record_inv hcb_b
          have hsz1 : B.msB.size = 1 := by
            have h2 := List.all_eq_true.mp basisRows_muts_sz1_mrg (B.ib, B.cib) hmem_cib
            rw [B.hmsB] at h2; exact beq_iff_eq.mp h2
          rw [hcaps_sing, hm0, hspec_mnames, hsz1]; rfl
        | false =>
          have hcm_at : Ix.Cert.recordAt Ec (Core.iprjAddr B.ib m) = some T.cm := by
            rw [← hrm.1]; exact hst.runRecord T.e.paddr T.cm T.hcm₀
          obtain ⟨indm, hmsBm, -⟩ := C.cert.ms_indc m hm_msB
          obtain ⟨cb', ms', ak_nb, hcb'_at, hcb'_muts, hak_pos, hak_le, _, hpref, hmems, -⟩ :=
            hC.indBlocks.nonBasisBlocks hfM_T hres hcm_at T.hcm_info
          have hcb'_eq : cb' = B.cib := Option.some.inj
            (((Typing.recordOf_eq_recordAt_of_decoded hst.decoded _).trans hcb'_at).symm.trans
              (by rw [← T.hblk_eq, hrm.2.2.2.2.2.2.2.1]; exact B.hcibEc))
          subst cb'
          have hms'_eq : ms' = B.msB := Ixon.ConstantInfo.muts.inj (hcb'_muts.symm.trans B.hmsB)
          subst ms'
          have hak_eq : ak_nb = B.msB.size := by
            apply Nat.le_antisymm hak_le
            by_contra hlt
            have h1 : ak_nb < B.msB.size := Nat.lt_of_not_ge hlt
            obtain ⟨ind_a, hind_a, -⟩ := C.cert.ms_indc ak_nb h1
            have := (hpref ak_nb h1).mp ⟨ind_a, hind_a⟩; omega
          subst hak_eq
          obtain ⟨⟨cvM', capsM', hfM'', hM_all, -⟩, -⟩ := hmems m hm_msB indm hmsBm
          have hcaps_eq : T.capsM = capsM' :=
            (ConstantInfo.indInfo.inj (Option.some.inj
              (hfM_T.symm.trans (by rw [← T.hblk_eq, hrm.2.2.2.2.2.2.2.1] at hfM''; exact hfM'')))).2
          have hblk_m : T.ip.block = B.ib := T.hblk_eq.symm.trans hrm.2.2.2.2.2.2.2.1
          rw [hcaps_eq, hM_all, hspec_mnames]; simp only [hblk_m]
      refine ⟨mem, hmem, by rw [hcv, hnm_T]; exact hnqM', hcaps ▸ hall_eq,
        by rw [hcaps, M.hcaps_nparams, hrm.2.2.2.2.2.1], ?_,
        by rw [hcv, hcaps, hnm_T]; exact hfM_T, fun cs hcs => ?_⟩
      · refine List.ext_getElem (by rw [hcaps, M.hcaps_ctors_len, ← T.e.rules_len, ← hclen, List.length_map])
          fun j h1 h2 => ?_
        have hj : j < rc.rules.size := by simpa [hclen] using h2
        have hru : rc.rules[j]? = some (rc.rules[j]'hj) := Array.getElem?_eq_getElem hj
        obtain ⟨cs, hcs, hcs_cv, -⟩ := hctors j _ hru
        have hget_cs : mem.ctors[j]'(by simpa using h2) = cs := Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hcs)
        have hget_cap : mem.caps.ctors[j]'h1 = Core.keyOf t (Core.cprjAddr T.e.pInfo.blk T.e.pInfo.idx j) := by
          have h3 := M.hcaps_ctors_at j (by rw [← T.e.rules_len]; exact hj)
          rwa [← hcaps, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at h3
        rw [hget_cap, List.getElem_map, hget_cs, hcs_cv]
        exact (Core.WhnfAux.name_of_find (T.hrule_typed j _ hru).hfindC).symm
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hcs
        have hj_ru : j < rc.rules.size := hclen ▸ hj
        have hru : rc.rules[j]? = some (rc.rules[j]'hj_ru) := Array.getElem?_eq_getElem hj_ru
        obtain ⟨cs', hcs', hcs_cv, hcs_nf⟩ := hctors j _ hru
        have heq : mem.ctors[j]'hj = cs' := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hcs')
        rw [heq, hcs_cv, hcs_nf]
        set R := T.hrule_typed j _ hru
        have hnmC : R.cvC.name = Core.keyOf t (Core.cprjAddr T.e.pInfo.blk T.e.pInfo.idx j) :=
          Core.WhnfAux.name_of_find R.hfindC
        have hfC' := R.hfindC
        rw [R.hnPc_eq, hrm.2.2.2.2.2.1, ← hnmC] at hfC'
        dsimp only [spec]; exact hfC',
    memberSynTys_len := by simp [w, memberSynTys],
    member_syn_ok := fun m hm => by
      have hm_msB : m < B.msB.size := hspec_mems_len ▸ hm
      obtain ⟨rc, hrc⟩ := hrc_of_lt m (Nat.lt_of_lt_of_le hm_msB B.obs.msB_le_rs)
      obtain ⟨mem, hmem, hcv, _, hni, _⟩ := hmem_at m hm_msB rc hrc
      have hrm := hroot_meta m hm_msB rc hrc
      obtain ⟨cvM', capsM', bs', s', _, hfM', _, hst', hs', -⟩ := C.cert.member_syn m hm_msB
      have hfM_T : env.find? (Core.keyOf t (Core.iprjAddr B.ib m)) = some (.indInfo (B.entries m rc hrc).cvM (B.entries m rc hrc).capsM) :=
        hrm.1 ▸ (B.entries m rc hrc).hfindM
      obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj (Option.some.inj (hfM'.symm.trans hfM_T))
      exact ⟨mem, mem.cv.type, bs', s', hmem, by simp [w, memberSynTys, hmem],
        by dsimp only [spec]; rw [hcv, hni, hrm.2.2.2.2.2.2.1, ← C.hnp_eq]; exact hst', hs', Or.inl rfl⟩,
    g_nP := G2.hg_env_nP,
    g_params_len := G2.hg_env_params ▸ C.cert.fvsP_len.trans C.hnp_eq,
    g_params_open := fun syn0 hsyn0 => by
      obtain ⟨rc0, hrc0⟩ := hrc_of_lt 0 (Nat.lt_of_lt_of_le B.obs.msB_pos B.obs.msB_le_rs)
      obtain ⟨mem0, hmem0, hcv0, -⟩ := hmem_at 0 B.obs.msB_pos rc0 hrc0
      have hsyn_eq : syn0 = (B.entries 0 rc0 hrc0).cvM.type := by
        simp only [w, memberSynTys, List.getElem?_map, hmem0, Option.map_some, Option.some.injEq] at hsyn0
        rw [← hsyn0, hcv0]
      have hf0 : env.find? (Core.keyOf t (Core.iprjAddr B.ib 0)) =
          some (.indInfo (B.entries 0 rc0 hrc0).cvM (B.entries 0 rc0 hrc0).capsM) :=
        (hroot_meta 0 B.obs.msB_pos rc0 hrc0).1 ▸ (B.entries 0 rc0 hrc0).hfindM
      rw [hsyn_eq, G2.hg_env_params]
      simpa only [C.hnp_eq] using C.cert.fvsP_open _ _ hf0,
    g_pre := G2.hg_env_pre,
    g_cls_ge := by rw [hspec_mems_len, G2.hg_env_cls_len]; exact B.obs.msB_le_rs,
    recs_len := hspec_recs_len.trans G2.hg_env_cls_len.symm,
    cvRis_len := by simp [w, hspec_recs_len, G2.hg_env_cls_len],
    g_ctors_len := G2.hg_env_ctors_len.trans G2.hg_env_cls_len.symm,
    g_formerTys_len := G2.hg_env_formerTys_len.trans G2.hg_env_cls_len.symm,
    motive_slots := fun c hc => by
      rw [G2.hg_env_slots]
      exact Decl.buildFlatSlots_motive_slots G2.g_recon.cls G2.g_env.ctors c (G2.hLvEq.cls_len ▸ hc),
    motive_count := by
      rw [G2.hg_env_slots, ← G2.hLvEq.cls_len]
      exact Decl.buildFlatSlots_motive_count G2.g_recon.cls G2.g_env.ctors,
    minor_slots := fun c hc => by
      rw [G2.hg_env_slots]
      exact Decl.buildFlatSlots_minor_slots
        (G2.hg_env_ctors_len.trans (G2.hLvEq.cls_len.trans G2.hg_env_cls_len).symm)
        (fun c' hc' => hctors_nodup c' (G2.hLvEq.cls_len ▸ hc')) c (G2.hLvEq.cls_len ▸ hc),
    minor_count := by rw [G2.hg_env_slots]; exact Decl.buildFlatSlots_minor_count G2.g_recon.cls G2.g_env.ctors,
    member_classes := fun c hc_mem => by
      have hc_msB : c < B.msB.size := hspec_mems_len ▸ hc_mem
      obtain ⟨rc, hrc⟩ := hrc_of_lt c (Nat.lt_of_lt_of_le hc_msB B.obs.msB_le_rs)
      obtain ⟨mem, hmem, hcv, _, hni, hclen, hctors⟩ := hmem_at c hc_msB rc hrc
      obtain ⟨ci2, hci2, hci2_ind, hci2_lvls, hci2_nPc, hci2_nIdx, hci2_mem, hci2_ds, hci2_clen, hci2_cat, hft2⟩ := G2.hcls_env_at c rc hrc
      have hrm := hroot_meta c hc_msB rc hrc
      set T := B.entries c rc hrc
      have hinst_self : T.cvM.type.instantiateLevelParams T.cvM.levelParams (C.cert.derivedF[c]'(derLen ▸ Nat.lt_of_lt_of_le hc_msB B.obs.msB_le_rs)).levels = T.cvM.type := by
        rw [hrm.2.2.2.1, hrm.2.2.2.2.1, Ix.Kernel.Expr.instantiateLevelParams_self]
      refine ⟨mem, mem.cv.type, ci2, hmem, by simp [w, memberSynTys, hmem], hci2,
        by rw [hci2_mem]; simp only [hc_msB, ↓reduceIte], hci2_ind.trans (by rw [hcv]; exact (Core.WhnfAux.name_of_find T.hfindM).symm),
        hci2_lvls.trans hrm.2.2.2.1, by rw [hci2_ds, hrm.2.1, G2.hg_env_params]; rfl,
        hci2_nPc.trans hrm.2.2.2.2.2.1, hci2_nIdx.trans hni.symm, ?_, by rw [hft2, hinst_self, hcv]⟩
      refine List.ext_getElem (by rw [hci2_clen, ← hclen, List.length_map]) fun j h1 h2 => ?_
      have hj : j < rc.rules.size := hci2_clen ▸ h1
      have hru : rc.rules[j]? = some (rc.rules[j]'hj) := Array.getElem?_eq_getElem hj
      obtain ⟨cs, hcs, hcs_cv, hcs_nf⟩ := hctors j _ hru
      have hget1 : ci2.ctors[j]'h1 = ((T.hrule_typed j _ hru).cvC, (T.hrule_typed j _ hru).nFj) :=
        Option.some.inj ((List.getElem?_eq_getElem h1).symm.trans (hci2_cat j _ hru))
      have hget2 : mem.ctors[j]'(by simpa using h2) = cs := Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hcs)
      rw [hget1, List.getElem_map, hget2, hcs_cv, hcs_nf],
    aux_classes := haux_classes,
    aux_seeds := fun c hc_ge hc_lt => by
      have hc : c < rs.size := G2.hg_env_cls_len ▸ hc_lt
      have hc_ge_msB : B.msB.size ≤ c := hspec_mems_len ▸ hc_ge
      obtain ⟨rc, hrc⟩ := hrc_of_lt c hc
      set T := B.entries c rc hrc
      obtain ⟨ci2, hci2, hci2_ind, -⟩ := G2.hcls_env_at c rc hrc
      have hci1_eq : Classical.choose (G1.hcls_env_at c rc hrc) = ci2 := by
        have h1 := (Classical.choose_spec (G1.hcls_env_at c rc hrc)).1
        exact Option.some.inj (((congrArg (·[c]?) hG12_cls).symm.trans h1).symm.trans hci2)
      obtain ⟨pArgs, grpNames, cIdxs, instTys, grpClsRel, cLoc, hne, hnm, hnq, hllen,
        hpLen, hpOk, hdsLen, hdsBack, hgrpNd, hgrpIff, hcLen, hiLen, hcLocLt, hcLocInd,
        hrelC, hinf0, hmemAll, _, _⟩ := haux_cert_all c hc_ge_msB rc hrc
      rw [hci1_eq] at hnm hnq hllen hdsLen hdsBack hcLocInd hinf0 hmemAll
      refine ⟨ci2, T.cvM, T.capsM, C.cert.holes0, pArgs, grpNames, cIdxs, instTys, grpClsRel, cLoc,
        hci2, hci2_ind.symm ▸ T.hfindM, hnq, hnm, hne, hllen,
        C.cert.holes0_len.trans hspec_mems_len.symm,
        fun m' hm' => by
          obtain ⟨synM, instM, h1, h2, h3, -⟩ := hholes0_ok m' hm'
          exact ⟨synM, instM, h1, G2.hg_env_params.symm ▸ h2, h3⟩,
        hpLen, by rw [← hG12_params]; exact hpOk, hdsLen,
        by simpa only [w, rootMemberTargets, ← hG12_params] using hdsBack,
        hgrpNd, hgrpIff, hcLen, hiLen, hcLocLt, hcLocInd, hrelC, hinf0, fun cL hcL => ?_⟩
      have hdisj_cL : spec.memberNames.contains (grpNames.getD cL default) = false := by
        have hmem_g : grpNames.getD cL default ∈ grpNames := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcL, Option.getD_some]
          exact List.getElem_mem hcL
        exact (henv_ind_disj ci2.ind T.cvM T.capsM (hci2_ind.symm ▸ T.hfindM) hnm _ ((hgrpIff _).mp hmem_g)).1
      simpa only [w, rootMemberTargets, ← hG12_params] using
        recPosContMem_change_root_ctors hG12_cls hG12_params hG12_aux_ctors hmem_ind_G1
          (fun C_k cvC capsC hf hnm' x hx => (henv_ind_disj C_k cvC capsC hf hnm' x hx).1)
          rfl hdisj_cL (hmemAll cL hcL),
    ctors_ok := hctors_ok,
    elim_ok := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp B.obs.off_le with h0 | h1
      · left
        refine ⟨by simp [spec, h0], by rw [G2.hg_env_elim, Decl.invPosLevel_elimLevel B.obs.off_le, h0]; rfl,
          fun r hr => ?_⟩
        obtain ⟨c, hc_lt, rfl⟩ := List.mem_iff_getElem.mp hr
        have hc : c < rs.size := hspec_recs_len ▸ hc_lt
        obtain ⟨rc, hrc⟩ := hrc_of_lt c hc
        obtain ⟨r', hr', hcv', -⟩ := hrec_spec_at c rc hrc
        have heq : spec.recs[c]'hc_lt = r' := Option.some.inj ((List.getElem?_eq_getElem hc_lt).symm.trans hr')
        rw [heq, hcv']; simp [lpsR, recLevelParams, h0, spec]
      · right
        refine ⟨by simp [spec, h1], B.obs.bnl, by simp [w, h1], by simp [spec],
          by rw [G2.hg_env_elim, Decl.invPosLevel_elimLevel B.obs.off_le, h1]; rfl,
          fun r hr => ?_, fun ⟨φ, hφ⟩ => ?_⟩
        · obtain ⟨c, hc_lt, rfl⟩ := List.mem_iff_getElem.mp hr
          have hc : c < rs.size := hspec_recs_len ▸ hc_lt
          obtain ⟨rc, hrc⟩ := hrc_of_lt c hc
          obtain ⟨r', hr', hcv', -⟩ := hrec_spec_at c rc hrc
          have heq : spec.recs[c]'hc_lt = r' := Option.some.inj ((List.getElem?_eq_getElem hc_lt).symm.trans hr')
          rw [heq, hcv']; simp [lpsR, recLevelParams, h1, spec]
        · exfalso
          have hef : CoreEnvFacts ⟨Ec, env, t, lim⟩ :=
            Decl.FoldStoreInv.toCoreEnvFacts (c := ⟨Ec, env, t, lim⟩) hC.foldStore hC.tableWf hC.companions
          have hne := off_one_implies_resSort_ne_zero hH B.hcib₀ B.hmsB hef hC.loads
            (CoreGood.ofRaw (hst.good env lim) (fun _ _ => trivial))
            (fun hf => hC.indBlocks.ind_pos_lps hf) C.cert B.obs.cbi_obs h1 φ
          exact hne hφ,
    recs_ok := hrecs_ok,
    env_eq := rfl }
  exact ⟨{
    spec := spec, w := w, hproof := hproof, hrecs_len := hspec_recs_len,
    hrec_at := fun k rc hrc => by
      obtain ⟨r, hr, hcv, hraw, hrP, hmI, hrlen, hrules⟩ := hrec_spec_at k rc hrc
      refine ⟨r, hr, hcv, hraw, hrP, hmI, hrlen, fun j ru hru => ?_⟩
      obtain ⟨rl, hrl, h1, h2, h3, _, h4, h5, h6⟩ := hrules j ru hru
      exact ⟨rl, hrl, h1, h2, h3, h4, h5, h6, (hclsD k rc hrc j ru hru).hctor_piRes⟩ }⟩

end IxVM.Refinement.Assembly
