import IxVM_A_Refinement.Ordinary.RecsBuilderEq
import IxVM_A_Refinement.Ordinary.FamilyRefs
import IxVM_A_Refinement.StatementRel.LoadedReadsCanonRec
import IxVM_A_Refinement.Ingress.CanonicalRawAnnotation
import IxVM_A_Refinement.Claim.RefSafety
import IxVM_A_Refinement.Decl.NativeRec
import IxVM_A_Refinement.Roles.Steps

/-! # Stage 4 Residual Closures (`Stage4Closure`)

Discharges all Stage 4 residual obligations for `OrdinaryStageHooks.lean`:

1. **Section 1 (`canonRecAnnPin` & per-slot `ScopedRecSlotFacts` / `ScopedHeaderFacts` closure)**:
   - `RecCanonMatch`, `canonRecAnnPin`, `canonRecAnnPin_sound`, `recTypes_injective_of_classRead`,
     `canonRecAnnPin_eq_at`, `recsOracle_canonRecAnnPin_eq_at`.
   - `read_recParam_bounds`, `get_ci_rprj_canon_tmExact`, `scopedRecSlot_header_closure`.
2. **Section 2 (`wrap_rel` arm `form = 2` for `StoredRecsRun`)**:
   - `WrapAtFuel`, `WrapBindersFuel`, `WrapSpineFuel`, `leanBinders_of_wrapBindersFuel`,
     `leanAt_of_wrapAtFuel`, `leanSpine_of_wrapSpineFuel`, `leanRecEq_of_wrapRel`,
     `auxMajorRead_of_wrapBindersFuel`, `WrapRelLean`, `wrap_rel_any_mode_spec`.
3. **Section 3 (Targeted Stage 4 glue lemmas)**:
   - `infer_targetAbs_of_env₁`, `infer_targetAbs_env_ctors` (`hnfs` / `classesNfs`).
   - `targetCanonParams_eq_of_eraseFVarTys`, `targetParamsDefEq_of_eraseFVarTys`,
     `targetK53_of_eraseFVarTys`, `nestCtorNf_node_agree` (`classesCtors`).
   - `posOfClassGen`, `posOf_classGenRecTy`, `posOf_classGenRule`, `resetMeta_eq_of_posOf_perm`
     (`classRecTysOk` / `classRecsRulesOk` under `delta = 1`).
   - `infer_mkAppN_telescope`, `infer_mkAppN_fvar_unique`, `typeSortPW_motive_app`,
     `infer_classGenRule_opened` (`classRecsRulesOk_of_genRules`).
4. **Section 4 (Item 1 & Item 4 closures)**:
   - `recs_primary_target_order`, `classRecTysOk_length`, `classRecsRulesOk_length`,
     `es_length_eq_out_length`.
   - `minors_count_of_classesCtors`, `classFormerTys_exists`, `prefixBinders_exists`.
   - `scopedMajor_member_levels_delta`, `scopedMajor_aux_pins_length`.
   - `blockCapsAt_ruleK_false_of_not_unit_prop'`, `consBlockInds_find?_at'`,
     `consBlockCtors_find?_of_not_mem'`, `consBlockCtors_find?_ctor'`,
     `recRuleKOf_false_of_ctor_target'`, `recRuleKOf_member_ctors_false`.
   - `storedRecShape_of_slots`, `storedRecSlot_closure_zeta`, `storedRecSlot_closure_wrap`,
     `storedRecSlot_closure`.
5. **Section 5 (Item 7 closures: `husedRecLogic` & `hauxTargetAgree`)**:
   - `not_outsideLogicAt_of_sourceSafe`, `usedRecLogic_of_safetyTrace`,
     `usedRecLogic_of_readChildren`, `usedRecLogic_of_check_family_refs`.
   - `rec_major_pins_majorKey_eq`, `auxTargetAgree_of_expected_pin`,
     `auxTargetAgree_of_scopedMajorFacts`, `auxTargetAgree_of_position`.
-/

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 120000

namespace IxVM_A.Ordinary

open Aiur (Heap SourceValue loadValue)
open Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Consistency
open IxVM.Refinement
open IxVM.Refinement.Core (W KExpr KKey KLevel addrTy addrListEnum ixAddr ScopedCtx
  kexprEnum kexprListEnum)
open IxVM.Refinement.KernelLevels (RepKLevel RepKLevelList)
open IxVM.Refinement.Typing
open IxVM.Refinement.Decl.Uniform
open Ix.Kernel Ix.Kernel.Rules Ix.Kernel.Semantics Ix.Kernel.Model
open Ix.Kernel.Inductives.Gate (CtorRecord)
open Declared (Member Eliminator FieldRow)

/-! ## Section 1: `canonRecAnnPin` and per-slot `ScopedRecSlotFacts` / `ScopedHeaderFacts` closure -/

/-- A recursor slot's canonical binder annotation matching raw expression `e` at depth `0`. -/
def RecCanonMatch (E₀ : Ixon.Env) (rb : _root_.Address) (rs : Array Ixon.MutConst)
    (es : List Eliminator) (env : Env .anon) (e e' : Expr .anon) : Prop :=
  rulesJ.annot env 0 e e' ∧
  ∃ (crb : Ixon.Constant) (j : Nat) (r : Ixon.Recursor) (el : Eliminator),
    Ix.Cert.recordAt E₀ rb = some crb ∧
    crb.info = .muts rs ∧
    rs[j]? = some (.recr r) ∧
    es[j]? = some el ∧
    el.type = e ∧
    LoadedReads.canonAnn crb el.params ((Ingress.mutsRootOffset rs.toList j : Nat) : F)
      r.typ e = some e'

/-- Recursor annotation oracle pin returning the family recursor block's canonical binder
annotation whenever one exists and satisfies `rulesJ.annot`. -/
noncomputable def canonRecAnnPin (E₀ : Ixon.Env) (rb : _root_.Address) (rs : Array Ixon.MutConst)
    (es : List Eliminator) : Env .anon → Nat → Expr .anon → Option (Expr .anon) :=
  fun env d e =>
    open Classical in
    if h : d = 0 ∧ ∃ e', RecCanonMatch E₀ rb rs es env e e' then
      some (Classical.choose h.2)
    else none

/-- Every annotation returned by `canonRecAnnPin` satisfies `rulesJ.annot`. -/
theorem canonRecAnnPin_sound (E₀ : Ixon.Env) (rb : _root_.Address) (rs : Array Ixon.MutConst)
    (es : List Eliminator) :
    ∀ env d e e', canonRecAnnPin E₀ rb rs es env d e = some e' → rulesJ.annot env d e e' := by
  classical
  intro env d e e' h
  unfold canonRecAnnPin at h
  split at h
  · next hcond =>
    obtain ⟨hd, hex⟩ := hcond
    have heq := Option.some.inj h
    rw [← heq]
    subst hd
    exact (Classical.choose_spec hex).1
  · cases h

private theorem openPisAtFvars_nonForall_add_none :
    ∀ (n k d : Nat) {e : Expr .anon} {fvs : List (Expr .anon)} {r : Expr .anon},
      0 < k →
      openPisAtFvars n e d = some (fvs, r) →
      (∀ t b bm, r ≠ .forallE t b bm) →
      openPisAtFvars (n + k) e d = none
  | 0, k, d, e, fvs, r, hk, h, hnf => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    cases k with
    | zero => omega
    | succ k' =>
      cases e with
      | forallE t b bm => exact absurd rfl (hnf t b bm)
      | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
      | lit _ | proj _ _ _ => rfl
  | n + 1, k, d, .forallE dom body bm, fvs, r, hk, h, hnf => by
    simp only [openPisAtFvars] at h
    cases hrec : openPisAtFvars n (body.instantiate1 (.fvar d dom)) (d + 1) with
    | none => rw [hrec] at h; cases h
    | some p =>
      rw [hrec] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      have hnone := openPisAtFvars_nonForall_add_none n k (d + 1) hk hrec hnf
      rw [show n + 1 + k = (n + k) + 1 by omega]
      simp [openPisAtFvars, hnone]
  | _ + 1, _, _, .bvar _, _, _, _, h, _ | _ + 1, _, _, .fvar _ _, _, _, _, h, _
  | _ + 1, _, _, .sort _, _, _, _, h, _ | _ + 1, _, _, .const _ _, _, _, _, h, _
  | _ + 1, _, _, .app _ _, _, _, _, h, _ | _ + 1, _, _, .lam _ _ _, _, _, _, h, _
  | _ + 1, _, _, .letE _ _ _ _, _, _, _, h, _ | _ + 1, _, _, .lit _, _, _, _, h, _
  | _ + 1, _, _, .proj _ _ _, _, _, _, h, _ => by simp [openPisAtFvars] at h

private theorem getAppFn_fvar_ne_forallE {e : Expr .anon} {p : Nat} {ty : Expr .anon}
    (h : e.getAppFn = .fvar p ty) : ∀ t b bm, e ≠ .forallE t b bm := by
  intro t b bm heq
  subst heq
  simp [Expr.getAppFn] at h

private theorem mapM_option_getElem_st4 {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
      ys.length = xs.length ∧
      ∀ {k : Nat} {x : α}, xs[k]? = some x → ∃ y, ys[k]? = some y ∧ f x = some y
  | [], _, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun hk => by simp at hk⟩
  | x0 :: xs, _, h => by
    rw [List.mapM_cons] at h
    cases hf : f x0 with
    | none => rw [hf] at h; cases h
    | some y0 =>
      rw [hf] at h
      cases hxs : xs.mapM f with
      | none => rw [hxs] at h; cases h
      | some ys' =>
        rw [hxs] at h
        simp only [bind, Option.bind, pure, Option.some.injEq] at h
        subst h
        obtain ⟨hlen, hrec⟩ := mapM_option_getElem_st4 hxs
        refine ⟨congrArg Nat.succ hlen, fun {k} {x} hk => ?_⟩
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
          subst hk
          exact ⟨y0, rfl, hf⟩
        | succ k =>
          exact hrec (by simpa using hk)

/-- Whenever `classRead nP nPc recs = some rd` with `rd.recCls.Nodup`, distinct recursor slots
have distinct raw types (`rc₁.cvR.type = rc₂.cvR.type → j₁ = j₂`), because each slot's opened
conclusion head `.fvar p _` uniquely determines its motive class `rd.recCls[j]`. -/
theorem recTypes_injective_of_classRead {nP : Nat} {nPc : Key .anon → Nat}
    {recs : List (RecShape .anon)} {rd : ClassRead .anon}
    (hread : classRead nP nPc recs = some rd)
    (hnd : rd.recCls.Nodup)
    {j₁ j₂ : Nat} {rc₁ rc₂ : RecShape .anon}
    (h1 : recs[j₁]? = some rc₁) (h2 : recs[j₂]? = some rc₂)
    (hty : rc₁.cvR.type = rc₂.cvR.type) : j₁ = j₂ := by
  unfold classRead at hread
  cases hhd : recs.head? with
  | none => rw [hhd] at hread; cases hread
  | some rc0 =>
    rw [hhd] at hread
    simp only [bind, Option.bind_some] at hread
    rw [Option.bind_eq_some_iff] at hread
    obtain ⟨pb, hop0, hread⟩ := hread
    rw [Option.bind_eq_some_iff] at hread
    obtain ⟨slots, hsl, hread⟩ := hread
    set motPos := (List.range slots.length).filter fun s =>
      match slots[s]? with | some (.motive _) => true | _ => false
    rw [Option.bind_eq_some_iff] at hread
    obtain ⟨recCls, hcls, hrd⟩ := hread
    simp only [pure, Option.some.injEq] at hrd
    subst hrd
    obtain ⟨_, hget⟩ := mapM_option_getElem_st4 hcls
    obtain ⟨c₁, hc₁, hf₁⟩ := hget h1
    obtain ⟨c₂, hc₂, hf₂⟩ := hget h2
    rw [Option.bind_eq_some_iff] at hf₁ hf₂
    obtain ⟨p₁, hop₁, hf₁⟩ := hf₁
    obtain ⟨p₂, hop₂, hf₂⟩ := hf₂
    cases hfn₁ : p₁.2.getAppFn with
    | fvar v₁ ty₁ =>
      rw [hfn₁] at hf₁; dsimp only at hf₁
      cases hfn₂ : p₂.2.getAppFn with
      | fvar v₂ ty₂ =>
        rw [hfn₂] at hf₂; dsimp only at hf₂
        rw [← hty] at hop₂
        have hmI : rc₁.mI = rc₂.mI := by
          rcases Nat.lt_trichotomy rc₁.mI rc₂.mI with hlt | heq | hgt
          · have hnone := openPisAtFvars_nonForall_add_none (rc₁.mI + 1) (rc₂.mI - rc₁.mI) 0
              (by omega) hop₁ (getAppFn_fvar_ne_forallE hfn₁)
            rw [show rc₁.mI + 1 + (rc₂.mI - rc₁.mI) = rc₂.mI + 1 by omega] at hnone
            rw [hnone] at hop₂; cases hop₂
          · exact heq
          · have hnone := openPisAtFvars_nonForall_add_none (rc₂.mI + 1) (rc₁.mI - rc₂.mI) 0
              (by omega) hop₂ (getAppFn_fvar_ne_forallE hfn₂)
            rw [show rc₂.mI + 1 + (rc₁.mI - rc₂.mI) = rc₁.mI + 1 by omega] at hnone
            rw [hnone] at hop₁; cases hop₁
        rw [hmI] at hop₁
        have hpEq : p₁ = p₂ := Option.some.inj (hop₁.symm.trans hop₂)
        subst hpEq
        have hvEq : v₁ = v₂ := (Expr.fvar.inj (hfn₁.symm.trans hfn₂)).1
        subst hvEq
        have hcEq : c₁ = c₂ := Option.some.inj (hf₁.symm.trans hf₂)
        subst hcEq
        have hj₁Lt : j₁ < recCls.length := (List.getElem?_eq_some_iff.mp hc₁).1
        have hj₂Lt : j₂ < recCls.length := (List.getElem?_eq_some_iff.mp hc₂).1
        have hfin : (⟨j₁, hj₁Lt⟩ : Fin recCls.length) = ⟨j₂, hj₂Lt⟩ :=
          (List.nodup_iff_injective_getElem.mp hnd) (by
            have ha : some recCls[j₁] = some c₁ := (List.getElem?_eq_getElem hj₁Lt).symm.trans hc₁
            have hb : some recCls[j₂] = some c₁ := (List.getElem?_eq_getElem hj₂Lt).symm.trans hc₂
            exact Option.some.inj (ha.trans hb.symm))
        exact congrArg Fin.val hfin
      | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
      | letE _ _ _ _ | lit _ | proj _ _ _ => rw [hfn₂] at hf₂; cases hf₂
    | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
    | letE _ _ _ _ | lit _ | proj _ _ _ => rw [hfn₁] at hf₁; cases hf₁

/-- At any recursor slot `j` whose raw type `el.type` is unique across `es`, `canonRecAnnPin`
returns the exact canonical annotation `tyA` from `LoadedReads.canonAnn`. -/
theorem canonRecAnnPin_eq_at {E₀ : Ixon.Env} {rb : _root_.Address} {crb : Ixon.Constant}
    {rs : Array Ixon.MutConst} {es : List Eliminator} {env : Env .anon}
    {j : Nat} {r : Ixon.Recursor} {el : Eliminator} {tyA : Expr .anon}
    (hrec : Ix.Cert.recordAt E₀ rb = some crb)
    (hmuts : crb.info = .muts rs)
    (hrsJ : rs[j]? = some (.recr r))
    (hesJ : es[j]? = some el)
    (hann : rulesJ.annot env 0 el.type tyA)
    (hcan : LoadedReads.canonAnn crb el.params
      ((Ingress.mutsRootOffset rs.toList j : Nat) : F) r.typ el.type = some tyA)
    (huniq : ∀ j' el', es[j']? = some el' → el'.type = el.type → j' = j) :
    canonRecAnnPin E₀ rb rs es env 0 el.type = some tyA := by
  classical
  have hmatch : RecCanonMatch E₀ rb rs es env el.type tyA :=
    ⟨hann, crb, j, r, el, hrec, hmuts, hrsJ, hesJ, rfl, hcan⟩
  have hcond : 0 = 0 ∧ ∃ e', RecCanonMatch E₀ rb rs es env el.type e' := ⟨rfl, tyA, hmatch⟩
  unfold canonRecAnnPin
  rw [dite_eq_left hcond]
  congr 1
  obtain ⟨_, crb', j', r', el', hrec', hmuts', hrsJ', hesJ', hty', hcan'⟩ :=
    Classical.choose_spec hcond.2
  have hcrbEq : crb' = crb := Option.some.inj (hrec'.symm.trans hrec)
  subst hcrbEq
  have hjEq : j' = j := huniq j' el' hesJ' hty'
  subst hjEq
  have hrEq : r' = r := Ixon.MutConst.recr.inj (Option.some.inj (hrsJ'.symm.trans hrsJ))
  subst hrEq
  have helEq : el' = el := Option.some.inj (hesJ'.symm.trans hesJ)
  subst helEq
  exact Option.some.inj (hcan'.symm.trans hcan)

/-- Any oracle table whose `.ann` delegates to `canonRecAnnPin` first returns `some tyA`. -/
theorem recsOracle_canonRecAnnPin_eq_at {E₀ : Ixon.Env} {rb : _root_.Address} {crb : Ixon.Constant}
    {rs : Array Ixon.MutConst} {es : List Eliminator} {env : Env .anon}
    {j : Nat} {r : Ixon.Recursor} {el : Eliminator} {tyA : Expr .anon}
    {fallback : Option (Expr .anon)}
    (hrec : Ix.Cert.recordAt E₀ rb = some crb)
    (hmuts : crb.info = .muts rs)
    (hrsJ : rs[j]? = some (.recr r))
    (hesJ : es[j]? = some el)
    (hann : rulesJ.annot env 0 el.type tyA)
    (hcan : LoadedReads.canonAnn crb el.params
      ((Ingress.mutsRootOffset rs.toList j : Nat) : F) r.typ el.type = some tyA)
    (huniq : ∀ j' el', es[j']? = some el' → el'.type = el.type → j' = j) :
    (match canonRecAnnPin E₀ rb rs es env 0 el.type with | some e' => some e' | none => fallback) =
      some tyA := by
  rw [canonRecAnnPin_eq_at hrec hmuts hrsJ hesJ hann hcan huniq]

/-! ### `recParam` reader bounds and exact `TmExact` extraction from `Ingress::get_ci` on `rPrj` -/

private def levelMapParam (f : Nat → LevelParam) : Level → Level
  | .zero => .zero
  | .succ u => .succ (levelMapParam f u)
  | .max a b => .max (levelMapParam f a) (levelMapParam f b)
  | .imax a b => .imax (levelMapParam f a) (levelMapParam f b)
  | .param p => .param (f p)

private def exprMapLevelParam (f : Nat → LevelParam) : Expr .anon → Expr .anon
  | .bvar i => .bvar i
  | .fvar i ty => .fvar i (exprMapLevelParam f ty)
  | .sort u => .sort (levelMapParam f u)
  | .const n us => .const n (us.map (levelMapParam f))
  | .app a b => .app (exprMapLevelParam f a) (exprMapLevelParam f b)
  | .lam t b m => .lam (exprMapLevelParam f t) (exprMapLevelParam f b) m
  | .forallE t b m => .forallE (exprMapLevelParam f t) (exprMapLevelParam f b) m
  | .letE t v b m => .letE (exprMapLevelParam f t) (exprMapLevelParam f v) (exprMapLevelParam f b) m
  | .lit l => .lit l
  | .proj s i e => .proj s i (exprMapLevelParam f e)

private theorem convUniv_eq_mapParam (f : Nat → LevelParam) :
    ∀ u : Ixon.Univ, Ix.Kernel.Reader.convUniv f u = levelMapParam f (Ix.Kernel.Reader.convUniv id u)
  | .zero => rfl
  | .succ u => congrArg Level.succ (convUniv_eq_mapParam f u)
  | .max a b => congrArg₂ Level.max (convUniv_eq_mapParam f a) (convUniv_eq_mapParam f b)
  | .imax a b => congrArg₂ Level.imax (convUniv_eq_mapParam f a) (convUniv_eq_mapParam f b)
  | .var _ => rfl

private def noBinderPw : Expr .anon → Prop
  | .bvar _ | .sort _ | .const _ _ | .lit _ => True
  | .fvar _ ty => noBinderPw ty
  | .app a b => noBinderPw a ∧ noBinderPw b
  | .lam t b m => m.pw = .never ∧ noBinderPw t ∧ noBinderPw b
  | .forallE t b m => m.pw = .never ∧ noBinderPw t ∧ noBinderPw b
  | .letE t v b _ => noBinderPw t ∧ noBinderPw v ∧ noBinderPw b
  | .proj _ _ e => noBinderPw e

private theorem exprMapLevelParam_looseBVarsBounded (f : Nat → LevelParam) :
    ∀ (e : Expr .anon) (d : Nat),
      (exprMapLevelParam f e).looseBVarsBounded d = e.looseBVarsBounded d
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ | .fvar _ _, _ => rfl
  | .app a b, d => by
    simp [exprMapLevelParam, Expr.looseBVarsBounded,
      exprMapLevelParam_looseBVarsBounded f a d, exprMapLevelParam_looseBVarsBounded f b d]
  | .lam t b _, d => by
    simp [exprMapLevelParam, Expr.looseBVarsBounded,
      exprMapLevelParam_looseBVarsBounded f t d, exprMapLevelParam_looseBVarsBounded f b (d + 1)]
  | .forallE t b _, d => by
    simp [exprMapLevelParam, Expr.looseBVarsBounded,
      exprMapLevelParam_looseBVarsBounded f t d, exprMapLevelParam_looseBVarsBounded f b (d + 1)]
  | .letE t v b _, d => by
    simp [exprMapLevelParam, Expr.looseBVarsBounded,
      exprMapLevelParam_looseBVarsBounded f t d, exprMapLevelParam_looseBVarsBounded f v d,
      exprMapLevelParam_looseBVarsBounded f b (d + 1)]
  | .proj _ _ e, d => by
    simp [exprMapLevelParam, Expr.looseBVarsBounded, exprMapLevelParam_looseBVarsBounded f e d]

private theorem levelMapParam_recParam_defined {ps : List LevelParam} :
    ∀ (u : Level), u.allParamsDefined (List.range ps.length) = true →
      (levelMapParam (Ix.Kernel.Reader.recParam ps) u).allParamsDefined ps = true
  | .zero, _ => rfl
  | .succ u, h => levelMapParam_recParam_defined u h
  | .max a b, h => by
    simp only [Level.allParamsDefined, Bool.and_eq_true] at h
    simp only [levelMapParam, Level.allParamsDefined,
      levelMapParam_recParam_defined a h.1, levelMapParam_recParam_defined b h.2, Bool.and_self]
  | .imax a b, h => by
    simp only [Level.allParamsDefined, Bool.and_eq_true] at h
    simp only [levelMapParam, Level.allParamsDefined,
      levelMapParam_recParam_defined a h.1, levelMapParam_recParam_defined b h.2, Bool.and_self]
  | .param i, h => by
    simp only [Level.allParamsDefined, List.contains_eq_mem, decide_eq_true_eq, List.mem_range] at h
    simp only [levelMapParam, Ix.Kernel.Reader.recParam, Level.allParamsDefined,
      List.contains_eq_mem, decide_eq_true_eq, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h, Option.getD_some]
    exact List.getElem_mem h

private theorem exprMapLevelParam_recParam_defined {ps : List LevelParam} :
    ∀ (e : Expr .anon), noBinderPw e → e.allLevelParamsDefined (List.range ps.length) = true →
      (exprMapLevelParam (Ix.Kernel.Reader.recParam ps) e).allLevelParamsDefined ps = true
  | .bvar _, _, _ | .lit _, _, _ => rfl
  | .fvar _ ty, hnp, h => exprMapLevelParam_recParam_defined ty hnp h
  | .sort u, _, h => levelMapParam_recParam_defined u h
  | .const _ us, _, h => by
    simp only [exprMapLevelParam, Expr.allLevelParamsDefined, List.all_eq_true] at h ⊢
    intro l hl
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hl
    exact levelMapParam_recParam_defined u (h u hu)
  | .app a b, hnp, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [exprMapLevelParam, Expr.allLevelParamsDefined,
      exprMapLevelParam_recParam_defined a hnp.1 h.1,
      exprMapLevelParam_recParam_defined b hnp.2 h.2, Bool.and_self]
  | .lam t b _, hnp, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [exprMapLevelParam, Expr.allLevelParamsDefined,
      exprMapLevelParam_recParam_defined t hnp.2.1 h.1.1,
      exprMapLevelParam_recParam_defined b hnp.2.2 h.1.2, hnp.1,
      PropWhen.paramsDefined_never, Bool.and_self]
  | .forallE t b _, hnp, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [exprMapLevelParam, Expr.allLevelParamsDefined,
      exprMapLevelParam_recParam_defined t hnp.2.1 h.1.1,
      exprMapLevelParam_recParam_defined b hnp.2.2 h.1.2, hnp.1,
      PropWhen.paramsDefined_never, Bool.and_self]
  | .letE t v b _, hnp, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [exprMapLevelParam, Expr.allLevelParamsDefined,
      exprMapLevelParam_recParam_defined t hnp.1 h.1.1,
      exprMapLevelParam_recParam_defined v hnp.2.1 h.1.2,
      exprMapLevelParam_recParam_defined b hnp.2.2 h.2, Bool.and_self]
  | .proj _ _ e, hnp, h => exprMapLevelParam_recParam_defined e hnp h

private theorem ecx_level_mapParam (cx : Ix.Kernel.Reader.Ctx .anon) (src : Ixon.Constant)
    (self : Nat → Option (Ix.Kernel.Reader.ReadM Core.KKey)) (f : Nat → LevelParam) (i : UInt64) :
    (⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv f), self⟩ : Ix.Kernel.Reader.ECx .anon).level i =
      ((⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv id), self⟩ : Ix.Kernel.Reader.ECx .anon).level i).map
        (levelMapParam f) := by
  unfold Ix.Kernel.Reader.ECx.level
  simp only [Array.getElem?_map]
  cases h : src.univs[i.toNat]? with
  | none => rfl
  | some u =>
    simp only [Option.map_some, pure, Except.pure, Except.map]
    exact congrArg Except.ok (convUniv_eq_mapParam f u)

private theorem ecx_levels_mapParam (cx : Ix.Kernel.Reader.Ctx .anon) (src : Ixon.Constant)
    (self : Nat → Option (Ix.Kernel.Reader.ReadM Core.KKey)) (f : Nat → LevelParam)
    (us : Array UInt64) :
    (⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv f), self⟩ : Ix.Kernel.Reader.ECx .anon).levels us =
      ((⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv id), self⟩ : Ix.Kernel.Reader.ECx .anon).levels us).map
        (List.map (levelMapParam f)) := by
  unfold Ix.Kernel.Reader.ECx.levels
  have hgo : ∀ (xs : List UInt64),
      xs.mapM (⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv f), self⟩ : Ix.Kernel.Reader.ECx .anon).level =
        (xs.mapM (⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv id), self⟩ : Ix.Kernel.Reader.ECx .anon).level).map
          (List.map (levelMapParam f)) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.mapM_cons, List.mapM_cons, ecx_level_mapParam, ih]
      cases (⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv id), self⟩ : Ix.Kernel.Reader.ECx .anon).level x with
      | error e => rfl
      | ok u =>
        cases xs.mapM (⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv id), self⟩ : Ix.Kernel.Reader.ECx .anon).level with
        | error e => rfl
        | ok us' => rfl
  exact hgo us.toList

private theorem convExpr_mapParam (cx : Ix.Kernel.Reader.Ctx .anon) (src : Ixon.Constant)
    (self : Nat → Option (Ix.Kernel.Reader.ReadM Core.KKey)) (f : Nat → LevelParam) :
    ∀ {tblId : Array (Ix.Kernel.Reader.ReadM Core.KExpr)} (e : Ixon.Expr),
      Ix.Kernel.Reader.convExpr ⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv f), self⟩
          (tblId.map (Except.map (exprMapLevelParam f))) e =
        (Ix.Kernel.Reader.convExpr ⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv id), self⟩
          tblId e).map (exprMapLevelParam f)
  | _, .var _ => by
    simp only [Ix.Kernel.Reader.convExpr, pure, Except.pure, Except.map, Expr.mkBvar_eq, exprMapLevelParam]
  | _, .sort i => by
    unfold Ix.Kernel.Reader.convExpr
    rw [ecx_level_mapParam]
    cases (⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv id), self⟩ : Ix.Kernel.Reader.ECx .anon).level i <;> rfl
  | _, .ref i us => by
    unfold Ix.Kernel.Reader.convExpr
    dsimp only [bind, Except.bind]
    have hk : (⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv f), self⟩ : Ix.Kernel.Reader.ECx .anon).keyAt i =
        (⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv id), self⟩ : Ix.Kernel.Reader.ECx .anon).keyAt i := rfl
    rw [hk]
    cases (⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv id), self⟩ : Ix.Kernel.Reader.ECx .anon).keyAt i with
    | error e => rfl
    | ok k =>
      dsimp only
      rw [ecx_levels_mapParam]
      cases (⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv id), self⟩ : Ix.Kernel.Reader.ECx .anon).levels us <;> rfl
  | _, .recur i us => by
    unfold Ix.Kernel.Reader.convExpr
    dsimp only
    cases self i.toNat with
    | none => rfl
    | some m =>
      cases m with
      | error e => rfl
      | ok k =>
        dsimp only [bind, Except.bind]
        rw [ecx_levels_mapParam]
        cases (⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv id), self⟩ : Ix.Kernel.Reader.ECx .anon).levels us <;> rfl
  | tblId, .prj i field v => by
    unfold Ix.Kernel.Reader.convExpr
    have hk : Ix.Kernel.Reader.ECx.keyAt ⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv f), self⟩ i =
        Ix.Kernel.Reader.ECx.keyAt ⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv id), self⟩ i := rfl
    rw [hk]
    cases Ix.Kernel.Reader.ECx.keyAt ⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv id), self⟩ i with
    | error e => rfl
    | ok k =>
      dsimp only [bind, Except.bind]
      rw [convExpr_mapParam cx src self f v]
      cases Ix.Kernel.Reader.convExpr ⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv id), self⟩ tblId v <;> rfl
  | _, .str i => by
    unfold Ix.Kernel.Reader.convExpr
    have hb : Ix.Kernel.Reader.ECx.blobAt ⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv f), self⟩ i =
        Ix.Kernel.Reader.ECx.blobAt ⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv id), self⟩ i := rfl
    rw [hb]
    cases Ix.Kernel.Reader.ECx.blobAt ⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv id), self⟩ i with
    | error e => rfl
    | ok bs =>
      dsimp only [bind, Except.bind]
      cases String.fromUTF8? bs <;> rfl
  | _, .nat i => by
    unfold Ix.Kernel.Reader.convExpr
    have hn : Ix.Kernel.Reader.ECx.natAt ⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv f), self⟩ i =
        Ix.Kernel.Reader.ECx.natAt ⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv id), self⟩ i := rfl
    rw [hn]
    cases Ix.Kernel.Reader.ECx.natAt ⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv id), self⟩ i <;> rfl
  | tblId, .app a b => by
    unfold Ix.Kernel.Reader.convExpr
    rw [convExpr_mapParam cx src self f a, convExpr_mapParam cx src self f b]
    cases Ix.Kernel.Reader.convExpr ⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv id), self⟩ tblId a with
    | error e => rfl
    | ok va =>
      cases Ix.Kernel.Reader.convExpr ⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv id), self⟩ tblId b <;> rfl
  | tblId, .lam t b => by
    unfold Ix.Kernel.Reader.convExpr
    rw [convExpr_mapParam cx src self f t, convExpr_mapParam cx src self f b]
    cases Ix.Kernel.Reader.convExpr ⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv id), self⟩ tblId t with
    | error e => rfl
    | ok vt =>
      cases Ix.Kernel.Reader.convExpr ⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv id), self⟩ tblId b <;> rfl
  | tblId, .all t b => by
    unfold Ix.Kernel.Reader.convExpr
    rw [convExpr_mapParam cx src self f t, convExpr_mapParam cx src self f b]
    cases Ix.Kernel.Reader.convExpr ⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv id), self⟩ tblId t with
    | error e => rfl
    | ok vt =>
      cases Ix.Kernel.Reader.convExpr ⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv id), self⟩ tblId b <;> rfl
  | tblId, .letE nonDep nm t v b => by
    unfold Ix.Kernel.Reader.convExpr
    rw [convExpr_mapParam cx src self f t, convExpr_mapParam cx src self f v, convExpr_mapParam cx src self f b]
    cases Ix.Kernel.Reader.convExpr ⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv id), self⟩ tblId t with
    | error e => rfl
    | ok vt =>
      cases Ix.Kernel.Reader.convExpr ⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv id), self⟩ tblId v with
      | error e => rfl
      | ok vv =>
        cases Ix.Kernel.Reader.convExpr ⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv id), self⟩ tblId b <;> rfl
  | tblId, .share i => by
    unfold Ix.Kernel.Reader.convExpr
    rw [Array.getElem?_map]
    cases tblId[i.toNat]? <;> rfl

private theorem convExpr_noBinderPw {ecx : Ix.Kernel.Reader.ECx .anon} :
    ∀ {tbl : Array (Ix.Kernel.Reader.ReadM Core.KExpr)}
      (_htbl : ∀ (i : Nat) (e : Core.KExpr), tbl[i]? = some (Except.ok e) → noBinderPw e)
      (x : Ixon.Expr) {res : Core.KExpr},
      Ix.Kernel.Reader.convExpr ecx tbl x = .ok res → noBinderPw res
  | _, _, .var _, _, h => by
    simp only [Ix.Kernel.Reader.convExpr, pure, Except.pure, Expr.mkBvar_eq] at h
    cases Except.ok.inj h; trivial
  | _, _, .sort i, _, h => by
    unfold Ix.Kernel.Reader.convExpr at h
    cases h1 : ecx.level i with
    | error _ => rw [h1] at h; cases h
    | ok u =>
      simp only [h1, bind, Except.bind, pure, Except.pure] at h
      cases Except.ok.inj h; trivial
  | _, _, .ref i us, _, h => by
    unfold Ix.Kernel.Reader.convExpr at h
    cases h1 : ecx.keyAt i with
    | error _ => rw [h1] at h; cases h
    | ok k =>
      simp only [h1, bind, Except.bind] at h
      cases h2 : ecx.levels us with
      | error _ => rw [h2] at h; cases h
      | ok ls =>
        simp only [h2, pure, Except.pure] at h
        cases Except.ok.inj h; trivial
  | _, _, .recur i us, _, h => by
    unfold Ix.Kernel.Reader.convExpr at h
    cases h1 : ecx.self i.toNat with
    | none => rw [h1] at h; cases h
    | some m =>
      rw [h1] at h
      cases h2 : m with
      | error _ => rw [h2] at h; cases h
      | ok k =>
        simp only [h2, bind, Except.bind] at h
        cases h3 : ecx.levels us with
        | error _ => rw [h3] at h; cases h
        | ok ls =>
          simp only [h3, pure, Except.pure] at h
          cases Except.ok.inj h; trivial
  | tbl, htbl, .prj i field v, _, h => by
    unfold Ix.Kernel.Reader.convExpr at h
    cases h1 : ecx.keyAt i with
    | error _ => rw [h1] at h; cases h
    | ok k =>
      simp only [h1, bind, Except.bind] at h
      cases h2 : Ix.Kernel.Reader.convExpr ecx tbl v with
      | error _ => rw [h2] at h; cases h
      | ok vv =>
        simp only [h2, pure, Except.pure] at h
        obtain rfl := Except.ok.inj h
        exact show noBinderPw vv from convExpr_noBinderPw htbl v h2
  | _, _, .str i, _, h => by
    unfold Ix.Kernel.Reader.convExpr at h
    cases h1 : ecx.blobAt i with
    | error _ => rw [h1] at h; cases h
    | ok bs =>
      simp only [h1, bind, Except.bind] at h
      cases h2 : String.fromUTF8? bs with
      | none => rw [h2] at h; cases h
      | some s =>
        simp only [h2, pure, Except.pure] at h
        cases Except.ok.inj h; trivial
  | _, _, .nat i, _, h => by
    unfold Ix.Kernel.Reader.convExpr at h
    cases h1 : ecx.natAt i with
    | error _ => rw [h1] at h; cases h
    | ok n =>
      simp only [h1, bind, Except.bind, pure, Except.pure] at h
      cases Except.ok.inj h; trivial
  | tbl, htbl, .app a b, _, h => by
    unfold Ix.Kernel.Reader.convExpr at h
    cases h1 : Ix.Kernel.Reader.convExpr ecx tbl a with
    | error _ => rw [h1] at h; cases h
    | ok va =>
      simp only [h1, bind, Except.bind] at h
      cases h2 : Ix.Kernel.Reader.convExpr ecx tbl b with
      | error _ => rw [h2] at h; cases h
      | ok vb =>
        simp only [h2, pure, Except.pure] at h
        obtain rfl := Except.ok.inj h
        exact ⟨convExpr_noBinderPw htbl a h1, convExpr_noBinderPw htbl b h2⟩
  | tbl, htbl, .lam t b, _, h => by
    unfold Ix.Kernel.Reader.convExpr at h
    cases h1 : Ix.Kernel.Reader.convExpr ecx tbl t with
    | error _ => rw [h1] at h; cases h
    | ok vt =>
      simp only [h1, bind, Except.bind] at h
      cases h2 : Ix.Kernel.Reader.convExpr ecx tbl b with
      | error _ => rw [h2] at h; cases h
      | ok vb =>
        simp only [h2, pure, Except.pure] at h
        obtain rfl := Except.ok.inj h
        exact ⟨rfl, convExpr_noBinderPw htbl t h1, convExpr_noBinderPw htbl b h2⟩
  | tbl, htbl, .all t b, _, h => by
    unfold Ix.Kernel.Reader.convExpr at h
    cases h1 : Ix.Kernel.Reader.convExpr ecx tbl t with
    | error _ => rw [h1] at h; cases h
    | ok vt =>
      simp only [h1, bind, Except.bind] at h
      cases h2 : Ix.Kernel.Reader.convExpr ecx tbl b with
      | error _ => rw [h2] at h; cases h
      | ok vb =>
        simp only [h2, pure, Except.pure] at h
        obtain rfl := Except.ok.inj h
        exact ⟨rfl, convExpr_noBinderPw htbl t h1, convExpr_noBinderPw htbl b h2⟩
  | tbl, htbl, .letE _ _ t v b, _, h => by
    unfold Ix.Kernel.Reader.convExpr at h
    cases h1 : Ix.Kernel.Reader.convExpr ecx tbl t with
    | error _ => rw [h1] at h; cases h
    | ok vt =>
      simp only [h1, bind, Except.bind] at h
      cases h2 : Ix.Kernel.Reader.convExpr ecx tbl v with
      | error _ => rw [h2] at h; cases h
      | ok vv =>
        rw [h2] at h
        cases h3 : Ix.Kernel.Reader.convExpr ecx tbl b with
        | error _ => rw [h3] at h; cases h
        | ok vb =>
          simp only [h3, pure, Except.pure] at h
          obtain rfl := Except.ok.inj h
          exact ⟨convExpr_noBinderPw htbl t h1, convExpr_noBinderPw htbl v h2, convExpr_noBinderPw htbl b h3⟩
  | tbl, htbl, .share i, _, h => by
    unfold Ix.Kernel.Reader.convExpr at h
    cases h1 : tbl[i.toNat]? with
    | none => rw [h1] at h; cases h
    | some r =>
      rw [h1] at h
      exact htbl i.toNat _ (h ▸ h1)

/-- Transporting `looseBVarsBounded 0` and `allLevelParamsDefined` from the identity-parameter
reader `id` to the recursor-parameter reader `recParam ps`. -/
theorem read_recParam_bounds {t : RoleTable} {blob : _root_.Address → Option ByteArray}
    {src : Ixon.Constant} {self : Nat → Option (Ix.Kernel.Reader.ReadM Core.KKey)}
    {ps : List LevelParam} {e : Ixon.Expr} {ty₀ tyP : Expr .anon}
    (hreadPs : (exprReader t blob src (Ix.Kernel.Reader.recParam ps) self).read e = .ok ty₀)
    (hreadId : (exprReader t blob src id self).read e = .ok tyP)
    (hbd : tyP.looseBVarsBounded 0 = true)
    (hdef : tyP.allLevelParamsDefined (List.range ps.length) = true) :
    ty₀.looseBVarsBounded 0 = true ∧ ty₀.allLevelParamsDefined ps = true := by
  let cx := readCtx t blob
  have hmkPs := Ingress.memberReader_mk'_eq cx src (Ix.Kernel.Reader.recParam ps) self
  have hmkId := Ingress.memberReader_mk'_eq cx src id self
  have hgoTbl : ∀ (es : List Ixon.Expr) (acc : Array (Ix.Kernel.Reader.ReadM Core.KExpr)),
      Ingress.buildShareTblGo ⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv (Ix.Kernel.Reader.recParam ps)), self⟩
          (acc.map (Except.map (exprMapLevelParam (Ix.Kernel.Reader.recParam ps)))) es =
        (Ingress.buildShareTblGo ⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv id), self⟩ acc es).map
          (Except.map (exprMapLevelParam (Ix.Kernel.Reader.recParam ps))) := by
    intro es
    induction es with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro acc
      simp only [Ingress.buildShareTblGo, convExpr_mapParam, ← Array.map_push, ih]
  have hgoPw : ∀ (es : List Ixon.Expr) (acc : Array (Ix.Kernel.Reader.ReadM Core.KExpr)),
      (∀ (i : Nat) (v : Core.KExpr), acc[i]? = some (Except.ok v) → noBinderPw v) →
      ∀ (i : Nat) (v : Core.KExpr), (Ingress.buildShareTblGo ⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv id), self⟩ acc es)[i]? =
        some (Except.ok v) → noBinderPw v := by
    intro es
    induction es with
    | nil => intro acc hacc; exact hacc
    | cons x xs ih =>
      intro acc hacc
      apply ih
      intro i v hi
      rw [Array.getElem?_push] at hi
      split at hi
      · exact convExpr_noBinderPw hacc x (Option.some.inj hi)
      · exact hacc i v hi
  have htblEq : (Ix.Kernel.Reader.MemberReader.mk' cx src (Ix.Kernel.Reader.recParam ps) self).tbl =
      (Ix.Kernel.Reader.MemberReader.mk' cx src id self).tbl.map
        (Except.map (exprMapLevelParam (Ix.Kernel.Reader.recParam ps))) := by
    rw [hmkPs.2, hmkId.2]
    unfold Ingress.buildShareTbl
    simpa using hgoTbl src.sharing.toList #[]
  have hpwTbl : ∀ (i : Nat) (v : Core.KExpr), (exprReader t blob src id self).tbl[i]? = some (Except.ok v) → noBinderPw v := by
    change ∀ (i : Nat) (v : Core.KExpr), (Ix.Kernel.Reader.MemberReader.mk' cx src id self).tbl[i]? = some (Except.ok v) → _
    rw [hmkId.2]
    exact hgoPw src.sharing.toList #[] (fun _ _ h => by simp at h)
  have hpw : noBinderPw tyP := by
    unfold Ix.Kernel.Reader.MemberReader.read at hreadId
    exact convExpr_noBinderPw hpwTbl e hreadId
  have hmapEq : (exprReader t blob src (Ix.Kernel.Reader.recParam ps) self).read e =
      ((exprReader t blob src id self).read e).map
        (exprMapLevelParam (Ix.Kernel.Reader.recParam ps)) := by
    change Ix.Kernel.Reader.convExpr
        (Ix.Kernel.Reader.MemberReader.mk' cx src (Ix.Kernel.Reader.recParam ps) self).ecx
        (Ix.Kernel.Reader.MemberReader.mk' cx src (Ix.Kernel.Reader.recParam ps) self).tbl e =
      (Ix.Kernel.Reader.convExpr
        (Ix.Kernel.Reader.MemberReader.mk' cx src id self).ecx
        (Ix.Kernel.Reader.MemberReader.mk' cx src id self).tbl e).map
        (exprMapLevelParam (Ix.Kernel.Reader.recParam ps))
    rw [hmkPs.1, hmkId.1, htblEq]
    exact convExpr_mapParam cx src self (Ix.Kernel.Reader.recParam ps) e
  rw [hreadPs, hreadId] at hmapEq
  have htyEq : ty₀ = exprMapLevelParam (Ix.Kernel.Reader.recParam ps) tyP := Except.ok.inj hmapEq
  subst htyEq
  exact ⟨by rw [exprMapLevelParam_looseBVarsBounded]; exact hbd,
    exprMapLevelParam_recParam_defined tyP hpw hdef⟩

/-- Exact `TmCExact` extraction from `Ingress::get_ci` on a held recursor-projection record,
delivering `LoadedReads.canonAnn`, `Annotates`, `nl' = .field ps.length`, and `Decl.TmCExact`
at `Core.posOf ps ty'`. -/
theorem get_ci_rprj_canon_tmExact {t : RoleTable} (ht : t.check = .ok ())
    {E : Ixon.Env} {cs : List (Call F)}
    (hnc : ¬ View.HashedCollision { env := E } [] cs) (hbound : Bounded cs)
    {a : Aiur.Library.Bytes.Address} {addr ptr : SourceValue F} {h h' : Heap F}
    (ha : Aiur.Library.Bytes.RepAddressRef Core.addrTy h a addr)
    (ev : ObsFn Core.W "Ingress::get_ci" [addr] h ptr h' cs)
    {c cb : Ixon.Constant} {p : Ixon.RecursorProj}
    {ms : Array Ixon.MutConst} {rc : Ixon.Recursor}
    (hrec : recordOf E (Core.ixAddr a) = some c) (hinfo : c.info = .rPrj p)
    (hblock : recordOf E p.block = some cb) (hmuts : cb.info = .muts ms)
    (hmem : ms[p.idx.toNat]? = some (.recr rc))
    {ps : List Ix.Kernel.LevelParam} (hlen : ps.length = rc.lvls.toNat)
    (hperm : ps.Perm (List.range ps.length)) {ty₀ : Ix.Kernel.Expr .anon}
    (hty : (exprReader t (fun x => E.blobs.get? x) cb (Ix.Kernel.Reader.recParam ps)
      (blockSelf t p.block ms)).read rc.typ = .ok ty₀)
    (hty_lbb : ty₀.looseBVarsBounded 0 = true) (hty_def : ty₀.allLevelParamsDefined ps = true) :
    Core.ixAddr a = memberAddr p.block p.idx.toNat (.recr rc) ∧
    ps.length < 4294967296 ∧
    ∃ (ty' : Ix.Kernel.Expr .anon) (tyV rulesV blkV : SourceValue F),
      loadValue h' ptr = .ok (.construct "KernelTypes::KConstantInfo" "Rec"
        [.field (ps.length : F), tyV, .field (rc.params.toNat : F), .field (rc.indices.toNat : F),
          .field (rc.motives.toNat : F), .field (rc.minors.toNat : F), rulesV,
          Ingress.repBoolField rc.k, Ingress.repBoolField rc.isUnsafe, blkV,
          .field (p.idx.toNat : F)]) ∧
      LoadedReads.canonAnn cb ps ((Ingress.mutsRootOffset ms.toList p.idx.toNat : Nat) : F)
        rc.typ ty₀ = some ty' ∧
      Annotates ty' ty₀ ∧
      Decl.TmCExact (Core.keyOf t) h' (Core.posOf ps ty') tyV := by
  obtain ⟨rawBytes, c', hh, haddr, hex, htv, hres⟩ := Ingress.get_ci_block_trace_spec hbound ha ev
  obtain ⟨lc, hget, hdec⟩ := LoadedReads.recordOf_inv hrec
  have hb : rawBytes = lc.rawBytes := Core.load_escape hget hnc rawBytes hh haddr
  have hc : c = c' := by
    rw [hb, hdec] at hex
    exact Except.ok.inj hex
  subst hc
  have haddr' : Core.ixAddr a = memberAddr p.block p.idx.toNat (.recr rc) :=
    haddr.symm.trans (LoadedReads.rprj_canonical rc hex htv hinfo).2
  unfold Ingress.GetCIBlockTraceResult at hres
  rw [hinfo] at hres
  obtain ⟨hidx, blkBytes, cb', ms', rc', blobs, tree, v, hhB, haB, hexB, hcb, hms, hhp, built,
    hld, htr⟩ := hres
  obtain ⟨lcB, hgetB, hdecB⟩ := LoadedReads.recordOf_inv hblock
  have hbB : blkBytes = lcB.rawBytes := Core.load_escape hgetB hnc blkBytes hhB haB
  have hcB : cb = cb' := by
    rw [hbB, hdecB] at hexB
    exact Except.ok.inj hexB
  subst hcB
  have hmsEq : ms = ms' := Ixon.ConstantInfo.muts.inj (hmuts.symm.trans hcb)
  subst hmsEq
  have hms' : ms[p.idx.toNat]? = some (.recr rc') := by
    rw [← Array.getElem?_toList]
    exact hms
  have hrEq : rc = rc' := Ixon.MutConst.recr.inj (Option.some.inj (hmem.symm.trans hms'))
  subst hrEq
  obtain ⟨hlvls, _, _, _, _, _, tyPtr, rulesPtr, blkPtr, b, planT, _, _, hv, rty, hpT, hlT, _⟩ := htr
  subst hv
  have hps : ps.length < 4294967296 := by rw [hlen]; exact hlvls
  have hagree := LoadedReads.blobReadAgreement_of_noCollision hnc hhp t
  have hself_nil : ∀ i x m k, ([] : List _root_.Address)[i]? = some x →
      (blockSelf t p.block ms) i = some m → m = .ok k → k = Core.keyOf t x :=
    fun _ _ _ _ hx => by simp at hx
  have hread' : (Ix.Kernel.Reader.MemberReader.mk' (readCtx t (fun x => E.blobs.get? x))
      cb (Ix.Kernel.Reader.recParam ps) (blockSelf t p.block ms)).read rc.typ =
      .ok ty₀ := hty
  obtain ⟨ty', hannT, htmEx, htrace⟩ :=
    rty.toTmCExactTrace_of_blobAgreement (κ := Core.keyOf t) (ps := ps) hperm hps
      (LoadedReads.readCtx_keyAt_inv ht (fun x => E.blobs.get? x)) hself_nil hagree
      hread' hty_lbb hty_def
  have htr0 := htrace planT hlT []
  rw [List.append_nil] at htr0
  have hcan : LoadedReads.canonAnn cb ps ((Ingress.mutsRootOffset ms.toList p.idx.toNat : Nat) : F)
      rc.typ ty₀ = some ty' := by
    unfold LoadedReads.canonAnn
    rw [LoadedReads.canonTree_eq built, hpT]
    simp only [Option.bind_some, htr0, Option.map_some]
  refine ⟨haddr', hps, ty', tyPtr, rulesPtr, blkPtr, ?_, hcan, hannT, htmEx⟩
  rw [hlen]
  exact hld

private theorem annotates_forallE_inv {e' t b : Expr .anon} {m : BinderMeta}
    (h : Annotates e' (.forallE t b m)) : ∃ t' b' m', e' = .forallE t' b' m' := by
  cases h with
  | forallE => exact ⟨_, _, _, rfl⟩

private theorem hasFvar_false_of_fvarsBelow0 : ∀ (e : Expr .anon), e.fvarsBelow 0 → e.hasFvar = false
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .fvar _ _, h => by simp [Expr.fvarsBelow] at h
  | .app a b, h => by
    simp [Expr.hasFvar, hasFvar_false_of_fvarsBelow0 a h.1, hasFvar_false_of_fvarsBelow0 b h.2]
  | .lam t b _, h => by
    simp [Expr.hasFvar, hasFvar_false_of_fvarsBelow0 t h.1, hasFvar_false_of_fvarsBelow0 b h.2]
  | .forallE t b _, h => by
    simp [Expr.hasFvar, hasFvar_false_of_fvarsBelow0 t h.1, hasFvar_false_of_fvarsBelow0 b h.2]
  | .letE t v b _, h => by
    simp [Expr.hasFvar, hasFvar_false_of_fvarsBelow0 t h.1, hasFvar_false_of_fvarsBelow0 v h.2.1,
      hasFvar_false_of_fvarsBelow0 b h.2.2]
  | .proj _ _ e, h => hasFvar_false_of_fvarsBelow0 e h

/-- Per-slot Stage 4 header & annotation closure: given `ScopedRecSlotFacts` and the canonical
recursor annotation `tyA`, discharges `rcS.cvR.levelParams.length < 2^32`, `looseBVarsBounded 0`,
`allLevelParamsDefined`, `canonRecAnnPin = some tyA`, `tyA.constsResolve env_ctors = true`,
`∀ s, rulesJ.infer env_ctors 0 tyA s → ∃ u, rulesJ.sort env_ctors 0 s u`, and for any
`Ingress::get_ci` + `ScopedHeaderFacts` at slot `j`, `nl' = .field _ ∧ ∃ Γ, Decl.TmExact ...`. -/
theorem scopedRecSlot_header_closure
    {cS₂ : ScopedCtx} [cS₂.TableKeyed]
    {calls : List (Call F)} {rb : _root_.Address} {crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    {es : List Eliminator}
    {rc block recBlock originals flat own family count np bnl off : SV}
    {hStart hEnd : Heap F} {j : Nat} {slotAddr : ByteAddr}
    {r : Ixon.Recursor} {el : Eliminator} {rcS : RecShape .anon}
    (ht : cS₂.t.check = .ok ())
    (hrecRb : recordOf cS₂.E rb = some crb)
    (hrecAtRb : Ix.Cert.recordAt cS₂.E rb = some crb)
    (hmuts : crb.info = .muts rs)
    (hrsJ : rs[j]? = some (.recr r))
    (hprojRec : recordOf cS₂.E (memberAddr rb j (.recr r)) = some (memberProjection rb j (.recr r)))
    (hesJ : es[j]? = some el)
    (hrcS_ty : rcS.cvR.type = el.type)
    (hrcS_lps : rcS.cvR.levelParams = el.params)
    (hlen : el.params.length = r.lvls.toNat)
    (hperm : el.params.Perm (List.range el.params.length))
    (hj64 : j < UInt64.size)
    (hreadTy : (exprReader cS₂.t (fun x => cS₂.E.blobs.get? x) crb (Ix.Kernel.Reader.recParam el.params)
      (blockSelf cS₂.t rb rs)).read r.typ = .ok el.type)
    (hbd : el.type.looseBVarsBounded 0 = true)
    (hdef : el.type.allLevelParamsDefined el.params = true)
    (hnfv : el.type.hasFvar = false)
    (hisPi : ∃ dom body bm, el.type = .forallE dom body bm)
    (huniq : ∀ j' el', es[j']? = some el' → el'.type = el.type → j' = j)
    (hslotAddr : ixAddr slotAddr = memberAddr rb j (.recr r))
    (hstore : Ix.Kernel.Open.StoreInv cS₂.env)
    (hthm : Ix.Kernel.ThmLevels cS₂.env)
    (har : Ix.Kernel.StoreAr cS₂.env)
    (hrcStart : Core.RCRep cS₂.t cS₂.lim hStart rc)
    (hef : Core.CoreEnvFacts cS₂.toCtx)
    (hlf : Core.ScopedLoadFacts cS₂)
    (hgood : Core.CoreGood cS₂ calls)
    (hslot : ScopedRecSlotFacts calls rc block recBlock originals flat own family count np bnl off
      j slotAddr hStart hEnd) :
    ∃ tyA : Expr .anon,
      LoadedReads.canonAnn crb el.params ((Ingress.mutsRootOffset rs.toList j : Nat) : F)
        r.typ el.type = some tyA ∧
      Annotates tyA el.type ∧
      rcS.cvR.levelParams.length < 4294967296 ∧
      rcS.cvR.type.looseBVarsBounded 0 = true ∧
      rcS.cvR.type.allLevelParamsDefined rcS.cvR.levelParams = true ∧
      canonRecAnnPin cS₂.E rb rs es cS₂.env 0 rcS.cvR.type = some tyA ∧
      tyA.constsResolve cS₂.env = true ∧
      (∀ s, rulesJ.infer cS₂.env 0 tyA s → ∃ u, rulesJ.sort cS₂.env 0 s u) ∧
      ∀ ptr x h m₁ ci nl' ty ni nmin rules owner csCi,
        Bytes.RepAddressRef addrTy h slotAddr ptr →
        (∀ cl ∈ csCi, cl ∈ calls) →
        ObsFn Obs.W "Ingress::get_ci" [ptr] h x m₁ csCi →
        loadValue m₁ x = .ok ci →
        ci = .construct "KernelTypes::KConstantInfo" "Rec"
          [nl', ty, np, ni, count, nmin, rules, .field 0, .field 0, owner, .field (j : F)] →
        nl' = .field (rcS.cvR.levelParams.length : F) ∧
        ∃ Γ, Decl.TmExact cS₂.κ 0 Γ m₁ 0 (Core.posOf rcS.cvR.levelParams tyA) ty := by
  have hκEq : cS₂.κ = Core.keyOf cS₂.t := cS₂.κ_eq
  have hj64_eq : j.toUInt64.toNat = j := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hj64
  -- Extract canonical `tyA` from the slot's own `get_ci`
  obtain ⟨ptr0, x0, h0, m₁0, m₂0, _, _, _, _, _, _, ci0, nl0, ty0, ni0, nmin0, rules0, owner0,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, csCi0,
    ext0, ha0, hsub0, evCi0, hld0, hci0, hhdr0, _⟩ := hslot
  have hgood0 : Core.CoreGood cS₂ csCi0 := hgood.sub hsub0
  have hrec0 : recordOf cS₂.E (ixAddr slotAddr) = some (memberProjection rb j (.recr r)) := by
    rw [hslotAddr]; exact hprojRec
  obtain ⟨_, hnlLt, tyA, tyV0, rulesV0, blkV0, hld0', hcan, hann, htmEx0⟩ :=
    get_ci_rprj_canon_tmExact ht hgood0.noCollision hgood0.bounded ha0 evCi0
      hrec0 rfl hrecRb hmuts (by rw [hj64_eq]; exact hrsJ) hlen hperm hreadTy hbd hdef
  rw [hj64_eq] at hcan
  have hciEq0 := Except.ok.inj (hld0.symm.trans hld0')
  rw [hci0] at hciEq0
  have hf0 := (Aiur.Value.construct.inj hciEq0).2.2
  simp only [List.cons.injEq] at hf0
  obtain ⟨hnl0Eq, hty0Eq, _⟩ := hf0
  subst hnl0Eq hty0Eq
  have hannR : rulesJ.annot cS₂.env 0 el.type tyA := Decl.annot_of_annotates hann hnfv hbd 0
  have hpinEq : canonRecAnnPin cS₂.E rb rs es cS₂.env 0 rcS.cvR.type = some tyA := by
    rw [hrcS_ty]
    exact canonRecAnnPin_eq_at hrecAtRb hmuts hrsJ hesJ hannR hcan huniq
  have hnfvA : tyA.hasFvar = false :=
    hasFvar_false_of_fvarsBelow0 tyA
      (Ix.Kernel.Model.annot_wscoped hannR (Expr.WScoped.of_not_hasFvar hnfv)).fvarsBelow
  -- Derive `tyA.constsResolve cS₂.env = true` from `scopedHeader_sort_rulesJ_perm` + `Decl.infer_constsResolve`
  have htyShape0 : ∀ nl'' ty'' ni'' nmin'' rules'' owner'',
      ci0 = .construct "KernelTypes::KConstantInfo" "Rec"
        [nl'', ty'', np, ni'', count, nmin'', rules'', .field 0, .field 0, owner'', .field (j : F)] →
      nl'' = .field (el.params.length : F) ∧ ty'' = ty0 := by
    intro nl'' ty'' ni'' nmin'' rules'' owner'' heq
    have hf := (Aiur.Value.construct.inj (hci0.symm.trans heq)).2.2
    simp only [List.cons.injEq] at hf
    exact ⟨hf.1.symm, hf.2.1.symm⟩
  have htmEx0' : Decl.TmExact cS₂.κ 0 (fun _ => .sort .zero) m₁0 0 (Core.posOf el.params tyA) ty0 := by
    rw [hκEq]; exact htmEx0 0 (fun _ => .sort .zero)
  obtain ⟨_, stype0, _, hinf0, _⟩ :=
    scopedHeader_sort_rulesJ_perm hnlLt hperm hnfvA hstore hthm har
      (hrcStart.mono (ext0.trans evCi0.heap_extends)) hef hlf hgood hhdr0 htyShape0 htmEx0'
  have hresA : tyA.constsResolve cS₂.env = true := Decl.infer_constsResolve hinf0 hstore hnfvA
  -- Derive `∀ s, rulesJ.infer cS₂.env 0 tyA s → ∃ u, rulesJ.sort cS₂.env 0 s u` via `Infer.sort_of_sortOrPi`
  have hisSortOrPi : isSortOrPi tyA = true := by
    obtain ⟨dom, body, bm, hpi⟩ := hisPi
    rw [hpi] at hann
    obtain ⟨_, _, _, rfl⟩ := annotates_forallE_inv hann
    rfl
  have hsortAll : ∀ s, rulesJ.infer cS₂.env 0 tyA s → ∃ u, rulesJ.sort cS₂.env 0 s u := by
    intro s hs
    obtain ⟨u, rfl⟩ := Infer.sort_of_sortOrPi hs hisSortOrPi
    exact ⟨u, Red.refl⟩
  refine ⟨tyA, hcan, hann, by rw [hrcS_lps]; exact hnlLt, by rw [hrcS_ty]; exact hbd,
    by rw [hrcS_ty, hrcS_lps]; exact hdef, hpinEq, hresA, hsortAll, ?_⟩
  intro ptr x h m₁ ci nl' ty ni nmin rules owner csCi haH hsubH evCi hldH hciH
  have hgoodH : Core.CoreGood cS₂ csCi := hgood.sub hsubH
  obtain ⟨_, _, tyA', tyV', _, _, hld', hcan', _, htmEx'⟩ :=
    get_ci_rprj_canon_tmExact ht hgoodH.noCollision hgoodH.bounded haH evCi
      hrec0 rfl hrecRb hmuts (by rw [hj64_eq]; exact hrsJ) hlen hperm hreadTy hbd hdef
  rw [hj64_eq] at hcan'
  have htyAEq : tyA' = tyA := Option.some.inj (hcan'.symm.trans hcan)
  subst htyAEq
  have hciEq' := Except.ok.inj (hldH.symm.trans hld')
  rw [hciH] at hciEq'
  have hf' := (Aiur.Value.construct.inj hciEq').2.2
  simp only [List.cons.injEq] at hf'
  refine ⟨by rw [hrcS_lps]; exact hf'.1, fun _ => .sort .zero, ?_⟩
  rw [hrcS_lps, hf'.2.1, hκEq]
  exact htmEx' 0 (fun _ => .sort .zero)

/-! ## Section 2: `wrap_rel` arm (`form = 2`) for `StoredRecsRun` (`leanRecEq_of_wrapRel`) -/

/-- Multi-step Lean wrapper consumption: `k` applications of `consumeLeanOnce find?` with
`leanWrapperHead = true` at each step. -/
inductive ConsumeLeanSteps (find? : Key .anon → Option (ConstantInfo .anon)) :
    Nat → Expr .anon → Expr .anon → Prop where
  | zero (g : Expr .anon) : ConsumeLeanSteps find? 0 g g
  | step {k : Nat} {g a b : Expr .anon} :
      leanWrapperHead g = true →
      consumeLeanOnce find? g = some a →
      ConsumeLeanSteps find? k a b →
      ConsumeLeanSteps find? (k + 1) g b

private theorem exprSize_mkAppN_ge : ∀ (g : Expr .anon) (zs : List (Expr .anon)),
    exprSize g ≤ exprSize (Expr.mkAppN g zs)
  | _, [] => Nat.le_refl _
  | g, z :: zs => by
    change exprSize g ≤ exprSize (Expr.mkAppN (.app g z) zs)
    have h1 := exprSize_mkAppN_ge (.app g z) zs
    have h2 : exprSize g < exprSize (.app g z) := by simp only [exprSize]; omega
    omega

private theorem mkAppN_getAppFn_getAppArgs :
    ∀ (e : Expr .anon), Expr.mkAppN e.getAppFn e.getAppArgs = e
  | .app f a => by
    simp only [Expr.getAppFn, Expr.getAppArgs]
    rw [mkAppN_append, mkAppN_getAppFn_getAppArgs f]
    rfl
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lam _ _ _ | .forallE _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ => rfl

private theorem exprSize_mkAppN_gt_mem :
    ∀ (f : Expr .anon) (args : List (Expr .anon)) (a : Expr .anon),
      a ∈ args → exprSize a < exprSize (Expr.mkAppN f args)
  | _, [], _, h => nomatch h
  | f, x :: xs, a, h => by
    change exprSize a < exprSize (Expr.mkAppN (.app f x) xs)
    rcases List.mem_cons.mp h with rfl | hxs
    · have h1 := exprSize_mkAppN_ge (.app f a) xs
      have h2 : exprSize a < exprSize (.app f a) := by simp only [exprSize]; omega
      omega
    · exact exprSize_mkAppN_gt_mem (.app f x) xs a hxs

/-- Every single step of `consumeLeanOnce` strictly decreases `exprSize`. -/
theorem consumeLeanOnce_exprSize_lt {find? : Key .anon → Option (ConstantInfo .anon)}
    {g a : Expr .anon} (h : consumeLeanOnce find? g = some a) :
    exprSize a < exprSize g := by
  unfold consumeLeanOnce at h
  cases hfn : g.getAppFn <;> simp only [hfn] at h
  case const w us =>
    cases hargs : g.getAppArgs with
    | nil => simp only [hargs] at h; cases h
    | cons a' rest =>
      simp only [hargs] at h
      split at h
      · obtain rfl := Option.some.inj h
        have hmk : Expr.mkAppN (.const w us) (a' :: rest) = g := by
          rw [← hfn, ← hargs]; exact mkAppN_getAppFn_getAppArgs g
        rw [← hmk]
        exact exprSize_mkAppN_gt_mem (.const w us) (a' :: rest) a' List.mem_cons_self
      · cases h
  all_goals cases h

/-- Multi-step Lean wrapper consumption never increases `exprSize`. -/
theorem consumeLeanSteps_exprSize_le {find? : Key .anon → Option (ConstantInfo .anon)}
    {k : Nat} {g a : Expr .anon} (h : ConsumeLeanSteps find? k g a) :
    exprSize a + k ≤ exprSize g := by
  induction h with
  | zero _ => omega
  | step _ h1 _ ih =>
    have hlt := consumeLeanOnce_exprSize_lt h1
    omega

private theorem letFree_mkAppN_fn : ∀ (f : Expr .anon) (args : List (Expr .anon)),
    letFree (Expr.mkAppN f args) = true → letFree f = true
  | _, [], h => h
  | f, x :: xs, h => by
    change letFree (Expr.mkAppN (.app f x) xs) = true at h
    have hfx := letFree_mkAppN_fn (.app f x) xs h
    simp only [letFree, Bool.and_eq_true] at hfx
    exact hfx.1

private theorem letFree_mkAppN_arg :
    ∀ (f : Expr .anon) (args : List (Expr .anon)),
      letFree (Expr.mkAppN f args) = true → ∀ a ∈ args, letFree a = true
  | _, [], _, _, h => nomatch h
  | f, x :: xs, hlf, a, ha => by
    change letFree (Expr.mkAppN (.app f x) xs) = true at hlf
    rcases List.mem_cons.mp ha with rfl | hxs
    · have hfx := letFree_mkAppN_fn (.app f a) xs hlf
      simp only [letFree, Bool.and_eq_true] at hfx; exact hfx.2
    · exact letFree_mkAppN_arg (.app f x) xs hlf a hxs

private theorem hasFvar_mkAppN_fn : ∀ (f : Expr .anon) (args : List (Expr .anon)),
    (Expr.mkAppN f args).hasFvar = false → f.hasFvar = false
  | _, [], h => h
  | f, x :: xs, h => by
    change (Expr.mkAppN (.app f x) xs).hasFvar = false at h
    have hfx := hasFvar_mkAppN_fn (.app f x) xs h
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfx
    exact hfx.1

private theorem hasFvar_mkAppN_arg :
    ∀ (f : Expr .anon) (args : List (Expr .anon)),
      (Expr.mkAppN f args).hasFvar = false → ∀ a ∈ args, a.hasFvar = false
  | _, [], _, _, h => nomatch h
  | f, x :: xs, hfv, a, ha => by
    change (Expr.mkAppN (.app f x) xs).hasFvar = false at hfv
    rcases List.mem_cons.mp ha with rfl | hxs
    · have hfx := hasFvar_mkAppN_fn (.app f a) xs hfv
      simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfx; exact hfx.2
    · exact hasFvar_mkAppN_arg (.app f x) xs hfv a hxs

private theorem allLevelParamsDefined_mkAppN_fn {lps : List LevelParam} :
    ∀ (f : Expr .anon) (args : List (Expr .anon)),
      (Expr.mkAppN f args).allLevelParamsDefined lps = true → f.allLevelParamsDefined lps = true
  | _, [], h => h
  | f, x :: xs, h => by
    change (Expr.mkAppN (.app f x) xs).allLevelParamsDefined lps = true at h
    have hfx := allLevelParamsDefined_mkAppN_fn (.app f x) xs h
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at hfx
    exact hfx.1

private theorem allLevelParamsDefined_mkAppN_arg {lps : List LevelParam} :
    ∀ (f : Expr .anon) (args : List (Expr .anon)),
      (Expr.mkAppN f args).allLevelParamsDefined lps = true →
      ∀ a ∈ args, a.allLevelParamsDefined lps = true
  | _, [], _, _, h => nomatch h
  | f, x :: xs, hdef, a, ha => by
    change (Expr.mkAppN (.app f x) xs).allLevelParamsDefined lps = true at hdef
    rcases List.mem_cons.mp ha with rfl | hxs
    · have hfx := allLevelParamsDefined_mkAppN_fn (.app f a) xs hdef
      simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at hfx; exact hfx.2
    · exact allLevelParamsDefined_mkAppN_arg (.app f x) xs hdef a hxs

private theorem consumeLeanOnce_props {find? : Key .anon → Option (ConstantInfo .anon)}
    {lps : List LevelParam} {g a : Expr .anon}
    (h : consumeLeanOnce find? g = some a)
    (hlf : letFree g = true) (hfv : g.hasFvar = false)
    (hlps : g.allLevelParamsDefined lps = true) :
    letFree a = true ∧ a.hasFvar = false ∧ a.allLevelParamsDefined lps = true := by
  unfold consumeLeanOnce at h
  cases hfn : g.getAppFn <;> simp only [hfn] at h
  case const w us =>
    cases hargs : g.getAppArgs with
    | nil => simp only [hargs] at h; cases h
    | cons a' rest =>
      simp only [hargs] at h
      split at h
      · obtain rfl := Option.some.inj h
        have hmk : Expr.mkAppN (.const w us) (a' :: rest) = g := by
          rw [← hfn, ← hargs]; exact mkAppN_getAppFn_getAppArgs g
        rw [← hmk] at hlf hfv hlps
        exact ⟨letFree_mkAppN_arg _ _ hlf a' List.mem_cons_self,
          hasFvar_mkAppN_arg _ _ hfv a' List.mem_cons_self,
          allLevelParamsDefined_mkAppN_arg _ _ hlps a' List.mem_cons_self⟩
      · cases h
  all_goals cases h

theorem exprSize_resetMeta : ∀ (e : Expr .anon), exprSize e.resetMeta = exprSize e
  | .bvar _ | .sort _ | .const _ _ | .lit _ => rfl
  | .fvar _ ty => by simp [Expr.resetMeta, exprSize, exprSize_resetMeta ty]
  | .app f a => by simp [Expr.resetMeta, exprSize, exprSize_resetMeta f, exprSize_resetMeta a]
  | .lam t b _ => by simp [Expr.resetMeta, exprSize, exprSize_resetMeta t, exprSize_resetMeta b]
  | .forallE t b _ => by simp [Expr.resetMeta, exprSize, exprSize_resetMeta t, exprSize_resetMeta b]
  | .letE t v b _ => by
    simp [Expr.resetMeta, exprSize, exprSize_resetMeta t, exprSize_resetMeta v, exprSize_resetMeta b]
  | .proj _ _ e => by simp [Expr.resetMeta, exprSize, exprSize_resetMeta e]

private theorem letFree_liftLooseBVars : ∀ (e : Expr .anon) (k c : Nat),
    letFree e = true → letFree (e.liftLooseBVars k c) = true
  | .bvar _, _, _, _ => by simp only [Expr.liftLooseBVars]; split <;> rfl
  | .fvar _ _, _, _, _ | .sort _, _, _, _ | .const _ _, _, _, _ | .lit _, _, _, _ => rfl
  | .app f a, k, c, h => by
    simp only [letFree, Bool.and_eq_true] at h
    simp [Expr.liftLooseBVars, letFree, letFree_liftLooseBVars f k c h.1,
      letFree_liftLooseBVars a k c h.2]
  | .lam t b _, k, c, h => by
    simp only [letFree, Bool.and_eq_true] at h
    simp [Expr.liftLooseBVars, letFree, letFree_liftLooseBVars t k c h.1,
      letFree_liftLooseBVars b k (c + 1) h.2]
  | .forallE t b _, k, c, h => by
    simp only [letFree, Bool.and_eq_true] at h
    simp [Expr.liftLooseBVars, letFree, letFree_liftLooseBVars t k c h.1,
      letFree_liftLooseBVars b k (c + 1) h.2]
  | .letE _ _ _ _, _, _, h => by simp [letFree] at h
  | .proj _ _ e, k, c, h => by
    simp [Expr.liftLooseBVars, letFree, letFree_liftLooseBVars e k c h]

private theorem letFree_instantiate1Lift : ∀ (b v : Expr .anon) (d : Nat),
    letFree b = true → letFree v = true → letFree (b.instantiate1Lift v d) = true
  | .bvar i, v, d, _, hv => by
    simp only [Expr.instantiate1Lift]
    split
    · exact letFree_liftLooseBVars v d 0 hv
    · split <;> rfl
  | .fvar _ _, _, _, _, _ | .sort _, _, _, _, _ | .const _ _, _, _, _, _ | .lit _, _, _, _, _ => rfl
  | .app f a, v, d, hb, hv => by
    simp only [letFree, Bool.and_eq_true] at hb
    simp [Expr.instantiate1Lift, letFree, letFree_instantiate1Lift f v d hb.1 hv,
      letFree_instantiate1Lift a v d hb.2 hv]
  | .lam t b _, v, d, hb, hv => by
    simp only [letFree, Bool.and_eq_true] at hb
    simp [Expr.instantiate1Lift, letFree, letFree_instantiate1Lift t v d hb.1 hv,
      letFree_instantiate1Lift b v (d + 1) hb.2 hv]
  | .forallE t b _, v, d, hb, hv => by
    simp only [letFree, Bool.and_eq_true] at hb
    simp [Expr.instantiate1Lift, letFree, letFree_instantiate1Lift t v d hb.1 hv,
      letFree_instantiate1Lift b v (d + 1) hb.2 hv]
  | .letE _ _ _ _, _, _, hb, _ => by simp [letFree] at hb
  | .proj _ _ e, v, d, hb, hv => by
    simp [Expr.instantiate1Lift, letFree, letFree_instantiate1Lift e v d hb hv]

private theorem letFree_zetaLets : ∀ (e : Expr .anon), letFree (zetaLets e) = true
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lit _ => rfl
  | .app f a => by simp [zetaLets, letFree, letFree_zetaLets f, letFree_zetaLets a]
  | .lam t b _ => by simp [zetaLets, letFree, letFree_zetaLets t, letFree_zetaLets b]
  | .forallE t b _ => by simp [zetaLets, letFree, letFree_zetaLets t, letFree_zetaLets b]
  | .letE _ v b _ => letFree_instantiate1Lift (zetaLets b) (zetaLets v) 0
      (letFree_zetaLets b) (letFree_zetaLets v)
  | .proj _ _ e => by simp [zetaLets, letFree, letFree_zetaLets e]

private theorem leanBoth_differ_left {α β : Type} (y : Except LeanRecFail β) :
    leanBoth (.error .differ : Except LeanRecFail α) y = .error .differ := by
  cases y <;> rfl

private theorem leanBoth_differ_right {α β : Type} (x : Except LeanRecFail α) :
    leanBoth x (.error .differ : Except LeanRecFail β) = .error .differ := by
  cases x with
  | ok _ => rfl
  | error e => cases e <;> rfl

/-- When two `letFree` expressions have different `exprSize` (with `g.hasFvar = false`),
`leanPlain` always returns `.error .differ` (never `.ok` or `.error .undecided`). -/
theorem leanPlain_differ_of_exprSize_ne {lps : List LevelParam} :
    ∀ (g d : Expr .anon),
      g.hasFvar = false →
      exprSize g ≠ exprSize d →
      leanPlain lps g d = .error .differ
  | .bvar _, .bvar _, _, hne => absurd rfl hne
  | .sort _, .sort _, _, hne => absurd rfl hne
  | .const _ _, .const _ _, _, hne => absurd rfl hne
  | .lit _, .lit _, _, hne => absurd rfl hne
  | .fvar _ _, _, hfv, _ => by simp [Expr.hasFvar] at hfv
  | .app f a, .app f' a', hfv, hne => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [exprSize] at hne
    rw [leanPlain]
    by_cases hf : exprSize f ≠ exprSize f'
    · rw [leanPlain_differ_of_exprSize_ne f f' hfv.1 hf, leanBoth_differ_left]; rfl
    · have ha : exprSize a ≠ exprSize a' := by omega
      rw [leanPlain_differ_of_exprSize_ne a a' hfv.2 ha, leanBoth_differ_right]; rfl
  | .lam t b _, .lam t' b' _, hfv, hne => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [exprSize] at hne
    rw [leanPlain]
    by_cases ht : exprSize t ≠ exprSize t'
    · rw [leanPlain_differ_of_exprSize_ne t t' hfv.1 ht, leanBoth_differ_left]; rfl
    · have hb : exprSize b ≠ exprSize b' := by omega
      rw [leanPlain_differ_of_exprSize_ne b b' hfv.2 hb, leanBoth_differ_right]; rfl
  | .forallE t b _, .forallE t' b' _, hfv, hne => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [exprSize] at hne
    rw [leanPlain]
    by_cases ht : exprSize t ≠ exprSize t'
    · rw [leanPlain_differ_of_exprSize_ne t t' hfv.1 ht, leanBoth_differ_left]; rfl
    · have hb : exprSize b ≠ exprSize b' := by omega
      rw [leanPlain_differ_of_exprSize_ne b b' hfv.2 hb, leanBoth_differ_right]; rfl
  | .proj s i e, .proj s' i' e', hfv, hne => by
    simp only [exprSize] at hne
    rw [leanPlain]
    split
    · rw [leanPlain_differ_of_exprSize_ne e e' hfv (by omega)]; rfl
    · rfl
  | .bvar _, .fvar _ _, _, _ | .bvar _, .sort _, _, _ | .bvar _, .const _ _, _, _
  | .bvar _, .app _ _, _, _ | .bvar _, .lam _ _ _, _, _ | .bvar _, .forallE _ _ _, _, _
  | .bvar _, .letE _ _ _ _, _, _ | .bvar _, .lit _, _, _ | .bvar _, .proj _ _ _, _, _
  | .sort _, .bvar _, _, _ | .sort _, .fvar _ _, _, _ | .sort _, .const _ _, _, _
  | .sort _, .app _ _, _, _ | .sort _, .lam _ _ _, _, _ | .sort _, .forallE _ _ _, _, _
  | .sort _, .letE _ _ _ _, _, _ | .sort _, .lit _, _, _ | .sort _, .proj _ _ _, _, _
  | .const _ _, .bvar _, _, _ | .const _ _, .fvar _ _, _, _ | .const _ _, .sort _, _, _
  | .const _ _, .app _ _, _, _ | .const _ _, .lam _ _ _, _, _ | .const _ _, .forallE _ _ _, _, _
  | .const _ _, .letE _ _ _ _, _, _ | .const _ _, .lit _, _, _ | .const _ _, .proj _ _ _, _, _
  | .app _ _, .bvar _, _, _ | .app _ _, .fvar _ _, _, _ | .app _ _, .sort _, _, _
  | .app _ _, .const _ _, _, _ | .app _ _, .lam _ _ _, _, _ | .app _ _, .forallE _ _ _, _, _
  | .app _ _, .letE _ _ _ _, _, _ | .app _ _, .lit _, _, _ | .app _ _, .proj _ _ _, _, _
  | .lam _ _ _, .bvar _, _, _ | .lam _ _ _, .fvar _ _, _, _ | .lam _ _ _, .sort _, _, _
  | .lam _ _ _, .const _ _, _, _ | .lam _ _ _, .app _ _, _, _ | .lam _ _ _, .forallE _ _ _, _, _
  | .lam _ _ _, .letE _ _ _ _, _, _ | .lam _ _ _, .lit _, _, _ | .lam _ _ _, .proj _ _ _, _, _
  | .forallE _ _ _, .bvar _, _, _ | .forallE _ _ _, .fvar _ _, _, _ | .forallE _ _ _, .sort _, _, _
  | .forallE _ _ _, .const _ _, _, _ | .forallE _ _ _, .app _ _, _, _ | .forallE _ _ _, .lam _ _ _, _, _
  | .forallE _ _ _, .letE _ _ _ _, _, _ | .forallE _ _ _, .lit _, _, _ | .forallE _ _ _, .proj _ _ _, _, _
  | .letE _ _ _ _, _, _, _
  | .lit _, .bvar _, _, _ | .lit _, .fvar _ _, _, _ | .lit _, .sort _, _, _
  | .lit _, .const _ _, _, _ | .lit _, .app _ _, _, _ | .lit _, .lam _ _ _, _, _
  | .lit _, .forallE _ _ _, _, _ | .lit _, .letE _ _ _ _, _, _ | .lit _, .proj _ _ _, _, _
  | .proj _ _ _, .bvar _, _, _ | .proj _ _ _, .fvar _ _, _, _ | .proj _ _ _, .sort _, _, _
  | .proj _ _ _, .const _ _, _, _ | .proj _ _ _, .app _ _, _, _ | .proj _ _ _, .lam _ _ _, _, _
  | .proj _ _ _, .forallE _ _ _, _, _ | .proj _ _ _, .letE _ _ _ _, _, _ | .proj _ _ _, .lit _, _, _ =>
    rfl

/-- `leanPlainZ` returns `.error .differ` whenever `exprSize g ≠ exprSize (zetaIf z d)`. -/
theorem leanPlainZ_differ_of_exprSize_ne {lps : List LevelParam} (z : Bool) :
    ∀ (g d : Expr .anon),
      g.hasFvar = false →
      exprSize g ≠ exprSize (zetaIf z d) →
      leanPlainZ lps z g d = .error .differ
  | g, .letE t v b m, hfv, hne => by
    rw [leanPlainZ]
    cases z with
    | false => rfl
    | true => exact leanPlain_differ_of_exprSize_ne g (zetaLets (.letE t v b m)) hfv hne
  | .bvar _, .bvar _, _, hne => by
    cases z <;> simp [zetaIf, zetaLets, exprSize] at hne
  | .sort _, .sort _, _, hne => by
    cases z <;> simp [zetaIf, zetaLets, exprSize] at hne
  | .const _ _, .const _ _, _, hne => by
    cases z <;> simp [zetaIf, zetaLets, exprSize] at hne
  | .lit _, .lit _, _, hne => by
    cases z <;> simp [zetaIf, zetaLets, exprSize] at hne
  | .fvar _ _, _, hfv, _ => by simp [Expr.hasFvar] at hfv
  | .app f a, .app f' a', hfv, hne => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    have hsz : exprSize (zetaIf z (.app f' a')) = exprSize (zetaIf z f') + exprSize (zetaIf z a') + 1 := by
      cases z <;> simp [zetaIf, zetaLets, exprSize]
    rw [hsz] at hne; simp only [exprSize] at hne
    rw [leanPlainZ]
    by_cases hf : exprSize f ≠ exprSize (zetaIf z f')
    · rw [leanPlainZ_differ_of_exprSize_ne z f f' hfv.1 hf, leanBoth_differ_left]; rfl
    · have ha : exprSize a ≠ exprSize (zetaIf z a') := by omega
      rw [leanPlainZ_differ_of_exprSize_ne z a a' hfv.2 ha, leanBoth_differ_right]; rfl
  | .lam t b _, .lam t' b' m', hfv, hne => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    have hsz : exprSize (zetaIf z (.lam t' b' m')) = exprSize (zetaIf z t') + exprSize (zetaIf z b') + 1 := by
      cases z <;> simp [zetaIf, zetaLets, exprSize]
    rw [hsz] at hne; simp only [exprSize] at hne
    rw [leanPlainZ]
    by_cases ht : exprSize t ≠ exprSize (zetaIf z t')
    · rw [leanPlainZ_differ_of_exprSize_ne z t t' hfv.1 ht, leanBoth_differ_left]; rfl
    · have hb : exprSize b ≠ exprSize (zetaIf z b') := by omega
      rw [leanPlainZ_differ_of_exprSize_ne z b b' hfv.2 hb, leanBoth_differ_right]; rfl
  | .forallE t b _, .forallE t' b' m', hfv, hne => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    have hsz : exprSize (zetaIf z (.forallE t' b' m')) = exprSize (zetaIf z t') + exprSize (zetaIf z b') + 1 := by
      cases z <;> simp [zetaIf, zetaLets, exprSize]
    rw [hsz] at hne; simp only [exprSize] at hne
    rw [leanPlainZ]
    by_cases ht : exprSize t ≠ exprSize (zetaIf z t')
    · rw [leanPlainZ_differ_of_exprSize_ne z t t' hfv.1 ht, leanBoth_differ_left]; rfl
    · have hb : exprSize b ≠ exprSize (zetaIf z b') := by omega
      rw [leanPlainZ_differ_of_exprSize_ne z b b' hfv.2 hb, leanBoth_differ_right]; rfl
  | .proj s i e, .proj s' i' e', hfv, hne => by
    have hsz : exprSize (zetaIf z (.proj s' i' e')) = exprSize (zetaIf z e') + 1 := by
      cases z <;> simp [zetaIf, zetaLets, exprSize]
    rw [hsz] at hne; simp only [exprSize] at hne
    rw [leanPlainZ]
    split
    · rw [leanPlainZ_differ_of_exprSize_ne z e e' hfv (by omega)]; rfl
    · rfl
  | .bvar _, .fvar _ _, _, _ | .bvar _, .sort _, _, _ | .bvar _, .const _ _, _, _
  | .bvar _, .app _ _, _, _ | .bvar _, .lam _ _ _, _, _ | .bvar _, .forallE _ _ _, _, _
  | .bvar _, .lit _, _, _ | .bvar _, .proj _ _ _, _, _
  | .sort _, .bvar _, _, _ | .sort _, .fvar _ _, _, _ | .sort _, .const _ _, _, _
  | .sort _, .app _ _, _, _ | .sort _, .lam _ _ _, _, _ | .sort _, .forallE _ _ _, _, _
  | .sort _, .lit _, _, _ | .sort _, .proj _ _ _, _, _
  | .const _ _, .bvar _, _, _ | .const _ _, .fvar _ _, _, _ | .const _ _, .sort _, _, _
  | .const _ _, .app _ _, _, _ | .const _ _, .lam _ _ _, _, _ | .const _ _, .forallE _ _ _, _, _
  | .const _ _, .lit _, _, _ | .const _ _, .proj _ _ _, _, _
  | .app _ _, .bvar _, _, _ | .app _ _, .fvar _ _, _, _ | .app _ _, .sort _, _, _
  | .app _ _, .const _ _, _, _ | .app _ _, .lam _ _ _, _, _ | .app _ _, .forallE _ _ _, _, _
  | .app _ _, .lit _, _, _ | .app _ _, .proj _ _ _, _, _
  | .lam _ _ _, .bvar _, _, _ | .lam _ _ _, .fvar _ _, _, _ | .lam _ _ _, .sort _, _, _
  | .lam _ _ _, .const _ _, _, _ | .lam _ _ _, .app _ _, _, _ | .lam _ _ _, .forallE _ _ _, _, _
  | .lam _ _ _, .lit _, _, _ | .lam _ _ _, .proj _ _ _, _, _
  | .forallE _ _ _, .bvar _, _, _ | .forallE _ _ _, .fvar _ _, _, _ | .forallE _ _ _, .sort _, _, _
  | .forallE _ _ _, .const _ _, _, _ | .forallE _ _ _, .app _ _, _, _ | .forallE _ _ _, .lam _ _ _, _, _
  | .forallE _ _ _, .lit _, _, _ | .forallE _ _ _, .proj _ _ _, _, _
  | .letE _ _ _ _, .bvar _, _, _ | .letE _ _ _ _, .fvar _ _, _, _ | .letE _ _ _ _, .sort _, _, _
  | .letE _ _ _ _, .const _ _, _, _ | .letE _ _ _ _, .app _ _, _, _ | .letE _ _ _ _, .lam _ _ _, _, _
  | .letE _ _ _ _, .forallE _ _ _, _, _ | .letE _ _ _ _, .lit _, _, _ | .letE _ _ _ _, .proj _ _ _, _, _
  | .lit _, .bvar _, _, _ | .lit _, .fvar _ _, _, _ | .lit _, .sort _, _, _
  | .lit _, .const _ _, _, _ | .lit _, .app _ _, _, _ | .lit _, .lam _ _ _, _, _
  | .lit _, .forallE _ _ _, _, _ | .lit _, .proj _ _ _, _, _
  | .proj _ _ _, .bvar _, _, _ | .proj _ _ _, .fvar _ _, _, _ | .proj _ _ _, .sort _, _, _
  | .proj _ _ _, .const _ _, _, _ | .proj _ _ _, .app _ _, _, _ | .proj _ _ _, .lam _ _ _, _, _
  | .proj _ _ _, .forallE _ _ _, _, _ | .proj _ _ _, .lit _, _, _ =>
    rfl

/-- `leanDomAddr` consumes exactly `k` wrapper layers and returns `.ok (a, acc + k)`. -/
theorem leanDomAddr_of_consumeLeanSteps {find? : Key .anon → Option (ConstantInfo .anon)}
    {lps : List LevelParam} {z : Bool} {k : Nat} {g a d : Expr .anon}
    (hsteps : ConsumeLeanSteps find? k g a)
    (hlf : letFree g = true) (hfv : g.hasFvar = false)
    (hlps : g.allLevelParamsDefined lps = true)
    (hrm : a.resetMeta = (zetaIf z d).resetMeta) :
    ∀ (fuel acc : Nat), k < fuel →
      leanDomAddr find? lps z fuel acc g d = .ok (a, acc + k) := by
  induction hsteps with
  | zero g =>
    intro fuel acc hlt
    cases fuel with
    | zero => omega
    | succ fuel' =>
      unfold leanDomAddr
      rw [leanPlainZ_of_zetaIf_resetMeta_eq z hlf hfv hlps hrm]
      rfl
  | @step k' g₁ a₁ b hhead h1 hrest ih =>
    intro fuel acc hlt
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hsz_b : exprSize b = exprSize (zetaIf z d) := by
        rw [← exprSize_resetMeta b, hrm, exprSize_resetMeta]
      have hsz_le := consumeLeanSteps_exprSize_le hrest
      have hsz_lt := consumeLeanOnce_exprSize_lt h1
      have hne : exprSize g₁ ≠ exprSize (zetaIf z d) := by omega
      unfold leanDomAddr
      rw [leanPlainZ_differ_of_exprSize_ne z g₁ d hfv hne]
      dsimp only
      rw [hhead, ite_eq_left rfl, h1]
      obtain ⟨hlf1, hfv1, hlps1⟩ := consumeLeanOnce_props h1 hlf hfv hlps
      have hrec := ih hlf1 hfv1 hlps1 hrm fuel' (acc + 1) (by omega)
      rw [show acc + 1 + k' = acc + (k' + 1) by omega] at hrec
      exact hrec

/-- In `.anon` mode, `leanDom` consumes `k` Lean wrapper layers and returns `.ok (a, k)`. -/
theorem leanDom_of_consumeLeanSteps {find? : Key .anon → Option (ConstantInfo .anon)}
    {lps : List LevelParam} {z : Bool} {k : Nat} {g a d : Expr .anon}
    (hsteps : ConsumeLeanSteps find? k g a)
    (hlf : letFree g = true) (hfv : g.hasFvar = false)
    (hlps : g.allLevelParamsDefined lps = true)
    (hrm : a.resetMeta = (zetaIf z d).resetMeta) :
    leanDom find? lps z g d = .ok (a, k) := by
  unfold leanDom sourceConsumption
  dsimp only
  have hle := consumeLeanSteps_exprSize_le hsteps
  simpa using leanDomAddr_of_consumeLeanSteps hsteps hlf hfv hlps hrm (exprSize g + 1) 0 (by omega)

/-- Fuel-indexed wrapper-aware binder/spine structural match between generated `g`, stored `d`,
output `out`, and per-binder consumption depths `ds`. Generalizes `ZetaAtFuel` to support both
`kexpr_struct_eq = 1` (`k = 0`, `out = g`) and `wrap_rel = 1` (`form = 2`, `k ≥ 0`, `out ≠ g`). -/
def WrapAtFuel (find? : Key .anon → Option (ConstantInfo .anon)) (z : Bool) :
    Nat → LeanPos → Expr .anon → Expr .anon → Expr .anon → List Nat → Prop
  | 0, _, _, _, _, _ => False
  | _ + 1, .lean, t, t', out, ds =>
      ∃ k, ConsumeLeanSteps find? k t out ∧ out.resetMeta = (zetaIf z t').resetMeta ∧ ds = [k]
  | _ + 1, .plain, t, t', out, ds =>
      t.resetMeta = (zetaIf z t').resetMeta ∧ out = t ∧ ds = []
  | fuel + 1, .motive, t, t', out, ds =>
      ∃ cs, WrapBindersFuel find? z fuel (motivePos t) .plain t t' out cs ∧ ds = cs.flatten
  | fuel + 1, .minor n, t, t', out, ds =>
      ∃ cs, WrapBindersFuel find? z fuel (minorPos n t) .plain t t' out cs ∧ ds = cs.flatten
  | fuel + 1, .ih, t, t', out, ds =>
      ∃ cs, WrapBindersFuel find? z fuel (ihPos t) .plain t t' out cs ∧ ds = cs.flatten
where
  WrapBindersFuel (find? : Key .anon → Option (ConstantInfo .anon)) (z : Bool) :
      Nat → List LeanPos → LeanEnd → Expr .anon → Expr .anon → Expr .anon →
      List (List Nat) → Prop
    | 0, _, _, _, _, _, _ => False
    | _ + 1, [], .plain, g, d, out, ds =>
        g.resetMeta = (zetaIf z d).resetMeta ∧ out = g ∧ ds = []
    | fuel + 1, [], .spine n, g, d, out, ds =>
        WrapSpineFuel find? z fuel n g d out ds
    | fuel + 1, p :: ps, e, .forallE t b m, .forallE t' b' m', out, ds =>
        ∃ x y cx cy,
          WrapAtFuel find? z fuel p t t' x cx ∧
          WrapBindersFuel find? z fuel ps e b b' y cy ∧
          out = .forallE x y { m' with pw := m.pw } ∧ ds = cx :: cy
    | fuel + 1, p :: ps, e, .lam t b m, .lam t' b' m', out, ds =>
        ∃ x y cx cy,
          WrapAtFuel find? z fuel p t t' x cx ∧
          WrapBindersFuel find? z fuel ps e b b' y cy ∧
          out = .lam x y { m' with pw := m.pw } ∧ ds = cx :: cy
    | _ + 1, _ :: _, _, _, _, _, _ => False
  WrapSpineFuel (find? : Key .anon → Option (ConstantInfo .anon)) (z : Bool) :
      Nat → Nat → Expr .anon → Expr .anon → Expr .anon → List (List Nat) → Prop
    | 0, _, _, _, _, _ => False
    | _ + 1, 0, g, d, out, ds =>
        g.resetMeta = (zetaIf z d).resetMeta ∧ out = g ∧ ds = []
    | fuel + 1, n + 1, .app f a, .app f' a', out, ds =>
        ∃ x y cs cy,
          WrapSpineFuel find? z fuel n f f' x cs ∧
          WrapBindersFuel find? z fuel (List.replicate (leadingLams a) .lean) .plain a a' y cy ∧
          out = .app x y ∧ ds = cs ++ [cy.flatten]
    | _ + 1, _ + 1, _, _, _, _ => False

mutual

theorem leanBinders_of_wrapBindersFuel {find? : Key .anon → Option (ConstantInfo .anon)}
    {lps : List LevelParam} (z : Bool) :
    ∀ (fuel : Nat) (ps : List LeanPos) (e : LeanEnd) (g d out : Expr .anon) (ds : List (List Nat)),
      letFree g = true →
      g.hasFvar = false →
      g.allLevelParamsDefined lps = true →
      WrapAtFuel.WrapBindersFuel find? z fuel ps e g d out ds →
      leanBinders find? lps z fuel ps e g d = .ok (out, ds)
  | 0, _, _, _, _, _, _, _, _, _, h => False.elim h
  | _ + 1, [], .plain, g, d, out, ds, hlf, hfv, hlps, h => by
    obtain ⟨hrm, rfl, rfl⟩ := h
    unfold leanBinders
    rw [leanPlainZ_of_zetaIf_resetMeta_eq z hlf hfv hlps hrm]
    rfl
  | fuel + 1, [], .spine n, g, d, out, ds, hlf, hfv, hlps, hsp => by
    unfold leanBinders
    exact leanSpine_of_wrapSpineFuel z fuel n g d out ds hlf hfv hlps hsp
  | fuel + 1, p :: ps, e, .forallE t b m, .forallE t' b' m', out, ds, hlf, hfv, hlps, h => by
    obtain ⟨x, y, cx, cy, ht, hb, rfl, rfl⟩ := h
    simp only [letFree, Expr.hasFvar, Expr.allLevelParamsDefined, Bool.and_eq_true,
      Bool.or_eq_false_iff] at hlf hfv hlps
    unfold leanBinders
    rw [leanAt_of_wrapAtFuel z fuel p t t' x cx hlf.1 hfv.1 hlps.1.1 ht,
        leanBinders_of_wrapBindersFuel z fuel ps e b b' y cy hlf.2 hfv.2 hlps.1.2 hb]
    rfl
  | fuel + 1, p :: ps, e, .lam t b m, .lam t' b' m', out, ds, hlf, hfv, hlps, h => by
    obtain ⟨x, y, cx, cy, ht, hb, rfl, rfl⟩ := h
    simp only [letFree, Expr.hasFvar, Expr.allLevelParamsDefined, Bool.and_eq_true,
      Bool.or_eq_false_iff] at hlf hfv hlps
    unfold leanBinders
    rw [leanAt_of_wrapAtFuel z fuel p t t' x cx hlf.1 hfv.1 hlps.1.1 ht,
        leanBinders_of_wrapBindersFuel z fuel ps e b b' y cy hlf.2 hfv.2 hlps.1.2 hb]
    rfl
  | _ + 1, _ :: _, _, .forallE _ _ _, .bvar _, _, _, _, _, _, h
  | _ + 1, _ :: _, _, .forallE _ _ _, .fvar _ _, _, _, _, _, _, h
  | _ + 1, _ :: _, _, .forallE _ _ _, .sort _, _, _, _, _, _, h
  | _ + 1, _ :: _, _, .forallE _ _ _, .const _ _, _, _, _, _, _, h
  | _ + 1, _ :: _, _, .forallE _ _ _, .app _ _, _, _, _, _, _, h
  | _ + 1, _ :: _, _, .forallE _ _ _, .lam _ _ _, _, _, _, _, _, h
  | _ + 1, _ :: _, _, .forallE _ _ _, .letE _ _ _ _, _, _, _, _, _, h
  | _ + 1, _ :: _, _, .forallE _ _ _, .lit _, _, _, _, _, _, h
  | _ + 1, _ :: _, _, .forallE _ _ _, .proj _ _ _, _, _, _, _, _, h
  | _ + 1, _ :: _, _, .lam _ _ _, .bvar _, _, _, _, _, _, h
  | _ + 1, _ :: _, _, .lam _ _ _, .fvar _ _, _, _, _, _, _, h
  | _ + 1, _ :: _, _, .lam _ _ _, .sort _, _, _, _, _, _, h
  | _ + 1, _ :: _, _, .lam _ _ _, .const _ _, _, _, _, _, _, h
  | _ + 1, _ :: _, _, .lam _ _ _, .app _ _, _, _, _, _, _, h
  | _ + 1, _ :: _, _, .lam _ _ _, .forallE _ _ _, _, _, _, _, _, h
  | _ + 1, _ :: _, _, .lam _ _ _, .letE _ _ _ _, _, _, _, _, _, h
  | _ + 1, _ :: _, _, .lam _ _ _, .lit _, _, _, _, _, _, h
  | _ + 1, _ :: _, _, .lam _ _ _, .proj _ _ _, _, _, _, _, _, h
  | _ + 1, _ :: _, _, .bvar _, _, _, _, _, _, _, h
  | _ + 1, _ :: _, _, .fvar _ _, _, _, _, _, _, _, h
  | _ + 1, _ :: _, _, .sort _, _, _, _, _, _, _, h
  | _ + 1, _ :: _, _, .const _ _, _, _, _, _, _, _, h
  | _ + 1, _ :: _, _, .app _ _, _, _, _, _, _, _, h
  | _ + 1, _ :: _, _, .letE _ _ _ _, _, _, _, _, _, _, h
  | _ + 1, _ :: _, _, .lit _, _, _, _, _, _, _, h
  | _ + 1, _ :: _, _, .proj _ _ _, _, _, _, _, _, _, h => False.elim h

theorem leanAt_of_wrapAtFuel {find? : Key .anon → Option (ConstantInfo .anon)}
    {lps : List LevelParam} (z : Bool) :
    ∀ (fuel : Nat) (p : LeanPos) (t t' out : Expr .anon) (ds : List Nat),
      letFree t = true →
      t.hasFvar = false →
      t.allLevelParamsDefined lps = true →
      WrapAtFuel find? z fuel p t t' out ds →
      leanAt find? lps z fuel p t t' = .ok (out, ds)
  | 0, _, _, _, _, _, _, _, _, h => False.elim h
  | _ + 1, .lean, t, t', out, ds, hlf, hfv, hlps, h => by
    obtain ⟨k, hsteps, hrm, rfl⟩ := h
    unfold leanAt
    rw [leanDom_of_consumeLeanSteps hsteps hlf hfv hlps hrm]
    rfl
  | _ + 1, .plain, t, t', out, ds, hlf, hfv, hlps, h => by
    obtain ⟨hrm, rfl, rfl⟩ := h
    unfold leanAt
    rw [leanPlainZ_of_zetaIf_resetMeta_eq z hlf hfv hlps hrm]
    rfl
  | fuel + 1, .motive, t, t', out, ds, hlf, hfv, hlps, h => by
    obtain ⟨cs, hm, rfl⟩ := h
    unfold leanAt
    rw [leanBinders_of_wrapBindersFuel z fuel (motivePos t) .plain t t' out cs hlf hfv hlps hm]
    rfl
  | fuel + 1, .minor n, t, t', out, ds, hlf, hfv, hlps, h => by
    obtain ⟨cs, hm, rfl⟩ := h
    unfold leanAt
    rw [leanBinders_of_wrapBindersFuel z fuel (minorPos n t) .plain t t' out cs hlf hfv hlps hm]
    rfl
  | fuel + 1, .ih, t, t', out, ds, hlf, hfv, hlps, h => by
    obtain ⟨cs, hm, rfl⟩ := h
    unfold leanAt
    rw [leanBinders_of_wrapBindersFuel z fuel (ihPos t) .plain t t' out cs hlf hfv hlps hm]
    rfl

theorem leanSpine_of_wrapSpineFuel {find? : Key .anon → Option (ConstantInfo .anon)}
    {lps : List LevelParam} (z : Bool) :
    ∀ (fuel n : Nat) (g d out : Expr .anon) (ds : List (List Nat)),
      letFree g = true →
      g.hasFvar = false →
      g.allLevelParamsDefined lps = true →
      WrapAtFuel.WrapSpineFuel find? z fuel n g d out ds →
      leanSpine find? lps z fuel n g d = .ok (out, ds)
  | 0, _, _, _, _, _, _, _, _, h => False.elim h
  | _ + 1, 0, g, d, out, ds, hlf, hfv, hlps, h => by
    obtain ⟨hrm, rfl, rfl⟩ := h
    unfold leanSpine
    rw [leanPlainZ_of_zetaIf_resetMeta_eq z hlf hfv hlps hrm]
    rfl
  | fuel + 1, n + 1, .app f a, .app f' a', out, ds, hlf, hfv, hlps, h => by
    obtain ⟨x, y, cs, cy, hf, ha, rfl, rfl⟩ := h
    simp only [letFree, Expr.hasFvar, Expr.allLevelParamsDefined, Bool.and_eq_true,
      Bool.or_eq_false_iff] at hlf hfv hlps
    unfold leanSpine
    rw [leanSpine_of_wrapSpineFuel z fuel n f f' x cs hlf.1 hfv.1 hlps.1 hf,
        leanBinders_of_wrapBindersFuel z fuel (List.replicate (leadingLams a) .lean) .plain
          a a' y cy hlf.2 hfv.2 hlps.2 ha]
    rfl
  | _ + 1, _ + 1, .app _ _, .bvar _, _, _, _, _, _, h
  | _ + 1, _ + 1, .app _ _, .fvar _ _, _, _, _, _, _, h
  | _ + 1, _ + 1, .app _ _, .sort _, _, _, _, _, _, h
  | _ + 1, _ + 1, .app _ _, .const _ _, _, _, _, _, _, h
  | _ + 1, _ + 1, .app _ _, .lam _ _ _, _, _, _, _, _, h
  | _ + 1, _ + 1, .app _ _, .forallE _ _ _, _, _, _, _, _, h
  | _ + 1, _ + 1, .app _ _, .letE _ _ _ _, _, _, _, _, _, h
  | _ + 1, _ + 1, .app _ _, .lit _, _, _, _, _, _, h
  | _ + 1, _ + 1, .app _ _, .proj _ _ _, _, _, _, _, _, h
  | _ + 1, _ + 1, .bvar _, _, _, _, _, _, _, h
  | _ + 1, _ + 1, .fvar _ _, _, _, _, _, _, _, h
  | _ + 1, _ + 1, .sort _, _, _, _, _, _, _, h
  | _ + 1, _ + 1, .const _ _, _, _, _, _, _, _, h
  | _ + 1, _ + 1, .lam _ _ _, _, _, _, _, _, _, h
  | _ + 1, _ + 1, .forallE _ _ _, _, _, _, _, _, _, h
  | _ + 1, _ + 1, .letE _ _ _ _, _, _, _, _, _, _, h
  | _ + 1, _ + 1, .lit _, _, _, _, _, _, _, h
  | _ + 1, _ + 1, .proj _ _ _, _, _, _, _, _, _, h => False.elim h

end

/-- Full `leanRecEq` discharge supporting BOTH `kexpr_struct_eq = 1` (`outTy = gTy`,
`outRhss = gRhss`) and `wrap_rel = 1` (`form = 2`, arbitrary wrapper consumption depths matching
between type and rules, with `outTy ≠ gTy` / `outRhss ≠ gRhss`). -/
theorem leanRecEq_of_wrapRel {find? : Key .anon → Option (ConstantInfo .anon)}
    {lps : List LevelParam} {sh : LeanRecShape} {gTy outTy dTy : Expr .anon}
    {ct : List (List Nat)} {gRhss outRhss dRhss : List (Expr .anon)}
    (hlen1 : sh.rules.length = gRhss.length)
    (hlen2 : sh.rules.length = dRhss.length)
    (hlen3 : sh.rules.length = outRhss.length)
    (hty_lf : letFree gTy = true)
    (hty_fv : gTy.hasFvar = false)
    (hty_lps : gTy.allLevelParamsDefined lps = true)
    (hty_w : WrapAtFuel.WrapBindersFuel find? sh.lets (leanFuel gTy) (sh.typePos gTy) .plain
      gTy dTy outTy ct)
    (hrules : ∀ (k : Nat) (r : Nat × Nat) (g d out : Expr .anon),
      sh.rules[k]? = some r → gRhss[k]? = some g → dRhss[k]? = some d → outRhss[k]? = some out →
      ∃ (nIh : Nat) (cr : List (List Nat)),
        sh.slots[r.1]? = some (some nIh) ∧
        letFree g = true ∧
        g.hasFvar = false ∧
        g.allLevelParamsDefined lps = true ∧
        WrapAtFuel.WrapBindersFuel find? sh.lets (leanFuel g)
          (sh.prefixPos ++ List.replicate r.2 .lean) (.spine nIh) g d out cr ∧
        let rP := sh.nP + sh.slots.length
        cr.take rP = ct.take rP ∧ (cr.drop rP).flatten = ct.getD (sh.nP + r.1) []) :
    leanRecEq find? lps sh gTy gRhss dTy dRhss = .ok (outTy, outRhss) := by
  have hty := leanBinders_of_wrapBindersFuel (find? := find?) (lps := lps) sh.lets
    (leanFuel gTy) (sh.typePos gTy) .plain gTy dTy outTy ct hty_lf hty_fv hty_lps hty_w
  have hgo : ∀ (rs : List (Nat × Nat)) (gs ds outs : List (Expr .anon)),
      rs.length = gs.length → rs.length = ds.length → rs.length = outs.length →
      (∀ (k : Nat) (r : Nat × Nat) (g d out : Expr .anon),
        rs[k]? = some r → gs[k]? = some g → ds[k]? = some d → outs[k]? = some out →
        ∃ (nIh : Nat) (cr : List (List Nat)),
          sh.slots[r.1]? = some (some nIh) ∧
          letFree g = true ∧
          g.hasFvar = false ∧
          g.allLevelParamsDefined lps = true ∧
          WrapAtFuel.WrapBindersFuel find? sh.lets (leanFuel g)
            (sh.prefixPos ++ List.replicate r.2 .lean) (.spine nIh) g d out cr ∧
          let rP := sh.nP + sh.slots.length
          cr.take rP = ct.take rP ∧ (cr.drop rP).flatten = ct.getD (sh.nP + r.1) []) →
      leanRules find? lps sh ct rs gs ds = .ok outs := by
    intro rs
    induction rs with
    | nil =>
      intro gs ds outs h1 h2 h3 _
      cases gs <;> cases ds <;> cases outs <;> simp at h1 h2 h3 ⊢
      rfl
    | cons r rest ih =>
      intro gs ds outs h1 h2 h3 hall
      cases gs with
      | nil => simp at h1
      | cons g gs =>
        cases ds with
        | nil => simp at h2
        | cons d ds =>
          cases outs with
          | nil => simp at h3
          | cons out outs =>
            obtain ⟨nIh, cr, hsl, hlf, hfv, hlps, hw, htake, hdrop⟩ :=
              hall 0 r g d out rfl rfl rfl rfl
            have hr1 : leanRule find? lps sh ct r g d = .ok out := by
              rcases r with ⟨s, nF⟩
              unfold leanRule
              dsimp only
              rw [hsl]
              dsimp only
              rw [leanBinders_of_wrapBindersFuel (find? := find?) (lps := lps) sh.lets
                (leanFuel g) (sh.prefixPos ++ List.replicate nF LeanPos.lean) (.spine nIh)
                g d out cr hlf hfv hlps hw]
              simp only [htake, hdrop, beq_self_eq_true, Bool.and_self, ↓reduceIte]
            have hrest := ih gs ds outs (by simpa using h1) (by simpa using h2) (by simpa using h3)
              (fun k r' g' d' out' hr' hg' hd' hout' =>
                hall (k + 1) r' g' d' out' hr' hg' hd' hout')
            unfold leanRules
            rw [hr1, hrest]
            rfl
  unfold leanRecEq
  rw [hty]
  dsimp only
  rw [hgo sh.rules gRhss dRhss outRhss hlen1 hlen2 hlen3 hrules]
  rfl

private theorem stripPis_forallE_eq_of_wrapBindersFuel
    {find? : Key .anon → Option (ConstantInfo .anon)} {z : Bool} :
    ∀ (m : Nat) (fuel : Nat) (ps : List LeanPos) (g d out : Expr .anon) (cs : List (List Nat)),
      ps.length = m →
      m + 1 ≤ leadingPis g →
      WrapAtFuel.WrapBindersFuel find? z fuel (ps ++ [.plain]) .plain g d out cs →
      ∃ preG preO dom bodyG bodyO bmG bmO,
        g.stripPis m = some (preG, .forallE dom bodyG bmG) ∧
        out.stripPis m = some (preO, .forallE dom bodyO bmO)
  | 0, fuel, ps, g, d, out, cs, hlen, hpis, hw => by
    cases ps with
    | cons _ _ => simp at hlen
    | nil =>
      cases fuel with
      | zero => exact False.elim hw
      | succ fuel' =>
        cases g <;> cases d <;> try exact False.elim hw
        case forallE.forallE t b bm t' b' bm' =>
          obtain ⟨x, y, cx, cy, hAt, _, rfl, _⟩ := hw
          cases fuel' with
          | zero => exact False.elim hAt
          | succ _ =>
            obtain ⟨_, rfl, _⟩ := hAt
            exact ⟨[], [], x, b, y, bm, { bm' with pw := bm.pw }, rfl, rfl⟩
        case lam.lam =>
          simp [leadingPis] at hpis
  | m + 1, fuel, ps, g, d, out, cs, hlen, hpis, hw => by
    cases ps with
    | nil => simp at hlen
    | cons p ps' =>
      cases fuel with
      | zero => exact False.elim hw
      | succ fuel' =>
        cases g <;> cases d <;> try exact False.elim hw
        case forallE.forallE t b bm t' b' bm' =>
          simp only [leadingPis] at hpis
          obtain ⟨x, y, cx, cy, _, hb, rfl, _⟩ := hw
          obtain ⟨preG, preO, dom, bodyG, bodyO, bmG, bmO, hG, hO⟩ :=
            stripPis_forallE_eq_of_wrapBindersFuel m fuel' ps' b b' y cy
              (by simpa using hlen) (by omega) hb
          refine ⟨(t, bm) :: preG, (x, { bm' with pw := bm.pw }) :: preO, dom, bodyG, bodyO,
            bmG, bmO, ?_, ?_⟩
          · simp [Expr.stripPis, hG]
          · simp [Expr.stripPis, hO]
        case lam.lam =>
          simp [leadingPis] at hpis

/-- Outside-major agreement under `wrap_rel`: because `sh.typePos gTy` ends in `.plain` at the
major premise binder (`index = p.majorIdxAt j`), wrapper consumption never alters the major
premise domain, so `auxMajorRead` of the built type `outTy` equals `auxMajorRead` of `gTy`. -/
theorem auxMajorRead_of_wrapBindersFuel {find? : Key .anon → Option (ConstantInfo .anon)}
    {p : BlockShape .anon} {j nPc : Nat} {lps : List LevelParam} {sh : LeanRecShape}
    {gTy dTy outTy : Expr .anon} {ct : List (List Nat)}
    (hpis : leadingPis gTy = p.majorIdxAt j + 1)
    (hrP : sh.nP + sh.slots.length ≤ p.majorIdxAt j)
    (hw : WrapAtFuel.WrapBindersFuel find? sh.lets (leanFuel gTy) (sh.typePos gTy) .plain
      gTy dTy outTy ct) :
    auxMajorRead p j nPc lps outTy = auxMajorRead p j nPc lps gTy := by
  have hpsLen : (sh.prefixPos ++ List.replicate (leadingPis gTy - sh.nP - sh.slots.length - 1) LeanPos.lean).length =
      p.majorIdxAt j := by
    simp only [LeanRecShape.prefixPos, List.length_append, List.length_replicate, List.length_map]
    omega
  have htypePos : sh.typePos gTy =
      (sh.prefixPos ++ List.replicate (leadingPis gTy - sh.nP - sh.slots.length - 1) LeanPos.lean) ++ [.plain] := rfl
  rw [htypePos] at hw
  obtain ⟨preG, preO, dom, bodyG, bodyO, bmG, bmO, hG, hO⟩ :=
    stripPis_forallE_eq_of_wrapBindersFuel (p.majorIdxAt j) (leanFuel gTy) _ gTy dTy outTy ct
      hpsLen (by omega) hw
  unfold auxMajorRead Expr.nestedRuleSyn
  rw [hO, hG]

/-- Direct soundness of `KernelRoles::role_index_of` from `Core.RCRep` (without needing full
mutual `Steps` induction). -/
theorem role_index_of_direct (c : ScopedCtx) {rc ap r : SourceValue F} {a : Bytes.Address}
    {h h' : Heap F} {calls : List (Call F)}
    (hrc : Core.RCRep c.t c.lim h rc)
    (ha : Bytes.RepAddressRef addrTy h a ap)
    (ev : ObsFn W "KernelRoles::role_index_of" [rc, ap] h r h' calls) :
    r = .field 0 ∨
      ∃ ro : Ix.Kernel.Role, r = .field (Core.roleNum ro + 1) ∧
        c.t.addressOf? ro = some (ixAddr a) := by
  obtain ⟨cs4, v8, m18, cs26, v29, m31, cs39, ev41, ev28, ev6, _⟩ :=
    Obs.«KernelRoles::role_index_of».obs ev
  obtain ⟨rfl, htbl⟩ := Core.role_ctx_table_step c ev41 rc rfl hrc
  obtain ⟨rfl, hIdx⟩ := Core.role_addr_index_step c ev28 v29 rfl htbl
  exact Core.rbtree_map_lookup_or_default_field_step c ev6 ap v8 (.field 0) rfl a ha
    (Core.IndexEntry c.t) hIdx

/-- `KernelCheck::consume_wrapper` returning `(.field 1, xa)` in a table-keyed `ScopedCtx` with a
well-formed role table certifies one Lean wrapper consumption step (`leanWrapperHead = true` and
`consumeLeanOnce c.env.find? T = some A`). -/
theorem consume_wrapper_one_lean {wrapRc : SourceValue F} {c : ScopedCtx} [c.TableKeyed]
    {d : Nat} {Γ : Nat → KExpr} {T : KExpr} {xt xa : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hwf : c.t.wf = true)
    (hlf : Core.LoadFacts c.toCtx) (hgood : Core.Good c.toCtx cs)
    (hrc : Core.RCRep c.t c.lim h wrapRc)
    (hT : Core.Tm c.κ d Γ h 0 T xt)
    (ev : ObsFn W "KernelCheck::consume_wrapper" [wrapRc, xt] h (.tuple [.field 1, xa]) h' cs) :
    ∃ A : KExpr,
      leanWrapperHead T = true ∧
      consumeLeanOnce c.env.find? T = some A ∧
      Core.Tm c.κ d Γ h' 0 A xa := by
  have hT' : Core.Tm c.toCtx.κ d Γ h 0 T xt := by
    have hk : c.toCtx.κ = c.κ := by rw [c.κ_eq]
    rw [hk]; exact hT
  obtain ⟨A, _, hA, aw, us, rest, role, xw, m, m', csR, hTeq, hwrap, harity, extM, haw, _, evRole⟩ :=
    Decl.consume_wrapper_one_role hlf hgood hT' ev
  have hrcM : Core.RCRep c.t c.lim m wrapRc := hrc.mono extM
  rcases role_index_of_direct c hrcM haw evRole with h0 | ⟨ro, hnum, haddrOf⟩
  · exact absurd (Aiur.Value.field.inj h0) (Core.RolesAux.roleNum_add_one_ne_zero role)
  · have hroEq : role = ro := Core.RolesAux.roleNum_add_one_inj (Aiur.Value.field.inj hnum)
    subst hroEq
    have hκ : c.toCtx.κ (ixAddr aw) = .role role :=
      Core.keyOf_of_addressOf hwf haddrOf
    have hfn : T.getAppFn = .const (.role role) us := by
      rw [hTeq, Expr.getAppFn_mkAppN, hκ]; rfl
    have hargs : T.getAppArgs = A :: rest := by
      rw [hTeq, Expr.getAppArgs_mkAppN]; rfl
    have hhead : leanWrapperHead T = true := by
      unfold leanWrapperHead
      rw [hfn, hargs]
      simp [wrapperPinArity, harity]
    have hcons : consumeLeanOnce c.env.find? T = some A := by
      unfold consumeLeanOnce
      rw [hfn, hargs]
      rw [hκ] at hwrap
      simp [wrapperPinArity, harity, hwrap]
    have hA' : Core.Tm c.κ d Γ h' 0 A xa := by
      rw [c.κ_eq]; exact hA
    exact ⟨A, hhead, hcons, hA'⟩

/-- Relational wrapper consumption matching `KernelCheck::wrap_rel` at any strictness mode (`0` or
`1`), where every consumed domain layer is an authenticated Lean wrapper role (`ConsumeLeanSteps`). -/
inductive WrapRelLean (find? : Key .anon → Option (ConstantInfo .anon)) :
    KExpr → KExpr → Prop where
  | bvar (i : Nat) : WrapRelLean find? (.bvar i) (.bvar i)
  | fvar {i : Nat} {t t' : KExpr} :
      WrapRelLean find? t t' → WrapRelLean find? (.fvar i t) (.fvar i t')
  | sort {u u' : KLevel} :
      Core.LvEq u u' → WrapRelLean find? (.sort u) (.sort u')
  | const {n : KKey} {us us' : List KLevel} :
      Core.LvEqList us us' → WrapRelLean find? (.const n us) (.const n us')
  | lit (l : Ix.Kernel.Literal) : WrapRelLean find? (.lit l) (.lit l)
  | app {f f' a a' : KExpr} :
      WrapRelLean find? f f' → WrapRelLean find? a a' →
      WrapRelLean find? (.app f a) (.app f' a')
  | lam {t a t' b b' : KExpr} {m m' : BinderMeta} {k : Nat} :
      m.pw = m'.pw →
      ConsumeLeanSteps find? k t a →
      WrapRelLean find? a t' →
      WrapRelLean find? b b' →
      WrapRelLean find? (.lam t b m) (.lam t' b' m')
  | forallE {t a t' b b' : KExpr} {m m' : BinderMeta} {k : Nat} :
      m.pw = m'.pw →
      ConsumeLeanSteps find? k t a →
      WrapRelLean find? a t' →
      WrapRelLean find? b b' →
      WrapRelLean find? (.forallE t b m) (.forallE t' b' m')
  | letE {t v b t' v' b' : KExpr} {l l' : Ix.Kernel.LetMeta} :
      WrapRelLean find? t t' → WrapRelLean find? v v' → WrapRelLean find? b b' →
      WrapRelLean find? (.letE t v b l) (.letE t' v' b' l')
  | proj {s : KKey} {i : Nat} {e e' : KExpr} :
      WrapRelLean find? e e' →
      WrapRelLean find? (.proj s i e) (.proj s i e')

theorem WrapRelLean.ofExprSemEq {find? : Key .anon → Option (ConstantInfo .anon)}
    {e₁ e₂ : KExpr} (h : Decl.ExprSemEq e₁ e₂) : WrapRelLean find? e₁ e₂ := by
  induction h with
  | bvar i => exact .bvar i
  | fvar _ ih => exact .fvar ih
  | sort hu => exact .sort hu
  | const hus => exact .const hus
  | lit l => exact .lit l
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | lam hpw _ _ ih1 ih2 => exact .lam hpw (.zero _) ih1 ih2
  | forallE hpw _ _ ih1 ih2 => exact .forallE hpw (.zero _) ih1 ih2
  | letE _ _ _ ih1 ih2 ih3 => exact .letE ih1 ih2 ih3
  | proj _ ih1 => exact .proj ih1

private theorem consumeLeanSteps_abstract1 {find? : Key .anon → Option (ConstantInfo .anon)}
    {k : Nat} {t a : KExpr} (v d : Nat) (h : ConsumeLeanSteps find? k t a) :
    ConsumeLeanSteps find? k (t.abstract1 v d) (a.abstract1 v d) := by
  induction h with
  | zero g => exact .zero _
  | @step k' g a₁ b hhead h1 _ ih =>
    unfold consumeLeanOnce at h1
    cases hfn : g.getAppFn <;> simp only [hfn] at h1
    case const w us =>
      cases hargs : g.getAppArgs with
      | nil => simp only [hargs] at h1; cases h1
      | cons a' rest =>
        simp only [hargs] at h1
        split at h1
        · rename_i hcond
          obtain rfl := Option.some.inj h1
          have hmk : Expr.mkAppN (.const w us) (a' :: rest) = g := by
            rw [← hfn, ← hargs]; exact mkAppN_getAppFn_getAppArgs g
          have habs : g.abstract1 v d =
              Expr.mkAppN (.const w us) (a'.abstract1 v d :: rest.map (·.abstract1 v d)) := by
            rw [← hmk]
            have hgo : ∀ (f : KExpr) (xs : List KExpr),
                (Expr.mkAppN f xs).abstract1 v d = Expr.mkAppN (f.abstract1 v d) (xs.map (·.abstract1 v d)) := by
              intro f xs
              induction xs generalizing f with
              | nil => rfl
              | cons x xs ihx => exact ihx (.app f x)
            exact hgo (.const w us) (a' :: rest)
          have hhead' : leanWrapperHead (g.abstract1 v d) = true := by
            unfold leanWrapperHead
            rw [habs, Expr.getAppFn_mkAppN, Expr.getAppArgs_mkAppN]
            simp only [Expr.getAppFn, Expr.getAppArgs, List.nil_append, List.length_map]
            simp only [Bool.and_eq_true] at hcond
            exact hcond.1
          have h1' : consumeLeanOnce find? (g.abstract1 v d) = some (a'.abstract1 v d) := by
            unfold consumeLeanOnce
            rw [habs, Expr.getAppFn_mkAppN, Expr.getAppArgs_mkAppN]
            simp only [Expr.getAppFn, Expr.getAppArgs, List.nil_append, List.length_map]
            rw [ite_eq_left hcond]
          exact .step hhead' h1' ih
        · cases h1
    all_goals cases h1

private theorem wrapRelLean_abstract1 {find? : Key .anon → Option (ConstantInfo .anon)}
    {e₁ e₂ : KExpr} (h : WrapRelLean find? e₁ e₂) :
    ∀ v d, WrapRelLean find? (e₁.abstract1 v d) (e₂.abstract1 v d) := by
  induction h with
  | bvar i => intro v d; exact .bvar i
  | @fvar i _ _ ht _ =>
    intro v d
    simp only [Expr.abstract1]
    split
    · exact .bvar d
    · exact .fvar ht
  | sort hu => intro v d; exact .sort hu
  | const hus => intro v d; exact .const hus
  | lit l => intro v d; exact .lit l
  | app _ _ ihf iha => intro v d; exact .app (ihf v d) (iha v d)
  | lam hpw hsteps _ _ iha ihb =>
    intro v d; exact .lam hpw (consumeLeanSteps_abstract1 v d hsteps) (iha v d) (ihb v (d + 1))
  | forallE hpw hsteps _ _ iha ihb =>
    intro v d; exact .forallE hpw (consumeLeanSteps_abstract1 v d hsteps) (iha v d) (ihb v (d + 1))
  | letE _ _ _ iht ihv ihb =>
    intro v d; exact .letE (iht v d) (ihv v d) (ihb v (d + 1))
  | proj _ ihe => intro v d; exact .proj (ihe v d)

private theorem consumeLeanSteps_instantiate1 {find? : Key .anon → Option (ConstantInfo .anon)}
    {k : Nat} {t a : KExpr} (val : KExpr) (d : Nat) (h : ConsumeLeanSteps find? k t a) :
    ConsumeLeanSteps find? k (t.instantiate1 val d) (a.instantiate1 val d) := by
  induction h with
  | zero g => exact .zero _
  | @step k' g a₁ b hhead h1 _ ih =>
    unfold consumeLeanOnce at h1
    cases hfn : g.getAppFn <;> simp only [hfn] at h1
    case const w us =>
      cases hargs : g.getAppArgs with
      | nil => simp only [hargs] at h1; cases h1
      | cons a' rest =>
        simp only [hargs] at h1
        split at h1
        · rename_i hcond
          obtain rfl := Option.some.inj h1
          have hmk : Expr.mkAppN (.const w us) (a' :: rest) = g := by
            rw [← hfn, ← hargs]; exact mkAppN_getAppFn_getAppArgs g
          have hinst : g.instantiate1 val d =
              Expr.mkAppN (.const w us) (a'.instantiate1 val d :: rest.map (·.instantiate1 val d)) := by
            rw [← hmk]
            have hgo : ∀ (f : KExpr) (xs : List KExpr),
                (Expr.mkAppN f xs).instantiate1 val d =
                  Expr.mkAppN (f.instantiate1 val d) (xs.map (·.instantiate1 val d)) := by
              intro f xs
              induction xs generalizing f with
              | nil => rfl
              | cons x xs ihx => exact ihx (.app f x)
            exact hgo (.const w us) (a' :: rest)
          have hhead' : leanWrapperHead (g.instantiate1 val d) = true := by
            unfold leanWrapperHead
            rw [hinst, Expr.getAppFn_mkAppN, Expr.getAppArgs_mkAppN]
            simp only [Expr.getAppFn, Expr.getAppArgs, List.nil_append, List.length_map]
            simp only [Bool.and_eq_true] at hcond
            exact hcond.1
          have h1' : consumeLeanOnce find? (g.instantiate1 val d) = some (a'.instantiate1 val d) := by
            unfold consumeLeanOnce
            rw [hinst, Expr.getAppFn_mkAppN, Expr.getAppArgs_mkAppN]
            simp only [Expr.getAppFn, Expr.getAppArgs, List.nil_append, List.length_map]
            rw [ite_eq_left hcond]
          exact .step hhead' h1' ih
        · cases h1
    all_goals cases h1

private theorem wrapRelLean_instantiate1 {find? : Key .anon → Option (ConstantInfo .anon)}
    {v₁ v₂ : KExpr} (hv : WrapRelLean find? v₁ v₂) :
    ∀ {e₁ e₂ : KExpr}, WrapRelLean find? e₁ e₂ →
      ∀ d, WrapRelLean find? (e₁.instantiate1 v₁ d) (e₂.instantiate1 v₂ d) := by
  intro e₁ e₂ he
  induction he with
  | bvar i =>
    intro d
    simp only [Expr.instantiate1]
    split
    · exact hv
    · split <;> exact .bvar _
  | fvar ht _ => intro d; exact .fvar ht
  | sort hu => intro d; exact .sort hu
  | const hus => intro d; exact .const hus
  | lit l => intro d; exact .lit l
  | app _ _ ihf iha => intro d; exact .app (ihf d) (iha d)
  | lam hpw hsteps _ _ iha ihb =>
    intro d; exact .lam hpw (consumeLeanSteps_instantiate1 v₁ d hsteps) (iha d) (ihb (d + 1))
  | forallE hpw hsteps _ _ iha ihb =>
    intro d; exact .forallE hpw (consumeLeanSteps_instantiate1 v₁ d hsteps) (iha d) (ihb (d + 1))
  | letE _ _ _ iht ihv ihb =>
    intro d; exact .letE (iht d) (ihv d) (ihb (d + 1))
  | proj _ ihe => intro d; exact .proj (ihe d)

private theorem wrap_rel_any_mode_family {wrapRc : SourceValue F} {c : ScopedCtx} [c.TableKeyed]
    (hwf : c.t.wf = true) (hlf : Core.LoadFacts c.toCtx) :
    ∀ (fname : String) (args : List (SourceValue F)) (h : Heap F) (r : SourceValue F)
      (h' : Heap F) (cs : List (Call F)),
      ObsFn W fname args h r h' cs → r = .field 1 → Core.Good c.toCtx cs →
      Core.RCRep c.t c.lim h wrapRc →
      ((fname = "KernelCheck::wrap_rel" →
        ∀ (xsm : SourceValue F) (d : Nat) (Γ : Nat → KExpr) (G D : KExpr) (xg xd : SourceValue F),
          args = [wrapRc, xsm, xg, xd] →
          Core.Tm c.κ d Γ h 0 G xg → Core.Tm c.κ d Γ h 0 D xd →
          WrapRelLean c.env.find? G D) ∧
       (fname = "KernelCheck::wrap_dom" →
        ∀ (xsm : SourceValue F) (d : Nat) (Γ : Nat → KExpr) (T T2 : KExpr) (xt xt2 : SourceValue F),
          args = [wrapRc, xsm, xt, xt2] →
          Core.Tm c.κ d Γ h 0 T xt → Core.Tm c.κ d Γ h 0 T2 xt2 →
          ∃ (k : Nat) (A : KExpr), ConsumeLeanSteps c.env.find? k T A ∧ WrapRelLean c.env.find? A T2) ∧
       (fname = "KernelCheck::wrap_binder" →
        ∀ (xsm : SourceValue F) (d : Nat) (Γ : Nat → KExpr) (T B T2 B2 : KExpr) (ℓ ℓ2 : KLevel)
          (xt xb xm xt2 xb2 xm2 : SourceValue F),
          args = [wrapRc, xsm, xt, xb, xm, xt2, xb2, xm2] →
          Core.Tm c.κ d Γ h 0 T xt → Core.Tm c.κ d Γ h 1 B xb → RepKLevel h ℓ xm →
          Core.Tm c.κ d Γ h 0 T2 xt2 → Core.Tm c.κ d Γ h 1 B2 xb2 → RepKLevel h ℓ2 xm2 →
          (Core.bmeta ℓ).pw = (Core.bmeta ℓ2).pw ∧
          (∃ (k : Nat) (A : KExpr), ConsumeLeanSteps c.env.find? k T A ∧ WrapRelLean c.env.find? A T2) ∧
          WrapRelLean c.env.find? B B2)) :=
  ObsFn.strong_induction (world := W)
    (fun fname args h r h' cs => r = .field 1 → Core.Good c.toCtx cs →
      Core.RCRep c.t c.lim h wrapRc →
      ((fname = "KernelCheck::wrap_rel" →
        ∀ (xsm : SourceValue F) (d : Nat) (Γ : Nat → KExpr) (G D : KExpr) (xg xd : SourceValue F),
          args = [wrapRc, xsm, xg, xd] →
          Core.Tm c.κ d Γ h 0 G xg → Core.Tm c.κ d Γ h 0 D xd →
          WrapRelLean c.env.find? G D) ∧
       (fname = "KernelCheck::wrap_dom" →
        ∀ (xsm : SourceValue F) (d : Nat) (Γ : Nat → KExpr) (T T2 : KExpr) (xt xt2 : SourceValue F),
          args = [wrapRc, xsm, xt, xt2] →
          Core.Tm c.κ d Γ h 0 T xt → Core.Tm c.κ d Γ h 0 T2 xt2 →
          ∃ (k : Nat) (A : KExpr), ConsumeLeanSteps c.env.find? k T A ∧ WrapRelLean c.env.find? A T2) ∧
       (fname = "KernelCheck::wrap_binder" →
        ∀ (xsm : SourceValue F) (d : Nat) (Γ : Nat → KExpr) (T B T2 B2 : KExpr) (ℓ ℓ2 : KLevel)
          (xt xb xm xt2 xb2 xm2 : SourceValue F),
          args = [wrapRc, xsm, xt, xb, xm, xt2, xb2, xm2] →
          Core.Tm c.κ d Γ h 0 T xt → Core.Tm c.κ d Γ h 1 B xb → RepKLevel h ℓ xm →
          Core.Tm c.κ d Γ h 0 T2 xt2 → Core.Tm c.κ d Γ h 1 B2 xb2 → RepKLevel h ℓ2 xm2 →
          (Core.bmeta ℓ).pw = (Core.bmeta ℓ2).pw ∧
          (∃ (k : Nat) (A : KExpr), ConsumeLeanSteps c.env.find? k T A ∧ WrapRelLean c.env.find? A T2) ∧
          WrapRelLean c.env.find? B B2)))
    (fun fname args h r h' cs ev ih hr hgood hrc => by
      subst hr
      refine ⟨fun hfn xsm d Γ G D xg xd hargs hG hD => ?_,
        fun hfn xsm d Γ T T2 xt xt2 hargs hT hT2 => ?_,
        fun hfn xsm d Γ T B T2 B2 ℓ ℓ2 xt xb xm xt2 xb2 xm2 hargs hT hB hℓ hT2 hB2 hℓ2 => ?_⟩
      · subst hfn hargs
        match Obs.«KernelCheck::wrap_rel».obs ev with
        | .other_other_App_App_other (he351 := he) ..
        | .other_other_App_other (he358 := he) ..
        | .other_other_Lam_other (he476 := he) ..
        | .other_other_Forall_other (he594 := he) ..
        | .other_other_Proj_Proj_other (he746 := he) ..
        | .other_other_Proj_other (he753 := he) ..
        | .Let_Let_n1_other (he166 := he) ..
        | .Let_Let_other (he173 := he) ..
        | .Let_other (he180 := he) ..
        | .other_Let (he224 := he) .. =>
          exact absurd (Aiur.Value.field.inj he) one_ne_zero
        | .Let_Let_n1_n1 (x_v := xv) (x_b := xb) (x_v2 := xv2) (x_b2 := xb2)
            (m70 := m70) (cs81 := cs81) (m105 := m105) (cs116 := cs116) (cs142 := cs142)
            (ld12 := ld12) (ld46 := ld46) (ev83 := ev83) (ev118 := ev118) (ev144 := ev144)
            (hc161 := hc161) .. =>
          subst hc161
          obtain ⟨_, V, B, rfl, _, hV, hB⟩ := hG.letE_of_load ld12
          obtain ⟨_, V2, B2, rfl, _, hV2, hB2⟩ := hD.letE_of_load ld46
          have hB : Core.Tm c.κ d Γ h 1 B xb := hB
          have hB2 : Core.Tm c.κ d Γ h 1 B2 xb2 := hB2
          have e1 := ev83.heap_extends
          have e2 := ev118.heap_extends
          have hwV := (ih _ _ _ _ _ _ (by simp only [List.length_cons, List.length_append]; omega) ev118 rfl
            (hgood.sub fun z hz => by simp [hz]) (hrc.mono e1)).1 rfl xsm d Γ V V2 xv xv2 rfl
            (hV.mono e1) (hV2.mono e1)
          let Γ' := Core.Ghost.extend Γ d (.sort .zero)
          have hB_open : Core.Tm c.κ (d + 1) Γ' m105 0 (B.instantiate1 (.fvar d (.sort .zero))) xb :=
            (hB.mono (e1.trans e2)).open_body (Core.Ghost.extend_at _ _ _) (Core.Ghost.extend_below _ _ _)
          have hB2_open : Core.Tm c.κ (d + 1) Γ' m105 0 (B2.instantiate1 (.fvar d (.sort .zero))) xb2 :=
            (hB2.mono (e1.trans e2)).open_body (Core.Ghost.extend_at _ _ _) (Core.Ghost.extend_below _ _ _)
          have hw_open := (ih _ _ _ _ _ _ (by simp only [List.length_cons, List.length_append]; omega) ev144 rfl
            (hgood.sub fun z hz => by simp [hz]) (hrc.mono (e1.trans e2))).1 rfl xsm (d + 1) Γ'
            (B.instantiate1 (.fvar d (.sort .zero))) (B2.instantiate1 (.fvar d (.sort .zero)))
            xb xb2 rfl hB_open hB2_open
          have hw_abs := wrapRelLean_abstract1 hw_open d 0
          rw [Decl.abstract1_instantiate1_cancel (.sort .zero) 0 (Decl.tm_fvarIdxLt hB) hB.looseBVarsBounded,
            Decl.abstract1_instantiate1_cancel (.sort .zero) 0 (Decl.tm_fvarIdxLt hB2) hB2.looseBVarsBounded]
            at hw_abs
          rw [Core.instShift_eq_instantiate1 hV.looseBVarsBounded 0 B,
            Core.instShift_eq_instantiate1 hV2.looseBVarsBounded 0 B2]
          exact wrapRelLean_instantiate1 hwV hw_abs 0
        | .other_other_App_App_n1 (x_f := xf) (x_a := xa) (x_f2 := xf2) (x_a2 := xa2)
            (m290 := m240) (cs301 := cs251) (cs327 := cs277)
            (ld242 := ld192) (ld271 := ld221) (ev303 := ev253) (ev329 := ev279)
            (hc346 := hc296) .. =>
          subst hc296
          obtain ⟨Ef, Ea, rfl, hEf, hEa⟩ := hG.app_of_load ld192
          obtain ⟨Ef2, Ea2, rfl, hEf2, hEa2⟩ := hD.app_of_load ld221
          have e1 := ev253.heap_extends
          exact .app
            ((ih _ _ _ _ _ _ (by simp only [List.length_cons, List.length_append]; omega) ev253 rfl
              (hgood.sub fun z hz => by simp [hz]) hrc).1 rfl xsm d Γ Ef Ef2 xf xf2 rfl hEf hEf2)
            ((ih _ _ _ _ _ _ (by simp only [List.length_cons, List.length_append]; omega) ev279 rfl
              (hgood.sub fun z hz => by simp [hz]) (hrc.mono e1)).1 rfl xsm d Γ Ea Ea2 xa xa2 rfl
              (hEa.mono e1) (hEa2.mono e1))
        | .other_other_Lam_Lam (x_t := xt) (x_b := xb) (x_m := xm)
            (x_t2 := xt2) (x_b2 := xb2) (x_m2 := xm2) (cs420 := cs370)
            (ld242 := ld192) (ld394 := ld344) (ev422 := ev372) (hc471 := hc421) .. =>
          subst hc421
          obtain ⟨T, B, ℓ, rfl, hT, hB, hℓ⟩ := hG.lam_of_load ld192
          obtain ⟨T2, B2, ℓ2, rfl, hT2, hB2, hℓ2⟩ := hD.lam_of_load ld344
          obtain ⟨hpw, ⟨k, A, hs, hw_dom⟩, hw_body⟩ :=
            (ih _ _ _ _ _ _ (by simp only [List.length_cons]; omega) ev372 rfl
              (hgood.sub fun z hz => by simp [hz]) hrc).2.2 rfl xsm d Γ T B T2 B2 ℓ ℓ2
              xt xb xm xt2 xb2 xm2 rfl hT hB hℓ hT2 hB2 hℓ2
          exact .lam hpw hs hw_dom hw_body
        | .other_other_Forall_Forall (x_t := xt) (x_b := xb) (x_m := xm)
            (x_t2 := xt2) (x_b2 := xb2) (x_m2 := xm2) (cs538 := cs488)
            (ld242 := ld192) (ld512 := ld462) (ev540 := ev490) (hc589 := hc539) .. =>
          subst hc539
          obtain ⟨T, B, ℓ, rfl, hT, hB, hℓ⟩ := hG.forallE_of_load ld192
          obtain ⟨T2, B2, ℓ2, rfl, hT2, hB2, hℓ2⟩ := hD.forallE_of_load ld462
          obtain ⟨hpw, ⟨k, A, hs, hw_dom⟩, hw_body⟩ :=
            (ih _ _ _ _ _ _ (by simp only [List.length_cons]; omega) ev490 rfl
              (hgood.sub fun z hz => by simp [hz]) hrc).2.2 rfl xsm d Γ T B T2 B2 ℓ ℓ2
              xt xb xm xt2 xb2 xm2 rfl hT hB hℓ hT2 hB2 hℓ2
          exact .forallE hpw hs hw_dom hw_body
        | .other_other_Proj_Proj_n1 (x_s := xs) (x_i := xi) (x_e := xe)
            (x_s2 := xs2) (x_i2 := xi2) (x_e2 := xe2) (m654 := m604)
            (x662 := x612) (y663 := y613) (m664 := m614)
            (cs673 := cs623) (cs695 := cs645) (v698 := v648) (cs722 := cs672)
            (ld242 := ld192) (ld630 := ld580) (ev675 := ev625) (op712 := op662)
            (ev697 := ev647) (op669 := op619) (ev724 := ev674) (hc741 := hc691) .. =>
          subst hc691
          obtain ⟨sa, fa, Ea, rfl, rfl, hsa, hEa⟩ := hG.proj_of_load ld192
          obtain ⟨sb, fb, Eb, rfl, rfl, hsb, hEb⟩ := hD.proj_of_load ld580
          obtain ⟨haddr, rfl⟩ := Lib.address_eq_spec ev625 hsa hsb
          obtain ⟨hiz, rfl⟩ := Lib.is_zero_spec ev647
          have hs_eq : sa = sb := by
            by_cases hab : sa = sb
            · exact hab
            · rw [ite_eq_right hab] at haddr
              rw [haddr, hiz] at op619
              simp [Aiur.evalBinOp] at op619
          subst hs_eq
          have hv648 : v648 = .field 0 := by
            by_cases h0 : v648 = .field 0
            · exact h0
            · rw [hiz, ite_eq_right h0, haddr] at op619
              simp [Aiur.evalBinOp] at op619
          rw [hv648] at op662
          simp only [Aiur.evalBinOp, Except.ok.injEq,
            Aiur.Value.field.injEq] at op662
          have hfeq : fa = fb := sub_eq_zero.mp op662
          subst hfeq
          exact .proj
            ((ih _ _ _ _ _ _ (by simp only [List.length_cons, List.length_append]; omega) ev674 rfl
              (hgood.sub fun z hz => by simp [hz]) hrc).1 rfl xsm d Γ Ea Eb xe xe2 rfl hEa hEb)
        | .other_other_other (cs763 := cs713) (ev765 := ev715) (hc782 := hc732) .. =>
          subst hc732
          exact WrapRelLean.ofExprSemEq (Decl.kexpr_struct_eq_tm_one hG hD ev715)
      · subst hfn hargs
        match Obs.«KernelCheck::wrap_dom».obsx ev with
        | .other_n0_other_other (he_vjzsmrqa := he) .. =>
          exact absurd (Aiur.Value.field.inj he) one_ne_zero
        | .Let (cs41 := cs41) (ev43 := ev43) (hc60 := hc60) .. =>
          subst hc60
          have hw := (ih _ _ _ _ _ _ (by simp only [List.length_cons]; omega) ev43 rfl
            (hgood.sub fun z hz => by simp [hz]) hrc).1 rfl xsm d Γ T T2 xt xt2 rfl hT hT2
          exact ⟨0, T, .zero T, hw⟩
        | .other_n0_n1 (cs_inoibkuh := cs103) (ev_teknbelh := ev105) (hc_mhrqvtgu := hc128) .. =>
          subst hc128
          have hw := (ih _ _ _ _ _ _ (by simp only [List.length_cons]; omega) ev105 rfl
            (hgood.sub fun z hz => by simp [hz]) hrc).1 rfl xsm d Γ T T2 xt xt2 rfl hT hT2
          exact ⟨0, T, .zero T, hw⟩
        | .other_n0_other_n1_bind (m_fwvfxwkq := m92) (cs_inoibkuh := cs103) (m_iludgrvx := m134)
            (cs_szysaksf := cs145) (x_a := xa) (cs_bhijnlkz := cs177)
            (ev_teknbelh := ev105) (ev_tyrbnlfr := ev147) (ev_jqflmfnr := ev179)
            (hc_uuoaavue := hc196) .. =>
          subst hc196
          have e1 := ev105.heap_extends
          have e2 := ev147.heap_extends
          obtain ⟨A₁, hhead₁, hc₁, hA₁⟩ := consume_wrapper_one_lean hwf hlf
            (hgood.sub fun z hz => by simp [hz]) (hrc.mono e1) (hT.mono e1) ev147
          obtain ⟨k₂, A₂, hs₂, hw₂⟩ := (ih _ _ _ _ _ _ (by simp only [List.length_cons, List.length_append]; omega) ev179 rfl
            (hgood.sub fun z hz => by simp [hz]) (hrc.mono (e1.trans e2))).2.1 rfl xsm d Γ A₁ T2 xa xt2 rfl
            hA₁ (hT2.mono (e1.trans e2))
          exact ⟨k₂ + 1, A₂, .step hhead₁ hc₁ hs₂, hw₂⟩
        | .other_other_n1_bind (m108 := m1) (cs119 := cs1) (x_a := xa)
            (cs151 := cs2) (ev121 := ev1) (ev153 := ev2) (hc170 := hc) .. =>
          subst hc
          have e1 := ev1.heap_extends
          obtain ⟨A₁, hhead₁, hc₁, hA₁⟩ := consume_wrapper_one_lean hwf hlf
            (hgood.sub fun z hz => by simp [hz]) hrc hT ev1
          obtain ⟨k₂, A₂, hs₂, hw₂⟩ := (ih _ _ _ _ _ _ (by simp only [List.length_cons, List.length_append]; omega) ev2 rfl
            (hgood.sub fun z hz => by simp [hz]) (hrc.mono e1)).2.1 rfl xsm d Γ A₁ T2 xa xt2 rfl
            hA₁ (hT2.mono e1)
          exact ⟨k₂ + 1, A₂, .step hhead₁ hc₁ hs₂, hw₂⟩
        | .other_other_other (m108 := m1) (cs119 := cs1) (cs_lzopkfda := cs2)
            (ev121 := ev1) (ev_sarmpwvb := ev2) (hc176 := hc) .. =>
          subst hc
          have e1 := ev1.heap_extends
          exact ⟨0, T, .zero T,
            (ih _ _ _ _ _ _ (by simp only [List.length_cons, List.length_append]; omega) ev2 rfl
              (hgood.sub fun z hz => by simp [hz]) (hrc.mono e1)).1 rfl xsm d Γ T T2 xt xt2 rfl
              (hT.mono e1) (hT2.mono e1)⟩
      · subst hfn hargs
        match Obs.«KernelCheck::wrap_binder».obs ev with
        | .n1_other (he98 := he) .. | .other (he105 := he) .. =>
          exact absurd (Aiur.Value.field.inj he) one_ne_zero
        | .n1_n1 (m2 := m2) (cs13 := cs13) (m37 := m37) (cs48 := cs48) (cs74 := cs74)
            (ev15 := ev15) (ev50 := ev50) (ev76 := ev76) (hc93 := hc93) =>
          subst hc93
          have hpw := Decl.pw_eq_one hℓ hℓ2 ev15
          have e1 := ev15.heap_extends
          have e2 := ev50.heap_extends
          have hdom := (ih _ _ _ _ _ _ (by simp only [List.length_cons, List.length_append]; omega) ev50 rfl
            (hgood.sub fun z hz => by simp [hz]) (hrc.mono e1)).2.1 rfl xsm d Γ T T2 xt xt2 rfl
            (hT.mono e1) (hT2.mono e1)
          let Γ' := Core.Ghost.extend Γ d (.sort .zero)
          have hB_open : Core.Tm c.κ (d + 1) Γ' m37 0 (B.instantiate1 (.fvar d (.sort .zero))) xb :=
            (hB.mono (e1.trans e2)).open_body (Core.Ghost.extend_at _ _ _) (Core.Ghost.extend_below _ _ _)
          have hB2_open : Core.Tm c.κ (d + 1) Γ' m37 0 (B2.instantiate1 (.fvar d (.sort .zero))) xb2 :=
            (hB2.mono (e1.trans e2)).open_body (Core.Ghost.extend_at _ _ _) (Core.Ghost.extend_below _ _ _)
          have hw_open := (ih _ _ _ _ _ _ (by simp only [List.length_cons, List.length_append]; omega) ev76 rfl
            (hgood.sub fun z hz => by simp [hz]) (hrc.mono (e1.trans e2))).1 rfl xsm (d + 1) Γ'
            (B.instantiate1 (.fvar d (.sort .zero))) (B2.instantiate1 (.fvar d (.sort .zero)))
            xb xb2 rfl hB_open hB2_open
          have hw_abs := wrapRelLean_abstract1 hw_open d 0
          rw [Decl.abstract1_instantiate1_cancel (.sort .zero) 0 (Decl.tm_fvarIdxLt hB) hB.looseBVarsBounded,
            Decl.abstract1_instantiate1_cancel (.sort .zero) 0 (Decl.tm_fvarIdxLt hB2) hB2.looseBVarsBounded]
            at hw_abs
          exact ⟨hpw, hdom, hw_abs⟩)

/-- `KernelCheck::wrap_rel` returning `.field 1` at ANY strictness mode `xsm` (including
`xsm = .field 1` in `KernelCheck::canonical_rules_at_pos` `form = 2`) certifies
`WrapRelLean c.env.find? G D` with authenticated Lean wrapper consumption at every binder. -/
theorem wrap_rel_any_mode_spec {wrapRc xsm : SourceValue F} {c : ScopedCtx} [c.TableKeyed]
    {Γ : Nat → KExpr} {G D : KExpr} {xg xd : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hwf : c.t.wf = true) (hlf : Core.LoadFacts c.toCtx) (hgood : Core.Good c.toCtx cs)
    (hrc : Core.RCRep c.t c.lim h wrapRc)
    (hG : Core.Tm c.κ 0 Γ h 0 G xg) (hD : Core.Tm c.κ 0 Γ h 0 D xd)
    (ev : ObsFn W "KernelCheck::wrap_rel" [wrapRc, xsm, xg, xd] h (.field 1) h' cs) :
    WrapRelLean c.env.find? G D :=
  (wrap_rel_any_mode_family (wrapRc := wrapRc) hwf hlf _ _ _ _ _ _ ev rfl hgood hrc).1
    rfl xsm 0 Γ G D xg xd rfl hG hD

/-! ## Section 3: The Four Targeted Stage 4 Glue Lemmas -/

/-! ### 3a. `infer_targetAbs_of_env₁` & `infer_targetAbs_env_ctors` -/

/-- Full member abstraction: identical to `targetAbs`, except it also recurses into `.fvar` type
annotations so that it commutes unconditionally with `instantiate1` and `abstract1`. -/
def targetAbsFull (names : List (Key .anon)) (lvls : List Level) (holes : List (Expr .anon)) :
    Expr .anon → Expr .anon
  | .bvar i => .bvar i
  | .fvar i ty => .fvar i (targetAbsFull names lvls holes ty)
  | .sort u => .sort u
  | .lit l => .lit l
  | e@(.const n us) =>
    if us == lvls then
      match names.findIdx? (· == n) with
      | some t => holes.getD t e
      | none => e
    else e
  | .app a b => .app (targetAbsFull names lvls holes a) (targetAbsFull names lvls holes b)
  | .lam ty body bm =>
    .lam (targetAbsFull names lvls holes ty) (targetAbsFull names lvls holes body) bm
  | .forallE ty body bm =>
    .forallE (targetAbsFull names lvls holes ty) (targetAbsFull names lvls holes body) bm
  | .letE ty v body lm =>
    .letE (targetAbsFull names lvls holes ty) (targetAbsFull names lvls holes v)
      (targetAbsFull names lvls holes body) lm
  | .proj s i sub => .proj s i (targetAbsFull names lvls holes sub)

/-- No constant in `names` occurs anywhere in `e` (including inside `.fvar` type annotations). -/
def noMemberConst (names : List (Key .anon)) : Expr .anon → Prop
  | .bvar _ | .sort _ | .lit _ => True
  | .fvar _ ty => noMemberConst names ty
  | .const n _ => n ∉ names
  | .app a b => noMemberConst names a ∧ noMemberConst names b
  | .lam t b _ => noMemberConst names t ∧ noMemberConst names b
  | .forallE t b _ => noMemberConst names t ∧ noMemberConst names b
  | .letE t v b _ => noMemberConst names t ∧ noMemberConst names v ∧ noMemberConst names b
  | .proj _ _ e => noMemberConst names e

/-- Every `.fvar` type annotation inside `e` is member-free (`noMemberConst names`). -/
def fvarTysMemberFree (names : List (Key .anon)) : Expr .anon → Prop
  | .bvar _ | .sort _ | .const _ _ | .lit _ => True
  | .fvar _ ty => noMemberConst names ty
  | .app a b => fvarTysMemberFree names a ∧ fvarTysMemberFree names b
  | .lam t b _ => fvarTysMemberFree names t ∧ fvarTysMemberFree names b
  | .forallE t b _ => fvarTysMemberFree names t ∧ fvarTysMemberFree names b
  | .letE t v b _ =>
    fvarTysMemberFree names t ∧ fvarTysMemberFree names v ∧ fvarTysMemberFree names b
  | .proj _ _ e => fvarTysMemberFree names e

private theorem findIdx?_eq_none_of_not_mem {α : Type} [BEq α] [LawfulBEq α]
    {xs : List α} {x : α} (h : x ∉ xs) : xs.findIdx? (· == x) = none := by
  rw [List.findIdx?_eq_none_iff]
  intro y hy
  rw [beq_eq_false_iff_ne]
  intro heq
  exact h (heq ▸ hy)

private theorem instantiate1_of_looseBVarsBounded :
    ∀ (e val : Expr .anon) (d : Nat),
      e.looseBVarsBounded d = true → e.instantiate1 val d = e
  | .bvar i, _, d, h => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h
    simp only [Expr.instantiate1]
    split
    · omega
    · split
      · omega
      · rfl
  | .fvar _ _, _, _, _ | .sort _, _, _, _ | .const _ _, _, _, _ | .lit _, _, _, _ => rfl
  | .app f a, val, d, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, instantiate1_of_looseBVarsBounded f val d h.1,
      instantiate1_of_looseBVarsBounded a val d h.2]
  | .lam t b _, val, d, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, instantiate1_of_looseBVarsBounded t val d h.1,
      instantiate1_of_looseBVarsBounded b val (d + 1) h.2]
  | .forallE t b _, val, d, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, instantiate1_of_looseBVarsBounded t val d h.1,
      instantiate1_of_looseBVarsBounded b val (d + 1) h.2]
  | .letE t v b _, val, d, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, instantiate1_of_looseBVarsBounded t val d h.1.1,
      instantiate1_of_looseBVarsBounded v val d h.1.2,
      instantiate1_of_looseBVarsBounded b val (d + 1) h.2]
  | .proj _ _ e, val, d, h => by
    simp only [Expr.instantiate1, instantiate1_of_looseBVarsBounded e val d h]

theorem targetAbsFull_of_noMemberConst {names : List (Key .anon)} {lvls : List Level}
    {holes : List (Expr .anon)} :
    ∀ (e : Expr .anon), noMemberConst names e → targetAbsFull names lvls holes e = e
  | .bvar _, _ | .sort _, _ | .lit _, _ => rfl
  | .fvar _ ty, h => congrArg (Expr.fvar _) (targetAbsFull_of_noMemberConst ty h)
  | .const n us, h => by
    unfold targetAbsFull
    split
    · rw [findIdx?_eq_none_of_not_mem h]
    · rfl
  | .app a b, h => by
    simp only [targetAbsFull, targetAbsFull_of_noMemberConst a h.1,
      targetAbsFull_of_noMemberConst b h.2]
  | .lam t b _, h => by
    simp only [targetAbsFull, targetAbsFull_of_noMemberConst t h.1,
      targetAbsFull_of_noMemberConst b h.2]
  | .forallE t b _, h => by
    simp only [targetAbsFull, targetAbsFull_of_noMemberConst t h.1,
      targetAbsFull_of_noMemberConst b h.2]
  | .letE t v b _, h => by
    simp only [targetAbsFull, targetAbsFull_of_noMemberConst t h.1,
      targetAbsFull_of_noMemberConst v h.2.1, targetAbsFull_of_noMemberConst b h.2.2]
  | .proj _ _ e, h => congrArg (Expr.proj _ _) (targetAbsFull_of_noMemberConst e h)

theorem targetAbsFull_eq_targetAbs {names : List (Key .anon)} {lvls : List Level}
    {holes : List (Expr .anon)} :
    ∀ (e : Expr .anon), fvarTysMemberFree names e →
      targetAbsFull names lvls holes e = targetAbs names lvls holes e
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .fvar _ ty, h => congrArg (Expr.fvar _) (targetAbsFull_of_noMemberConst ty h)
  | .app a b, h => by
    simp only [targetAbsFull, targetAbs, targetAbsFull_eq_targetAbs a h.1,
      targetAbsFull_eq_targetAbs b h.2]
  | .lam t b _, h => by
    simp only [targetAbsFull, targetAbs, targetAbsFull_eq_targetAbs t h.1,
      targetAbsFull_eq_targetAbs b h.2]
  | .forallE t b _, h => by
    simp only [targetAbsFull, targetAbs, targetAbsFull_eq_targetAbs t h.1,
      targetAbsFull_eq_targetAbs b h.2]
  | .letE t v b _, h => by
    simp only [targetAbsFull, targetAbs, targetAbsFull_eq_targetAbs t h.1,
      targetAbsFull_eq_targetAbs v h.2.1, targetAbsFull_eq_targetAbs b h.2.2]
  | .proj _ _ e, h => congrArg (Expr.proj _ _) (targetAbsFull_eq_targetAbs e h)

theorem targetAbsFull_instantiate1 {names : List (Key .anon)} {lvls : List Level}
    {holes : List (Expr .anon)} (hholes : ∀ h ∈ holes, h.looseBVarsBounded 0 = true) :
    ∀ (e val : Expr .anon) (d : Nat),
      targetAbsFull names lvls holes (e.instantiate1 val d) =
        (targetAbsFull names lvls holes e).instantiate1 (targetAbsFull names lvls holes val) d
  | .bvar i, val, d => by
    simp only [Expr.instantiate1, targetAbsFull]
    split
    · rfl
    · split <;> rfl
  | .fvar _ _, _, _ | .sort _, _, _ | .lit _, _, _ => rfl
  | .const n us, val, d => by
    simp only [Expr.instantiate1, targetAbsFull]
    split
    · cases hidx : names.findIdx? (· == n) with
      | none => rfl
      | some t =>
        by_cases ht : t < holes.length
        · have hmem : holes.getD t (.const n us) ∈ holes := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
            exact List.getElem_mem ht
          exact (instantiate1_of_looseBVarsBounded _ _ d
            (Expr.looseBVarsBounded_mono (Nat.zero_le d) (hholes _ hmem))).symm
        · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt ht)]
    · rfl
  | .app a b, val, d => by
    simp only [Expr.instantiate1, targetAbsFull,
      targetAbsFull_instantiate1 hholes a val d, targetAbsFull_instantiate1 hholes b val d]
  | .lam t b _, val, d => by
    simp only [Expr.instantiate1, targetAbsFull,
      targetAbsFull_instantiate1 hholes t val d, targetAbsFull_instantiate1 hholes b val (d + 1)]
  | .forallE t b _, val, d => by
    simp only [Expr.instantiate1, targetAbsFull,
      targetAbsFull_instantiate1 hholes t val d, targetAbsFull_instantiate1 hholes b val (d + 1)]
  | .letE t v b _, val, d => by
    simp only [Expr.instantiate1, targetAbsFull,
      targetAbsFull_instantiate1 hholes t val d, targetAbsFull_instantiate1 hholes v val d,
      targetAbsFull_instantiate1 hholes b val (d + 1)]
  | .proj _ _ e, val, d => by
    simp only [Expr.instantiate1, targetAbsFull, targetAbsFull_instantiate1 hholes e val d]

theorem targetAbsFull_abstract1 {names : List (Key .anon)} {lvls : List Level}
    {holes : List (Expr .anon)} (v : Nat)
    (hholes : ∀ h ∈ holes, ∀ k, h.abstract1 v k = h) :
    ∀ (e : Expr .anon) (d : Nat),
      targetAbsFull names lvls holes (e.abstract1 v d) =
        (targetAbsFull names lvls holes e).abstract1 v d
  | .bvar _, _ | .sort _, _ | .lit _, _ => rfl
  | .fvar idx ty, d => by
    simp only [Expr.abstract1, targetAbsFull]
    split <;> rfl
  | .const n us, d => by
    simp only [Expr.abstract1, targetAbsFull]
    split
    · cases hidx : names.findIdx? (· == n) with
      | none => rfl
      | some t =>
        by_cases ht : t < holes.length
        · have hmem : holes.getD t (.const n us) ∈ holes := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
            exact List.getElem_mem ht
          exact (hholes _ hmem d).symm
        · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt ht),
            Expr.abstract1]
    · rfl
  | .app a b, d => by
    simp only [Expr.abstract1, targetAbsFull,
      targetAbsFull_abstract1 v hholes a d, targetAbsFull_abstract1 v hholes b d]
  | .lam t b _, d => by
    simp only [Expr.abstract1, targetAbsFull,
      targetAbsFull_abstract1 v hholes t d, targetAbsFull_abstract1 v hholes b (d + 1)]
  | .forallE t b _, d => by
    simp only [Expr.abstract1, targetAbsFull,
      targetAbsFull_abstract1 v hholes t d, targetAbsFull_abstract1 v hholes b (d + 1)]
  | .letE t v' b _, d => by
    simp only [Expr.abstract1, targetAbsFull,
      targetAbsFull_abstract1 v hholes t d, targetAbsFull_abstract1 v hholes v' d,
      targetAbsFull_abstract1 v hholes b (d + 1)]
  | .proj _ _ e, d => by
    simp only [Expr.abstract1, targetAbsFull, targetAbsFull_abstract1 v hholes e d]

theorem targetAbsFull_lamPw {names : List (Key .anon)} {lvls : List Level}
    {holes : List (Expr .anon)} (hholes : ∀ h ∈ holes, h.lamPw = none) :
    ∀ (e : Expr .anon), (targetAbsFull names lvls holes e).lamPw = e.lamPw
  | .bvar _ | .fvar _ _ | .sort _ | .lit _ | .app _ _ | .lam _ _ _
  | .forallE _ _ _ | .letE _ _ _ _ | .proj _ _ _ => rfl
  | .const n us => by
    unfold targetAbsFull
    split
    · cases names.findIdx? (· == n) with
      | none => rfl
      | some t =>
        by_cases ht : t < holes.length
        · have hmem : holes.getD t (.const n us) ∈ holes := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
            exact List.getElem_mem ht
          exact hholes _ hmem
        · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt ht)]
    · rfl

/- Inert-member reductions, definitional equalities, and typing derivations in `env₁`:
member constants in `names` at levels `lvls` are inert (and receive types `formerTys`), while
member-free subterms may use any closed `Red`/`DefEq` rule in `env`. -/
mutual

inductive InertRed (env : Env .anon) (names : List (Key .anon)) (lvls : List Level)
    (formerTys : List (Expr .anon)) :
    Nat → Expr .anon → Expr .anon → Prop where
  | refl {d e} : InertRed env names lvls formerTys d e e
  | trans {d e₁ e₂ e₃} :
      InertRed env names lvls formerTys d e₁ e₂ → InertRed env names lvls formerTys d e₂ e₃ →
      InertRed env names lvls formerTys d e₁ e₃
  | memberFree {d e e'} :
      noMemberConst names e → noMemberConst names e' →
      Red env d e e' → InertRed env names lvls formerTys d e e'
  | betaGate {d ty body arg mb} :
      mb.pw.isNever = true →
      InertRed env names lvls formerTys d (.app (.lam ty body mb) arg) (body.instantiate1 arg)
  | beta {d ty body arg aty mb} :
      InertInfer env names lvls formerTys .io d arg aty →
      InertDefEq env names lvls formerTys d aty ty →
      InertRed env names lvls formerTys d (.app (.lam ty body mb) arg) (body.instantiate1 arg)
  | appFn {d f f' a} :
      InertRed env names lvls formerTys d f f' →
      InertRed env names lvls formerTys d (.app f a) (.app f' a)
  | appArg {d f a a'} :
      InertRed env names lvls formerTys d a a' →
      InertRed env names lvls formerTys d (.app f a) (.app f a')
  | projArg {d s i e e'} :
      InertRed env names lvls formerTys d e e' →
      InertRed env names lvls formerTys d (.proj s i e) (.proj s i e')

inductive InertDefEq (env : Env .anon) (names : List (Key .anon)) (lvls : List Level)
    (formerTys : List (Expr .anon)) :
    Nat → Expr .anon → Expr .anon → Prop where
  | refl {d e} : InertDefEq env names lvls formerTys d e e
  | symm {d a b} : InertDefEq env names lvls formerTys d a b →
      InertDefEq env names lvls formerTys d b a
  | memberFree {d a b} :
      noMemberConst names a → noMemberConst names b →
      DefEq env d a b → InertDefEq env names lvls formerTys d a b
  | redL {d a a' b} :
      InertRed env names lvls formerTys d a a' → InertDefEq env names lvls formerTys d a' b →
      InertDefEq env names lvls formerTys d a b
  | sort {d u v} :
      (∀ φ, Level.eval φ u = Level.eval φ v) →
      InertDefEq env names lvls formerTys d (.sort u) (.sort v)
  | fvar {d i ty₁ ty₂} :
      InertDefEq env names lvls formerTys d (.fvar i ty₁) (.fvar i ty₂)
  | const {d n us vs} :
      n ∉ names →
      (∀ φ, Level.EvalEqList φ us vs) →
      InertDefEq env names lvls formerTys d (.const n us) (.const n vs)
  | app {d f f' a a'} :
      InertDefEq env names lvls formerTys d f f' → InertDefEq env names lvls formerTys d a a' →
      InertDefEq env names lvls formerTys d (.app f a) (.app f' a')
  | lam {d t t' b b' m m'} :
      InertDefEq env names lvls formerTys d t t' →
      InertDefEq env names lvls formerTys (d + 1)
        (b.instantiate1 (.fvar d t')) (b'.instantiate1 (.fvar d t')) →
      m.pw = m'.pw →
      InertDefEq env names lvls formerTys d (.lam t b m) (.lam t' b' m')
  | forallE {d t t' b b' m m'} :
      InertDefEq env names lvls formerTys d t t' →
      InertDefEq env names lvls formerTys (d + 1)
        (b.instantiate1 (.fvar d t')) (b'.instantiate1 (.fvar d t')) →
      m.pw = m'.pw →
      InertDefEq env names lvls formerTys d (.forallE t b m) (.forallE t' b' m')
  | proj {d s i e e'} :
      InertDefEq env names lvls formerTys d e e' →
      InertDefEq env names lvls formerTys d (.proj s i e) (.proj s i e')

inductive InertInfer (env : Env .anon) (names : List (Key .anon)) (lvls : List Level)
    (formerTys : List (Expr .anon)) :
    Grade → Nat → Expr .anon → Expr .anon → Prop where
  | sort {g d u} : InertInfer env names lvls formerTys g d (.sort u) (.sort (.succ u))
  | fvar {g d idx ty} : idx < d → InertInfer env names lvls formerTys g d (.fvar idx ty) ty
  | constOther {g d n us ci} :
      n ∉ names → env.find? n = some ci → ci.isTowerEntry = false →
      us.length = ci.toConstantVal.levelParams.length →
      noMemberConst names (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us) →
      InertInfer env names lvls formerTys g d (.const n us)
        (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us)
  | constMember {g d} {idx : Nat} {n ty} :
      names[idx]? = some n →
      formerTys[idx]? = some ty →
      InertInfer env names lvls formerTys g d (.const n lvls) ty
  | natLit {g d n} :
      natLitSupported env = true →
      natName ∉ names →
      InertInfer env names lvls formerTys g d (.lit (.natVal n)) (.const natName [])
  | strLit {g d s} :
      strLitSupported env = true →
      stringName ∉ names →
      InertInfer env names lvls formerTys g d (.lit (.strVal s)) (.const stringName [])
  | forallE {g d ty body s bs u v mb} :
      InertInfer env names lvls formerTys g d ty s →
      InertRed env names lvls formerTys d s (.sort u) →
      InertInfer env names lvls formerTys g (d + 1) (body.instantiate1 (.fvar d ty)) bs →
      InertRed env names lvls formerTys (d + 1) bs (.sort v) →
      Level.zeronessOf v = mb.pw →
      InertInfer env names lvls formerTys g d (.forallE ty body mb) (.sort (.imax u v))
  | lam {g d ty body s bt btt u v mb} :
      (g = .full → InertInfer env names lvls formerTys .full d ty s) →
      (g = .full → InertRed env names lvls formerTys d s (.sort u)) →
      InertInfer env names lvls formerTys g (d + 1) (body.instantiate1 (.fvar d ty)) bt →
      (∀ pwI, body.lamPw = some pwI → mb.pw = pwI) →
      (body.lamPw = none → InertInfer env names lvls formerTys .io (d + 1) bt btt) →
      (body.lamPw = none → InertRed env names lvls formerTys (d + 1) btt (.sort v)) →
      (body.lamPw = none → Level.zeronessOf v = mb.pw) →
      InertInfer env names lvls formerTys g d (.lam ty body mb) (.forallE ty (bt.abstract1 d) mb)
  | app {g d f a fty dom body mb aty} :
      InertInfer env names lvls formerTys g d f fty →
      InertRed env names lvls formerTys d fty (.forallE dom body mb) →
      InertInfer env names lvls formerTys g d a aty →
      InertDefEq env names lvls formerTys d aty dom →
      InertInfer env names lvls formerTys g d (.app f a) (body.instantiate1 a)
  | appSkip {d f a fty dom body mb} :
      InertInfer env names lvls formerTys .io d f fty →
      InertRed env names lvls formerTys d fty (.forallE dom body mb) →
      mb.pw.isNever = true →
      InertInfer env names lvls formerTys .io d (.app f a) (body.instantiate1 a)

end

private theorem targetHoles_mem_fvar {formerTys : List (Expr .anon)} {base : Nat}
    {h : Expr .anon} (hh : h ∈ targetHoles formerTys base) :
    ∃ m ty, m < formerTys.length ∧ formerTys[m]? = some ty ∧ h = .fvar (base + m) ty := by
  unfold targetHoles at hh
  obtain ⟨m, hmem, rfl⟩ := List.mem_map.mp hh
  have hm : m < formerTys.length := List.mem_range.mp hmem
  refine ⟨m, formerTys[m], hm, List.getElem?_eq_getElem hm, ?_⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]

private theorem targetHoles_getD {formerTys : List (Expr .anon)} {base : Nat}
    {m : Nat} {ty dflt : Expr .anon} (h : formerTys[m]? = some ty) :
    (targetHoles formerTys base).getD m dflt = .fvar (base + m) ty := by
  have hm : m < formerTys.length := (List.getElem?_eq_some_iff.mp h).1
  unfold targetHoles
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hm,
    Option.map_some, Option.getD_some, h]

private theorem findIdx?_eq_some_of_nodup_getElem? {α : Type} [BEq α] [LawfulBEq α]
    {xs : List α} (hnd : xs.Nodup) {i : Nat} {x : α} (h : xs[i]? = some x) :
    xs.findIdx? (· == x) = some i := by
  have hi : i < xs.length := (List.getElem?_eq_some_iff.mp h).1
  have hget : xs[i] = x := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans h)
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨hi, by simp [hget], fun j hj hbeq => ?_⟩
  have hjeq : xs[j] = x := beq_iff_eq.mp hbeq
  have hfin : (⟨j, by omega⟩ : Fin xs.length) = ⟨i, hi⟩ :=
    (List.nodup_iff_injective_getElem.mp hnd) (hjeq.trans hget.symm)
  exact Nat.ne_of_lt hj (congrArg Fin.val hfin)

mutual

theorem inertRed_targetAbsFull {env : Env .anon} {names : List (Key .anon)}
    {lvls : List Level} {formerTys : List (Expr .anon)} {base : Nat}
    (hnd : names.Nodup)
    (hft : ∀ ty ∈ formerTys, noMemberConst names ty)
    {d : Nat} {e e' : Expr .anon} (hd : base + formerTys.length ≤ d)
    (h : InertRed env names lvls formerTys d e e') :
    Red env d (targetAbsFull names lvls (targetHoles formerTys base) e)
      (targetAbsFull names lvls (targetHoles formerTys base) e') := by
  have hholes_lbb : ∀ x ∈ targetHoles formerTys base, x.looseBVarsBounded 0 = true := by
    intro x hx
    obtain ⟨_, _, _, _, rfl⟩ := targetHoles_mem_fvar hx
    rfl
  match h with
  | .refl => exact .refl
  | .trans h1 h2 =>
    exact .trans (inertRed_targetAbsFull hnd hft hd h1) (inertRed_targetAbsFull hnd hft hd h2)
  | .memberFree h1 h2 hr =>
    rw [targetAbsFull_of_noMemberConst _ h1, targetAbsFull_of_noMemberConst _ h2]
    exact hr
  | .betaGate hnev =>
    rw [targetAbsFull_instantiate1 hholes_lbb]
    exact .betaGate hnev
  | .beta ha hde =>
    rw [targetAbsFull_instantiate1 hholes_lbb]
    exact .beta (infer_targetAbs_of_env₁ hnd hft hd ha) (inertDefEq_targetAbsFull hnd hft hd hde)
  | .appFn hf => exact .appFn (inertRed_targetAbsFull hnd hft hd hf)
  | .appArg ha => exact .appArg (inertRed_targetAbsFull hnd hft hd ha)
  | .projArg he => exact .projArg (inertRed_targetAbsFull hnd hft hd he)

theorem inertDefEq_targetAbsFull {env : Env .anon} {names : List (Key .anon)}
    {lvls : List Level} {formerTys : List (Expr .anon)} {base : Nat}
    (hnd : names.Nodup)
    (hft : ∀ ty ∈ formerTys, noMemberConst names ty)
    {d : Nat} {a b : Expr .anon} (hd : base + formerTys.length ≤ d)
    (h : InertDefEq env names lvls formerTys d a b) :
    DefEq env d (targetAbsFull names lvls (targetHoles formerTys base) a)
      (targetAbsFull names lvls (targetHoles formerTys base) b) := by
  have hholes_lbb : ∀ x ∈ targetHoles formerTys base, x.looseBVarsBounded 0 = true := by
    intro x hx
    obtain ⟨_, _, _, _, rfl⟩ := targetHoles_mem_fvar hx
    rfl
  match h with
  | .refl => exact .refl
  | .symm h1 => exact .symm (inertDefEq_targetAbsFull hnd hft hd h1)
  | .memberFree h1 h2 hde =>
    rw [targetAbsFull_of_noMemberConst _ h1, targetAbsFull_of_noMemberConst _ h2]
    exact hde
  | .redL hr hde =>
    exact .redL (inertRed_targetAbsFull hnd hft hd hr) (inertDefEq_targetAbsFull hnd hft hd hde)
  | .sort hu => exact .sort hu
  | .fvar => exact .fvar
  | .const hnot hus =>
    rw [targetAbsFull_of_noMemberConst (.const _ _) hnot,
        targetAbsFull_of_noMemberConst (.const _ _) hnot]
    exact .const hus
  | .app hf ha =>
    exact .app (inertDefEq_targetAbsFull hnd hft hd hf) (inertDefEq_targetAbsFull hnd hft hd ha)
  | .lam ht hb hpw =>
    have hb' := inertDefEq_targetAbsFull (base := base) hnd hft (by omega) hb
    rw [targetAbsFull_instantiate1 hholes_lbb, targetAbsFull_instantiate1 hholes_lbb] at hb'
    exact .lam (inertDefEq_targetAbsFull hnd hft hd ht) hb' hpw
  | .forallE ht hb hpw =>
    have hb' := inertDefEq_targetAbsFull (base := base) hnd hft (by omega) hb
    rw [targetAbsFull_instantiate1 hholes_lbb, targetAbsFull_instantiate1 hholes_lbb] at hb'
    exact .forallE (inertDefEq_targetAbsFull hnd hft hd ht) hb' hpw
  | .proj he => exact .proj (inertDefEq_targetAbsFull hnd hft hd he)

/-- Replacing inert member constants `.const names[m] lvls` with hole variables
`.fvar (base + m) formerTys[m]` preserves `Ix.Kernel.Rules.Infer` in `env₁`. -/
theorem infer_targetAbs_of_env₁ {env : Env .anon} {names : List (Key .anon)}
    {lvls : List Level} {formerTys : List (Expr .anon)} {base : Nat}
    (hnd : names.Nodup)
    (hft : ∀ ty ∈ formerTys, noMemberConst names ty)
    {g : Grade} {d : Nat} {e t : Expr .anon} (hd : base + formerTys.length ≤ d)
    (h : InertInfer env names lvls formerTys g d e t) :
    Infer env g d (targetAbsFull names lvls (targetHoles formerTys base) e)
      (targetAbsFull names lvls (targetHoles formerTys base) t) := by
  have hholes_lbb : ∀ x ∈ targetHoles formerTys base, x.looseBVarsBounded 0 = true := by
    intro x hx
    obtain ⟨_, _, _, _, rfl⟩ := targetHoles_mem_fvar hx
    rfl
  have hholes_lamPw : ∀ x ∈ targetHoles formerTys base, x.lamPw = none := by
    intro x hx
    obtain ⟨_, _, _, _, rfl⟩ := targetHoles_mem_fvar hx
    rfl
  match h with
  | .sort => exact .sort
  | .fvar hlt => exact .fvar hlt
  | .constOther hnot hfind hnt hlen hnm =>
    rw [targetAbsFull_of_noMemberConst (.const _ _) hnot, targetAbsFull_of_noMemberConst _ hnm]
    exact .const hfind hnt hlen
  | @InertInfer.constMember _ _ _ _ _ _ idx n ty hname hty =>
    have hidx : names.findIdx? (· == n) = some idx :=
      findIdx?_eq_some_of_nodup_getElem? hnd hname
    have hget : (targetHoles formerTys base).getD idx (.const n lvls) = .fvar (base + idx) ty :=
      targetHoles_getD hty
    have hlt : idx < formerTys.length := (List.getElem?_eq_some_iff.mp hty).1
    have hty_nm : noMemberConst names ty := hft ty (List.mem_of_getElem? hty)
    have hlhs : targetAbsFull names lvls (targetHoles formerTys base) (.const n lvls) =
        .fvar (base + idx) ty := by
      simp only [targetAbsFull, beq_self_eq_true, ↓reduceIte, hidx, hget]
    rw [hlhs, targetAbsFull_of_noMemberConst ty hty_nm]
    exact .fvar (by omega)
  | .natLit hsup hnot =>
    rw [targetAbsFull_of_noMemberConst (.const _ _) hnot]
    exact .natLit hsup
  | .strLit hsup hnot =>
    rw [targetAbsFull_of_noMemberConst (.const _ _) hnot]
    exact .strLit hsup
  | .forallE ht hs hb hbs hz =>
    have hb' := infer_targetAbs_of_env₁ (base := base) hnd hft (by omega) hb
    rw [targetAbsFull_instantiate1 hholes_lbb] at hb'
    exact .forallE (infer_targetAbs_of_env₁ hnd hft hd ht) (inertRed_targetAbsFull hnd hft hd hs) hb'
      (inertRed_targetAbsFull hnd hft (by omega) hbs) hz
  | @InertInfer.lam _ _ _ _ _ d _ _ _ bt _ _ _ _ ht hs hb hpw hbt hbtt hz =>
    have hholes_abs : ∀ x ∈ targetHoles formerTys base, ∀ k, x.abstract1 d k = x := by
      intro x hx k
      obtain ⟨m, ty', hm, _, rfl⟩ := targetHoles_mem_fvar hx
      have hne : base + m ≠ d := by omega
      simp [Expr.abstract1, hne]
    have hb' := infer_targetAbs_of_env₁ (base := base) hnd hft (by omega) hb
    rw [targetAbsFull_instantiate1 hholes_lbb] at hb'
    simp only [targetAbsFull]
    rw [targetAbsFull_abstract1 d hholes_abs bt 0]
    refine .lam (fun hg => infer_targetAbs_of_env₁ hnd hft hd (ht hg))
      (fun hg => inertRed_targetAbsFull hnd hft hd (hs hg))
      hb' (fun pwI h => hpw pwI (by rwa [targetAbsFull_lamPw hholes_lamPw] at h))
      (fun h => infer_targetAbs_of_env₁ (base := base) hnd hft (by omega)
        (hbt (by rwa [targetAbsFull_lamPw hholes_lamPw] at h)))
      (fun h => inertRed_targetAbsFull (base := base) hnd hft (by omega)
        (hbtt (by rwa [targetAbsFull_lamPw hholes_lamPw] at h)))
      (fun h => hz (by rwa [targetAbsFull_lamPw hholes_lamPw] at h))
  | .app hf hr ha hde =>
    rw [targetAbsFull_instantiate1 hholes_lbb]
    exact .app (infer_targetAbs_of_env₁ hnd hft hd hf) (inertRed_targetAbsFull hnd hft hd hr)
      (infer_targetAbs_of_env₁ hnd hft hd ha) (inertDefEq_targetAbsFull hnd hft hd hde)
  | .appSkip hf hr hnev =>
    rw [targetAbsFull_instantiate1 hholes_lbb]
    exact .appSkip (infer_targetAbs_of_env₁ hnd hft hd hf) (inertRed_targetAbsFull hnd hft hd hr) hnev

end

/-- Lifting `infer_targetAbs_of_env₁` from `env₁` to `env_ctors = consBlockCtors nP ctorsAs env₁`,
returning `Infer` directly on `targetAbs` whenever existing fvar annotations are member-free. -/
theorem infer_targetAbs_env_ctors {env₁ : Env .anon} {nP : Nat}
    {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {names : List (Key .anon)} {lvls : List Level} {formerTys : List (Expr .anon)} {base : Nat}
    (hfresh : ∀ cs ∈ ctorsAs, ∀ c ∈ cs, env₁.find? c.1.name = none ∧ c.1.name.isProjFnShape = false)
    (hnd : names.Nodup)
    (hft : ∀ ty ∈ formerTys, noMemberConst names ty)
    {g : Grade} {d : Nat} {e t : Expr .anon} (hd : base + formerTys.length ≤ d)
    (hefv : fvarTysMemberFree names e)
    (h : InertInfer env₁ names lvls formerTys g d e t) :
    ∃ t', Infer (consBlockCtors nP ctorsAs env₁) g d
      (targetAbs names lvls (targetHoles formerTys base) e) t' := by
  have hext : EnvExt env₁ (consBlockCtors nP ctorsAs env₁) :=
    Ix.Kernel.Semantics.EnvExt.consBlockCtors_base (EnvExt.refl env₁) hfresh
  have hinf := (infer_targetAbs_of_env₁ hnd hft hd h).weaken hext
  rw [targetAbsFull_eq_targetAbs e hefv] at hinf
  exact ⟨_, hinf⟩

/-! ### 3b. `nestCtorNf_node_agree` (`classesCtors` node agreement) -/

theorem targetCanonParams_eq_of_eraseFVarTys {pfvs : List (Expr .anon)} :
    ∀ (e₁ e₂ : Expr .anon),
      e₁.eraseFVarTys = e₂.eraseFVarTys →
      e₁.fvarB ≤ pfvs.length → e₂.fvarB ≤ pfvs.length →
      targetCanonParams pfvs e₁ = targetCanonParams pfvs e₂
  | .bvar i, .bvar j, heq, _, _ => by simp only [Expr.eraseFVarTys, Expr.replaceFVars] at heq; cases heq; rfl
  | .sort u, .sort v, heq, _, _ => by simp only [Expr.eraseFVarTys, Expr.replaceFVars] at heq; cases heq; rfl
  | .const n us, .const n' us', heq, _, _ => by simp only [Expr.eraseFVarTys, Expr.replaceFVars] at heq; cases heq; rfl
  | .lit l, .lit l', heq, _, _ => by simp only [Expr.eraseFVarTys, Expr.replaceFVars] at heq; cases heq; rfl
  | .fvar i ty₁, .fvar j ty₂, heq, hb₁, _ => by
    simp only [Expr.eraseFVarTys, Expr.replaceFVars] at heq
    obtain ⟨rfl, _⟩ := heq
    rw [Expr.fvarB_eq] at hb₁
    simp only [Expr.fvarRange] at hb₁
    have hi : i < pfvs.length := by omega
    simp [targetCanonParams, Expr.replaceFVars, List.getElem?_eq_getElem hi]
  | .app f₁ a₁, .app f₂ a₂, heq, hb₁, hb₂ => by
    simp only [Expr.eraseFVarTys, Expr.replaceFVars, Expr.app.injEq] at heq
    rw [Expr.fvarB_eq] at hb₁ hb₂
    simp only [Expr.fvarRange, Nat.max_le] at hb₁ hb₂
    simp only [targetCanonParams, Expr.replaceFVars]
    exact congrArg₂ Expr.app
      (targetCanonParams_eq_of_eraseFVarTys f₁ f₂ heq.1 (by rw [Expr.fvarB_eq]; exact hb₁.1)
        (by rw [Expr.fvarB_eq]; exact hb₂.1))
      (targetCanonParams_eq_of_eraseFVarTys a₁ a₂ heq.2 (by rw [Expr.fvarB_eq]; exact hb₁.2)
        (by rw [Expr.fvarB_eq]; exact hb₂.2))
  | .lam t₁ b₁ m₁, .lam t₂ b₂ m₂, heq, hb₁, hb₂ => by
    simp only [Expr.eraseFVarTys, Expr.replaceFVars, Expr.lam.injEq] at heq
    rw [Expr.fvarB_eq] at hb₁ hb₂
    simp only [Expr.fvarRange, Nat.max_le] at hb₁ hb₂
    obtain ⟨ht, hb, rfl⟩ := heq
    simp only [targetCanonParams, Expr.replaceFVars]
    exact congrArg₂ (fun x y => Expr.lam x y m₁)
      (targetCanonParams_eq_of_eraseFVarTys t₁ t₂ ht (by rw [Expr.fvarB_eq]; exact hb₁.1)
        (by rw [Expr.fvarB_eq]; exact hb₂.1))
      (targetCanonParams_eq_of_eraseFVarTys b₁ b₂ hb (by rw [Expr.fvarB_eq]; exact hb₁.2)
        (by rw [Expr.fvarB_eq]; exact hb₂.2))
  | .forallE t₁ b₁ m₁, .forallE t₂ b₂ m₂, heq, hb₁, hb₂ => by
    simp only [Expr.eraseFVarTys, Expr.replaceFVars, Expr.forallE.injEq] at heq
    rw [Expr.fvarB_eq] at hb₁ hb₂
    simp only [Expr.fvarRange, Nat.max_le] at hb₁ hb₂
    obtain ⟨ht, hb, rfl⟩ := heq
    simp only [targetCanonParams, Expr.replaceFVars]
    exact congrArg₂ (fun x y => Expr.forallE x y m₁)
      (targetCanonParams_eq_of_eraseFVarTys t₁ t₂ ht (by rw [Expr.fvarB_eq]; exact hb₁.1)
        (by rw [Expr.fvarB_eq]; exact hb₂.1))
      (targetCanonParams_eq_of_eraseFVarTys b₁ b₂ hb (by rw [Expr.fvarB_eq]; exact hb₁.2)
        (by rw [Expr.fvarB_eq]; exact hb₂.2))
  | .letE t₁ v₁ b₁ l₁, .letE t₂ v₂ b₂ l₂, heq, hb₁, hb₂ => by
    simp only [Expr.eraseFVarTys, Expr.replaceFVars, Expr.letE.injEq] at heq
    rw [Expr.fvarB_eq] at hb₁ hb₂
    simp only [Expr.fvarRange, Nat.max_le] at hb₁ hb₂
    obtain ⟨ht, hv, hb, rfl⟩ := heq
    simp only [targetCanonParams, Expr.replaceFVars]
    have ht' := targetCanonParams_eq_of_eraseFVarTys t₁ t₂ ht (by rw [Expr.fvarB_eq]; exact hb₁.1.1)
      (by rw [Expr.fvarB_eq]; exact hb₂.1.1)
    have hv' := targetCanonParams_eq_of_eraseFVarTys v₁ v₂ hv (by rw [Expr.fvarB_eq]; exact hb₁.1.2)
      (by rw [Expr.fvarB_eq]; exact hb₂.1.2)
    have hb' := targetCanonParams_eq_of_eraseFVarTys b₁ b₂ hb (by rw [Expr.fvarB_eq]; exact hb₁.2)
      (by rw [Expr.fvarB_eq]; exact hb₂.2)
    simp only [targetCanonParams] at ht' hv' hb'
    rw [ht', hv', hb']
  | .proj s₁ i₁ e₁, .proj s₂ i₂ e₂, heq, hb₁, hb₂ => by
    simp only [Expr.eraseFVarTys, Expr.replaceFVars, Expr.proj.injEq] at heq
    rw [Expr.fvarB_eq] at hb₁ hb₂
    simp only [Expr.fvarRange] at hb₁ hb₂
    obtain ⟨rfl, rfl, he⟩ := heq
    simp only [targetCanonParams, Expr.replaceFVars]
    exact congrArg (Expr.proj s₁ i₁)
      (targetCanonParams_eq_of_eraseFVarTys e₁ e₂ he (by rw [Expr.fvarB_eq]; exact hb₁)
        (by rw [Expr.fvarB_eq]; exact hb₂))
  | .bvar _, .fvar _ _, h, _, _ | .bvar _, .sort _, h, _, _ | .bvar _, .const _ _, h, _, _
  | .bvar _, .app _ _, h, _, _ | .bvar _, .lam _ _ _, h, _, _ | .bvar _, .forallE _ _ _, h, _, _
  | .bvar _, .letE _ _ _ _, h, _, _ | .bvar _, .lit _, h, _, _ | .bvar _, .proj _ _ _, h, _, _
  | .fvar _ _, .bvar _, h, _, _ | .fvar _ _, .sort _, h, _, _ | .fvar _ _, .const _ _, h, _, _
  | .fvar _ _, .app _ _, h, _, _ | .fvar _ _, .lam _ _ _, h, _, _ | .fvar _ _, .forallE _ _ _, h, _, _
  | .fvar _ _, .letE _ _ _ _, h, _, _ | .fvar _ _, .lit _, h, _, _ | .fvar _ _, .proj _ _ _, h, _, _
  | .sort _, .bvar _, h, _, _ | .sort _, .fvar _ _, h, _, _ | .sort _, .const _ _, h, _, _
  | .sort _, .app _ _, h, _, _ | .sort _, .lam _ _ _, h, _, _ | .sort _, .forallE _ _ _, h, _, _
  | .sort _, .letE _ _ _ _, h, _, _ | .sort _, .lit _, h, _, _ | .sort _, .proj _ _ _, h, _, _
  | .const _ _, .bvar _, h, _, _ | .const _ _, .fvar _ _, h, _, _ | .const _ _, .sort _, h, _, _
  | .const _ _, .app _ _, h, _, _ | .const _ _, .lam _ _ _, h, _, _ | .const _ _, .forallE _ _ _, h, _, _
  | .const _ _, .letE _ _ _ _, h, _, _ | .const _ _, .lit _, h, _, _ | .const _ _, .proj _ _ _, h, _, _
  | .app _ _, .bvar _, h, _, _ | .app _ _, .fvar _ _, h, _, _ | .app _ _, .sort _, h, _, _
  | .app _ _, .const _ _, h, _, _ | .app _ _, .lam _ _ _, h, _, _ | .app _ _, .forallE _ _ _, h, _, _
  | .app _ _, .letE _ _ _ _, h, _, _ | .app _ _, .lit _, h, _, _ | .app _ _, .proj _ _ _, h, _, _
  | .lam _ _ _, .bvar _, h, _, _ | .lam _ _ _, .fvar _ _, h, _, _ | .lam _ _ _, .sort _, h, _, _
  | .lam _ _ _, .const _ _, h, _, _ | .lam _ _ _, .app _ _, h, _, _ | .lam _ _ _, .forallE _ _ _, h, _, _
  | .lam _ _ _, .letE _ _ _ _, h, _, _ | .lam _ _ _, .lit _, h, _, _ | .lam _ _ _, .proj _ _ _, h, _, _
  | .forallE _ _ _, .bvar _, h, _, _ | .forallE _ _ _, .fvar _ _, h, _, _ | .forallE _ _ _, .sort _, h, _, _
  | .forallE _ _ _, .const _ _, h, _, _ | .forallE _ _ _, .app _ _, h, _, _ | .forallE _ _ _, .lam _ _ _, h, _, _
  | .forallE _ _ _, .letE _ _ _ _, h, _, _ | .forallE _ _ _, .lit _, h, _, _ | .forallE _ _ _, .proj _ _ _, h, _, _
  | .letE _ _ _ _, .bvar _, h, _, _ | .letE _ _ _ _, .fvar _ _, h, _, _ | .letE _ _ _ _, .sort _, h, _, _
  | .letE _ _ _ _, .const _ _, h, _, _ | .letE _ _ _ _, .app _ _, h, _, _ | .letE _ _ _ _, .lam _ _ _, h, _, _
  | .letE _ _ _ _, .forallE _ _ _, h, _, _ | .letE _ _ _ _, .lit _, h, _, _ | .letE _ _ _ _, .proj _ _ _, h, _, _
  | .lit _, .bvar _, h, _, _ | .lit _, .fvar _ _, h, _, _ | .lit _, .sort _, h, _, _
  | .lit _, .const _ _, h, _, _ | .lit _, .app _ _, h, _, _ | .lit _, .lam _ _ _, h, _, _
  | .lit _, .forallE _ _ _, h, _, _ | .lit _, .letE _ _ _ _, h, _, _ | .lit _, .proj _ _ _, h, _, _
  | .proj _ _ _, .bvar _, h, _, _ | .proj _ _ _, .fvar _ _, h, _, _ | .proj _ _ _, .sort _, h, _, _
  | .proj _ _ _, .const _ _, h, _, _ | .proj _ _ _, .app _ _, h, _, _ | .proj _ _ _, .lam _ _ _, h, _, _
  | .proj _ _ _, .forallE _ _ _, h, _, _ | .proj _ _ _, .letE _ _ _ _, h, _, _ | .proj _ _ _, .lit _, h, _, _ =>
    by simp [Expr.eraseFVarTys, Expr.replaceFVars] at h

private theorem bvarBound_eraseFVarTys : ∀ (e : Expr .anon), e.eraseFVarTys.bvarBound = e.bvarBound
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lit _ => rfl
  | .app f a => by
    change (Expr.app f.eraseFVarTys a.eraseFVarTys).bvarBound = _
    simp only [Expr.bvarBound, bvarBound_eraseFVarTys f, bvarBound_eraseFVarTys a]
  | .lam t b m => by
    change (Expr.lam t.eraseFVarTys b.eraseFVarTys m).bvarBound = _
    simp only [Expr.bvarBound, bvarBound_eraseFVarTys t, bvarBound_eraseFVarTys b]
  | .forallE t b m => by
    change (Expr.forallE t.eraseFVarTys b.eraseFVarTys m).bvarBound = _
    simp only [Expr.bvarBound, bvarBound_eraseFVarTys t, bvarBound_eraseFVarTys b]
  | .letE t v b l => by
    change (Expr.letE t.eraseFVarTys v.eraseFVarTys b.eraseFVarTys l).bvarBound = _
    simp only [Expr.bvarBound, bvarBound_eraseFVarTys t, bvarBound_eraseFVarTys v,
      bvarBound_eraseFVarTys b]
  | .proj s i e => by
    change (Expr.proj s i e.eraseFVarTys).bvarBound = _
    simp only [Expr.bvarBound, bvarBound_eraseFVarTys e]

private theorem fvarRange_eraseFVarTys : ∀ (e : Expr .anon), e.eraseFVarTys.fvarRange = e.fvarRange
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lit _ => rfl
  | .app f a => by
    change (Expr.app f.eraseFVarTys a.eraseFVarTys).fvarRange = _
    simp only [Expr.fvarRange, fvarRange_eraseFVarTys f, fvarRange_eraseFVarTys a]
  | .lam t b m => by
    change (Expr.lam t.eraseFVarTys b.eraseFVarTys m).fvarRange = _
    simp only [Expr.fvarRange, fvarRange_eraseFVarTys t, fvarRange_eraseFVarTys b]
  | .forallE t b m => by
    change (Expr.forallE t.eraseFVarTys b.eraseFVarTys m).fvarRange = _
    simp only [Expr.fvarRange, fvarRange_eraseFVarTys t, fvarRange_eraseFVarTys b]
  | .letE t v b l => by
    change (Expr.letE t.eraseFVarTys v.eraseFVarTys b.eraseFVarTys l).fvarRange = _
    simp only [Expr.fvarRange, fvarRange_eraseFVarTys t, fvarRange_eraseFVarTys v,
      fvarRange_eraseFVarTys b]
  | .proj s i e => by
    change (Expr.proj s i e.eraseFVarTys).fvarRange = _
    simp only [Expr.fvarRange, fvarRange_eraseFVarTys e]

private theorem nestOcc_eraseFVarTys (names : List (Key .anon)) (lo hi : Nat) :
    ∀ (e : Expr .anon), e.eraseFVarTys.nestOcc names lo hi = e.nestOcc names lo hi
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lit _ => rfl
  | .app f a => by
    change (Expr.app f.eraseFVarTys a.eraseFVarTys).nestOcc names lo hi = _
    simp only [Expr.nestOcc, nestOcc_eraseFVarTys names lo hi f, nestOcc_eraseFVarTys names lo hi a]
  | .lam t b m => by
    change (Expr.lam t.eraseFVarTys b.eraseFVarTys m).nestOcc names lo hi = _
    simp only [Expr.nestOcc, nestOcc_eraseFVarTys names lo hi t, nestOcc_eraseFVarTys names lo hi b]
  | .forallE t b m => by
    change (Expr.forallE t.eraseFVarTys b.eraseFVarTys m).nestOcc names lo hi = _
    simp only [Expr.nestOcc, nestOcc_eraseFVarTys names lo hi t, nestOcc_eraseFVarTys names lo hi b]
  | .letE t v b l => by
    change (Expr.letE t.eraseFVarTys v.eraseFVarTys b.eraseFVarTys l).nestOcc names lo hi = _
    simp only [Expr.nestOcc, nestOcc_eraseFVarTys names lo hi t, nestOcc_eraseFVarTys names lo hi v,
      nestOcc_eraseFVarTys names lo hi b]
  | .proj s i e => by
    change (Expr.proj s i e.eraseFVarTys).nestOcc names lo hi = _
    simp only [Expr.nestOcc, nestOcc_eraseFVarTys names lo hi e]

private theorem eraseFVarTys_mkAppN : ∀ (f : Expr .anon) (args : List (Expr .anon)),
    (Expr.mkAppN f args).eraseFVarTys = Expr.mkAppN f.eraseFVarTys (args.map Expr.eraseFVarTys)
  | _, [] => rfl
  | f, a :: as => eraseFVarTys_mkAppN (.app f a) as

private theorem getAppFn_eraseFVarTys : ∀ (e : Expr .anon),
    e.eraseFVarTys.getAppFn = e.getAppFn.eraseFVarTys
  | .app f _ => getAppFn_eraseFVarTys f
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lam _ _ _ | .forallE _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ => rfl

private theorem getAppArgs_eraseFVarTys : ∀ (e : Expr .anon),
    e.eraseFVarTys.getAppArgs = e.getAppArgs.map Expr.eraseFVarTys
  | .app f a => by
    change (Expr.app f.eraseFVarTys a.eraseFVarTys).getAppArgs = _
    simp only [Expr.getAppArgs, getAppArgs_eraseFVarTys f, List.map_append, List.map_singleton]
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lam _ _ _ | .forallE _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ => rfl

private theorem stripPis_of_eraseFVarTys :
    ∀ (n : Nat) {e₁ e₂ : Expr .anon} {bs₁ : List (Expr .anon × BinderMeta)} {body₁ : Expr .anon},
      e₁.eraseFVarTys = e₂.eraseFVarTys →
      e₁.stripPis n = some (bs₁, body₁) →
      ∃ bs₂ body₂, e₂.stripPis n = some (bs₂, body₂) ∧
        bs₂.map (fun b => (b.1.eraseFVarTys, b.2)) = bs₁.map (fun b => (b.1.eraseFVarTys, b.2)) ∧
        body₂.eraseFVarTys = body₁.eraseFVarTys
  | 0, _, _, _, _, heq, hs => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    exact ⟨[], _, rfl, rfl, heq.symm⟩
  | n + 1, e₁, e₂, bs₁, body₁, heq, hs => by
    cases e₁ <;> cases e₂ <;> try (simp [Expr.eraseFVarTys, Expr.replaceFVars] at heq)
    all_goals try (simp [Expr.stripPis] at hs)
    case forallE.forallE t₁ b₁ m₁ t₂ b₂ m₂ =>
      obtain ⟨ht, hb, rfl⟩ := heq
      change t₁.eraseFVarTys = t₂.eraseFVarTys at ht
      change b₁.eraseFVarTys = b₂.eraseFVarTys at hb
      obtain ⟨w, hsub, rfl⟩ := hs
      obtain ⟨bs₂, body₂, hs₂, hbs, hbody⟩ := stripPis_of_eraseFVarTys n hb hsub
      refine ⟨(t₂, m₁) :: bs₂, body₂, ?_, ?_, hbody⟩
      · simp [Expr.stripPis, hs₂]
      · simp [ht, hbs]

theorem targetParamsDefEq_of_eraseFVarTys {ops : CheckerOps .anon (CheckM .anon)}
    {env : Env .anon} {d : Nat} {absM : Expr .anon → Expr .anon} {pfvs : List (Expr .anon)} :
    ∀ (as bs₁ bs₂ : List (Expr .anon)),
      bs₁.map Expr.eraseFVarTys = bs₂.map Expr.eraseFVarTys →
      targetParamsDefEq ops env d absM pfvs as bs₁ =
        targetParamsDefEq ops env d absM pfvs as bs₂
  | [], [], [], _ => rfl
  | [], _ :: _, [], h | [], [], _ :: _, h | _ :: _, [], _ :: _, h | _ :: _, _ :: _, [], h => by
    simp at h
  | [], _ :: _, _ :: _, _ | _ :: _, [], [], _ => rfl
  | a :: as, b₁ :: bs₁, b₂ :: bs₂, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨hb, hbs⟩ := h
    have hbv : b₁.bvarB = b₂.bvarB := by
      rw [Expr.bvarB_eq, Expr.bvarB_eq, ← bvarBound_eraseFVarTys b₁, hb, bvarBound_eraseFVarTys b₂]
    have hfv : b₁.fvarB = b₂.fvarB := by
      rw [Expr.fvarB_eq, Expr.fvarB_eq, ← fvarRange_eraseFVarTys b₁, hb, fvarRange_eraseFVarTys b₂]
    unfold targetParamsDefEq
    rw [hbv, hfv]
    by_cases hcond : (a.bvarB == 0 && b₂.bvarB == 0 && decide (a.fvarB ≤ pfvs.length) &&
        decide (b₂.fvarB ≤ pfvs.length)) = true
    · rw [ite_eq_left hcond, ite_eq_left hcond]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hcan : targetCanonParams pfvs b₁ = targetCanonParams pfvs b₂ :=
        targetCanonParams_eq_of_eraseFVarTys b₁ b₂ hb (hfv ▸ hcond.2) hcond.2
      rw [hcan]
      by_cases heq : (absM (targetCanonParams pfvs a) == absM (targetCanonParams pfvs b₂)) = true
      · rw [ite_eq_left heq, ite_eq_left heq]
        exact targetParamsDefEq_of_eraseFVarTys as bs₁ bs₂ hbs
      · rw [ite_eq_right heq, ite_eq_right heq]
        have ih := targetParamsDefEq_of_eraseFVarTys (ops := ops) (env := env) (d := d)
          (absM := absM) (pfvs := pfvs) as bs₁ bs₂ hbs
        simp only [ih]
    · rw [ite_eq_right hcond, ite_eq_right hcond]

/-- `targetK53` is completely invariant under `Expr.eraseFVarTys` on the recorded field `f`:
two entries whose opened fields agree up to `.fvar` type annotations always agree on `targetK53`. -/
theorem targetK53_of_eraseFVarTys {ops : CheckerOps .anon (CheckM .anon)}
    {env : Env .anon} {p : BlockShape .anon} {formerTys : List (Expr .anon)}
    {Mc : TargetMajor .anon} {tele : List (Expr .anon × BinderMeta)} {majDom f₁ f₂ : Expr .anon}
    (heq : f₁.eraseFVarTys = f₂.eraseFVarTys)
    (hok : targetK53 ops env p formerTys Mc tele majDom f₁ = .ok true) :
    targetK53 ops env p formerTys Mc tele majDom f₂ = .ok true := by
  unfold targetK53 at hok ⊢
  cases hs₁ : f₁.stripPis tele.length with
  | none => rw [hs₁] at hok; simp [pure, Except.pure] at hok
  | some p₁ =>
    rw [hs₁] at hok
    rcases p₁ with ⟨teleW₁, leafW₁⟩
    obtain ⟨teleW₂, leafW₂, hs₂, htele, hleaf⟩ := stripPis_of_eraseFVarTys tele.length heq hs₁
    rw [hs₂]
    dsimp only at hok ⊢
    rw [htele]
    split at hok
    · simp [pure, Except.pure] at hok
    · rename_i hne
      rw [ite_eq_right hne]
      have hfnEq : leafW₂.getAppFn.eraseFVarTys = leafW₁.getAppFn.eraseFVarTys := by
        rw [← getAppFn_eraseFVarTys, ← getAppFn_eraseFVarTys, hleaf]
      have hargsEq : leafW₂.getAppArgs.map Expr.eraseFVarTys =
          leafW₁.getAppArgs.map Expr.eraseFVarTys := by
        rw [← getAppArgs_eraseFVarTys, ← getAppArgs_eraseFVarTys, hleaf]
      have hlenEq : leafW₂.getAppArgs.length = leafW₁.getAppArgs.length := by
        have := congrArg List.length hargsEq
        simpa using this
      cases hfn₁ : leafW₁.getAppFn <;> rw [hfn₁] at hok hfnEq
      case const I' us' =>
        cases hfn₂ : leafW₂.getAppFn <;> rw [hfn₂] at hfnEq
        case const I'' us'' =>
          simp only [Expr.eraseFVarTys, Expr.replaceFVars, Expr.const.injEq] at hfnEq
          obtain ⟨rfl, rfl⟩ := hfnEq
          cases hmaj : majDom.getAppFn <;> rw [hmaj] at hok
          case const I usM =>
            have hdropEq : (leafW₂.getAppArgs.drop Mc.nPc).map Expr.eraseFVarTys =
                (leafW₁.getAppArgs.drop Mc.nPc).map Expr.eraseFVarTys := by
              rw [List.map_drop, hargsEq, ← List.map_drop]
            have htakeEq : (leafW₂.getAppArgs.take Mc.nPc).map Expr.eraseFVarTys =
                (leafW₁.getAppArgs.take Mc.nPc).map Expr.eraseFVarTys := by
              rw [List.map_take, hargsEq, ← List.map_take]
            have hnestEq :
                (Expr.mkAppN (.const I'' us'') (leafW₂.getAppArgs.take Mc.nPc)).nestOcc p.memberNames 0 0 =
                (Expr.mkAppN (.const I'' us'') (leafW₁.getAppArgs.take Mc.nPc)).nestOcc p.memberNames 0 0 := by
              have h1 := eraseFVarTys_mkAppN (.const I'' us'') (leafW₂.getAppArgs.take Mc.nPc)
              have h2 := eraseFVarTys_mkAppN (.const I'' us'') (leafW₁.getAppArgs.take Mc.nPc)
              rw [← nestOcc_eraseFVarTys p.memberNames 0 0, h1, htakeEq, ← h2, nestOcc_eraseFVarTys]
            dsimp only at hok ⊢
            rw [hlenEq, hdropEq, hnestEq]
            split at hok
            · rename_i hcond
              rw [ite_eq_left hcond]
              unfold targetClassMatch at hok ⊢
              rw [targetParamsDefEq_of_eraseFVarTys Mc.ds
                (leafW₁.getAppArgs.take Mc.nPc) (leafW₂.getAppArgs.take Mc.nPc) htakeEq.symm] at hok
              exact hok
            · simp [pure, Except.pure] at hok
          all_goals simp [pure, Except.pure] at hok
        all_goals simp [Expr.eraseFVarTys, Expr.replaceFVars] at hfnEq
      all_goals simp [pure, Except.pure] at hok

/-- Node agreement for `classesCtors` (`classNodesAgree`): if the datum entry `e₀` passes
`targetK53` at field `i` and every entry `e ∈ es` has its `i`-th opened field (from
`targetPiDomsWith fvs e.ty`) agreeing with `e₀`'s up to `eraseFVarTys`, then `classNodesAgree`
succeeds on `es`. -/
theorem nestCtorNf_node_agree {ops : CheckerOps .anon (CheckM .anon)}
    {env : Env .anon} {p : BlockShape .anon} {formerTys : List (Expr .anon)}
    {Mc : TargetMajor .anon} {tele : List (Expr .anon × BinderMeta)} {leaf : Expr .anon}
    {fvs : List (Expr .anon)} {i : Nat} {ctor : Key .anon}
    {f₀ : Expr .anon} (hf₀ : targetK53 ops env p formerTys Mc tele leaf f₀ = .ok true) :
    ∀ (es : List (NestCtorNf .anon)),
      (∀ e ∈ es, ∃ f, ((targetPiDomsWith fvs e.ty).getD [])[i]? = some f ∧
        f₀.eraseFVarTys = f.eraseFVarTys) →
      classNodesAgree ops env p formerTys Mc tele leaf fvs i ctor es = .ok ()
  | [], _ => rfl
  | e :: es, hall => by
    obtain ⟨f, hf, heq⟩ := hall e List.mem_cons_self
    unfold classNodesAgree
    rw [hf]
    dsimp only
    have hk := targetK53_of_eraseFVarTys heq hf₀
    simp only [bind, Except.bind, hk, ↓reduceIte]
    exact nestCtorNf_node_agree hf₀ es (fun e' he' => hall e' (List.mem_cons_of_mem _ he'))

/-! ### 3c. `posOf_classGenRecTy` / `posOf_classGenRule` & `resetMeta_eq_of_posOf_perm` -/

/-- Level position renaming corresponding to `Core.posOf ps`. -/
def posOfLevel (ps : List LevelParam) (u : Level) : Level :=
  u.subst ps (Core.posLevels ps)

/-- Binder-metadata position renaming corresponding to `Core.posOf ps`. -/
def posOfBinderMeta (ps : List LevelParam) (bm : BinderMeta) : BinderMeta :=
  { bm with pw := Level.substPW ps (Core.posLevels ps) bm.pw }

/-- Binder position renaming corresponding to `Core.posOf ps`. -/
def posOfBinder (ps : List LevelParam) (b : Expr .anon × BinderMeta) : Expr .anon × BinderMeta :=
  (Core.posOf ps b.1, posOfBinderMeta ps b.2)

/-- Target-major position renaming corresponding to `Core.posOf ps`. -/
def posOfTargetMajor (ps : List LevelParam) (M : TargetMajor .anon) : TargetMajor .anon :=
  { M with
    pfvs := M.pfvs.map (Core.posOf ps)
    lvls := M.lvls.map (posOfLevel ps)
    ds := M.ds.map (Core.posOf ps) }

/-- Class-constructor position renaming corresponding to `Core.posOf ps`. -/
def posOfClassCtor (ps : List LevelParam) (x : ClassCtor .anon) : ClassCtor .anon :=
  { x with
    tyD := Core.posOf ps x.tyD
    tyN := Core.posOf ps x.tyN }

/-- `ClassGen` position renaming corresponding to `Core.posOf ps` (handles `delta = 1` shifted
level parameters cleanly). -/
def posOfClassGen (ps : List LevelParam) (g : ClassGen .anon) : ClassGen .anon :=
  { nP := g.nP
    params := g.params.map (Core.posOf ps)
    cls := g.cls.map (posOfTargetMajor ps)
    formerTys := g.formerTys.map (Core.posOf ps)
    slots := g.slots
    ctors := g.ctors.map (List.map (posOfClassCtor ps))
    elim := posOfLevel ps g.elim
    pre := g.pre.map (posOfBinder ps) }

private theorem posOf_mkAppN (ps : List LevelParam) :
    ∀ (f : Expr .anon) (args : List (Expr .anon)),
      Core.posOf ps (Expr.mkAppN f args) = Expr.mkAppN (Core.posOf ps f) (args.map (Core.posOf ps))
  | _, [] => rfl
  | f, a :: as => posOf_mkAppN ps (.app f a) as

private theorem posOf_getAppArgs (ps : List LevelParam) :
    ∀ (e : Expr .anon), (Core.posOf ps e).getAppArgs = e.getAppArgs.map (Core.posOf ps)
  | .app f a => by
    simp only [Core.posOf, Expr.instantiateLevelParams, Expr.getAppArgs, List.map_append,
      List.map_singleton]
    exact congrArg (· ++ [Core.posOf ps a]) (posOf_getAppArgs ps f)
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lam _ _ _ | .forallE _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ => rfl

private theorem posOf_instantiate1 (ps : List LevelParam) :
    ∀ (e val : Expr .anon) (d : Nat),
      Core.posOf ps (e.instantiate1 val d) = (Core.posOf ps e).instantiate1 (Core.posOf ps val) d
  | .bvar i, val, d => by
    simp only [Expr.instantiate1, Core.posOf, Expr.instantiateLevelParams]
    split
    · rfl
    · split <;> rfl
  | .fvar _ _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .app a b, val, d => by
    simp only [Expr.instantiate1, Core.posOf, Expr.instantiateLevelParams]
    exact congrArg₂ Expr.app (posOf_instantiate1 ps a val d) (posOf_instantiate1 ps b val d)
  | .lam t b m, val, d => by
    simp only [Expr.instantiate1, Core.posOf, Expr.instantiateLevelParams]
    exact congrArg₂ (fun x y => Expr.lam x y _)
      (posOf_instantiate1 ps t val d) (posOf_instantiate1 ps b val (d + 1))
  | .forallE t b m, val, d => by
    simp only [Expr.instantiate1, Core.posOf, Expr.instantiateLevelParams]
    exact congrArg₂ (fun x y => Expr.forallE x y _)
      (posOf_instantiate1 ps t val d) (posOf_instantiate1 ps b val (d + 1))
  | .letE t v b l, val, d => by
    simp only [Expr.instantiate1, Core.posOf, Expr.instantiateLevelParams]
    have ht := posOf_instantiate1 ps t val d
    have hv := posOf_instantiate1 ps v val d
    have hb := posOf_instantiate1 ps b val (d + 1)
    simp only [Core.posOf] at ht hv hb
    rw [ht, hv, hb]
  | .proj s i e, val, d => by
    simp only [Expr.instantiate1, Core.posOf, Expr.instantiateLevelParams]
    exact congrArg (Expr.proj s i) (posOf_instantiate1 ps e val d)

private theorem posOf_abstract1 (ps : List LevelParam) (v : Nat) :
    ∀ (e : Expr .anon) (d : Nat),
      Core.posOf ps (e.abstract1 v d) = (Core.posOf ps e).abstract1 v d
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .fvar idx ty, d => by
    simp only [Expr.abstract1, Core.posOf, Expr.instantiateLevelParams]
    split <;> rfl
  | .app a b, d => by
    simp only [Expr.abstract1, Core.posOf, Expr.instantiateLevelParams]
    exact congrArg₂ Expr.app (posOf_abstract1 ps v a d) (posOf_abstract1 ps v b d)
  | .lam t b m, d => by
    simp only [Expr.abstract1, Core.posOf, Expr.instantiateLevelParams]
    exact congrArg₂ (fun x y => Expr.lam x y _)
      (posOf_abstract1 ps v t d) (posOf_abstract1 ps v b (d + 1))
  | .forallE t b m, d => by
    simp only [Expr.abstract1, Core.posOf, Expr.instantiateLevelParams]
    exact congrArg₂ (fun x y => Expr.forallE x y _)
      (posOf_abstract1 ps v t d) (posOf_abstract1 ps v b (d + 1))
  | .letE t v' b l, d => by
    simp only [Expr.abstract1, Core.posOf, Expr.instantiateLevelParams]
    have ht := posOf_abstract1 ps v t d
    have hv := posOf_abstract1 ps v v' d
    have hb := posOf_abstract1 ps v b (d + 1)
    simp only [Core.posOf] at ht hv hb
    rw [ht, hv, hb]
  | .proj s i e, d => by
    simp only [Expr.abstract1, Core.posOf, Expr.instantiateLevelParams]
    exact congrArg (Expr.proj s i) (posOf_abstract1 ps v e d)

private theorem posOf_closeTelescope (ps : List LevelParam) :
    ∀ (bs : List (Expr .anon × BinderMeta)) (i : Nat) (body : Expr .anon),
      Core.posOf ps (closeTelescope bs i body) =
        closeTelescope (bs.map (posOfBinder ps)) i (Core.posOf ps body)
  | [], _, _ => rfl
  | (dom, bm) :: bs, i, body => by
    change Expr.forallE (Core.posOf ps dom)
      (Core.posOf ps ((closeTelescope bs (i + 1) body).abstract1 i 0)) (posOfBinderMeta ps bm) =
      Expr.forallE (Core.posOf ps dom)
      ((closeTelescope (bs.map (posOfBinder ps)) (i + 1) (Core.posOf ps body)).abstract1 i 0)
      (posOfBinderMeta ps bm)
    rw [posOf_abstract1, posOf_closeTelescope]

private theorem posOf_closeLams (ps : List LevelParam) :
    ∀ (bs : List (Expr .anon × BinderMeta)) (i : Nat) (body : Expr .anon),
      Core.posOf ps (closeLams bs i body) =
        closeLams (bs.map (posOfBinder ps)) i (Core.posOf ps body)
  | [], _, _ => rfl
  | (dom, bm) :: bs, i, body => by
    change Expr.lam (Core.posOf ps dom)
      (Core.posOf ps ((closeLams bs (i + 1) body).abstract1 i 0)) (posOfBinderMeta ps bm) =
      Expr.lam (Core.posOf ps dom)
      ((closeLams (bs.map (posOfBinder ps)) (i + 1) (Core.posOf ps body)).abstract1 i 0)
      (posOfBinderMeta ps bm)
    rw [posOf_abstract1, posOf_closeLams]

private theorem posOf_openPisAtFvars (ps : List LevelParam) :
    ∀ (n : Nat) (e : Expr .anon) (i : Nat),
      openPisAtFvars n (Core.posOf ps e) i =
        (openPisAtFvars n e i).map fun (fvs, body) => (fvs.map (Core.posOf ps), Core.posOf ps body)
  | 0, _, _ => rfl
  | n + 1, .forallE dom body bm, i => by
    have hfe : Core.posOf ps (.forallE dom body bm) =
        .forallE (Core.posOf ps dom) (Core.posOf ps body) (posOfBinderMeta ps bm) := rfl
    have hfv : Core.posOf ps (.fvar i dom) = .fvar i (Core.posOf ps dom) := rfl
    rw [hfe]
    simp only [openPisAtFvars]
    rw [← hfv, ← posOf_instantiate1, posOf_openPisAtFvars ps n (body.instantiate1 (.fvar i dom)) (i + 1)]
    cases openPisAtFvars n (body.instantiate1 (.fvar i dom)) (i + 1) <;> rfl
  | _ + 1, .bvar _, _ | _ + 1, .fvar _ _, _ | _ + 1, .sort _, _ | _ + 1, .const _ _, _
  | _ + 1, .app _ _, _ | _ + 1, .lam _ _ _, _ | _ + 1, .letE _ _ _ _, _ | _ + 1, .lit _, _
  | _ + 1, .proj _ _ _, _ => rfl

private theorem posOf_instPisWith (ps : List LevelParam) :
    ∀ (xs : List (Expr .anon)) (e : Expr .anon),
      instPisWith (xs.map (Core.posOf ps)) (Core.posOf ps e) =
        (instPisWith xs e).map (Core.posOf ps)
  | [], _ => rfl
  | x :: xs, .forallE _ b _ => by
    simp only [List.map_cons, instPisWith, Core.posOf, Expr.instantiateLevelParams]
    rw [← Core.posOf, ← Core.posOf, ← posOf_instantiate1]
    exact posOf_instPisWith ps xs (b.instantiate1 x)
  | _ :: _, .bvar _ | _ :: _, .fvar _ _ | _ :: _, .sort _ | _ :: _, .const _ _
  | _ :: _, .app _ _ | _ :: _, .lam _ _ _ | _ :: _, .letE _ _ _ _ | _ :: _, .lit _
  | _ :: _, .proj _ _ _ => rfl

private theorem posOf_targetPiDomsWith (ps : List LevelParam) :
    ∀ (xs : List (Expr .anon)) (e : Expr .anon),
      targetPiDomsWith (xs.map (Core.posOf ps)) (Core.posOf ps e) =
        (targetPiDomsWith xs e).map (List.map (Core.posOf ps))
  | [], _ => rfl
  | x :: xs, .forallE d b _ => by
    simp only [List.map_cons, targetPiDomsWith, Core.posOf, Expr.instantiateLevelParams]
    rw [← Core.posOf, ← Core.posOf, ← Core.posOf, ← posOf_instantiate1,
      posOf_targetPiDomsWith ps xs (b.instantiate1 x)]
    cases targetPiDomsWith xs (b.instantiate1 x) <;> rfl
  | _ :: _, .bvar _ | _ :: _, .fvar _ _ | _ :: _, .sort _ | _ :: _, .const _ _
  | _ :: _, .app _ _ | _ :: _, .lam _ _ _ | _ :: _, .letE _ _ _ _ | _ :: _, .lit _
  | _ :: _, .proj _ _ _ => rfl

private theorem posOf_fvarTypeD (ps : List LevelParam) :
    ∀ (e : Expr .anon), (Core.posOf ps e).fvarTypeD = Core.posOf ps e.fvarTypeD
  | .fvar _ _ => rfl
  | .bvar _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ _ | .forallE _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ => rfl

private theorem posOf_classGen_bm (ps : List LevelParam) (g : ClassGen .anon) :
    (posOfClassGen ps g).bm = posOfBinderMeta ps g.bm := by
  simp only [ClassGen.bm, posOfClassGen, posOfBinderMeta, posOfLevel, Level.zeronessOf_subst]

private theorem posOf_classGen_binder (ps : List LevelParam) (g : ClassGen .anon) (x : Expr .anon) :
    (posOfClassGen ps g).binder (Core.posOf ps x) = posOfBinder ps (g.binder x) := by
  simp only [ClassGen.binder, posOfBinder, posOf_fvarTypeD, posOf_classGen_bm]

private theorem posOf_classGen_slotVar (ps : List LevelParam) (g : ClassGen .anon) (s : Nat) :
    (posOfClassGen ps g).slotVar s = Core.posOf ps (g.slotVar s) := rfl

private theorem posOf_classGen_motVar (ps : List LevelParam) (g : ClassGen .anon) (c : Nat) :
    (posOfClassGen ps g).motVar c = Core.posOf ps (g.motVar c) := rfl

private theorem getD_map_eq {α β : Type} (f : α → β) (xs : List α) (i : Nat) (dflt : α) :
    (xs.map f).getD i (f dflt) = f (xs.getD i dflt) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases xs[i]? <;> rfl

private theorem posOfTargetMajor_default (ps : List LevelParam) :
    posOfTargetMajor ps (default : TargetMajor .anon) = default := rfl

private theorem posOf_default_expr (ps : List LevelParam) :
    Core.posOf ps (default : Expr .anon) = default := rfl

private theorem posOf_classGen_major (ps : List LevelParam) (g : ClassGen .anon) (c d : Nat) :
    (posOfClassGen ps g).major c d =
      (g.major c d).map fun (ifs, maj) => (ifs.map (Core.posOf ps), Core.posOf ps maj) := by
  unfold ClassGen.major
  have hcls : (posOfClassGen ps g).cls.getD c default = posOfTargetMajor ps (g.cls.getD c default) := by
    simpa [posOfClassGen, posOfTargetMajor_default] using
      getD_map_eq (posOfTargetMajor ps) g.cls c default
  have hft : (posOfClassGen ps g).formerTys.getD c default =
      Core.posOf ps (g.formerTys.getD c default) := by
    simpa [posOfClassGen, posOf_default_expr] using
      getD_map_eq (Core.posOf ps) g.formerTys c default
  rw [hcls, hft]
  dsimp only [posOfTargetMajor]
  rw [posOf_instPisWith]
  cases hinst : instPisWith (g.cls.getD c default).ds (g.formerTys.getD c default) with
  | none => rfl
  | some ty =>
    simp only [Option.map_some, bind, Option.bind, posOf_openPisAtFvars]
    cases hop : openPisAtFvars (g.cls.getD c default).nIdx ty d with
    | none => rfl
    | some p =>
      rcases p with ⟨ifs, body⟩
      simp only [Option.map_some, pure, Option.some.injEq, Prod.mk.injEq, true_and]
      rw [posOf_mkAppN, List.map_append]
      rfl

/-- Exact level-parameter shift commutation for `classGenRecTy`: renaming level parameters via
`Core.posOf ps` commutes with `classGenRecTy` (including for `delta = 1` shifted parameters). -/
theorem posOf_classGenRecTy (ps : List LevelParam) (g : ClassGen .anon) (c : Nat)
    {ty : Expr .anon} (h : classGenRecTy g c = some ty) :
    classGenRecTy (posOfClassGen ps g) c = some (Core.posOf ps ty) := by
  unfold classGenRecTy at h ⊢
  dsimp only at h ⊢
  have hpreLen : (posOfClassGen ps g).pre.length = g.pre.length := by
    simp [posOfClassGen]
  rw [hpreLen, posOf_classGen_major]
  cases hm : g.major c g.pre.length with
  | none => rw [hm] at h; cases h
  | some p =>
    rw [hm] at h
    rcases p with ⟨ifs, maj⟩
    simp only [Option.map_some, bind, Option.bind, pure, Option.some.injEq] at h ⊢
    subst h
    rw [posOf_closeTelescope, posOf_mkAppN]
    have hpreMap : (posOfClassGen ps g).pre = g.pre.map (posOfBinder ps) := rfl
    have hbindMap : (ifs.map (Core.posOf ps)).map (posOfClassGen ps g).binder =
        (ifs.map g.binder).map (posOfBinder ps) := by
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro x _
      exact posOf_classGen_binder ps g x
    simp only [List.map_append, List.map_singleton, List.length_map, hpreMap, hbindMap,
      posOfBinder, posOf_classGen_bm, posOf_classGen_motVar]
    rfl

private theorem posOf_classGen_ihParts (ps : List LevelParam) (g : ClassGen .anon)
    (t tele : Nat) (w : Expr .anon) (d : Nat) :
    (posOfClassGen ps g).ihParts t tele (Core.posOf ps w) d =
      (g.ihParts t tele w d).map fun (xs, idx) =>
        (xs.map (Core.posOf ps), idx.map (Core.posOf ps)) := by
  unfold ClassGen.ihParts
  have hcls : (posOfClassGen ps g).cls.getD t default = posOfTargetMajor ps (g.cls.getD t default) := by
    simpa [posOfClassGen, posOfTargetMajor_default] using
      getD_map_eq (posOfTargetMajor ps) g.cls t default
  rw [posOf_openPisAtFvars, hcls]
  cases hop : openPisAtFvars tele w d with
  | none => rfl
  | some p =>
    rcases p with ⟨xs, leaf⟩
    simp only [Option.map_some, bind, Option.bind, pure,
      posOfTargetMajor, posOf_getAppArgs, List.map_drop]

private theorem filterMapM_option_map {α β γ : Type}
    (f : α → Option (Option β)) (f' : α → Option (Option γ)) (g : β → γ)
    (hstep : ∀ a, f' a = (f a).map (Option.map g)) (xs : List α) :
    List.filterMapM f' xs = (List.filterMapM f xs).map (List.map g) := by
  have hloop : ∀ (ys : List α) (acc : List β),
      List.filterMapM.loop f' ys (acc.map g) =
        (List.filterMapM.loop f ys acc).map (List.map g) := by
    intro ys
    induction ys with
    | nil => intro acc; simp [List.filterMapM.loop, List.map_reverse]
    | cons y ys ih =>
      intro acc
      simp only [List.filterMapM.loop, hstep y]
      cases f y with
      | none => rfl
      | some o =>
        cases o with
        | none =>
          simp only [Option.map_some, Option.map_none, bind, Option.bind]
          exact ih acc
        | some b =>
          simp only [Option.map_some, bind, Option.bind]
          simpa only [List.map_cons] using ih (b :: acc)
  simpa [List.filterMapM] using hloop xs []

/-- Exact level-parameter shift commutation for `classGenRule`: renaming level parameters via
`Core.posOf ps` commutes with `classGenRule` (including for `delta = 1` shifted parameters). -/
theorem posOf_classGenRule (ps : List LevelParam) (g : ClassGen .anon)
    (recOf : Nat → Option (Key .anon)) (rlvls : List Level) (c : Nat) (x : ClassCtor .anon)
    {rhs : Expr .anon} (h : classGenRule g recOf rlvls c x = some rhs) :
    classGenRule (posOfClassGen ps g) recOf (rlvls.map (posOfLevel ps)) c (posOfClassCtor ps x) =
      some (Core.posOf ps rhs) := by
  unfold classGenRule at h ⊢
  dsimp only at h ⊢
  have hpreLen : (posOfClassGen ps g).pre.length = g.pre.length := by simp [posOfClassGen]
  have hslots : (posOfClassGen ps g).slots = g.slots := rfl
  have hnP : (posOfClassGen ps g).nP = g.nP := rfl
  have hnF : (posOfClassCtor ps x).nF = x.nF := rfl
  have hname : (posOfClassCtor ps x).cv.name = x.cv.name := rfl
  have hkinds : (posOfClassCtor ps x).kinds = x.kinds := rfl
  rw [hpreLen, hslots, hnP, hnF, hname, hkinds]
  cases hfind : ((List.range g.slots.length).zip g.slots).find? _ with
  | none => simp only [hfind, bind, Option.bind] at h; cases h
  | some sp =>
    rcases sp with ⟨s, sl⟩
    simp only [hfind, bind, Option.bind] at h ⊢
    rw [show (posOfClassCtor ps x).tyD = Core.posOf ps x.tyD from rfl,
        show (posOfClassCtor ps x).tyN = Core.posOf ps x.tyN from rfl,
        posOf_openPisAtFvars]
    cases hop : openPisAtFvars x.nF x.tyD g.pre.length with
    | none => simp only [hop] at h; cases h
    | some fp =>
      rcases fp with ⟨fvs, res⟩
      simp only [hop, Option.map_some, posOf_targetPiDomsWith] at h ⊢
      cases hws : targetPiDomsWith fvs x.tyN with
      | none => simp only [hws] at h; cases h
      | some ws =>
        simp only [hws, Option.map_some] at h ⊢
        have hpvars :
            ((List.range g.pre.length).map fun i =>
              if i < g.nP then (posOfClassGen ps g).params.getD i default
              else (posOfClassGen ps g).slotVar (i - g.nP)) =
            ((List.range g.pre.length).map fun i =>
              if i < g.nP then g.params.getD i default else g.slotVar (i - g.nP)).map
              (Core.posOf ps) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro i _
          by_cases hi : i < g.nP
          · simp only [hi, ↓reduceIte, Function.comp_apply]
            simpa [posOfClassGen, posOf_default_expr] using
              getD_map_eq (Core.posOf ps) g.params i default
          · simp only [hi, ↓reduceIte, Function.comp_apply]
            rfl
        have hihsStep : ∀ i,
            (match x.kinds.getD i .ordinary with
            | .ordinary => (some none : Option (Option (Expr .anon)))
            | .recursive t tele => do
              let f := (fvs.map (Core.posOf ps)).getD i default
              let (xs, idx) ← (posOfClassGen ps g).ihParts t tele
                ((ws.map (Core.posOf ps)).getD i default) (g.pre.length + x.nF)
              let r ← recOf t
              pure (some (closeLams (xs.map (posOfClassGen ps g).binder) (g.pre.length + x.nF)
                (Expr.mkAppN (.const r (rlvls.map (posOfLevel ps)))
                  (((List.range g.pre.length).map fun j =>
                    if j < g.nP then (posOfClassGen ps g).params.getD j default
                    else (posOfClassGen ps g).slotVar (j - g.nP)) ++ idx ++
                    [Expr.mkAppN f xs]))))) =
            (match x.kinds.getD i .ordinary with
            | .ordinary => (some none : Option (Option (Expr .anon)))
            | .recursive t tele => do
              let f := fvs.getD i default
              let (xs, idx) ← g.ihParts t tele (ws.getD i default) (g.pre.length + x.nF)
              let r ← recOf t
              pure (some (closeLams (xs.map g.binder) (g.pre.length + x.nF)
                (Expr.mkAppN (.const r rlvls)
                  (((List.range g.pre.length).map fun j =>
                    if j < g.nP then g.params.getD j default
                    else g.slotVar (j - g.nP)) ++ idx ++
                    [Expr.mkAppN f xs]))))).map (Option.map (Core.posOf ps)) := by
          intro i
          cases hk : x.kinds.getD i .ordinary with
          | ordinary => rfl
          | recursive t tele =>
            have hfEq : (fvs.map (Core.posOf ps)).getD i default =
                Core.posOf ps (fvs.getD i default) := by
              simpa [posOf_default_expr] using getD_map_eq (Core.posOf ps) fvs i default
            have hwEq : (ws.map (Core.posOf ps)).getD i default =
                Core.posOf ps (ws.getD i default) := by
              simpa [posOf_default_expr] using getD_map_eq (Core.posOf ps) ws i default
            dsimp only
            rw [hfEq, hwEq, posOf_classGen_ihParts, hpvars]
            cases hih : g.ihParts t tele (ws.getD i default) (g.pre.length + x.nF) with
            | none => rfl
            | some xi =>
              rcases xi with ⟨xs, idx⟩
              simp only [Option.map_some, bind, Option.bind]
              cases hr : recOf t with
              | none => rfl
              | some r =>
                simp only [pure, Option.map_some, Option.some.injEq]
                rw [posOf_closeLams, posOf_mkAppN]
                have hbindMap : (xs.map (Core.posOf ps)).map (posOfClassGen ps g).binder =
                    (xs.map g.binder).map (posOfBinder ps) := by
                  rw [List.map_map, List.map_map]
                  apply List.map_congr_left
                  intro y _
                  exact posOf_classGen_binder ps g y
                simp only [hbindMap, List.map_append, List.map_singleton, posOf_mkAppN]
                rfl
        let stepG : Nat → Option (Option (Expr .anon)) := fun i =>
          match x.kinds.getD i .ordinary with
          | .ordinary => some none
          | .recursive t tele =>
            Option.bind (g.ihParts t tele (ws.getD i default) (g.pre.length + x.nF)) fun __x =>
            Option.bind (recOf t) fun r =>
              pure (some (closeLams (List.map g.binder __x.1) (g.pre.length + x.nF)
                ((Expr.const r rlvls).mkAppN
                  (List.map (fun j => if j < g.nP then g.params.getD j default else g.slotVar (j - g.nP))
                    (List.range g.pre.length) ++ __x.2 ++ [(fvs.getD i default).mkAppN __x.1]))))
        let stepP : Nat → Option (Option (Expr .anon)) := fun i =>
          match x.kinds.getD i .ordinary with
          | .ordinary => some none
          | .recursive t tele =>
            Option.bind ((posOfClassGen ps g).ihParts t tele
                ((ws.map (Core.posOf ps)).getD i default) (g.pre.length + x.nF)) fun __x =>
            Option.bind (recOf t) fun r =>
              pure (some (closeLams (List.map (posOfClassGen ps g).binder __x.1) (g.pre.length + x.nF)
                ((Expr.const r (rlvls.map (posOfLevel ps))).mkAppN
                  (List.map (fun j => if j < g.nP then (posOfClassGen ps g).params.getD j default
                    else (posOfClassGen ps g).slotVar (j - g.nP))
                    (List.range g.pre.length) ++ __x.2 ++
                    [((fvs.map (Core.posOf ps)).getD i default).mkAppN __x.1]))))
        have hstepEq : ∀ i, stepP i = (stepG i).map (Option.map (Core.posOf ps)) := hihsStep
        have hihsEq : List.filterMapM stepP (List.range x.nF) =
            (List.filterMapM stepG (List.range x.nF)).map (List.map (Core.posOf ps)) :=
          filterMapM_option_map stepG stepP (Core.posOf ps) hstepEq (List.range x.nF)
        change Option.bind (List.filterMapM stepG (List.range x.nF)) _ = some rhs at h
        change Option.bind (List.filterMapM stepP (List.range x.nF)) _ = some (Core.posOf ps rhs)
        rw [hihsEq]
        cases hihs : List.filterMapM stepG (List.range x.nF) with
        | none => rw [hihs] at h; cases h
        | some ihs =>
          rw [hihs] at h
          simp only [Option.bind_some, Option.map_some, pure, Option.some.injEq] at h ⊢
          subst h
          rw [posOf_closeLams, posOf_mkAppN]
          have hpreMap : (posOfClassGen ps g).pre = g.pre.map (posOfBinder ps) := rfl
          have hbindMap : (fvs.map (Core.posOf ps)).map (posOfClassGen ps g).binder =
              (fvs.map g.binder).map (posOfBinder ps) := by
            rw [List.map_map, List.map_map]
            apply List.map_congr_left
            intro y _
            exact posOf_classGen_binder ps g y
          simp only [hpreMap, hbindMap, List.map_append, posOf_classGen_slotVar]

private theorem level_subst_nodup_getElem? :
    ∀ (ks : List LevelParam) (vs : List Level) (k : LevelParam) (j : Nat),
      ks.Nodup → ks.length = vs.length → ks[j]? = some k →
      Level.subst ks vs (.param k) = vs.getD j (.param k)
  | [], _, _, _, _, _, h => by simp at h
  | x :: xs, vs, k, j, hnd, hlen, hget => by
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget; simp [Level.subst, Level.subst.go]
      | succ j' =>
        simp only [List.getElem?_cons_succ] at hget
        have hne : x ≠ k := by
          intro heqx; subst heqx
          exact (List.nodup_cons.mp hnd).1 (List.mem_of_getElem? hget)
        simp only [Level.subst, Level.subst.go, ite_eq_right hne]
        exact level_subst_nodup_getElem? xs vs k j' (List.nodup_cons.mp hnd).2 (by simpa using hlen) hget

private theorem posOfLevel_param_eq {ps : List LevelParam}
    (hperm : ps.Perm (List.range ps.length)) {p : LevelParam}
    (hp : Level.allParamsDefined ps (.param p) = true) :
    ∃ i, ps[i]? = some p ∧ posOfLevel ps (.param p) = .param i := by
  simp only [Level.allParamsDefined, List.contains_eq_mem, decide_eq_true_eq] at hp
  have hnd : ps.Nodup := hperm.nodup_iff.mpr List.nodup_range
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hp
  have hiLt : i < ps.length := (List.getElem?_eq_some_iff.mp hi).1
  refine ⟨i, hi, ?_⟩
  have hlenV : ps.length = (Core.posLevels ps).length := by simp [Core.posLevels]
  have hs := level_subst_nodup_getElem? ps (Core.posLevels ps) p i hnd hlenV hi
  unfold posOfLevel
  rw [hs]
  simp only [Core.posLevels, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hiLt, Option.map_some, Option.getD_some]

private theorem level_posOf_injective {ps : List LevelParam}
    (hperm : ps.Perm (List.range ps.length)) :
    ∀ {u₁ u₂ : Level},
      u₁.allParamsDefined ps = true → u₂.allParamsDefined ps = true →
      posOfLevel ps u₁ = posOfLevel ps u₂ → u₁ = u₂
  | .zero, .zero, _, _, _ => rfl
  | .succ u₁, .succ u₂, h1, h2, heq =>
    congrArg Level.succ (level_posOf_injective hperm h1 h2 (Level.succ.inj heq))
  | .max a₁ b₁, .max a₂ b₂, h1, h2, heq => by
    simp only [Level.allParamsDefined, Bool.and_eq_true] at h1 h2
    obtain ⟨ha, hb⟩ := Level.max.inj heq
    exact congrArg₂ Level.max (level_posOf_injective hperm h1.1 h2.1 ha)
      (level_posOf_injective hperm h1.2 h2.2 hb)
  | .imax a₁ b₁, .imax a₂ b₂, h1, h2, heq => by
    simp only [Level.allParamsDefined, Bool.and_eq_true] at h1 h2
    obtain ⟨ha, hb⟩ := Level.imax.inj heq
    exact congrArg₂ Level.imax (level_posOf_injective hperm h1.1 h2.1 ha)
      (level_posOf_injective hperm h1.2 h2.2 hb)
  | .param p₁, .param p₂, h1, h2, heq => by
    obtain ⟨i₁, hi₁, hs₁⟩ := posOfLevel_param_eq hperm h1
    obtain ⟨i₂, hi₂, hs₂⟩ := posOfLevel_param_eq hperm h2
    rw [hs₁, hs₂] at heq
    obtain rfl := Level.param.inj heq
    exact congrArg Level.param (Option.some.inj (hi₁.symm.trans hi₂))
  | .zero, .succ _, _, _, h | .zero, .max _ _, _, _, h | .zero, .imax _ _, _, _, h
  | .succ _, .zero, _, _, h | .succ _, .max _ _, _, _, h | .succ _, .imax _ _, _, _, h
  | .max _ _, .zero, _, _, h | .max _ _, .succ _, _, _, h | .max _ _, .imax _ _, _, _, h
  | .imax _ _, .zero, _, _, h | .imax _ _, .succ _, _, _, h | .imax _ _, .max _ _, _, _, h => by
    simp [posOfLevel, Level.subst] at h
  | .param _, .zero, h1, _, h | .param _, .succ _, h1, _, h
  | .param _, .max _ _, h1, _, h | .param _, .imax _ _, h1, _, h => by
    obtain ⟨_, _, hs⟩ := posOfLevel_param_eq hperm h1
    rw [hs] at h; simp [posOfLevel, Level.subst] at h
  | .zero, .param _, _, h2, h | .succ _, .param _, _, h2, h
  | .max _ _, .param _, _, h2, h | .imax _ _, .param _, _, h2, h => by
    obtain ⟨_, _, hs⟩ := posOfLevel_param_eq hperm h2
    rw [hs] at h; simp [posOfLevel, Level.subst] at h

/-- Injectivity of `Core.posOf ps` up to `Expr.resetMeta` when `ps` is a permutation of
`List.range ps.length` and both expressions only mention level parameters in `ps`. -/
theorem resetMeta_eq_of_posOf_perm {ps : List LevelParam}
    (hperm : ps.Perm (List.range ps.length)) :
    ∀ {e₁ e₂ : Expr .anon},
      e₁.allLevelParamsDefined ps = true →
      e₂.allLevelParamsDefined ps = true →
      (Core.posOf ps e₁).resetMeta = (Core.posOf ps e₂).resetMeta →
      e₁.resetMeta = e₂.resetMeta
  | .bvar i, .bvar j, _, _, h => by
    simp only [Core.posOf, Expr.instantiateLevelParams, Expr.resetMeta, Expr.bvar.injEq] at h
    subst h; rfl
  | .fvar i t₁, .fvar j t₂, h1, h2, h => by
    simp only [Core.posOf, Expr.instantiateLevelParams, Expr.resetMeta, Expr.fvar.injEq] at h
    obtain ⟨rfl, ht⟩ := h
    exact congrArg (Expr.fvar i) (resetMeta_eq_of_posOf_perm hperm h1 h2 ht)
  | .sort u₁, .sort u₂, h1, h2, h => by
    simp only [Core.posOf, Expr.instantiateLevelParams, Expr.resetMeta, Expr.sort.injEq] at h
    exact congrArg Expr.sort (level_posOf_injective hperm h1 h2 h)
  | .const n₁ us₁, .const n₂ us₂, h1, h2, h => by
    simp only [Core.posOf, Expr.instantiateLevelParams, Expr.resetMeta, Expr.const.injEq] at h
    obtain ⟨rfl, hus⟩ := h
    simp only [Expr.allLevelParamsDefined, List.all_eq_true] at h1 h2
    have hls : ∀ (xs ys : List Level),
        (∀ u ∈ xs, u.allParamsDefined ps = true) →
        (∀ u ∈ ys, u.allParamsDefined ps = true) →
        xs.map (Level.subst ps (Core.posLevels ps)) = ys.map (Level.subst ps (Core.posLevels ps)) →
        xs = ys := by
      intro xs
      induction xs with
      | nil => intro ys _ _ he; cases ys <;> simp at he ⊢
      | cons u₁ xs ih =>
        intro ys hx hy he
        cases ys with
        | nil => simp at he
        | cons u₂ ys =>
          simp only [List.map_cons, List.cons.injEq] at he
          exact congrArg₂ List.cons
            (level_posOf_injective hperm (hx u₁ List.mem_cons_self) (hy u₂ List.mem_cons_self) he.1)
            (ih ys (fun u hu => hx u (List.mem_cons_of_mem _ hu))
              (fun u hu => hy u (List.mem_cons_of_mem _ hu)) he.2)
    rw [hls us₁ us₂ h1 h2 hus]
  | .lit l₁, .lit l₂, _, _, h => by
    simp only [Core.posOf, Expr.instantiateLevelParams, Expr.resetMeta, Expr.lit.injEq] at h
    subst h; rfl
  | .app f₁ a₁, .app f₂ a₂, h1, h2, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h1 h2
    simp only [Core.posOf, Expr.instantiateLevelParams, Expr.resetMeta, Expr.app.injEq] at h
    exact congrArg₂ Expr.app
      (resetMeta_eq_of_posOf_perm hperm h1.1 h2.1 h.1)
      (resetMeta_eq_of_posOf_perm hperm h1.2 h2.2 h.2)
  | .lam t₁ b₁ m₁, .lam t₂ b₂ m₂, h1, h2, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h1 h2
    simp only [Core.posOf, Expr.instantiateLevelParams, Expr.resetMeta, Expr.lam.injEq] at h
    have ht := resetMeta_eq_of_posOf_perm hperm h1.1.1 h2.1.1 h.1
    have hb := resetMeta_eq_of_posOf_perm hperm h1.1.2 h2.1.2 h.2.1
    simp only [Expr.resetMeta, ht, hb, h.2.2]
  | .forallE t₁ b₁ m₁, .forallE t₂ b₂ m₂, h1, h2, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h1 h2
    simp only [Core.posOf, Expr.instantiateLevelParams, Expr.resetMeta, Expr.forallE.injEq] at h
    have ht := resetMeta_eq_of_posOf_perm hperm h1.1.1 h2.1.1 h.1
    have hb := resetMeta_eq_of_posOf_perm hperm h1.1.2 h2.1.2 h.2.1
    simp only [Expr.resetMeta, ht, hb, h.2.2]
  | .letE t₁ v₁ b₁ l₁, .letE t₂ v₂ b₂ l₂, h1, h2, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h1 h2
    simp only [Core.posOf, Expr.instantiateLevelParams, Expr.resetMeta, Expr.letE.injEq] at h
    have ht := resetMeta_eq_of_posOf_perm hperm h1.1.1 h2.1.1 h.1
    have hv := resetMeta_eq_of_posOf_perm hperm h1.1.2 h2.1.2 h.2.1
    have hb := resetMeta_eq_of_posOf_perm hperm h1.2 h2.2 h.2.2.1
    simp only [Expr.resetMeta, ht, hv, hb, h.2.2.2]
  | .proj s₁ i₁ e₁, .proj s₂ i₂ e₂, h1, h2, h => by
    simp only [Core.posOf, Expr.instantiateLevelParams, Expr.resetMeta, Expr.proj.injEq] at h
    obtain ⟨rfl, rfl, he⟩ := h
    exact congrArg (Expr.proj s₁ i₁) (resetMeta_eq_of_posOf_perm hperm h1 h2 he)
  | .bvar _, .fvar _ _, _, _, h | .bvar _, .sort _, _, _, h | .bvar _, .const _ _, _, _, h
  | .bvar _, .app _ _, _, _, h | .bvar _, .lam _ _ _, _, _, h | .bvar _, .forallE _ _ _, _, _, h
  | .bvar _, .letE _ _ _ _, _, _, h | .bvar _, .lit _, _, _, h | .bvar _, .proj _ _ _, _, _, h
  | .fvar _ _, .bvar _, _, _, h | .fvar _ _, .sort _, _, _, h | .fvar _ _, .const _ _, _, _, h
  | .fvar _ _, .app _ _, _, _, h | .fvar _ _, .lam _ _ _, _, _, h | .fvar _ _, .forallE _ _ _, _, _, h
  | .fvar _ _, .letE _ _ _ _, _, _, h | .fvar _ _, .lit _, _, _, h | .fvar _ _, .proj _ _ _, _, _, h
  | .sort _, .bvar _, _, _, h | .sort _, .fvar _ _, _, _, h | .sort _, .const _ _, _, _, h
  | .sort _, .app _ _, _, _, h | .sort _, .lam _ _ _, _, _, h | .sort _, .forallE _ _ _, _, _, h
  | .sort _, .letE _ _ _ _, _, _, h | .sort _, .lit _, _, _, h | .sort _, .proj _ _ _, _, _, h
  | .const _ _, .bvar _, _, _, h | .const _ _, .fvar _ _, _, _, h | .const _ _, .sort _, _, _, h
  | .const _ _, .app _ _, _, _, h | .const _ _, .lam _ _ _, _, _, h | .const _ _, .forallE _ _ _, _, _, h
  | .const _ _, .letE _ _ _ _, _, _, h | .const _ _, .lit _, _, _, h | .const _ _, .proj _ _ _, _, _, h
  | .app _ _, .bvar _, _, _, h | .app _ _, .fvar _ _, _, _, h | .app _ _, .sort _, _, _, h
  | .app _ _, .const _ _, _, _, h | .app _ _, .lam _ _ _, _, _, h | .app _ _, .forallE _ _ _, _, _, h
  | .app _ _, .letE _ _ _ _, _, _, h | .app _ _, .lit _, _, _, h | .app _ _, .proj _ _ _, _, _, h
  | .lam _ _ _, .bvar _, _, _, h | .lam _ _ _, .fvar _ _, _, _, h | .lam _ _ _, .sort _, _, _, h
  | .lam _ _ _, .const _ _, _, _, h | .lam _ _ _, .app _ _, _, _, h | .lam _ _ _, .forallE _ _ _, _, _, h
  | .lam _ _ _, .letE _ _ _ _, _, _, h | .lam _ _ _, .lit _, _, _, h | .lam _ _ _, .proj _ _ _, _, _, h
  | .forallE _ _ _, .bvar _, _, _, h | .forallE _ _ _, .fvar _ _, _, _, h | .forallE _ _ _, .sort _, _, _, h
  | .forallE _ _ _, .const _ _, _, _, h | .forallE _ _ _, .app _ _, _, _, h | .forallE _ _ _, .lam _ _ _, _, _, h
  | .forallE _ _ _, .letE _ _ _ _, _, _, h | .forallE _ _ _, .lit _, _, _, h | .forallE _ _ _, .proj _ _ _, _, _, h
  | .letE _ _ _ _, .bvar _, _, _, h | .letE _ _ _ _, .fvar _ _, _, _, h | .letE _ _ _ _, .sort _, _, _, h
  | .letE _ _ _ _, .const _ _, _, _, h | .letE _ _ _ _, .app _ _, _, _, h | .letE _ _ _ _, .lam _ _ _, _, _, h
  | .letE _ _ _ _, .forallE _ _ _, _, _, h | .letE _ _ _ _, .lit _, _, _, h | .letE _ _ _ _, .proj _ _ _, _, _, h
  | .lit _, .bvar _, _, _, h | .lit _, .fvar _ _, _, _, h | .lit _, .sort _, _, _, h
  | .lit _, .const _ _, _, _, h | .lit _, .app _ _, _, _, h | .lit _, .lam _ _ _, _, _, h
  | .lit _, .forallE _ _ _, _, _, h | .lit _, .letE _ _ _ _, _, _, h | .lit _, .proj _ _ _, _, _, h
  | .proj _ _ _, .bvar _, _, _, h | .proj _ _ _, .fvar _ _, _, _, h | .proj _ _ _, .sort _, _, _, h
  | .proj _ _ _, .const _ _, _, _, h | .proj _ _ _, .app _ _, _, _, h | .proj _ _ _, .lam _ _ _, _, _, h
  | .proj _ _ _, .forallE _ _ _, _, _, h | .proj _ _ _, .letE _ _ _ _, _, _, h | .proj _ _ _, .lit _, _, _, h => by
    simp [Core.posOf, Expr.instantiateLevelParams, Expr.resetMeta] at h

/-! ### 3d. `infer_classGenRule_opened` (`classRecsRulesOk_of_genRules` body typing & datum) -/

/-- Builds a full-grade `Infer` derivation for `Expr.mkAppN f args` when `f` has a `∀`-telescope
type `T` whose instantiated domains match the arguments' inferred types (up to `DefEq`). -/
theorem infer_mkAppN_telescope {env : Env .anon} {d : Nat} :
    ∀ (args : List (Expr .anon)) (f T res : Expr .anon),
      Infer env .full d f T →
      instPisWith args T = some res →
      (∀ (k : Nat) (a dom body : Expr .anon) (bm : BinderMeta),
        args[k]? = some a →
        instPisWith (args.take k) T = some (.forallE dom body bm) →
        ∃ aty, Infer env .full d a aty ∧ DefEq env d aty dom) →
      Infer env .full d (Expr.mkAppN f args) res
  | [], f, T, res, hf, hinst, _ => by
    simp only [instPisWith, Option.some.injEq] at hinst
    subst hinst
    exact hf
  | a :: as, f, T, res, hf, hinst, hargs => by
    cases T with
    | forallE dom body bm =>
      simp only [instPisWith] at hinst
      obtain ⟨aty, ha, hde⟩ := hargs 0 a dom body bm rfl rfl
      have hfa : Infer env .full d (.app f a) (body.instantiate1 a) :=
        .app hf .refl ha hde
      exact infer_mkAppN_telescope as (.app f a) (body.instantiate1 a) res hfa hinst
        (fun k a' dom' body' bm' hk htake =>
          hargs (k + 1) a' dom' body' bm' hk (by simpa [instPisWith] using htake))
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _
    | letE _ _ _ _ | lit _ | proj _ _ _ => simp [instPisWith] at hinst

/-- Uniqueness of full-grade `Infer` on an application of a free variable `(.fvar idx T)` whose
type `T` is a syntactic `∀`-telescope of at least `args.length` binders (via `Red.rigid`). -/
theorem infer_mkAppN_fvar_unique {env : Env .anon} {d : Nat} :
    ∀ (args : List (Expr .anon)) (f T res ty : Expr .anon),
      (∀ ty', Infer env .full d f ty' → ty' = T) →
      instPisWith args T = some res →
      Infer env .full d (Expr.mkAppN f args) ty →
      ty = res
  | [], f, T, res, ty, huniq, hinst, hinf => by
    simp only [instPisWith, Option.some.injEq] at hinst
    subst hinst
    exact huniq ty hinf
  | a :: as, f, T, res, ty, huniq, hinst, hinf => by
    cases T with
    | forallE dom body bm =>
      simp only [instPisWith] at hinst
      refine infer_mkAppN_fvar_unique as (.app f a) (body.instantiate1 a) res ty ?_ hinst hinf
      intro ty' hfa
      cases hfa with
      | app hf' hr' _ _ =>
        have hfty := huniq _ hf'
        subst hfty
        have hrig := Red.rigid hr' rfl
        obtain ⟨_, rfl, _⟩ := Expr.forallE.inj hrig
        rfl
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _
    | letE _ _ _ _ | lit _ | proj _ _ _ => simp [instPisWith] at hinst

private theorem peelNeverPis_abstract1 :
    ∀ (n : Nat) (e : Expr .anon) (v d : Nat) (res : Expr .anon),
      e.peelNeverPis n = some res →
      (e.abstract1 v d).peelNeverPis n = some (res.abstract1 v (d + n))
  | 0, _, _, _, _, h => by
    simp only [Expr.peelNeverPis, Option.some.injEq] at h ⊢
    subst h; rfl
  | n + 1, .forallE dom body bm, v, d, res, h => by
    simp only [Expr.peelNeverPis] at h
    split at h
    · rename_i hnev
      simp only [Expr.abstract1, Expr.peelNeverPis, hnev, ↓reduceIte]
      have ih := peelNeverPis_abstract1 n body v (d + 1) res h
      rwa [show d + 1 + n = d + (n + 1) by omega] at ih
    · cases h
  | _ + 1, .bvar _, _, _, _, h | _ + 1, .fvar _ _, _, _, _, h | _ + 1, .sort _, _, _, _, h
  | _ + 1, .const _ _, _, _, _, h | _ + 1, .app _ _, _, _, _, h | _ + 1, .lam _ _ _, _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, _, h | _ + 1, .lit _, _, _, _, h | _ + 1, .proj _ _ _, _, _, _, h => by
    simp [Expr.peelNeverPis] at h

private theorem peelNeverPis_closeTelescope_sort :
    ∀ (bs : List (Expr .anon × BinderMeta)) (i : Nat) (maj : Expr .anon) (u : Level),
      (∀ b ∈ bs, b.2.pw.isNever = true) →
      (closeTelescope bs i (.forallE maj (.sort u) default)).peelNeverPis (bs.length + 1) =
        some (.sort u)
  | [], _, _, _, _ => rfl
  | (dom, bm) :: bs, i, maj, u, hnev => by
    have hbm : bm.pw.isNever = true := hnev (dom, bm) List.mem_cons_self
    have hrest := peelNeverPis_closeTelescope_sort bs (i + 1) maj u
      (fun b hb => hnev b (List.mem_cons_of_mem _ hb))
    simp only [closeTelescope, List.length_cons, Expr.peelNeverPis, hbm, ↓reduceIte]
    have habs := peelNeverPis_abstract1 (bs.length + 1)
      (closeTelescope bs (i + 1) (.forallE maj (.sort u) default)) i 0 (.sort u) hrest
    exact habs

private theorem numArgs_mkAppN : ∀ (f : Expr .anon) (args : List (Expr .anon)),
    (Expr.mkAppN f args).numArgs = f.numArgs + args.length
  | _, [] => rfl
  | f, a :: as => by
    change (Expr.mkAppN (.app f a) as).numArgs = f.numArgs + (as.length + 1)
    rw [numArgs_mkAppN (.app f a) as]
    simp only [Expr.numArgs]
    omega

/-- Syntactic sort-datum read of any motive application `Expr.mkAppN (.fvar motIdx motTy) margs`
where `motTy = closeTelescope (ifs.map classBinder) d (.forallE maj (.sort elim) default)` and
`margs.length = ifs.length + 1`. -/
theorem typeSortPW_motive_app {motIdx d : Nat} {ifs margs : List (Expr .anon)}
    {maj : Expr .anon} {elim : Level}
    (hlen : margs.length = ifs.length + 1) :
    typeSortPW (fun _ => none)
      (Expr.mkAppN (.fvar motIdx (closeTelescope (ifs.map classBinder) d (.forallE maj (.sort elim) default)))
        margs) =
      some (Level.zeronessOf elim) := by
  have hne : margs ≠ [] := by intro h; simp [h] at hlen
  have hnotForall : ¬ (∃ t b m, Expr.mkAppN (.fvar motIdx
      (closeTelescope (ifs.map classBinder) d (.forallE maj (.sort elim) default))) margs =
      .forallE t b m) := by
    cases hm : margs with
    | nil => exact absurd hm hne
    | cons a as =>
      have hgo : ∀ (f a' : Expr .anon) (xs : List (Expr .anon)),
          ∃ f' a'', Expr.mkAppN (.app f a') xs = .app f' a'' := by
        intro f a' xs
        induction xs generalizing f a' with
        | nil => exact ⟨f, a', rfl⟩
        | cons x xs ih => exact ih (.app f a') x
      obtain ⟨f', a', hEq⟩ := hgo
        (.fvar motIdx (closeTelescope (ifs.map classBinder) d (.forallE maj (.sort elim) default)))
        a as
      rintro ⟨t, b, m, h⟩
      simp only [Expr.mkAppN] at h
      rw [hEq] at h; cases h
  have hpeel :
      (closeTelescope (ifs.map classBinder) d (.forallE maj (.sort elim) default)).peelNeverPis
        (ifs.length + 1) = some (.sort elim) := by
    have := peelNeverPis_closeTelescope_sort (ifs.map classBinder) d maj elim (fun b hb => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb; rfl)
    simpa using this
  have hfn : (Expr.mkAppN (.fvar motIdx
      (closeTelescope (ifs.map classBinder) d (.forallE maj (.sort elim) default))) margs).getAppFn =
      .fvar motIdx (closeTelescope (ifs.map classBinder) d (.forallE maj (.sort elim) default)) := by
    rw [Expr.getAppFn_mkAppN]; rfl
  have hnum : (Expr.mkAppN (.fvar motIdx
      (closeTelescope (ifs.map classBinder) d (.forallE maj (.sort elim) default))) margs).numArgs =
      ifs.length + 1 := by
    rw [numArgs_mkAppN, hlen]
    simp [Expr.numArgs]
  cases hmk : Expr.mkAppN (.fvar motIdx
      (closeTelescope (ifs.map classBinder) d (.forallE maj (.sort elim) default))) margs with
  | forallE t b m => exact absurd ⟨t, b, m, hmk⟩ hnotForall
  | sort u =>
    rw [hmk] at hfn; cases hfn
  | bvar _ | fvar _ _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
    unfold typeSortPW
    simp only [← hmk, hfn, hnum, headTypePW, hpeel, residualPW]

private theorem lamPw_mkAppN_fvar (idx : Nat) (ty : Expr .anon) :
    ∀ (args : List (Expr .anon)), (Expr.mkAppN (.fvar idx ty) args).lamPw = none
  | [] => rfl
  | a :: as => by
    have hgo : ∀ (f a' : Expr .anon) (xs : List (Expr .anon)),
        (Expr.mkAppN (.app f a') xs).lamPw = none := by
      intro f a' xs
      induction xs generalizing f a' with
      | nil => rfl
      | cons x xs ih => exact ih (.app f a') x
    exact hgo (.fvar idx ty) a as

/-- Full opened-body typing & sort-datum closure for `classRecsRulesOk_of_genRules`:
for `rest = Expr.mkAppN (.fvar minorIdx minorTy) args` whose telescope application yields the
motive application `Expr.mkAppN (.fvar motIdx motTy) margs` (with `motTy` a `ClassGen.motiveTy`
ending in `.sort elim`), proves BOTH `∃ ty, rulesJ.infer feR.env n rest ty` AND that EVERY
inferred type `ty` satisfies the `classRuleDatumOk` / `typeSortPW (fun _ => none)` disjunction. -/
theorem infer_classGenRule_opened {feR : FEnv .anon} {n minorIdx motIdx d : Nat}
    {minorTy maj : Expr .anon} {args ifs margs : List (Expr .anon)} {elim : Level}
    (hidx : minorIdx < n)
    (hlen : margs.length = ifs.length + 1)
    (hinst : instPisWith args minorTy =
      some (Expr.mkAppN (.fvar motIdx
        (closeTelescope (ifs.map classBinder) d (.forallE maj (.sort elim) default))) margs))
    (hargs : ∀ (k : Nat) (a dom body : Expr .anon) (bm : BinderMeta),
      args[k]? = some a →
      instPisWith (args.take k) minorTy = some (.forallE dom body bm) →
      ∃ aty, Infer feR.env .full n a aty ∧ DefEq feR.env n aty dom) :
    let rest := Expr.mkAppN (.fvar minorIdx minorTy) args
    (∃ ty, rulesJ.infer feR.env n rest ty) ∧
    (∀ ty, rulesJ.infer feR.env n rest ty →
      n = 0 ∨
      match rest.lamPw with
      | some pwI => Level.zeronessOf elim = pwI
      | none =>
        typeSortPW (fun _ => none) ty = some (Level.zeronessOf elim) ∨
        ((∃ tt, rulesJ.infer feR.env n ty tt) ∧
          ∀ tt, rulesJ.infer feR.env n ty tt →
            (∃ v, rulesJ.sort feR.env n tt v) ∧
            ∀ v, rulesJ.sort feR.env n tt v → Level.zeronessOf v = Level.zeronessOf elim)) := by
  intro rest
  set res := Expr.mkAppN (.fvar motIdx
    (closeTelescope (ifs.map classBinder) d (.forallE maj (.sort elim) default))) margs
  have hinf : Infer feR.env .full n rest res :=
    infer_mkAppN_telescope args (.fvar minorIdx minorTy) minorTy res (.fvar hidx) hinst hargs
  refine ⟨⟨res, hinf⟩, fun ty hty => ?_⟩
  right
  rw [lamPw_mkAppN_fvar]
  left
  have htyEq : ty = res :=
    infer_mkAppN_fvar_unique args (.fvar minorIdx minorTy) minorTy res ty
      (fun ty' h => by cases h; rfl) hinst hty
  rw [htyEq]
  exact typeSortPW_motive_app hlen

/-! ## Section 4: Item 1 & Item 4 Closures -/

/-! ### 4a. Primary-recursor target order & list lengths -/

private theorem filter_range_take_drop {α : Type} (P : α → Bool) (k : Nat) (xs : List α)
    (hk : k ≤ xs.length)
    (hlo : ∀ j < k, ∀ x, xs[j]? = some x → P x = true)
    (hhi : ∀ j ≥ k, ∀ x, xs[j]? = some x → P x = false) :
    xs.filter P = xs.take k := by
  have hsplit : xs = xs.take k ++ xs.drop k := (List.take_append_drop k xs).symm
  conv_lhs => rw [hsplit]
  rw [List.filter_append]
  have htake : (xs.take k).filter P = xs.take k := by
    rw [List.filter_eq_self]
    intro x hx
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hx
    have hjLt : j < (xs.take k).length := (List.getElem?_eq_some_iff.mp hj).1
    have hjk : j < k := by rw [List.length_take] at hjLt; omega
    rw [List.getElem?_take_of_lt hjk] at hj
    exact hlo j hjk x hj
  have hdrop : (xs.drop k).filter P = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hx
    rw [List.getElem?_drop] at hj
    simp [hhi (k + j) (by omega) x hj]
  rw [htake, hdrop, List.append_nil]

/-- Primary-recursor target order (`hown`): when the first `p.k` entries of `p.recs` have
`rcS.tgt = j` and every auxiliary entry `j ≥ p.k` has `p.k ≤ rcS.tgt`, filtering `p.recs`
to `rcS.tgt < p.k` and projecting `.tgt` produces `List.range p.k`. -/
theorem recs_primary_target_order (p : BlockShape .anon)
    (hk : p.k ≤ p.recs.length)
    (hlo : ∀ j < p.k, ∀ rcS, p.recs[j]? = some rcS → rcS.tgt = j)
    (hhi : ∀ j ≥ p.k, ∀ rcS, p.recs[j]? = some rcS → p.k ≤ rcS.tgt) :
    (p.recs.filter (fun rcS => decide (rcS.tgt < p.k))).map (·.tgt) = List.range p.k := by
  rw [filter_range_take_drop (fun rcS => decide (rcS.tgt < p.k)) p.k p.recs hk
    (fun j hj rcS hget => by rw [hlo j hj rcS hget]; exact decide_eq_true hj)
    (fun j hj rcS hget => by
      have hge := hhi j hj rcS hget
      exact decide_eq_false (Nat.not_lt.mpr hge))]
  apply List.ext_getElem
  · simp [List.length_take, Nat.min_eq_left hk]
  · intro j h1 h2
    have hjk : j < p.k := by simpa using h2
    have hjRec : j < p.recs.length := Nat.lt_of_lt_of_le hjk hk
    have hget : p.recs[j]? = some p.recs[j] := List.getElem?_eq_getElem hjRec
    simp [List.getElem_take, hlo j hjk p.recs[j] hget]

/-- `classRecTysOk` preserves the recursor list length (`cvGs.length = recs.length`). -/
theorem classRecTysOk_length {ops : CheckerOps .anon (CheckM .anon)} {fe : FEnv .anon}
    {g : ClassGen .anon} {k : Nat} :
    ∀ {recs : List (RecShape .anon)} {cvRs : List (ConstantVal .anon)} {cls : List Nat}
      {cvGs : List (ConstantVal .anon)},
      classRecTysOk ops fe g k recs cvRs cls = .ok cvGs →
      cvGs.length = recs.length ∧ cvGs.length = cvRs.length ∧ cvGs.length = cls.length
  | [], [], [], _, h => by
    unfold classRecTysOk at h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h; exact ⟨rfl, rfl, rfl⟩
  | _ :: _, _ :: _, _ :: _, cvGs, h => by
    unfold classRecTysOk at h
    cases h1 : classRecTyOk ops fe g k _ _ _ with
    | error e => rw [h1] at h; cases h
    | ok cvG =>
      rw [h1] at h
      simp only [bind, Except.bind] at h
      cases h2 : classRecTysOk ops fe g k _ _ _ with
      | error e => rw [h2] at h; cases h
      | ok rest =>
        rw [h2] at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        obtain ⟨hl1, hl2, hl3⟩ := classRecTysOk_length h2
        exact ⟨by simp [hl1], by simp [hl2], by simp [hl3]⟩
  | [], _ :: _, _, _, h | [], [], _ :: _, _, h
  | _ :: _, [], _, _, h | _ :: _, _ :: _, [], _, h => by
    unfold classRecTysOk at h; cases h

/-- `classRecsRulesOk` preserves the recursor list length (`out.length = cvGs.length`). -/
theorem classRecsRulesOk_length {ops : CheckerOps .anon (CheckM .anon)}
    {w : StructWalkers .anon} {feT feR : FEnv .anon} {g : ClassGen .anon}
    {recOf : Nat → Option (Key .anon)} {pw : PropWhen} :
    ∀ {cvGs : List (ConstantVal .anon)} {cls : List Nat}
      {out : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))},
      classRecsRulesOk ops w feT feR g recOf pw cvGs cls = .ok out →
      out.length = cvGs.length ∧ out.length = cls.length
  | [], [], _, h => by
    unfold classRecsRulesOk at h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h; exact ⟨rfl, rfl⟩
  | cvG :: cvs, c :: cs, out, h => by
    unfold classRecsRulesOk at h
    cases h1 : classRulesOk ops w feT feR g recOf cvG pw c (g.ctors.getD c []) with
    | error e => rw [h1] at h; cases h
    | ok rhss =>
      rw [h1] at h
      simp only [bind, Except.bind] at h
      cases h2 : classRecsRulesOk ops w feT feR g recOf pw cvs cs with
      | error e => rw [h2] at h; cases h
      | ok rest =>
        rw [h2] at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        obtain ⟨hl1, hl2⟩ := classRecsRulesOk_length h2
        exact ⟨by simp [hl1], by simp [hl2]⟩
  | [], _ :: _, _, h | _ :: _, [], _, h => by
    unfold classRecsRulesOk at h; cases h

/-- Combines `p.recs.length = es.length`, `classRecTysOk`, and `classRecsRulesOk` to discharge
`es.length = out.length` (`hesOutLen`). -/
theorem es_length_eq_out_length {ops : CheckerOps .anon (CheckM .anon)}
    {w : StructWalkers .anon} {feT feR : FEnv .anon} {g : ClassGen .anon}
    {recOf : Nat → Option (Key .anon)} {pw : PropWhen} {k : Nat}
    {recs : List (RecShape .anon)} {cvRs : List (ConstantVal .anon)} {cls : List Nat}
    {cvGs : List (ConstantVal .anon)} {es : List Eliminator}
    {out : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))}
    (hrecs : recs.length = es.length)
    (htys : classRecTysOk ops feT g k recs cvRs cls = .ok cvGs)
    (hrules : classRecsRulesOk ops w feT feR g recOf pw cvGs cls = .ok out) :
    es.length = out.length := by
  have h1 := (classRecTysOk_length htys).1
  have h2 := (classRecsRulesOk_length hrules).1
  omega

/-! ### 4b. `minors_count_of_classesCtors`, `classFormerTys_exists`, `prefixBinders_exists` -/

private theorem classMinorSlot_unique {rd : ClassRead .anon} {c : Nat} {C : Key .anon}
    {sOut : Nat} {ihsOut : List (Nat × Nat)}
    (h : classMinorSlot (m := CheckM .anon) rd c C = .ok (sOut, ihsOut)) :
    sOut < rd.slots.length ∧ rd.slots[sOut]? = some (.minor c C ihsOut) ∧
    ∀ s' ihs', rd.slots[s']? = some (.minor c C ihs') → s' = sOut := by
  unfold classMinorSlot at h
  dsimp only at h
  split at h
  · rename_i x hhitsEq
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hmem := hhitsEq ▸ (List.mem_cons_self (a := (sOut, ihsOut)) (l := []))
    obtain ⟨s0, hs0Range, hs0Eq⟩ := List.mem_filterMap.mp hmem
    have hs0Lt : s0 < rd.slots.length := List.mem_range.mp hs0Range
    cases hslot : rd.slots[s0]? with
    | none => rw [hslot] at hs0Eq; cases hs0Eq
    | some sl =>
      rw [hslot] at hs0Eq
      cases sl with
      | motive _ => cases hs0Eq
      | minor c' C' ihs0 =>
        dsimp only at hs0Eq
        split at hs0Eq
        · rename_i hcond
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          obtain ⟨rfl, rfl⟩ := hcond
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs0Eq)
          refine ⟨hs0Lt, hslot, fun s' ihs' hs' => ?_⟩
          have hs'Lt : s' < rd.slots.length := (List.getElem?_eq_some_iff.mp hs').1
          have hmem'' : (s', ihs') ∈ [(s0, ihs0)] := by
            rw [← hhitsEq]
            refine List.mem_filterMap.mpr ⟨s', List.mem_range.mpr hs'Lt, ?_⟩
            simp [hs']
          exact (Prod.mk.inj (List.mem_singleton.mp hmem'')).1
        · cases hs0Eq
  · cases h

private theorem classesCtors_classMinorSlot {ops : CheckerOps .anon (CheckM .anon)} {env : Env .anon}
    {p : BlockShape .anon} {formerTys : List (Expr .anon)} {rd : ClassRead .anon}
    {Ms : List (TargetMajor .anon)} :
    ∀ {c0 : Nat} {Ms' : List (TargetMajor .anon)} {ctors : List (List (ClassCtor .anon))},
      classesCtors ops env p formerTys rd Ms c0 Ms' = .ok ctors →
      ∀ (j : Nat) (M : TargetMajor .anon), Ms'[j]? = some M →
        ∀ cA ∈ M.ctors, ∃ s ihs, classMinorSlot (m := CheckM .anon) rd (c0 + j) cA.1.name = .ok (s, ihs)
  | _, [], _, _, _, _, hj => by simp at hj
  | c0, M :: rest, ctors, h, j, M', hj => by
    unfold classesCtors at h
    cases h1 : classCtorsOf ops env p formerTys rd Ms c0 M.ctors with
    | error e => rw [h1] at h; cases h
    | ok xs =>
      rw [h1] at h
      simp only [bind, Except.bind] at h
      cases h2 : classesCtors ops env p formerTys rd Ms (c0 + 1) rest with
      | error e => rw [h2] at h; cases h
      | ok xss =>
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
          subst hj
          rw [Nat.add_zero]
          intro cA hcA
          clear h h2 xss rest
          generalize hcts : M.ctors = cts at h1 hcA
          clear hcts
          induction cts generalizing xs with
          | nil => nomatch hcA
          | cons c1 cs ih =>
            unfold classCtorsOf at h1
            cases hc1 : classCtorOf ops env p formerTys rd Ms c0 c1 with
            | error e => rw [hc1] at h1; cases h1
            | ok x1 =>
              rw [hc1] at h1
              simp only [bind, Except.bind] at h1
              cases hcs : classCtorsOf ops env p formerTys rd Ms c0 cs with
              | error e => rw [hcs] at h1; cases h1
              | ok xs' =>
                rcases List.mem_cons.mp hcA with rfl | hcA'
                · unfold classCtorOf at hc1
                  dsimp only [unwrapOr] at hc1
                  rw [List.head?_filter] at hc1
                  cases he0 : (Ms.getD c0 default).nfs.find? (·.ctor == cA.1.name) with
                  | none =>
                    rw [he0] at hc1
                    simp only [bind, Except.bind] at hc1
                    cases hc1
                  | some e0 =>
                    rw [he0] at hc1
                    simp only [bind, Except.bind, pure, Except.pure] at hc1
                    cases hms : classMinorSlot (m := CheckM .anon) rd c0 cA.1.name with
                    | error e => rw [hms] at hc1; cases hc1
                    | ok sh => rcases sh with ⟨s, ihs⟩; exact ⟨s, ihs, rfl⟩
                · exact ih xs' hcs hcA'
        | succ j' =>
          have ih := classesCtors_classMinorSlot h2 j' M' (by simpa using hj)
          rwa [show c0 + 1 + j' = c0 + (j' + 1) by omega] at ih

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have hx : x ∈ ys := hsub x List.mem_cons_self
    have hsub' : ∀ y ∈ xs, y ∈ ys.erase x := by
      intro y hy
      have hne : y ≠ x := fun heq => hnd.1 (heq ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub y (List.mem_cons_of_mem _ hy))
    have ih := nodup_length_le_of_subset hnd.2 hsub'
    have hlen : (ys.erase x).length + 1 = ys.length := by
      rw [List.length_erase_of_mem hx]
      have hpos : 0 < ys.length := List.length_pos_of_mem hx
      omega
    simp only [List.length_cons]
    omega

/-- Discharges `(rd.slots.filter ClassSlot.isMinor).length = (ctors.map List.length).sum`
directly from `classesCtors = .ok ctors`, minor-slot coverage, and per-class constructor-name
uniqueness (deriving the bijection between minor slots and `(c, C)` pairs from `classMinorSlot`). -/
theorem minors_count_of_classesCtors {ops : CheckerOps .anon (CheckM .anon)} {env : Env .anon}
    {p : BlockShape .anon} {formerTys : List (Expr .anon)} {rd : ClassRead .anon}
    {Ms' : List (TargetMajor .anon)} {ctors : List (List (ClassCtor .anon))}
    (hctors : classesCtors ops env p formerTys rd Ms' 0 Ms' = .ok ctors)
    (hctorNd : ∀ M ∈ Ms', (M.ctors.map (·.1.name)).Nodup)
    (hcov : ∀ (s c : Nat) (C : Key .anon) (ihs : List (Nat × Nat)),
      rd.slots[s]? = some (.minor c C ihs) →
      ∃ M, Ms'[c]? = some M ∧ ∃ cA ∈ M.ctors, cA.1.name = C) :
    (rd.slots.filter ClassSlot.isMinor).length = (ctors.map List.length).sum := by
  apply hminors_of_classesCtors hctors
  -- Build the list of `(c, C)` keys for every class constructor in `Ms'`
  let pairs : List (Nat × Key .anon) :=
    (List.range Ms'.length).flatMap fun c =>
      match Ms'[c]? with
      | some M => M.ctors.map fun cA => (c, cA.1.name)
      | none => []
  have hpairsLen : pairs.length = (Ms'.map (·.ctors.length)).sum := by
    have hgo : ∀ (xs : List (TargetMajor .anon)) (base : Nat),
        ((List.range xs.length).flatMap fun i =>
          match xs[i]? with
          | some M => M.ctors.map fun cA => (base + i, cA.1.name)
          | none => []).length = (xs.map (·.ctors.length)).sum := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons M rest ih =>
        intro base
        rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.length_append]
        simp only [List.getElem?_cons_zero, List.length_map, List.map_cons, List.sum_cons]
        congr 1
        have hmap : ((List.range rest.length).map (· + 1)).flatMap (fun i =>
            match (M :: rest)[i]? with
            | some M' => M'.ctors.map fun cA => (base + i, cA.1.name)
            | none => []) =
            (List.range rest.length).flatMap (fun i =>
              match rest[i]? with
              | some M' => M'.ctors.map fun cA => (base + 1 + i, cA.1.name)
              | none => []) := by
          rw [List.flatMap_map]
          congr 1; funext i
          simp [Nat.add_comm, Nat.add_left_comm]
        rw [hmap]
        exact ih (base + 1)
    simpa [pairs] using hgo Ms' 0
  have hpairsNd : pairs.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun c hc => ?_, ?_⟩
    · have hcLt : c < Ms'.length := List.mem_range.mp hc
      simp only [List.getElem?_eq_getElem hcLt]
      have hnd := hctorNd (Ms'[c]) (List.getElem_mem hcLt)
      have hinj : Function.Injective (fun C : Key .anon => (c, C)) := fun _ _ h => (Prod.mk.inj h).2
      simpa [List.map_map, Function.comp_def] using List.Nodup.map hinj hnd
    · apply List.Pairwise.imp_of_mem _ List.nodup_range
      intro c₁ c₂ hc₁ hc₂ hne x hx₁ hx₂
      have h1 : c₁ < Ms'.length := List.mem_range.mp hc₁
      have h2 : c₂ < Ms'.length := List.mem_range.mp hc₂
      simp only [List.getElem?_eq_getElem h1, List.mem_map] at hx₁
      simp only [List.getElem?_eq_getElem h2, List.mem_map] at hx₂
      obtain ⟨_, _, rfl⟩ := hx₁
      obtain ⟨_, _, heq⟩ := hx₂
      exact hne (Prod.mk.inj heq).1.symm
  -- Build the list of `(c, C)` keys for every minor slot in `rd.slots`
  let minorKeys : List (Nat × Key .anon) :=
    rd.slots.filterMap fun
      | .minor c C _ => some (c, C)
      | .motive _ => none
  have hmkLen : minorKeys.length = (rd.slots.filter ClassSlot.isMinor).length := by
    have hgo : ∀ (xs : List (ClassSlot .anon)),
        (xs.filterMap fun | .minor c C _ => some (c, C) | .motive _ => none).length =
        (xs.filter ClassSlot.isMinor).length := by
      intro xs
      induction xs with
      | nil => rfl
      | cons sl rest ih =>
        cases sl <;> simp [List.filter_cons, ClassSlot.isMinor, ih]
    exact hgo rd.slots
  have hsub1 : ∀ x ∈ pairs, x ∈ minorKeys := by
    intro ⟨c, C⟩ hx
    obtain ⟨c', hc'Range, hc'Mem⟩ := List.mem_flatMap.mp hx
    have hc'Lt : c' < Ms'.length := List.mem_range.mp hc'Range
    simp only [List.getElem?_eq_getElem hc'Lt, List.mem_map] at hc'Mem
    obtain ⟨cA, hcA, heq⟩ := hc'Mem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨s, ihs, hslot⟩ := classesCtors_classMinorSlot hctors c' (Ms'[c'])
      (List.getElem?_eq_getElem hc'Lt) cA hcA
    rw [Nat.zero_add] at hslot
    obtain ⟨_, hsAt, _⟩ := classMinorSlot_unique hslot
    exact List.mem_filterMap.mpr ⟨.minor c' cA.1.name ihs, List.mem_of_getElem? hsAt, rfl⟩
  have hsub2 : ∀ x ∈ minorKeys, x ∈ pairs := by
    intro ⟨c, C⟩ hx
    obtain ⟨sl, hslMem, hslEq⟩ := List.mem_filterMap.mp hx
    cases sl with
    | motive _ => cases hslEq
    | minor c' C' ihs =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hslEq)
      obtain ⟨s, hsAt⟩ := List.getElem?_of_mem hslMem
      obtain ⟨M, hM, cA, hcA, rfl⟩ := hcov s c' C' ihs hsAt
      have hcLt : c' < Ms'.length := (List.getElem?_eq_some_iff.mp hM).1
      refine List.mem_flatMap.mpr ⟨c', List.mem_range.mpr hcLt, ?_⟩
      rw [hM]
      exact List.mem_map.mpr ⟨cA, hcA, rfl⟩
  have hmkNd : minorKeys.Nodup := by
    have hidx : minorKeys = (List.range rd.slots.length).filterMap fun s =>
        match (rd.slots[s]? : Option (ClassSlot .anon)) with
        | some (.minor c C _) => some (c, C)
        | _ => none := by
      have hgo : ∀ (xs : List (ClassSlot .anon)),
          (xs.filterMap fun | .minor c C _ => some (c, C) | .motive _ => none) =
          (List.range xs.length).filterMap fun s =>
            match (xs[s]? : Option (ClassSlot .anon)) with
            | some (.minor c C _) => some (c, C)
            | _ => none := by
        intro xs
        induction xs with
        | nil => rfl
        | cons sl rest ih =>
          rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_cons]
          simp only [List.getElem?_cons_zero]
          have htail : ((List.range rest.length).map (· + 1)).filterMap (fun s =>
              match ((sl :: rest)[s]? : Option (ClassSlot .anon)) with
              | some (.minor c C _) => some (c, C)
              | _ => none) =
              (List.range rest.length).filterMap (fun s =>
                match (rest[s]? : Option (ClassSlot .anon)) with
                | some (.minor c C _) => some (c, C)
                | _ => none) := by
            rw [List.filterMap_map]
            rfl
          cases sl with
          | motive _ => exact ih.trans htail.symm
          | minor c C _ =>
            change (c, C) :: _ = (c, C) :: _
            exact congrArg ((c, C) :: ·) (ih.trans htail.symm)
      exact hgo rd.slots
    rw [hidx]
    have hpw : (List.range rd.slots.length).Pairwise (fun s₁ s₂ => s₁ ≠ s₂) := List.nodup_range
    have hgo : ∀ (is : List Nat), is.Pairwise (· ≠ ·) →
        (∀ s ∈ is, s < rd.slots.length) →
        (is.filterMap fun s => match (rd.slots[s]? : Option (ClassSlot .anon)) with
          | some (.minor c C _) => some (c, C)
          | _ => none).Nodup := by
      intro is hndI hltI
      induction is with
      | nil => exact List.nodup_nil
      | cons s rest ih =>
        rw [List.pairwise_cons] at hndI
        rw [List.filterMap_cons]
        have ih' := ih hndI.2 (fun s' hs' => hltI s' (List.mem_cons_of_mem _ hs'))
        cases hs : rd.slots[s]? with
        | none => exact ih'
        | some sl =>
          cases sl with
          | motive _ => exact ih'
          | minor c C ihs =>
            dsimp only
            rw [List.nodup_cons]
            refine ⟨?_, ih'⟩
            intro hmem
            obtain ⟨s', hs'Mem, hs'Eq⟩ := List.mem_filterMap.mp hmem
            cases hs' : rd.slots[s']? with
            | none => rw [hs'] at hs'Eq; cases hs'Eq
            | some sl' =>
              rw [hs'] at hs'Eq
              cases sl' with
              | motive _ => cases hs'Eq
              | minor c' C' ihs' =>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs'Eq)
                obtain ⟨M, hM, cA, hcA, rfl⟩ := hcov s c' C' ihs hs
                obtain ⟨s0, ihs0, hms0⟩ := classesCtors_classMinorSlot hctors c' M hM cA hcA
                rw [Nat.zero_add] at hms0
                obtain ⟨_, _, huniq⟩ := classMinorSlot_unique hms0
                have h1 := huniq s ihs hs
                have h2 := huniq s' ihs' hs'
                exact hndI.1 s' hs'Mem (h1.trans h2.symm)
    exact hgo (List.range rd.slots.length) hpw (fun s hs => List.mem_range.mp hs)
  have hle1 : pairs.length ≤ minorKeys.length :=
    nodup_length_le_of_subset hpairsNd hsub1
  have hle2 : minorKeys.length ≤ pairs.length :=
    nodup_length_le_of_subset hmkNd hsub2
  omega

/-- Constructive `classFormerTys` closure: builds `formerTysC` and proves
`Ms'.mapM (classFormerTy (mkFEnv env) cvTas) = .ok formerTysC` whenever every outside class
`M ∈ Ms'` (`M.member = none`) resolves to an inductive in `env`. -/
theorem classFormerTys_exists {env : Env .anon} {cvTas : List (ConstantVal .anon)}
    {Ms' : List (TargetMajor .anon)}
    (hout : ∀ M ∈ Ms', M.member = none → ∃ cv caps, env.find? M.ind = some (.indInfo cv caps)) :
    ∃ formerTysC : List (Expr .anon),
      Ms'.mapM (classFormerTy (m := CheckM .anon) (mkFEnv env) cvTas) = .ok formerTysC ∧
      formerTysC.length = Ms'.length := by
  induction Ms' with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons M rest ih =>
    obtain ⟨tys, hrest, hlen⟩ := ih (fun M' hM' => hout M' (List.mem_cons_of_mem _ hM'))
    cases hmem : M.member with
    | some t =>
      refine ⟨(cvTas.getD t default).type :: tys, ?_, by simp [hlen]⟩
      simp only [List.mapM_cons, classFormerTy, hmem, hrest, bind, Except.bind, pure, Except.pure]
    | none =>
      obtain ⟨cv, caps, hfind⟩ := hout M List.mem_cons_self hmem
      refine ⟨cv.type.instantiateLevelParams cv.levelParams M.lvls :: tys, ?_, by simp [hlen]⟩
      simp only [List.mapM_cons, classFormerTy, hmem, mkFEnv_find?, hfind, hrest,
        bind, Except.bind, pure, Except.pure]

private theorem mapM_option_exists {α β : Type} (f : α → Option β) :
    ∀ (xs : List α), (∀ x ∈ xs, ∃ y, f x = some y) →
      ∃ ys : List β, xs.mapM f = some ys ∧ ys.length = xs.length
  | [], _ => ⟨[], rfl, rfl⟩
  | x :: xs, hall => by
    obtain ⟨y, hy⟩ := hall x List.mem_cons_self
    obtain ⟨ys, hys, hlen⟩ := mapM_option_exists f xs (fun a ha => hall a (List.mem_cons_of_mem _ ha))
    refine ⟨y :: ys, ?_, by simp [hlen]⟩
    simp only [List.mapM_cons, hy, hys, bind, Option.bind, pure]

/-- Constructive `prefixBinders` closure: builds `pre` and proves `g.prefixBinders = some pre`
with `pre.length = g.nP + g.slots.length` whenever every motive slot has `g.motiveTy` defined
and every minor slot finds its constructor in `g.ctors` with `g.minorTy` defined. -/
theorem prefixBinders_exists {g : ClassGen .anon}
    (hparams : g.params.length = g.nP)
    (hmot : ∀ s : Nat, s < g.slots.length →
      (match g.slots.getD s default with | .motive _ => True | _ => False) →
      let c := ((List.range s).filter fun s' =>
        match g.slots.getD s' default with | .motive _ => true | _ => false).length
      (g.motiveTy c (g.nP + s)).isSome = true)
    (hmin : ∀ (s c : Nat) (C : Key .anon) (ihs : List (Nat × Nat)),
      s < g.slots.length → g.slots.getD s default = .minor c C ihs →
      ∃ x, (g.ctors.getD c []).find? (·.cv.name == C) = some x ∧
        (g.minorTy c x (g.nP + s)).isSome = true) :
    ∃ pre : List (Expr .anon × BinderMeta),
      g.prefixBinders = some pre ∧ pre.length = g.nP + g.slots.length := by
  have hlift : ∀ (f : Nat → Option (Expr .anon × BinderMeta)),
      (∀ s ∈ List.range g.slots.length, ∃ b, f s = some b) →
      ∃ pre : List (Expr .anon × BinderMeta),
        (do let slotBs ← (List.range g.slots.length).mapM f
            pure (g.params.map g.binder ++ slotBs)) = some pre ∧
        pre.length = g.nP + g.slots.length := by
    intro f hf
    obtain ⟨slotBs, hslotBs, hslotLen⟩ := mapM_option_exists f (List.range g.slots.length) hf
    refine ⟨g.params.map g.binder ++ slotBs, ?_, ?_⟩
    · simp only [hslotBs, bind, Option.bind, pure]
    · simp [hparams, hslotLen]
  unfold ClassGen.prefixBinders
  apply hlift
  intro s hs
  have hsLt : s < g.slots.length := List.mem_range.mp hs
  dsimp only
  cases hsl : g.slots.getD s default with
  | motive t =>
    have hsome := hmot s hsLt (by rw [hsl]; trivial)
    dsimp only at hsome ⊢
    cases hmty : g.motiveTy _ (g.nP + s) with
    | none =>
      have habs : ∀ c₁ c₂, c₁ = c₂ →
          (g.motiveTy c₁ (g.nP + s)).isSome = true → g.motiveTy c₂ (g.nP + s) = none → False := by
        rintro c₁ _ rfl h1 h2; rw [h2] at h1; cases h1
      exact (habs _ _ (congrArg List.length
        (List.filter_congr fun s' _ => by cases g.slots.getD s' default <;> rfl)) hsome hmty).elim
    | some mty => exact ⟨(mty, g.bm), by simp [bind, Option.bind, pure]⟩
  | minor c C ihs =>
    obtain ⟨x, hxFind, hmsome⟩ := hmin s c C ihs hsLt hsl
    cases hmty : g.minorTy c x (g.nP + s) with
    | none => rw [hmty] at hmsome; cases hmsome
    | some mty =>
      refine ⟨(mty, g.bm), ?_⟩
      dsimp only
      rw [hxFind]
      simp only [bind, Option.bind, pure, hmty]

/-! ### 4c. `ScopedMajorFacts` closures (member `delta = 0/1` level substitution & aux `pins.length`) -/

/-- Member major level-parameter substitution for both `delta = 0` and `delta = 1`:
substituting `List.range lps.length ↦ lps.map Level.param` into the shifted parameter levels
`(List.range nl).map (fun i => Level.param (delta + i))` recovers `(List.range nl).map Level.param`
when `lps = Ix.Kernel.Reader.recLps (delta == 1) (List.range nl)`. -/
theorem scopedMajor_member_levels_delta {nl delta : Nat} (hdelta : delta ≤ 1) :
    let lps := Ix.Kernel.Reader.recLps (delta == 1) (List.range nl)
    let expLvls := (List.range nl).map (fun i => Level.param (delta + i))
    (List.range nl).map Level.param =
      expLvls.map (Level.subst (List.range lps.length) (lps.map Level.param)) := by
  intro lps expLvls
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  have hiLt : i < nl := List.mem_range.mp hi
  have hnd : (List.range lps.length).Nodup := List.nodup_range
  have hlen : (List.range lps.length).length = (lps.map Level.param).length := by simp
  have hcases : delta = 0 ∨ delta = 1 := by omega
  rcases hcases with rfl | rfl
  · have hlps : lps = List.range nl := by simp [lps, Ix.Kernel.Reader.recLps]
    have hlt : 0 + i < lps.length := by simp [hlps, hiLt]
    have hget : (List.range lps.length)[0 + i]? = some (0 + i) := List.getElem?_range hlt
    have hs := level_subst_nodup_getElem? (List.range lps.length) (lps.map Level.param)
      (0 + i) (0 + i) hnd hlen hget
    simp only [Function.comp_apply]
    rw [hs]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, hlps, Nat.zero_add,
      List.getElem?_range hiLt, Option.map_some, Option.getD_some]
  · have hlps : lps = nl :: List.range nl := by simp [lps, Ix.Kernel.Reader.recLps]
    have hlt : 1 + i < lps.length := by
      have hlenLps : lps.length = nl + 1 := by simp [hlps]
      rw [hlenLps, Nat.add_comm]
      exact Nat.succ_lt_succ hiLt
    have hget : (List.range lps.length)[1 + i]? = some (1 + i) := List.getElem?_range hlt
    have hs := level_subst_nodup_getElem? (List.range lps.length) (lps.map Level.param)
      (1 + i) (1 + i) hnd hlen hget
    have h1i : 1 + i = i + 1 := Nat.add_comm 1 i
    simp only [Function.comp_apply]
    rw [hs]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, hlps, h1i,
      List.getElem?_cons_succ, List.getElem?_range hiLt, Option.map_some, Option.getD_some]

/-- Auxiliary major pin-count closure: if `Ix.Kernel.Tier.nestedPins tyA mI rP cnP = some (lvls, pins)`
and the major premise domain at depth `mI` has `nPc + (mI - rP)` spine arguments, then
`pins.length = nPc`. -/
theorem scopedMajor_aux_pins_length {tyA : Expr .anon} {mI rP cnP nPc : Nat}
    {lvls : List Level} {pins : List (Expr .anon)}
    (hnp : Ix.Kernel.Tier.nestedPins tyA mI rP cnP = some (lvls, pins))
    (hargs : ∀ bs dom body bm, tyA.stripPis mI = some (bs, .forallE dom body bm) →
      dom.getAppArgs.length = nPc + (mI - rP)) :
    pins.length = nPc := by
  unfold Ix.Kernel.Tier.nestedPins at hnp
  split at hnp
  · cases hsp : tyA.stripPis mI with
    | none => rw [hsp] at hnp; cases hnp
    | some q =>
      rw [hsp] at hnp
      rcases q with ⟨bs, rem⟩
      cases rem with
      | forallE dom body bm =>
        dsimp only at hnp
        cases hfn : dom.getAppFn with
        | const _ lvls' =>
          rw [hfn] at hnp
          dsimp only at hnp
          split at hnp
          · rename_i hcond
            simp only [Option.some.injEq, Prod.mk.injEq] at hnp
            obtain ⟨rfl, rfl⟩ := hnp
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            have hdomLen := hargs bs dom body bm hsp
            have hcnP : cnP = nPc := by omega
            simp only [List.length_map, List.length_take]
            omega
          · cases hnp
        | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _
        | letE _ _ _ _ | lit _ | proj _ _ _ => rw [hfn] at hnp; cases hnp
      | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _
      | letE _ _ _ _ | lit _ | proj _ _ _ => cases hnp
  · cases hnp

/-- Auxiliary major pin-count corollary directly from `auxMajorRead p j nPc lps tyA = some _`:
because `auxMajorRead` checks `dom.getAppArgs.length = nPc + (mI - rP)` via `nestedRuleSyn`,
any `nestedPins tyA (p.majorIdxAt j) (p.rulePrefixAt j) cnP = some (lvls, pins)` has
`pins.length = nPc`. -/
theorem scopedMajor_aux_pins_length_of_auxMajorRead {p : BlockShape .anon} {j nPc cnP : Nat}
    {lps : List LevelParam} {tyA : Expr .anon}
    {lvls : List Level} {pins : List (Expr .anon)}
    {res : List Level × List (Expr .anon)}
    (haux : auxMajorRead p j nPc lps tyA = some res)
    (hnp : Ix.Kernel.Tier.nestedPins tyA (p.majorIdxAt j) (p.rulePrefixAt j) cnP = some (lvls, pins)) :
    pins.length = nPc := by
  refine scopedMajor_aux_pins_length hnp (fun bs dom body bm hsp => ?_)
  unfold auxMajorRead Expr.nestedRuleSyn at haux
  split at haux
  · rw [hsp] at haux
    dsimp only at haux
    cases hfn : dom.getAppFn with
    | const _ lvls' =>
      rw [hfn] at haux
      dsimp only at haux
      split at haux
      · rename_i hcond
        simp only [beq_iff_eq] at hcond
        exact hcond.1
      · cases haux
    | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _
    | letE _ _ _ _ | lit _ | proj _ _ _ => rw [hfn] at haux; cases haux
  · cases haux

/-! ### 4d. `recRuleKOf env_ctors.find? c.1.name = false` (`hnoK`) -/

/-- `(blockCapsAt p₁ mi isRec).ruleK = false` whenever `p₁.k ≠ 1`, `p₁.isProp = false`, or member
`mi` does not have a single 0-field constructor. -/
theorem blockCapsAt_ruleK_false_of_not_unit_prop' (p₁ : BlockShape .anon) (mi : Nat) (isRec : Bool)
    (h : p₁.k ≠ 1 ∨ p₁.isProp = false ∨
      ∀ c, (p₁.members.getD mi default).ctors = [c] → c.2 ≠ 0) :
    (blockCapsAt p₁ mi isRec).ruleK = false := by
  unfold blockCapsAt
  cases hct : (p₁.members.getD mi default).ctors with
  | nil => rfl
  | cons c cs =>
    cases cs with
    | nil =>
      dsimp only
      rcases h with hk | hprop | hnf
      · simp [beq_false_of_ne hk]
      · simp [hprop]
      · simp [beq_false_of_ne (hnf c hct)]
    | cons _ _ => rfl

/-- Looking up `cvTa.name` in `consBlockInds p₁ isRec cvTas i env` returns
`.indInfo cvTa (blockCapsAt p₁ (i + mi) isRec)` when `cvTas.map (·.name)` is `Nodup`. -/
theorem consBlockInds_find?_at' {p₁ : BlockShape .anon} {isRec : Bool} :
    ∀ {cvTas : List (ConstantVal .anon)} {i : Nat} {env : Env .anon}
      {mi : Nat} {cvTa : ConstantVal .anon},
      (cvTas.map (·.name)).Nodup →
      cvTas[mi]? = some cvTa →
      (consBlockInds p₁ isRec cvTas i env).find? cvTa.name =
        some (.indInfo cvTa (blockCapsAt p₁ (i + mi) isRec))
  | [], _, _, _, _, _, h => by simp at h
  | x :: rest, i, env, 0, cvTa, hnd, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst cvTa
    rw [List.map_cons, List.nodup_cons] at hnd
    have hpres : ∀ (xs : List (ConstantVal .anon)) (j : Nat) (e : Env .anon),
        x.name ∉ xs.map (·.name) →
        (consBlockInds p₁ isRec xs j e).find? x.name = e.find? x.name := by
      intro xs
      induction xs with
      | nil => intro _ _ _; rfl
      | cons y ys ih =>
        intro j e hnm
        simp only [List.map_cons, List.mem_cons, not_or] at hnm
        unfold consBlockInds
        rw [ih (j + 1) _ hnm.2, Env.find?_cons]
        simp [ConstantInfo.name, ConstantInfo.toConstantVal, Ne.symm hnm.1]
    unfold consBlockInds
    rw [hpres rest (i + 1) _ hnd.1, Env.find?_cons, Nat.add_zero]
    simp [ConstantInfo.name, ConstantInfo.toConstantVal]
  | x :: rest, i, env, mi + 1, cvTa, hnd, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    unfold consBlockInds
    have ih := consBlockInds_find?_at' (p₁ := p₁) (isRec := isRec)
      (cvTas := rest) (i := i + 1) (env := ⟨.indInfo x (blockCapsAt p₁ i isRec) :: env.consts⟩)
      (mi := mi) (cvTa := cvTa) hnd.2 (by simpa using h)
    rwa [show i + 1 + mi = i + (mi + 1) by omega] at ih

/-- `consBlockCtors` preserves `find? k` whenever `k` is not the name of any constructor in `ctorsAs`. -/
theorem consBlockCtors_find?_of_not_mem' {nP : Nat} :
    ∀ {ctorsAs : List (List (ConstantVal .anon × Nat))} {env : Env .anon} {k : Key .anon},
      (∀ cs ∈ ctorsAs, ∀ c ∈ cs, c.1.name ≠ k) →
      (consBlockCtors nP ctorsAs env).find? k = env.find? k
  | [], _, _, _ => rfl
  | cs :: css, env, k, hne => by
    have hsum : ∀ (xs : List (ConstantVal .anon × Nat)) (e : Env .anon),
        (∀ c ∈ xs, c.1.name ≠ k) → (consSumCtors nP xs e).find? k = e.find? k := by
      intro xs
      induction xs with
      | nil => intro _ _; rfl
      | cons c rest ih =>
        intro e hxs
        unfold consSumCtors
        rw [ih _ (fun x hx => hxs x (List.mem_cons_of_mem _ hx)), Env.find?_cons]
        simp [ConstantInfo.name, ConstantInfo.toConstantVal, hxs c List.mem_cons_self]
    unfold consBlockCtors
    rw [consBlockCtors_find?_of_not_mem' (fun xs hxs => hne xs (List.mem_cons_of_mem _ hxs)),
      hsum cs env (hne cs List.mem_cons_self)]

/-- Looking up constructor `c.1.name` in `consBlockCtors nP ctorsAs env` returns
`.ctorInfo c.1 nP c.2` when all constructor names across `ctorsAs` are `Nodup`. -/
theorem consBlockCtors_find?_ctor' {nP : Nat} :
    ∀ {ctorsAs : List (List (ConstantVal .anon × Nat))} {env : Env .anon}
      {cs : List (ConstantVal .anon × Nat)} {c : ConstantVal .anon × Nat},
      ((ctorsAs.flatten).map (·.1.name)).Nodup →
      cs ∈ ctorsAs → c ∈ cs →
      (consBlockCtors nP ctorsAs env).find? c.1.name = some (.ctorInfo c.1 nP c.2)
  | [], _, _, _, _, hcs, _ => nomatch hcs
  | xs :: xss, env, cs, c, hnd, hcs, hc => by
    rw [List.flatten_cons, List.map_append, List.nodup_append] at hnd
    have hsumFind : ∀ (ys : List (ConstantVal .anon × Nat)) (e : Env .anon)
        (y : ConstantVal .anon × Nat),
        (ys.map (·.1.name)).Nodup → y ∈ ys →
        (consSumCtors nP ys e).find? y.1.name = some (.ctorInfo y.1 nP y.2) := by
      intro ys
      induction ys with
      | nil => intro _ _ _ hy; nomatch hy
      | cons z zs ih =>
        intro e y hndY hy
        rw [List.map_cons, List.nodup_cons] at hndY
        rcases List.mem_cons.mp hy with rfl | hy'
        · unfold consSumCtors
          have hpres : ∀ (ws : List (ConstantVal .anon × Nat)) (e' : Env .anon),
              y.1.name ∉ ws.map (·.1.name) →
              (consSumCtors nP ws e').find? y.1.name = e'.find? y.1.name := by
            intro ws
            induction ws with
            | nil => intro _ _; rfl
            | cons w ws ihw =>
              intro e' hnm
              simp only [List.map_cons, List.mem_cons, not_or] at hnm
              unfold consSumCtors
              rw [ihw _ hnm.2, Env.find?_cons]
              simp [ConstantInfo.name, ConstantInfo.toConstantVal, Ne.symm hnm.1]
          rw [hpres zs _ hndY.1, Env.find?_cons]
          simp [ConstantInfo.name, ConstantInfo.toConstantVal]
        · unfold consSumCtors
          exact ih _ y hndY.2 hy'
    unfold consBlockCtors
    rcases List.mem_cons.mp hcs with rfl | hmem
    · rw [consBlockCtors_find?_of_not_mem' (fun ys hys y hy => by
        intro heq
        exact hnd.2.2 c.1.name (List.mem_map_of_mem hc) y.1.name
          (List.mem_map_of_mem (List.mem_flatten.mpr ⟨ys, hys, hy⟩)) heq.symm)]
      exact hsumFind cs env c hnd.1 hc
    · exact consBlockCtors_find?_ctor' hnd.2.1 hmem hc

/-- `recRuleKOf find? ctor = false` whenever either `ctor` has `cnF ≠ 0` or its target
inductive has `caps.ruleK = false`. -/
theorem recRuleKOf_false_of_ctor_target' {find? : Key .anon → Option (ConstantInfo .anon)}
    {ctor : Key .anon}
    (h : ∀ cvj nP cnF T us cv caps,
      find? ctor = some (.ctorInfo cvj nP cnF) →
      cvj.type.piResult.getAppFn = .const T us →
      find? T = some (.indInfo cv caps) →
      caps.ruleK = false ∨ cnF ≠ 0) :
    recRuleKOf find? ctor = false := by
  unfold recRuleKOf
  cases hfc : find? ctor with
  | none => rfl
  | some ci =>
    cases ci with
    | ctorInfo cvj nP cnF =>
      dsimp only
      cases hfn : cvj.type.piResult.getAppFn with
      | const T us =>
        dsimp only
        cases hft : find? T with
        | none => rfl
        | some ciT =>
          cases ciT with
          | indInfo cv caps =>
            dsimp only
            rcases h cvj nP cnF T us cv caps hfc hfn hft with hrk | hnf
            · simp [hrk]
            · simp [beq_false_of_ne hnf]
          | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _
          | recInfo _ _ _ _ | projInfo _ => rfl
      | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _
      | letE _ _ _ _ | lit _ | proj _ _ _ => rfl
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _
    | recInfo _ _ _ _ | projInfo _ => rfl

/-- Full discharge of `hnoK`: `recRuleKOf env_ctors.find? c.1.name = false` for every constructor
`c ∈ ctorsAs[mi]` of a member inductive `cvTas[mi]` in `env_ctors = consBlockCtors nP ctorsAs
(consBlockInds p₁ isRec cvTas 0 env)`, whenever `p₁.k ≠ 1`, `p₁.isProp = false`, or `c.2 ≠ 0`
(or member `mi` has `≠ 1` constructor). -/
theorem recRuleKOf_member_ctors_false {p₁ : BlockShape .anon} {isRec : Bool} {nP : Nat}
    {env : Env .anon} {cvTas : List (ConstantVal .anon)}
    {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {mi : Nat} {cvTa : ConstantVal .anon} {cs : List (ConstantVal .anon × Nat)}
    {c : ConstantVal .anon × Nat}
    (hndInd : (cvTas.map (·.name)).Nodup)
    (hndCtor : ((ctorsAs.flatten).map (·.1.name)).Nodup)
    (hdisj : ∀ xs ∈ ctorsAs, ∀ x ∈ xs, x.1.name ≠ cvTa.name)
    (hcvAt : cvTas[mi]? = some cvTa)
    (hcsMem : cs ∈ ctorsAs) (hcMem : c ∈ cs)
    (htgt : ∃ us, c.1.type.piResult.getAppFn = .const cvTa.name us)
    (hnotK : p₁.k ≠ 1 ∨ p₁.isProp = false ∨ c.2 ≠ 0 ∨
      ∀ c0, (p₁.members.getD mi default).ctors = [c0] → c0.2 ≠ 0) :
    recRuleKOf (consBlockCtors nP ctorsAs (consBlockInds p₁ isRec cvTas 0 env)).find? c.1.name = false := by
  let env₁ := consBlockInds p₁ isRec cvTas 0 env
  let env_ctors := consBlockCtors nP ctorsAs env₁
  apply recRuleKOf_false_of_ctor_target'
  intro cvj nP' cnF T us cv caps hfc hfn hft
  have hfc' : env_ctors.find? c.1.name = some (.ctorInfo c.1 nP c.2) :=
    consBlockCtors_find?_ctor' hndCtor hcsMem hcMem
  have hciEq := Option.some.inj (hfc.symm.trans hfc')
  obtain ⟨rfl, rfl, rfl⟩ := ConstantInfo.ctorInfo.inj hciEq
  obtain ⟨us', hfn'⟩ := htgt
  have hconstEq := hfn.symm.trans hfn'
  obtain ⟨rfl, rfl⟩ := Expr.const.inj hconstEq
  have hft' : env_ctors.find? cvTa.name = some (.indInfo cvTa (blockCapsAt p₁ mi isRec)) := by
    rw [consBlockCtors_find?_of_not_mem' hdisj]
    simpa only [Nat.zero_add] using
      consBlockInds_find?_at' (p₁ := p₁) (isRec := isRec) (i := 0) (env := env) hndInd hcvAt
  have hindEq := Option.some.inj (hft.symm.trans hft')
  obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj hindEq
  rcases hnotK with hk | hprop | hnf | hmemNf
  · exact Or.inl (blockCapsAt_ruleK_false_of_not_unit_prop' p₁ mi isRec (Or.inl hk))
  · exact Or.inl (blockCapsAt_ruleK_false_of_not_unit_prop' p₁ mi isRec (Or.inr (Or.inl hprop)))
  · exact Or.inr hnf
  · exact Or.inl (blockCapsAt_ruleK_false_of_not_unit_prop' p₁ mi isRec (Or.inr (Or.inr hmemNf)))

/-! ### 4e. Per-slot `StoredRecAccepted` + `ZetaBindersFuel` / `WrapBindersFuel` closure -/

/-- `storedRecShape p rd j M = some sh` whenever every constructor `(cv, nF) ∈ M.ctors` has a
matching `.minor (rd.recCls.getD j 0) cv.name _` slot in `rd.slots`. -/
theorem storedRecShape_of_slots (p : BlockShape .anon) (rd : ClassRead .anon)
    (j : Nat) (M : TargetMajor .anon)
    (hslots : ∀ ct ∈ M.ctors,
      ∃ s < rd.slots.length, ∃ ihs,
        rd.slots[s]? = some (.minor (rd.recCls.getD j 0) ct.1.name ihs)) :
    ∃ sh : LeanRecShape, storedRecShape p rd j M = some sh ∧
      sh.nP = p.nP ∧
      sh.slots = rd.slots.map (fun | .motive _ => none | .minor _ _ ihs => some ihs.length) ∧
      sh.rules.length = M.ctors.length := by
  have hlift : ∀ (slotsMap slotsMap' : List (Option Nat))
      (f : (ConstantVal .anon × Nat) → Option (Nat × Nat)),
      slotsMap = slotsMap' →
      (∀ ct ∈ M.ctors, ∃ r, f ct = some r) →
      ∃ sh : LeanRecShape,
        (do let rules ← M.ctors.mapM f
            pure ({ nP := p.nP, slots := slotsMap, rules := rules } : LeanRecShape)) = some sh ∧
        sh.nP = p.nP ∧ sh.slots = slotsMap' ∧ sh.rules.length = M.ctors.length := by
    intro slotsMap slotsMap' f hsm hf
    obtain ⟨rs, hrs, hrsLen⟩ := mapM_option_exists f M.ctors hf
    exact ⟨{ nP := p.nP, slots := slotsMap, rules := rs },
      by simp only [hrs, bind, Option.bind, pure], rfl, hsm, hrsLen⟩
  unfold storedRecShape
  dsimp only
  apply hlift
  · apply List.map_congr_left
    intro sl _; cases sl <;> rfl
  · intro ct hct
    rcases ct with ⟨cv, nF⟩
    obtain ⟨s0, hs0Lt, ihs0, hs0At⟩ := hslots (cv, nF) hct
    have hfindSome : ((List.range rd.slots.length).find? fun s =>
        match (rd.slots[s]? : Option (ClassSlot .anon)) with
        | some (.minor c' C _) => c' == rd.recCls.getD j 0 && C == cv.name
        | _ => false).isSome = true := by
      rw [List.find?_isSome]
      exact ⟨s0, List.mem_range.mpr hs0Lt, by simp [hs0At]⟩
    cases hfind : (List.range rd.slots.length).find? _ with
    | none =>
      have hfindEq : (List.range rd.slots.length).find? (fun s =>
          match (rd.slots[s]? : Option (ClassSlot .anon)) with
          | some (.minor c' C _) => c' == rd.recCls.getD j 0 && C == cv.name
          | _ => false) = none := by
        rw [← hfind]
        congr 1; funext s; cases rd.slots[s]? with | none => rfl | some sl => cases sl <;> rfl
      rw [hfindEq] at hfindSome; cases hfindSome
    | some s =>
      refine ⟨(s, nF), ?_⟩
      simp only [bind, Option.bind, pure]

/-- Per-slot `hstoredSlots` closure for the `form ≠ 2` (`kexpr_struct_eq = 1`, `ZetaBindersFuel`,
`x = g`) arm. -/
theorem storedRecSlot_closure_zeta
    {find? : Key .anon → Option (ConstantInfo .anon)}
    {p : BlockShape .anon} {rd : ClassRead .anon} {j : Nat}
    {e : Eliminator} {g : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)}
    {sh : LeanRecShape} {l : Bool}
    (hkey : e.key = g.1.name)
    (hparams : e.params = g.1.levelParams)
    (hrulesLen : e.rules.length = g.2.1.ctors.length)
    (hrulesMeta : ∀ (k : Nat) (r : RecRule .anon) (ct : ConstantVal .anon × Nat),
      e.rules[k]? = some r → g.2.1.ctors[k]? = some ct → r.ctor = ct.1.name ∧ r.nfields = ct.2)
    (hsh : storedRecShape p rd j g.2.1 = some sh)
    (hlen1 : sh.rules.length = g.2.2.length)
    (hlen2 : sh.rules.length = (e.rules.map (·.rhs)).length)
    (hty_lf : letFree g.1.type = true)
    (hty_fv : g.1.type.hasFvar = false)
    (hty_lps : g.1.type.allLevelParamsDefined g.1.levelParams = true)
    (hty_zm : ZetaAtFuel.ZetaBindersFuel l (leanFuel g.1.type)
      ({ sh with lets := l }.typePos g.1.type) .plain g.1.type e.type)
    (hrules : ∀ (k : Nat) (r : Nat × Nat) (gr dr : Expr .anon),
      sh.rules[k]? = some r → g.2.2[k]? = some gr → (e.rules.map (·.rhs))[k]? = some dr →
      ∃ nIh, sh.slots[r.1]? = some (some nIh) ∧
        letFree gr = true ∧
        gr.hasFvar = false ∧
        gr.allLevelParamsDefined g.1.levelParams = true ∧
        ZetaAtFuel.ZetaBindersFuel l (leanFuel gr)
          (sh.prefixPos ++ List.replicate r.2 .lean) (.spine nIh) gr dr ∧
        let ct := zeroDepthsAtFuel.zeroDepthsBindersFuel (leanFuel g.1.type)
          ({ sh with lets := l }.typePos g.1.type) .plain g.1.type
        let cr := zeroDepthsAtFuel.zeroDepthsBindersFuel (leanFuel gr)
          (sh.prefixPos ++ List.replicate r.2 .lean) (.spine nIh) gr
        let rP := sh.nP + sh.slots.length
        cr.take rP = ct.take rP ∧ (cr.drop rP).flatten = ct.getD (sh.nP + r.1) []) :
    e.key = g.1.name ∧
    e.params = g.1.levelParams ∧
    e.rules.length = g.2.1.ctors.length ∧
    (∀ (k : Nat) (r : RecRule .anon) (ct : ConstantVal .anon × Nat),
      e.rules[k]? = some r → g.2.1.ctors[k]? = some ct → r.ctor = ct.1.name ∧ r.nfields = ct.2) ∧
    g.2.1 = g.2.1 ∧
    g.1 = { g.1 with type := g.1.type } ∧
    ∃ (sh' : LeanRecShape) (l' : Bool),
      storedRecShape p rd j g.2.1 = some sh' ∧
      leanRecEq find? g.1.levelParams { sh' with lets := l' } g.1.type g.2.2 e.type
        (e.rules.map (·.rhs)) = .ok (g.1.type, g.2.2) ∧
      (g.2.1.member = none →
        auxMajorRead p j g.2.1.nPc g.1.levelParams g.1.type =
          auxMajorRead p j g.2.1.nPc g.1.levelParams g.1.type) := by
  refine ⟨hkey, hparams, hrulesLen, hrulesMeta, rfl, rfl, sh, l, hsh, ?_, fun _ => rfl⟩
  exact leanRecEq_of_zetaBindersFuel (find? := find?) (lps := g.1.levelParams)
    (sh := { sh with lets := l }) hlen1 hlen2 hty_lf hty_fv hty_lps hty_zm hrules

/-- Per-slot `hstoredSlots` closure for the `form = 2` (`wrap_rel = 1`, `WrapBindersFuel`,
`x` carrying the consumed wrapper type `outTy` and rules `outRhss`) arm. -/
theorem storedRecSlot_closure_wrap
    {find? : Key .anon → Option (ConstantInfo .anon)}
    {p : BlockShape .anon} {rd : ClassRead .anon} {j : Nat}
    {e : Eliminator} {g : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)}
    {sh : LeanRecShape} {l : Bool}
    {outTy : Expr .anon} {outRhss : List (Expr .anon)} {ct : List (List Nat)}
    (hkey : e.key = g.1.name)
    (hparams : e.params = g.1.levelParams)
    (hrulesLen : e.rules.length = g.2.1.ctors.length)
    (hrulesMeta : ∀ (k : Nat) (r : RecRule .anon) (ctR : ConstantVal .anon × Nat),
      e.rules[k]? = some r → g.2.1.ctors[k]? = some ctR → r.ctor = ctR.1.name ∧ r.nfields = ctR.2)
    (hsh : storedRecShape p rd j g.2.1 = some sh)
    (hlen1 : sh.rules.length = g.2.2.length)
    (hlen2 : sh.rules.length = (e.rules.map (·.rhs)).length)
    (hlen3 : sh.rules.length = outRhss.length)
    (hty_lf : letFree g.1.type = true)
    (hty_fv : g.1.type.hasFvar = false)
    (hty_lps : g.1.type.allLevelParamsDefined g.1.levelParams = true)
    (hty_w : WrapAtFuel.WrapBindersFuel find? l (leanFuel g.1.type)
      ({ sh with lets := l }.typePos g.1.type) .plain g.1.type e.type outTy ct)
    (hrules : ∀ (k : Nat) (r : Nat × Nat) (gr dr out : Expr .anon),
      sh.rules[k]? = some r → g.2.2[k]? = some gr → (e.rules.map (·.rhs))[k]? = some dr →
      outRhss[k]? = some out →
      ∃ (nIh : Nat) (cr : List (List Nat)),
        sh.slots[r.1]? = some (some nIh) ∧
        letFree gr = true ∧
        gr.hasFvar = false ∧
        gr.allLevelParamsDefined g.1.levelParams = true ∧
        WrapAtFuel.WrapBindersFuel find? l (leanFuel gr)
          (sh.prefixPos ++ List.replicate r.2 .lean) (.spine nIh) gr dr out cr ∧
        let rP := sh.nP + sh.slots.length
        cr.take rP = ct.take rP ∧ (cr.drop rP).flatten = ct.getD (sh.nP + r.1) [])
    (hpis : g.2.1.member = none → leadingPis g.1.type = p.majorIdxAt j + 1)
    (hrP : g.2.1.member = none → sh.nP + sh.slots.length ≤ p.majorIdxAt j) :
    let x : ConstantVal .anon × TargetMajor .anon × List (Expr .anon) :=
      ({ g.1 with type := outTy }, g.2.1, outRhss)
    e.key = g.1.name ∧
    e.params = g.1.levelParams ∧
    e.rules.length = g.2.1.ctors.length ∧
    (∀ (k : Nat) (r : RecRule .anon) (ctR : ConstantVal .anon × Nat),
      e.rules[k]? = some r → g.2.1.ctors[k]? = some ctR → r.ctor = ctR.1.name ∧ r.nfields = ctR.2) ∧
    x.2.1 = g.2.1 ∧
    x.1 = { g.1 with type := x.1.type } ∧
    ∃ (sh' : LeanRecShape) (l' : Bool),
      storedRecShape p rd j g.2.1 = some sh' ∧
      leanRecEq find? g.1.levelParams { sh' with lets := l' } g.1.type g.2.2 e.type
        (e.rules.map (·.rhs)) = .ok (x.1.type, x.2.2) ∧
      (g.2.1.member = none →
        auxMajorRead p j g.2.1.nPc g.1.levelParams x.1.type =
          auxMajorRead p j g.2.1.nPc g.1.levelParams g.1.type) := by
  refine ⟨hkey, hparams, hrulesLen, hrulesMeta, rfl, rfl, sh, l, hsh, ?_, ?_⟩
  · exact leanRecEq_of_wrapRel (find? := find?) (lps := g.1.levelParams)
      (sh := { sh with lets := l }) hlen1 hlen2 hlen3 hty_lf hty_fv hty_lps hty_w hrules
  · intro hmem
    exact auxMajorRead_of_wrapBindersFuel (find? := find?) (p := p) (j := j) (nPc := g.2.1.nPc)
      (lps := g.1.levelParams) (sh := { sh with lets := l }) (hpis hmem) (hrP hmem) hty_w

/-- Unified per-slot `hstoredSlots` closure covering BOTH `form ≠ 2` (`ZetaBindersFuel`) AND
`form = 2` (`WrapBindersFuel`). -/
theorem storedRecSlot_closure
    {find? : Key .anon → Option (ConstantInfo .anon)}
    {p : BlockShape .anon} {rd : ClassRead .anon} {j : Nat}
    {e : Eliminator} {g : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)}
    {sh : LeanRecShape} {l : Bool}
    (hkey : e.key = g.1.name)
    (hparams : e.params = g.1.levelParams)
    (hrulesLen : e.rules.length = g.2.1.ctors.length)
    (hrulesMeta : ∀ (k : Nat) (r : RecRule .anon) (ctR : ConstantVal .anon × Nat),
      e.rules[k]? = some r → g.2.1.ctors[k]? = some ctR → r.ctor = ctR.1.name ∧ r.nfields = ctR.2)
    (hsh : storedRecShape p rd j g.2.1 = some sh)
    (hlen1 : sh.rules.length = g.2.2.length)
    (hlen2 : sh.rules.length = (e.rules.map (·.rhs)).length)
    (hty_lf : letFree g.1.type = true)
    (hty_fv : g.1.type.hasFvar = false)
    (hty_lps : g.1.type.allLevelParamsDefined g.1.levelParams = true)
    (hmode :
      (ZetaAtFuel.ZetaBindersFuel l (leanFuel g.1.type)
          ({ sh with lets := l }.typePos g.1.type) .plain g.1.type e.type ∧
        ∀ (k : Nat) (r : Nat × Nat) (gr dr : Expr .anon),
          sh.rules[k]? = some r → g.2.2[k]? = some gr → (e.rules.map (·.rhs))[k]? = some dr →
          ∃ nIh, sh.slots[r.1]? = some (some nIh) ∧
            letFree gr = true ∧ gr.hasFvar = false ∧
            gr.allLevelParamsDefined g.1.levelParams = true ∧
            ZetaAtFuel.ZetaBindersFuel l (leanFuel gr)
              (sh.prefixPos ++ List.replicate r.2 .lean) (.spine nIh) gr dr ∧
            let ct := zeroDepthsAtFuel.zeroDepthsBindersFuel (leanFuel g.1.type)
              ({ sh with lets := l }.typePos g.1.type) .plain g.1.type
            let cr := zeroDepthsAtFuel.zeroDepthsBindersFuel (leanFuel gr)
              (sh.prefixPos ++ List.replicate r.2 .lean) (.spine nIh) gr
            let rP := sh.nP + sh.slots.length
            cr.take rP = ct.take rP ∧ (cr.drop rP).flatten = ct.getD (sh.nP + r.1) []) ∨
      (∃ (outTy : Expr .anon) (outRhss : List (Expr .anon)) (ct : List (List Nat)),
        sh.rules.length = outRhss.length ∧
        WrapAtFuel.WrapBindersFuel find? l (leanFuel g.1.type)
          ({ sh with lets := l }.typePos g.1.type) .plain g.1.type e.type outTy ct ∧
        (∀ (k : Nat) (r : Nat × Nat) (gr dr out : Expr .anon),
          sh.rules[k]? = some r → g.2.2[k]? = some gr → (e.rules.map (·.rhs))[k]? = some dr →
          outRhss[k]? = some out →
          ∃ (nIh : Nat) (cr : List (List Nat)),
            sh.slots[r.1]? = some (some nIh) ∧
            letFree gr = true ∧ gr.hasFvar = false ∧
            gr.allLevelParamsDefined g.1.levelParams = true ∧
            WrapAtFuel.WrapBindersFuel find? l (leanFuel gr)
              (sh.prefixPos ++ List.replicate r.2 .lean) (.spine nIh) gr dr out cr ∧
            let rP := sh.nP + sh.slots.length
            cr.take rP = ct.take rP ∧ (cr.drop rP).flatten = ct.getD (sh.nP + r.1) []) ∧
        (g.2.1.member = none → leadingPis g.1.type = p.majorIdxAt j + 1) ∧
        (g.2.1.member = none → sh.nP + sh.slots.length ≤ p.majorIdxAt j))) :
    ∃ x : ConstantVal .anon × TargetMajor .anon × List (Expr .anon),
      e.key = g.1.name ∧
      e.params = g.1.levelParams ∧
      e.rules.length = g.2.1.ctors.length ∧
      (∀ (k : Nat) (r : RecRule .anon) (ctR : ConstantVal .anon × Nat),
        e.rules[k]? = some r → g.2.1.ctors[k]? = some ctR → r.ctor = ctR.1.name ∧ r.nfields = ctR.2) ∧
      x.2.1 = g.2.1 ∧
      x.1 = { g.1 with type := x.1.type } ∧
      ∃ (sh' : LeanRecShape) (l' : Bool),
        storedRecShape p rd j g.2.1 = some sh' ∧
        leanRecEq find? g.1.levelParams { sh' with lets := l' } g.1.type g.2.2 e.type
          (e.rules.map (·.rhs)) = .ok (x.1.type, x.2.2) ∧
        (g.2.1.member = none →
          auxMajorRead p j g.2.1.nPc g.1.levelParams x.1.type =
            auxMajorRead p j g.2.1.nPc g.1.levelParams g.1.type) := by
  rcases hmode with ⟨hty, hrules⟩ | ⟨outTy, outRhss, ct, hlen3, hty, hrules, hpis, hrP⟩
  · exact ⟨g, storedRecSlot_closure_zeta hkey hparams hrulesLen hrulesMeta hsh
      hlen1 hlen2 hty_lf hty_fv hty_lps hty hrules⟩
  · exact ⟨({ g.1 with type := outTy }, g.2.1, outRhss),
      storedRecSlot_closure_wrap hkey hparams hrulesLen hrulesMeta hsh
        hlen1 hlen2 hlen3 hty_lf hty_fv hty_lps hty hrules hpis hrP⟩

/-! ## Section 5: Item 7 Closures (`husedRecLogic` & `hauxTargetAgree`) -/

/-! ### 5a. `husedRecLogic` from `check_family_refs` / `ReadChildren` / `SafetyTrace` -/

/-- Under `LoadedReads.RunStore`, `Claim.SourceSafe E₀ a` directly rules out `OutsideLogicAt E₀ a`. -/
theorem not_outsideLogicAt_of_sourceSafe {calls : List (Call F)} {E₀ : Ixon.Env} {a : _root_.Address}
    (hS : LoadedReads.RunStore calls E₀) (hsafe : Claim.SourceSafe E₀ a) :
    ¬ OutsideLogicAt E₀ a := by
  rintro ⟨c, hrec, hnot | ⟨cb, hrecB, hnotB⟩⟩
  · have hc : recordOf E₀ a = some c := (hS.recordOf_eq_recordAt a).trans hrec
    exact hnot (hsafe c hc).1
  · have hc : recordOf E₀ a = some c := (hS.recordOf_eq_recordAt a).trans hrec
    have hcb : recordOf E₀ (Ix.Cert.ownerOf a c) = some cb :=
      (hS.recordOf_eq_recordAt (Ix.Cert.ownerOf a c)).trans hrecB
    exact hnotB ((hsafe c hc).2 cb hcb)

/-- Discharges `husedRecLogic` (`∀ x, UsedRef E₀ rb x → ¬ OutsideLogicAt E₀ x`) from a
`FamilyRefs.SafetyTrace` (the `KernelModeled::assert_inner_refs_safe` sub-trace of
`check_family_refs`), `RunStore`, `RCLimRep`, and covered-role safety. -/
theorem usedRecLogic_of_safetyTrace {calls : List (Call F)} {E₀ : Ixon.Env}
    {t : RoleTable} {bAddr rb : _root_.Address} {lim : Option Nat}
    {rc : SV} {h : Heap F} {crb : Ixon.Constant}
    (hS : LoadedReads.RunStore calls E₀)
    (hrec : recordOf E₀ rb = some crb)
    (hrc : Claim.RCLimRep t bAddr lim h rc)
    (hsafeTr : SafetyTrace calls rc h crb)
    (hcovSafe : ∀ x, Claim.CoveredAt t lim x → ¬ OutsideLogicAt E₀ x) :
    ∀ x, Typing.UsedRef E₀ rb x → ¬ OutsideLogicAt E₀ x := by
  obtain ⟨m, rp, used, v, after, ext, hsz, hrp, hidx, cs, evInner, hsubInner⟩ := hsafeTr
  match Obs.«KernelModeled::assert_inner_refs_safe».obs evInner with
  | .run (cs_svbeyhut := csSafe) (ev_mxwoukvn := evSafe) (hc_sgljalbe := hcs) .. =>
    have hsafeSub : ∀ cl ∈ csSafe, cl ∈ calls :=
      fun cl hcl => hsubInner cl (by rw [hcs]; simp [hcl])
    have hfull := Claim.assert_safe_used_refs_full_spec hS crb.refs.toList 0
      (by simpa only [Nat.zero_add] using hsz) (hrc.mono ext) hrp hidx evSafe hsafeSub
    intro x ⟨c', i, hc', hiUsed, hget⟩
    have hcEq : c' = crb := Option.some.inj (hc'.symm.trans hrec)
    subst c'
    have hiLt : i < crb.refs.toList.length := by
      rw [Array.length_toList]
      exact (Array.getElem?_eq_some_iff.mp hget).1
    have hgetEl : crb.refs.toList[i] = x := by
      have := (Array.getElem?_eq_some_iff.mp hget).2
      simpa [Array.getElem_toList] using this
    have hiUsed' : 0 + i ∈ Core.BaseSeams.usedRefIdxs crb := by
      simpa only [Nat.zero_add, ← Assembly.usedRefIdxs_eq] using hiUsed
    have hspec := (hfull i hiLt hiUsed').2
    rw [hgetEl] at hspec
    by_cases hcov : Claim.CoveredAt t lim x
    · exact hcovSafe x hcov
    · exact not_outsideLogicAt_of_sourceSafe hS (hspec hcov)

/-- Discharges `husedRecLogic` directly from `FamilyRefs.ReadChildren`. -/
theorem usedRecLogic_of_readChildren {calls : List (Call F)} {E₀ : Ixon.Env}
    {t : RoleTable} {bAddr origin rb : _root_.Address} {lim : Option Nat}
    {rc block : SV} {h : Heap F}
    (hS : LoadedReads.RunStore calls E₀)
    (hrc : Claim.RCLimRep t bAddr lim h rc)
    (hreadCh : ReadChildren calls rc block h origin rb)
    (hcovSafe : ∀ x, Claim.CoveredAt t lim x → ¬ OutsideLogicAt E₀ x) :
    ∀ x, Typing.UsedRef E₀ rb x → ¬ OutsideLogicAt E₀ x := by
  obtain ⟨raw, crb, hhash, hdig, _, _, hexact, hsafeTr, _⟩ := hreadCh
  intro x ⟨c', i, hc', hiUsed, hget⟩
  have hrecAt : Ix.Cert.recordAt E₀ rb = some c' := (hS.recordOf_eq_recordAt rb).symm.trans hc'
  have hcEq : crb = c' := hS.record_eq hrecAt hhash hdig hexact
  subst c'
  exact usedRecLogic_of_safetyTrace hS hc' hrc hsafeTr hcovSafe x ⟨crb, i, hc', hiUsed, hget⟩

/-- Discharges `husedRecLogic` directly from an observed `KernelModeled::check_family_refs` call. -/
theorem usedRecLogic_of_check_family_refs {calls cs : List (Call F)} {E₀ : Ixon.Env}
    {t : RoleTable} {bAddr origin rb : _root_.Address} {lim : Option Nat}
    {rc block locator out : SV} {h m : Heap F}
    (hS : LoadedReads.RunStore calls E₀)
    (hrc : Claim.RCLimRep t bAddr lim h rc)
    (hbase : Core.BaseSeams.addr h block origin)
    (hloc : Core.BaseSeams.addr h locator rb)
    (hsub : ∀ cl ∈ cs, cl ∈ calls)
    (ev : ObsFn Obs.W "KernelModeled::check_family_refs" [rc, block, locator] h out m cs)
    (hcovSafe : ∀ x, Claim.CoveredAt t lim x → ¬ OutsideLogicAt E₀ x) :
    ∀ x, Typing.UsedRef E₀ rb x → ¬ OutsideLogicAt E₀ x :=
  usedRecLogic_of_readChildren hS hrc (readChildren hbase hloc hsub ev) hcovSafe

/-! ### 5b. `hauxTargetAgree` via `rec_major_pins` & shared `Position` / `ScopedMajorFacts` -/

private theorem evalBinOp_add_nat_val' {a b : Nat} {v : SV}
    (_hbound : a + b < 549755813888)
    (hop : Aiur.evalBinOp .add (.field (a : F)) (.field (b : F)) = .ok v) :
    v = .field ((a + b : Nat) : F) := by
  simp only [Aiur.evalBinOp, Except.ok.injEq] at hop
  rw [← hop]; push_cast; rfl

private theorem getAppFn_mkAppN' : ∀ (h : Expr .anon) (args : List (Expr .anon)),
    (Expr.mkAppN h args).getAppFn = h.getAppFn
  | _, [] => rfl
  | h, a :: rest => getAppFn_mkAppN' (.app h a) rest

/-- Extracts the target `ByteAddr` and `majorKey r tyP = some (keyOf t (ixAddr aTarget))` directly
from `KernelModeled::rec_major_pins` and a `Decl.TmExact` representation of `tyP`. -/
theorem rec_major_pins_majorKey_eq {t : RoleTable} {Γ : Nat → KExpr}
    {r : Ixon.Recursor} {tyP : Expr .anon} {rP ni : Nat}
    {ty target actualLevels pins : SV} {h h₁ : Heap F} {cs : List (Call F)}
    (hrP : rP = r.params.toNat + r.motives.toNat + r.minors.toNat)
    (hni : ni = r.indices.toNat)
    (hbound : rP + ni < 549755813888)
    (hrep : Decl.TmExact (Core.keyOf t) 0 Γ h 0 tyP ty)
    (ev : ObsFn Obs.W "KernelModeled::rec_major_pins"
      [ty, .field (rP : F), .field (ni : F)] h (.tuple [target, actualLevels, pins]) h₁ cs) :
    ∃ aTarget : ByteAddr,
      Bytes.RepAddressRef addrTy h₁ aTarget target ∧
      majorKey r tyP = some (keyOf t (ixAddr aTarget)) := by
  match Obs.«KernelModeled::rec_major_pins».obs ev with
  | .run (op37 := op_mi) (ev14 := ev_peel) (ld51 := ld_fa) (ev89 := ev_sp) (ld122 := ld_c)
      (ev157 := ev_ci) (ev270 := ev_len) (ev324 := ev_drop) (ev309 := ev_idx)
      (he359 := hr) (ev399 := ev_take) (ev385 := ev_low) (he423 := hh) .. =>
    subst hh
    injection hr with htl
    simp only [List.cons.injEq, and_true] at htl
    obtain ⟨rfl, rfl, rfl⟩ := htl
    have hv_mi := evalBinOp_add_nat_val' hbound op_mi
    rw [hv_mi] at ev_peel
    obtain ⟨hEqPeel, bs, rem, hstrip, _, hrem⟩ :=
      Decl.peel_n_foralls_exact_spec (rP + ni) hbound hrep ev_peel
    subst hEqPeel
    rw [Nat.zero_add] at hrem
    obtain ⟨dom, body, _, rfl, hdom, _, _⟩ := hrem.forallE_of_load ld_fa
    obtain ⟨hd, sp, H, As, htup, hH, _, hdom_eq⟩ := Decl.collect_spine_exact_spec hdom ev_sp
    injection htup with hl; injection hl with h1 hl; injection hl with h2; subst h1 h2
    obtain ⟨a_ind, lvls, rfl, ha_ind, _⟩ := hH.const_of_load ld_c
    have ext : Heap.Extends _ h₁ :=
      ev_ci.heap_extends.trans <| ev_len.heap_extends.trans <| ev_drop.heap_extends.trans <|
        ev_idx.heap_extends.trans <| ev_take.heap_extends.trans ev_low.heap_extends
    refine ⟨a_ind, Bytes.repAddressRef_heapMono₂ addrTy ext ha_ind, ?_⟩
    have hfn : dom.getAppFn = .const (Core.keyOf t (ixAddr a_ind)) lvls := by
      rw [hdom_eq, getAppFn_mkAppN']; rfl
    unfold majorKey binderDom headKey
    rw [← hrP, ← hni, hstrip]
    simp only [Option.bind_some, hfn, LoadedReads.keyOf_eq]

/-- Core `hauxTargetAgree` closure: given `Declared.Target calls last item r ip` on
`item = .tuple [expected, aux, args, levels]` and an observed `Bytes::address_eq [target, expected] = 1`
matching `target` (`aTarget`, where `majorKey r tyP = some (keyOf t (ixAddr aTarget))`) against
`expected`, proves `ip = ipM` unconditionally from `RunStore` and `t.wf = true` (no `StoreLevelsOk`). -/
theorem auxTargetAgree_of_expected_pin {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {last h₁ h₂ : Heap F} {item expected aux args levels target : SV}
    {r : Ixon.Recursor} {ip ipM : Ixon.InductiveProj}
    {tyP : Expr .anon} {aM : _root_.Address} {cM : Ixon.Constant} {aTarget aExp : ByteAddr}
    (htwf : t.wf = true)
    (hS : LoadedReads.RunStore calls E₀)
    (hitem : item = .tuple [expected, aux, args, levels])
    (htgt : Declared.Target calls last item r ip)
    (htargetRep : Bytes.RepAddressRef addrTy h₁ aTarget target)
    (hexpRep : Bytes.RepAddressRef addrTy h₁ aExp expected)
    (hexpSame : ∀ a', AddressRef last a' expected → a' = aExp)
    (heqObs : Observed "Bytes::address_eq" [target, expected] h₁ (.field 1) h₂)
    (hmajTarget : majorKey r tyP = some (keyOf t (ixAddr aTarget)))
    (hmajM : majorKey r tyP = some (keyOf t aM))
    (hrecM : recordOf E₀ aM = some cM)
    (hcM : cM.info = .iPrj ipM) :
    ip = ipM := by
  obtain ⟨_, evEq⟩ := heqObs
  have heq := (Lib.address_eq_spec evEq htargetRep hexpRep).1
  have haEq : aTarget = aExp := by
    by_contra hne
    rw [ite_eq_right_iff.mpr fun hc => absurd hc hne] at heq
    exact absurd (Aiur.Value.field.inj heq) one_ne_zero
  subst haEq
  have hkeyEq : keyOf t (ixAddr aTarget) = keyOf t aM := Option.some.inj (hmajTarget.symm.trans hmajM)
  have haddrEq : ixAddr aTarget = aM := by
    rw [← LoadedReads.keyOf_eq, ← LoadedReads.keyOf_eq] at hkeyEq
    exact Core.keyOf_inj htwf hkeyEq
  obtain ⟨a', exp', aux', args', lvls', _, raw, c, _, _, _,
    hitem', ha'Rep, hhRaw, hdigRaw, hdeRaw, hinfoC, _⟩ := htgt
  rw [hitem] at hitem'
  injection hitem' with htl
  simp only [List.cons.injEq, and_true] at htl
  obtain ⟨rfl, rfl, rfl, rfl⟩ := htl
  have ha'Eq : a' = aTarget := hexpSame a' ha'Rep
  subst ha'Eq
  have hrecAt : Ix.Cert.recordAt E₀ aM = some cM := (hS.recordOf_eq_recordAt aM).symm.trans hrecM
  have hcEq : c = cM := hS.record_eq hrecAt hhRaw (hdigRaw.trans haddrEq) hdeRaw
  subst hcEq
  exact Ixon.ConstantInfo.iPrj.inj (hinfoC.symm.trans hcM)

/-- Discharges `hauxTargetAgree` directly from `ScopedMajorFacts` + `Decl.TmExact` + `Declared.Target`
when the `expected` address in `ScopedMajorFacts` matches the `expected` address of `Declared.Target`
(for example when `Heap.Extends h' last` holds on a shared `check_family` trace, or via any
`reconstruct_flat` address determinism). -/
theorem auxTargetAgree_of_scopedMajorFacts {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {Γ : Nat → KExpr} {h h' last : Heap F}
    {ty expected aux args levels : SV}
    {r : Ixon.Recursor} {ip ipM : Ixon.InductiveProj}
    {tyP : Expr .anon} {aM : _root_.Address} {cM : Ixon.Constant}
    (htwf : t.wf = true)
    (hS : LoadedReads.RunStore calls E₀)
    (hbound : r.params.toNat + r.motives.toNat + r.minors.toNat + r.indices.toNat < 549755813888)
    (hrep : Decl.TmExact (Core.keyOf t) 0 Γ h 0 tyP ty)
    (hmajFacts : ScopedMajorFacts calls ty (.field (r.params.toNat : F))
      (.field (r.motives.toNat : F)) (.field (r.minors.toNat : F)) (.field (r.indices.toNat : F))
      expected aux args levels h h')
    (htgt : Declared.Target calls last (.tuple [expected, aux, args, levels]) r ip)
    (hexpAt : ∀ h₁, Heap.Extends h h₁ → Heap.Extends h₁ h' →
      ∃ aExp, Bytes.RepAddressRef addrTy h₁ aExp expected ∧
        ∀ a', AddressRef last a' expected → a' = aExp)
    (hmajM : majorKey r tyP = some (keyOf t aM))
    (hrecM : recordOf E₀ aM = some cM)
    (hcM : cM.info = .iPrj ipM) :
    ip = ipM := by
  obtain ⟨s1, rP_sv, mm, target, actualLevels, pins, lowered, h₁, h₂, h₃, h₄, csP, csL, csLo,
    op1, op2, _, evPins, evEq, _, evLvls, _, _, evLow, hbranch⟩ := hmajFacts
  have hs1 := evalBinOp_add_nat_val' (by omega) op1
  subst hs1
  have hrP := evalBinOp_add_nat_val' (by omega) op2
  subst hrP
  obtain ⟨aTarget, haTarget, hmajTarget⟩ :=
    rec_major_pins_majorKey_eq rfl rfl hbound hrep evPins
  have ext1_h' : Heap.Extends h₁ h' := by
    have ext12 : Heap.Extends h₁ h₂ := by obtain ⟨_, ev⟩ := evEq; exact ev.heap_extends
    have ext24 : Heap.Extends h₂ h₄ := evLvls.heap_extends.trans evLow.heap_extends
    have ext4' : Heap.Extends h₄ h' := by
      rcases hbranch with ⟨_, _, _, _, evB⟩ | ⟨_, _, _, evZ⟩
      · exact evB.heap_extends
      · exact evZ.heap_extends
    exact ext12.trans (ext24.trans ext4')
  obtain ⟨aExp, haExp, hexpSame⟩ := hexpAt h₁ evPins.heap_extends ext1_h'
  exact auxTargetAgree_of_expected_pin htwf hS rfl htgt haTarget haExp hexpSame evEq
    hmajTarget hmajM hrecM hcM

/-- Shared-trace `hauxTargetAgree` directly from `Position` (as carried by `CheckedSibling` in
`CheckedRecord`): because `Position` looks up `entries[j]` in the exact `flat` list and passes
its `(expected, aux, args, levels)` directly into `KernelModeled::check_generated_major`,
`ip = ipM` follows with zero `StoreLevelsOk` and zero extra `reconstruct_flat` determinism. -/
theorem auxTargetAgree_of_position {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {Γ : Nat → KExpr} {entries : List SV} {endHeap m : Heap F}
    {rc flat family off ci : SV} {j : Nat}
    {r : Ixon.Recursor} {ip ipM : Ixon.InductiveProj}
    {item : SV} {tyP : Expr .anon} {aM : _root_.Address} {cM : Ixon.Constant}
    (htwf : t.wf = true)
    (hS : LoadedReads.RunStore calls E₀)
    (hjLt : j < 72057594037927936)
    (hbound : r.params.toNat + r.motives.toNat + r.minors.toNat + r.indices.toNat < 549755813888)
    (hpos : Position calls entries endHeap rc flat family (.field (r.params.toNat : F)) off
      (.field (j : F)) ci m)
    (hciMeta : ∀ nl ty rp ni nm nn rules kb uns owner slot,
      ci = .construct Core.kciEnum "Rec" [nl, ty, rp, ni, nm, nn, rules, kb, uns, owner, slot] →
      nm = .field (r.motives.toNat : F) ∧
      nn = .field (r.minors.toNat : F) ∧
      ni = .field (r.indices.toNat : F) ∧
      Decl.TmExact (Core.keyOf t) 0 Γ m 0 tyP ty)
    (hentries : entries[j]? = some item)
    (htgt : Declared.Target calls endHeap item r ip)
    (hmajM : majorKey r tyP = some (keyOf t aM))
    (hrecM : recordOf E₀ aM = some cM)
    (hcM : cM.info = .iPrj ipM) :
    ip = ipM := by
  obtain ⟨nl, ty, rp, ni, nm, nn, rules, kb, uns, owner, slot, expected, aux, args, levels,
    p, ns, q, parentCalls, pnl, pty, pp, pni, nc, safe, pblk, pidx, own, lvls, elim, form,
    pre, out, post, generation, preLookup, preMajor,
    hciEq, ext_m_lu, hfv, ext_post_end, obsLookup, ⟨rMaj, csMaj, hsubMaj, evMaj⟩,
    _, evParent, _, ext_q_pre, _, evCanon⟩ := hpos
  obtain ⟨rfl, rfl, rfl, htm⟩ := hciMeta nl ty rp ni nm nn rules kb uns owner slot hciEq
  obtain ⟨_, evLookup⟩ := obsLookup
  have hitemPos : entries[j]? = some (.tuple [expected, aux, args, levels]) :=
    FlatValues.atIndex hfv hjLt evLookup
  have hitemEq : item = .tuple [expected, aux, args, levels] :=
    Option.some.inj (hentries.symm.trans hitemPos)
  subst hitemEq
  have ext_m_maj : Heap.Extends m preMajor := ext_m_lu.trans evLookup.heap_extends
  have ext_ns_end : Heap.Extends ns endHeap :=
    evParent.heap_extends.trans (ext_q_pre.trans (evCanon.heap_extends.trans ext_post_end))
  match Obs.«KernelModeled::check_generated_major».obs evMaj with
  | .run (x_target := tgtV) (m_ojdazwmm := mEq) (op_crowbjhf := op1) (op_nysfanhj := op2)
      (ev_qayclaln := evPins) (ev_lsutwlwt := evEq) (heq_fqzdfvrt := okEq) (hc_sgljalbe := hcsMaj) .. =>
    have hs1 := evalBinOp_add_nat_val' (by omega) op1
    rw [hs1] at op2
    have hrP := evalBinOp_add_nat_val' (by omega) op2
    rw [hrP] at evPins
    obtain ⟨aTarget, haTarget, hmajTarget⟩ :=
      rec_major_pins_majorKey_eq rfl rfl hbound (htm.mono ext_m_maj) evPins
    rw [okEq] at evEq
    obtain ⟨aExp, exp', aux', args', lvls', _, raw, c, cb, ms, ind,
      htup, haExpEnd, hhRaw, hdigRaw, hdeRaw, hinfoC, hrestTgt⟩ := htgt
    injection htup with htl
    simp only [List.cons.injEq, and_true] at htl
    obtain ⟨rfl, rfl, rfl, rfl⟩ := htl
    have ext_h1_ns : Heap.Extends mEq ns :=
      (evMaj.call_heap_bounds (cl := ⟨"Bytes::address_eq", [tgtV, expected], mEq⟩)
        (by rw [hcsMaj]; simp)).2
    have ext1_end : Heap.Extends mEq endHeap := ext_h1_ns.trans ext_ns_end
    have haExpH1 : Bytes.RepAddressRef addrTy mEq aExp expected := by
      have hld : ∃ v, loadValue mEq expected = .ok v := by
        match Obs.«Bytes::address_eq».obs evEq with
        | .n0 (ld23 := ldE) .. | .other (ld23 := ldE) .. => exact ⟨_, ldE⟩
      obtain ⟨v, ldE⟩ := hld
      obtain ⟨ptr, cell, hptrEq, hgetEnd, hrepAddr⟩ := haExpEnd
      subst hptrEq
      cases hget1 : mEq[ptr]? with
      | none => simp [loadValue, hget1] at ldE
      | some u =>
        have hu := Option.some.inj ((ext1_end.getElem?_eq hget1).symm.trans hgetEnd)
        subst u
        exact ⟨ptr, cell, rfl, hget1, hrepAddr⟩
    exact auxTargetAgree_of_expected_pin htwf hS rfl
      ⟨aExp, expected, aux, args, levels, _, raw, c, cb, ms, ind,
        rfl, haExpEnd, hhRaw, hdigRaw, hdeRaw, hinfoC, hrestTgt⟩
      haTarget haExpH1 (fun a' ha' => IxVMRep.repAddressRef_det U32.Goldilocks.compatible ha' haExpEnd)
      ⟨_, evEq⟩ hmajTarget hmajM hrecM hcM

end IxVM_A.Ordinary

/-! ## Kernel Axiom Guards -/

-- Section 1
#guard_kernel_axioms IxVM_A.Ordinary.canonRecAnnPin_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.recTypes_injective_of_classRead [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.canonRecAnnPin_eq_at [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.recsOracle_canonRecAnnPin_eq_at [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.read_recParam_bounds [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.get_ci_rprj_canon_tmExact [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.scopedRecSlot_header_closure [propext, Classical.choice, Quot.sound]

-- Section 2
#guard_kernel_axioms IxVM_A.Ordinary.leanBinders_of_wrapBindersFuel [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.leanAt_of_wrapAtFuel [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.leanSpine_of_wrapSpineFuel [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.leanRecEq_of_wrapRel [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.auxMajorRead_of_wrapBindersFuel [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.wrap_rel_any_mode_spec [propext, Classical.choice, Quot.sound]

-- Section 3
#guard_kernel_axioms IxVM_A.Ordinary.inertRed_targetAbsFull [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.inertDefEq_targetAbsFull [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.infer_targetAbs_of_env₁ [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.infer_targetAbs_env_ctors [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.targetCanonParams_eq_of_eraseFVarTys [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.targetParamsDefEq_of_eraseFVarTys [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.targetK53_of_eraseFVarTys [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.nestCtorNf_node_agree [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.posOf_classGenRecTy [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.posOf_classGenRule [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.resetMeta_eq_of_posOf_perm [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.infer_mkAppN_telescope [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.infer_mkAppN_fvar_unique [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.typeSortPW_motive_app [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.infer_classGenRule_opened [propext, Classical.choice, Quot.sound]

-- Section 4
#guard_kernel_axioms IxVM_A.Ordinary.recs_primary_target_order [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classRecTysOk_length [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classRecsRulesOk_length [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.es_length_eq_out_length [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.minors_count_of_classesCtors [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classFormerTys_exists [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.prefixBinders_exists [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.scopedMajor_member_levels_delta [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.scopedMajor_aux_pins_length [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.scopedMajor_aux_pins_length_of_auxMajorRead [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.blockCapsAt_ruleK_false_of_not_unit_prop' [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.consBlockInds_find?_at' [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.consBlockCtors_find?_of_not_mem' [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.consBlockCtors_find?_ctor' [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.recRuleKOf_false_of_ctor_target' [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.recRuleKOf_member_ctors_false [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.storedRecShape_of_slots [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.storedRecSlot_closure_zeta [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.storedRecSlot_closure_wrap [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.storedRecSlot_closure [propext, Classical.choice, Quot.sound]

-- Section 5
#guard_kernel_axioms IxVM_A.Ordinary.not_outsideLogicAt_of_sourceSafe [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.usedRecLogic_of_safetyTrace [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.usedRecLogic_of_readChildren [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.usedRecLogic_of_check_family_refs [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.rec_major_pins_majorKey_eq [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.auxTargetAgree_of_expected_pin [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.auxTargetAgree_of_scopedMajorFacts [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.auxTargetAgree_of_position [propext, Classical.choice, Quot.sound]
