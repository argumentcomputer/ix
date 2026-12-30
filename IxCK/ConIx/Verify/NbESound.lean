module

public import IxCK.ConIx.Verify.NbEUnannSound1
import all IxCK.Kernel.Verify.NativeTypes
import all IxCK.Kernel.Verify.EqFast

@[expose] public section

/-!
# Soundness of Unannotated NbE Checker — Part 2 & Top-Level Task Soundness (`IxCK.ConIx.Verify.NbESound`)

Completes Layer 4b of the formal ZFC model soundness proof for the zero-translation
`Ix 0.7` NbE + Proof-Blanking engine (`NbE.lean`):
1. `step_nbeInferUnannLamTele`
2. `step_nbeInferUnannAppSpine`
3. `step_nbeAnnotInferUnann`
4. `step_nbeAnnotInferUnannStep`
5. `step_nbeAnnotInferAppSpine`
6. Master `nbeUnann_sound` + public `nbeCheckUnann_sound`, `nbeInferUnann_sound`, `nbeAnnotInferUnann_sound`
7. Top-level task soundness: `nbeCheckValTask_sound` and `nbeCheckTypeTask_sound`

Strictly `⊆ [propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Ix.ConIx.Verify

open Ix.Kernel (Mode Key Role Level LevelParam Literal BinderMeta PropWhen ReducibilityHint LetMeta
  Expr ConstantVal ConstantInfo IndCaps RecRule RecRuleFire ProjEntry ProjTable
  Env EnvExt StoreClosed EnvWF
  HExpr HConstantVal HConstInfo HRecRule HRecRuleFire HProjEntry HProjTable FinalHEnv
  HConstHead HBinderParts
  FinalHEnvAgree HEnvAgree RecCtorsResolved NatOpGuardInv
  hexprEqFO levelEqFO levelListEqFO keyEqArr keyEqFO pwEqFO pwParamsDefinedFO
  fvarBoundDeep natName stringName exprHasBLP exprMetaFO
  IsFvarChain
  hIsSmallMeta hAllBVarClosed hEqInstListClosed hAllLevelParamsDefined
  hCollectAppSpineAcc hCollectAppSpineRev hExprAsConst? hExprAsForall? hExprAsSort?
  hLamPw hTypeSortPW
  hexprEqFO_toExpr keyEqArr_sound pwEqFO_eq pwParamsDefinedFO_eq
  hAllBVarClosed_iff hEqInstListClosed_sound hAllLevelParamsDefined_eq
  hCollectAppSpineAcc_spec hCollectAppSpineRev_spec
  hLamPw_eq hTypeSortPW_sound
  constsResolve_getAppFn constsResolve_getAppArgs constsResolve_mkAppN
  constsResolve_instantiateList constsResolve_abstract1 constsResolve_abstractRange
  abstractRange_zero abstractRange_succ abstractRange_eq_self
  abstractRange_instantiateList_fvarChain
  fvarRange_le_fvarBoundDeep fvarsBelow_of_fvarRange_le
  natListNodupFO)
open Ix.Kernel.Rules (Grade Red DefEq DefEqList Infer Annot)
open Ix.ConIx

local instance (priority := high) instBEqU8NbES : BEq UInt8 := ⟨beqU8⟩
local instance (priority := high) instBEqU32NbES : BEq UInt32 := ⟨beqU32⟩
local instance (priority := high) instBEqU64NbES : BEq UInt64 := ⟨beqU64⟩

section Helpers

private theorem expandLets_eq_fvar_no_blp_let {lts : NbELetStore} {e : Expr .anon}
    {idx : Nat} {ty : Expr .anon} (h : expandLets lts e = .fvar idx ty) :
    exprHasBLP e = false ∧ (exprMetaFO e).hasLet = false := by
  cases e with
  | fvar _ _ => exact ⟨rfl, rfl⟩
  | bvar _ => rw [expandLets_bvar] at h; exact nomatch h
  | sort _ => rw [expandLets_sort] at h; exact nomatch h
  | const _ _ => rw [expandLets_const] at h; exact nomatch h
  | app _ _ => rw [expandLets_app] at h; exact nomatch h
  | lam _ _ _ => rw [expandLets_lam] at h; exact nomatch h
  | forallE _ _ _ => rw [expandLets_forallE] at h; exact nomatch h
  | letE _ _ _ _ => rw [expandLets_letE] at h; exact nomatch h
  | lit _ => rw [expandLets_lit] at h; exact nomatch h
  | proj _ _ _ => rw [expandLets_proj] at h; exact nomatch h

theorem expandLets_count_zero_u {lts : NbELetStore} (hc0 : lts.count = (0 : UInt32)) :
    ∀ (x : Expr .anon), expandLets lts x = x := by
  have h0 : lts.count.toNat = 0 := by rw [hc0]; rfl
  have hnone : ∀ idx, lts.getVal? idx = none := fun idx => by
    unfold NbELetStore.getVal?
    split
    · rfl
    · have : Nat.blt (idx - nbeLetFVarBase) lts.count.toNat = false :=
        Bool.eq_false_iff.mpr (fun h => Nat.not_lt_zero _ (h0 ▸ nat_lt_of_blt_u h))
      simp [this]
  have hstep : ∀ x : Expr .anon, expandLetsStep (expandLetsFuel 0 lts) lts x = x := by
    intro x; induction x with
    | bvar _ | sort _ | const _ _ | lit _ => unfold expandLetsStep; rfl
    | fvar idx ty ih => unfold expandLetsStep; rw [hnone idx]; dsimp only; rw [ih]
    | app _ _ ih1 ih2 => unfold expandLetsStep; rw [ih1, ih2]
    | lam _ _ _ ih1 ih2 => unfold expandLetsStep; rw [ih1, ih2]
    | forallE _ _ _ ih1 ih2 => unfold expandLetsStep; rw [ih1, ih2]
    | letE _ _ _ _ ih1 ih2 ih3 => unfold expandLetsStep; rw [ih1, ih2, ih3]
    | proj _ _ _ ih => unfold expandLetsStep; rw [ih]
  intro x; unfold expandLets; rw [h0]; exact hstep x

private theorem instantiateList_lam_u {t b : Expr .anon} {bm : BinderMeta} :
    ∀ (vs : List (Expr .anon)) (k : Nat),
      (Expr.lam t b bm).instantiateList vs k =
        .lam (t.instantiateList vs k) (b.instantiateList vs (k + 1)) bm
  | [], _ => by simp only [Expr.instantiateList_nil]
  | v :: vs, k => by
    rw [Expr.instantiateList_cons, Expr.instantiateList_cons, Expr.instantiateList_cons,
        instantiateList_lam_u vs (k + 1), Expr.instantiate1]

private theorem instantiateList_forallE_u {t b : Expr .anon} {bm : BinderMeta} :
    ∀ (vs : List (Expr .anon)) (k : Nat),
      (Expr.forallE t b bm).instantiateList vs k =
        .forallE (t.instantiateList vs k) (b.instantiateList vs (k + 1)) bm
  | [], _ => by simp only [Expr.instantiateList_nil]
  | v :: vs, k => by
    rw [Expr.instantiateList_cons, Expr.instantiateList_cons, Expr.instantiateList_cons,
        instantiateList_forallE_u vs (k + 1), Expr.instantiate1]

private theorem nbeSpine_defEqDom2 {ctxF taskCtx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {tLim fuel d : Nat} {ta pty : HExpr .anon}
    {cSubsRev : List (HExpr .anon)} {st1 : NbEWorkerState} {R : Type _}
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (fErr : NbEWorkerState → R) (fOk : NbEWorkerState → R) (P : R → Prop)
    (hdLe : d ≤ nbeLetFVarBase)
    (hi1 : NbEWorkerInv ctxF envAt lps st1) (hlim1 : st1.taskLimit = UInt32.ofNat tLim)
    (htaOk : NbEExprOk (envAt st1.taskLimit) st1.lets ta)
    (hfrTa : NbEFrame d (expandLets st1.lets ta.toExpr))
    (hptyW : pty.Wf) (hptyBel : pty.toExpr.letsBelow st1.lets.count.toNat)
    (hsubs : ∀ s ∈ cSubsRev, NbEExprOk (envAt st1.taskLimit) st1.lets s ∧
      NbEFrame d (expandLets st1.lets s.toExpr) ∧ s.toExpr.bvarBound = 0)
    (hcrDom : ((expandLets st1.lets pty.toExpr).instantiateList
      (cSubsRev.map (fun s => expandLets st1.lets s.toExpr)) 0).constsResolve (envAt st1.taskLimit) = true)
    (hfrDom : NbEFrame d ((expandLets st1.lets pty.toExpr).instantiateList
      (cSubsRev.map (fun s => expandLets st1.lets s.toExpr)) 0))
    (hErr : ∀ st2, NbEWorkerInv ctxF envAt lps st2 → NbEStateStep st1 st2 → P (fErr st2))
    (hOk : ∀ st2, NbEWorkerInv ctxF envAt lps st2 → NbEStateStep st1 st2 →
      DefEq (envAt st1.taskLimit) d (expandLets st1.lets ta.toExpr)
        ((expandLets st1.lets pty.toExpr).instantiateList
          (cSubsRev.map (fun s => expandLets st1.lets s.toExpr)) 0) → P (fOk st2)) :
    P (if hEqInstListClosed ta pty cSubsRev 0 then fOk st1
       else
         let ⟨dom', st1a⟩ := st1.instListClosedS pty cSubsRev 0
         match nbeDefEq fuel taskCtx d true ta dom' st1a with
         | .err st2 => fErr st2
         | .ok false st2 => fErr st2
         | .ok true st2 => fOk st2) := by
  have hsubsC0 : ∀ s ∈ cSubsRev, s.Wf ∧ s.toExpr.bvarBound = 0 := fun s hs => ⟨(hsubs s hs).1.1, (hsubs s hs).2.2⟩
  by_cases heqi : hEqInstListClosed ta pty cSubsRev 0 = true
  · rw [ite_eq_left heqi]
    have htoEq : ta.toExpr = pty.toExpr.instantiateList (cSubsRev.map HExpr.toExpr) 0 :=
      hEqInstListClosed_sound (fun s hs => (hsubs s hs).2.2) hptyW heqi
    have hexpEq : expandLets st1.lets ta.toExpr =
        (expandLets st1.lets pty.toExpr).instantiateList
          (cSubsRev.map (fun s => expandLets st1.lets s.toExpr)) 0 := by
      rw [htoEq, expandLets_instList_closed_u hi1.letsInv
            (fun s hs => ⟨(hsubs s hs).1.2.1, (hsubs s hs).2.2⟩)]
    exact hOk st1 hi1 (.refl _) (hexpEq ▸ .refl)
  · rw [ite_eq_right heqi]
    have hil := NbEWorkerState.instListClosedS_spec hi1 (d := 0) hptyW hsubsC0
    cases hr1a : st1.instListClosedS pty cSubsRev 0 with
    | mk dom' st1a =>
      rw [hr1a] at hil; dsimp only at hil ⊢
      obtain ⟨hdomW, hdomTo, hi1a, hs1a⟩ := hil
      have hdomBel : dom'.toExpr.letsBelow st1a.lets.count.toNat := by
        rw [hdomTo]
        exact instantiateList_letsBelow
          (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).1.2.1.mono hs1a.letsExt.countLe)
          (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).2.2)
          0 (hptyBel.mono hs1a.letsExt.countLe)
      have hdomExp : expandLets st1a.lets dom'.toExpr =
          (expandLets st1.lets pty.toExpr).instantiateList
            (cSubsRev.map (fun s => expandLets st1.lets s.toExpr)) 0 := by
        rw [hdomTo, expandLets_instList_closed_u hi1a.letsInv
              (fun s hs => ⟨(hsubs s hs).1.2.1.mono hs1a.letsExt.countLe, (hsubs s hs).2.2⟩),
            hs1a.expandEq hi1 hi1a hptyBel]
        congr 1; apply List.map_congr_left
        intro s hs; exact hs1a.expandEq hi1 hi1a (hsubs s hs).1.2.1
      have hdomOk : NbEExprOk (envAt st1a.taskLimit) st1a.lets dom' :=
        ⟨hdomW, hdomBel, by rw [hs1a.limEq, hdomExp]; exact hcrDom⟩
      have htaOkA := hs1a.exprOk hi1 hi1a htaOk
      have htaExpA := hs1a.expandEq hi1 hi1a htaOk.2.1
      have hde := nbeDefEq_sound (fuel := fuel) (useCache := true) htl htc hdLe hi1a
        (hs1a.limEq.trans hlim1) htaOkA hdomOk
        (by rw [htaExpA]; exact nbEFrame_wscopedB hfrTa)
        (by rw [hdomExp]; exact nbEFrame_wscopedB hfrDom)
      cases hr2 : nbeDefEq fuel taskCtx d true ta dom' st1a with
      | err st2 =>
        dsimp only; obtain ⟨hi2, hs2⟩ := hde.2 st2 hr2
        exact hErr st2 hi2 (hs1a.trans hs2.toStateStep)
      | ok b2 st2 =>
        obtain ⟨hi2, hs2, hdeq0⟩ := hde.1 b2 st2 hr2
        cases b2 with
        | false => exact hErr st2 hi2 (hs1a.trans hs2.toStateStep)
        | true =>
          have hd' := hdeq0 rfl
          rw [hs1a.limEq, htaExpA, hdomExp] at hd'
          exact hOk st2 hi2 (hs1a.trans hs2.toStateStep) hd'

end Helpers

/-! ## Section 1: Remaining 5 Section 2 Mutual Step Theorems -/

section UnannStep2

variable {ctxF taskCtx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
  {lps : List LevelParam} {tLim fuel : Nat}

/-! ### 7. `nbeInferUnannLamTele` -/

private theorem nbeInferUnannLamTele_succ (ctx : FinalHEnv .anon) (tLim : Nat) (lps : List LevelParam)
    (baseDepth startDepth k : Nat) (e : HExpr .anon) (fvsRev : List (HExpr .anon)) (st : NbEWorkerState) :
    nbeInferUnannLamTele (fuel + 1) ctx tLim lps baseDepth startDepth k e fvsRev st =
    match e with
    | .lam _ _ ty body mb =>
      let curDepth := startDepth + k
      if !Nat.blt curDepth nbeLetFVarBase then .err st
      else
        let ⟨tyOpen, st0⟩ := st.instListClosedS ty fvsRev 0
        match nbeAnnotInferUnann fuel ctx tLim lps baseDepth curDepth tyOpen st0 with
        | .err st1 => .err st1
        | .ok ty' sty st1 =>
          let (uOpt, st2) := nbeEnsureSort fuel ctx curDepth sty st1
          match uOpt with
          | none => .err st2
          | some _ =>
            let ⟨fv, st2a⟩ := st2.internFVarS curDepth ty'
            let fvsRev' := fv :: fvsRev
            let tySimple :=
              !HExpr.hasBLP ty && !HExpr.hasLet ty &&
              Nat.ble (HExpr.bvarBound ty) k && HExpr.fvarBoundLe startDepth ty
            match body with
            | .lam _ _ _ _ _ =>
              match nbeInferUnannLamTele fuel ctx tLim lps baseDepth startDepth (k + 1) body fvsRev' st2a with
              | .err st3 => .err st3
              | .ok resBody pw st3 =>
                let ⟨tyAbs, st4⟩ :=
                  if tySimple then ⟨ty, st3⟩ else st3.abstractRangeS ty' startDepth k 0
                let ⟨res, st5⟩ := st4.internForallES tyAbs resBody { mb with pw }
                .ok res pw st5
            | _ =>
              let ⟨bOpen, st2b⟩ := st2a.instListClosedS body fvsRev' 0
              match nbeInferUnann fuel ctx tLim lps baseDepth (curDepth + 1) bOpen st2b with
              | .err st3 => .err st3
              | .ok bt st3 =>
                let (pwOpt, st4) := nbeTypeSortPW fuel ctx (curDepth + 1) bt st3
                match pwOpt with
                | none => .err st4
                | some pw =>
                  if pwParamsDefinedFO lps pw then
                    let ⟨btAbs, st5⟩ := st4.abstractRangeS bt startDepth (k + 1) 0
                    let ⟨tyAbs, st6⟩ :=
                      if tySimple then ⟨ty, st5⟩ else st5.abstractRangeS ty' startDepth k 0
                    let ⟨res, st7⟩ := st6.internForallES tyAbs btAbs { mb with pw }
                    .ok res pw st7
                  else .err st4
    | _ => .err st := rfl

theorem step_nbeInferUnannLamTele
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (ih : NbEUnannSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ baseDepth startDepth k e fvsRev st, startDepth + k ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st → st.taskLimit = UInt32.ofNat tLim →
      e.Wf → e.toExpr.letsBelow st.lets.count.toNat →
      IsFvarChain startDepth (fvsRev.map (fun s => expandLets st.lets s.toExpr)) →
      fvsRev.length = k →
      (∀ s ∈ fvsRev, NbEExprOk (envAt st.taskLimit) st.lets s ∧
        NbEFrame (startDepth + k) (expandLets st.lets s.toExpr) ∧ s.toExpr.bvarBound = 0) →
      let eOpen := (expandLets st.lets e.toExpr).instantiateList
        (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 0
      NbEFrame (startDepth + k) eOpen →
      NbEFVarTypesRes (envAt st.taskLimit) eOpen →
      eOpen.allLevelParamsDefined lps = true →
      (∀ res pw st', nbeInferUnannLamTele (fuel + 1) taskCtx tLim lps baseDepth startDepth k e fvsRev st = .ok res pw st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
        NbEExprOk (envAt st.taskLimit) st'.lets res ∧
        (expandLets st'.lets res.toExpr).wscopedB startDepth = true ∧
        pw.paramsDefined lps = true ∧
        ∃ ea tyOut, Annot (startDepth + k) eOpen ea ∧
          ea.constsResolve (envAt st.taskLimit) = true ∧
          ea.allLevelParamsDefined lps = true ∧
          ea.lamPw = some pw ∧
          Infer (envAt st.taskLimit) .full (startDepth + k) ea tyOut ∧
          expandLets st'.lets res.toExpr = tyOut.abstractRange startDepth k 0) ∧
      (∀ st', nbeInferUnannLamTele (fuel + 1) taskCtx tLim lps baseDepth startDepth k e fvsRev st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st') := by
  intro baseDepth startDepth k e fvsRev st hdLe hinv hlim heW heBel hchain hlenK hfvs
  dsimp only
  intro hfrO hfvrO hlpO
  have htc' := htc st hlim
  rw [nbeInferUnannLamTele_succ]; dsimp only
  cases e with
  | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | app _ _ _ _
  | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
    exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbELamTeleRes.err.inj h; exact ⟨hinv, .refl _⟩⟩
  | lam hh mm ty body mb =>
    dsimp only
    let curDepth := startDepth + k
    by_cases hbad : (!Nat.blt curDepth nbeLetFVarBase) = true
    · rw [ite_eq_left hbad]
      exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbELamTeleRes.err.inj h; exact ⟨hinv, .refl _⟩⟩
    · rw [ite_eq_right hbad]
      have hcurLt : curDepth < nbeLetFVarBase := by
        cases hb : Nat.blt curDepth nbeLetFVarBase with
        | true => exact nat_lt_of_blt_u hb
        | false => rw [hb] at hbad; exact absurd rfl hbad
      obtain ⟨htyW, hbodyW⟩ := heW.inv_lam
      simp only [HExpr.toExpr, Expr.letsBelow] at heBel
      let fvsExp := fvsRev.map (fun s => expandLets st.lets s.toExpr)
      let tyOpenE := (expandLets st.lets ty.toExpr).instantiateList fvsExp 0
      let bodyOpenE := (expandLets st.lets body.toExpr).instantiateList fvsExp 1
      have heOpenSplit : (expandLets st.lets (HExpr.lam hh mm ty body mb).toExpr).instantiateList fvsExp 0 =
          Expr.lam tyOpenE bodyOpenE mb := by
        rw [HExpr.toExpr, expandLets_lam, instantiateList_lam_u]
      rw [heOpenSplit] at hfrO hfvrO hlpO
      obtain ⟨hwO, hlbO, hlO⟩ := hfrO
      simp only [Expr.WScoped] at hwO
      simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlbO
      simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at hlpO
      have hfrTyO : NbEFrame curDepth tyOpenE :=
        ⟨hwO.1, hlbO.1, fun l h => hlO l (by simp [Expr.fvarLeaves, h])⟩
      have hfvrTyO : NbEFVarTypesRes (envAt st.taskLimit) tyOpenE :=
        fun l h => hfvrO l (by simp [Expr.fvarLeaves, h])
      have hfvsC0 : ∀ s ∈ fvsRev, s.Wf ∧ s.toExpr.bvarBound = 0 := fun s hs => ⟨(hfvs s hs).1.1, (hfvs s hs).2.2⟩
      have hilTy := NbEWorkerState.instListClosedS_spec hinv (d := 0) htyW hfvsC0
      cases hr0 : st.instListClosedS ty fvsRev 0 with
      | mk tyOpen st0 =>
        rw [hr0] at hilTy; dsimp only at hilTy ⊢
        obtain ⟨htyOW, htyOTo, hi0, hs0⟩ := hilTy
        have htyOBel : tyOpen.toExpr.letsBelow st0.lets.count.toNat := by
          rw [htyOTo]
          exact instantiateList_letsBelow
            (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).1.2.1.mono hs0.letsExt.countLe)
            (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).2.2)
            0 (heBel.1.mono hs0.letsExt.countLe)
        have htyOExp : expandLets st0.lets tyOpen.toExpr = tyOpenE := by
          rw [htyOTo, expandLets_instList_closed_u hi0.letsInv
                (fun s hs => ⟨(hfvs s hs).1.2.1.mono hs0.letsExt.countLe, (hfvs s hs).2.2⟩),
              hs0.expandEq hinv hi0 heBel.1]
          congr 1; apply List.map_congr_left
          intro s hs; exact hs0.expandEq hinv hi0 (hfvs s hs).1.2.1
        have htyOIn : NbEUnannInOk (envAt st0.taskLimit) lps st0.lets tyOpen :=
          ⟨htyOW, htyOBel, by rw [hs0.limEq, htyOExp]; exact hfvrTyO, by rw [htyOExp]; exact hlpO.1.1⟩
        have h1 := ih.annotInferUnann baseDepth curDepth tyOpen st0 hdLe hi0 (hs0.limEq.trans hlim)
          htyOIn (by rw [htyOExp]; exact hfrTyO)
        cases hr1 : nbeAnnotInferUnann fuel taskCtx tLim lps baseDepth curDepth tyOpen st0 with
        | err st1 =>
          dsimp only; obtain ⟨hi1, hs1⟩ := h1.2 st1 hr1
          exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbELamTeleRes.err.inj h; exact ⟨hi1, hs0.trans hs1⟩⟩
        | ok ty' sty st1 =>
          dsimp only
          obtain ⟨hi1, hs1, hty'Ok, hstyOk, hfrTy', hfrSty, hAnnTy0, hlpTy', hinfTy', hsimTy⟩ := h1.1 ty' sty st1 hr1
          have hs01 := hs0.trans hs1
          rw [hs0.limEq] at hty'Ok hstyOk hinfTy'
          rw [htyOExp] at hAnnTy0
          have hes := nbeEnsureSort_sound (fuel := fuel) htl htc hdLe hi1 (hs01.limEq.trans hlim)
            (hs01.limEq ▸ hstyOk) (nbEFrame_wscopedB hfrSty)
          cases hr2 : nbeEnsureSort fuel taskCtx curDepth sty st1 with
          | mk uOpt st2 =>
            rw [hr2] at hes; dsimp only at hes ⊢
            have hs02 := hs01.trans hes.2.1.toStateStep
            cases uOpt with
            | none =>
              exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbELamTeleRes.err.inj h; exact ⟨hes.1, hs02⟩⟩
            | some u =>
              dsimp only
              have hredU : Red (envAt st.taskLimit) curDepth (expandLets st1.lets sty.toExpr) (.sort u) := by
                have hr := hes.2.2 u rfl; rwa [hs01.limEq] at hr
              have hifv := NbEWorkerState.internFVarS_spec hes.1 curDepth hty'Ok.1
              cases hr2a : st2.internFVarS curDepth ty' with
              | mk fv st2a =>
                rw [hr2a] at hifv; dsimp only at hifv ⊢
                obtain ⟨hfvW, hfvTo, hi2a, hs2a⟩ := hifv
                have hs02a := hs02.trans hs2a
                have hs12a := hes.2.1.toStateStep.trans hs2a
                have hty'Exp2a : expandLets st2a.lets ty'.toExpr = expandLets st1.lets ty'.toExpr :=
                  hs12a.expandEq hi1 hi2a hty'Ok.2.1
                have hnoneCur : st2a.lets.getVal? curDepth = none := by
                  unfold NbELetStore.getVal?
                  rw [ite_eq_left (show Nat.blt curDepth nbeLetFVarBase = true from Nat.ble_eq_true_of_le hcurLt)]
                have hfvExp : expandLets st2a.lets fv.toExpr = .fvar curDepth (expandLets st1.lets ty'.toExpr) := by
                  rw [hfvTo, expandLets_fvar_of_getVal_none st2a.lets hnoneCur, hty'Exp2a]
                have hfvBel : fv.toExpr.letsBelow st2a.lets.count.toNat := by
                  rw [hfvTo]; exact ⟨fun h => absurd h (by omega), hty'Ok.2.1.mono hs12a.letsExt.countLe⟩
                have hfvOk : NbEExprOk (envAt st2a.taskLimit) st2a.lets fv :=
                  ⟨hfvW, hfvBel, by rw [hs02a.limEq, hfvExp]; exact hty'Ok.2.2⟩
                have hfvFr : NbEFrame (curDepth + 1) (.fvar curDepth (expandLets st1.lets ty'.toExpr)) :=
                  ⟨by simp only [Expr.WScoped]; exact ⟨Nat.lt_succ_self curDepth, hfrTy'.1⟩, rfl,
                   fun l hl => by
                     simp only [Expr.fvarLeaves, List.mem_cons] at hl
                     rcases hl with rfl | hm; exact hfrTy'.2.1; exact hfrTy'.2.2 l hm⟩
                have hfvB0 : fv.toExpr.bvarBound = 0 := by rw [hfvTo]; rfl
                let fvsRev' := fv :: fvsRev
                have hfvsExp' : fvsRev'.map (fun s => expandLets st2a.lets s.toExpr) =
                    .fvar curDepth (expandLets st1.lets ty'.toExpr) :: fvsExp := by
                  simp only [fvsRev', List.map_cons, hfvExp]
                  congr 1; apply List.map_congr_left
                  intro s hs; exact hs02a.expandEq hinv hi2a (hfvs s hs).1.2.1
                have hchain' : IsFvarChain startDepth (fvsRev'.map (fun s => expandLets st2a.lets s.toExpr)) := by
                  rw [hfvsExp']; exact ⟨⟨expandLets st1.lets ty'.toExpr, by rw [List.length_map, hlenK]⟩, hchain⟩
                have hlen' : fvsRev'.length = k + 1 := by simp [fvsRev', hlenK]
                have hfvs' : ∀ s ∈ fvsRev', NbEExprOk (envAt st2a.taskLimit) st2a.lets s ∧
                    NbEFrame (startDepth + (k + 1)) (expandLets st2a.lets s.toExpr) ∧ s.toExpr.bvarBound = 0 := by
                  intro s hs; rcases List.mem_cons.mp hs with rfl | hm
                  · exact ⟨hfvOk, by rw [hfvExp, ← Nat.add_assoc]; exact hfvFr, hfvB0⟩
                  · refine ⟨hs02a.exprOk hinv hi2a (hfvs s hm).1, ?_, (hfvs s hm).2.2⟩
                    rw [hs02a.expandEq hinv hi2a (hfvs s hm).1.2.1, ← Nat.add_assoc]
                    exact ⟨(hfvs s hm).2.1.1.mono (Nat.le_succ _), (hfvs s hm).2.1.2⟩
                have hbodyOpenEq :
                    (expandLets st2a.lets body.toExpr).instantiateList
                      (fvsRev'.map (fun s => expandLets st2a.lets s.toExpr)) 0 =
                    bodyOpenE.instantiate1 (.fvar curDepth (expandLets st1.lets ty'.toExpr)) 0 := by
                  rw [hs02a.expandEq hinv hi2a heBel.2, hfvsExp', Expr.instantiateList_cons]
                have hfrBo : NbEFrame (curDepth + 1) (bodyOpenE.instantiate1 (.fvar curDepth (expandLets st1.lets ty'.toExpr)) 0) :=
                  ⟨Expr.WScoped.instantiate1_gen hfvFr.1 0
                     (Expr.WScoped.of_wscopedB (wscopedB_mono (Nat.le_succ _) (Expr.WScoped.to_wscopedB hwO.2))),
                   lbb_inst1_u rfl hlbO.2,
                   fun l hl => by
                     rcases Expr.fvarLeaves_instantiate1 _ 0 hl with hm | hm
                     · exact hlO l (by simp [Expr.fvarLeaves, hm])
                     · exact hfvFr.2.2 l hm⟩
                have hfvrFv : NbEFVarTypesRes (envAt st.taskLimit) (.fvar curDepth (expandLets st1.lets ty'.toExpr)) :=
                  fun l hl => by
                    simp only [Expr.fvarLeaves, List.mem_cons] at hl
                    rcases hl with rfl | hm
                    · exact hty'Ok.2.2
                    · exact nbEFVarTypesRes_of_constsResolve hty'Ok.2.2 l hm
                have hfvrBo : NbEFVarTypesRes (envAt st.taskLimit)
                    (bodyOpenE.instantiate1 (.fvar curDepth (expandLets st1.lets ty'.toExpr)) 0) :=
                  fun l hl => by
                    rcases Expr.fvarLeaves_instantiate1 _ 0 hl with hm | hm
                    · exact hfvrO l (by simp [Expr.fvarLeaves, hm])
                    · exact hfvrFv l hm
                have hlpBo : (bodyOpenE.instantiate1 (.fvar curDepth (expandLets st1.lets ty'.toExpr)) 0).allLevelParamsDefined lps = true :=
                  allLevelParamsDefined_instantiate1_gen (by simpa [Expr.allLevelParamsDefined] using hlpTy') 0 hlpO.1.2
                -- Shared `tyAbs` builder for both recursive `.lam` and leaf body branches
                let tySimple :=
                  !HExpr.hasBLP ty && !HExpr.hasLet ty &&
                  Nat.ble (HExpr.bvarBound ty) k && HExpr.fvarBoundLe startDepth ty
                have htyAbsSpec : ∀ (stX : NbEWorkerState),
                    NbEWorkerInv ctxF envAt lps stX → NbEStateStep st1 stX →
                    let r := if tySimple then ⟨ty, stX⟩ else stX.abstractRangeS ty' startDepth k 0
                    r.val.Wf ∧ r.val.toExpr.letsBelow r.st.lets.count.toNat ∧
                    expandLets r.st.lets r.val.toExpr = (expandLets st1.lets ty'.toExpr).abstractRange startDepth k 0 ∧
                    (expandLets r.st.lets r.val.toExpr).constsResolve (envAt st.taskLimit) = true ∧
                    (expandLets r.st.lets r.val.toExpr).wscopedB startDepth = true ∧
                    NbEWorkerInv ctxF envAt lps r.st ∧ NbEStateStep stX r.st := by
                  intro stX hiX hs1X
                  have hs0X := hs01.trans hs1X
                  by_cases hts : tySimple = true
                  · rw [ite_eq_left hts]; dsimp only
                    simp only [tySimple, Bool.and_eq_true, Bool.not_eq_true'] at hts
                    have hblpTy : exprHasBLP ty.toExpr = false := by rw [← htyW.hasBLP_eq]; exact hts.1.1.1
                    have hletTy : (exprMetaFO ty.toExpr).hasLet = false := by rw [← htyW.hasLet_eq]; exact hts.1.1.2
                    have hbbTy : ty.toExpr.bvarBound ≤ k := by rw [← htyW.bvarBound_eq]; exact Nat.le_of_ble_eq_true hts.1.2
                    have hfvTy : fvarBoundDeep ty.toExpr ≤ startDepth := fvarBoundDeep_le_of_fvarBoundLe_u htyW hts.2
                    have hnoLetTy : hHasNoLetFVar ty = true := by
                      unfold hHasNoLetFVar; rw [htyW.fvarBound_eq]; exact Nat.ble_eq_true_of_le (by omega)
                    have htyNoExp : expandLets st.lets ty.toExpr = ty.toExpr :=
                      expandLets_of_hHasNoLetFVar st.lets htyW hnoLetTy
                    have hfvsNoBL : ∀ s ∈ fvsRev, exprHasBLP s.toExpr = false ∧ (exprMetaFO s.toExpr).hasLet = false := by
                      have hgo : ∀ {xs : List (HExpr .anon)},
                          IsFvarChain startDepth (xs.map (fun s => expandLets st.lets s.toExpr)) →
                          ∀ s ∈ xs, exprHasBLP s.toExpr = false ∧ (exprMetaFO s.toExpr).hasLet = false := by
                        intro xs; induction xs with
                        | nil => intro _ _ hm; exact nomatch hm
                        | cons x xr ihx =>
                          rintro ⟨⟨_, hxEq⟩, hxr⟩ s hs
                          rcases List.mem_cons.mp hs with rfl | hm
                          · exact expandLets_eq_fvar_no_blp_let hxEq
                          · exact ihx hxr s hm
                      exact hgo hchain
                    have hblpTyO : exprHasBLP tyOpen.toExpr = false := by
                      rw [htyOTo]
                      exact exprHasBLP_instList_u 0 (fun y hy => by
                        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvsNoBL s hs).1) hblpTy
                    have hletTyO : (exprMetaFO tyOpen.toExpr).hasLet = false := by
                      rw [htyOTo]
                      exact hasLet_instList_u 0 (fun y hy => by
                        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvsNoBL s hs).2) hletTy
                    have hty'Eq : expandLets st1.lets ty'.toExpr = ty.toExpr.instantiateList fvsExp 0 := by
                      have hs' := hsimTy ⟨hblpTyO, hletTyO⟩
                      rw [htyOExp] at hs'; rw [hs']; simp only [tyOpenE, htyNoExp]
                    have habsEq : (expandLets st1.lets ty'.toExpr).abstractRange startDepth k 0 = ty.toExpr := by
                      rw [hty'Eq]
                      have hlenE : fvsExp.length = k := by simp [fvsExp, hlenK]
                      have hr := abstractRange_instantiateList_fvarChain hchain ty.toExpr 0
                        (Nat.le_trans (fvarRange_le_fvarBoundDeep _) hfvTy) (by show ty.toExpr.bvarBound ≤ 0 + fvsExp.length; rw [hlenE]; omega)
                      rwa [hlenE] at hr
                    have htyExpX : expandLets stX.lets ty.toExpr = ty.toExpr :=
                      expandLets_of_hHasNoLetFVar stX.lets htyW hnoLetTy
                    refine ⟨htyW, heBel.1.mono hs0X.letsExt.countLe, by rw [htyExpX, habsEq], ?_, ?_, hiX, .refl _⟩
                    · rw [htyExpX, ← habsEq]; exact constsResolve_abstractRange startDepth k _ 0 hty'Ok.2.2
                    · rw [htyExpX, ← habsEq]; exact wscopedB_abstractRange 0 (nbEFrame_wscopedB hfrTy')
                  · rw [ite_eq_right hts]
                    have hab := NbEWorkerState.abstractRangeS_spec hiX (d := startDepth) (k := k) (ch := 0)
                      hty'Ok.1 (hty'Ok.2.1.mono hs1X.letsExt.countLe)
                    cases hra : stX.abstractRangeS ty' startDepth k 0 with
                    | mk tyAbs stNext =>
                      rw [hra] at hab; dsimp only at hab ⊢
                      obtain ⟨haW, haNo, haExp0, hiN, hsN⟩ := hab
                      have haExp : expandLets stNext.lets tyAbs.toExpr =
                          (expandLets st1.lets ty'.toExpr).abstractRange startDepth k 0 := by
                        rw [haExp0, hs1X.expandEq hi1 hiX hty'Ok.2.1]
                      have haBel : tyAbs.toExpr.letsBelow stNext.lets.count.toNat := by
                        by_cases hk0 : k = 0
                        · subst hk0; unfold NbEWorkerState.abstractRangeS at hra
                          rw [ite_eq_left (Nat.beq_refl 0)] at hra
                          injection hra with h1 h2; subst h1 h2; exact hty'Ok.2.1.mono hs1X.letsExt.countLe
                        · exact (letsBelow_zero_of_hHasNoLetFVar haW (haNo (by omega))).mono (Nat.zero_le _)
                      exact ⟨haW, haBel, haExp,
                        by rw [haExp]; exact constsResolve_abstractRange startDepth k _ 0 hty'Ok.2.2,
                        by rw [haExp]; exact wscopedB_abstractRange 0 (nbEFrame_wscopedB hfrTy'),
                        hiN, hsN⟩
                -- Shared leaf-body branch (non-`.lam` `body`)
                have hleafBranch :
                    let leafBody : NbELamTeleRes :=
                      let ⟨bOpen, st2b⟩ := st2a.instListClosedS body fvsRev' 0
                      match nbeInferUnann fuel taskCtx tLim lps baseDepth (curDepth + 1) bOpen st2b with
                      | .err st3 => .err st3
                      | .ok bt st3 =>
                        let (pwOpt, st4) := nbeTypeSortPW fuel taskCtx (curDepth + 1) bt st3
                        match pwOpt with
                        | none => .err st4
                        | some pw =>
                          if pwParamsDefinedFO lps pw then
                            let ⟨btAbs, st5⟩ := st4.abstractRangeS bt startDepth (k + 1) 0
                            let ⟨tyAbs, st6⟩ :=
                              if tySimple then ⟨ty, st5⟩ else st5.abstractRangeS ty' startDepth k 0
                            let ⟨res, st7⟩ := st6.internForallES tyAbs btAbs { mb with pw }
                            .ok res pw st7
                          else .err st4
                    (∀ res pw st', leafBody = .ok res pw st' →
                      NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
                      NbEExprOk (envAt st.taskLimit) st'.lets res ∧
                      (expandLets st'.lets res.toExpr).wscopedB startDepth = true ∧
                      pw.paramsDefined lps = true ∧
                      ∃ ea tyOut, Annot (startDepth + k)
                          ((expandLets st.lets (HExpr.lam hh mm ty body mb).toExpr).instantiateList fvsExp 0) ea ∧
                        ea.constsResolve (envAt st.taskLimit) = true ∧
                        ea.allLevelParamsDefined lps = true ∧
                        ea.lamPw = some pw ∧
                        Infer (envAt st.taskLimit) .full (startDepth + k) ea tyOut ∧
                        expandLets st'.lets res.toExpr = tyOut.abstractRange startDepth k 0) ∧
                    (∀ st', leafBody = .err st' → NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st') := by
                  dsimp only
                  have hfvs'C0 : ∀ s ∈ fvsRev', s.Wf ∧ s.toExpr.bvarBound = 0 :=
                    fun s hs => ⟨(hfvs' s hs).1.1, (hfvs' s hs).2.2⟩
                  have hilB := NbEWorkerState.instListClosedS_spec hi2a (d := 0) hbodyW hfvs'C0
                  cases hr2b : st2a.instListClosedS body fvsRev' 0 with
                  | mk bOpen st2b =>
                    rw [hr2b] at hilB; dsimp only at hilB ⊢
                    obtain ⟨hboW, hboTo, hi2b, hs2b⟩ := hilB
                    have hs02b := hs02a.trans hs2b
                    have hboBel : bOpen.toExpr.letsBelow st2b.lets.count.toNat := by
                      rw [hboTo]
                      exact instantiateList_letsBelow
                        (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs' s hs).1.2.1.mono hs2b.letsExt.countLe)
                        (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs' s hs).2.2)
                        0 (heBel.2.mono hs02b.letsExt.countLe)
                    have hboExp : expandLets st2b.lets bOpen.toExpr =
                        bodyOpenE.instantiate1 (.fvar curDepth (expandLets st1.lets ty'.toExpr)) 0 := by
                      rw [hboTo, expandLets_instList_closed_u hi2b.letsInv
                            (fun s hs => ⟨(hfvs' s hs).1.2.1.mono hs2b.letsExt.countLe, (hfvs' s hs).2.2⟩),
                          hs2b.expandEq hi2a hi2b (heBel.2.mono hs02a.letsExt.countLe)]
                      have hmeq : fvsRev'.map (fun s => expandLets st2b.lets s.toExpr) =
                          fvsRev'.map (fun s => expandLets st2a.lets s.toExpr) := by
                        apply List.map_congr_left
                        intro s hs; exact hs2b.expandEq hi2a hi2b (hfvs' s hs).1.2.1
                      rw [hmeq, hbodyOpenEq]
                    have hboIn : NbEUnannInOk (envAt st2b.taskLimit) lps st2b.lets bOpen :=
                      ⟨hboW, hboBel, by rw [hs02b.limEq, hboExp]; exact hfvrBo, by rw [hboExp]; exact hlpBo⟩
                    have hinfB := ih.inferUnann baseDepth (curDepth + 1) bOpen st2b (by omega) hi2b
                      (hs02b.limEq.trans hlim) hboIn (by rw [hboExp]; exact hfrBo)
                    cases hr3 : nbeInferUnann fuel taskCtx tLim lps baseDepth (curDepth + 1) bOpen st2b with
                    | err st3 =>
                      dsimp only; obtain ⟨hi3, hs3⟩ := hinfB.2 st3 hr3
                      exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbELamTeleRes.err.inj h; exact ⟨hi3, hs02b.trans hs3⟩⟩
                    | ok bt st3 =>
                      dsimp only
                      obtain ⟨hi3, hs3, hbtOk, hfrBt, eaB, hAnnB, hcrB, hlpB, hinfEaB, _⟩ := hinfB.1 bt st3 hr3
                      have hs03 := hs02b.trans hs3
                      rw [hs02b.limEq] at hbtOk hcrB hinfEaB; rw [hboExp] at hAnnB
                      have hpw := nbeTypeSortPW_sound (fuel := fuel) htl htc (by omega) hi3
                        (hs03.limEq.trans hlim) (hs03.limEq ▸ hbtOk) (nbEFrame_wscopedB hfrBt)
                      cases hr4 : nbeTypeSortPW fuel taskCtx (curDepth + 1) bt st3 with
                      | mk pwOpt st4 =>
                        rw [hr4] at hpw; dsimp only at hpw ⊢
                        have hs04 := hs03.trans hpw.2.1.toStateStep
                        have hs14 := hs12a.trans (hs2b.trans (hs3.trans hpw.2.1.toStateStep))
                        cases pwOpt with
                        | none =>
                          exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbELamTeleRes.err.inj h; exact ⟨hpw.1, hs04⟩⟩
                        | some pw =>
                          dsimp only
                          by_cases hpd : pwParamsDefinedFO lps pw = true
                          · rw [ite_eq_left hpd]
                            have hpwDef : pw.paramsDefined lps = true := by rw [← pwParamsDefinedFO_eq lps pw]; exact hpd
                            have hcert0 := hpw.2.2 pw rfl
                            have hcert : NbEPwCert (envAt st.taskLimit) (curDepth + 1)
                                (expandLets st3.lets bt.toExpr) pw := by
                              rw [hs03.limEq] at hcert0; exact hcert0
                            have habBt := NbEWorkerState.abstractRangeS_spec hpw.1 (d := startDepth) (k := k + 1) (ch := 0)
                              hbtOk.1 (hpw.2.1.letsEq ▸ hbtOk.2.1)
                            cases hr5 : st4.abstractRangeS bt startDepth (k + 1) 0 with
                            | mk btAbs st5 =>
                              rw [hr5] at habBt; dsimp only at habBt ⊢
                              obtain ⟨hbtAW, hbtANo0, hbtAExp0, hi5, hs5⟩ := habBt
                              have hbtANo := hbtANo0 (Nat.succ_pos k)
                              have hbtABel : btAbs.toExpr.letsBelow st5.lets.count.toNat :=
                                (letsBelow_zero_of_hHasNoLetFVar hbtAW hbtANo).mono (Nat.zero_le _)
                              have hbtAExp : expandLets st5.lets btAbs.toExpr =
                                  (expandLets st3.lets bt.toExpr).abstractRange startDepth (k + 1) 0 := by
                                rw [hbtAExp0, hpw.2.1.letsEq]
                              have htyA := htyAbsSpec st5 hi5 (hs14.trans hs5)
                              cases hr6 : (if tySimple then ⟨ty, st5⟩ else st5.abstractRangeS ty' startDepth k 0) with
                              | mk tyAbs st6 =>
                                rw [hr6] at htyA; dsimp only at htyA ⊢
                                obtain ⟨htyAW, htyABel, htyAExp, htyACr, htyAWs, hi6, hs6⟩ := htyA
                                have hbtAExp6 : expandLets st6.lets btAbs.toExpr =
                                    (expandLets st3.lets bt.toExpr).abstractRange startDepth (k + 1) 0 := by
                                  rw [hs6.expandEq hi5 hi6 hbtABel, hbtAExp]
                                have hif := NbEWorkerState.internForallES_spec hi6 htyAW hbtAW { mb with pw }
                                cases hr7 : st6.internForallES tyAbs btAbs { mb with pw } with
                                | mk res st7 =>
                                  rw [hr7] at hif; dsimp only at hif ⊢
                                  obtain ⟨hresW, hresTo, hi7, hs7⟩ := hif
                                  have hs07 := hs04.trans (hs5.trans (hs6.trans hs7))
                                  have hresBel : res.toExpr.letsBelow st7.lets.count.toNat := by
                                    rw [hresTo]; exact ⟨htyABel.mono hs7.letsExt.countLe,
                                      (hbtABel.mono hs6.letsExt.countLe).mono hs7.letsExt.countLe⟩
                                  have hresExp : expandLets st7.lets res.toExpr =
                                      Expr.forallE ((expandLets st1.lets ty'.toExpr).abstractRange startDepth k 0)
                                        ((expandLets st3.lets bt.toExpr).abstractRange startDepth (k + 1) 0)
                                        { mb with pw } := by
                                    rw [hresTo, expandLets_forallE, hs7.expandEq hi6 hi7 htyABel,
                                        hs7.expandEq hi6 hi7 (hbtABel.mono hs6.letsExt.countLe), htyAExp, hbtAExp6]
                                  have hfrEaB := annot_frame hAnnB hfrBo
                                  have hroundEaB := abstract1_instantiate1_of_leavesSub hwO.2 hfrTy'.1 hfrEaB.1.2.1 hfrEaB.2
                                  let eaOut := Expr.lam (expandLets st1.lets ty'.toExpr) (eaB.abstract1 curDepth 0) { mb with pw }
                                  let tyOut := Expr.forallE (expandLets st1.lets ty'.toExpr)
                                    ((expandLets st3.lets bt.toExpr).abstract1 curDepth 0) { mb with pw }
                                  have hinfOut : Infer (envAt st.taskLimit) .full curDepth eaOut tyOut :=
                                    infer_lam_of_pwProof hinfTy' hredU (hroundEaB.symm ▸ hinfEaB) hcert
                                  have htyOutAbs : expandLets st7.lets res.toExpr = tyOut.abstractRange startDepth k 0 := by
                                    rw [hresExp]; simp only [tyOut, Expr.abstractRange]
                                    congr 1; exact abstractRange_succ _ startDepth k 0
                                  exact ⟨fun res' pw' st' h => by
                                    obtain ⟨rfl, rfl, rfl⟩ := NbELamTeleRes.ok.inj h
                                    refine ⟨hi7, hs07, ⟨hresW, hresBel, ?_⟩, ?_, hpwDef, eaOut, tyOut,
                                      by rw [heOpenSplit]; exact .lam hAnnTy0 hAnnB,
                                      by simp only [eaOut, Expr.constsResolve, Bool.and_eq_true]; exact ⟨hty'Ok.2.2, constsResolve_abstract1 curDepth _ 0 hcrB⟩,
                                      by simp only [eaOut, Expr.allLevelParamsDefined, Bool.and_eq_true]; exact ⟨⟨hlpTy', allLevelParamsDefined_abstract1 0 hlpB⟩, hpwDef⟩,
                                      rfl, hinfOut, htyOutAbs⟩
                                    · rw [hresExp]; simp only [Expr.constsResolve, Bool.and_eq_true]
                                      exact ⟨htyAExp ▸ htyACr, constsResolve_abstractRange startDepth (k + 1) _ 0 hbtOk.2.2⟩
                                    · rw [hresExp]; simp only [Expr.wscopedB, Bool.and_eq_true]
                                      exact ⟨htyAExp ▸ htyAWs, wscopedB_abstractRange 0 (by rw [← Nat.add_assoc]; exact nbEFrame_wscopedB hfrBt)⟩,
                                    fun _ h => nomatch h⟩
                          · rw [ite_eq_right hpd]
                            exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbELamTeleRes.err.inj h; exact ⟨hpw.1, hs04⟩⟩
                cases body with
                | lam hb1 mb1 bDom bBody bBm =>
                  dsimp only
                  have hrec := ih.inferUnannLamTele baseDepth startDepth (k + 1) (.lam hb1 mb1 bDom bBody bBm)
                    fvsRev' st2a (by omega) hi2a (hs02a.limEq.trans hlim)
                    hbodyW (heBel.2.mono hs02a.letsExt.countLe) hchain' hlen' hfvs'
                    (by rw [hbodyOpenEq, ← Nat.add_assoc]; exact hfrBo)
                    (by rw [hs02a.limEq, hbodyOpenEq]; exact hfvrBo)
                    (by rw [hbodyOpenEq]; exact hlpBo)
                  cases hr3 : nbeInferUnannLamTele fuel taskCtx tLim lps baseDepth startDepth (k + 1)
                      (.lam hb1 mb1 bDom bBody bBm) fvsRev' st2a with
                  | err st3 =>
                    dsimp only; obtain ⟨hi3, hs3⟩ := hrec.2 st3 hr3
                    exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbELamTeleRes.err.inj h; exact ⟨hi3, hs02a.trans hs3⟩⟩
                  | ok resBody pw st3 =>
                    dsimp only
                    obtain ⟨hi3, hs3, hrbOk, hrbWs, hpwDef, eaB, tyB, hAnnB, hcrB, hlpB, hlpwB, hinfB, hrbEq⟩ :=
                      hrec.1 resBody pw st3 hr3
                    have hs03 := hs02a.trans hs3
                    rw [hs02a.limEq] at hrbOk hcrB
                    rw [hs02a.limEq, ← Nat.add_assoc] at hinfB
                    rw [hbodyOpenEq, ← Nat.add_assoc] at hAnnB
                    have htyA := htyAbsSpec st3 hi3 (hs12a.trans hs3)
                    cases hr4 : (if tySimple then ⟨ty, st3⟩ else st3.abstractRangeS ty' startDepth k 0) with
                    | mk tyAbs st4 =>
                      rw [hr4] at htyA; dsimp only at htyA ⊢
                      obtain ⟨htyAW, htyABel, htyAExp, htyACr, htyAWs, hi4, hs4⟩ := htyA
                      have hrbExp4 : expandLets st4.lets resBody.toExpr = tyB.abstractRange startDepth (k + 1) 0 := by
                        rw [hs4.expandEq hi3 hi4 hrbOk.2.1, hrbEq]
                      have hif := NbEWorkerState.internForallES_spec hi4 htyAW hrbOk.1 { mb with pw }
                      cases hr5 : st4.internForallES tyAbs resBody { mb with pw } with
                      | mk res st5 =>
                        rw [hr5] at hif; dsimp only at hif ⊢
                        obtain ⟨hresW, hresTo, hi5, hs5⟩ := hif
                        have hs05 := hs03.trans (hs4.trans hs5)
                        have hresBel : res.toExpr.letsBelow st5.lets.count.toNat := by
                          rw [hresTo]; exact ⟨htyABel.mono hs5.letsExt.countLe,
                            (hrbOk.2.1.mono hs4.letsExt.countLe).mono hs5.letsExt.countLe⟩
                        have hresExp : expandLets st5.lets res.toExpr =
                            Expr.forallE ((expandLets st1.lets ty'.toExpr).abstractRange startDepth k 0)
                              (tyB.abstractRange startDepth (k + 1) 0) { mb with pw } := by
                          rw [hresTo, expandLets_forallE, hs5.expandEq hi4 hi5 htyABel,
                              hs5.expandEq hi4 hi5 (hrbOk.2.1.mono hs4.letsExt.countLe), htyAExp, hrbExp4]
                        have hfrEaB := annot_frame hAnnB hfrBo
                        have hroundEaB := abstract1_instantiate1_of_leavesSub hwO.2 hfrTy'.1 hfrEaB.1.2.1 hfrEaB.2
                        let eaOut := Expr.lam (expandLets st1.lets ty'.toExpr) (eaB.abstract1 curDepth 0) { mb with pw }
                        let tyOut := Expr.forallE (expandLets st1.lets ty'.toExpr) (tyB.abstract1 curDepth 0) { mb with pw }
                        have habLPw : (eaB.abstract1 curDepth 0).lamPw = some pw := by
                          rw [abstract1_lamPw, hlpwB]
                        have hinfOut : Infer (envAt st.taskLimit) .full curDepth eaOut tyOut :=
                          .lam (btt := .bvar 0) (v := .zero) (fun _ => hinfTy') (fun _ => hredU)
                            (hroundEaB.symm ▸ hinfB)
                            (fun pw' h => by rw [habLPw] at h; exact Option.some.inj h)
                            (fun h => by rw [habLPw] at h; exact nomatch h)
                            (fun h => by rw [habLPw] at h; exact nomatch h)
                            (fun h => by rw [habLPw] at h; exact nomatch h)
                        have htyOutAbs : expandLets st5.lets res.toExpr = tyOut.abstractRange startDepth k 0 := by
                          rw [hresExp]; simp only [tyOut, Expr.abstractRange]
                          congr 1; exact abstractRange_succ _ startDepth k 0
                        exact ⟨fun res' pw' st' h => by
                          obtain ⟨rfl, rfl, rfl⟩ := NbELamTeleRes.ok.inj h
                          refine ⟨hi5, hs05, ⟨hresW, hresBel, ?_⟩, ?_, hpwDef, eaOut, tyOut,
                            by rw [heOpenSplit]; exact .lam hAnnTy0 hAnnB,
                            by simp only [eaOut, Expr.constsResolve, Bool.and_eq_true]; exact ⟨hty'Ok.2.2, constsResolve_abstract1 curDepth _ 0 hcrB⟩,
                            by simp only [eaOut, Expr.allLevelParamsDefined, Bool.and_eq_true]; exact ⟨⟨hlpTy', allLevelParamsDefined_abstract1 0 hlpB⟩, hpwDef⟩,
                            rfl, hinfOut, htyOutAbs⟩
                          · rw [hresExp]; simp only [Expr.constsResolve, Bool.and_eq_true]
                            exact ⟨htyAExp ▸ htyACr, by rw [← hrbEq]; exact hrbOk.2.2⟩
                          · rw [hresExp]; simp only [Expr.wscopedB, Bool.and_eq_true]
                            exact ⟨htyAExp ▸ htyAWs, by rw [← hrbEq]; exact hrbWs⟩,
                          fun _ h => nomatch h⟩
                | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | app _ _ _ _
                | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
                  exact hleafBranch

/-! ### 8. `nbeInferUnannAppSpine` -/

private theorem nbeInferUnannAppSpine_succ (ctx : FinalHEnv .anon) (tLim : Nat) (lps : List LevelParam)
    (baseDepth depth : Nat) (tySpine : HExpr .anon) (cSubsRev args : List (HExpr .anon)) (st : NbEWorkerState) :
    nbeInferUnannAppSpine (fuel + 1) ctx tLim lps baseDepth depth tySpine cSubsRev args st =
    match args with
    | [] =>
      let ⟨v, st0⟩ := st.instListClosedS tySpine cSubsRev 0
      .ok v st0
    | arg :: rest =>
      if !Nat.beq (HExpr.bvarBound arg) 0 then .err st
      else
        match hExprAsForall? tySpine with
        | some p =>
          if !HExpr.hasBLP arg && !HExpr.hasLet arg then
            match nbeInferUnann fuel ctx tLim lps baseDepth depth arg st with
            | .err st1 => .err st1
            | .ok ta st1 =>
              if hEqInstListClosed ta p.ty cSubsRev 0 then
                nbeInferUnannAppSpine fuel ctx tLim lps baseDepth depth
                  p.body (arg :: cSubsRev) rest st1
              else
                let ⟨dom', st1a⟩ := st1.instListClosedS p.ty cSubsRev 0
                match nbeDefEq fuel ctx depth true ta dom' st1a with
                | .err st2 => .err st2
                | .ok false st2 => .err st2
                | .ok true st2 =>
                  nbeInferUnannAppSpine fuel ctx tLim lps baseDepth depth
                    p.body (arg :: cSubsRev) rest st2
          else if Nat.beq (HExpr.bvarBound p.body) 0 || !hHasBVarAt 0 p.body then
            match arg with
            | .lam _ _ _ _ _ | .letE _ _ _ _ _ _ =>
              let ⟨dom', st0⟩ := st.instListClosedS p.ty cSubsRev 0
              match nbeCheckUnann fuel ctx tLim lps false depth depth arg dom' st0 with
              | .err st1 => .err st1
              | .ok _ st1 =>
                nbeInferUnannAppSpine fuel ctx tLim lps baseDepth depth
                  p.body (HExpr.mkSort .zero :: cSubsRev) rest st1
            | _ =>
              if arg.hasLet then
                let ⟨dom', st0⟩ := st.instListClosedS p.ty cSubsRev 0
                match nbeCheckUnann fuel ctx tLim lps false depth depth arg dom' st0 with
                | .err st1 => .err st1
                | .ok _ st1 =>
                  nbeInferUnannAppSpine fuel ctx tLim lps baseDepth depth
                    p.body (HExpr.mkSort .zero :: cSubsRev) rest st1
              else
                match nbeInferUnann fuel ctx tLim lps baseDepth depth arg st with
                | .err st1 => .err st1
                | .ok ta st1 =>
                  if hEqInstListClosed ta p.ty cSubsRev 0 then
                    nbeInferUnannAppSpine fuel ctx tLim lps baseDepth depth
                      p.body (HExpr.mkSort .zero :: cSubsRev) rest st1
                  else
                    let ⟨dom', st1a⟩ := st1.instListClosedS p.ty cSubsRev 0
                    match nbeDefEq fuel ctx depth true ta dom' st1a with
                    | .err st2 => .err st2
                    | .ok false st2 => .err st2
                    | .ok true st2 =>
                      nbeInferUnannAppSpine fuel ctx tLim lps baseDepth depth
                        p.body (HExpr.mkSort .zero :: cSubsRev) rest st2
          else
            match nbeAnnotInferUnann fuel ctx tLim lps baseDepth depth arg st with
            | .err st1 => .err st1
            | .ok arg' ta st1 =>
              if hEqInstListClosed ta p.ty cSubsRev 0 then
                nbeInferUnannAppSpine fuel ctx tLim lps baseDepth depth
                  p.body (arg' :: cSubsRev) rest st1
              else
                let ⟨dom', st1a⟩ := st1.instListClosedS p.ty cSubsRev 0
                match nbeDefEq fuel ctx depth true ta dom' st1a with
                | .err st2 => .err st2
                | .ok false st2 => .err st2
                | .ok true st2 =>
                  nbeInferUnannAppSpine fuel ctx tLim lps baseDepth depth
                    p.body (arg' :: cSubsRev) rest st2
        | none =>
          let ⟨sp', st0⟩ := st.instListClosedS tySpine cSubsRev 0
          match nbeWhnf fuel ctx depth sp' st0 with
          | .err st1 => .err st1
          | .ok wf st1 =>
            match hExprAsForall? wf with
            | none => .err st1
            | some _ =>
              nbeInferUnannAppSpine fuel ctx tLim lps baseDepth depth wf [] (arg :: rest) st1 := rfl

theorem step_nbeInferUnannAppSpine
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (ih : NbEUnannSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ baseDepth d fnRaw fnEA tySpine cSubsRev args st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st → st.taskLimit = UInt32.ofNat tLim →
      NbEExprOk (envAt st.taskLimit) st.lets tySpine →
      (∀ s ∈ cSubsRev, NbEExprOk (envAt st.taskLimit) st.lets s ∧
        NbEFrame d (expandLets st.lets s.toExpr) ∧ s.toExpr.bvarBound = 0) →
      (∀ a ∈ args, NbEUnannInOk (envAt st.taskLimit) lps st.lets a ∧
        NbEFrame d (expandLets st.lets a.toExpr)) →
      NbEFrame d fnRaw →
      Annot d fnRaw fnEA →
      fnEA.constsResolve (envAt st.taskLimit) = true →
      fnEA.allLevelParamsDefined lps = true →
      (∃ fnTy, Infer (envAt st.taskLimit) .full d fnEA fnTy ∧
        Red (envAt st.taskLimit) d fnTy
          ((expandLets st.lets tySpine.toExpr).instantiateList
            (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0) ∧
        (args = [] → fnTy = (expandLets st.lets tySpine.toExpr).instantiateList
          (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0)) →
      (∀ retTy st', nbeInferUnannAppSpine (fuel + 1) taskCtx tLim lps baseDepth d tySpine cSubsRev args st = .ok retTy st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
        NbEExprOk (envAt st.taskLimit) st'.lets retTy ∧
        NbEFrame d (expandLets st'.lets retTy.toExpr) ∧
        ∃ argsEA,
          ListRel (fun a ea =>
            Annot d (expandLets st.lets a.toExpr) ea ∧
            ea.constsResolve (envAt st.taskLimit) = true ∧
            ea.allLevelParamsDefined lps = true ∧
            (exprHasBLP a.toExpr = false ∧ (exprMetaFO a.toExpr).hasLet = false →
              ea = expandLets st.lets a.toExpr)) args argsEA ∧
          Infer (envAt st.taskLimit) .full d (Expr.mkAppN fnEA argsEA) (expandLets st'.lets retTy.toExpr)) ∧
      (∀ st', nbeInferUnannAppSpine (fuel + 1) taskCtx tLim lps baseDepth d tySpine cSubsRev args st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st') := by
  intro baseDepth d fnRaw fnEA tySpine cSubsRev args st hdLe hinv hlim htyOk hsubs hargs
    hfrFnRaw hAnnFn hcrFn hlpFn ⟨fnTy, hinfFn, hredSp, hnilEq⟩
  have htc' := htc st hlim
  have hfrFnEA := (annot_frame hAnnFn hfrFnRaw).1
  have hfrSp : NbEFrame d ((expandLets st.lets tySpine.toExpr).instantiateList
      (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0) :=
    (rules_red_fl htc'.envWF hredSp (rules_infer_fl htc'.envWF hinfFn hfrFnEA).1).1
  have hcrSp : ((expandLets st.lets tySpine.toExpr).instantiateList
      (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0).constsResolve (envAt st.taskLimit) = true :=
    constsResolve_instantiateList _ _ 0 htyOk.2.2
      (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).1.2.2)
  have hsubsC0 : ∀ s ∈ cSubsRev, s.Wf ∧ s.toExpr.bvarBound = 0 := fun s hs => ⟨(hsubs s hs).1.1, (hsubs s hs).2.2⟩
  rw [nbeInferUnannAppSpine_succ]; dsimp only
  cases args with
  | nil =>
    dsimp only
    have hil := NbEWorkerState.instListClosedS_spec hinv (d := 0) htyOk.1 hsubsC0
    cases hr0 : st.instListClosedS tySpine cSubsRev 0 with
    | mk v st0 =>
      rw [hr0] at hil; dsimp only at hil ⊢
      obtain ⟨hvW, hvTo, hi0, hs0⟩ := hil
      have hvBel : v.toExpr.letsBelow st0.lets.count.toNat := by
        rw [hvTo]
        exact instantiateList_letsBelow
          (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).1.2.1.mono hs0.letsExt.countLe)
          (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).2.2)
          0 (htyOk.2.1.mono hs0.letsExt.countLe)
      have hvExp : expandLets st0.lets v.toExpr =
          (expandLets st.lets tySpine.toExpr).instantiateList
            (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0 := by
        rw [hvTo, expandLets_instList_closed_u hi0.letsInv
              (fun s hs => ⟨(hsubs s hs).1.2.1.mono hs0.letsExt.countLe, (hsubs s hs).2.2⟩),
            hs0.expandEq hinv hi0 htyOk.2.1]
        congr 1; apply List.map_congr_left
        intro s hs; exact hs0.expandEq hinv hi0 (hsubs s hs).1.2.1
      have hfnEq := hnilEq rfl
      exact ⟨fun retTy st' h => by
        obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
        exact ⟨hi0, hs0, ⟨hvW, hvBel, by rw [hvExp]; exact hcrSp⟩, by rw [hvExp]; exact hfrSp,
          [], .nil, by rw [hvExp, ← hfnEq]; exact hinfFn⟩,
        fun _ h => nomatch h⟩
  | cons arg rest =>
    dsimp only
    by_cases hbv0 : (!Nat.beq (HExpr.bvarBound arg) 0) = true
    · rw [ite_eq_left hbv0]
      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hinv, .refl _⟩⟩
    · rw [ite_eq_right hbv0]
      have hargIn : NbEUnannInOk (envAt st.taskLimit) lps st.lets arg := (hargs arg (List.mem_cons_self ..)).1
      have hfrArg : NbEFrame d (expandLets st.lets arg.toExpr) := (hargs arg (List.mem_cons_self ..)).2
      have hrestIn : ∀ a ∈ rest, NbEUnannInOk (envAt st.taskLimit) lps st.lets a ∧
          NbEFrame d (expandLets st.lets a.toExpr) := fun a ha => hargs a (List.mem_cons_of_mem _ ha)
      have hargB0 : arg.toExpr.bvarBound = 0 := by
        cases hb : Nat.beq (HExpr.bvarBound arg) 0 with
        | true => exact hargIn.1.bvarBound_eq ▸ Nat.eq_of_beq_eq_true hb
        | false => rw [hb] at hbv0; exact absurd rfl hbv0
      cases hfa : hExprAsForall? tySpine with
      | none =>
        dsimp only
        have hil := NbEWorkerState.instListClosedS_spec hinv (d := 0) htyOk.1 hsubsC0
        cases hr0 : st.instListClosedS tySpine cSubsRev 0 with
        | mk sp' st0 =>
          rw [hr0] at hil; dsimp only at hil ⊢
          obtain ⟨hspW, hspTo, hi0, hs0⟩ := hil
          have hspBel : sp'.toExpr.letsBelow st0.lets.count.toNat := by
            rw [hspTo]
            exact instantiateList_letsBelow
              (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).1.2.1.mono hs0.letsExt.countLe)
              (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).2.2)
              0 (htyOk.2.1.mono hs0.letsExt.countLe)
          have hspExp : expandLets st0.lets sp'.toExpr =
              (expandLets st.lets tySpine.toExpr).instantiateList
                (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0 := by
            rw [hspTo, expandLets_instList_closed_u hi0.letsInv
                  (fun s hs => ⟨(hsubs s hs).1.2.1.mono hs0.letsExt.countLe, (hsubs s hs).2.2⟩),
                hs0.expandEq hinv hi0 htyOk.2.1]
            congr 1; apply List.map_congr_left
            intro s hs; exact hs0.expandEq hinv hi0 (hsubs s hs).1.2.1
          have hspOk0 : NbEExprOk (envAt st0.taskLimit) st0.lets sp' :=
            ⟨hspW, hspBel, by rw [hs0.limEq, hspExp]; exact hcrSp⟩
          have hw := nbeWhnf_sound (fuel := fuel) htl htc hdLe hi0 (hs0.limEq.trans hlim)
            hspOk0 (by rw [hspExp]; exact nbEFrame_wscopedB hfrSp)
          cases hr1 : nbeWhnf fuel taskCtx d sp' st0 with
          | err st1 =>
            dsimp only; obtain ⟨hi1, hs1⟩ := hw.2 st1 hr1
            exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs0.trans hs1.toStateStep⟩⟩
          | ok wf st1 =>
            dsimp only
            obtain ⟨hi1, hs1, hwfOk, _, hredWf⟩ := hw.1 wf st1 hr1
            have hs01 := hs0.trans hs1.toStateStep
            rw [hs0.limEq, hspExp] at hredWf
            cases hExprAsForall? wf with
            | none =>
              exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs01⟩⟩
            | some _ =>
              dsimp only
              have hrec := ih.inferUnannAppSpine baseDepth d fnRaw fnEA wf [] (arg :: rest) st1 hdLe hi1
                (hs01.limEq.trans hlim) (hs1.limEq ▸ hs1.letsEq ▸ hwfOk) (fun _ hm => nomatch hm)
                (fun a ha => ⟨hs01.unannInOk hinv hi1 (hargs a ha).1,
                  by rw [hs01.expandEq hinv hi1 (hargs a ha).1.2.1]; exact (hargs a ha).2⟩)
                hfrFnRaw hAnnFn (hs01.limEq ▸ hcrFn) hlpFn
                ⟨fnTy, hs01.limEq ▸ hinfFn,
                  by rw [hs01.limEq, List.map_nil, Expr.instantiateList_nil, hs1.letsEq]; exact hredSp.trans hredWf,
                  fun h => nomatch h⟩
              refine ⟨fun retTy st' h => ?_, fun st' h => let r := hrec.2 st' h; ⟨r.1, hs01.trans r.2⟩⟩
              obtain ⟨hi', hs', hretOk, hfrRet, argsEA, hrel, hinfApp⟩ := hrec.1 retTy st' h
              rw [hs01.limEq] at hretOk hinfApp
              have hrel0 : ListRel (fun a ea => Annot d (expandLets st.lets a.toExpr) ea ∧
                  ea.constsResolve (envAt st.taskLimit) = true ∧ ea.allLevelParamsDefined lps = true ∧
                  (exprHasBLP a.toExpr = false ∧ (exprMetaFO a.toExpr).hasLet = false →
                    ea = expandLets st.lets a.toExpr)) (arg :: rest) argsEA := by
                have hgo : ∀ {as : List (HExpr .anon)} {eas : List (Expr .anon)},
                    (∀ x ∈ as, x.toExpr.letsBelow st.lets.count.toNat) →
                    ListRel (fun a ea => Annot d (expandLets st1.lets a.toExpr) ea ∧
                      ea.constsResolve (envAt st1.taskLimit) = true ∧ ea.allLevelParamsDefined lps = true ∧
                      (exprHasBLP a.toExpr = false ∧ (exprMetaFO a.toExpr).hasLet = false →
                        ea = expandLets st1.lets a.toExpr)) as eas →
                    ListRel (fun a ea => Annot d (expandLets st.lets a.toExpr) ea ∧
                      ea.constsResolve (envAt st.taskLimit) = true ∧ ea.allLevelParamsDefined lps = true ∧
                      (exprHasBLP a.toExpr = false ∧ (exprMetaFO a.toExpr).hasLet = false →
                        ea = expandLets st.lets a.toExpr)) as eas := by
                  intro as eas hbel hr; induction hr with
                  | nil => exact .nil
                  | cons h1 _ ihR =>
                    have hex := hs01.expandEq hinv hi1 (hbel _ (List.mem_cons_self ..))
                    exact .cons ⟨hex ▸ h1.1, hs01.limEq ▸ h1.2.1, h1.2.2.1, fun hs => hex ▸ h1.2.2.2 hs⟩
                      (ihR (fun x hx => hbel x (List.mem_cons_of_mem _ hx)))
                exact hgo (fun x hx => (hargs x hx).1.2.1) hrel
              exact ⟨hi', hs01.trans hs', hretOk, hfrRet, argsEA, hrel0, hinfApp⟩
      | some p =>
        dsimp only
        obtain ⟨hp1, mp1, htyEq⟩ := hExprAsForall?_eq_some_u hfa
        have hpTyW : p.ty.Wf := (htyEq ▸ htyOk.1).inv_forallE.1
        have hpBodyW : p.body.Wf := (htyEq ▸ htyOk.1).inv_forallE.2
        have htyBelP : p.ty.toExpr.letsBelow st.lets.count.toNat ∧ p.body.toExpr.letsBelow st.lets.count.toNat := by
          have h := htyOk.2.1; rw [htyEq] at h; exact h
        have htyCrP : (expandLets st.lets p.ty.toExpr).constsResolve (envAt st.taskLimit) = true ∧
            (expandLets st.lets p.body.toExpr).constsResolve (envAt st.taskLimit) = true := by
          have h := htyOk.2.2; rw [htyEq, HExpr.toExpr, expandLets_forallE, Expr.constsResolve, Bool.and_eq_true] at h; exact h
        have hspSplit : (expandLets st.lets tySpine.toExpr).instantiateList
              (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0 =
            Expr.forallE
              ((expandLets st.lets p.ty.toExpr).instantiateList (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0)
              ((expandLets st.lets p.body.toExpr).instantiateList (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 1)
              p.bmeta := by
          rw [htyEq, HExpr.toExpr, expandLets_forallE, instantiateList_forallE_u]
        rw [hspSplit] at hredSp hfrSp hcrSp
        simp only [Expr.constsResolve, Bool.and_eq_true] at hcrSp
        obtain ⟨hwSp, hlbSp, hlSp⟩ := hfrSp
        simp only [Expr.WScoped] at hwSp
        simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlbSp
        have hfrDom : NbEFrame d ((expandLets st.lets p.ty.toExpr).instantiateList
            (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0) :=
          ⟨hwSp.1, hlbSp.1, fun l h => hlSp l (by simp [Expr.fvarLeaves, h])⟩
        -- Shared recursive step into `p.body (subH :: cSubsRev) rest`
        have hrecStep :
            ∀ (subH : HExpr .anon) (eaArg : Expr .anon) (st2 : NbEWorkerState),
              NbEWorkerInv ctxF envAt lps st2 → NbEStateStep st st2 →
              Annot d (expandLets st.lets arg.toExpr) eaArg →
              eaArg.constsResolve (envAt st.taskLimit) = true →
              eaArg.allLevelParamsDefined lps = true →
              (exprHasBLP arg.toExpr = false ∧ (exprMetaFO arg.toExpr).hasLet = false →
                eaArg = expandLets st.lets arg.toExpr) →
              NbEExprOk (envAt st2.taskLimit) st2.lets subH →
              NbEFrame d (expandLets st2.lets subH.toExpr) →
              subH.toExpr.bvarBound = 0 →
              Infer (envAt st.taskLimit) .full d (.app fnEA eaArg)
                ((expandLets st2.lets p.body.toExpr).instantiateList
                  ((subH :: cSubsRev).map (fun s => expandLets st2.lets s.toExpr)) 0) →
              (∀ retTy st', nbeInferUnannAppSpine fuel taskCtx tLim lps baseDepth d
                  p.body (subH :: cSubsRev) rest st2 = .ok retTy st' →
                NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
                NbEExprOk (envAt st.taskLimit) st'.lets retTy ∧
                NbEFrame d (expandLets st'.lets retTy.toExpr) ∧
                ∃ argsEA, ListRel (fun a ea => Annot d (expandLets st.lets a.toExpr) ea ∧
                  ea.constsResolve (envAt st.taskLimit) = true ∧ ea.allLevelParamsDefined lps = true ∧
                  (exprHasBLP a.toExpr = false ∧ (exprMetaFO a.toExpr).hasLet = false →
                    ea = expandLets st.lets a.toExpr)) (arg :: rest) argsEA ∧
                  Infer (envAt st.taskLimit) .full d (Expr.mkAppN fnEA argsEA) (expandLets st'.lets retTy.toExpr)) ∧
              (∀ st', nbeInferUnannAppSpine fuel taskCtx tLim lps baseDepth d
                  p.body (subH :: cSubsRev) rest st2 = .err st' →
                NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st') := by
          intro subH eaArg st2 hi2 hs02 hAnnA hcrA hlpA hsimA hsubOk hsubFr hsubB0 hinfApp1
          have hbodyOk2 : NbEExprOk (envAt st2.taskLimit) st2.lets p.body :=
            hs02.exprOk hinv hi2 ⟨hpBodyW, htyBelP.2, htyCrP.2⟩
          have hsubs2 : ∀ s ∈ subH :: cSubsRev, NbEExprOk (envAt st2.taskLimit) st2.lets s ∧
              NbEFrame d (expandLets st2.lets s.toExpr) ∧ s.toExpr.bvarBound = 0 := by
            intro s hs; rcases List.mem_cons.mp hs with rfl | hm
            · exact ⟨hsubOk, hsubFr, hsubB0⟩
            · exact ⟨hs02.exprOk hinv hi2 (hsubs s hm).1,
                by rw [hs02.expandEq hinv hi2 (hsubs s hm).1.2.1]; exact (hsubs s hm).2.1, (hsubs s hm).2.2⟩
          have hrec := ih.inferUnannAppSpine baseDepth d (.app fnRaw (expandLets st.lets arg.toExpr))
            (.app fnEA eaArg) p.body (subH :: cSubsRev) rest st2 hdLe hi2 (hs02.limEq.trans hlim)
            hbodyOk2 hsubs2
            (fun a ha => ⟨hs02.unannInOk hinv hi2 (hrestIn a ha).1,
              by rw [hs02.expandEq hinv hi2 (hrestIn a ha).1.2.1]; exact (hrestIn a ha).2⟩)
            (nbEFrame_app_iff.mpr ⟨hfrFnRaw, hfrArg⟩) (.app hAnnFn hAnnA)
            (by rw [hs02.limEq]; simp only [Expr.constsResolve, Bool.and_eq_true]; exact ⟨hcrFn, hcrA⟩)
            (by simp only [Expr.allLevelParamsDefined, Bool.and_eq_true]; exact ⟨hlpFn, hlpA⟩)
            ⟨_, hs02.limEq ▸ hinfApp1, .refl, fun _ => rfl⟩
          refine ⟨fun retTy st' h => ?_, fun st' h => let r := hrec.2 st' h; ⟨r.1, hs02.trans r.2⟩⟩
          obtain ⟨hi', hs', hretOk, hfrRet, restEA, hrelRest, hinfFull⟩ := hrec.1 retTy st' h
          rw [hs02.limEq] at hretOk hinfFull
          have hrelRest0 : ListRel (fun a ea => Annot d (expandLets st.lets a.toExpr) ea ∧
              ea.constsResolve (envAt st.taskLimit) = true ∧ ea.allLevelParamsDefined lps = true ∧
              (exprHasBLP a.toExpr = false ∧ (exprMetaFO a.toExpr).hasLet = false →
                ea = expandLets st.lets a.toExpr)) rest restEA := by
            have hgo : ∀ {as : List (HExpr .anon)} {eas : List (Expr .anon)},
                (∀ x ∈ as, x.toExpr.letsBelow st.lets.count.toNat) →
                ListRel (fun a ea => Annot d (expandLets st2.lets a.toExpr) ea ∧
                  ea.constsResolve (envAt st2.taskLimit) = true ∧ ea.allLevelParamsDefined lps = true ∧
                  (exprHasBLP a.toExpr = false ∧ (exprMetaFO a.toExpr).hasLet = false →
                    ea = expandLets st2.lets a.toExpr)) as eas →
                ListRel (fun a ea => Annot d (expandLets st.lets a.toExpr) ea ∧
                  ea.constsResolve (envAt st.taskLimit) = true ∧ ea.allLevelParamsDefined lps = true ∧
                  (exprHasBLP a.toExpr = false ∧ (exprMetaFO a.toExpr).hasLet = false →
                    ea = expandLets st.lets a.toExpr)) as eas := by
              intro as eas hbel hr; induction hr with
              | nil => exact .nil
              | cons h1 _ ihR =>
                have hex := hs02.expandEq hinv hi2 (hbel _ (List.mem_cons_self ..))
                exact .cons ⟨hex ▸ h1.1, hs02.limEq ▸ h1.2.1, h1.2.2.1, fun hs => hex ▸ h1.2.2.2 hs⟩
                  (ihR (fun x hx => hbel x (List.mem_cons_of_mem _ hx)))
            exact hgo (fun x hx => (hrestIn x hx).1.2.1) hrelRest
          exact ⟨hi', hs02.trans hs', hretOk, hfrRet, eaArg :: restEA,
            .cons ⟨hAnnA, hcrA, hlpA, hsimA⟩ hrelRest0, hinfFull⟩
        -- 3-way dispatch on `arg`: simple / non-dependent / dependent
        by_cases hargSim : (!HExpr.hasBLP arg && !HExpr.hasLet arg) = true
        · rw [ite_eq_left hargSim]
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hargSim
          have hblpA : exprHasBLP arg.toExpr = false := by rw [← hargIn.1.hasBLP_eq]; exact hargSim.1
          have hletA : (exprMetaFO arg.toExpr).hasLet = false := by rw [← hargIn.1.hasLet_eq]; exact hargSim.2
          have hinfA := ih.inferUnann baseDepth d arg st hdLe hinv hlim hargIn hfrArg
          cases hr1 : nbeInferUnann fuel taskCtx tLim lps baseDepth d arg st with
          | err st1 =>
            dsimp only; obtain ⟨hi1, hs1⟩ := hinfA.2 st1 hr1
            exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs1⟩⟩
          | ok ta st1 =>
            dsimp only
            obtain ⟨hi1, hs1, htaOk, hfrTa, eaArg, hAnnA, hcrA, hlpA, hinfEaA, hsimA⟩ := hinfA.1 ta st1 hr1
            have heaEq : eaArg = expandLets st.lets arg.toExpr := hsimA ⟨hblpA, hletA⟩
            have hsubs1 : ∀ s ∈ cSubsRev, NbEExprOk (envAt st1.taskLimit) st1.lets s ∧
                NbEFrame d (expandLets st1.lets s.toExpr) ∧ s.toExpr.bvarBound = 0 :=
              fun s hs => ⟨hs1.exprOk hinv hi1 (hsubs s hs).1,
                by rw [hs1.expandEq hinv hi1 (hsubs s hs).1.2.1]; exact (hsubs s hs).2.1, (hsubs s hs).2.2⟩
            have hdomEq1 : (expandLets st1.lets p.ty.toExpr).instantiateList
                  (cSubsRev.map (fun s => expandLets st1.lets s.toExpr)) 0 =
                (expandLets st.lets p.ty.toExpr).instantiateList
                  (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0 := by
              rw [hs1.expandEq hinv hi1 htyBelP.1]; congr 1
              apply List.map_congr_left; intro s hs; exact hs1.expandEq hinv hi1 (hsubs s hs).1.2.1
            exact nbeSpine_defEqDom2 (fuel := fuel) htl htc
              (fErr := NbEExprRes.err)
              (fOk := fun st2 => nbeInferUnannAppSpine fuel taskCtx tLim lps baseDepth d p.body (arg :: cSubsRev) rest st2)
              (P := fun res =>
                (∀ retTy st', res = .ok retTy st' →
                  NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
                  NbEExprOk (envAt st.taskLimit) st'.lets retTy ∧
                  NbEFrame d (expandLets st'.lets retTy.toExpr) ∧
                  ∃ argsEA, ListRel (fun a ea => Annot d (expandLets st.lets a.toExpr) ea ∧
                    ea.constsResolve (envAt st.taskLimit) = true ∧ ea.allLevelParamsDefined lps = true ∧
                    (exprHasBLP a.toExpr = false ∧ (exprMetaFO a.toExpr).hasLet = false →
                      ea = expandLets st.lets a.toExpr)) (arg :: rest) argsEA ∧
                    Infer (envAt st.taskLimit) .full d (Expr.mkAppN fnEA argsEA) (expandLets st'.lets retTy.toExpr)) ∧
                (∀ st', res = .err st' → NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st'))
              hdLe hi1 (hs1.limEq.trans hlim) (hs1.limEq ▸ htaOk) hfrTa
              hpTyW (htyBelP.1.mono hs1.letsExt.countLe) hsubs1
              (by rw [hs1.limEq, hdomEq1]; exact hcrSp.1) (by rw [hdomEq1]; exact hfrDom)
              (fun st2 hi2 hs2 => ⟨(fun _ _ h => nomatch h),
                fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi2, hs1.trans hs2⟩⟩)
              (fun st2 hi2 hs2 hdefDom => by
                have hs02 := hs1.trans hs2
                rw [hs1.limEq, hdomEq1] at hdefDom
                have hargExp2 := hs02.expandEq hinv hi2 hargIn.2.1
                have hargOk2 : NbEExprOk (envAt st2.taskLimit) st2.lets arg :=
                  ⟨hargIn.1, hargIn.2.1.mono hs02.letsExt.countLe, by rw [hs02.limEq, hargExp2, ← heaEq]; exact hcrA⟩
                have hinfApp1 : Infer (envAt st.taskLimit) .full d (.app fnEA eaArg)
                    ((expandLets st2.lets p.body.toExpr).instantiateList
                      ((arg :: cSubsRev).map (fun s => expandLets st2.lets s.toExpr)) 0) := by
                  have hsubEq2 : (arg :: cSubsRev).map (fun s => expandLets st2.lets s.toExpr) =
                      eaArg :: cSubsRev.map (fun s => expandLets st.lets s.toExpr) := by
                    simp only [List.map_cons, hargExp2, heaEq]
                    congr 1; apply List.map_congr_left
                    intro s hs; exact hs02.expandEq hinv hi2 (hsubs s hs).1.2.1
                  rw [hs02.expandEq hinv hi2 htyBelP.2, hsubEq2, Expr.instantiateList_cons]
                  exact .app hinfFn hredSp hinfEaA hdefDom
                exact hrecStep arg eaArg st2 hi2 hs02 hAnnA hcrA hlpA hsimA hargOk2
                  (by rw [hargExp2]; exact hfrArg) hargB0 hinfApp1)
        · rw [ite_eq_right hargSim]
          by_cases hnonDep : (Nat.beq (HExpr.bvarBound p.body) 0 || !hHasBVarAt 0 p.body) = true
          · rw [ite_eq_left hnonDep]
            have hnoBv0 : ExprNoBVarAt 0 (expandLets st.lets p.body.toExpr) := by
              simp only [Bool.or_eq_true, Bool.not_eq_true'] at hnonDep
              rcases hnonDep with h0 | hno
              · have hbb0 : p.body.toExpr.bvarBound = 0 := hpBodyW.bvarBound_eq ▸ Nat.eq_of_beq_eq_true h0
                exact exprNoBVarAt_of_bvarBound_le (by rw [expandLets_bvarBound_eq hinv.letsInv htyBelP.2, hbb0]; exact Nat.le_refl 0)
              · exact exprNoBVarAt_expandLets hinv.letsInv htyBelP.2 (hHasBVarAt_false hpBodyW hno)
            have hcSubsB0 : ∀ x ∈ cSubsRev.map (fun s => expandLets st.lets s.toExpr), x.bvarBound = 0 := by
              intro x hx; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
              rw [expandLets_bvarBound_eq hinv.letsInv (hsubs s hs).1.2.1]; exact (hsubs s hs).2.2
            have hsortStep :
                ∀ (eaArg taArg : Expr .anon) (st1 : NbEWorkerState),
                  NbEWorkerInv ctxF envAt lps st1 → NbEStateStep st st1 →
                  Annot d (expandLets st.lets arg.toExpr) eaArg →
                  eaArg.constsResolve (envAt st.taskLimit) = true →
                  eaArg.allLevelParamsDefined lps = true →
                  Infer (envAt st.taskLimit) .full d eaArg taArg →
                  DefEq (envAt st.taskLimit) d taArg
                    ((expandLets st.lets p.ty.toExpr).instantiateList
                      (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0) →
                  (∀ retTy st', nbeInferUnannAppSpine fuel taskCtx tLim lps baseDepth d
                      p.body (HExpr.mkSort .zero :: cSubsRev) rest st1 = .ok retTy st' →
                    NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
                    NbEExprOk (envAt st.taskLimit) st'.lets retTy ∧
                    NbEFrame d (expandLets st'.lets retTy.toExpr) ∧
                    ∃ argsEA, ListRel (fun a ea => Annot d (expandLets st.lets a.toExpr) ea ∧
                      ea.constsResolve (envAt st.taskLimit) = true ∧ ea.allLevelParamsDefined lps = true ∧
                      (exprHasBLP a.toExpr = false ∧ (exprMetaFO a.toExpr).hasLet = false →
                        ea = expandLets st.lets a.toExpr)) (arg :: rest) argsEA ∧
                      Infer (envAt st.taskLimit) .full d (Expr.mkAppN fnEA argsEA) (expandLets st'.lets retTy.toExpr)) ∧
                  (∀ st', nbeInferUnannAppSpine fuel taskCtx tLim lps baseDepth d
                      p.body (HExpr.mkSort .zero :: cSubsRev) rest st1 = .err st' →
                    NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st') := by
              intro eaArg taArg st1 hi1 hs01 hAnnA hcrA hlpA hinfA hdefA
              have hnotSim : exprHasBLP arg.toExpr = false ∧ (exprMetaFO arg.toExpr).hasLet = false → False := by
                rintro ⟨hb, hl⟩; apply hargSim
                rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true',
                    hargIn.1.hasBLP_eq, hargIn.1.hasLet_eq]; exact ⟨hb, hl⟩
              have hsortOk : NbEExprOk (envAt st1.taskLimit) st1.lets (HExpr.mkSort .zero) :=
                ⟨HExpr.Wf.sort .zero, by rw [HExpr.toExpr_mkSort]; trivial,
                 by rw [HExpr.toExpr_mkSort, expandLets_sort]; rfl⟩
              have hsortFr : NbEFrame d (expandLets st1.lets (HExpr.mkSort .zero).toExpr) := by
                rw [HExpr.toExpr_mkSort, expandLets_sort]; exact nbEFrame_of_not_hasFvar rfl rfl
              have hsortB0 : (HExpr.mkSort (md := .anon) .zero).toExpr.bvarBound = 0 := by rw [HExpr.toExpr_mkSort]; rfl
              have hinfApp1 : Infer (envAt st.taskLimit) .full d (.app fnEA eaArg)
                  ((expandLets st1.lets p.body.toExpr).instantiateList
                    ((HExpr.mkSort .zero :: cSubsRev).map (fun s => expandLets st1.lets s.toExpr)) 0) := by
                have hsubEq1 : (HExpr.mkSort .zero :: cSubsRev).map (fun s => expandLets st1.lets s.toExpr) =
                    .sort .zero :: cSubsRev.map (fun s => expandLets st.lets s.toExpr) := by
                  simp only [List.map_cons, HExpr.toExpr_mkSort, expandLets_sort]
                  congr 1; apply List.map_congr_left
                  intro s hs; exact hs01.expandEq hinv hi1 (hsubs s hs).1.2.1
                rw [hs01.expandEq hinv hi1 htyBelP.2, hsubEq1,
                    instantiateList_cons_irrel (x := .sort .zero) (y := eaArg) hcSubsB0 hnoBv0,
                    Expr.instantiateList_cons]
                exact .app hinfFn hredSp hinfA hdefA
              exact hrecStep (HExpr.mkSort .zero) eaArg st1 hi1 hs01 hAnnA hcrA hlpA
                (fun hs' => False.elim (hnotSim hs')) hsortOk hsortFr hsortB0 hinfApp1
            have hcheckArgBranch :
                let ⟨dom', st0⟩ := st.instListClosedS p.ty cSubsRev 0
                let body : NbEExprRes :=
                  match nbeCheckUnann fuel taskCtx tLim lps false d d arg dom' st0 with
                  | .err st1 => .err st1
                  | .ok _ st1 =>
                    nbeInferUnannAppSpine fuel taskCtx tLim lps baseDepth d
                      p.body (HExpr.mkSort .zero :: cSubsRev) rest st1
                (∀ retTy st', body = .ok retTy st' →
                  NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
                  NbEExprOk (envAt st.taskLimit) st'.lets retTy ∧
                  NbEFrame d (expandLets st'.lets retTy.toExpr) ∧
                  ∃ argsEA, ListRel (fun a ea => Annot d (expandLets st.lets a.toExpr) ea ∧
                    ea.constsResolve (envAt st.taskLimit) = true ∧ ea.allLevelParamsDefined lps = true ∧
                    (exprHasBLP a.toExpr = false ∧ (exprMetaFO a.toExpr).hasLet = false →
                      ea = expandLets st.lets a.toExpr)) (arg :: rest) argsEA ∧
                    Infer (envAt st.taskLimit) .full d (Expr.mkAppN fnEA argsEA) (expandLets st'.lets retTy.toExpr)) ∧
                (∀ st', body = .err st' → NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st') := by
              dsimp only
              have hil := NbEWorkerState.instListClosedS_spec hinv (d := 0) hpTyW hsubsC0
              cases hr0 : st.instListClosedS p.ty cSubsRev 0 with
              | mk dom' st0 =>
                rw [hr0] at hil; dsimp only at hil ⊢
                obtain ⟨hdomW, hdomTo, hi0, hs0⟩ := hil
                have hdomBel : dom'.toExpr.letsBelow st0.lets.count.toNat := by
                  rw [hdomTo]
                  exact instantiateList_letsBelow
                    (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).1.2.1.mono hs0.letsExt.countLe)
                    (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).2.2)
                    0 (htyBelP.1.mono hs0.letsExt.countLe)
                have hdomExp : expandLets st0.lets dom'.toExpr =
                    (expandLets st.lets p.ty.toExpr).instantiateList
                      (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0 := by
                  rw [hdomTo, expandLets_instList_closed_u hi0.letsInv
                        (fun s hs => ⟨(hsubs s hs).1.2.1.mono hs0.letsExt.countLe, (hsubs s hs).2.2⟩),
                      hs0.expandEq hinv hi0 htyBelP.1]
                  congr 1; apply List.map_congr_left
                  intro s hs; exact hs0.expandEq hinv hi0 (hsubs s hs).1.2.1
                have hargIn0 := hs0.unannInOk hinv hi0 hargIn
                have hargExp0 := hs0.expandEq hinv hi0 hargIn.2.1
                have hdomOk0 : NbEExprOk (envAt st0.taskLimit) st0.lets dom' :=
                  ⟨hdomW, hdomBel, by rw [hs0.limEq, hdomExp]; exact hcrSp.1⟩
                have hch := ih.checkUnann false d d arg dom' st0 hdLe hi0 (hs0.limEq.trans hlim)
                  hargIn0 (by rw [hargExp0]; exact hfrArg) hdomOk0 (by rw [hdomExp]; exact hfrDom)
                  (fun h => nomatch h)
                cases hr1 : nbeCheckUnann fuel taskCtx tLim lps false d d arg dom' st0 with
                | err st1 =>
                  dsimp only; obtain ⟨hi1, hs1⟩ := hch.2 st1 hr1
                  exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs0.trans hs1⟩⟩
                | ok _ st1 =>
                  dsimp only
                  obtain ⟨hi1, hs1, _, _, eaArg, taArg, hAnnA, hcrA, hlpA, hinfA, hdefA, _⟩ := hch.1 _ st1 hr1
                  rw [hs0.limEq] at hcrA hinfA hdefA; rw [hargExp0] at hAnnA; rw [hdomExp] at hdefA
                  exact hsortStep eaArg taArg st1 hi1 (hs0.trans hs1) hAnnA hcrA hlpA hinfA hdefA
            have hinferArgBranch :
                let body : NbEExprRes :=
                  if arg.hasLet then
                    let ⟨dom', st0⟩ := st.instListClosedS p.ty cSubsRev 0
                    match nbeCheckUnann fuel taskCtx tLim lps false d d arg dom' st0 with
                    | .err st1 => .err st1
                    | .ok _ st1 =>
                      nbeInferUnannAppSpine fuel taskCtx tLim lps baseDepth d
                        p.body (HExpr.mkSort .zero :: cSubsRev) rest st1
                  else
                    match nbeInferUnann fuel taskCtx tLim lps baseDepth d arg st with
                    | .err st1 => .err st1
                    | .ok ta st1 =>
                      if hEqInstListClosed ta p.ty cSubsRev 0 then
                        nbeInferUnannAppSpine fuel taskCtx tLim lps baseDepth d
                          p.body (HExpr.mkSort .zero :: cSubsRev) rest st1
                      else
                        let ⟨dom', st1a⟩ := st1.instListClosedS p.ty cSubsRev 0
                        match nbeDefEq fuel taskCtx d true ta dom' st1a with
                        | .err st2 => .err st2
                        | .ok false st2 => .err st2
                        | .ok true st2 =>
                          nbeInferUnannAppSpine fuel taskCtx tLim lps baseDepth d
                            p.body (HExpr.mkSort .zero :: cSubsRev) rest st2
                (∀ retTy st', body = .ok retTy st' →
                  NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
                  NbEExprOk (envAt st.taskLimit) st'.lets retTy ∧
                  NbEFrame d (expandLets st'.lets retTy.toExpr) ∧
                  ∃ argsEA, ListRel (fun a ea => Annot d (expandLets st.lets a.toExpr) ea ∧
                    ea.constsResolve (envAt st.taskLimit) = true ∧ ea.allLevelParamsDefined lps = true ∧
                    (exprHasBLP a.toExpr = false ∧ (exprMetaFO a.toExpr).hasLet = false →
                      ea = expandLets st.lets a.toExpr)) (arg :: rest) argsEA ∧
                    Infer (envAt st.taskLimit) .full d (Expr.mkAppN fnEA argsEA) (expandLets st'.lets retTy.toExpr)) ∧
                (∀ st', body = .err st' → NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st') := by
              dsimp only
              by_cases hhl : arg.hasLet = true
              · rw [ite_eq_left hhl]; exact hcheckArgBranch
              · rw [ite_eq_right hhl]
                have hinfA := ih.inferUnann baseDepth d arg st hdLe hinv hlim hargIn hfrArg
                cases hr1 : nbeInferUnann fuel taskCtx tLim lps baseDepth d arg st with
                | err st1 =>
                  dsimp only; obtain ⟨hi1, hs1⟩ := hinfA.2 st1 hr1
                  exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs1⟩⟩
                | ok ta st1 =>
                  dsimp only
                  obtain ⟨hi1, hs1, htaOk, hfrTa, eaArg, hAnnA, hcrA, hlpA, hinfEaA, _⟩ := hinfA.1 ta st1 hr1
                  have hsubs1 : ∀ s ∈ cSubsRev, NbEExprOk (envAt st1.taskLimit) st1.lets s ∧
                      NbEFrame d (expandLets st1.lets s.toExpr) ∧ s.toExpr.bvarBound = 0 :=
                    fun s hs => ⟨hs1.exprOk hinv hi1 (hsubs s hs).1,
                      by rw [hs1.expandEq hinv hi1 (hsubs s hs).1.2.1]; exact (hsubs s hs).2.1, (hsubs s hs).2.2⟩
                  have hdomEq1 : (expandLets st1.lets p.ty.toExpr).instantiateList
                        (cSubsRev.map (fun s => expandLets st1.lets s.toExpr)) 0 =
                      (expandLets st.lets p.ty.toExpr).instantiateList
                        (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0 := by
                    rw [hs1.expandEq hinv hi1 htyBelP.1]; congr 1
                    apply List.map_congr_left; intro s hs; exact hs1.expandEq hinv hi1 (hsubs s hs).1.2.1
                  exact nbeSpine_defEqDom2 (fuel := fuel) htl htc
                    (fErr := NbEExprRes.err)
                    (fOk := fun st2 => nbeInferUnannAppSpine fuel taskCtx tLim lps baseDepth d
                      p.body (HExpr.mkSort .zero :: cSubsRev) rest st2)
                    (P := fun res =>
                      (∀ retTy st', res = .ok retTy st' →
                        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
                        NbEExprOk (envAt st.taskLimit) st'.lets retTy ∧
                        NbEFrame d (expandLets st'.lets retTy.toExpr) ∧
                        ∃ argsEA, ListRel (fun a ea => Annot d (expandLets st.lets a.toExpr) ea ∧
                          ea.constsResolve (envAt st.taskLimit) = true ∧ ea.allLevelParamsDefined lps = true ∧
                          (exprHasBLP a.toExpr = false ∧ (exprMetaFO a.toExpr).hasLet = false →
                            ea = expandLets st.lets a.toExpr)) (arg :: rest) argsEA ∧
                          Infer (envAt st.taskLimit) .full d (Expr.mkAppN fnEA argsEA) (expandLets st'.lets retTy.toExpr)) ∧
                      (∀ st', res = .err st' → NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st'))
                    hdLe hi1 (hs1.limEq.trans hlim) (hs1.limEq ▸ htaOk) hfrTa
                    hpTyW (htyBelP.1.mono hs1.letsExt.countLe) hsubs1
                    (by rw [hs1.limEq, hdomEq1]; exact hcrSp.1) (by rw [hdomEq1]; exact hfrDom)
                    (fun st2 hi2 hs2 => ⟨(fun _ _ h => nomatch h),
                      fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi2, hs1.trans hs2⟩⟩)
                    (fun st2 hi2 hs2 hdefDom => by
                      rw [hs1.limEq, hdomEq1] at hdefDom
                      exact hsortStep eaArg (expandLets st1.lets ta.toExpr) st2 hi2 (hs1.trans hs2)
                        hAnnA hcrA hlpA hinfEaA hdefDom)
            cases arg with
            | lam _ _ _ _ _ | letE _ _ _ _ _ _ => exact hcheckArgBranch
            | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _
            | app _ _ _ _ | forallE _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ => exact hinferArgBranch
          · rw [ite_eq_right hnonDep]
            have han := ih.annotInferUnann baseDepth d arg st hdLe hinv hlim hargIn hfrArg
            cases hr1 : nbeAnnotInferUnann fuel taskCtx tLim lps baseDepth d arg st with
            | err st1 =>
              dsimp only; obtain ⟨hi1, hs1⟩ := han.2 st1 hr1
              exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs1⟩⟩
            | ok arg' ta st1 =>
              dsimp only
              obtain ⟨hi1, hs1, harg'Ok, htaOk, hfrArg', hfrTa, hAnnA, hlpA, hinfEaA, hsimA⟩ := han.1 arg' ta st1 hr1
              have hsubs1 : ∀ s ∈ cSubsRev, NbEExprOk (envAt st1.taskLimit) st1.lets s ∧
                  NbEFrame d (expandLets st1.lets s.toExpr) ∧ s.toExpr.bvarBound = 0 :=
                fun s hs => ⟨hs1.exprOk hinv hi1 (hsubs s hs).1,
                  by rw [hs1.expandEq hinv hi1 (hsubs s hs).1.2.1]; exact (hsubs s hs).2.1, (hsubs s hs).2.2⟩
              have hdomEq1 : (expandLets st1.lets p.ty.toExpr).instantiateList
                    (cSubsRev.map (fun s => expandLets st1.lets s.toExpr)) 0 =
                  (expandLets st.lets p.ty.toExpr).instantiateList
                    (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0 := by
                rw [hs1.expandEq hinv hi1 htyBelP.1]; congr 1
                apply List.map_congr_left; intro s hs; exact hs1.expandEq hinv hi1 (hsubs s hs).1.2.1
              have harg'B0 : arg'.toExpr.bvarBound = 0 := by
                rw [← expandLets_bvarBound_eq hi1.letsInv harg'Ok.2.1, bvarBound_eq_zero_iff_lbb0]
                exact hfrArg'.2.1
              exact nbeSpine_defEqDom2 (fuel := fuel) htl htc
                (fErr := NbEExprRes.err)
                (fOk := fun st2 => nbeInferUnannAppSpine fuel taskCtx tLim lps baseDepth d p.body (arg' :: cSubsRev) rest st2)
                (P := fun res =>
                  (∀ retTy st', res = .ok retTy st' →
                    NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
                    NbEExprOk (envAt st.taskLimit) st'.lets retTy ∧
                    NbEFrame d (expandLets st'.lets retTy.toExpr) ∧
                    ∃ argsEA, ListRel (fun a ea => Annot d (expandLets st.lets a.toExpr) ea ∧
                      ea.constsResolve (envAt st.taskLimit) = true ∧ ea.allLevelParamsDefined lps = true ∧
                      (exprHasBLP a.toExpr = false ∧ (exprMetaFO a.toExpr).hasLet = false →
                        ea = expandLets st.lets a.toExpr)) (arg :: rest) argsEA ∧
                      Infer (envAt st.taskLimit) .full d (Expr.mkAppN fnEA argsEA) (expandLets st'.lets retTy.toExpr)) ∧
                  (∀ st', res = .err st' → NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st'))
                hdLe hi1 (hs1.limEq.trans hlim) (hs1.limEq ▸ htaOk) hfrTa
                hpTyW (htyBelP.1.mono hs1.letsExt.countLe) hsubs1
                (by rw [hs1.limEq, hdomEq1]; exact hcrSp.1) (by rw [hdomEq1]; exact hfrDom)
                (fun st2 hi2 hs2 => ⟨(fun _ _ h => nomatch h),
                  fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi2, hs1.trans hs2⟩⟩)
                (fun st2 hi2 hs2 hdefDom => by
                  have hs02 := hs1.trans hs2
                  rw [hs1.limEq, hdomEq1] at hdefDom
                  have harg'Exp2 := hs2.expandEq hi1 hi2 harg'Ok.2.1
                  have harg'Ok2 := hs2.exprOk hi1 hi2 (hs1.limEq ▸ harg'Ok)
                  have hinfApp1 : Infer (envAt st.taskLimit) .full d (.app fnEA (expandLets st1.lets arg'.toExpr))
                      ((expandLets st2.lets p.body.toExpr).instantiateList
                        ((arg' :: cSubsRev).map (fun s => expandLets st2.lets s.toExpr)) 0) := by
                    have hsubEq2 : (arg' :: cSubsRev).map (fun s => expandLets st2.lets s.toExpr) =
                        expandLets st1.lets arg'.toExpr :: cSubsRev.map (fun s => expandLets st.lets s.toExpr) := by
                      simp only [List.map_cons, harg'Exp2]
                      congr 1; apply List.map_congr_left
                      intro s hs; exact hs02.expandEq hinv hi2 (hsubs s hs).1.2.1
                    rw [hs02.expandEq hinv hi2 htyBelP.2, hsubEq2, Expr.instantiateList_cons]
                    exact .app hinfFn hredSp hinfEaA hdefDom
                  exact hrecStep arg' (expandLets st1.lets arg'.toExpr) st2 hi2 hs02
                    hAnnA harg'Ok.2.2 hlpA hsimA harg'Ok2 (by rw [harg'Exp2]; exact hfrArg') harg'B0 hinfApp1)

/-! ### 9. `nbeAnnotInferUnann` -/

private theorem nbeAnnotInferUnann_succ (ctx : FinalHEnv .anon) (tLim : Nat) (lps : List LevelParam)
    (baseDepth depth : Nat) (e : HExpr .anon) (st : NbEWorkerState) :
    nbeAnnotInferUnann (fuel + 1) ctx tLim lps baseDepth depth e st =
    if !HExpr.hasBLP e && !HExpr.hasLet e then
      match nbeInferUnann fuel ctx tLim lps baseDepth depth e st with
      | .err st1 => .err st1
      | .ok ty st1 => .ok e ty st1
    else
      let effDepth :=
        if hHasNoLetFVar e && Nat.ble (HExpr.fvarBound e) depth then HExpr.fvarBound e else depth
      match st.annotInferC.getHit e effDepth st.taskEpoch with
      | .hit ea ty => .ok ea ty st
      | .miss =>
        match nbeAnnotInferUnannStep fuel ctx tLim lps (natMin baseDepth effDepth) effDepth e st with
        | .err st1 => .err st1
        | .ok ea ty st1 => .ok ea ty (st1.setAnnotInfer e ea ty effDepth) := rfl

theorem step_nbeAnnotInferUnann
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (ih : NbEUnannSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ baseDepth d e st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st → st.taskLimit = UInt32.ofNat tLim →
      NbEUnannInOk (envAt st.taskLimit) lps st.lets e →
      NbEFrame d (expandLets st.lets e.toExpr) →
      (∀ ea ty st', nbeAnnotInferUnann (fuel + 1) taskCtx tLim lps baseDepth d e st = .ok ea ty st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
        NbEExprOk (envAt st.taskLimit) st'.lets ea ∧
        NbEExprOk (envAt st.taskLimit) st'.lets ty ∧
        NbEFrame d (expandLets st'.lets ea.toExpr) ∧
        NbEFrame d (expandLets st'.lets ty.toExpr) ∧
        Annot d (expandLets st.lets e.toExpr) (expandLets st'.lets ea.toExpr) ∧
        (expandLets st'.lets ea.toExpr).allLevelParamsDefined lps = true ∧
        Infer (envAt st.taskLimit) .full d (expandLets st'.lets ea.toExpr) (expandLets st'.lets ty.toExpr) ∧
        (exprHasBLP e.toExpr = false ∧ (exprMetaFO e.toExpr).hasLet = false →
          expandLets st'.lets ea.toExpr = expandLets st.lets e.toExpr)) ∧
      (∀ st', nbeAnnotInferUnann (fuel + 1) taskCtx tLim lps baseDepth d e st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st') := by
  intro baseDepth d e st hdLe hinv hlim he hfrE
  have htc' := htc st hlim
  rw [nbeAnnotInferUnann_succ]; dsimp only
  by_cases hsim : (!HExpr.hasBLP e && !HExpr.hasLet e) = true
  · rw [ite_eq_left hsim]
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hsim
    have hblp : exprHasBLP e.toExpr = false := by rw [← he.1.hasBLP_eq]; exact hsim.1
    have hlet : (exprMetaFO e.toExpr).hasLet = false := by rw [← he.1.hasLet_eq]; exact hsim.2
    have hinf := ih.inferUnann baseDepth d e st hdLe hinv hlim he hfrE
    cases hr1 : nbeInferUnann fuel taskCtx tLim lps baseDepth d e st with
    | err st1 =>
      dsimp only; obtain ⟨hi1, hs1⟩ := hinf.2 st1 hr1
      exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbEAnnotInferRes.err.inj h; exact ⟨hi1, hs1⟩⟩
    | ok ty st1 =>
      dsimp only; obtain ⟨hi1, hs1, htyOk, hfrTy, ea, hAnn, hcrEa, hlpEa, hinfEa, hsimEa⟩ := hinf.1 ty st1 hr1
      have heaEq : ea = expandLets st.lets e.toExpr := hsimEa ⟨hblp, hlet⟩
      have heExp1 := hs1.expandEq hinv hi1 he.2.1
      rw [heaEq] at hAnn hcrEa hlpEa hinfEa
      exact ⟨fun ea' ty' st' h => by
        obtain ⟨rfl, rfl, rfl⟩ := NbEAnnotInferRes.ok.inj h
        exact ⟨hi1, hs1, ⟨he.1, he.2.1.mono hs1.letsExt.countLe, by rw [heExp1]; exact hcrEa⟩,
          htyOk, by rw [heExp1]; exact hfrE, hfrTy, by rw [heExp1]; exact hAnn,
          by rw [heExp1]; exact hlpEa, by rw [heExp1]; exact hinfEa, fun _ => heExp1⟩,
        fun _ h => nomatch h⟩
  · rw [ite_eq_right hsim]
    have hnotSim : exprHasBLP e.toExpr = false ∧ (exprMetaFO e.toExpr).hasLet = false → False := by
      rintro ⟨hb, hl⟩; apply hsim
      rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', he.1.hasBLP_eq, he.1.hasLet_eq]; exact ⟨hb, hl⟩
    let effDepth := if hHasNoLetFVar e && Nat.ble (HExpr.fvarBound e) d then HExpr.fvarBound e else d
    have heffInfo : effDepth ≤ d ∧ NbEFrame effDepth (expandLets st.lets e.toExpr) := by
      unfold effDepth
      by_cases hc : (hHasNoLetFVar e && Nat.ble (HExpr.fvarBound e) d) = true
      · rw [ite_eq_left hc]; simp only [Bool.and_eq_true] at hc
        have hle := Nat.le_of_ble_eq_true hc.2
        have hexp := expandLets_of_hHasNoLetFVar st.lets he.1 hc.1
        refine ⟨hle, nbEFrame_of_fvarBoundDeep_le hfrE (by rw [hexp, ← he.1.fvarBound_eq]; exact Nat.le_refl _)⟩
      · rw [ite_eq_right hc]; exact ⟨Nat.le_refl d, hfrE⟩
    have heffLe : effDepth ≤ nbeLetFVarBase := Nat.le_trans heffInfo.1 hdLe
    have heffLt : effDepth < 2 ^ 64 := Nat.lt_of_le_of_lt heffLe (by decide)
    cases hget : st.annotInferC.getHit e effDepth st.taskEpoch with
    | hit ea ty =>
      dsimp only
      obtain ⟨heaW, htyW, heaBel, htyBel, hAnn, hinf, hfvA, hfvT, hwsA, hwsT, hcrA, hcrT, hlpA⟩ :=
        hinv.annotInfer_hit htl heffLt hget
      have hfvE : fvarBoundDeep (expandLets st.lets e.toExpr) ≤ effDepth :=
        fvarBoundDeep_le_of_wscoped heffInfo.2.1
      have hAnnD : Annot d (expandLets st.lets e.toExpr) (expandLets st.lets ea.toExpr) :=
        Ix.Kernel.Annot.lift_fvarBound heffInfo.1 hfvE hfvA hAnn
      have hinfD : Infer (envAt st.taskLimit) .full d (expandLets st.lets ea.toExpr) (expandLets st.lets ty.toExpr) :=
        Ix.Kernel.Infer.lift_fvarBound (htl.storeClosed _) heffInfo.1 hfvA hfvT hinf
      have hfrEa : NbEFrame d (expandLets st.lets ea.toExpr) := (annot_frame hAnnD hfrE).1
      have hfrTy : NbEFrame d (expandLets st.lets ty.toExpr) := (rules_infer_fl htc'.envWF hinfD hfrEa).1
      exact ⟨fun ea' ty' st' h => by
        obtain ⟨rfl, rfl, rfl⟩ := NbEAnnotInferRes.ok.inj h
        exact ⟨hinv, .refl _, ⟨heaW, heaBel, hcrA⟩, ⟨htyW, htyBel, hcrT⟩, hfrEa, hfrTy,
          hAnnD, hlpA, hinfD, fun hs => False.elim (hnotSim hs)⟩,
        fun _ h => nomatch h⟩
    | miss =>
      dsimp only
      have hstep := ih.annotInferUnannStep (natMin baseDepth effDepth) effDepth e st heffLe hinv hlim he heffInfo.2
      cases hr1 : nbeAnnotInferUnannStep fuel taskCtx tLim lps (natMin baseDepth effDepth) effDepth e st with
      | err st1 =>
        dsimp only; obtain ⟨hi1, hs1⟩ := hstep.2 st1 hr1
        exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbEAnnotInferRes.err.inj h; exact ⟨hi1, hs1⟩⟩
      | ok ea ty st1 =>
        dsimp only
        obtain ⟨hi1, hs1, heaOk, htyOk, hfrEa, hfrTy, hAnn, hlpEa, hinfEa⟩ := hstep.1 ea ty st1 hr1
        have heExp1 := hs1.expandEq hinv hi1 he.2.1
        have hfvE : fvarBoundDeep (expandLets st.lets e.toExpr) ≤ effDepth :=
          fvarBoundDeep_le_of_wscoped heffInfo.2.1
        have hfvA : fvarBoundDeep (expandLets st1.lets ea.toExpr) ≤ effDepth :=
          fvarBoundDeep_le_of_wscoped hfrEa.1
        have hfvT : fvarBoundDeep (expandLets st1.lets ty.toExpr) ≤ effDepth :=
          fvarBoundDeep_le_of_wscoped hfrTy.1
        have hRel : NbEAnnotInferRel (envAt st1.taskLimit) lps st1.lets effDepth e ea ty :=
          ⟨he.1, heaOk.1, htyOk.1, he.2.1.mono hs1.letsExt.countLe, heaOk.2.1, htyOk.2.1,
           by rw [heExp1]; exact hAnn, hs1.limEq ▸ hinfEa,
           by rw [heExp1]; exact hfvE, hfvA, hfvT,
           nbEFrame_wscopedB hfrEa, nbEFrame_wscopedB hfrTy,
           hs1.limEq ▸ heaOk.2.2, hs1.limEq ▸ htyOk.2.2, hlpEa⟩
        obtain ⟨hi2, hs2⟩ := hi1.setAnnotInfer heffLt hRel
        have hs2L : (st1.setAnnotInfer e ea ty effDepth).lets = st1.lets := rfl
        exact ⟨fun ea' ty' st' h => by
          obtain ⟨rfl, rfl, rfl⟩ := NbEAnnotInferRes.ok.inj h
          rw [hs2L]
          exact ⟨hi2, hs1.trans hs2, heaOk, htyOk,
            ⟨hfrEa.1.mono heffInfo.1, hfrEa.2⟩, ⟨hfrTy.1.mono heffInfo.1, hfrTy.2⟩,
            Ix.Kernel.Annot.lift_fvarBound heffInfo.1 hfvE hfvA hAnn, hlpEa,
            Ix.Kernel.Infer.lift_fvarBound (htl.storeClosed _) heffInfo.1 hfvA hfvT hinfEa,
            fun hs => False.elim (hnotSim hs)⟩,
          fun _ h => nomatch h⟩

/-! ### 10. `nbeAnnotInferUnannStep` -/

private theorem nbeAnnotInferUnannStep_succ (ctx : FinalHEnv .anon) (tLim : Nat) (lps : List LevelParam)
    (baseDepth depth : Nat) (e : HExpr .anon) (st : NbEWorkerState) :
    nbeAnnotInferUnannStep (fuel + 1) ctx tLim lps baseDepth depth e st =
    match e with
    | .app _ _ _ _ =>
      let sp := hCollectAppSpineAcc e []
      match nbeAnnotInferUnann fuel ctx tLim lps baseDepth depth sp.fn st with
      | .err st1 => .err st1
      | .ok fn' tf st1 =>
        nbeAnnotInferAppSpine fuel ctx tLim lps baseDepth depth fn' tf [] sp.args st1
    | .letE _ _ ty v b _ =>
      match nbeAnnotInferUnann fuel ctx tLim lps baseDepth depth ty st with
      | .err st1 => .err st1
      | .ok ty' sty st1 =>
        let (uOpt, st2) := nbeEnsureSort fuel ctx depth sty st1
        match uOpt with
        | none => .err st2
        | some _ =>
          match nbeAnnotInferUnann fuel ctx tLim lps baseDepth depth v st2 with
          | .err st3 => .err st3
          | .ok v' tv st3 =>
            let eqOk : NbEBoolRes :=
              if hexprEqFO tv ty' then .ok true st3
              else nbeDefEq fuel ctx depth true tv ty' st3
            match eqOk with
            | .err st4 => .err st4
            | .ok false st4 => .err st4
            | .ok true st4 =>
              let (st5, letIdx) := st4.pushLet v' tv depth
              if Nat.beq letIdx 0 then
                let ⟨bOpen, st6⟩ := st5.inst1S b v' 0
                nbeAnnotInferUnann fuel ctx tLim lps baseDepth depth bOpen st6
              else
                let letFv := HExpr.mkFVar letIdx tv
                let ⟨bOpen, st6⟩ := st5.inst1S b letFv 0
                nbeAnnotInferUnann fuel ctx tLim lps baseDepth depth bOpen st6
    | .forallE _ _ ty body mb =>
      if !Nat.blt depth nbeLetFVarBase then .err st
      else
        match nbeAnnotInferUnann fuel ctx tLim lps baseDepth depth ty st with
        | .err st1 => .err st1
        | .ok ty' sty st1 =>
          let (uOpt, st2) := nbeEnsureSort fuel ctx depth sty st1
          match uOpt with
          | none => .err st2
          | some u =>
            let ⟨fv, st2a⟩ := st2.internFVarS depth ty'
            let ⟨bOpen, st2b⟩ := st2a.inst1S body fv 0
            match nbeAnnotInferUnann fuel ctx tLim lps baseDepth (depth + 1) bOpen st2b with
            | .err st3 => .err st3
            | .ok b' sbody st3 =>
              let (vOpt, st4) := nbeEnsureSort fuel ctx (depth + 1) sbody st3
              match vOpt with
              | none => .err st4
              | some v =>
                let pw := Level.zeronessOf v
                if pwParamsDefinedFO lps pw then
                  let ⟨bAbs, st5⟩ := st4.abstract1S b' depth 0
                  let ⟨e', st6⟩ := st5.internForallES ty' bAbs { mb with pw }
                  .ok e' (HExpr.mkSort (.imax u v)) st6
                else .err st4
    | .lam _ _ ty body mb =>
      if !Nat.blt depth nbeLetFVarBase then .err st
      else
        match nbeAnnotInferUnann fuel ctx tLim lps baseDepth depth ty st with
        | .err st1 => .err st1
        | .ok ty' sty st1 =>
          let (uOpt, st2) := nbeEnsureSort fuel ctx depth sty st1
          match uOpt with
          | none => .err st2
          | some _ =>
            let ⟨fv, st2a⟩ := st2.internFVarS depth ty'
            let ⟨bOpen, st2b⟩ := st2a.inst1S body fv 0
            match nbeAnnotInferUnann fuel ctx tLim lps baseDepth (depth + 1) bOpen st2b with
            | .err st3 => .err st3
            | .ok b' bt st3 =>
              let (pwOpt, st4) :=
                match nbeLamPw st3.lets b' with
                | some pwI => (some pwI, st3)
                | none => nbeTypeSortPW fuel ctx (depth + 1) bt st3
              match pwOpt with
              | none => .err st4
              | some pw =>
                if pwParamsDefinedFO lps pw then
                  let mb' : BinderMeta := { mb with pw }
                  let ⟨bAbs, st5⟩ := st4.abstract1S b' depth 0
                  let ⟨e', st6⟩ := st5.internLamS ty' bAbs mb'
                  let ⟨btAbs, st7⟩ := st6.abstract1S bt depth 0
                  let ⟨tyOut, st8⟩ := st7.internForallES ty' btAbs mb'
                  .ok e' tyOut st8
                else .err st4
    | .proj _ _ sn i pe =>
      if !ctx.hasAt tLim sn then .err st
      else
        match nbeAnnotInferUnann fuel ctx tLim lps baseDepth depth pe st with
        | .err st1 => .err st1
        | .ok pe' tpe st1 =>
          match nbeWhnf fuel ctx depth tpe st1 with
          | .err st2 => .err st2
          | .ok te st2 =>
            let sp := hCollectAppSpineRev te
            match hExprAsConst? sp.fn with
            | none => .err st2
            | some hd =>
              match ctx.findProj? hd.name i with
              | some entry =>
                if keyEqArr hd.name sn && Nat.beq sp.argsRev.length entry.numParams &&
                    Nat.beq hd.levels.length entry.levelParams.length &&
                    entry.fireOk hd.levels then
                  match nbeProjEntryTypeAtClosedRevS entry hd.levels sp.argsRev pe' st2 with
                  | .err st3 => .err st3
                  | .ok tyOut st3 =>
                    let ⟨e', st4⟩ := st3.internProjS hd.name i pe'
                    .ok e' tyOut st4
                else .err st2
              | none => .err st2
    | .fvar _ _ idx ty =>
      if Nat.blt idx depth then .ok e ty st
      else if st.lets.checkLetFVar idx depth ty then .ok e ty st
      else .err st
    | _ => .err st := rfl

theorem step_nbeAnnotInferUnannStep
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (ih : NbEUnannSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ baseDepth d e st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st → st.taskLimit = UInt32.ofNat tLim →
      NbEUnannInOk (envAt st.taskLimit) lps st.lets e →
      NbEFrame d (expandLets st.lets e.toExpr) →
      (∀ ea ty st', nbeAnnotInferUnannStep (fuel + 1) taskCtx tLim lps baseDepth d e st = .ok ea ty st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
        NbEExprOk (envAt st.taskLimit) st'.lets ea ∧
        NbEExprOk (envAt st.taskLimit) st'.lets ty ∧
        NbEFrame d (expandLets st'.lets ea.toExpr) ∧
        NbEFrame d (expandLets st'.lets ty.toExpr) ∧
        Annot d (expandLets st.lets e.toExpr) (expandLets st'.lets ea.toExpr) ∧
        (expandLets st'.lets ea.toExpr).allLevelParamsDefined lps = true ∧
        Infer (envAt st.taskLimit) .full d (expandLets st'.lets ea.toExpr) (expandLets st'.lets ty.toExpr)) ∧
      (∀ st', nbeAnnotInferUnannStep (fuel + 1) taskCtx tLim lps baseDepth d e st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st') := by
  intro baseDepth d e st hdLe hinv hlim he hfrE
  have htc' := htc st hlim
  rw [nbeAnnotInferUnannStep_succ]; dsimp only
  cases e with
  | bvar _ _ _ | sort _ _ _ | const _ _ _ _ | lit _ _ _ =>
    exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbEAnnotInferRes.err.inj h; exact ⟨hinv, .refl _⟩⟩
  | fvar hh mm idx ty =>
    dsimp only
    by_cases hlt : Nat.blt idx d = true
    · rw [ite_eq_left hlt]
      have hidxLt : idx < d := nat_lt_of_blt_u hlt
      have hltBase : idx < nbeLetFVarBase := Nat.lt_of_lt_of_le hidxLt hdLe
      have hnone : st.lets.getVal? idx = none := by
        unfold NbELetStore.getVal?
        rw [ite_eq_left (show Nat.blt idx nbeLetFVarBase = true from Nat.ble_eq_true_of_le hltBase)]
      have hfvExp : expandLets st.lets (HExpr.fvar hh mm idx ty).toExpr = .fvar idx (expandLets st.lets ty.toExpr) :=
        expandLets_fvar_of_getVal_none st.lets hnone
      have htyCr : (expandLets st.lets ty.toExpr).constsResolve (envAt st.taskLimit) = true :=
        he.2.2.1 (idx, expandLets st.lets ty.toExpr) (by rw [hfvExp]; simp [Expr.fvarLeaves])
      have hinfF : Infer (envAt st.taskLimit) .full d (expandLets st.lets (HExpr.fvar hh mm idx ty).toExpr)
          (expandLets st.lets ty.toExpr) := by rw [hfvExp]; exact .fvar hidxLt
      exact ⟨fun ea' ty' st' h => by
        obtain ⟨rfl, rfl, rfl⟩ := NbEAnnotInferRes.ok.inj h
        exact ⟨hinv, .refl _, ⟨he.1, he.2.1, by rw [hfvExp]; exact htyCr⟩,
          ⟨he.1.inv_fvar, he.2.1.2, htyCr⟩, hfrE, (rules_infer_fl htc'.envWF hinfF hfrE).1,
          by rw [hfvExp]; exact .fvar hidxLt, he.2.2.2, hinfF⟩,
        fun _ h => nomatch h⟩
    · rw [ite_eq_right hlt]
      by_cases hcl : st.lets.checkLetFVar idx d ty = true
      · rw [ite_eq_left hcl]
        obtain ⟨v, hgv, hexpF, _, _, htyCr, hvCr, hlpV, hinfF⟩ :=
          NbELetStore.checkLetFVar_sound hinv.letsInv (htl.storeClosed st.taskLimit) hcl
        have hAnnF : Annot d (expandLets st.lets (HExpr.fvar hh mm idx ty).toExpr)
            (expandLets st.lets (HExpr.fvar hh mm idx ty).toExpr) :=
          annot_refl_of_noLet_wscopedB (exprNoLet_of_infer_full hinfF) (nbEFrame_wscopedB hfrE) hfrE.2.1
        exact ⟨fun ea' ty' st' h => by
          obtain ⟨rfl, rfl, rfl⟩ := NbEAnnotInferRes.ok.inj h
          exact ⟨hinv, .refl _, ⟨he.1, he.2.1, by rw [HExpr.toExpr, hexpF]; exact hvCr⟩,
            ⟨he.1.inv_fvar, he.2.1.2, htyCr⟩, hfrE, (rules_infer_fl htc'.envWF hinfF hfrE).1,
            hAnnF, by rw [HExpr.toExpr, hexpF]; exact hlpV, hinfF⟩,
          fun _ h => nomatch h⟩
      · rw [ite_eq_right hcl]
        exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbEAnnotInferRes.err.inj h; exact ⟨hinv, .refl _⟩⟩
  | app hh mm f a =>
    dsimp only
    let eApp := HExpr.app hh mm f a
    have hspSpec : Expr.mkAppN (hCollectAppSpineAcc eApp []).fn.toExpr
        ((hCollectAppSpineAcc eApp []).args.map HExpr.toExpr) = eApp.toExpr := by
      have hs := hCollectAppSpineAcc_spec he.1 (acc := []) (fun _ hx => nomatch hx)
      rw [hs.2.2.1, hs.2.2.2, List.map_nil, List.append_nil]; exact expr_mkAppN_getApp eApp.toExpr
    have hspIn := hCollectAppSpineAcc_unannInOk (acc := []) he (fun _ hm => nomatch hm)
    have hspExp : expandLets st.lets eApp.toExpr =
        Expr.mkAppN (expandLets st.lets (hCollectAppSpineAcc eApp []).fn.toExpr)
          ((hCollectAppSpineAcc eApp []).args.map (fun x => expandLets st.lets x.toExpr)) := by
      rw [← hspSpec, expandLets_mkAppN, List.map_map]; rfl
    have hfrSp := nbEFrame_mkAppN_inv (hspExp ▸ hfrE)
    have hanFn := ih.annotInferUnann baseDepth d (hCollectAppSpineAcc eApp []).fn st hdLe hinv hlim hspIn.1 hfrSp.1
    cases hr1 : nbeAnnotInferUnann fuel taskCtx tLim lps baseDepth d (hCollectAppSpineAcc eApp []).fn st with
    | err st1 =>
      dsimp only; obtain ⟨hi1, hs1⟩ := hanFn.2 st1 hr1
      exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbEAnnotInferRes.err.inj h; exact ⟨hi1, hs1⟩⟩
    | ok fn' tf st1 =>
      dsimp only
      obtain ⟨hi1, hs1, hfn'Ok, htfOk, hfrFn', _, hAnnFn, hlpFn', hinfFn, _⟩ := hanFn.1 fn' tf st1 hr1
      have hargs1 : ∀ x ∈ (hCollectAppSpineAcc eApp []).args,
          NbEUnannInOk (envAt st1.taskLimit) lps st1.lets x ∧ NbEFrame d (expandLets st1.lets x.toExpr) :=
        fun x hx => ⟨hs1.unannInOk hinv hi1 (hspIn.2 x hx),
          by rw [hs1.expandEq hinv hi1 (hspIn.2 x hx).2.1]
             exact hfrSp.2 _ (List.mem_map_of_mem hx)⟩
      have hsp := ih.annotInferAppSpine baseDepth d (expandLets st.lets (hCollectAppSpineAcc eApp []).fn.toExpr)
        fn' tf [] (hCollectAppSpineAcc eApp []).args st1 hdLe hi1 (hs1.limEq.trans hlim)
        (hs1.limEq ▸ hfn'Ok) hfrFn' hlpFn' hfrSp.1 hAnnFn (hs1.limEq ▸ htfOk)
        (fun _ hm => nomatch hm) hargs1
        ⟨expandLets st1.lets tf.toExpr, hs1.limEq ▸ hinfFn,
         by rw [List.map_nil, Expr.instantiateList_nil]; exact .refl,
         fun _ => by rw [List.map_nil, Expr.instantiateList_nil]⟩
      refine ⟨fun eOut tyOut st' h => ?_, fun st' h => let r := hsp.2 st' h; ⟨r.1, hs1.trans r.2⟩⟩
      obtain ⟨hi2, hs2, heOutOk, htyOutOk, hfrOut, hfrTyOut, hAnnOut, hlpOut, hinfOut⟩ := hsp.1 eOut tyOut st' h
      rw [hs1.limEq] at heOutOk htyOutOk hinfOut
      have hargsMapEq : (hCollectAppSpineAcc eApp []).args.map (fun x => expandLets st1.lets x.toExpr) =
          (hCollectAppSpineAcc eApp []).args.map (fun x => expandLets st.lets x.toExpr) := by
        apply List.map_congr_left; intro x hx; exact hs1.expandEq hinv hi1 (hspIn.2 x hx).2.1
      rw [hargsMapEq, ← hspExp] at hAnnOut
      exact ⟨hi2, hs1.trans hs2, heOutOk, htyOutOk, hfrOut, hfrTyOut, hAnnOut, hlpOut, hinfOut⟩
  | letE hh mm ty v b lm =>
    dsimp only
    exact nbeUnann_letE_prep (fuel := fuel) (baseDepth := baseDepth) (d := d) htl htc ih
      (fErr := NbEAnnotInferRes.err)
      (fOk := fun bOpen st6 => nbeAnnotInferUnann fuel taskCtx tLim lps baseDepth d bOpen st6)
      (P := fun res =>
        (∀ ea tyOut st', res = .ok ea tyOut st' →
          NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
          NbEExprOk (envAt st.taskLimit) st'.lets ea ∧
          NbEExprOk (envAt st.taskLimit) st'.lets tyOut ∧
          NbEFrame d (expandLets st'.lets ea.toExpr) ∧
          NbEFrame d (expandLets st'.lets tyOut.toExpr) ∧
          Annot d (expandLets st.lets (HExpr.letE hh mm ty v b lm).toExpr) (expandLets st'.lets ea.toExpr) ∧
          (expandLets st'.lets ea.toExpr).allLevelParamsDefined lps = true ∧
          Infer (envAt st.taskLimit) .full d (expandLets st'.lets ea.toExpr) (expandLets st'.lets tyOut.toExpr)) ∧
        (∀ st', res = .err st' → NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st'))
      hdLe hinv hlim he hfrE
      (fun st' hi' hs' => ⟨(fun _ _ _ h => nomatch h), fun st'' h => by obtain rfl := NbEAnnotInferRes.err.inj h; exact ⟨hi', hs'⟩⟩)
      (fun bOpen st6 vExp hi6 hs6 hboIn hfrBo hAnnV hboExp => by
        have hanB := ih.annotInferUnann baseDepth d bOpen st6 hdLe hi6 (hs6.limEq.trans hlim) hboIn hfrBo
        refine ⟨fun ea tyOut st' h => ?_, fun st' h => let r := hanB.2 st' h; ⟨r.1, hs6.trans r.2⟩⟩
        obtain ⟨hi', hs', heaOk, htyOk, hfrEa, hfrTy, hAnnB, hlpEa, hinfEa, _⟩ := hanB.1 ea tyOut st' h
        rw [hs6.limEq] at heaOk htyOk hinfEa
        rw [hboExp] at hAnnB
        exact ⟨hi', hs6.trans hs', heaOk, htyOk, hfrEa, hfrTy,
          by rw [HExpr.toExpr, expandLets_letE]; exact .letE' hAnnV hAnnB, hlpEa, hinfEa⟩)
  | forallE hh mm ty body mb =>
    dsimp only
    by_cases hbad : (!Nat.blt d nbeLetFVarBase) = true
    · rw [ite_eq_left hbad]
      exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbEAnnotInferRes.err.inj h; exact ⟨hinv, .refl _⟩⟩
    · rw [ite_eq_right hbad]
      have hdLt : d < nbeLetFVarBase := by
        cases hb : Nat.blt d nbeLetFVarBase with
        | true => exact nat_lt_of_blt_u hb
        | false => rw [hb] at hbad; exact absurd rfl hbad
      obtain ⟨htyW, hbodyW⟩ := he.1.inv_forallE
      have hBel := he.2.1; simp only [HExpr.toExpr, Expr.letsBelow] at hBel
      have hlpE := he.2.2.2; rw [HExpr.toExpr, expandLets_forallE] at hlpE
      simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at hlpE
      obtain ⟨hwE, hlbE, hlE⟩ := hfrE
      rw [HExpr.toExpr, expandLets_forallE] at hwE hlbE hlE
      simp only [Expr.WScoped] at hwE; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlbE
      have hfrTy : NbEFrame d (expandLets st.lets ty.toExpr) :=
        ⟨hwE.1, hlbE.1, fun l h => hlE l (by simp [Expr.fvarLeaves, h])⟩
      have htyIn : NbEUnannInOk (envAt st.taskLimit) lps st.lets ty :=
        ⟨htyW, hBel.1, fun l h => he.2.2.1 l (by rw [HExpr.toExpr, expandLets_forallE]; simp [Expr.fvarLeaves, h]), hlpE.1.1⟩
      have h1 := ih.annotInferUnann baseDepth d ty st hdLe hinv hlim htyIn hfrTy
      cases hr1 : nbeAnnotInferUnann fuel taskCtx tLim lps baseDepth d ty st with
      | err st1 =>
        dsimp only; obtain ⟨hi1, hs1⟩ := h1.2 st1 hr1
        exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbEAnnotInferRes.err.inj h; exact ⟨hi1, hs1⟩⟩
      | ok ty' sty st1 =>
        dsimp only
        obtain ⟨hi1, hs1, hty'Ok, hstyOk, hfrTy', hfrSty, hAnnTy, hlpTy', hinfTy', _⟩ := h1.1 ty' sty st1 hr1
        have hes := nbeEnsureSort_sound (fuel := fuel) htl htc hdLe hi1 (hs1.limEq.trans hlim)
          (hs1.limEq ▸ hstyOk) (nbEFrame_wscopedB hfrSty)
        cases hr2 : nbeEnsureSort fuel taskCtx d sty st1 with
        | mk uOpt st2 =>
          rw [hr2] at hes; dsimp only at hes ⊢
          have hs02 := hs1.trans hes.2.1.toStateStep
          cases uOpt with
          | none =>
            exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbEAnnotInferRes.err.inj h; exact ⟨hes.1, hs02⟩⟩
          | some u =>
            dsimp only
            have hredU : Red (envAt st.taskLimit) d (expandLets st1.lets sty.toExpr) (.sort u) := by
              have hr := hes.2.2 u rfl; rwa [hs1.limEq] at hr
            have hifv := NbEWorkerState.internFVarS_spec hes.1 d hty'Ok.1
            cases hr2a : st2.internFVarS d ty' with
            | mk fv st2a =>
              rw [hr2a] at hifv; dsimp only at hifv ⊢
              obtain ⟨hfvW, hfvTo, hi2a, hs2a⟩ := hifv
              have hs02a := hs02.trans hs2a
              have hs12a := hes.2.1.toStateStep.trans hs2a
              have hty'Exp2a := hs12a.expandEq hi1 hi2a hty'Ok.2.1
              have hnoneD : st2a.lets.getVal? d = none := by
                unfold NbELetStore.getVal?
                rw [ite_eq_left (show Nat.blt d nbeLetFVarBase = true from Nat.ble_eq_true_of_le hdLt)]
              have hfvExp : expandLets st2a.lets fv.toExpr = .fvar d (expandLets st1.lets ty'.toExpr) := by
                rw [hfvTo, expandLets_fvar_of_getVal_none st2a.lets hnoneD, hty'Exp2a]
              have hfvBel : fv.toExpr.letsBelow st2a.lets.count.toNat := by
                rw [hfvTo]; exact ⟨fun h => absurd h (by omega), hty'Ok.2.1.mono hs12a.letsExt.countLe⟩
              have hinstB := NbEWorkerState.inst1S_spec hi2a (d := 0) hbodyW hfvW
              cases hr2b : st2a.inst1S body fv 0 with
              | mk bOpen st2b =>
                rw [hr2b] at hinstB; dsimp only at hinstB ⊢
                obtain ⟨hboW, hboTo, hi2b, hs2b⟩ := hinstB
                have hs02b := hs02a.trans hs2b
                have hboBel : bOpen.toExpr.letsBelow st2b.lets.count.toNat := by
                  rw [hboTo]
                  exact instantiate1_letsBelow (hfvBel.mono hs2b.letsExt.countLe) 0 (hBel.2.mono hs02b.letsExt.countLe)
                have hboExp : expandLets st2b.lets bOpen.toExpr =
                    (expandLets st.lets body.toExpr).instantiate1 (.fvar d (expandLets st1.lets ty'.toExpr)) 0 := by
                  rw [hboTo, expandLets_instantiate1 hi2b.letsInv, hs02b.expandEq hinv hi2b hBel.2,
                      hs2b.expandEq hi2a hi2b hfvBel, hfvExp]
                have hfvFr : NbEFrame (d + 1) (.fvar d (expandLets st1.lets ty'.toExpr)) :=
                  ⟨by simp only [Expr.WScoped]; exact ⟨Nat.lt_succ_self d, hfrTy'.1⟩, rfl,
                   fun l hl => by
                     simp only [Expr.fvarLeaves, List.mem_cons] at hl
                     rcases hl with rfl | hm; exact hfrTy'.2.1; exact hfrTy'.2.2 l hm⟩
                have hfrBo : NbEFrame (d + 1) ((expandLets st.lets body.toExpr).instantiate1 (.fvar d (expandLets st1.lets ty'.toExpr)) 0) :=
                  ⟨Expr.WScoped.instantiate1_gen hfvFr.1 0
                     (Expr.WScoped.of_wscopedB (wscopedB_mono (Nat.le_succ _) (Expr.WScoped.to_wscopedB hwE.2))),
                   lbb_inst1_u rfl hlbE.2,
                   fun l hl => by
                     rcases Expr.fvarLeaves_instantiate1 _ 0 hl with hm | hm
                     · exact hlE l (by simp [Expr.fvarLeaves, hm])
                     · exact hfvFr.2.2 l hm⟩
                have hfvrBo : NbEFVarTypesRes (envAt st.taskLimit)
                    ((expandLets st.lets body.toExpr).instantiate1 (.fvar d (expandLets st1.lets ty'.toExpr)) 0) :=
                  fun l hl => by
                    rcases Expr.fvarLeaves_instantiate1 _ 0 hl with hm | hm
                    · exact he.2.2.1 l (by rw [HExpr.toExpr, expandLets_forallE]; simp [Expr.fvarLeaves, hm])
                    · simp only [Expr.fvarLeaves, List.mem_cons] at hm
                      rcases hm with rfl | hm'; exact hty'Ok.2.2; exact nbEFVarTypesRes_of_constsResolve hty'Ok.2.2 l hm'
                have hboIn : NbEUnannInOk (envAt st2b.taskLimit) lps st2b.lets bOpen :=
                  ⟨hboW, hboBel, by rw [hs02b.limEq, hboExp]; exact hfvrBo,
                   by rw [hboExp]; exact allLevelParamsDefined_instantiate1_gen (by simpa [Expr.allLevelParamsDefined] using hlpTy') 0 hlpE.1.2⟩
                have h3 := ih.annotInferUnann baseDepth (d + 1) bOpen st2b (by omega) hi2b
                  (hs02b.limEq.trans hlim) hboIn (by rw [hboExp]; exact hfrBo)
                cases hr3 : nbeAnnotInferUnann fuel taskCtx tLim lps baseDepth (d + 1) bOpen st2b with
                | err st3 =>
                  dsimp only; obtain ⟨hi3, hs3⟩ := h3.2 st3 hr3
                  exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbEAnnotInferRes.err.inj h; exact ⟨hi3, hs02b.trans hs3⟩⟩
                | ok b' sbody st3 =>
                  dsimp only
                  obtain ⟨hi3, hs3, hb'Ok, hsbOk, hfrB', hfrSb, hAnnB, hlpB', hinfB', _⟩ := h3.1 b' sbody st3 hr3
                  have hs03 := hs02b.trans hs3
                  rw [hs02b.limEq] at hb'Ok hsbOk hinfB'; rw [hboExp] at hAnnB
                  have hesV := nbeEnsureSort_sound (fuel := fuel) htl htc (by omega) hi3
                    (hs03.limEq.trans hlim) (hs03.limEq ▸ hsbOk) (nbEFrame_wscopedB hfrSb)
                  cases hr4 : nbeEnsureSort fuel taskCtx (d + 1) sbody st3 with
                  | mk vOpt st4 =>
                    rw [hr4] at hesV; dsimp only at hesV ⊢
                    have hs04 := hs03.trans hesV.2.1.toStateStep
                    have hs14 := hs12a.trans (hs2b.trans (hs3.trans hesV.2.1.toStateStep))
                    cases vOpt with
                    | none =>
                      exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbEAnnotInferRes.err.inj h; exact ⟨hesV.1, hs04⟩⟩
                    | some v =>
                      dsimp only
                      have hredV : Red (envAt st.taskLimit) (d + 1) (expandLets st3.lets sbody.toExpr) (.sort v) := by
                        have hr := hesV.2.2 v rfl; rwa [hs03.limEq] at hr
                      by_cases hpd : pwParamsDefinedFO lps (Level.zeronessOf v) = true
                      · rw [ite_eq_left hpd]
                        have hpwDef : (Level.zeronessOf v).paramsDefined lps = true := by
                          rw [← pwParamsDefinedFO_eq lps _]; exact hpd
                        have hab := NbEWorkerState.abstract1S_spec hesV.1 (d := d) (k := 0) hb'Ok.1 (hesV.2.1.letsEq ▸ hb'Ok.2.1)
                        cases hr5 : st4.abstract1S b' d 0 with
                        | mk bAbs st5 =>
                          rw [hr5] at hab; dsimp only at hab ⊢
                          obtain ⟨hbAW, hbANo, hbATo0, hi5, hs5⟩ := hab
                          have hbATo : bAbs.toExpr = (expandLets st3.lets b'.toExpr).abstract1 d 0 := by
                            rw [hbATo0, hesV.2.1.letsEq]
                          have hbABel : bAbs.toExpr.letsBelow st5.lets.count.toNat :=
                            (letsBelow_zero_of_hHasNoLetFVar hbAW hbANo).mono (Nat.zero_le _)
                          have hif := NbEWorkerState.internForallES_spec hi5 hty'Ok.1 hbAW { mb with pw := Level.zeronessOf v }
                          cases hr6 : st5.internForallES ty' bAbs { mb with pw := Level.zeronessOf v } with
                          | mk e' st6 =>
                            rw [hr6] at hif; dsimp only at hif ⊢
                            obtain ⟨he'W, he'To, hi6, hs6⟩ := hif
                            have hs06 := hs04.trans (hs5.trans hs6)
                            have hs16 := hs14.trans (hs5.trans hs6)
                            have he'Bel : e'.toExpr.letsBelow st6.lets.count.toNat := by
                              rw [he'To]; exact ⟨hty'Ok.2.1.mono hs16.letsExt.countLe, hbABel.mono hs6.letsExt.countLe⟩
                            have he'Exp : expandLets st6.lets e'.toExpr =
                                Expr.forallE (expandLets st1.lets ty'.toExpr)
                                  ((expandLets st3.lets b'.toExpr).abstract1 d 0)
                                  { mb with pw := Level.zeronessOf v } := by
                              rw [he'To, expandLets_forallE, hs16.expandEq hi1 hi6 hty'Ok.2.1,
                                  expandLets_of_hHasNoLetFVar st6.lets hbAW hbANo, hbATo]
                            have hroundB' := abstract1_instantiate1_of_leavesSub hwE.2 hfrTy'.1 hfrB'.2.1 (annot_frame hAnnB hfrBo).2
                            have hinfOut : Infer (envAt st.taskLimit) .full d (expandLets st6.lets e'.toExpr)
                                (expandLets st6.lets (HExpr.mkSort (.imax u v)).toExpr) := by
                              rw [he'Exp, HExpr.toExpr_mkSort, expandLets_sort]
                              exact .forallE hinfTy' hredU (hroundB'.symm ▸ hinfB') hredV rfl
                            have hAnnOut : Annot d (expandLets st.lets (HExpr.forallE hh mm ty body mb).toExpr)
                                (expandLets st6.lets e'.toExpr) := by
                              rw [HExpr.toExpr, expandLets_forallE, he'Exp]; exact .forallE hAnnTy hAnnB
                            exact ⟨fun ea' tyOut' st' h => by
                              obtain ⟨rfl, rfl, rfl⟩ := NbEAnnotInferRes.ok.inj h
                              refine ⟨hi6, hs06, ⟨he'W, he'Bel, ?_⟩,
                                ⟨HExpr.Wf.sort _, by rw [HExpr.toExpr_mkSort]; trivial, by rw [HExpr.toExpr_mkSort, expandLets_sort]; rfl⟩,
                                (annot_frame hAnnOut ⟨by rw [HExpr.toExpr, expandLets_forallE]; simp only [Expr.WScoped]; exact hwE,
                                  by rw [HExpr.toExpr, expandLets_forallE]; simp only [Expr.looseBVarsBounded, Bool.and_eq_true]; exact hlbE,
                                  by rw [HExpr.toExpr, expandLets_forallE]; exact hlE⟩).1,
                                by rw [HExpr.toExpr_mkSort, expandLets_sort]; exact nbEFrame_of_not_hasFvar rfl rfl,
                                hAnnOut, ?_, hinfOut⟩
                              · rw [he'Exp]; simp only [Expr.constsResolve, Bool.and_eq_true]
                                exact ⟨hty'Ok.2.2, constsResolve_abstract1 d _ 0 hb'Ok.2.2⟩
                              · rw [he'Exp]; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true]
                                exact ⟨⟨hlpTy', allLevelParamsDefined_abstract1 0 hlpB'⟩, hpwDef⟩,
                              fun _ h => nomatch h⟩
                      · rw [ite_eq_right hpd]
                        exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbEAnnotInferRes.err.inj h; exact ⟨hesV.1, hs04⟩⟩
  | lam hh mm ty body mb =>
    dsimp only
    by_cases hbad : (!Nat.blt d nbeLetFVarBase) = true
    · rw [ite_eq_left hbad]
      exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbEAnnotInferRes.err.inj h; exact ⟨hinv, .refl _⟩⟩
    · rw [ite_eq_right hbad]
      have hdLt : d < nbeLetFVarBase := by
        cases hb : Nat.blt d nbeLetFVarBase with
        | true => exact nat_lt_of_blt_u hb
        | false => rw [hb] at hbad; exact absurd rfl hbad
      obtain ⟨htyW, hbodyW⟩ := he.1.inv_lam
      have hBel := he.2.1; simp only [HExpr.toExpr, Expr.letsBelow] at hBel
      have hlpE := he.2.2.2; rw [HExpr.toExpr, expandLets_lam] at hlpE
      simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at hlpE
      obtain ⟨hwE, hlbE, hlE⟩ := hfrE
      rw [HExpr.toExpr, expandLets_lam] at hwE hlbE hlE
      simp only [Expr.WScoped] at hwE; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlbE
      have hfrTy : NbEFrame d (expandLets st.lets ty.toExpr) :=
        ⟨hwE.1, hlbE.1, fun l h => hlE l (by simp [Expr.fvarLeaves, h])⟩
      have htyIn : NbEUnannInOk (envAt st.taskLimit) lps st.lets ty :=
        ⟨htyW, hBel.1, fun l h => he.2.2.1 l (by rw [HExpr.toExpr, expandLets_lam]; simp [Expr.fvarLeaves, h]), hlpE.1.1⟩
      have h1 := ih.annotInferUnann baseDepth d ty st hdLe hinv hlim htyIn hfrTy
      cases hr1 : nbeAnnotInferUnann fuel taskCtx tLim lps baseDepth d ty st with
      | err st1 =>
        dsimp only; obtain ⟨hi1, hs1⟩ := h1.2 st1 hr1
        exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbEAnnotInferRes.err.inj h; exact ⟨hi1, hs1⟩⟩
      | ok ty' sty st1 =>
        dsimp only
        obtain ⟨hi1, hs1, hty'Ok, hstyOk, hfrTy', hfrSty, hAnnTy, hlpTy', hinfTy', _⟩ := h1.1 ty' sty st1 hr1
        have hes := nbeEnsureSort_sound (fuel := fuel) htl htc hdLe hi1 (hs1.limEq.trans hlim)
          (hs1.limEq ▸ hstyOk) (nbEFrame_wscopedB hfrSty)
        cases hr2 : nbeEnsureSort fuel taskCtx d sty st1 with
        | mk uOpt st2 =>
          rw [hr2] at hes; dsimp only at hes ⊢
          have hs02 := hs1.trans hes.2.1.toStateStep
          cases uOpt with
          | none =>
            exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbEAnnotInferRes.err.inj h; exact ⟨hes.1, hs02⟩⟩
          | some u =>
            dsimp only
            have hredU : Red (envAt st.taskLimit) d (expandLets st1.lets sty.toExpr) (.sort u) := by
              have hr := hes.2.2 u rfl; rwa [hs1.limEq] at hr
            have hifv := NbEWorkerState.internFVarS_spec hes.1 d hty'Ok.1
            cases hr2a : st2.internFVarS d ty' with
            | mk fv st2a =>
              rw [hr2a] at hifv; dsimp only at hifv ⊢
              obtain ⟨hfvW, hfvTo, hi2a, hs2a⟩ := hifv
              have hs02a := hs02.trans hs2a
              have hs12a := hes.2.1.toStateStep.trans hs2a
              have hty'Exp2a := hs12a.expandEq hi1 hi2a hty'Ok.2.1
              have hnoneD : st2a.lets.getVal? d = none := by
                unfold NbELetStore.getVal?
                rw [ite_eq_left (show Nat.blt d nbeLetFVarBase = true from Nat.ble_eq_true_of_le hdLt)]
              have hfvExp : expandLets st2a.lets fv.toExpr = .fvar d (expandLets st1.lets ty'.toExpr) := by
                rw [hfvTo, expandLets_fvar_of_getVal_none st2a.lets hnoneD, hty'Exp2a]
              have hfvBel : fv.toExpr.letsBelow st2a.lets.count.toNat := by
                rw [hfvTo]; exact ⟨fun h => absurd h (by omega), hty'Ok.2.1.mono hs12a.letsExt.countLe⟩
              have hinstB := NbEWorkerState.inst1S_spec hi2a (d := 0) hbodyW hfvW
              cases hr2b : st2a.inst1S body fv 0 with
              | mk bOpen st2b =>
                rw [hr2b] at hinstB; dsimp only at hinstB ⊢
                obtain ⟨hboW, hboTo, hi2b, hs2b⟩ := hinstB
                have hs02b := hs02a.trans hs2b
                have hboBel : bOpen.toExpr.letsBelow st2b.lets.count.toNat := by
                  rw [hboTo]
                  exact instantiate1_letsBelow (hfvBel.mono hs2b.letsExt.countLe) 0 (hBel.2.mono hs02b.letsExt.countLe)
                have hboExp : expandLets st2b.lets bOpen.toExpr =
                    (expandLets st.lets body.toExpr).instantiate1 (.fvar d (expandLets st1.lets ty'.toExpr)) 0 := by
                  rw [hboTo, expandLets_instantiate1 hi2b.letsInv, hs02b.expandEq hinv hi2b hBel.2,
                      hs2b.expandEq hi2a hi2b hfvBel, hfvExp]
                have hfvFr : NbEFrame (d + 1) (.fvar d (expandLets st1.lets ty'.toExpr)) :=
                  ⟨by simp only [Expr.WScoped]; exact ⟨Nat.lt_succ_self d, hfrTy'.1⟩, rfl,
                   fun l hl => by
                     simp only [Expr.fvarLeaves, List.mem_cons] at hl
                     rcases hl with rfl | hm; exact hfrTy'.2.1; exact hfrTy'.2.2 l hm⟩
                have hfrBo : NbEFrame (d + 1) ((expandLets st.lets body.toExpr).instantiate1 (.fvar d (expandLets st1.lets ty'.toExpr)) 0) :=
                  ⟨Expr.WScoped.instantiate1_gen hfvFr.1 0
                     (Expr.WScoped.of_wscopedB (wscopedB_mono (Nat.le_succ _) (Expr.WScoped.to_wscopedB hwE.2))),
                   lbb_inst1_u rfl hlbE.2,
                   fun l hl => by
                     rcases Expr.fvarLeaves_instantiate1 _ 0 hl with hm | hm
                     · exact hlE l (by simp [Expr.fvarLeaves, hm])
                     · exact hfvFr.2.2 l hm⟩
                have hfvrBo : NbEFVarTypesRes (envAt st.taskLimit)
                    ((expandLets st.lets body.toExpr).instantiate1 (.fvar d (expandLets st1.lets ty'.toExpr)) 0) :=
                  fun l hl => by
                    rcases Expr.fvarLeaves_instantiate1 _ 0 hl with hm | hm
                    · exact he.2.2.1 l (by rw [HExpr.toExpr, expandLets_lam]; simp [Expr.fvarLeaves, hm])
                    · simp only [Expr.fvarLeaves, List.mem_cons] at hm
                      rcases hm with rfl | hm'; exact hty'Ok.2.2; exact nbEFVarTypesRes_of_constsResolve hty'Ok.2.2 l hm'
                have hboIn : NbEUnannInOk (envAt st2b.taskLimit) lps st2b.lets bOpen :=
                  ⟨hboW, hboBel, by rw [hs02b.limEq, hboExp]; exact hfvrBo,
                   by rw [hboExp]; exact allLevelParamsDefined_instantiate1_gen (by simpa [Expr.allLevelParamsDefined] using hlpTy') 0 hlpE.1.2⟩
                have h3 := ih.annotInferUnann baseDepth (d + 1) bOpen st2b (by omega) hi2b
                  (hs02b.limEq.trans hlim) hboIn (by rw [hboExp]; exact hfrBo)
                cases hr3 : nbeAnnotInferUnann fuel taskCtx tLim lps baseDepth (d + 1) bOpen st2b with
                | err st3 =>
                  dsimp only; obtain ⟨hi3, hs3⟩ := h3.2 st3 hr3
                  exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbEAnnotInferRes.err.inj h; exact ⟨hi3, hs02b.trans hs3⟩⟩
                | ok b' bt st3 =>
                  dsimp only
                  obtain ⟨hi3, hs3, hb'Ok, hbtOk, hfrB', hfrBt, hAnnB, hlpB', hinfB', _⟩ := h3.1 b' bt st3 hr3
                  have hs03 := hs02b.trans hs3
                  rw [hs02b.limEq] at hb'Ok hbtOk hinfB'; rw [hboExp] at hAnnB
                  have hpwSpec :
                      let r := match nbeLamPw st3.lets b' with
                        | some pwI => (some pwI, st3)
                        | none => nbeTypeSortPW fuel taskCtx (d + 1) bt st3
                      NbEWorkerInv ctxF envAt lps r.2 ∧ NbERedStep st3 r.2 ∧
                      (∀ pw, r.1 = some pw →
                        (expandLets st3.lets b'.toExpr).lamPw = some pw ∨
                        NbEPwCert (envAt st.taskLimit) (d + 1) (expandLets st3.lets bt.toExpr) pw) := by
                    dsimp only
                    cases hlp : nbeLamPw st3.lets b' with
                    | some pwI =>
                      dsimp only
                      refine ⟨hi3, .refl _, fun pw h => ?_⟩
                      obtain rfl := Option.some.inj h
                      exact Or.inl (by rw [← nbeLamPw_eq hi3.letsInv.wf hb'Ok.2.1]; exact hlp)
                    | none =>
                      dsimp only
                      have hts := nbeTypeSortPW_sound (fuel := fuel) htl htc (by omega) hi3
                        (hs03.limEq.trans hlim) (hs03.limEq ▸ hbtOk) (nbEFrame_wscopedB hfrBt)
                      exact ⟨hts.1, hts.2.1, fun pw h => Or.inr (by have hc := hts.2.2 pw h; rwa [hs03.limEq] at hc)⟩
                  cases hr4 : (match nbeLamPw st3.lets b' with
                      | some pwI => (some pwI, st3)
                      | none => nbeTypeSortPW fuel taskCtx (d + 1) bt st3) with
                  | mk pwOpt st4 =>
                    rw [hr4] at hpwSpec; dsimp only at hpwSpec ⊢
                    obtain ⟨hi4, hs4, hpwOk⟩ := hpwSpec
                    have hs04 := hs03.trans hs4.toStateStep
                    have hs14 := hs12a.trans (hs2b.trans (hs3.trans hs4.toStateStep))
                    cases pwOpt with
                    | none =>
                      exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbEAnnotInferRes.err.inj h; exact ⟨hi4, hs04⟩⟩
                    | some pw =>
                      dsimp only
                      by_cases hpd : pwParamsDefinedFO lps pw = true
                      · rw [ite_eq_left hpd]
                        have hpwDef : pw.paramsDefined lps = true := by rw [← pwParamsDefinedFO_eq lps pw]; exact hpd
                        let mb' : BinderMeta := { mb with pw }
                        have hab1 := NbEWorkerState.abstract1S_spec hi4 (d := d) (k := 0) hb'Ok.1 (hs4.letsEq ▸ hb'Ok.2.1)
                        cases hr5 : st4.abstract1S b' d 0 with
                        | mk bAbs st5 =>
                          rw [hr5] at hab1; dsimp only at hab1 ⊢
                          obtain ⟨hbAW, hbANo, hbATo0, hi5, hs5⟩ := hab1
                          have hbATo : bAbs.toExpr = (expandLets st3.lets b'.toExpr).abstract1 d 0 := by
                            rw [hbATo0, hs4.letsEq]
                          have hbABel : bAbs.toExpr.letsBelow st5.lets.count.toNat :=
                            (letsBelow_zero_of_hHasNoLetFVar hbAW hbANo).mono (Nat.zero_le _)
                          have hilam := NbEWorkerState.internLamS_spec hi5 hty'Ok.1 hbAW mb'
                          cases hr6 : st5.internLamS ty' bAbs mb' with
                          | mk e' st6 =>
                            rw [hr6] at hilam; dsimp only at hilam ⊢
                            obtain ⟨he'W, he'To, hi6, hs6⟩ := hilam
                            have hs56 := hs5.trans hs6
                            have hab2 := NbEWorkerState.abstract1S_spec hi6 (d := d) (k := 0) hbtOk.1
                              ((hs4.letsEq ▸ hbtOk.2.1).mono hs56.letsExt.countLe)
                            cases hr7 : st6.abstract1S bt d 0 with
                            | mk btAbs st7 =>
                              rw [hr7] at hab2; dsimp only at hab2 ⊢
                              obtain ⟨hbtAW, hbtANo, hbtATo0, hi7, hs7⟩ := hab2
                              have hbtATo : btAbs.toExpr = (expandLets st3.lets bt.toExpr).abstract1 d 0 := by
                                rw [hbtATo0, hs56.expandEq hi4 hi6 (hs4.letsEq ▸ hbtOk.2.1), hs4.letsEq]
                              have hbtABel : btAbs.toExpr.letsBelow st7.lets.count.toNat :=
                                (letsBelow_zero_of_hHasNoLetFVar hbtAW hbtANo).mono (Nat.zero_le _)
                              have hifo := NbEWorkerState.internForallES_spec hi7 hty'Ok.1 hbtAW mb'
                              cases hr8 : st7.internForallES ty' btAbs mb' with
                              | mk tyOut st8 =>
                                rw [hr8] at hifo; dsimp only at hifo ⊢
                                obtain ⟨htoW, htoTo, hi8, hs8⟩ := hifo
                                have hs08 := hs04.trans (hs56.trans (hs7.trans hs8))
                                have hs18 := hs14.trans (hs56.trans (hs7.trans hs8))
                                have he'Bel : e'.toExpr.letsBelow st8.lets.count.toNat := by
                                  rw [he'To]; exact ⟨hty'Ok.2.1.mono hs18.letsExt.countLe,
                                    (hbABel.mono hs6.letsExt.countLe).mono (hs7.trans hs8).letsExt.countLe⟩
                                have htoBel : tyOut.toExpr.letsBelow st8.lets.count.toNat := by
                                  rw [htoTo]; exact ⟨hty'Ok.2.1.mono hs18.letsExt.countLe, hbtABel.mono hs8.letsExt.countLe⟩
                                have he'Exp : expandLets st8.lets e'.toExpr =
                                    Expr.lam (expandLets st1.lets ty'.toExpr)
                                      ((expandLets st3.lets b'.toExpr).abstract1 d 0) mb' := by
                                  rw [he'To, expandLets_lam, hs18.expandEq hi1 hi8 hty'Ok.2.1,
                                      expandLets_of_hHasNoLetFVar st8.lets hbAW hbANo, hbATo]
                                have htoExp : expandLets st8.lets tyOut.toExpr =
                                    Expr.forallE (expandLets st1.lets ty'.toExpr)
                                      ((expandLets st3.lets bt.toExpr).abstract1 d 0) mb' := by
                                  rw [htoTo, expandLets_forallE, hs18.expandEq hi1 hi8 hty'Ok.2.1,
                                      expandLets_of_hHasNoLetFVar st8.lets hbtAW hbtANo, hbtATo]
                                have hroundB' := abstract1_instantiate1_of_leavesSub hwE.2 hfrTy'.1 hfrB'.2.1 (annot_frame hAnnB hfrBo).2
                                have hinfOut : Infer (envAt st.taskLimit) .full d
                                    (expandLets st8.lets e'.toExpr) (expandLets st8.lets tyOut.toExpr) := by
                                  rw [he'Exp, htoExp]
                                  rcases hpwOk pw rfl with hlamP | hcert
                                  · have habLPw : ((expandLets st3.lets b'.toExpr).abstract1 d 0).lamPw = some pw := by
                                      rw [abstract1_lamPw, hlamP]
                                    exact .lam (btt := .bvar 0) (v := .zero) (fun _ => hinfTy') (fun _ => hredU)
                                      (hroundB'.symm ▸ hinfB')
                                      (fun pw' h => by rw [habLPw] at h; exact Option.some.inj h)
                                      (fun h => by rw [habLPw] at h; exact nomatch h)
                                      (fun h => by rw [habLPw] at h; exact nomatch h)
                                      (fun h => by rw [habLPw] at h; exact nomatch h)
                                  · exact infer_lam_of_pwProof hinfTy' hredU (hroundB'.symm ▸ hinfB') hcert
                                have hAnnOut : Annot d (expandLets st.lets (HExpr.lam hh mm ty body mb).toExpr)
                                    (expandLets st8.lets e'.toExpr) := by
                                  rw [HExpr.toExpr, expandLets_lam, he'Exp]; exact .lam hAnnTy hAnnB
                                have hfrOut : NbEFrame d (expandLets st8.lets e'.toExpr) :=
                                  (annot_frame hAnnOut ⟨by rw [HExpr.toExpr, expandLets_lam]; simp only [Expr.WScoped]; exact hwE,
                                    by rw [HExpr.toExpr, expandLets_lam]; simp only [Expr.looseBVarsBounded, Bool.and_eq_true]; exact hlbE,
                                    by rw [HExpr.toExpr, expandLets_lam]; exact hlE⟩).1
                                exact ⟨fun ea' tyOut' st' h => by
                                  obtain ⟨rfl, rfl, rfl⟩ := NbEAnnotInferRes.ok.inj h
                                  refine ⟨hi8, hs08, ⟨he'W, he'Bel, ?_⟩, ⟨htoW, htoBel, ?_⟩, hfrOut,
                                    (rules_infer_fl htc'.envWF hinfOut hfrOut).1, hAnnOut, ?_, hinfOut⟩
                                  · rw [he'Exp]; simp only [Expr.constsResolve, Bool.and_eq_true]
                                    exact ⟨hty'Ok.2.2, constsResolve_abstract1 d _ 0 hb'Ok.2.2⟩
                                  · rw [htoExp]; simp only [Expr.constsResolve, Bool.and_eq_true]
                                    exact ⟨hty'Ok.2.2, constsResolve_abstract1 d _ 0 hbtOk.2.2⟩
                                  · rw [he'Exp]; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true]
                                    exact ⟨⟨hlpTy', allLevelParamsDefined_abstract1 0 hlpB'⟩, hpwDef⟩,
                                  fun _ h => nomatch h⟩
                      · rw [ite_eq_right hpd]
                        exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbEAnnotInferRes.err.inj h; exact ⟨hi4, hs04⟩⟩
  | proj hh mm sn i pe =>
    dsimp only
    by_cases hhas : (!taskCtx.hasAt tLim sn) = true
    · rw [ite_eq_left hhas]
      exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbEAnnotInferRes.err.inj h; exact ⟨hinv, .refl _⟩⟩
    · rw [ite_eq_right hhas]
      have hsnHas : taskCtx.hasAt tLim sn = true := by
        cases hb : taskCtx.hasAt tLim sn with | true => rfl | false => rw [hb] at hhas; exact absurd rfl hhas
      have hsnRes : ((envAt st.taskLimit).find? sn).isSome = true := htc'.hasAt_isSome hsnHas
      have hpeIn : NbEUnannInOk (envAt st.taskLimit) lps st.lets pe :=
        ⟨he.1.inv_proj, he.2.1,
         fun l hl => he.2.2.1 l (by rw [HExpr.toExpr, expandLets_proj]; simpa [Expr.fvarLeaves] using hl),
         by have h0 := he.2.2.2; rw [HExpr.toExpr, expandLets_proj] at h0; exact h0⟩
      have hfrPe : NbEFrame d (expandLets st.lets pe.toExpr) := by
        obtain ⟨hw, hlb, hl⟩ := hfrE
        rw [HExpr.toExpr, expandLets_proj] at hw hlb hl
        simp only [Expr.WScoped] at hw
        exact ⟨hw, hlb, fun l h => hl l (by simpa [Expr.fvarLeaves] using h)⟩
      have hanPe := ih.annotInferUnann baseDepth d pe st hdLe hinv hlim hpeIn hfrPe
      cases hr1 : nbeAnnotInferUnann fuel taskCtx tLim lps baseDepth d pe st with
      | err st1 =>
        dsimp only; obtain ⟨hi1, hs1⟩ := hanPe.2 st1 hr1
        exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbEAnnotInferRes.err.inj h; exact ⟨hi1, hs1⟩⟩
      | ok pe' tpe st1 =>
        dsimp only
        obtain ⟨hi1, hs1, hpe'Ok, htpeOk, hfrPe', hfrTpe, hAnnPe, hlpPe', hinfPe, _⟩ := hanPe.1 pe' tpe st1 hr1
        have hw := nbeWhnf_sound (fuel := fuel) htl htc hdLe hi1 (hs1.limEq.trans hlim)
          (hs1.limEq ▸ htpeOk) (nbEFrame_wscopedB hfrTpe)
        cases hr2 : nbeWhnf fuel taskCtx d tpe st1 with
        | err st2 =>
          dsimp only; obtain ⟨hi2, hs2⟩ := hw.2 st2 hr2
          exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbEAnnotInferRes.err.inj h; exact ⟨hi2, hs1.trans hs2.toStateStep⟩⟩
        | ok te st2 =>
          dsimp only
          obtain ⟨hi2, hs2, hteOk, hteWs, hredTe⟩ := hw.1 te st2 hr2
          have hs02 := hs1.trans hs2.toStateStep
          rw [hs1.limEq] at hredTe hteOk
          cases hhc : hExprAsConst? (hCollectAppSpineRev te).fn with
          | none =>
            exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbEAnnotInferRes.err.inj h; exact ⟨hi2, hs02⟩⟩
          | some hd =>
            dsimp only
            cases hfp : taskCtx.findProj? hd.name i with
            | none =>
              exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbEAnnotInferRes.err.inj h; exact ⟨hi2, hs02⟩⟩
            | some entry =>
              dsimp only
              by_cases hok : (keyEqArr hd.name sn &&
                  Nat.beq (hCollectAppSpineRev te).argsRev.length entry.numParams &&
                  Nat.beq hd.levels.length entry.levelParams.length &&
                  entry.fireOk hd.levels) = true
              · rw [ite_eq_left hok]
                simp only [Bool.and_eq_true] at hok
                have hhdEq : hd.name = sn := keyEqArr_sound hok.1.1.1
                have hlenP : (hCollectAppSpineRev te).argsRev.length = entry.numParams := Nat.eq_of_beq_eq_true hok.1.1.2
                have hlenL : hd.levels.length = entry.levelParams.length := Nat.eq_of_beq_eq_true hok.1.2
                have hfire : Ix.Kernel.Rules.FireSem entry.toProjEntry hd.levels :=
                  Ix.Kernel.HProjEntry.fireOk_sound hok.2
                have hspOk := hCollectAppSpineRev_exprOk hteOk
                have hspSpec := hCollectAppSpineRev_spec hteOk.1
                have hfnRaw : (hCollectAppSpineRev te).fn.toExpr = .const hd.name hd.levels :=
                  hExprAsConst?_eq_some_u hhc
                have hteApp : expandLets st1.lets te.toExpr =
                    Expr.mkAppN (.const hd.name hd.levels)
                      ((hCollectAppSpineRev te).argsRev.reverse.map (fun a => expandLets st1.lets a.toExpr)) := by
                  rw [expandLets_eq_mkAppN_spineRev st1.lets hteOk.1, hfnRaw, expandLets_const]
                have hspWs := wscopedB_mkAppN_inv (hteApp ▸ hteWs)
                have hfpE : (envAt st.taskLimit).findProj? sn i = some entry.toProjEntry := by
                  have h1 := htc'.agree.findProj_of_isSome i hsnRes
                  have hfp' : taskCtx.findProj? sn i = some entry := hhdEq ▸ hfp
                  rw [hfp'] at h1; exact h1.symm
                have hga := expandLets_getApp_of_nonLetFn st1.lets te.toExpr
                  (fun _ _ hfv => by rw [← hspSpec.2.2.1, hfnRaw] at hfv; exact nomatch hfv)
                have hteFn : (expandLets st1.lets te.toExpr).getAppFn = .const sn hd.levels := by
                  rw [hga.1, ← hspSpec.2.2.1, hfnRaw, expandLets_const, hhdEq]
                have hargsE : (hCollectAppSpineRev te).argsRev.reverse.map (fun a => expandLets st1.lets a.toExpr) =
                    (expandLets st1.lets te.toExpr).getAppArgs := by
                  have h1 : (hCollectAppSpineRev te).argsRev.map (fun a => expandLets st1.lets a.toExpr) =
                      ((hCollectAppSpineRev te).argsRev.map HExpr.toExpr).map (expandLets st1.lets) := by
                    rw [List.map_map]; rfl
                  rw [hga.2, List.map_reverse, h1, hspSpec.2.2.2, ← List.map_reverse, List.reverse_reverse]
                have halenE : (expandLets st1.lets te.toExpr).getAppArgs.length = entry.toProjEntry.numParams := by
                  rw [← hargsE, List.length_map, List.length_reverse]; exact hlenP
                have hlenLvls : hd.levels.length = entry.toProjEntry.levelParams.length := hlenL
                have hbodyWf : entry.body.Wf := htc'.agree.findProj_wf hsnRes (hhdEq ▸ hfp)
                have hbodyInfo : entry.body.toExpr.constsResolve (envAt st.taskLimit) = true ∧
                    fvarBoundDeep entry.body.toExpr = 0 := by
                  obtain ⟨tbl, hfTbl, hiTbl, hentEq⟩ := Ix.Kernel.Env.findProj?_some hfpE
                  obtain ⟨hsz, hb⟩ := (htc'.envWF _ (List.mem_of_find?_eq_some hfTbl)).2.2.2.2.2.2.1 tbl rfl
                  have hi' : i < tbl.bodies.size := hsz ▸ hiTbl
                  have hget : tbl.bodies[i]? = some tbl.bodies[i] := by simp [hi']
                  have hbdEq : entry.body.toExpr = tbl.bodies[i] := by
                    have h1 : entry.toProjEntry.body = (tbl.entry i).body := congrArg ProjEntry.body hentEq
                    simpa [Ix.Kernel.HProjEntry.toProjEntry, ProjTable.entry, hi'] using h1
                  have hinfo := hb i _ hget
                  exact ⟨hbdEq ▸ hinfo.2.2.1, hbdEq ▸ fvarBoundDeep_of_hasFvar_false _ hinfo.1⟩
                have hpe'Ok2 : NbEExprOk (envAt st2.taskLimit) st2.lets pe' := by
                  rw [hs02.limEq, hs2.letsEq]; exact hpe'Ok
                have hproj := nbeProjEntryTypeAtClosedRevS_spec (d := d) (us := hd.levels) hi2 hbodyWf
                  (hs02.limEq ▸ hbodyInfo.1) hbodyInfo.2 hpe'Ok2
                  (hs2.letsEq ▸ nbEFrame_wscopedB hfrPe')
                  (fun a ha => by
                    rw [hs02.limEq, hs2.letsEq]
                    exact ⟨hspOk.2 a ha, hspWs.2 _ (List.mem_map_of_mem (List.mem_reverse.mpr ha))⟩)
                cases hr3 : nbeProjEntryTypeAtClosedRevS entry hd.levels (hCollectAppSpineRev te).argsRev pe' st2 with
                | err st3 =>
                  dsimp only; obtain ⟨hi3, hs3⟩ := hproj.2 st3 hr3
                  exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbEAnnotInferRes.err.inj h; exact ⟨hi3, hs02.trans hs3.toStateStep⟩⟩
                | ok tyOut st3 =>
                  dsimp only
                  obtain ⟨htoOk0, _, hto0, hi3, hs3⟩ := hproj.1 tyOut st3 hr3
                  have hs03 := hs02.trans hs3.toStateStep
                  have hto := hs2.letsEq ▸ hto0
                  have hip := NbEWorkerState.internProjS_spec hi3 hd.name i hpe'Ok.1
                  cases hr4 : st3.internProjS hd.name i pe' with
                  | mk e' st4 =>
                    rw [hr4] at hip; dsimp only at hip ⊢
                    obtain ⟨he'W, he'To, hi4, hs4⟩ := hip
                    have hs04 := hs03.trans hs4
                    have hs14 := (hs2.toStateStep.trans hs3.toStateStep).trans hs4
                    have hpe'Exp4 := hs14.expandEq hi1 hi4 hpe'Ok.2.1
                    have htoExp4 := hs4.expandEq hi3 hi4 (hs3.letsEq ▸ htoOk0.2.1)
                    have he'Bel : e'.toExpr.letsBelow st4.lets.count.toNat := by
                      rw [he'To]; exact hpe'Ok.2.1.mono hs14.letsExt.countLe
                    have he'Exp : expandLets st4.lets e'.toExpr = .proj sn i (expandLets st1.lets pe'.toExpr) := by
                      rw [he'To, expandLets_proj, hhdEq, hpe'Exp4]
                    have hinfProj : Infer (envAt st.taskLimit) .full d
                        (expandLets st4.lets e'.toExpr) (expandLets st4.lets tyOut.toExpr) := by
                      rw [he'Exp, htoExp4, hs3.letsEq, hs2.letsEq, hto, hargsE]
                      exact .proj hinfPe hredTe hteFn hfpE halenE hlenLvls hfire
                    have hAnnProj : Annot d (expandLets st.lets (HExpr.proj hh mm sn i pe).toExpr)
                        (expandLets st4.lets e'.toExpr) := by
                      rw [HExpr.toExpr, expandLets_proj, he'Exp]; exact .proj hAnnPe
                    have hfrProj : NbEFrame d (expandLets st4.lets e'.toExpr) := (annot_frame hAnnProj hfrE).1
                    exact ⟨fun ea' ty' st' h => by
                      obtain ⟨rfl, rfl, rfl⟩ := NbEAnnotInferRes.ok.inj h
                      exact ⟨hi4, hs04,
                        ⟨he'W, he'Bel, by rw [he'Exp]; simp only [Expr.constsResolve, Bool.and_eq_true]; exact ⟨hsnRes, hpe'Ok.2.2⟩⟩,
                        hs04.limEq ▸ hs4.exprOk hi3 hi4 (hs3.limEq ▸ hs3.letsEq ▸ htoOk0),
                        hfrProj, (rules_infer_fl htc'.envWF hinfProj hfrProj).1, hAnnProj,
                        by rw [he'Exp]; exact hlpPe', hinfProj⟩,
                      fun _ h => nomatch h⟩
              · rw [ite_eq_right hok]
                exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbEAnnotInferRes.err.inj h; exact ⟨hi2, hs02⟩⟩

/-! ### 11. `nbeAnnotInferAppSpine` -/

private theorem nbeAnnotInferAppSpine_succ (ctx : FinalHEnv .anon) (tLim : Nat) (lps : List LevelParam)
    (baseDepth depth : Nat) (fnAcc tySpine : HExpr .anon)
    (cSubsRev args : List (HExpr .anon)) (st : NbEWorkerState) :
    nbeAnnotInferAppSpine (fuel + 1) ctx tLim lps baseDepth depth fnAcc tySpine cSubsRev args st =
    match args with
    | [] =>
      let ⟨tyOut, st0⟩ := st.instListClosedS tySpine cSubsRev 0
      .ok fnAcc tyOut st0
    | arg :: rest =>
      match hExprAsForall? tySpine with
      | some p =>
        match nbeAnnotInferUnann fuel ctx tLim lps baseDepth depth arg st with
        | .err st1 => .err st1
        | .ok arg' ta st1 =>
          if hEqInstListClosed ta p.ty cSubsRev 0 then
            let ⟨fnNext, st2⟩ := st1.internAppS fnAcc arg'
            nbeAnnotInferAppSpine fuel ctx tLim lps baseDepth depth
              fnNext p.body (arg' :: cSubsRev) rest st2
          else
            let ⟨dom', st1a⟩ := st1.instListClosedS p.ty cSubsRev 0
            match nbeDefEq fuel ctx depth true ta dom' st1a with
            | .err st2 => .err st2
            | .ok false st2 => .err st2
            | .ok true st2 =>
              let ⟨fnNext, st3⟩ := st2.internAppS fnAcc arg'
              nbeAnnotInferAppSpine fuel ctx tLim lps baseDepth depth
                fnNext p.body (arg' :: cSubsRev) rest st3
      | none =>
        let ⟨sp', st0⟩ := st.instListClosedS tySpine cSubsRev 0
        match nbeWhnf fuel ctx depth sp' st0 with
        | .err st1 => .err st1
        | .ok wf st1 =>
          match hExprAsForall? wf with
          | none => .err st1
          | some _ =>
            nbeAnnotInferAppSpine fuel ctx tLim lps baseDepth depth fnAcc wf [] (arg :: rest) st1 := rfl

theorem step_nbeAnnotInferAppSpine
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (ih : NbEUnannSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ baseDepth d fnRaw fnAcc tySpine cSubsRev args st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st → st.taskLimit = UInt32.ofNat tLim →
      NbEExprOk (envAt st.taskLimit) st.lets fnAcc →
      NbEFrame d (expandLets st.lets fnAcc.toExpr) →
      (expandLets st.lets fnAcc.toExpr).allLevelParamsDefined lps = true →
      NbEFrame d fnRaw →
      Annot d fnRaw (expandLets st.lets fnAcc.toExpr) →
      NbEExprOk (envAt st.taskLimit) st.lets tySpine →
      (∀ s ∈ cSubsRev, NbEExprOk (envAt st.taskLimit) st.lets s ∧
        NbEFrame d (expandLets st.lets s.toExpr) ∧ s.toExpr.bvarBound = 0) →
      (∀ a ∈ args, NbEUnannInOk (envAt st.taskLimit) lps st.lets a ∧
        NbEFrame d (expandLets st.lets a.toExpr)) →
      (∃ fnTy, Infer (envAt st.taskLimit) .full d (expandLets st.lets fnAcc.toExpr) fnTy ∧
        Red (envAt st.taskLimit) d fnTy
          ((expandLets st.lets tySpine.toExpr).instantiateList
            (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0) ∧
        (args = [] → fnTy = (expandLets st.lets tySpine.toExpr).instantiateList
          (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0)) →
      (∀ eOut tyOut st', nbeAnnotInferAppSpine (fuel + 1) taskCtx tLim lps baseDepth d
          fnAcc tySpine cSubsRev args st = .ok eOut tyOut st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
        NbEExprOk (envAt st.taskLimit) st'.lets eOut ∧
        NbEExprOk (envAt st.taskLimit) st'.lets tyOut ∧
        NbEFrame d (expandLets st'.lets eOut.toExpr) ∧
        NbEFrame d (expandLets st'.lets tyOut.toExpr) ∧
        Annot d (Expr.mkAppN fnRaw (args.map (fun a => expandLets st.lets a.toExpr)))
          (expandLets st'.lets eOut.toExpr) ∧
        (expandLets st'.lets eOut.toExpr).allLevelParamsDefined lps = true ∧
        Infer (envAt st.taskLimit) .full d
          (expandLets st'.lets eOut.toExpr) (expandLets st'.lets tyOut.toExpr)) ∧
      (∀ st', nbeAnnotInferAppSpine (fuel + 1) taskCtx tLim lps baseDepth d
          fnAcc tySpine cSubsRev args st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st') := by
  intro baseDepth d fnRaw fnAcc tySpine cSubsRev args st hdLe hinv hlim
    hfnAccOk hfrFnAcc hlpFnAcc hfrFnRaw hAnnFn htyOk hsubs hargs ⟨fnTy, hinfFn, hredSp, hnilEq⟩
  have htc' := htc st hlim
  have hfrSp : NbEFrame d ((expandLets st.lets tySpine.toExpr).instantiateList
      (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0) :=
    (rules_red_fl htc'.envWF hredSp (rules_infer_fl htc'.envWF hinfFn hfrFnAcc).1).1
  have hcrSp : ((expandLets st.lets tySpine.toExpr).instantiateList
      (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0).constsResolve (envAt st.taskLimit) = true :=
    constsResolve_instantiateList _ _ 0 htyOk.2.2
      (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).1.2.2)
  have hsubsC0 : ∀ s ∈ cSubsRev, s.Wf ∧ s.toExpr.bvarBound = 0 := fun s hs => ⟨(hsubs s hs).1.1, (hsubs s hs).2.2⟩
  rw [nbeAnnotInferAppSpine_succ]; dsimp only
  cases args with
  | nil =>
    dsimp only
    have hil := NbEWorkerState.instListClosedS_spec hinv (d := 0) htyOk.1 hsubsC0
    cases hr0 : st.instListClosedS tySpine cSubsRev 0 with
    | mk tyOut st0 =>
      rw [hr0] at hil; dsimp only at hil ⊢
      obtain ⟨htoW, htoTo, hi0, hs0⟩ := hil
      have htoBel : tyOut.toExpr.letsBelow st0.lets.count.toNat := by
        rw [htoTo]
        exact instantiateList_letsBelow
          (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).1.2.1.mono hs0.letsExt.countLe)
          (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).2.2)
          0 (htyOk.2.1.mono hs0.letsExt.countLe)
      have htoExp : expandLets st0.lets tyOut.toExpr =
          (expandLets st.lets tySpine.toExpr).instantiateList
            (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0 := by
        rw [htoTo, expandLets_instList_closed_u hi0.letsInv
              (fun s hs => ⟨(hsubs s hs).1.2.1.mono hs0.letsExt.countLe, (hsubs s hs).2.2⟩),
            hs0.expandEq hinv hi0 htyOk.2.1]
        congr 1; apply List.map_congr_left
        intro s hs; exact hs0.expandEq hinv hi0 (hsubs s hs).1.2.1
      have hfnExp0 := hs0.expandEq hinv hi0 hfnAccOk.2.1
      have hfnEq := hnilEq rfl
      exact ⟨fun eOut' tyOut' st' h => by
        obtain ⟨rfl, rfl, rfl⟩ := NbEAnnotInferRes.ok.inj h
        exact ⟨hi0, hs0, hs0.limEq ▸ hs0.exprOk hinv hi0 hfnAccOk,
          ⟨htoW, htoBel, by rw [htoExp]; exact hcrSp⟩,
          by rw [hfnExp0]; exact hfrFnAcc, by rw [htoExp]; exact hfrSp,
          by simp only [List.map_nil, Expr.mkAppN, hfnExp0]; exact hAnnFn,
          by rw [hfnExp0]; exact hlpFnAcc,
          by rw [hfnExp0, htoExp, ← hfnEq]; exact hinfFn⟩,
        fun _ h => nomatch h⟩
  | cons arg rest =>
    dsimp only
    have hargIn : NbEUnannInOk (envAt st.taskLimit) lps st.lets arg := (hargs arg (List.mem_cons_self ..)).1
    have hfrArg : NbEFrame d (expandLets st.lets arg.toExpr) := (hargs arg (List.mem_cons_self ..)).2
    have hrestIn : ∀ a ∈ rest, NbEUnannInOk (envAt st.taskLimit) lps st.lets a ∧
        NbEFrame d (expandLets st.lets a.toExpr) := fun a ha => hargs a (List.mem_cons_of_mem _ ha)
    cases hfa : hExprAsForall? tySpine with
    | none =>
      dsimp only
      have hil := NbEWorkerState.instListClosedS_spec hinv (d := 0) htyOk.1 hsubsC0
      cases hr0 : st.instListClosedS tySpine cSubsRev 0 with
      | mk sp' st0 =>
        rw [hr0] at hil; dsimp only at hil ⊢
        obtain ⟨hspW, hspTo, hi0, hs0⟩ := hil
        have hspBel : sp'.toExpr.letsBelow st0.lets.count.toNat := by
          rw [hspTo]
          exact instantiateList_letsBelow
            (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).1.2.1.mono hs0.letsExt.countLe)
            (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).2.2)
            0 (htyOk.2.1.mono hs0.letsExt.countLe)
        have hspExp : expandLets st0.lets sp'.toExpr =
            (expandLets st.lets tySpine.toExpr).instantiateList
              (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0 := by
          rw [hspTo, expandLets_instList_closed_u hi0.letsInv
                (fun s hs => ⟨(hsubs s hs).1.2.1.mono hs0.letsExt.countLe, (hsubs s hs).2.2⟩),
              hs0.expandEq hinv hi0 htyOk.2.1]
          congr 1; apply List.map_congr_left
          intro s hs; exact hs0.expandEq hinv hi0 (hsubs s hs).1.2.1
        have hspOk0 : NbEExprOk (envAt st0.taskLimit) st0.lets sp' :=
          ⟨hspW, hspBel, by rw [hs0.limEq, hspExp]; exact hcrSp⟩
        have hw := nbeWhnf_sound (fuel := fuel) htl htc hdLe hi0 (hs0.limEq.trans hlim)
          hspOk0 (by rw [hspExp]; exact nbEFrame_wscopedB hfrSp)
        cases hr1 : nbeWhnf fuel taskCtx d sp' st0 with
        | err st1 =>
          dsimp only; obtain ⟨hi1, hs1⟩ := hw.2 st1 hr1
          exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbEAnnotInferRes.err.inj h; exact ⟨hi1, hs0.trans hs1.toStateStep⟩⟩
        | ok wf st1 =>
          dsimp only
          obtain ⟨hi1, hs1, hwfOk, _, hredWf⟩ := hw.1 wf st1 hr1
          have hs01 := hs0.trans hs1.toStateStep
          rw [hs0.limEq, hspExp] at hredWf
          have hfnExp1 := hs01.expandEq hinv hi1 hfnAccOk.2.1
          cases hExprAsForall? wf with
          | none =>
            exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbEAnnotInferRes.err.inj h; exact ⟨hi1, hs01⟩⟩
          | some _ =>
            dsimp only
            have hrec := ih.annotInferAppSpine baseDepth d fnRaw fnAcc wf [] (arg :: rest) st1 hdLe hi1
              (hs01.limEq.trans hlim) (hs01.exprOk hinv hi1 hfnAccOk)
              (by rw [hfnExp1]; exact hfrFnAcc) (by rw [hfnExp1]; exact hlpFnAcc)
              hfrFnRaw (by rw [hfnExp1]; exact hAnnFn)
              (hs1.limEq ▸ hs1.letsEq ▸ hwfOk) (fun _ hm => nomatch hm)
              (fun a ha => ⟨hs01.unannInOk hinv hi1 (hargs a ha).1,
                by rw [hs01.expandEq hinv hi1 (hargs a ha).1.2.1]; exact (hargs a ha).2⟩)
              ⟨fnTy, by rw [hs01.limEq, hfnExp1]; exact hinfFn,
               by rw [hs01.limEq, List.map_nil, Expr.instantiateList_nil, hs1.letsEq]; exact hredSp.trans hredWf,
               fun h => nomatch h⟩
            refine ⟨fun eOut tyOut st' h => ?_, fun st' h => let r := hrec.2 st' h; ⟨r.1, hs01.trans r.2⟩⟩
            obtain ⟨hi', hs', heOutOk, htyOutOk, hfrOut, hfrTy, hAnnOut, hlpOut, hinfOut⟩ := hrec.1 eOut tyOut st' h
            rw [hs01.limEq] at heOutOk htyOutOk hinfOut
            have hmapEq : (arg :: rest).map (fun a => expandLets st1.lets a.toExpr) =
                (arg :: rest).map (fun a => expandLets st.lets a.toExpr) := by
              apply List.map_congr_left; intro a ha; exact hs01.expandEq hinv hi1 (hargs a ha).1.2.1
            rw [hmapEq] at hAnnOut
            exact ⟨hi', hs01.trans hs', heOutOk, htyOutOk, hfrOut, hfrTy, hAnnOut, hlpOut, hinfOut⟩
    | some p =>
      dsimp only
      obtain ⟨hp1, mp1, htyEq⟩ := hExprAsForall?_eq_some_u hfa
      have hpTyW : p.ty.Wf := (htyEq ▸ htyOk.1).inv_forallE.1
      have hpBodyW : p.body.Wf := (htyEq ▸ htyOk.1).inv_forallE.2
      have htyBelP : p.ty.toExpr.letsBelow st.lets.count.toNat ∧ p.body.toExpr.letsBelow st.lets.count.toNat := by
        have h := htyOk.2.1; rw [htyEq] at h; exact h
      have htyCrP : (expandLets st.lets p.ty.toExpr).constsResolve (envAt st.taskLimit) = true ∧
          (expandLets st.lets p.body.toExpr).constsResolve (envAt st.taskLimit) = true := by
        have h := htyOk.2.2; rw [htyEq, HExpr.toExpr, expandLets_forallE, Expr.constsResolve, Bool.and_eq_true] at h; exact h
      have hspSplit : (expandLets st.lets tySpine.toExpr).instantiateList
            (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0 =
          Expr.forallE
            ((expandLets st.lets p.ty.toExpr).instantiateList (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0)
            ((expandLets st.lets p.body.toExpr).instantiateList (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 1)
            p.bmeta := by
        rw [htyEq, HExpr.toExpr, expandLets_forallE, instantiateList_forallE_u]
      rw [hspSplit] at hredSp hfrSp hcrSp
      simp only [Expr.constsResolve, Bool.and_eq_true] at hcrSp
      obtain ⟨hwSp, hlbSp, hlSp⟩ := hfrSp
      simp only [Expr.WScoped] at hwSp
      simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlbSp
      have hfrDom : NbEFrame d ((expandLets st.lets p.ty.toExpr).instantiateList
          (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0) :=
        ⟨hwSp.1, hlbSp.1, fun l h => hlSp l (by simp [Expr.fvarLeaves, h])⟩
      have hanA := ih.annotInferUnann baseDepth d arg st hdLe hinv hlim hargIn hfrArg
      cases hr1 : nbeAnnotInferUnann fuel taskCtx tLim lps baseDepth d arg st with
      | err st1 =>
        dsimp only; obtain ⟨hi1, hs1⟩ := hanA.2 st1 hr1
        exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbEAnnotInferRes.err.inj h; exact ⟨hi1, hs1⟩⟩
      | ok arg' ta st1 =>
        dsimp only
        obtain ⟨hi1, hs1, harg'Ok, htaOk, hfrArg', hfrTa, hAnnA, hlpA, hinfEaA, _⟩ := hanA.1 arg' ta st1 hr1
        have hsubs1 : ∀ s ∈ cSubsRev, NbEExprOk (envAt st1.taskLimit) st1.lets s ∧
            NbEFrame d (expandLets st1.lets s.toExpr) ∧ s.toExpr.bvarBound = 0 :=
          fun s hs => ⟨hs1.exprOk hinv hi1 (hsubs s hs).1,
            by rw [hs1.expandEq hinv hi1 (hsubs s hs).1.2.1]; exact (hsubs s hs).2.1, (hsubs s hs).2.2⟩
        have hdomEq1 : (expandLets st1.lets p.ty.toExpr).instantiateList
              (cSubsRev.map (fun s => expandLets st1.lets s.toExpr)) 0 =
            (expandLets st.lets p.ty.toExpr).instantiateList
              (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0 := by
          rw [hs1.expandEq hinv hi1 htyBelP.1]; congr 1
          apply List.map_congr_left; intro s hs; exact hs1.expandEq hinv hi1 (hsubs s hs).1.2.1
        have harg'B0 : arg'.toExpr.bvarBound = 0 := by
          rw [← expandLets_bvarBound_eq hi1.letsInv harg'Ok.2.1, bvarBound_eq_zero_iff_lbb0]
          exact hfrArg'.2.1
        exact nbeSpine_defEqDom2 (fuel := fuel) htl htc
          (fErr := NbEAnnotInferRes.err)
          (fOk := fun st2 =>
            let ⟨fnNext, st3⟩ := st2.internAppS fnAcc arg'
            nbeAnnotInferAppSpine fuel taskCtx tLim lps baseDepth d fnNext p.body (arg' :: cSubsRev) rest st3)
          (P := fun res =>
            (∀ eOut tyOut st', res = .ok eOut tyOut st' →
              NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
              NbEExprOk (envAt st.taskLimit) st'.lets eOut ∧
              NbEExprOk (envAt st.taskLimit) st'.lets tyOut ∧
              NbEFrame d (expandLets st'.lets eOut.toExpr) ∧
              NbEFrame d (expandLets st'.lets tyOut.toExpr) ∧
              Annot d (Expr.mkAppN fnRaw ((arg :: rest).map (fun a => expandLets st.lets a.toExpr)))
                (expandLets st'.lets eOut.toExpr) ∧
              (expandLets st'.lets eOut.toExpr).allLevelParamsDefined lps = true ∧
              Infer (envAt st.taskLimit) .full d
                (expandLets st'.lets eOut.toExpr) (expandLets st'.lets tyOut.toExpr)) ∧
            (∀ st', res = .err st' → NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st'))
          hdLe hi1 (hs1.limEq.trans hlim) (hs1.limEq ▸ htaOk) hfrTa
          hpTyW (htyBelP.1.mono hs1.letsExt.countLe) hsubs1
          (by rw [hs1.limEq, hdomEq1]; exact hcrSp.1) (by rw [hdomEq1]; exact hfrDom)
          (fun st2 hi2 hs2 => ⟨(fun _ _ _ h => nomatch h),
            fun st' h => by obtain rfl := NbEAnnotInferRes.err.inj h; exact ⟨hi2, hs1.trans hs2⟩⟩)
          (fun st2 hi2 hs2 hdefDom => by
            dsimp only
            have hs02 := hs1.trans hs2
            rw [hs1.limEq, hdomEq1] at hdefDom
            have hia := NbEWorkerState.internAppS_spec hi2 hfnAccOk.1 harg'Ok.1
            cases hr3 : st2.internAppS fnAcc arg' with
            | mk fnNext st3 =>
              rw [hr3] at hia; dsimp only at hia ⊢
              obtain ⟨hfnNW, hfnNTo, hi3, hs3⟩ := hia
              have hs03 := hs02.trans hs3
              have hs13 := hs2.trans hs3
              have hfnExp3 := hs03.expandEq hinv hi3 hfnAccOk.2.1
              have harg'Exp3 := hs13.expandEq hi1 hi3 harg'Ok.2.1
              have hfnNExp : expandLets st3.lets fnNext.toExpr =
                  .app (expandLets st.lets fnAcc.toExpr) (expandLets st1.lets arg'.toExpr) := by
                rw [hfnNTo, expandLets_app, hfnExp3, harg'Exp3]
              have hfnNBel : fnNext.toExpr.letsBelow st3.lets.count.toNat := by
                rw [hfnNTo]; exact ⟨hfnAccOk.2.1.mono hs03.letsExt.countLe, harg'Ok.2.1.mono hs13.letsExt.countLe⟩
              have hfnNOk : NbEExprOk (envAt st3.taskLimit) st3.lets fnNext :=
                ⟨hfnNW, hfnNBel, by
                  rw [hs03.limEq, hfnNExp]; simp only [Expr.constsResolve, Bool.and_eq_true]
                  exact ⟨hfnAccOk.2.2, harg'Ok.2.2⟩⟩
              have hbodyOk3 : NbEExprOk (envAt st3.taskLimit) st3.lets p.body :=
                hs03.exprOk hinv hi3 ⟨hpBodyW, htyBelP.2, htyCrP.2⟩
              have hsubs3 : ∀ s ∈ arg' :: cSubsRev, NbEExprOk (envAt st3.taskLimit) st3.lets s ∧
                  NbEFrame d (expandLets st3.lets s.toExpr) ∧ s.toExpr.bvarBound = 0 := by
                intro s hs; rcases List.mem_cons.mp hs with rfl | hm
                · exact ⟨hs13.exprOk hi1 hi3 (hs1.limEq ▸ harg'Ok), by rw [harg'Exp3]; exact hfrArg', harg'B0⟩
                · exact ⟨hs03.exprOk hinv hi3 (hsubs s hm).1,
                    by rw [hs03.expandEq hinv hi3 (hsubs s hm).1.2.1]; exact (hsubs s hm).2.1, (hsubs s hm).2.2⟩
              have hinfApp1 : Infer (envAt st.taskLimit) .full d (expandLets st3.lets fnNext.toExpr)
                  ((expandLets st3.lets p.body.toExpr).instantiateList
                    ((arg' :: cSubsRev).map (fun s => expandLets st3.lets s.toExpr)) 0) := by
                have hsubEq3 : (arg' :: cSubsRev).map (fun s => expandLets st3.lets s.toExpr) =
                    expandLets st1.lets arg'.toExpr :: cSubsRev.map (fun s => expandLets st.lets s.toExpr) := by
                  simp only [List.map_cons, harg'Exp3]
                  congr 1; apply List.map_congr_left
                  intro s hs; exact hs03.expandEq hinv hi3 (hsubs s hs).1.2.1
                rw [hfnNExp, hs03.expandEq hinv hi3 htyBelP.2, hsubEq3, Expr.instantiateList_cons]
                exact .app hinfFn hredSp hinfEaA hdefDom
              have hrec := ih.annotInferAppSpine baseDepth d (.app fnRaw (expandLets st.lets arg.toExpr))
                fnNext p.body (arg' :: cSubsRev) rest st3 hdLe hi3 (hs03.limEq.trans hlim)
                hfnNOk (by rw [hfnNExp]; exact nbEFrame_app_iff.mpr ⟨hfrFnAcc, hfrArg'⟩)
                (by rw [hfnNExp]; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true]; exact ⟨hlpFnAcc, hlpA⟩)
                (nbEFrame_app_iff.mpr ⟨hfrFnRaw, hfrArg⟩) (by rw [hfnNExp]; exact .app hAnnFn hAnnA)
                hbodyOk3 hsubs3
                (fun a ha => ⟨hs03.unannInOk hinv hi3 (hrestIn a ha).1,
                  by rw [hs03.expandEq hinv hi3 (hrestIn a ha).1.2.1]; exact (hrestIn a ha).2⟩)
                ⟨_, hs03.limEq ▸ hinfApp1, .refl, fun _ => rfl⟩
              refine ⟨fun eOut tyOut st' h => ?_, fun st' h => let r := hrec.2 st' h; ⟨r.1, hs03.trans r.2⟩⟩
              obtain ⟨hi', hs', heOutOk, htyOutOk, hfrOut, hfrTy, hAnnOut, hlpOut, hinfOut⟩ := hrec.1 eOut tyOut st' h
              rw [hs03.limEq] at heOutOk htyOutOk hinfOut
              have hmapEq : rest.map (fun a => expandLets st3.lets a.toExpr) =
                  rest.map (fun a => expandLets st.lets a.toExpr) := by
                apply List.map_congr_left; intro a ha; exact hs03.expandEq hinv hi3 (hrestIn a ha).1.2.1
              rw [hmapEq] at hAnnOut
              exact ⟨hi', hs03.trans hs', heOutOk, htyOutOk, hfrOut, hfrTy, hAnnOut, hlpOut, hinfOut⟩)

end UnannStep2

/-! ## Section 2: Master Fuel Induction & Public Unannotated Entrypoints -/

theorem nbeUnann_sound {ctxF taskCtx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {tLim : Nat}
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim) :
    ∀ fuel : Nat, NbEUnannSound ctxF taskCtx envAt lps tLim fuel
  | 0 => nbeUnann_zero
  | fuel + 1 =>
    let ih := nbeUnann_sound htl htc fuel
    { checkUnann := step_nbeCheckUnann htl htc ih
      checkUnannLamTele := step_nbeCheckUnannLamTele htl htc ih
      checkUnannAppSpine := step_nbeCheckUnannAppSpine htl htc ih
      inferUnann := step_nbeInferUnann htl htc ih
      inferUnannStep := step_nbeInferUnannStep htl htc ih
      inferUnannForallTele := step_nbeInferUnannForallTele htl htc ih
      inferUnannLamTele := step_nbeInferUnannLamTele htl htc ih
      inferUnannAppSpine := step_nbeInferUnannAppSpine htl htc ih
      annotInferUnann := step_nbeAnnotInferUnann htl htc ih
      annotInferUnannStep := step_nbeAnnotInferUnannStep htl htc ih
      annotInferAppSpine := step_nbeAnnotInferAppSpine htl htc ih }

theorem nbeCheckUnann_sound {ctxF taskCtx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {tLim fuel baseDepth d : Nat} {trustedPi : Bool}
    {e expTy : HExpr .anon} {st : NbEWorkerState}
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (hdLe : d ≤ nbeLetFVarBase)
    (hinv : NbEWorkerInv ctxF envAt lps st) (hlim : st.taskLimit = UInt32.ofNat tLim)
    (he : NbEUnannInOk (envAt st.taskLimit) lps st.lets e)
    (hfrE : NbEFrame d (expandLets st.lets e.toExpr))
    (hexpOk : NbEExprOk (envAt st.taskLimit) st.lets expTy)
    (hfrExp : NbEFrame d (expandLets st.lets expTy.toExpr))
    (htp : trustedPi = true →
      NbETrustedPi (envAt st.taskLimit) d 0 (expandLets st.lets expTy.toExpr) .never ∧
      (expandLets st.lets expTy.toExpr).allLevelParamsDefined lps = true) :
    (∀ retTy st', nbeCheckUnann fuel taskCtx tLim lps trustedPi baseDepth d e expTy st = .ok retTy st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
      NbEExprOk (envAt st.taskLimit) st'.lets retTy ∧
      NbEFrame d (expandLets st'.lets retTy.toExpr) ∧
      ∃ ea tyOut, Annot d (expandLets st.lets e.toExpr) ea ∧
        ea.constsResolve (envAt st.taskLimit) = true ∧
        ea.allLevelParamsDefined lps = true ∧
        Infer (envAt st.taskLimit) .full d ea tyOut ∧
        DefEq (envAt st.taskLimit) d tyOut (expandLets st.lets expTy.toExpr) ∧
        NbECheckRetRel (expandLets st'.lets retTy.toExpr) tyOut) ∧
    (∀ st', nbeCheckUnann fuel taskCtx tLim lps trustedPi baseDepth d e expTy st = .err st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st') :=
  (nbeUnann_sound htl htc fuel).checkUnann trustedPi baseDepth d e expTy st hdLe hinv hlim
    he hfrE hexpOk hfrExp htp

theorem nbeInferUnann_sound {ctxF taskCtx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {tLim fuel baseDepth d : Nat}
    {e : HExpr .anon} {st : NbEWorkerState}
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (hdLe : d ≤ nbeLetFVarBase)
    (hinv : NbEWorkerInv ctxF envAt lps st) (hlim : st.taskLimit = UInt32.ofNat tLim)
    (he : NbEUnannInOk (envAt st.taskLimit) lps st.lets e)
    (hfrE : NbEFrame d (expandLets st.lets e.toExpr)) :
    (∀ ty st', nbeInferUnann fuel taskCtx tLim lps baseDepth d e st = .ok ty st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
      NbEExprOk (envAt st.taskLimit) st'.lets ty ∧
      NbEFrame d (expandLets st'.lets ty.toExpr) ∧
      ∃ ea, Annot d (expandLets st.lets e.toExpr) ea ∧
        ea.constsResolve (envAt st.taskLimit) = true ∧
        ea.allLevelParamsDefined lps = true ∧
        Infer (envAt st.taskLimit) .full d ea (expandLets st'.lets ty.toExpr) ∧
        (exprHasBLP e.toExpr = false ∧ (exprMetaFO e.toExpr).hasLet = false →
          ea = expandLets st.lets e.toExpr)) ∧
    (∀ st', nbeInferUnann fuel taskCtx tLim lps baseDepth d e st = .err st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st') :=
  (nbeUnann_sound htl htc fuel).inferUnann baseDepth d e st hdLe hinv hlim he hfrE

theorem nbeAnnotInferUnann_sound {ctxF taskCtx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {tLim fuel baseDepth d : Nat}
    {e : HExpr .anon} {st : NbEWorkerState}
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (hdLe : d ≤ nbeLetFVarBase)
    (hinv : NbEWorkerInv ctxF envAt lps st) (hlim : st.taskLimit = UInt32.ofNat tLim)
    (he : NbEUnannInOk (envAt st.taskLimit) lps st.lets e)
    (hfrE : NbEFrame d (expandLets st.lets e.toExpr)) :
    (∀ ea ty st', nbeAnnotInferUnann fuel taskCtx tLim lps baseDepth d e st = .ok ea ty st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
      NbEExprOk (envAt st.taskLimit) st'.lets ea ∧
      NbEExprOk (envAt st.taskLimit) st'.lets ty ∧
      NbEFrame d (expandLets st'.lets ea.toExpr) ∧
      NbEFrame d (expandLets st'.lets ty.toExpr) ∧
      Annot d (expandLets st.lets e.toExpr) (expandLets st'.lets ea.toExpr) ∧
      (expandLets st'.lets ea.toExpr).allLevelParamsDefined lps = true ∧
      Infer (envAt st.taskLimit) .full d (expandLets st'.lets ea.toExpr) (expandLets st'.lets ty.toExpr) ∧
      (exprHasBLP e.toExpr = false ∧ (exprMetaFO e.toExpr).hasLet = false →
        expandLets st'.lets ea.toExpr = expandLets st.lets e.toExpr)) ∧
    (∀ st', nbeAnnotInferUnann fuel taskCtx tLim lps baseDepth d e st = .err st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st') :=
  (nbeUnann_sound htl htc fuel).annotInferUnann baseDepth d e st hdLe hinv hlim he hfrE

/-! ## Section 3: Top-Level Task Soundness (`nbeCheckValTask_sound`, `nbeCheckTypeTask_sound`) -/

private theorem accept_ne_fallback : nbeAcceptVerdict32 ≠ nbeFallbackVerdict32 := by decide

/-- **Top-Level Soundness of `nbeCheckValTask`:**
1. ALWAYS preserves persistent cross-task `NbECrossOnlyInv ctxF envAt stOut` (whether returning `ACCEPT` or `FALLBACK`)!
2. Whenever `v = nbeAcceptVerdict32`, certifies full ZFC-model typing of both `tyH` (as a sort, and `Prop` if `isThm`)
   and an annotated `valA` (`valA = valH.toExpr` if `valPreAnn`) whose inferred type is `DefEq` to `tyH.toExpr`! -/
theorem nbeCheckValTask_sound {ctxF taskCtx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {st0 : NbEWorkerState} {isThm checkValEq preAnn valPreAnn chkTyRes chkValRes : Bool}
    {tLim fuel : Nat} {lps : List LevelParam} {tyH valH : HExpr .anon}
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (hinv0 : NbECrossOnlyInv ctxF envAt st0)
    (htyW : tyH.Wf) (hvalW : valH.Wf)
    (htyCr0 : chkTyRes = false → tyH.toExpr.constsResolve (envAt (UInt32.ofNat tLim)) = true)
    (hvalCr0 : valPreAnn = true → chkValRes = false →
      valH.toExpr.constsResolve (envAt (UInt32.ofNat tLim)) = true)
    (htyLp : tyH.toExpr.allLevelParamsDefined lps = true) :
    let r := nbeCheckValTask taskCtx st0 isThm checkValEq preAnn valPreAnn chkTyRes chkValRes tLim lps tyH valH fuel
    NbECrossOnlyInv ctxF envAt r.1 ∧
    (r.2 = nbeAcceptVerdict32 →
      let env := envAt (UInt32.ofNat tLim)
      checkValEq = false ∧ preAnn = true ∧ tLim < 0xFFFFFFFF ∧
      natListNodupFO lps = true ∧
      tyH.toExpr.looseBVarsBounded 0 = true ∧ tyH.toExpr.hasFvar = false ∧
      valH.toExpr.looseBVarsBounded 0 = true ∧ valH.toExpr.hasFvar = false ∧
      tyH.toExpr.constsResolve env = true ∧
      (∃ sty u, Infer env .full 0 tyH.toExpr sty ∧ Red env 0 sty (.sort u) ∧
        (isThm = true → ∀ φ, Level.eval φ u = 0)) ∧
      (∃ valA vtype, Annot 0 valH.toExpr valA ∧
        valA.constsResolve env = true ∧
        (valPreAnn = true → valA = valH.toExpr) ∧
        (valPreAnn = false → valA.allLevelParamsDefined lps = true) ∧
        Infer env .full 0 valA vtype ∧ DefEq env 0 vtype tyH.toExpr)) := by
  unfold nbeCheckValTask
  by_cases hg1 : (checkValEq || !preAnn || !Nat.blt tLim 0xFFFFFFFF) = true
  · rw [ite_eq_left hg1]; exact ⟨hinv0, fun h => absurd h.symm accept_ne_fallback⟩
  · rw [ite_eq_right hg1]
    have hg1F : (checkValEq || !preAnn || !Nat.blt tLim 0xFFFFFFFF) = false := Bool.eq_false_iff.mpr hg1
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hg1F
    have hcvF : checkValEq = false := hg1F.1.1
    have hpaT : preAnn = true := hg1F.1.2
    have hlimLt : tLim < 0xFFFFFFFF := nat_lt_of_blt_u hg1F.2
    by_cases hg2 : (!natListNodupFO lps || !HExpr.looseBVarsBounded 0 tyH || HExpr.hasFvar tyH ||
        !HExpr.looseBVarsBounded 0 valH || HExpr.hasFvar valH) = true
    · rw [ite_eq_left hg2]; exact ⟨hinv0, fun h => absurd h.symm accept_ne_fallback⟩
    · rw [ite_eq_right hg2]
      have hg2F : (!natListNodupFO lps || !HExpr.looseBVarsBounded 0 tyH || HExpr.hasFvar tyH ||
          !HExpr.looseBVarsBounded 0 valH || HExpr.hasFvar valH) = false := Bool.eq_false_iff.mpr hg2
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hg2F
      have hnd : natListNodupFO lps = true := hg2F.1.1.1.1
      have htyLb : tyH.toExpr.looseBVarsBounded 0 = true := by
        rw [← htyW.looseBVarsBounded_eq]; exact hg2F.1.1.1.2
      have htyHf : tyH.toExpr.hasFvar = false := by
        rw [← htyW.hasFvar_eq]; exact hg2F.1.1.2
      have hvalLb : valH.toExpr.looseBVarsBounded 0 = true := by
        rw [← hvalW.looseBVarsBounded_eq]; exact hg2F.1.2
      have hvalHf : valH.toExpr.hasFvar = false := by
        rw [← hvalW.hasFvar_eq]; exact hg2F.2
      dsimp only
      let st1 := st0.beginTask (UInt32.ofNat tLim) (nbePackCaps taskCtx)
      obtain ⟨hi1, hlim1, _, hc0⟩ := hinv0.beginTask_inv lps (UInt32.ofNat tLim) (nbePackCaps taskCtx)
      have hexp1 : ∀ x : Expr .anon, expandLets st1.lets x = x := expandLets_count_zero_u hc0
      have htyNoLet : hHasNoLetFVar tyH = true := by
        unfold hHasNoLetFVar; rw [htyW.fvarBound_eq, fvarBoundDeep_of_hasFvar_false _ htyHf]; decide
      have htyBel1 : tyH.toExpr.letsBelow st1.lets.count.toNat :=
        (letsBelow_zero_of_hHasNoLetFVar htyW htyNoLet).mono (Nat.zero_le _)
      have hvalNoLet : hHasNoLetFVar valH = true := by
        unfold hHasNoLetFVar; rw [hvalW.fvarBound_eq, fvarBoundDeep_of_hasFvar_false _ hvalHf]; decide
      have hvalBel1 : valH.toExpr.letsBelow st1.lets.count.toNat :=
        (letsBelow_zero_of_hHasNoLetFVar hvalW hvalNoLet).mono (Nat.zero_le _)
      have htyFr : NbEFrame 0 tyH.toExpr := nbEFrame_of_not_hasFvar htyHf htyLb
      have hvalFr : NbEFrame 0 valH.toExpr := nbEFrame_of_not_hasFvar hvalHf hvalLb
      have htyPreIn : NbEPreInOk (envAt st1.taskLimit) st1.lets chkTyRes tyH :=
        ⟨htyW, htyBel1, fun h => by rw [hexp1, hlim1]; exact htyCr0 h,
         fun l hl => by rw [hexp1, Expr.fvarLeaves_eq_nil_of_not_hasFvar htyHf] at hl; exact nomatch hl⟩
      have hinfT := nbeInferPreAnn_sound (fuel := fuel) htl htc (Nat.zero_le _) hi1 hlim1 htyPreIn
        (by rw [hexp1]; exact htyFr)
      cases hr2 : nbeInferPreAnn fuel taskCtx tLim chkTyRes 0 tyH st1 with
      | err st2 =>
        dsimp only; obtain ⟨hi2, _⟩ := hinfT.2 st2 hr2
        exact ⟨hi2.toCrossOnly, fun h => absurd h.symm accept_ne_fallback⟩
      | ok sty st2 =>
        dsimp only
        obtain ⟨hi2, hs12, htyCr, hstyOk, hfrSty, hinfTy⟩ := hinfT.1 sty st2 hr2
        rw [hlim1, hexp1] at htyCr hinfTy
        have hes := nbeEnsureSort_sound (fuel := fuel) htl htc (Nat.zero_le _) hi2 (hs12.limEq.trans hlim1)
          (hs12.limEq ▸ hs12.letsEq ▸ hstyOk) (hs12.letsEq ▸ nbEFrame_wscopedB hfrSty)
        cases hr3 : nbeEnsureSort fuel taskCtx 0 sty st2 with
        | mk uOpt st3 =>
          rw [hr3] at hes; dsimp only at hes ⊢
          have hs13 := hs12.trans hes.2.1
          cases uOpt with
          | none =>
            exact ⟨hes.1.toCrossOnly, fun h => absurd h.symm accept_ne_fallback⟩
          | some u =>
            dsimp only
            have hredU : Red (envAt (UInt32.ofNat tLim)) 0 (expandLets st1.lets sty.toExpr) (.sort u) := by
              have hr := hes.2.2 u rfl; rwa [hs12.limEq, hlim1, hs12.letsEq] at hr
            by_cases hth : (isThm && !Level.isAlwaysZero u) = true
            · rw [ite_eq_left hth]; exact ⟨hes.1.toCrossOnly, fun h => absurd h.symm accept_ne_fallback⟩
            · rw [ite_eq_right hth]
              have hzero : isThm = true → ∀ φ, Level.eval φ u = 0 := by
                intro ht
                have hiz : Level.isAlwaysZero u = true := by
                  cases hb : Level.isAlwaysZero u with
                  | true => rfl
                  | false => rw [ht, hb] at hth; exact absurd rfl hth
                exact Level.isAlwaysZero_sound hiz
              have hexp3 : ∀ x : Expr .anon, expandLets st3.lets x = x := by
                intro x; rw [hs13.letsEq]; exact hexp1 x
              have htyOk3 : NbEExprOk (envAt st3.taskLimit) st3.lets tyH :=
                ⟨htyW, hs13.letsEq ▸ htyBel1, by rw [hs13.limEq, hlim1, hexp3]; exact htyCr⟩
              have htp3 : NbETrustedPi (envAt st3.taskLimit) 0 0 (expandLets st3.lets tyH.toExpr) .never := by
                rw [hs13.limEq, hlim1, hexp3]
                exact ⟨expandLets st1.lets sty.toExpr, u, hinfTy, hredU, fun h => absurd rfl h⟩
              cases hvpa : valPreAnn with
              | true =>
                have hvalPreIn : NbEPreInOk (envAt st3.taskLimit) st3.lets chkValRes valH :=
                  ⟨hvalW, hs13.letsEq ▸ hvalBel1,
                   (fun h => by rw [hs13.limEq, hlim1, hexp3]; exact hvalCr0 hvpa h),
                   (fun l hl => by rw [hexp3, Expr.fvarLeaves_eq_nil_of_not_hasFvar hvalHf] at hl; exact nomatch hl)⟩
                have hch := nbeCheckPreAnn_sound (fuel := fuel) (trustedPi := true) htl htc (Nat.zero_le _) hes.1
                  (hs13.limEq.trans hlim1) hvalPreIn (by rw [hexp3]; exact hvalFr)
                  htyOk3 (by rw [hexp3]; exact htyFr) (fun _ => htp3)
                cases hr4 : nbeCheckPreAnn fuel taskCtx tLim chkValRes true 0 valH tyH st3 with
                | err st4 =>
                  dsimp only; obtain ⟨hi4, _⟩ := hch.2 st4 hr4
                  exact ⟨hi4.toCrossOnly, fun h => absurd h.symm accept_ne_fallback⟩
                | ok _ st4 =>
                  dsimp only
                  obtain ⟨hi4, _, hvalCr, _, _, vtype, hinfV, hdefV, _⟩ := hch.1 _ st4 hr4
                  rw [hs13.limEq, hlim1, hexp3] at hvalCr hinfV hdefV
                  have hAnnV : Annot 0 valH.toExpr valH.toExpr :=
                    annot_refl_of_noLet_wscopedB (exprNoLet_of_infer_full hinfV) (nbEFrame_wscopedB hvalFr) hvalFr.2.1
                  refine ⟨hi4.toCrossOnly, fun _ => ⟨hcvF, hpaT, hlimLt, hnd, htyLb, htyHf, hvalLb, hvalHf, htyCr,
                    ⟨expandLets st1.lets sty.toExpr, u, hinfTy, hredU, hzero⟩,
                    ⟨valH.toExpr, vtype, hAnnV, hvalCr, (fun _ => rfl), (fun h => nomatch h), hinfV, hdefV⟩⟩⟩
              | false =>
                by_cases hlpV : (!hAllLevelParamsDefined lps valH) = true
                · rw [ite_eq_left hlpV]; exact ⟨hes.1.toCrossOnly, fun h => absurd h.symm accept_ne_fallback⟩
                · rw [ite_eq_right hlpV]
                  have hvalLp : valH.toExpr.allLevelParamsDefined lps = true := by
                    rw [← hAllLevelParamsDefined_eq lps hvalW]
                    cases hb : hAllLevelParamsDefined lps valH with
                    | true => rfl
                    | false => rw [hb] at hlpV; exact absurd rfl hlpV
                  have hvalIn : NbEUnannInOk (envAt st3.taskLimit) lps st3.lets valH :=
                    ⟨hvalW, hs13.letsEq ▸ hvalBel1,
                     (fun l hl => by rw [hexp3, Expr.fvarLeaves_eq_nil_of_not_hasFvar hvalHf] at hl; exact nomatch hl),
                     (by rw [hexp3]; exact hvalLp)⟩
                  have hch := nbeCheckUnann_sound (fuel := fuel) (trustedPi := true) (baseDepth := 0) htl htc (Nat.zero_le _) hes.1
                    (hs13.limEq.trans hlim1) hvalIn (by rw [hexp3]; exact hvalFr)
                    htyOk3 (by rw [hexp3]; exact htyFr)
                    (fun _ => ⟨htp3, by rw [hexp3]; exact htyLp⟩)
                  cases hr4 : nbeCheckUnann fuel taskCtx tLim lps true 0 0 valH tyH st3 with
                  | err st4 =>
                    dsimp only; obtain ⟨hi4, _⟩ := hch.2 st4 hr4
                    exact ⟨hi4.toCrossOnly, fun h => absurd h.symm accept_ne_fallback⟩
                  | ok _ st4 =>
                    dsimp only
                    obtain ⟨hi4, _, _, _, valA, vtype, hAnnV, hcrV, hlpVA, hinfV, hdefV, _⟩ := hch.1 _ st4 hr4
                    rw [hs13.limEq, hlim1] at hcrV hinfV hdefV; rw [hexp3] at hAnnV hdefV
                    refine ⟨hi4.toCrossOnly, fun _ => ⟨hcvF, hpaT, hlimLt, hnd, htyLb, htyHf, hvalLb, hvalHf, htyCr,
                      ⟨expandLets st1.lets sty.toExpr, u, hinfTy, hredU, hzero⟩,
                      ⟨valA, vtype, hAnnV, hcrV, (fun h => nomatch h), (fun _ => hlpVA), hinfV, hdefV⟩⟩⟩

/-- **Top-Level Soundness of `nbeCheckTypeTask`:**
1. ALWAYS preserves persistent cross-task `NbECrossOnlyInv ctxF envAt stOut`.
2. Whenever `v = nbeAcceptVerdict32`, certifies full ZFC-model sort-typing of annotated `tyA`
   (`tyA = tyH.toExpr` if `preAnn = true`). -/
theorem nbeCheckTypeTask_sound {ctxF taskCtx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {st0 : NbEWorkerState} {preAnn chkTyRes : Bool}
    {tLim fuel : Nat} {lps : List LevelParam} {tyH : HExpr .anon}
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (hinv0 : NbECrossOnlyInv ctxF envAt st0)
    (htyW : tyH.Wf)
    (htyCr0 : preAnn = true → chkTyRes = false →
      tyH.toExpr.constsResolve (envAt (UInt32.ofNat tLim)) = true) :
    let r := nbeCheckTypeTask taskCtx st0 preAnn chkTyRes tLim lps tyH fuel
    NbECrossOnlyInv ctxF envAt r.1 ∧
    (r.2 = nbeAcceptVerdict32 →
      let env := envAt (UInt32.ofNat tLim)
      tLim < 0xFFFFFFFF ∧ natListNodupFO lps = true ∧
      tyH.toExpr.looseBVarsBounded 0 = true ∧ tyH.toExpr.hasFvar = false ∧
      ∃ tyA sty u, Annot 0 tyH.toExpr tyA ∧
        tyA.constsResolve env = true ∧
        (preAnn = true → tyA = tyH.toExpr) ∧
        (preAnn = false → tyA.allLevelParamsDefined lps = true) ∧
        Infer env .full 0 tyA sty ∧ Red env 0 sty (.sort u)) := by
  unfold nbeCheckTypeTask
  by_cases hg : (!Nat.blt tLim 0xFFFFFFFF || !natListNodupFO lps ||
      !HExpr.looseBVarsBounded 0 tyH || HExpr.hasFvar tyH) = true
  · rw [ite_eq_left hg]; exact ⟨hinv0, fun h => absurd h.symm accept_ne_fallback⟩
  · rw [ite_eq_right hg]
    have hgF : (!Nat.blt tLim 0xFFFFFFFF || !natListNodupFO lps ||
        !HExpr.looseBVarsBounded 0 tyH || HExpr.hasFvar tyH) = false := Bool.eq_false_iff.mpr hg
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hgF
    have hlimLt : tLim < 0xFFFFFFFF := nat_lt_of_blt_u hgF.1.1.1
    have hnd : natListNodupFO lps = true := hgF.1.1.2
    have htyLb : tyH.toExpr.looseBVarsBounded 0 = true := by rw [← htyW.looseBVarsBounded_eq]; exact hgF.1.2
    have htyHf : tyH.toExpr.hasFvar = false := by rw [← htyW.hasFvar_eq]; exact hgF.2
    dsimp only
    let st1 := st0.beginTask (UInt32.ofNat tLim) (nbePackCaps taskCtx)
    obtain ⟨hi1, hlim1, _, hc0⟩ := hinv0.beginTask_inv lps (UInt32.ofNat tLim) (nbePackCaps taskCtx)
    have hexp1 : ∀ x : Expr .anon, expandLets st1.lets x = x := expandLets_count_zero_u hc0
    have htyNoLet : hHasNoLetFVar tyH = true := by
      unfold hHasNoLetFVar; rw [htyW.fvarBound_eq, fvarBoundDeep_of_hasFvar_false _ htyHf]; decide
    have htyBel1 : tyH.toExpr.letsBelow st1.lets.count.toNat :=
      (letsBelow_zero_of_hHasNoLetFVar htyW htyNoLet).mono (Nat.zero_le _)
    have htyFr : NbEFrame 0 tyH.toExpr := nbEFrame_of_not_hasFvar htyHf htyLb
    have hstep :
        let tyStep : NbEAnnotInferRes :=
          if preAnn then
            match nbeInferPreAnn fuel taskCtx tLim chkTyRes 0 tyH st1 with
            | .err st2 => .err st2
            | .ok sty st2 => .ok tyH sty st2
          else
            if !hAllLevelParamsDefined lps tyH then .err st1
            else nbeAnnotInferUnann fuel taskCtx tLim lps 0 0 tyH st1
        (∀ tyA_H sty st2, tyStep = .ok tyA_H sty st2 →
          NbEWorkerInv ctxF envAt lps st2 ∧ NbEStateStep st1 st2 ∧
          NbEExprOk (envAt st2.taskLimit) st2.lets sty ∧
          NbEFrame 0 (expandLets st2.lets sty.toExpr) ∧
          Annot 0 tyH.toExpr (expandLets st2.lets tyA_H.toExpr) ∧
          (expandLets st2.lets tyA_H.toExpr).constsResolve (envAt (UInt32.ofNat tLim)) = true ∧
          (preAnn = true → expandLets st2.lets tyA_H.toExpr = tyH.toExpr) ∧
          (preAnn = false → (expandLets st2.lets tyA_H.toExpr).allLevelParamsDefined lps = true) ∧
          Infer (envAt (UInt32.ofNat tLim)) .full 0
            (expandLets st2.lets tyA_H.toExpr) (expandLets st2.lets sty.toExpr)) ∧
        (∀ st2, tyStep = .err st2 → NbEWorkerInv ctxF envAt lps st2) := by
      dsimp only
      cases hpa : preAnn with
      | true =>
        have htyPreIn : NbEPreInOk (envAt st1.taskLimit) st1.lets chkTyRes tyH :=
          ⟨htyW, htyBel1, (fun h => by rw [hexp1, hlim1]; exact htyCr0 hpa h),
           (fun l hl => by rw [hexp1, Expr.fvarLeaves_eq_nil_of_not_hasFvar htyHf] at hl; exact nomatch hl)⟩
        have hinf := nbeInferPreAnn_sound (fuel := fuel) htl htc (Nat.zero_le _) hi1 hlim1 htyPreIn
          (by rw [hexp1]; exact htyFr)
        cases hr2 : nbeInferPreAnn fuel taskCtx tLim chkTyRes 0 tyH st1 with
        | err st2 =>
          dsimp only; obtain ⟨hi2, _⟩ := hinf.2 st2 hr2
          exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbEAnnotInferRes.err.inj h; exact hi2⟩
        | ok sty st2 =>
          dsimp only; obtain ⟨hi2, hs12, htyCr, hstyOk, hfrSty, hinfTy⟩ := hinf.1 sty st2 hr2
          rw [hlim1, hexp1] at htyCr hinfTy
          have hAnnTy : Annot 0 tyH.toExpr tyH.toExpr :=
            annot_refl_of_noLet_wscopedB (exprNoLet_of_infer_full hinfTy) (nbEFrame_wscopedB htyFr) htyFr.2.1
          exact ⟨fun tyA_H sty' st' h => by
            obtain ⟨rfl, rfl, rfl⟩ := NbEAnnotInferRes.ok.inj h
            refine ⟨hi2, hs12.toStateStep, hs12.limEq ▸ hs12.letsEq ▸ hstyOk,
              hs12.letsEq ▸ hfrSty, ?_, ?_, ?_, (fun h => nomatch h), ?_⟩
            · rw [hs12.letsEq, hexp1]; exact hAnnTy
            · rw [hs12.letsEq, hexp1]; exact htyCr
            · intro _; rw [hs12.letsEq, hexp1]
            · rw [hs12.letsEq, hexp1]; exact hinfTy,
            fun _ h => nomatch h⟩
      | false =>
        by_cases hlp : (!hAllLevelParamsDefined lps tyH) = true
        · rw [ite_eq_left hlp]
          exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbEAnnotInferRes.err.inj h; exact hi1⟩
        · rw [ite_eq_right hlp]
          have htyLp : tyH.toExpr.allLevelParamsDefined lps = true := by
            rw [← hAllLevelParamsDefined_eq lps htyW]
            cases hb : hAllLevelParamsDefined lps tyH with
            | true => rfl
            | false => rw [hb] at hlp; exact absurd rfl hlp
          have htyIn : NbEUnannInOk (envAt st1.taskLimit) lps st1.lets tyH :=
            ⟨htyW, htyBel1,
             (fun l hl => by rw [hexp1, Expr.fvarLeaves_eq_nil_of_not_hasFvar htyHf] at hl; exact nomatch hl),
             (by rw [hexp1]; exact htyLp)⟩
          have han := nbeAnnotInferUnann_sound (fuel := fuel) (baseDepth := 0) htl htc (Nat.zero_le _)
            hi1 hlim1 htyIn (by rw [hexp1]; exact htyFr)
          exact ⟨fun tyA_H sty st2 h => by
            obtain ⟨hi2, hs12, htaOk, hstyOk, _, hfrSty, hAnn, hlpA, hinfA, _⟩ := han.1 tyA_H sty st2 h
            rw [hlim1] at htaOk hinfA
            rw [hexp1] at hAnn
            exact ⟨hi2, hs12, hs12.limEq ▸ hstyOk, hfrSty, hAnn, htaOk.2.2, (fun h => nomatch h), (fun _ => hlpA), hinfA⟩,
            fun st2 h => (han.2 st2 h).1⟩
    have hcont : ∀ tyStep : NbEAnnotInferRes,
        (∀ tyA_H sty st2, tyStep = .ok tyA_H sty st2 →
          NbEWorkerInv ctxF envAt lps st2 ∧ NbEStateStep st1 st2 ∧
          NbEExprOk (envAt st2.taskLimit) st2.lets sty ∧
          NbEFrame 0 (expandLets st2.lets sty.toExpr) ∧
          Annot 0 tyH.toExpr (expandLets st2.lets tyA_H.toExpr) ∧
          (expandLets st2.lets tyA_H.toExpr).constsResolve (envAt (UInt32.ofNat tLim)) = true ∧
          (preAnn = true → expandLets st2.lets tyA_H.toExpr = tyH.toExpr) ∧
          (preAnn = false → (expandLets st2.lets tyA_H.toExpr).allLevelParamsDefined lps = true) ∧
          Infer (envAt (UInt32.ofNat tLim)) .full 0
            (expandLets st2.lets tyA_H.toExpr) (expandLets st2.lets sty.toExpr)) →
        (∀ st2, tyStep = .err st2 → NbEWorkerInv ctxF envAt lps st2) →
        let r := match tyStep with
          | .err st2 => (st2, nbeFallbackVerdict32)
          | .ok _ sty st2 =>
            let (uOpt, st3) := nbeEnsureSort fuel taskCtx 0 sty st2
            match uOpt with
            | some _ => (st3, nbeAcceptVerdict32)
            | none => (st3, nbeFallbackVerdict32)
        NbECrossOnlyInv ctxF envAt r.1 ∧
        (r.2 = nbeAcceptVerdict32 →
          tLim < 0xFFFFFFFF ∧ natListNodupFO lps = true ∧
          tyH.toExpr.looseBVarsBounded 0 = true ∧ tyH.toExpr.hasFvar = false ∧
          ∃ tyA sty u, Annot 0 tyH.toExpr tyA ∧
            tyA.constsResolve (envAt (UInt32.ofNat tLim)) = true ∧
            (preAnn = true → tyA = tyH.toExpr) ∧
            (preAnn = false → tyA.allLevelParamsDefined lps = true) ∧
            Infer (envAt (UInt32.ofNat tLim)) .full 0 tyA sty ∧
            Red (envAt (UInt32.ofNat tLim)) 0 sty (.sort u)) := by
      intro tyStep hok herr
      cases tyStep with
      | err st2 =>
        exact ⟨(herr st2 rfl).toCrossOnly, fun h => absurd h.symm accept_ne_fallback⟩
      | ok tyA_H sty st2 =>
        dsimp only
        obtain ⟨hi2, hs12, hstyOk, hfrSty, hAnn, hcrA, hpreEq, hlpA, hinfA⟩ := hok tyA_H sty st2 rfl
        have hes := nbeEnsureSort_sound (fuel := fuel) htl htc (Nat.zero_le _) hi2
          (hs12.limEq.trans hlim1) hstyOk (nbEFrame_wscopedB hfrSty)
        cases hr3 : nbeEnsureSort fuel taskCtx 0 sty st2 with
        | mk uOpt st3 =>
          rw [hr3] at hes; dsimp only at hes ⊢
          cases uOpt with
          | none => exact ⟨hes.1.toCrossOnly, fun h => absurd h.symm accept_ne_fallback⟩
          | some u =>
            have hredU : Red (envAt (UInt32.ofNat tLim)) 0 (expandLets st2.lets sty.toExpr) (.sort u) := by
              have hr := hes.2.2 u rfl; rwa [hs12.limEq, hlim1] at hr
            exact ⟨hes.1.toCrossOnly, fun _ => ⟨hlimLt, hnd, htyLb, htyHf,
              expandLets st2.lets tyA_H.toExpr, expandLets st2.lets sty.toExpr, u,
              hAnn, hcrA, hpreEq, hlpA, hinfA, hredU⟩⟩
    exact hcont _ hstep.1 hstep.2

end Ix.ConIx.Verify
