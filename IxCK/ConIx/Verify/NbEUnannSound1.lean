module

public import IxCK.ConIx.Verify.NbEUnannBase
import all IxCK.Kernel.Verify.NativeTypes
import all IxCK.Kernel.Verify.EqFast

@[expose] public section

/-!
# Soundness of Unannotated NbE Checker — Part 1 (`IxCK.ConIx.Verify.NbEUnannSound1`)

Proves the fuel-inductive step theorems for the first 6 Section 2 functions in `NbE.lean`:
1. `step_nbeCheckUnann`
2. `step_nbeCheckUnannLamTele`
3. `step_nbeCheckUnannAppSpine`
4. `step_nbeInferUnann`
5. `step_nbeInferUnannStep`
6. `step_nbeInferUnannForallTele`

Plus exports the shared `nbeUnann_letE_prep` helper reused by `nbeAnnotInferUnannStep` in `NbESound.lean`.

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
  hIsSmallMeta hAllBVarClosed hEqInstListClosed
  hCollectAppSpineAcc hCollectAppSpineRev hExprAsConst? hExprAsForall? hExprAsSort?
  hLamPw hTypeSortPW
  hexprEqFO_toExpr keyEqArr_sound pwEqFO_eq pwParamsDefinedFO_eq
  hAllBVarClosed_iff hEqInstListClosed_sound
  hCollectAppSpineAcc_spec hCollectAppSpineRev_spec
  hLamPw_eq hTypeSortPW_sound
  constsResolve_getAppFn constsResolve_getAppArgs constsResolve_mkAppN
  constsResolve_instantiateList constsResolve_abstract1 constsResolve_abstractRange
  abstractRange_zero abstractRange_succ abstractRange_eq_self
  abstractRange_instantiateList_fvarChain
  fvarRange_le_fvarBoundDeep fvarsBelow_of_fvarRange_le)
open Ix.Kernel.Rules (Grade Red DefEq DefEqList Infer Annot)
open Ix.ConIx

local instance (priority := high) instBEqU8NbEU1 : BEq UInt8 := ⟨beqU8⟩
local instance (priority := high) instBEqU32NbEU1 : BEq UInt32 := ⟨beqU32⟩
local instance (priority := high) instBEqU64NbEU1 : BEq UInt64 := ⟨beqU64⟩

section UnannHelpers

variable {ctxF taskCtx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
  {lps : List LevelParam} {tLim fuel : Nat}

/-- Shared `.letE` preparation for `nbeCheckUnann`, `nbeInferUnannStep`, and `nbeAnnotInferUnannStep`:
annotates `ty` and `v`, checks `DefEq tv ty'`, pushes `let` (lazy or eager), and opens `b` into
`bOpen` whose `expandLets` equals `(expandLets st.lets b).instantiate1 vExp 0`! -/
theorem nbeUnann_letE_prep
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (ih : NbEUnannSound ctxF taskCtx envAt lps tLim fuel)
    {baseDepth d : Nat} {hh : UInt64} {mm : UInt64} {ty v b : HExpr .anon} {lm : LetMeta}
    {st : NbEWorkerState} {R : Type _}
    (fErr : NbEWorkerState → R)
    (fOk : HExpr .anon → NbEWorkerState → R)
    (P : R → Prop)
    (hdLe : d ≤ nbeLetFVarBase)
    (hinv : NbEWorkerInv ctxF envAt lps st) (hlim : st.taskLimit = UInt32.ofNat tLim)
    (he : NbEUnannInOk (envAt st.taskLimit) lps st.lets (.letE hh mm ty v b lm))
    (hfrE : NbEFrame d (expandLets st.lets (HExpr.letE hh mm ty v b lm).toExpr))
    (hErr : ∀ st', NbEWorkerInv ctxF envAt lps st' → NbEStateStep st st' → P (fErr st'))
    (hCont : ∀ bOpen st6 vExp,
      NbEWorkerInv ctxF envAt lps st6 → NbEStateStep st st6 →
      NbEUnannInOk (envAt st6.taskLimit) lps st6.lets bOpen →
      NbEFrame d (expandLets st6.lets bOpen.toExpr) →
      Annot d (expandLets st.lets v.toExpr) vExp →
      expandLets st6.lets bOpen.toExpr = (expandLets st.lets b.toExpr).instantiate1 vExp 0 →
      P (fOk bOpen st6)) :
    P (match nbeAnnotInferUnann fuel taskCtx tLim lps baseDepth d ty st with
       | .err st1 => fErr st1
       | .ok ty' sty st1 =>
         let (uOpt, st2) := nbeEnsureSort fuel taskCtx d sty st1
         match uOpt with
         | none => fErr st2
         | some _ =>
           match nbeAnnotInferUnann fuel taskCtx tLim lps baseDepth d v st2 with
           | .err st3 => fErr st3
           | .ok v' tv st3 =>
             let eqOk : NbEBoolRes :=
               if hexprEqFO tv ty' then .ok true st3
               else nbeDefEq fuel taskCtx d true tv ty' st3
             match eqOk with
             | .err st4 => fErr st4
             | .ok false st4 => fErr st4
             | .ok true st4 =>
               let (st5, letIdx) := st4.pushLet v' tv d
               if Nat.beq letIdx 0 then
                 let ⟨bOpen, st6⟩ := st5.inst1S b v' 0
                 fOk bOpen st6
               else
                 let letFv := HExpr.mkFVar letIdx tv
                 let ⟨bOpen, st6⟩ := st5.inst1S b letFv 0
                 fOk bOpen st6) := by
  obtain ⟨hW, hBel, hfvrE, hlpE⟩ := he
  obtain ⟨htyW, hvW, hbW⟩ := hW.inv_letE
  simp only [HExpr.toExpr, Expr.letsBelow] at hBel
  rw [HExpr.toExpr, expandLets_letE] at hfrE hfvrE hlpE
  simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at hlpE
  obtain ⟨hwE, hlbE, hlE⟩ := hfrE
  simp only [Expr.WScoped] at hwE
  simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlbE
  have hfrTy : NbEFrame d (expandLets st.lets ty.toExpr) :=
    ⟨hwE.1, hlbE.1.1, fun l h => hlE l (by simp [Expr.fvarLeaves, h])⟩
  have hfrV : NbEFrame d (expandLets st.lets v.toExpr) :=
    ⟨hwE.2.1, hlbE.1.2, fun l h => hlE l (by simp [Expr.fvarLeaves, h])⟩
  have htyIn : NbEUnannInOk (envAt st.taskLimit) lps st.lets ty :=
    ⟨htyW, hBel.1, fun l h => hfvrE l (by simp [Expr.fvarLeaves, h]), hlpE.1.1⟩
  have hvIn : NbEUnannInOk (envAt st.taskLimit) lps st.lets v :=
    ⟨hvW, hBel.2.1, fun l h => hfvrE l (by simp [Expr.fvarLeaves, h]), hlpE.1.2⟩
  have hfvrB : NbEFVarTypesRes (envAt st.taskLimit) (expandLets st.lets b.toExpr) :=
    fun l h => hfvrE l (by simp [Expr.fvarLeaves, h])
  have hlB : (expandLets st.lets b.toExpr).LeavesBounded :=
    fun l h => hlE l (by simp [Expr.fvarLeaves, h])
  have h1 := ih.annotInferUnann baseDepth d ty st hdLe hinv hlim htyIn hfrTy
  cases hr1 : nbeAnnotInferUnann fuel taskCtx tLim lps baseDepth d ty st with
  | err st1 =>
    dsimp only; obtain ⟨hi1, hs1⟩ := h1.2 st1 hr1; exact hErr st1 hi1 hs1
  | ok ty' sty st1 =>
    dsimp only
    obtain ⟨hi1, hs1, hty'Ok, hstyOk, hfrTy', hfrSty, _, _, _, _⟩ := h1.1 ty' sty st1 hr1
    have hes := nbeEnsureSort_sound (fuel := fuel) htl htc hdLe hi1 (hs1.limEq.trans hlim)
      (hs1.limEq ▸ hstyOk) (nbEFrame_wscopedB hfrSty)
    cases hr2 : nbeEnsureSort fuel taskCtx d sty st1 with
    | mk uOpt st2 =>
      rw [hr2] at hes; dsimp only at hes ⊢
      have hs02 := hs1.trans hes.2.1.toStateStep
      cases uOpt with
      | none => exact hErr st2 hes.1 hs02
      | some _ =>
        dsimp only
        have hvIn2 := hs02.unannInOk hinv hes.1 hvIn
        have hfrV2 : NbEFrame d (expandLets st2.lets v.toExpr) := by
          rw [hs02.expandEq hinv hes.1 hBel.2.1]; exact hfrV
        have h3 := ih.annotInferUnann baseDepth d v st2 hdLe hes.1 (hs02.limEq.trans hlim) hvIn2 hfrV2
        cases hr3 : nbeAnnotInferUnann fuel taskCtx tLim lps baseDepth d v st2 with
        | err st3 =>
          dsimp only; obtain ⟨hi3, hs3⟩ := h3.2 st3 hr3; exact hErr st3 hi3 (hs02.trans hs3)
        | ok v' tv st3 =>
          dsimp only
          obtain ⟨hi3, hs3, hv'Ok, htvOk, hfrV', hfrTv, hAnnV, hlpV', hInfV, _⟩ := h3.1 v' tv st3 hr3
          have hs03 := hs02.trans hs3
          have hty'Ok3 := (hes.2.1.toStateStep.trans hs3).exprOk hi1 hi3 (hs1.limEq ▸ hty'Ok)
          have hfrTy'3 : NbEFrame d (expandLets st3.lets ty'.toExpr) := by
            rw [(hes.2.1.toStateStep.trans hs3).expandEq hi1 hi3 hty'Ok.2.1]; exact hfrTy'
          have hAnnV0 : Annot d (expandLets st.lets v.toExpr) (expandLets st3.lets v'.toExpr) := by
            rwa [hs02.expandEq hinv hes.1 hBel.2.1] at hAnnV
          have hEqSpec :
              let eqOk : NbEBoolRes :=
                if hexprEqFO tv ty' then .ok true st3
                else nbeDefEq fuel taskCtx d true tv ty' st3
              (∀ b4 st4, eqOk = .ok b4 st4 → NbEWorkerInv ctxF envAt lps st4 ∧ NbERedStep st3 st4) ∧
              (∀ st4, eqOk = .err st4 → NbEWorkerInv ctxF envAt lps st4 ∧ NbERedStep st3 st4) := by
            dsimp only
            by_cases heq : hexprEqFO tv ty' = true
            · rw [ite_eq_left heq]
              exact ⟨fun _ _ h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h; exact ⟨hi3, .refl _⟩,
                     fun _ h => nomatch h⟩
            · rw [ite_eq_right heq]
              have hde := nbeDefEq_sound (fuel := fuel) (useCache := true) htl htc hdLe hi3
                (hs03.limEq.trans hlim) (hs3.limEq ▸ htvOk) hty'Ok3
                (nbEFrame_wscopedB hfrTv) (nbEFrame_wscopedB hfrTy'3)
              exact ⟨fun b4 st4 h => let r := hde.1 b4 st4 h; ⟨r.1, r.2.1⟩, hde.2⟩
          cases hr4 : (if hexprEqFO tv ty' then .ok true st3 else nbeDefEq fuel taskCtx d true tv ty' st3) with
          | err st4 =>
            dsimp only; obtain ⟨hi4, hs4⟩ := hEqSpec.2 st4 hr4
            exact hErr st4 hi4 (hs03.trans hs4.toStateStep)
          | ok b4 st4 =>
            obtain ⟨hi4, hs4⟩ := hEqSpec.1 b4 st4 hr4
            have hs04 := hs03.trans hs4.toStateStep
            cases b4 with
            | false => exact hErr st4 hi4 hs04
            | true =>
              dsimp only
              have hpush := NbEWorkerState.pushLet_inv hi4 hv'Ok.1 htvOk.1
                (hs4.letsEq ▸ hv'Ok.2.1) (hs4.letsEq ▸ htvOk.2.1)
                (by rw [hs4.letsEq]; exact bvarBound_eq_zero_iff_lbb0.mpr hfrV'.2.1)
                (by rw [hs4.letsEq]; exact fvarBoundDeep_le_of_wscoped hfrV'.1)
                (by rw [hs4.letsEq]; exact fvarBoundDeep_le_of_wscoped hfrTv.1)
                (by rw [hs4.letsEq]; exact nbEFrame_wscopedB hfrV')
                (by rw [hs4.letsEq]; exact nbEFrame_wscopedB hfrTv)
                (by rw [hs4.limEq, hs4.letsEq, hs3.limEq, hs02.limEq, ← hs02.limEq]; exact hv'Ok.2.2)
                (by rw [hs4.limEq, hs4.letsEq, hs3.limEq, hs02.limEq, ← hs02.limEq]; exact htvOk.2.2)
                (by rw [hs4.letsEq]; exact hlpV')
                (by rw [hs4.limEq, hs4.letsEq, hs3.limEq]; exact hInfV)
              cases hr5 : st4.pushLet v' tv d with
              | mk st5 letIdx =>
                rw [hr5] at hpush; dsimp only at hpush ⊢
                obtain ⟨hi5, hs5, hnz⟩ := hpush
                have hs05 := hs04.trans hs5
                have hv'Exp5 : expandLets st5.lets v'.toExpr = expandLets st3.lets v'.toExpr := by
                  rw [hs5.expandEq hi4 hi5 (hs4.letsEq ▸ hv'Ok.2.1), hs4.letsEq]
                have hbExp5 : expandLets st5.lets b.toExpr = expandLets st.lets b.toExpr :=
                  hs05.expandEq hinv hi5 hBel.2.2
                have hfrInst : NbEFrame d ((expandLets st.lets b.toExpr).instantiate1 (expandLets st3.lets v'.toExpr) 0) :=
                  ⟨Expr.WScoped.instantiate1_gen hfrV'.1 0 hwE.2.2,
                   lbb_inst1_u hfrV'.2.1 hlbE.2,
                   fun l h => by
                     rcases Expr.fvarLeaves_instantiate1 _ 0 h with h1 | h2
                     · exact hlB l h1
                     · exact hfrV'.2.2 l h2⟩
                have hfvrInst : NbEFVarTypesRes (envAt st.taskLimit)
                    ((expandLets st.lets b.toExpr).instantiate1 (expandLets st3.lets v'.toExpr) 0) :=
                  nbEFVarTypesRes_instantiate1 hfvrB
                    (nbEFVarTypesRes_of_constsResolve (hs02.limEq ▸ hv'Ok.2.2))
                have hlpInst : ((expandLets st.lets b.toExpr).instantiate1 (expandLets st3.lets v'.toExpr) 0).allLevelParamsDefined lps = true :=
                  allLevelParamsDefined_instantiate1_gen hlpV' 0 hlpE.2
                by_cases hidx0 : Nat.beq letIdx 0 = true
                · rw [ite_eq_left hidx0]
                  have hinst := NbEWorkerState.inst1S_spec hi5 (d := 0) hbW hv'Ok.1
                  cases hr6 : st5.inst1S b v' 0 with
                  | mk bOpen st6 =>
                    rw [hr6] at hinst; dsimp only at hinst ⊢
                    obtain ⟨hboW, hboTo, hi6, hs6⟩ := hinst
                    have hs06 := hs05.trans hs6
                    have hboBel5 : bOpen.toExpr.letsBelow st5.lets.count.toNat := by
                      rw [hboTo]
                      exact instantiate1_letsBelow ((hs4.letsEq ▸ hv'Ok.2.1).mono hs5.letsExt.countLe) 0
                        (hBel.2.2.mono hs05.letsExt.countLe)
                    have hboExp : expandLets st6.lets bOpen.toExpr =
                        (expandLets st.lets b.toExpr).instantiate1 (expandLets st3.lets v'.toExpr) 0 := by
                      rw [hs6.expandEq hi5 hi6 hboBel5, hboTo,
                          expandLets_instantiate1 hi5.letsInv, hbExp5, hv'Exp5]
                    exact hCont bOpen st6 (expandLets st3.lets v'.toExpr) hi6 hs06
                      ⟨hboW, hboBel5.mono hs6.letsExt.countLe,
                       by rw [hs06.limEq, hboExp]; exact hfvrInst,
                       by rw [hboExp]; exact hlpInst⟩
                      (by rw [hboExp]; exact hfrInst) hAnnV0 hboExp
                · rw [ite_eq_right hidx0]
                  have hne0 : letIdx ≠ 0 := fun h => hidx0 (by rw [h]; exact Nat.beq_refl _)
                  obtain ⟨hidxEq, hcnt5, _, hgv5, _, _⟩ := hnz hne0
                  let letFv := HExpr.mkFVar letIdx tv
                  have hfvW : letFv.Wf := HExpr.Wf.fvar letIdx htvOk.1
                  have hfvBel5 : letFv.toExpr.letsBelow st5.lets.count.toNat := by
                    rw [HExpr.toExpr_mkFVar]
                    exact ⟨fun _ => by omega, (hs4.letsEq ▸ htvOk.2.1).mono hs5.letsExt.countLe⟩
                  have hfvExp5 : expandLets st5.lets letFv.toExpr = expandLets st3.lets v'.toExpr := by
                    rw [HExpr.toExpr_mkFVar, expandLets_letFVar hi5.letsInv.wf hgv5, hv'Exp5]
                  have hinst := NbEWorkerState.inst1S_spec hi5 (d := 0) hbW hfvW
                  cases hr6 : st5.inst1S b letFv 0 with
                  | mk bOpen st6 =>
                    rw [hr6] at hinst; dsimp only at hinst ⊢
                    obtain ⟨hboW, hboTo, hi6, hs6⟩ := hinst
                    have hs06 := hs05.trans hs6
                    have hboBel5 : bOpen.toExpr.letsBelow st5.lets.count.toNat := by
                      rw [hboTo]
                      exact instantiate1_letsBelow hfvBel5 0 (hBel.2.2.mono hs05.letsExt.countLe)
                    have hboExp : expandLets st6.lets bOpen.toExpr =
                        (expandLets st.lets b.toExpr).instantiate1 (expandLets st3.lets v'.toExpr) 0 := by
                      rw [hs6.expandEq hi5 hi6 hboBel5, hboTo,
                          expandLets_instantiate1 hi5.letsInv, hbExp5, hfvExp5]
                    exact hCont bOpen st6 (expandLets st3.lets v'.toExpr) hi6 hs06
                      ⟨hboW, hboBel5.mono hs6.letsExt.countLe,
                       by rw [hs06.limEq, hboExp]; exact hfvrInst,
                       by rw [hboExp]; exact hlpInst⟩
                      (by rw [hboExp]; exact hfrInst) hAnnV0 hboExp

private theorem nbeCheckUnann_inferFallback
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (ih : NbEUnannSound ctxF taskCtx envAt lps tLim fuel)
    {baseDepth d : Nat} {e target : HExpr .anon} {st : NbEWorkerState}
    (hdLe : d ≤ nbeLetFVarBase)
    (hinv : NbEWorkerInv ctxF envAt lps st) (hlim : st.taskLimit = UInt32.ofNat tLim)
    (he : NbEUnannInOk (envAt st.taskLimit) lps st.lets e)
    (hfrE : NbEFrame d (expandLets st.lets e.toExpr))
    (htOk : NbEExprOk (envAt st.taskLimit) st.lets target)
    (hfrT : NbEFrame d (expandLets st.lets target.toExpr)) :
    let body : NbEExprRes :=
      match nbeInferUnann fuel taskCtx tLim lps baseDepth d e st with
      | .err st1 => .err st1
      | .ok bt st1 =>
        if hexprEqFO bt target then .ok bt st1
        else
          match nbeDefEq fuel taskCtx d true bt target st1 with
          | .ok true st2 => .ok bt st2
          | .ok false st2 => .err st2
          | .err st2 => .err st2
    (∀ retTy st', body = .ok retTy st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
      NbEExprOk (envAt st.taskLimit) st'.lets retTy ∧
      NbEFrame d (expandLets st'.lets retTy.toExpr) ∧
      ∃ ea tyOut, Annot d (expandLets st.lets e.toExpr) ea ∧
        ea.constsResolve (envAt st.taskLimit) = true ∧
        ea.allLevelParamsDefined lps = true ∧
        Infer (envAt st.taskLimit) .full d ea tyOut ∧
        DefEq (envAt st.taskLimit) d tyOut (expandLets st.lets target.toExpr) ∧
        NbECheckRetRel (expandLets st'.lets retTy.toExpr) tyOut) ∧
    (∀ st', body = .err st' → NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st') := by
  dsimp only
  have hinf := ih.inferUnann baseDepth d e st hdLe hinv hlim he hfrE
  cases hr1 : nbeInferUnann fuel taskCtx tLim lps baseDepth d e st with
  | err st1 =>
    dsimp only; obtain ⟨hi1, hs1⟩ := hinf.2 st1 hr1
    exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs1⟩⟩
  | ok bt st1 =>
    dsimp only
    obtain ⟨hi1, hs1, hbtOk, hfrBt, ea, hAnn, hcrEa, hlpEa, hinfEa, _⟩ := hinf.1 bt st1 hr1
    have htOk1 := hs1.exprOk hinv hi1 htOk
    have htExp1 : expandLets st1.lets target.toExpr = expandLets st.lets target.toExpr :=
      hs1.expandEq hinv hi1 htOk.2.1
    by_cases heq : hexprEqFO bt target = true
    · rw [ite_eq_left heq]
      have hto := hexprEqFO_toExpr heq
      exact ⟨fun retTy st' h => by
        obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
        refine ⟨hi1, hs1, hbtOk, hfrBt, ea, expandLets st1.lets bt.toExpr, hAnn, hcrEa, hlpEa, hinfEa, ?_, Or.inl rfl⟩
        rw [hto, htExp1]; exact .refl,
        fun _ h => nomatch h⟩
    · rw [ite_eq_right heq]
      have hde := nbeDefEq_sound (fuel := fuel) (useCache := true) htl htc hdLe hi1
        (hs1.limEq.trans hlim) (hs1.limEq ▸ hbtOk) htOk1
        (nbEFrame_wscopedB hfrBt) (by rw [htExp1]; exact nbEFrame_wscopedB hfrT)
      cases hr2 : nbeDefEq fuel taskCtx d true bt target st1 with
      | err st2 =>
        dsimp only; obtain ⟨hi2, hs2⟩ := hde.2 st2 hr2
        exact ⟨(fun _ _ h => nomatch h),
               fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi2, hs1.trans hs2.toStateStep⟩⟩
      | ok b2 st2 =>
        obtain ⟨hi2, hs2, hdeq0⟩ := hde.1 b2 st2 hr2
        cases b2 with
        | false =>
          exact ⟨(fun _ _ h => nomatch h),
                 fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi2, hs1.trans hs2.toStateStep⟩⟩
        | true =>
          exact ⟨fun retTy st' h => by
            obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
            refine ⟨hi2, hs1.trans hs2.toStateStep, hs2.letsEq ▸ hbtOk, hs2.letsEq ▸ hfrBt,
              ea, expandLets st1.lets bt.toExpr, hAnn, hcrEa, hlpEa, hinfEa, ?_, by rw [hs2.letsEq]; exact Or.inl rfl⟩
            have hd' := hdeq0 rfl
            rw [hs1.limEq, htExp1] at hd'; exact hd',
            fun _ h => nomatch h⟩

/-! ### 1. `nbeCheckUnann` -/

private theorem nbeCheckUnann_succ (ctx : FinalHEnv .anon) (tLim : Nat) (lps : List LevelParam)
    (trustedPi : Bool) (baseDepth depth : Nat) (e expTy : HExpr .anon) (st : NbEWorkerState) :
    nbeCheckUnann (fuel + 1) ctx tLim lps trustedPi baseDepth depth e expTy st =
    match e with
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
                nbeCheckUnann fuel ctx tLim lps trustedPi baseDepth depth bOpen expTy st6
              else
                let letFv := HExpr.mkFVar letIdx tv
                let ⟨bOpen, st6⟩ := st5.inst1S b letFv 0
                nbeCheckUnann fuel ctx tLim lps trustedPi baseDepth depth bOpen expTy st6
    | .lam _ _ _ _ _ =>
      match expTy with
      | .forallE _ _ _ _ _ =>
        match nbeCheckUnannLamTele fuel ctx tLim lps trustedPi baseDepth depth 0 e expTy [] .never st with
        | .ok _ st1 => .ok expTy st1
        | .err st1 => .err st1
      | _ =>
        match nbeWhnf fuel ctx depth expTy st with
        | .err st1 => .err st1
        | .ok wExp st1 =>
          match wExp with
          | .forallE _ _ _ _ _ =>
            match nbeCheckUnannLamTele fuel ctx tLim lps false baseDepth depth 0 e wExp [] .never st1 with
            | .ok _ st2 => .ok wExp st2
            | .err st2 => .err st2
          | _ =>
            match nbeInferUnann fuel ctx tLim lps baseDepth depth e st1 with
            | .err st2 => .err st2
            | .ok bt st2 =>
              if hexprEqFO bt wExp then .ok bt st2
              else
                match nbeDefEq fuel ctx depth true bt wExp st2 with
                | .ok true st3 => .ok bt st3
                | .ok false st3 => .err st3
                | .err st3 => .err st3
    | .app _ _ _ _ =>
      if nbeCanCrossCacheSimple depth e then
        match nbeInferUnann fuel ctx tLim lps baseDepth depth e st with
        | .err st1 => .err st1
        | .ok bt st1 =>
          if hexprEqFO bt expTy then .ok bt st1
          else
            match nbeDefEq fuel ctx depth true bt expTy st1 with
            | .ok true st2 => .ok bt st2
            | .ok false st2 => .err st2
            | .err st2 => .err st2
      else
        match st.inferUnannC.get? e depth st.taskEpoch with
        | some bt =>
          if hexprEqFO bt expTy then .ok bt st
          else
            match nbeDefEq fuel ctx depth true bt expTy st with
            | .ok true st1 => .ok bt st1
            | .ok false st1 => .err st1
            | .err st1 => .err st1
        | none =>
          let sp := hCollectAppSpineAcc e []
          match nbeInferUnann fuel ctx tLim lps baseDepth depth sp.fn st with
          | .err st1 => .err st1
          | .ok tf st1 =>
            match nbeCheckUnannAppSpine fuel ctx tLim lps baseDepth depth tf [] sp.args expTy st1 with
            | .err st2 => .err st2
            | .ok bt st2 => .ok bt (st2.setInferUnann e bt depth)
    | _ =>
      match nbeInferUnann fuel ctx tLim lps baseDepth depth e st with
      | .err st1 => .err st1
      | .ok bt st1 =>
        if hexprEqFO bt expTy then .ok bt st1
        else
          match nbeDefEq fuel ctx depth true bt expTy st1 with
          | .ok true st2 => .ok bt st2
          | .ok false st2 => .err st2
          | .err st2 => .err st2 := rfl

theorem step_nbeCheckUnann
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (ih : NbEUnannSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ trustedPi baseDepth d e expTy st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st → st.taskLimit = UInt32.ofNat tLim →
      NbEUnannInOk (envAt st.taskLimit) lps st.lets e →
      NbEFrame d (expandLets st.lets e.toExpr) →
      NbEExprOk (envAt st.taskLimit) st.lets expTy →
      NbEFrame d (expandLets st.lets expTy.toExpr) →
      (trustedPi = true →
        NbETrustedPi (envAt st.taskLimit) d 0 (expandLets st.lets expTy.toExpr) .never ∧
        (expandLets st.lets expTy.toExpr).allLevelParamsDefined lps = true) →
      (∀ retTy st', nbeCheckUnann (fuel + 1) taskCtx tLim lps trustedPi baseDepth d e expTy st = .ok retTy st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
        NbEExprOk (envAt st.taskLimit) st'.lets retTy ∧
        NbEFrame d (expandLets st'.lets retTy.toExpr) ∧
        ∃ ea tyOut, Annot d (expandLets st.lets e.toExpr) ea ∧
          ea.constsResolve (envAt st.taskLimit) = true ∧
          ea.allLevelParamsDefined lps = true ∧
          Infer (envAt st.taskLimit) .full d ea tyOut ∧
          DefEq (envAt st.taskLimit) d tyOut (expandLets st.lets expTy.toExpr) ∧
          NbECheckRetRel (expandLets st'.lets retTy.toExpr) tyOut) ∧
      (∀ st', nbeCheckUnann (fuel + 1) taskCtx tLim lps trustedPi baseDepth d e expTy st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st') := by
  intro trustedPi baseDepth d e expTy st hdLe hinv hlim he hfrE hexpOk hfrExp htp
  have htc' := htc st hlim
  rw [nbeCheckUnann_succ]; dsimp only
  cases e with
  | letE hh mm ty v b lm =>
    dsimp only
    exact nbeUnann_letE_prep htl htc ih NbEExprRes.err
      (fun bOpen st6 => nbeCheckUnann fuel taskCtx tLim lps trustedPi baseDepth d bOpen expTy st6)
      (fun r =>
        (∀ retTy st', r = .ok retTy st' →
          NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
          NbEExprOk (envAt st.taskLimit) st'.lets retTy ∧
          NbEFrame d (expandLets st'.lets retTy.toExpr) ∧
          ∃ ea tyOut, Annot d (expandLets st.lets (HExpr.letE hh mm ty v b lm).toExpr) ea ∧
            ea.constsResolve (envAt st.taskLimit) = true ∧
            ea.allLevelParamsDefined lps = true ∧
            Infer (envAt st.taskLimit) .full d ea tyOut ∧
            DefEq (envAt st.taskLimit) d tyOut (expandLets st.lets expTy.toExpr) ∧
            NbECheckRetRel (expandLets st'.lets retTy.toExpr) tyOut) ∧
        (∀ st', r = .err st' → NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st'))
      hdLe hinv hlim he hfrE
      (fun st' hi' hs' => ⟨(fun _ _ h => nomatch h), fun st'' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi', hs'⟩⟩)
      (fun bOpen st6 vExp hi6 hs06 hboIn hfrBo hAnnV hboExp => by
        have hexpOk6 := hs06.exprOk hinv hi6 hexpOk
        have hexpEq6 := hs06.expandEq hinv hi6 hexpOk.2.1
        have hch := ih.checkUnann trustedPi baseDepth d bOpen expTy st6 hdLe hi6 (hs06.limEq.trans hlim)
          hboIn hfrBo hexpOk6 (by rw [hexpEq6]; exact hfrExp)
          (fun ht => by rw [hs06.limEq, hexpEq6]; exact htp ht)
        refine ⟨fun retTy st' h => ?_, fun st' h => let r := hch.2 st' h; ⟨r.1, hs06.trans r.2⟩⟩
        obtain ⟨hi', hs', hretOk, hfrRet, ea, tyOut, hAnnB, hcrEa, hlpEa, hinfEa, hdefEa, hrel⟩ := hch.1 retTy st' h
        rw [hs06.limEq] at hretOk hcrEa hinfEa hdefEa
        rw [hexpEq6] at hdefEa
        rw [hboExp] at hAnnB
        exact ⟨hi', hs06.trans hs', hretOk, hfrRet, ea, tyOut,
               by rw [HExpr.toExpr, expandLets_letE]; exact .letE' hAnnV hAnnB,
               hcrEa, hlpEa, hinfEa, hdefEa, hrel⟩)
  | lam hh mm lDom lBody lBm =>
    dsimp only
    have hwhnfBranch :
        let body : NbEExprRes :=
          match nbeWhnf fuel taskCtx d expTy st with
          | .err st1 => .err st1
          | .ok wExp st1 =>
            match wExp with
            | .forallE _ _ _ _ _ =>
              match nbeCheckUnannLamTele fuel taskCtx tLim lps false baseDepth d 0
                  (.lam hh mm lDom lBody lBm) wExp [] .never st1 with
              | .ok _ st2 => .ok wExp st2
              | .err st2 => .err st2
            | _ =>
              match nbeInferUnann fuel taskCtx tLim lps baseDepth d (.lam hh mm lDom lBody lBm) st1 with
              | .err st2 => .err st2
              | .ok bt st2 =>
                if hexprEqFO bt wExp then .ok bt st2
                else
                  match nbeDefEq fuel taskCtx d true bt wExp st2 with
                  | .ok true st3 => .ok bt st3
                  | .ok false st3 => .err st3
                  | .err st3 => .err st3
        (∀ retTy st', body = .ok retTy st' →
          NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
          NbEExprOk (envAt st.taskLimit) st'.lets retTy ∧
          NbEFrame d (expandLets st'.lets retTy.toExpr) ∧
          ∃ ea tyOut, Annot d (expandLets st.lets (HExpr.lam hh mm lDom lBody lBm).toExpr) ea ∧
            ea.constsResolve (envAt st.taskLimit) = true ∧
            ea.allLevelParamsDefined lps = true ∧
            Infer (envAt st.taskLimit) .full d ea tyOut ∧
            DefEq (envAt st.taskLimit) d tyOut (expandLets st.lets expTy.toExpr) ∧
            NbECheckRetRel (expandLets st'.lets retTy.toExpr) tyOut) ∧
        (∀ st', body = .err st' → NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st') := by
      dsimp only
      have hw := nbeWhnf_sound (fuel := fuel) htl htc hdLe hinv hlim hexpOk (nbEFrame_wscopedB hfrExp)
      cases hr1 : nbeWhnf fuel taskCtx d expTy st with
      | err st1 =>
        dsimp only; obtain ⟨hi1, hs1⟩ := hw.2 st1 hr1
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs1.toStateStep⟩⟩
      | ok wExp st1 =>
        dsimp only; obtain ⟨hi1, hs1, hwOk, _, hredW⟩ := hw.1 wExp st1 hr1
        have hfrW : NbEFrame d (expandLets st.lets wExp.toExpr) := (rules_red_fl htc'.envWF hredW hfrExp).1
        have hfb := nbeCheckUnann_inferFallback (baseDepth := baseDepth) htl htc ih hdLe hi1 (hs1.limEq.trans hlim)
          (hs1.limEq ▸ hs1.letsEq ▸ he) (hs1.letsEq ▸ hfrE)
          (hs1.limEq ▸ hs1.letsEq ▸ hwOk) (hs1.letsEq ▸ hfrW)
        have hfbLift :
            let fbBody : NbEExprRes :=
              match nbeInferUnann fuel taskCtx tLim lps baseDepth d (.lam hh mm lDom lBody lBm) st1 with
              | .err st2 => .err st2
              | .ok bt st2 =>
                if hexprEqFO bt wExp then .ok bt st2
                else
                  match nbeDefEq fuel taskCtx d true bt wExp st2 with
                  | .ok true st3 => .ok bt st3
                  | .ok false st3 => .err st3
                  | .err st3 => .err st3
            (∀ retTy st', fbBody = .ok retTy st' →
              NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
              NbEExprOk (envAt st.taskLimit) st'.lets retTy ∧
              NbEFrame d (expandLets st'.lets retTy.toExpr) ∧
              ∃ ea tyOut, Annot d (expandLets st.lets (HExpr.lam hh mm lDom lBody lBm).toExpr) ea ∧
                ea.constsResolve (envAt st.taskLimit) = true ∧
                ea.allLevelParamsDefined lps = true ∧
                Infer (envAt st.taskLimit) .full d ea tyOut ∧
                DefEq (envAt st.taskLimit) d tyOut (expandLets st.lets expTy.toExpr) ∧
                NbECheckRetRel (expandLets st'.lets retTy.toExpr) tyOut) ∧
            (∀ st', fbBody = .err st' → NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st') :=
          ⟨fun retTy st' h => by
            obtain ⟨hi', hs', hretOk, hfrRet, ea, tyOut, hAnn, hcrEa, hlpEa, hinfEa, hdefEa, hrel⟩ := hfb.1 retTy st' h
            rw [hs1.letsEq] at hAnn hdefEa
            rw [hs1.limEq] at hretOk hcrEa hinfEa hdefEa
            exact ⟨hi', hs1.toStateStep.trans hs', hretOk, hfrRet, ea, tyOut, hAnn, hcrEa, hlpEa, hinfEa,
              (DefEq.redL hredW hdefEa.symm).symm, hrel⟩,
           fun st' h => let r := hfb.2 st' h; ⟨r.1, hs1.toStateStep.trans r.2⟩⟩
        cases wExp with
        | forallE hw1 mw1 pDom pCod pBm =>
          dsimp only
          have hlt := ih.checkUnannLamTele false baseDepth d 0 (.lam hh mm lDom lBody lBm)
            (.forallE hw1 mw1 pDom pCod pBm) [] .never st1 (by omega) hi1 (hs1.limEq.trans hlim)
            he.1 (hs1.letsEq ▸ he.2.1) hwOk.1 (hs1.letsEq ▸ hwOk.2.1)
            (fun _ hm => nomatch hm) (fun _ => ⟨⟨hh, mm, lDom, lBody, lBm, rfl⟩, ⟨hw1, mw1, pDom, pCod, pBm, rfl⟩⟩)
            (by simp only [Nat.add_zero, List.map_nil, Expr.instantiateList_nil, hs1.letsEq]; exact hfrE)
            (by simp only [List.map_nil, Expr.instantiateList_nil, hs1.limEq, hs1.letsEq]; exact he.2.2.1)
            (by simp only [List.map_nil, Expr.instantiateList_nil, hs1.letsEq]; exact he.2.2.2)
            (by simp only [Nat.add_zero, List.map_nil, Expr.instantiateList_nil, hs1.letsEq]; exact hfrW)
            (by simp only [List.map_nil, Expr.instantiateList_nil, hs1.limEq, hs1.letsEq]; exact hwOk.2.2)
            (fun h => nomatch h)
          cases hr2 : nbeCheckUnannLamTele fuel taskCtx tLim lps false baseDepth d 0
              (.lam hh mm lDom lBody lBm) (.forallE hw1 mw1 pDom pCod pBm) [] .never st1 with
          | err st2 =>
            dsimp only; obtain ⟨hi2, hs2⟩ := hlt.2 st2 hr2
            exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi2, hs1.toStateStep.trans hs2⟩⟩
          | ok _ st2 =>
            dsimp only
            obtain ⟨hi2, hs2, ea, tyOut, hAnn, hcrEa, hlpEa, hinfEa, hdefEa, hpw0, _⟩ := hlt.1 _ st2 hr2
            simp only [Nat.add_zero, List.map_nil, Expr.instantiateList_nil, hs1.limEq, hs1.letsEq] at hAnn hcrEa hinfEa hdefEa hpw0
            have hwOk2 := hs2.exprOk hi1 hi2 (hs1.limEq ▸ hs1.letsEq ▸ hwOk)
            have hwExp2 : expandLets st2.lets (HExpr.forallE hw1 mw1 pDom pCod pBm).toExpr =
                expandLets st.lets (HExpr.forallE hw1 mw1 pDom pCod pBm).toExpr := by
              rw [hs2.expandEq hi1 hi2 (hs1.letsEq ▸ hwOk.2.1), hs1.letsEq]
            exact ⟨fun retTy st' h => by
              obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
              refine ⟨hi2, hs1.toStateStep.trans hs2,
                by rw [← hs1.limEq, ← hs2.limEq]; exact hwOk2, by rw [hwExp2]; exact hfrW,
                ea, tyOut, hAnn, hcrEa, hlpEa, hinfEa, (DefEq.redL hredW hdefEa.symm).symm,
                Or.inr ⟨pBm.pw, ?_, ?_⟩⟩
              · have hp := hpw0 trivial
                rw [HExpr.toExpr, expandLets_forallE] at hp; exact hp
              · rw [hwExp2, HExpr.toExpr, expandLets_forallE]; rfl,
              fun _ h => nomatch h⟩
        | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | app _ _ _ _
        | lam _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ => exact hfbLift
    cases expTy with
    | forallE he1 me1 pDom pCod pBm =>
      dsimp only
      have hlt := ih.checkUnannLamTele trustedPi baseDepth d 0 (.lam hh mm lDom lBody lBm)
        (.forallE he1 me1 pDom pCod pBm) [] .never st (by omega) hinv hlim
        he.1 he.2.1 hexpOk.1 hexpOk.2.1
        (fun _ hm => nomatch hm) (fun _ => ⟨⟨hh, mm, lDom, lBody, lBm, rfl⟩, ⟨he1, me1, pDom, pCod, pBm, rfl⟩⟩)
        (by simp only [Nat.add_zero, List.map_nil, Expr.instantiateList_nil]; exact hfrE)
        (by simp only [List.map_nil, Expr.instantiateList_nil]; exact he.2.2.1)
        (by simp only [List.map_nil, Expr.instantiateList_nil]; exact he.2.2.2)
        (by simp only [Nat.add_zero, List.map_nil, Expr.instantiateList_nil]; exact hfrExp)
        (by simp only [List.map_nil, Expr.instantiateList_nil]; exact hexpOk.2.2)
        (fun ht => by simp only [Nat.add_zero, List.map_nil, Expr.instantiateList_nil]; exact htp ht)
      cases hr1 : nbeCheckUnannLamTele fuel taskCtx tLim lps trustedPi baseDepth d 0
          (.lam hh mm lDom lBody lBm) (.forallE he1 me1 pDom pCod pBm) [] .never st with
      | err st1 =>
        dsimp only; obtain ⟨hi1, hs1⟩ := hlt.2 st1 hr1
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs1⟩⟩
      | ok _ st1 =>
        dsimp only
        obtain ⟨hi1, hs1, ea, tyOut, hAnn, hcrEa, hlpEa, hinfEa, hdefEa, hpw0, _⟩ := hlt.1 _ st1 hr1
        simp only [Nat.add_zero, List.map_nil, Expr.instantiateList_nil] at hAnn hcrEa hinfEa hdefEa hpw0
        have hexpOk1 := hs1.exprOk hinv hi1 hexpOk
        have hexpEq1 : expandLets st1.lets (HExpr.forallE he1 me1 pDom pCod pBm).toExpr =
            expandLets st.lets (HExpr.forallE he1 me1 pDom pCod pBm).toExpr :=
          hs1.expandEq hinv hi1 hexpOk.2.1
        exact ⟨fun retTy st' h => by
          obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
          refine ⟨hi1, hs1, hs1.limEq ▸ hexpOk1, by rw [hexpEq1]; exact hfrExp,
            ea, tyOut, hAnn, hcrEa, hlpEa, hinfEa, hdefEa, Or.inr ⟨pBm.pw, ?_, ?_⟩⟩
          · have hp := hpw0 trivial
            rw [HExpr.toExpr, expandLets_forallE] at hp; exact hp
          · rw [hexpEq1, HExpr.toExpr, expandLets_forallE]; rfl,
          fun _ h => nomatch h⟩
    | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | app _ _ _ _
    | lam _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ => exact hwhnfBranch
  | app hh mm f a =>
    dsimp only
    let eApp := HExpr.app hh mm f a
    by_cases hsim : nbeCanCrossCacheSimple d eApp = true
    · rw [ite_eq_left hsim]
      exact nbeCheckUnann_inferFallback htl htc ih hdLe hinv hlim he hfrE hexpOk hfrExp
    · rw [ite_eq_right hsim]
      have hdLt : d < 2 ^ 64 := by unfold nbeLetFVarBase at hdLe; omega
      cases hget : st.inferUnannC.get? eApp d st.taskEpoch with
      | some bt =>
        dsimp only
        obtain ⟨hbtW, hbtBel, _, _, hbtCr, ea, hAnn, hinfEa, _, _, hcrEa, hlpEa, _⟩ :=
          NbEWorkerInv.inferUnann_hit htl hinv hdLt hget
        have hbtOk : NbEExprOk (envAt st.taskLimit) st.lets bt := ⟨hbtW, hbtBel, hbtCr⟩
        have hfrEa : NbEFrame d ea := (annot_frame hAnn hfrE).1
        have hfrBt : NbEFrame d (expandLets st.lets bt.toExpr) := (rules_infer_fl htc'.envWF hinfEa hfrEa).1
        by_cases heq : hexprEqFO bt expTy = true
        · rw [ite_eq_left heq]
          have hto := hexprEqFO_toExpr heq
          exact ⟨fun retTy st' h => by
            obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
            exact ⟨hinv, .refl _, hbtOk, hfrBt, ea, expandLets st.lets bt.toExpr, hAnn, hcrEa, hlpEa,
              hinfEa, by rw [hto]; exact .refl, Or.inl rfl⟩,
            fun _ h => nomatch h⟩
        · rw [ite_eq_right heq]
          have hde := nbeDefEq_sound (fuel := fuel) (useCache := true) htl htc hdLe hinv hlim
            hbtOk hexpOk (nbEFrame_wscopedB hfrBt) (nbEFrame_wscopedB hfrExp)
          cases hr1 : nbeDefEq fuel taskCtx d true bt expTy st with
          | err st1 =>
            dsimp only; obtain ⟨hi1, hs1⟩ := hde.2 st1 hr1
            exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs1.toStateStep⟩⟩
          | ok b1 st1 =>
            obtain ⟨hi1, hs1, hdeq0⟩ := hde.1 b1 st1 hr1
            cases b1 with
            | false =>
              exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs1.toStateStep⟩⟩
            | true =>
              exact ⟨fun retTy st' h => by
                obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
                exact ⟨hi1, hs1.toStateStep, hs1.letsEq ▸ hbtOk, hs1.letsEq ▸ hfrBt,
                  ea, expandLets st.lets bt.toExpr, hAnn, hcrEa, hlpEa, hinfEa, hdeq0 rfl,
                  by rw [hs1.letsEq]; exact Or.inl rfl⟩,
                fun _ h => nomatch h⟩
      | none =>
        dsimp only
        have hspSpec : Expr.mkAppN (hCollectAppSpineAcc eApp []).fn.toExpr
            ((hCollectAppSpineAcc eApp []).args.map HExpr.toExpr) = eApp.toExpr := by
          have hs := hCollectAppSpineAcc_spec he.1 (acc := []) (fun _ hx => nomatch hx)
          rw [hs.2.2.1, hs.2.2.2, List.map_nil, List.append_nil]
          exact expr_mkAppN_getApp eApp.toExpr
        have hspIn := hCollectAppSpineAcc_unannInOk (acc := []) he (fun _ hm => nomatch hm)
        have hspExp : expandLets st.lets eApp.toExpr =
            Expr.mkAppN (expandLets st.lets (hCollectAppSpineAcc eApp []).fn.toExpr)
              ((hCollectAppSpineAcc eApp []).args.map (fun x => expandLets st.lets x.toExpr)) := by
          rw [← hspSpec, expandLets_mkAppN, List.map_map]; rfl
        have hfrSp := nbEFrame_mkAppN_inv (hspExp ▸ hfrE)
        have hinfFn := ih.inferUnann baseDepth d (hCollectAppSpineAcc eApp []).fn st hdLe hinv hlim hspIn.1 hfrSp.1
        cases hr1 : nbeInferUnann fuel taskCtx tLim lps baseDepth d (hCollectAppSpineAcc eApp []).fn st with
        | err st1 =>
          dsimp only; obtain ⟨hi1, hs1⟩ := hinfFn.2 st1 hr1
          exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs1⟩⟩
        | ok tf st1 =>
          dsimp only
          obtain ⟨hi1, hs1, htfOk, _, fnEA, hAnnFn, hcrFn, hlpFn, hinfFnEA, hsimFn⟩ := hinfFn.1 tf st1 hr1
          have hargs1 : ∀ a ∈ (hCollectAppSpineAcc eApp []).args,
              NbEUnannInOk (envAt st1.taskLimit) lps st1.lets a ∧ NbEFrame d (expandLets st1.lets a.toExpr) :=
            fun a ha => ⟨hs1.unannInOk hinv hi1 (hspIn.2 a ha),
              by rw [hs1.expandEq hinv hi1 (hspIn.2 a ha).2.1]
                 exact hfrSp.2 _ (List.mem_map_of_mem ha)⟩
          have hexpOk1 := hs1.exprOk hinv hi1 hexpOk
          have hexpEq1 := hs1.expandEq hinv hi1 hexpOk.2.1
          have hsp := ih.checkUnannAppSpine baseDepth d
            (expandLets st.lets (hCollectAppSpineAcc eApp []).fn.toExpr) fnEA tf []
            (hCollectAppSpineAcc eApp []).args expTy st1 hdLe hi1 (hs1.limEq.trans hlim)
            (hs1.limEq ▸ htfOk) (fun _ hm => nomatch hm) hargs1 hexpOk1 (by rw [hexpEq1]; exact hfrExp)
            hfrSp.1 hAnnFn (hs1.limEq ▸ hcrFn) hlpFn
            (by simp only [List.map_nil, Expr.instantiateList_nil, hs1.limEq]
                exact ⟨expandLets st1.lets tf.toExpr, hinfFnEA, .refl, fun _ => rfl⟩)
          cases hr2 : nbeCheckUnannAppSpine fuel taskCtx tLim lps baseDepth d tf []
              (hCollectAppSpineAcc eApp []).args expTy st1 with
          | err st2 =>
            dsimp only; obtain ⟨hi2, hs2⟩ := hsp.2 st2 hr2
            exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi2, hs1.trans hs2⟩⟩
          | ok bt st2 =>
            dsimp only
            obtain ⟨hi2, hs2, hbtOk, hfrBt, argsEA, hrelArgs, hinfApp, hdefApp⟩ := hsp.1 bt st2 hr2
            have hs02 := hs1.trans hs2
            rw [hs1.limEq] at hbtOk hinfApp hdefApp
            rw [hexpEq1] at hdefApp
            have hAnnArgs : ListRel (Annot d)
                ((hCollectAppSpineAcc eApp []).args.map (fun x => expandLets st.lets x.toExpr)) argsEA := by
              have hgo : ∀ {as : List (HExpr .anon)} {eas : List (Expr .anon)},
                  (∀ a ∈ as, a.toExpr.letsBelow st.lets.count.toNat) →
                  ListRel (fun a ea => Annot d (expandLets st1.lets a.toExpr) ea ∧
                    ea.constsResolve (envAt st1.taskLimit) = true ∧ ea.allLevelParamsDefined lps = true ∧
                    (exprHasBLP a.toExpr = false ∧ (exprMetaFO a.toExpr).hasLet = false →
                      ea = expandLets st1.lets a.toExpr)) as eas →
                  ListRel (Annot d) (as.map (fun x => expandLets st.lets x.toExpr)) eas := by
                intro as eas hbel hr
                induction hr with
                | nil => exact .nil
                | cons h1 _ ihR =>
                  exact .cons (by dsimp only; rw [← hs1.expandEq hinv hi1 (hbel _ (List.mem_cons_self ..))]; exact h1.1)
                    (ihR (fun x hx => hbel x (List.mem_cons_of_mem _ hx)))
              exact hgo (fun a ha => (hspIn.2 a ha).2.1) hrelArgs
            have hcrArgs : ∀ ea ∈ argsEA, ea.constsResolve (envAt st.taskLimit) = true := by
              have hgo : ∀ {as : List (HExpr .anon)} {eas : List (Expr .anon)},
                  ListRel (fun a ea => Annot d (expandLets st1.lets a.toExpr) ea ∧
                    ea.constsResolve (envAt st1.taskLimit) = true ∧ ea.allLevelParamsDefined lps = true ∧
                    (exprHasBLP a.toExpr = false ∧ (exprMetaFO a.toExpr).hasLet = false →
                      ea = expandLets st1.lets a.toExpr)) as eas →
                  ∀ ea ∈ eas, ea.constsResolve (envAt st.taskLimit) = true := by
                intro as eas hr; induction hr with
                | nil => intro _ hm; exact nomatch hm
                | cons h1 _ ihR =>
                  intro x hx; rcases List.mem_cons.mp hx with rfl | hm
                  · exact hs1.limEq ▸ h1.2.1
                  · exact ihR x hm
              exact hgo hrelArgs
            have hlpArgs : ∀ ea ∈ argsEA, ea.allLevelParamsDefined lps = true := by
              have hgo : ∀ {as : List (HExpr .anon)} {eas : List (Expr .anon)},
                  ListRel (fun a ea => Annot d (expandLets st1.lets a.toExpr) ea ∧
                    ea.constsResolve (envAt st1.taskLimit) = true ∧ ea.allLevelParamsDefined lps = true ∧
                    (exprHasBLP a.toExpr = false ∧ (exprMetaFO a.toExpr).hasLet = false →
                      ea = expandLets st1.lets a.toExpr)) as eas →
                  ∀ ea ∈ eas, ea.allLevelParamsDefined lps = true := by
                intro as eas hr; induction hr with
                | nil => intro _ hm; exact nomatch hm
                | cons h1 _ ihR =>
                  intro x hx; rcases List.mem_cons.mp hx with rfl | hm
                  · exact h1.2.2.1
                  · exact ihR x hm
              exact hgo hrelArgs
            let eaFull := Expr.mkAppN fnEA argsEA
            have hAnnFull : Annot d (expandLets st.lets eApp.toExpr) eaFull := by
              rw [hspExp]; exact annot_mkAppN hAnnArgs hAnnFn
            have hcrFull : eaFull.constsResolve (envAt st.taskLimit) = true :=
              constsResolve_mkAppN argsEA fnEA hcrFn hcrArgs
            have hlpFull : eaFull.allLevelParamsDefined lps = true :=
              allLevelParamsDefined_mkAppN hlpFn hlpArgs
            have hfrFull : NbEFrame d eaFull := (annot_frame hAnnFull hfrE).1
            have hsimFull : exprHasBLP eApp.toExpr = false ∧ (exprMetaFO eApp.toExpr).hasLet = false →
                eaFull = expandLets st.lets eApp.toExpr := by
              rintro ⟨hblp, hlet⟩
              rw [← hspSpec] at hblp hlet
              obtain ⟨hbf, hba⟩ := exprHasBLP_mkAppN_inv hblp
              obtain ⟨hlf, hla⟩ := hasLet_mkAppN_inv hlet
              have hfnEq := hsimFn ⟨hbf, hlf⟩
              have hargsEq : argsEA = (hCollectAppSpineAcc eApp []).args.map (fun x => expandLets st.lets x.toExpr) := by
                have hgo : ∀ {as : List (HExpr .anon)} {eas : List (Expr .anon)},
                    (∀ a ∈ as, a.toExpr.letsBelow st.lets.count.toNat) →
                    (∀ a ∈ as, exprHasBLP a.toExpr = false ∧ (exprMetaFO a.toExpr).hasLet = false) →
                    ListRel (fun a ea => Annot d (expandLets st1.lets a.toExpr) ea ∧
                      ea.constsResolve (envAt st1.taskLimit) = true ∧ ea.allLevelParamsDefined lps = true ∧
                      (exprHasBLP a.toExpr = false ∧ (exprMetaFO a.toExpr).hasLet = false →
                        ea = expandLets st1.lets a.toExpr)) as eas →
                    eas = as.map (fun x => expandLets st.lets x.toExpr) := by
                  intro as eas hbel hs' hr; induction hr with
                  | nil => rfl
                  | cons h1 _ ihR =>
                    simp only [List.map_cons]
                    congr 1
                    · rw [h1.2.2.2 (hs' _ (List.mem_cons_self ..)),
                          hs1.expandEq hinv hi1 (hbel _ (List.mem_cons_self ..))]
                    · exact ihR (fun x hx => hbel x (List.mem_cons_of_mem _ hx))
                                (fun x hx => hs' x (List.mem_cons_of_mem _ hx))
                exact hgo (fun a ha => (hspIn.2 a ha).2.1)
                  (fun a ha => ⟨hba _ (List.mem_map_of_mem ha), hla _ (List.mem_map_of_mem ha)⟩) hrelArgs
              rw [hspExp]; simp only [eaFull, hfnEq, hargsEq]
            have heExp2 := hs02.expandEq hinv hi2 he.2.1
            have hset := NbEWorkerInv.setInferUnann hi2 (e := eApp) (ty := bt) (depth := d) hdLt
              ⟨he.1, hbtOk.1, he.2.1.mono hs02.letsExt.countLe, hbtOk.2.1,
               by rw [heExp2]; exact fvarBoundDeep_le_of_wscoped hfrE.1,
               fvarBoundDeep_le_of_wscoped hfrBt.1, nbEFrame_wscopedB hfrBt,
               hs02.limEq ▸ hbtOk.2.2, eaFull,
               by rw [heExp2]; exact hAnnFull, hs02.limEq ▸ hinfApp,
               fvarBoundDeep_le_of_wscoped hfrFull.1, nbEFrame_wscopedB hfrFull,
               hs02.limEq ▸ hcrFull, hlpFull, fun hs' => by rw [heExp2]; exact hsimFull hs'⟩
            exact ⟨fun retTy st' h => by
              obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
              exact ⟨hset.1, hs02.trans hset.2, hbtOk, hfrBt, eaFull, expandLets st2.lets bt.toExpr,
                hAnnFull, hcrFull, hlpFull, hinfApp, hdefApp, Or.inl rfl⟩,
              fun _ h => nomatch h⟩
  | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _
  | forallE _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
    exact nbeCheckUnann_inferFallback htl htc ih hdLe hinv hlim he hfrE hexpOk hfrExp

/-! ### 2. `nbeCheckUnannLamTele` -/

private theorem nbeCheckUnannLamTele_succ (ctx : FinalHEnv .anon) (tLim : Nat) (lps : List LevelParam)
    (trustedPi : Bool) (baseDepth startDepth k : Nat)
    (lamE piE : HExpr .anon) (fvsRev : List (HExpr .anon)) (lastPw : PropWhen) (st : NbEWorkerState) :
    nbeCheckUnannLamTele (fuel + 1) ctx tLim lps trustedPi baseDepth startDepth k lamE piE fvsRev lastPw st =
    let curDepth := startDepth + k
    match lamE, piE with
    | .lam _ _ lDom lBody _, .forallE _ _ pDom pCod pBm =>
      if Nat.blt curDepth nbeLetFVarBase &&
          (trustedPi || ((Nat.beq k 0 || pwEqFO pBm.pw lastPw) && pwParamsDefinedFO lps pBm.pw)) then
        if hexprEqFO lDom pDom then
          let ⟨dom', st0⟩ := st.instListClosedS pDom fvsRev 0
          if trustedPi then
            let ⟨fv, st1⟩ := st0.internFVarS curDepth dom'
            nbeCheckUnannLamTele fuel ctx tLim lps true baseDepth startDepth (k + 1)
              lBody pCod (fv :: fvsRev) pBm.pw st1
          else
            match nbeInferPreAnn fuel ctx tLim false curDepth dom' st0 with
            | .err st1 => .err st1
            | .ok sty st1 =>
              let (uOpt, st2) := nbeEnsureSort fuel ctx curDepth sty st1
              match uOpt with
              | none => .err st2
              | some _ =>
                let ⟨fv, st3⟩ := st2.internFVarS curDepth dom'
                nbeCheckUnannLamTele fuel ctx tLim lps false baseDepth startDepth (k + 1)
                  lBody pCod (fv :: fvsRev) pBm.pw st3
        else
          let ⟨lDomOpen, st0⟩ := st.instListClosedS lDom fvsRev 0
          let ⟨pDomOpen, st0a⟩ := st0.instListClosedS pDom fvsRev 0
          let newBase := if Nat.beq baseDepth startDepth then curDepth else baseDepth
          match nbeAnnotInferUnann fuel ctx tLim lps newBase curDepth lDomOpen st0a with
          | .err st1 => .err st1
          | .ok lDom' sty st1 =>
            let (uOpt, st2) := nbeEnsureSort fuel ctx curDepth sty st1
            match uOpt with
            | none => .err st2
            | some _ =>
              if hexprEqFO lDom' pDomOpen then
                let ⟨fv, st3⟩ := st2.internFVarS curDepth pDomOpen
                nbeCheckUnannLamTele fuel ctx tLim lps trustedPi baseDepth startDepth (k + 1)
                  lBody pCod (fv :: fvsRev) pBm.pw st3
              else
                let ⟨lamOpen, st3⟩ := st2.instListClosedS lamE fvsRev 0
                let ⟨piOpen, st4⟩ := st3.instListClosedS piE fvsRev 0
                match nbeInferUnann fuel ctx tLim lps newBase curDepth lamOpen st4 with
                | .err st5 => .err st5
                | .ok bt st5 =>
                  let okEq : NbEBoolRes :=
                    if hexprEqFO bt piOpen then .ok true st5
                    else nbeDefEq fuel ctx curDepth true bt piOpen st5
                  match okEq with
                  | .err st6 => .err st6
                  | .ok false st6 => .err st6
                  | .ok true st6 =>
                    if Nat.beq k 0 then
                      match hExprAsForall? bt with
                      | some bp => if pwEqFO bp.bmeta.pw pBm.pw then .ok bt st6 else .err st6
                      | none => .err st6
                    else
                      let (pwOk, st7) := nbeVerifyLeafPw fuel ctx curDepth trustedPi bt piOpen lastPw st6
                      if pwOk then .ok piOpen st7 else .err st7
      else .err st
    | _, _ =>
      let ⟨lamOpen, st0⟩ := st.instListClosedS lamE fvsRev 0
      let ⟨piOpen, st1⟩ := st0.instListClosedS piE fvsRev 0
      let newBase := if Nat.beq baseDepth startDepth then curDepth else baseDepth
      match nbeCheckUnann fuel ctx tLim lps trustedPi newBase curDepth lamOpen piOpen st1 with
      | .err st2 => .err st2
      | .ok bt st2 =>
        if Nat.beq k 0 then .ok bt st2
        else
          let (pwOk, st3) := nbeVerifyLeafPw fuel ctx curDepth trustedPi bt piOpen lastPw st2
          if pwOk then .ok piOpen st3 else .err st3 := rfl

theorem step_nbeCheckUnannLamTele
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (ih : NbEUnannSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ trustedPi baseDepth startDepth k lamE piE fvsRev lastPw st, startDepth + k ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st → st.taskLimit = UInt32.ofNat tLim →
      lamE.Wf → lamE.toExpr.letsBelow st.lets.count.toNat →
      piE.Wf → piE.toExpr.letsBelow st.lets.count.toNat →
      (∀ s ∈ fvsRev, NbEExprOk (envAt st.taskLimit) st.lets s ∧
        NbEFrame (startDepth + k) (expandLets st.lets s.toExpr) ∧ s.toExpr.bvarBound = 0) →
      (k = 0 → (∃ h m t b bm, lamE = .lam h m t b bm) ∧ (∃ h m t b bm, piE = .forallE h m t b bm)) →
      let fvsExp := fvsRev.map (fun s => expandLets st.lets s.toExpr)
      let lamOpenE := (expandLets st.lets lamE.toExpr).instantiateList fvsExp 0
      let piOpenE  := (expandLets st.lets piE.toExpr).instantiateList fvsExp 0
      NbEFrame (startDepth + k) lamOpenE →
      NbEFVarTypesRes (envAt st.taskLimit) lamOpenE →
      lamOpenE.allLevelParamsDefined lps = true →
      NbEFrame (startDepth + k) piOpenE →
      piOpenE.constsResolve (envAt st.taskLimit) = true →
      (trustedPi = true →
        NbETrustedPi (envAt st.taskLimit) (startDepth + k) k piOpenE lastPw ∧
        piOpenE.allLevelParamsDefined lps = true) →
      (∀ retTy st', nbeCheckUnannLamTele (fuel + 1) taskCtx tLim lps trustedPi baseDepth startDepth k
          lamE piE fvsRev lastPw st = .ok retTy st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
        ∃ ea tyOut, Annot (startDepth + k) lamOpenE ea ∧
          ea.constsResolve (envAt st.taskLimit) = true ∧
          ea.allLevelParamsDefined lps = true ∧
          Infer (envAt st.taskLimit) .full (startDepth + k) ea tyOut ∧
          DefEq (envAt st.taskLimit) (startDepth + k) tyOut piOpenE ∧
          (k = 0 → exprForallPw tyOut = exprForallPw piOpenE) ∧
          (k ≠ 0 → NbEPwCert (envAt st.taskLimit) (startDepth + k) tyOut lastPw)) ∧
      (∀ st', nbeCheckUnannLamTele (fuel + 1) taskCtx tLim lps trustedPi baseDepth startDepth k
          lamE piE fvsRev lastPw st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st') := by
  intro trustedPi baseDepth startDepth k lamE piE fvsRev lastPw st hdLe hinv hlim
    hlamW hlamBel hpiW hpiBel hfvs hk0 fvsExp lamOpenE piOpenE hfrLam hfvrLam hlpLam hfrPi hcrPi htp
  have htc' := htc st hlim
  have hfvsC0 : ∀ s ∈ fvsRev, s.Wf ∧ s.toExpr.bvarBound = 0 :=
    fun s hs => ⟨(hfvs s hs).1.1, (hfvs s hs).2.2⟩
  have hleafBranch :
      (k ≠ 0) →
      let curDepth := startDepth + k
      let ⟨lamOpen, st0⟩ := st.instListClosedS lamE fvsRev 0
      let ⟨piOpen, st1⟩ := st0.instListClosedS piE fvsRev 0
      let newBase := if Nat.beq baseDepth startDepth then curDepth else baseDepth
      let body : NbEExprRes :=
        match nbeCheckUnann fuel taskCtx tLim lps trustedPi newBase curDepth lamOpen piOpen st1 with
        | .err st2 => .err st2
        | .ok bt st2 =>
          if Nat.beq k 0 then .ok bt st2
          else
            let (pwOk, st3) := nbeVerifyLeafPw fuel taskCtx curDepth trustedPi bt piOpen lastPw st2
            if pwOk then .ok piOpen st3 else .err st3
      (∀ retTy st', body = .ok retTy st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
        ∃ ea tyOut, Annot (startDepth + k) lamOpenE ea ∧
          ea.constsResolve (envAt st.taskLimit) = true ∧
          ea.allLevelParamsDefined lps = true ∧
          Infer (envAt st.taskLimit) .full (startDepth + k) ea tyOut ∧
          DefEq (envAt st.taskLimit) (startDepth + k) tyOut piOpenE ∧
          (k = 0 → exprForallPw tyOut = exprForallPw piOpenE) ∧
          (k ≠ 0 → NbEPwCert (envAt st.taskLimit) (startDepth + k) tyOut lastPw)) ∧
      (∀ st', body = .err st' → NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st') := by
    intro hkne
    dsimp only
    have hilL := NbEWorkerState.instListClosedS_spec hinv (d := 0) hlamW hfvsC0
    cases hr0 : st.instListClosedS lamE fvsRev 0 with
    | mk lamOpen st0 =>
      rw [hr0] at hilL; dsimp only at hilL ⊢
      obtain ⟨hloW, hloTo, hi0, hs0⟩ := hilL
      have hilP := NbEWorkerState.instListClosedS_spec hi0 (d := 0) hpiW hfvsC0
      cases hr1 : st0.instListClosedS piE fvsRev 0 with
      | mk piOpen st1 =>
        rw [hr1] at hilP; dsimp only at hilP ⊢
        obtain ⟨hpoW, hpoTo, hi1, hs1⟩ := hilP
        have hs01 := hs0.trans hs1
        have hloBel : lamOpen.toExpr.letsBelow st1.lets.count.toNat := by
          rw [hloTo]
          exact instantiateList_letsBelow
            (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).1.2.1.mono hs01.letsExt.countLe)
            (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).2.2)
            0 (hlamBel.mono hs01.letsExt.countLe)
        have hpoBel : piOpen.toExpr.letsBelow st1.lets.count.toNat := by
          rw [hpoTo]
          exact instantiateList_letsBelow
            (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).1.2.1.mono hs01.letsExt.countLe)
            (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).2.2)
            0 (hpiBel.mono hs01.letsExt.countLe)
        have hloExp : expandLets st1.lets lamOpen.toExpr = lamOpenE := by
          rw [hloTo, expandLets_instList_closed_u hi1.letsInv
                (fun s hs => ⟨(hfvs s hs).1.2.1.mono hs01.letsExt.countLe, (hfvs s hs).2.2⟩),
              hs01.expandEq hinv hi1 hlamBel]
          congr 1; apply List.map_congr_left
          intro s hs; exact hs01.expandEq hinv hi1 (hfvs s hs).1.2.1
        have hpoExp : expandLets st1.lets piOpen.toExpr = piOpenE := by
          rw [hpoTo, expandLets_instList_closed_u hi1.letsInv
                (fun s hs => ⟨(hfvs s hs).1.2.1.mono hs01.letsExt.countLe, (hfvs s hs).2.2⟩),
              hs01.expandEq hinv hi1 hpiBel]
          congr 1; apply List.map_congr_left
          intro s hs; exact hs01.expandEq hinv hi1 (hfvs s hs).1.2.1
        have hloIn : NbEUnannInOk (envAt st1.taskLimit) lps st1.lets lamOpen :=
          ⟨hloW, hloBel, by rw [hs01.limEq, hloExp]; exact hfvrLam, by rw [hloExp]; exact hlpLam⟩
        have hpoOk : NbEExprOk (envAt st1.taskLimit) st1.lets piOpen :=
          ⟨hpoW, hpoBel, by rw [hs01.limEq, hpoExp]; exact hcrPi⟩
        have htp1 : trustedPi = true →
            NbETrustedPi (envAt st1.taskLimit) (startDepth + k) 0 (expandLets st1.lets piOpen.toExpr) .never ∧
            (expandLets st1.lets piOpen.toExpr).allLevelParamsDefined lps = true := fun ht => by
          obtain ⟨⟨s, u, hi, hr, _⟩, hlpP⟩ := htp ht
          rw [hs01.limEq, hpoExp]
          exact ⟨⟨s, u, hi, hr, fun h => absurd rfl h⟩, hlpP⟩
        have hch := ih.checkUnann trustedPi (if Nat.beq baseDepth startDepth then startDepth + k else baseDepth)
          (startDepth + k) lamOpen piOpen st1 hdLe hi1 (hs01.limEq.trans hlim)
          hloIn (by rw [hloExp]; exact hfrLam) hpoOk (by rw [hpoExp]; exact hfrPi) htp1
        cases hr2 : nbeCheckUnann fuel taskCtx tLim lps trustedPi
            (if Nat.beq baseDepth startDepth then startDepth + k else baseDepth)
            (startDepth + k) lamOpen piOpen st1 with
        | err st2 =>
          dsimp only; obtain ⟨hi2, hs2⟩ := hch.2 st2 hr2
          exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi2, hs01.trans hs2⟩⟩
        | ok bt st2 =>
          dsimp only
          obtain ⟨hi2, hs2, hbtOk, hfrBt, ea, tyOut, hAnn, hcrEa, hlpEa, hinfEa, hdefEa, hrel⟩ := hch.1 bt st2 hr2
          have hs02 := hs01.trans hs2
          rw [hs01.limEq] at hbtOk hcrEa hinfEa hdefEa
          rw [hloExp] at hAnn; rw [hpoExp] at hdefEa
          have hk0F : Nat.beq k 0 = false := by
            cases hb : Nat.beq k 0 with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true hb) hkne
          rw [ite_eq_right (by rw [hk0F]; decide)]
          have hpoOk2 := hs2.exprOk hi1 hi2 hpoOk
          have hpoExp2 : expandLets st2.lets piOpen.toExpr = piOpenE := by
            rw [hs2.expandEq hi1 hi2 hpoBel, hpoExp]
          have hvl := nbeVerifyLeafPw_sound (fuel := fuel) (k := k) htl htc hdLe hkne hi2
            (hs02.limEq.trans hlim) (hs02.limEq ▸ hbtOk) (nbEFrame_wscopedB hfrBt) hrel
            (fun ht => by rw [hs02.limEq, hpoExp2]; exact (htp ht).1)
          cases hr3 : nbeVerifyLeafPw fuel taskCtx (startDepth + k) trustedPi bt piOpen lastPw st2 with
          | mk pwOk st3 =>
            rw [hr3] at hvl; dsimp only at hvl ⊢
            have hs03 := hs02.trans hvl.2.1.toStateStep
            cases pwOk with
            | false =>
              exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hvl.1, hs03⟩⟩
            | true =>
              exact ⟨fun retTy st' h => by
                obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
                exact ⟨hvl.1, hs03, ea, tyOut, hAnn, hcrEa, hlpEa, hinfEa, hdefEa,
                  fun h0 => absurd h0 hkne, fun _ => hs02.limEq ▸ hvl.2.2 rfl⟩,
                fun _ h => nomatch h⟩
  rw [nbeCheckUnannLamTele_succ]; dsimp only
  cases lamE with
  | lam hl ml lDom lBody lBm =>
    cases piE with
    | forallE hp mp pDom pCod pBm =>
      dsimp only
      let curDepth := startDepth + k
      by_cases hguard : (Nat.blt curDepth nbeLetFVarBase &&
          (trustedPi || ((Nat.beq k 0 || pwEqFO pBm.pw lastPw) && pwParamsDefinedFO lps pBm.pw))) = true
      · rw [ite_eq_left hguard]
        simp only [Bool.and_eq_true] at hguard
        have hcurLt : curDepth < nbeLetFVarBase := nat_lt_of_blt_u hguard.1
        obtain ⟨hlDomW, hlBodyW⟩ := hlamW.inv_lam
        obtain ⟨hpDomW, hpCodW⟩ := hpiW.inv_forallE
        simp only [HExpr.toExpr, Expr.letsBelow] at hlamBel hpiBel
        have hlamSplit : lamOpenE = .lam
            ((expandLets st.lets lDom.toExpr).instantiateList fvsExp 0)
            ((expandLets st.lets lBody.toExpr).instantiateList fvsExp 1) lBm := by
          simp only [lamOpenE, HExpr.toExpr, expandLets_lam]
          rw [Expr.instantiateList.eq_def]
        have hpiSplit : piOpenE = .forallE
            ((expandLets st.lets pDom.toExpr).instantiateList fvsExp 0)
            ((expandLets st.lets pCod.toExpr).instantiateList fvsExp 1) pBm := by
          simp only [piOpenE, HExpr.toExpr, expandLets_forallE]
          rw [Expr.instantiateList.eq_def]
        let lDomE := (expandLets st.lets lDom.toExpr).instantiateList fvsExp 0
        let lBodyE := (expandLets st.lets lBody.toExpr).instantiateList fvsExp 1
        let pDomE := (expandLets st.lets pDom.toExpr).instantiateList fvsExp 0
        let pCodE := (expandLets st.lets pCod.toExpr).instantiateList fvsExp 1
        rw [hlamSplit] at hfrLam hfvrLam hlpLam
        rw [hpiSplit] at hfrPi hcrPi
        simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at hlpLam
        simp only [Expr.constsResolve, Bool.and_eq_true] at hcrPi
        obtain ⟨hwL, hlbL, hlL⟩ := hfrLam
        simp only [Expr.WScoped] at hwL
        simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlbL
        obtain ⟨hwP, hlbP, hlP⟩ := hfrPi
        simp only [Expr.WScoped] at hwP
        simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlbP
        have hfrLDom : NbEFrame curDepth lDomE :=
          ⟨hwL.1, hlbL.1, fun l h => hlL l (by simp only [Expr.fvarLeaves, List.mem_append]; exact Or.inl h)⟩
        have hfrPDom : NbEFrame curDepth pDomE :=
          ⟨hwP.1, hlbP.1, fun l h => hlP l (by simp only [Expr.fvarLeaves, List.mem_append]; exact Or.inl h)⟩
        have hfvrLDom : NbEFVarTypesRes (envAt st.taskLimit) lDomE :=
          fun l h => hfvrLam l (by simp only [Expr.fvarLeaves, List.mem_append]; exact Or.inl h)
        -- Shared peel continuation once we have annotated domain `pDomE` + typing `pDomE : Sort u`
        have hpeelCont :
            ∀ (domH : HExpr .anon) (st2 : NbEWorkerState) (u1 : Level) (sty1 : Expr .anon),
              NbEWorkerInv ctxF envAt lps st2 → NbEStateStep st st2 →
              domH.Wf → domH.toExpr.letsBelow st2.lets.count.toNat →
              expandLets st2.lets domH.toExpr = pDomE →
              Annot curDepth lDomE pDomE →
              pDomE.allLevelParamsDefined lps = true →
              Infer (envAt st.taskLimit) .full curDepth pDomE sty1 →
              Red (envAt st.taskLimit) curDepth sty1 (.sort u1) →
              (let ⟨fv, st3⟩ := st2.internFVarS curDepth domH
               let body := nbeCheckUnannLamTele fuel taskCtx tLim lps trustedPi baseDepth startDepth (k + 1)
                 lBody pCod (fv :: fvsRev) pBm.pw st3
               (∀ retTy st', body = .ok retTy st' →
                 NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
                 ∃ ea tyOut, Annot curDepth lamOpenE ea ∧
                   ea.constsResolve (envAt st.taskLimit) = true ∧
                   ea.allLevelParamsDefined lps = true ∧
                   Infer (envAt st.taskLimit) .full curDepth ea tyOut ∧
                   DefEq (envAt st.taskLimit) curDepth tyOut piOpenE ∧
                   (k = 0 → exprForallPw tyOut = exprForallPw piOpenE) ∧
                   (k ≠ 0 → NbEPwCert (envAt st.taskLimit) curDepth tyOut lastPw)) ∧
               (∀ st', body = .err st' → NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st')) := by
          intro domH st2 u1 sty1 hi2 hs02 hdomW hdomBel hdomExp hAnnDom hlpDom hinfDom hredDom
          dsimp only
          have hifv := NbEWorkerState.internFVarS_spec hi2 curDepth hdomW
          cases hr3 : st2.internFVarS curDepth domH with
          | mk fv st3 =>
            rw [hr3] at hifv; dsimp only at hifv ⊢
            obtain ⟨hfvW, hfvTo, hi3, hs3⟩ := hifv
            have hs03 := hs02.trans hs3
            have hnoneCur : st3.lets.getVal? curDepth = none := by
              unfold NbELetStore.getVal?
              rw [ite_eq_left (show Nat.blt curDepth nbeLetFVarBase = true from Nat.ble_eq_true_of_le hcurLt)]
            have hfvExp : expandLets st3.lets fv.toExpr = .fvar curDepth pDomE := by
              rw [hfvTo, expandLets_fvar_of_getVal_none st3.lets hnoneCur,
                  hs3.expandEq hi2 hi3 hdomBel, hdomExp]
            have hfvBel : fv.toExpr.letsBelow st3.lets.count.toNat := by
              rw [hfvTo]; exact ⟨fun hge => by omega, hdomBel.mono hs3.letsExt.countLe⟩
            have hfvFr : NbEFrame (curDepth + 1) (.fvar curDepth pDomE) :=
              ⟨by simp only [Expr.WScoped]; exact ⟨Nat.lt_succ_self curDepth, hfrPDom.1⟩, rfl,
               fun l h => by
                 simp only [Expr.fvarLeaves, List.mem_cons] at h
                 rcases h with rfl | hm; exact hfrPDom.2.1; exact hfrPDom.2.2 l hm⟩
            have hfvB0 : fv.toExpr.bvarBound = 0 := by rw [hfvTo]; rfl
            have hfvs' : ∀ s ∈ fv :: fvsRev, NbEExprOk (envAt st3.taskLimit) st3.lets s ∧
                NbEFrame (startDepth + (k + 1)) (expandLets st3.lets s.toExpr) ∧ s.toExpr.bvarBound = 0 := by
              intro s hs; rcases List.mem_cons.mp hs with rfl | hm
              · refine ⟨⟨hfvW, hfvBel, by rw [hs03.limEq, hfvExp]; exact hcrPi.1⟩,
                        by rw [hfvExp, ← Nat.add_assoc]; exact hfvFr, hfvB0⟩
              · have hs0 := hfvs s hm
                exact ⟨hs03.exprOk hinv hi3 hs0.1,
                       by rw [hs03.expandEq hinv hi3 hs0.1.2.1, ← Nat.add_assoc]
                          exact nbEFrame_mono (Nat.le_succ _) hs0.2.1, hs0.2.2⟩
            have hfvsExpEq : (fv :: fvsRev).map (fun s => expandLets st3.lets s.toExpr) =
                .fvar curDepth pDomE :: fvsExp := by
              simp only [List.map_cons, hfvExp]
              congr 1; apply List.map_congr_left
              intro s hs; exact hs03.expandEq hinv hi3 (hfvs s hs).1.2.1
            have hlBodyOpen : (expandLets st3.lets lBody.toExpr).instantiateList
                ((fv :: fvsRev).map (fun s => expandLets st3.lets s.toExpr)) 0 =
                lBodyE.instantiate1 (.fvar curDepth pDomE) 0 := by
              rw [hfvsExpEq, hs03.expandEq hinv hi3 hlamBel.2, Expr.instantiateList_cons]
            have hpCodOpen : (expandLets st3.lets pCod.toExpr).instantiateList
                ((fv :: fvsRev).map (fun s => expandLets st3.lets s.toExpr)) 0 =
                pCodE.instantiate1 (.fvar curDepth pDomE) 0 := by
              rw [hfvsExpEq, hs03.expandEq hinv hi3 hpiBel.2, Expr.instantiateList_cons]
            have hfrLBo : NbEFrame (curDepth + 1) (lBodyE.instantiate1 (.fvar curDepth pDomE) 0) :=
              ⟨Expr.WScoped.instantiate1_gen hfvFr.1 0
                 (Expr.WScoped.of_wscopedB (wscopedB_mono (Nat.le_succ _) (Expr.WScoped.to_wscopedB hwL.2))),
               lbb_inst1_u rfl hlbL.2, fun l h => by
                 rcases Expr.fvarLeaves_instantiate1 _ 0 h with h1 | h2
                 · exact hlL l (by simp only [Expr.fvarLeaves, List.mem_append]; exact Or.inr h1)
                 · exact hfvFr.2.2 l h2⟩
            have hfrPCo : NbEFrame (curDepth + 1) (pCodE.instantiate1 (.fvar curDepth pDomE) 0) :=
              ⟨Expr.WScoped.instantiate1_gen hfvFr.1 0
                 (Expr.WScoped.of_wscopedB (wscopedB_mono (Nat.le_succ _) (Expr.WScoped.to_wscopedB hwP.2))),
               lbb_inst1_u rfl hlbP.2, fun l h => by
                 rcases Expr.fvarLeaves_instantiate1 _ 0 h with h1 | h2
                 · exact hlP l (by simp only [Expr.fvarLeaves, List.mem_append]; exact Or.inr h1)
                 · exact hfvFr.2.2 l h2⟩
            have hfvrFv : NbEFVarTypesRes (envAt st.taskLimit) (.fvar curDepth pDomE) := by
              intro l h; simp only [Expr.fvarLeaves, List.mem_cons] at h
              rcases h with rfl | hm; exact hcrPi.1; exact nbEFVarTypesRes_of_constsResolve hcrPi.1 l hm
            have hfvrLBo : NbEFVarTypesRes (envAt st.taskLimit) (lBodyE.instantiate1 (.fvar curDepth pDomE) 0) :=
              nbEFVarTypesRes_instantiate1 (fun l h => hfvrLam l (by simp only [Expr.fvarLeaves, List.mem_append]; exact Or.inr h)) hfvrFv
            have hlpLBo : (lBodyE.instantiate1 (.fvar curDepth pDomE) 0).allLevelParamsDefined lps = true :=
              allLevelParamsDefined_instantiate1_gen (by simpa [Expr.allLevelParamsDefined] using hlpDom) 0 hlpLam.1.2
            have hcrPCo : (pCodE.instantiate1 (.fvar curDepth pDomE) 0).constsResolve (envAt st.taskLimit) = true :=
              constsResolve_instantiate1_p hcrPi.2 hcrPi.1
            have hpwDef : pBm.pw.paramsDefined lps = true := by
              cases trustedPi with
              | true =>
                have hpLp := (htp rfl).2; rw [hpiSplit] at hpLp
                simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at hpLp; exact hpLp.2
              | false =>
                simp only [Bool.false_or, Bool.and_eq_true] at hguard
                rw [← pwParamsDefinedFO_eq]; exact hguard.2.2
            have hpwLast : k ≠ 0 → pBm.pw = lastPw := fun hkne => by
              cases trustedPi with
              | true =>
                obtain ⟨s, u, hiP, hrP, hzP⟩ := (htp rfl).1
                rw [hpiSplit] at hiP
                obtain ⟨_, u1', _, u2', _, _, _, _, hz2, rfl⟩ := Ix.Kernel.Rules.Infer.forallE_inv hiP
                obtain rfl := Ix.Kernel.Rules.Red.sort_eq hrP
                have hzI : Level.zeronessOf (.imax u1' u2') = Level.zeronessOf u2' := rfl
                rw [← hz2, ← hzI]; exact hzP hkne
              | false =>
                simp only [Bool.false_or, Bool.and_eq_true, Bool.or_eq_true] at hguard
                rcases hguard.2.1 with h0 | heq
                · exact absurd (Nat.eq_of_beq_eq_true h0) hkne
                · exact beq_iff_eq.mp (pwEqFO_eq pBm.pw lastPw ▸ heq)
            have htpNext : trustedPi = true →
                NbETrustedPi (envAt st3.taskLimit) (startDepth + (k + 1)) (k + 1)
                  ((expandLets st3.lets pCod.toExpr).instantiateList
                    ((fv :: fvsRev).map (fun s => expandLets st3.lets s.toExpr)) 0) pBm.pw ∧
                ((expandLets st3.lets pCod.toExpr).instantiateList
                  ((fv :: fvsRev).map (fun s => expandLets st3.lets s.toExpr)) 0).allLevelParamsDefined lps = true := by
              intro ht
              obtain ⟨⟨s, u, hiP, hrP, _⟩, hpLp⟩ := htp ht
              rw [hpiSplit] at hiP hpLp
              obtain ⟨_, _, bs, v, _, _, hbs, hrv, hzv, rfl⟩ := Ix.Kernel.Rules.Infer.forallE_inv hiP
              simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at hpLp
              rw [hs03.limEq, hpCodOpen, ← Nat.add_assoc]
              exact ⟨⟨bs, v, hbs, hrv, fun _ => hzv⟩,
                     allLevelParamsDefined_instantiate1_gen (by simpa [Expr.allLevelParamsDefined] using hpLp.1.1) 0 hpLp.1.2⟩
            have hrec := ih.checkUnannLamTele trustedPi baseDepth startDepth (k + 1) lBody pCod (fv :: fvsRev)
              pBm.pw st3 (by omega) hi3 (hs03.limEq.trans hlim)
              hlBodyW (hlamBel.2.mono hs03.letsExt.countLe) hpCodW (hpiBel.2.mono hs03.letsExt.countLe)
              hfvs' (fun h => nomatch h)
              (by rw [hlBodyOpen, ← Nat.add_assoc]; exact hfrLBo)
              (by rw [hs03.limEq, hlBodyOpen]; exact hfvrLBo)
              (by rw [hlBodyOpen]; exact hlpLBo)
              (by rw [hpCodOpen, ← Nat.add_assoc]; exact hfrPCo)
              (by rw [hs03.limEq, hpCodOpen]; exact hcrPCo) htpNext
            cases hr4 : nbeCheckUnannLamTele fuel taskCtx tLim lps trustedPi baseDepth startDepth (k + 1)
                lBody pCod (fv :: fvsRev) pBm.pw st3 with
            | err st4 =>
              obtain ⟨hi4, hs4⟩ := hrec.2 st4 hr4
              exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi4, hs03.trans hs4⟩⟩
            | ok retTy st4 =>
              obtain ⟨hi4, hs4, eaB, tyB, hAnnB, hcrB, hlpB, hinfB, hdefB, _, hcertB⟩ := hrec.1 retTy st4 hr4
              rw [hlBodyOpen, ← Nat.add_assoc] at hAnnB
              rw [hs03.limEq] at hcrB
              rw [hs03.limEq, ← Nat.add_assoc] at hinfB hdefB hcertB
              rw [hpCodOpen] at hdefB
              have hfrEaB := annot_frame hAnnB hfrLBo
              have hroundEaB := abstract1_instantiate1_of_leavesSub hwL.2 hfrPDom.1 hfrEaB.1.2.1 hfrEaB.2
              have hfrTyB := rules_infer_fl htc'.envWF hinfB hfrEaB.1
              have hroundTyB := abstract1_instantiate1_of_leavesSub hwL.2 hfrPDom.1 hfrTyB.1.2.1
                (fun l hl => hfrEaB.2 l (hfrTyB.2 l hl))
              let eaOut := Expr.lam pDomE (eaB.abstract1 curDepth 0) { lBm with pw := pBm.pw }
              let tyOut := Expr.forallE pDomE (tyB.abstract1 curDepth 0) { lBm with pw := pBm.pw }
              have hAnnOut : Annot curDepth lamOpenE eaOut := by
                rw [hlamSplit]; exact .lam hAnnDom hAnnB
              have hcrOut : eaOut.constsResolve (envAt st.taskLimit) = true := by
                simp only [eaOut, Expr.constsResolve, Bool.and_eq_true]
                exact ⟨hcrPi.1, constsResolve_abstract1 curDepth _ 0 hcrB⟩
              have hlpOut : eaOut.allLevelParamsDefined lps = true := by
                simp only [eaOut, Expr.allLevelParamsDefined, Bool.and_eq_true]
                exact ⟨⟨hlpDom, allLevelParamsDefined_abstract1 0 hlpB⟩, hpwDef⟩
              have hinfOut : Infer (envAt st.taskLimit) .full curDepth eaOut tyOut := by
                have hinfB' : Infer (envAt st.taskLimit) .full (curDepth + 1)
                    ((eaB.abstract1 curDepth 0).instantiate1 (.fvar curDepth pDomE) 0) tyB := by
                  rw [hroundEaB]; exact hinfB
                exact infer_lam_of_pwProof hinfDom hredDom hinfB' (hcertB (Nat.succ_ne_zero k))
              have hdefOut : DefEq (envAt st.taskLimit) curDepth tyOut piOpenE := by
                rw [hpiSplit]
                exact .forallE .refl (by rw [hroundTyB]; exact hdefB) rfl
              exact ⟨fun r' st' h => by
                obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
                exact ⟨hi4, hs03.trans hs4, eaOut, tyOut, hAnnOut, hcrOut, hlpOut, hinfOut, hdefOut,
                  fun _ => by rw [hpiSplit]; rfl,
                  fun hkne => Or.inl (by show some pBm.pw = some lastPw; rw [hpwLast hkne])⟩,
                fun _ h => nomatch h⟩
        by_cases hdomEq : hexprEqFO lDom pDom = true
        · rw [ite_eq_left hdomEq]
          have hlpEq : lDom.toExpr = pDom.toExpr := hexprEqFO_toExpr hdomEq
          have hdomEeq : lDomE = pDomE := by simp only [lDomE, pDomE, hlpEq]
          have hlpPDom : pDomE.allLevelParamsDefined lps = true := by rw [← hdomEeq]; exact hlpLam.1.1
          have hilD := NbEWorkerState.instListClosedS_spec hinv (d := 0) hpDomW hfvsC0
          cases hr0 : st.instListClosedS pDom fvsRev 0 with
          | mk dom' st0 =>
            rw [hr0] at hilD; dsimp only at hilD ⊢
            obtain ⟨hdomW, hdomTo, hi0, hs0⟩ := hilD
            have hdomBel0 : dom'.toExpr.letsBelow st0.lets.count.toNat := by
              rw [hdomTo]
              exact instantiateList_letsBelow
                (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).1.2.1.mono hs0.letsExt.countLe)
                (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).2.2)
                0 (hpiBel.1.mono hs0.letsExt.countLe)
            have hdomExp0 : expandLets st0.lets dom'.toExpr = pDomE := by
              rw [hdomTo, expandLets_instList_closed_u hi0.letsInv
                    (fun s hs => ⟨(hfvs s hs).1.2.1.mono hs0.letsExt.countLe, (hfvs s hs).2.2⟩),
                  hs0.expandEq hinv hi0 hpiBel.1]
              congr 1; apply List.map_congr_left
              intro s hs; exact hs0.expandEq hinv hi0 (hfvs s hs).1.2.1
            cases trustedPi with
            | true =>
              simp only [↓reduceIte]
              obtain ⟨s, u, hiP, _, _⟩ := (htp rfl).1
              rw [hpiSplit] at hiP
              obtain ⟨s1, u1, _, _, hiD, hrD, _, _, _, _⟩ := Ix.Kernel.Rules.Infer.forallE_inv hiP
              have hAnnD : Annot curDepth lDomE pDomE := by
                rw [hdomEeq]
                exact annot_refl_of_noLet_wscopedB (exprNoLet_of_infer_full hiD) (nbEFrame_wscopedB hfrPDom) hfrPDom.2.1
              exact hpeelCont dom' st0 u1 s1 hi0 hs0 hdomW hdomBel0 hdomExp0 hAnnD hlpPDom hiD hrD
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hdomPre : NbEPreInOk (envAt st0.taskLimit) st0.lets false dom' :=
                NbEPreInOk.of_exprOk ⟨hdomW, hdomBel0, by rw [hs0.limEq, hdomExp0]; exact hcrPi.1⟩
              have hinfD := nbeInferPreAnn_sound (fuel := fuel) htl htc hdLe hi0 (hs0.limEq.trans hlim)
                hdomPre (by rw [hdomExp0]; exact hfrPDom)
              cases hr1 : nbeInferPreAnn fuel taskCtx tLim false curDepth dom' st0 with
              | err st1 =>
                dsimp only; obtain ⟨hi1, hs1⟩ := hinfD.2 st1 hr1
                exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs0.trans hs1.toStateStep⟩⟩
              | ok sty st1 =>
                dsimp only; obtain ⟨hi1, hs1, _, hstyOk, hfrSty, hinfDom⟩ := hinfD.1 sty st1 hr1
                have hs01 := hs0.trans hs1.toStateStep
                rw [hs0.limEq, hdomExp0] at hinfDom
                have hes := nbeEnsureSort_sound (fuel := fuel) htl htc hdLe hi1 (hs01.limEq.trans hlim)
                  (hs1.limEq ▸ hs1.letsEq ▸ hstyOk) (hs1.letsEq ▸ nbEFrame_wscopedB hfrSty)
                cases hr2 : nbeEnsureSort fuel taskCtx curDepth sty st1 with
                | mk uOpt st2 =>
                  rw [hr2] at hes; dsimp only at hes ⊢
                  have hs02 := hs01.trans hes.2.1.toStateStep
                  cases uOpt with
                  | none =>
                    exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hes.1, hs02⟩⟩
                  | some u1 =>
                    dsimp only
                    have hredDom := hes.2.2 u1 rfl
                    rw [hs1.limEq, hs0.limEq, hs1.letsEq] at hredDom
                    have hAnnD : Annot curDepth lDomE pDomE := by
                      rw [hdomEeq]
                      exact annot_refl_of_noLet_wscopedB (exprNoLet_of_infer_full hinfDom) (nbEFrame_wscopedB hfrPDom) hfrPDom.2.1
                    exact hpeelCont dom' st2 u1 (expandLets st0.lets sty.toExpr) hes.1 hs02 hdomW
                      (hes.2.1.letsEq ▸ hs1.letsEq ▸ hdomBel0)
                      (by rw [hes.2.1.letsEq, hs1.letsEq, hdomExp0]) hAnnD hlpPDom hinfDom hredDom
        · rw [ite_eq_right hdomEq]
          have hilLD := NbEWorkerState.instListClosedS_spec hinv (d := 0) hlDomW hfvsC0
          cases hr0 : st.instListClosedS lDom fvsRev 0 with
          | mk lDomOpen st0 =>
            rw [hr0] at hilLD; dsimp only at hilLD ⊢
            obtain ⟨hldW, hldTo, hi0, hs0⟩ := hilLD
            have hilPD := NbEWorkerState.instListClosedS_spec hi0 (d := 0) hpDomW hfvsC0
            cases hr0a : st0.instListClosedS pDom fvsRev 0 with
            | mk pDomOpen st0a =>
              rw [hr0a] at hilPD; dsimp only at hilPD ⊢
              obtain ⟨hpdW, hpdTo, hi0a, hs0a⟩ := hilPD
              have hs00 := hs0.trans hs0a
              have hldBel : lDomOpen.toExpr.letsBelow st0a.lets.count.toNat := by
                rw [hldTo]
                exact instantiateList_letsBelow
                  (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).1.2.1.mono hs00.letsExt.countLe)
                  (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).2.2)
                  0 (hlamBel.1.mono hs00.letsExt.countLe)
              have hpdBel : pDomOpen.toExpr.letsBelow st0a.lets.count.toNat := by
                rw [hpdTo]
                exact instantiateList_letsBelow
                  (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).1.2.1.mono hs00.letsExt.countLe)
                  (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).2.2)
                  0 (hpiBel.1.mono hs00.letsExt.countLe)
              have hldExp : expandLets st0a.lets lDomOpen.toExpr = lDomE := by
                rw [hldTo, expandLets_instList_closed_u hi0a.letsInv
                      (fun s hs => ⟨(hfvs s hs).1.2.1.mono hs00.letsExt.countLe, (hfvs s hs).2.2⟩),
                    hs00.expandEq hinv hi0a hlamBel.1]
                congr 1; apply List.map_congr_left
                intro s hs; exact hs00.expandEq hinv hi0a (hfvs s hs).1.2.1
              have hpdExp : expandLets st0a.lets pDomOpen.toExpr = pDomE := by
                rw [hpdTo, expandLets_instList_closed_u hi0a.letsInv
                      (fun s hs => ⟨(hfvs s hs).1.2.1.mono hs00.letsExt.countLe, (hfvs s hs).2.2⟩),
                    hs00.expandEq hinv hi0a hpiBel.1]
                congr 1; apply List.map_congr_left
                intro s hs; exact hs00.expandEq hinv hi0a (hfvs s hs).1.2.1
              let newBase := if Nat.beq baseDepth startDepth then curDepth else baseDepth
              have hldIn : NbEUnannInOk (envAt st0a.taskLimit) lps st0a.lets lDomOpen :=
                ⟨hldW, hldBel, by rw [hs00.limEq, hldExp]; exact hfvrLDom, by rw [hldExp]; exact hlpLam.1.1⟩
              have hanD := ih.annotInferUnann newBase curDepth lDomOpen st0a hdLe hi0a (hs00.limEq.trans hlim)
                hldIn (by rw [hldExp]; exact hfrLDom)
              cases hr1 : nbeAnnotInferUnann fuel taskCtx tLim lps newBase curDepth lDomOpen st0a with
              | err st1 =>
                dsimp only; obtain ⟨hi1, hs1⟩ := hanD.2 st1 hr1
                exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs00.trans hs1⟩⟩
              | ok lDom' sty st1 =>
                dsimp only
                obtain ⟨hi1, hs1, hld'Ok, hstyOk, _, hfrSty, hAnnD, hlpD', hinfD, _⟩ := hanD.1 lDom' sty st1 hr1
                have hs01 := hs00.trans hs1
                rw [hs00.limEq] at hinfD; rw [hldExp] at hAnnD
                have hes := nbeEnsureSort_sound (fuel := fuel) htl htc hdLe hi1 (hs01.limEq.trans hlim)
                  (hs1.limEq ▸ hstyOk) (nbEFrame_wscopedB hfrSty)
                cases hr2 : nbeEnsureSort fuel taskCtx curDepth sty st1 with
                | mk uOpt st2 =>
                  rw [hr2] at hes; dsimp only at hes ⊢
                  have hs02 := hs01.trans hes.2.1.toStateStep
                  cases uOpt with
                  | none =>
                    exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hes.1, hs02⟩⟩
                  | some u1 =>
                    dsimp only
                    have hredD := hes.2.2 u1 rfl
                    rw [hs01.limEq] at hredD
                    by_cases hdeq' : hexprEqFO lDom' pDomOpen = true
                    · rw [ite_eq_left hdeq']
                      have hto' := hexprEqFO_toExpr hdeq'
                      have hpdExp1 : expandLets st1.lets pDomOpen.toExpr = pDomE := by
                        rw [hs1.expandEq hi0a hi1 hpdBel, hpdExp]
                      have hld'EqP : expandLets st1.lets lDom'.toExpr = pDomE := by
                        rw [hto', hpdExp1]
                      rw [hld'EqP] at hAnnD hlpD' hinfD
                      exact hpeelCont pDomOpen st2 u1 (expandLets st1.lets sty.toExpr) hes.1 hs02 hpdW
                        (hpdBel.mono (hs1.trans hes.2.1.toStateStep).letsExt.countLe)
                        (by rw [hes.2.1.letsEq, hpdExp1]) hAnnD hlpD' hinfD hredD
                    · rw [ite_eq_right hdeq']
                      have hilL := NbEWorkerState.instListClosedS_spec hes.1 (d := 0) hlamW hfvsC0
                      cases hr3 : st2.instListClosedS (.lam hl ml lDom lBody lBm) fvsRev 0 with
                      | mk lamOpen st3 =>
                        rw [hr3] at hilL; dsimp only at hilL ⊢
                        obtain ⟨hloW, hloTo, hi3, hs3⟩ := hilL
                        have hilP := NbEWorkerState.instListClosedS_spec hi3 (d := 0) hpiW hfvsC0
                        cases hr4 : st3.instListClosedS (.forallE hp mp pDom pCod pBm) fvsRev 0 with
                        | mk piOpen st4 =>
                          rw [hr4] at hilP; dsimp only at hilP ⊢
                          obtain ⟨hpoW, hpoTo, hi4, hs4⟩ := hilP
                          have hs04 := hs02.trans (hs3.trans hs4)
                          have hloBel4 : lamOpen.toExpr.letsBelow st4.lets.count.toNat := by
                            rw [hloTo]
                            exact instantiateList_letsBelow
                              (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).1.2.1.mono hs04.letsExt.countLe)
                              (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).2.2)
                              0 (by simp only [HExpr.toExpr, Expr.letsBelow]
                                    exact ⟨hlamBel.1.mono hs04.letsExt.countLe, hlamBel.2.mono hs04.letsExt.countLe⟩)
                          have hpoBel4 : piOpen.toExpr.letsBelow st4.lets.count.toNat := by
                            rw [hpoTo]
                            exact instantiateList_letsBelow
                              (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).1.2.1.mono hs04.letsExt.countLe)
                              (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).2.2)
                              0 (by simp only [HExpr.toExpr, Expr.letsBelow]
                                    exact ⟨hpiBel.1.mono hs04.letsExt.countLe, hpiBel.2.mono hs04.letsExt.countLe⟩)
                          have hloExp4 : expandLets st4.lets lamOpen.toExpr = lamOpenE := by
                            rw [hloTo, expandLets_instList_closed_u hi4.letsInv
                                  (fun s hs => ⟨(hfvs s hs).1.2.1.mono hs04.letsExt.countLe, (hfvs s hs).2.2⟩),
                                hs04.expandEq hinv hi4 (by simp only [HExpr.toExpr, Expr.letsBelow]; exact hlamBel)]
                            congr 1; apply List.map_congr_left
                            intro s hs; exact hs04.expandEq hinv hi4 (hfvs s hs).1.2.1
                          have hpoExp4 : expandLets st4.lets piOpen.toExpr = piOpenE := by
                            rw [hpoTo, expandLets_instList_closed_u hi4.letsInv
                                  (fun s hs => ⟨(hfvs s hs).1.2.1.mono hs04.letsExt.countLe, (hfvs s hs).2.2⟩),
                                hs04.expandEq hinv hi4 (by simp only [HExpr.toExpr, Expr.letsBelow]; exact hpiBel)]
                            congr 1; apply List.map_congr_left
                            intro s hs; exact hs04.expandEq hinv hi4 (hfvs s hs).1.2.1
                          have hloIn4 : NbEUnannInOk (envAt st4.taskLimit) lps st4.lets lamOpen :=
                            ⟨hloW, hloBel4,
                             by rw [hs04.limEq, hloExp4, hlamSplit]; exact hfvrLam,
                             by rw [hloExp4, hlamSplit]; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true]; exact hlpLam⟩
                          have hfrLo4 : NbEFrame curDepth (expandLets st4.lets lamOpen.toExpr) := by
                            rw [hloExp4, hlamSplit]; exact ⟨by simp only [Expr.WScoped]; exact hwL,
                              by simp only [Expr.looseBVarsBounded, Bool.and_eq_true]; exact hlbL, hlL⟩
                          have hinfL := ih.inferUnann newBase curDepth lamOpen st4 hdLe hi4 (hs04.limEq.trans hlim) hloIn4 hfrLo4
                          cases hr5 : nbeInferUnann fuel taskCtx tLim lps newBase curDepth lamOpen st4 with
                          | err st5 =>
                            dsimp only; obtain ⟨hi5, hs5⟩ := hinfL.2 st5 hr5
                            exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi5, hs04.trans hs5⟩⟩
                          | ok bt st5 =>
                            dsimp only
                            obtain ⟨hi5, hs5, hbtOk, hfrBt, ea, hAnn, hcrEa, hlpEa, hinfEa, _⟩ := hinfL.1 bt st5 hr5
                            have hs05 := hs04.trans hs5
                            rw [hs04.limEq] at hbtOk hcrEa hinfEa
                            rw [hloExp4] at hAnn
                            have hpoOk5 : NbEExprOk (envAt st5.taskLimit) st5.lets piOpen :=
                              ⟨hpoW, hpoBel4.mono hs5.letsExt.countLe,
                               by rw [hs05.limEq, hs5.expandEq hi4 hi5 hpoBel4, hpoExp4, hpiSplit]
                                  simp only [Expr.constsResolve, Bool.and_eq_true]; exact hcrPi⟩
                            have hpoExp5 : expandLets st5.lets piOpen.toExpr = piOpenE := by
                              rw [hs5.expandEq hi4 hi5 hpoBel4, hpoExp4]
                            have hfrPo5 : NbEFrame curDepth (expandLets st5.lets piOpen.toExpr) := by
                              rw [hpoExp5, hpiSplit]; exact ⟨by simp only [Expr.WScoped]; exact hwP,
                                by simp only [Expr.looseBVarsBounded, Bool.and_eq_true]; exact hlbP, hlP⟩
                            have hEqS :
                                let okEq : NbEBoolRes :=
                                  if hexprEqFO bt piOpen then .ok true st5
                                  else nbeDefEq fuel taskCtx curDepth true bt piOpen st5
                                (∀ b6 st6, okEq = .ok b6 st6 →
                                  NbEWorkerInv ctxF envAt lps st6 ∧ NbERedStep st5 st6 ∧
                                  (b6 = true → DefEq (envAt st.taskLimit) curDepth
                                    (expandLets st5.lets bt.toExpr) piOpenE)) ∧
                                (∀ st6, okEq = .err st6 → NbEWorkerInv ctxF envAt lps st6 ∧ NbERedStep st5 st6) := by
                              dsimp only
                              by_cases heq : hexprEqFO bt piOpen = true
                              · rw [ite_eq_left heq]
                                have hto := hexprEqFO_toExpr heq
                                exact ⟨fun b6 st6 h => by
                                  obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h
                                  exact ⟨hi5, .refl _, fun _ => by rw [hto, hpoExp5]; exact .refl⟩,
                                  fun _ h => nomatch h⟩
                              · rw [ite_eq_right heq]
                                have hde := nbeDefEq_sound (fuel := fuel) (useCache := true) htl htc hdLe hi5
                                  (hs05.limEq.trans hlim) (hs05.limEq ▸ hbtOk) hpoOk5
                                  (nbEFrame_wscopedB hfrBt) (nbEFrame_wscopedB hfrPo5)
                                exact ⟨fun b6 st6 h => by
                                  obtain ⟨hi6, hs6, hd6⟩ := hde.1 b6 st6 h
                                  exact ⟨hi6, hs6, fun ht => by have d' := hd6 ht; rw [hs05.limEq, hpoExp5] at d'; exact d'⟩,
                                  hde.2⟩
                            cases hr6 : (if hexprEqFO bt piOpen then .ok true st5 else nbeDefEq fuel taskCtx curDepth true bt piOpen st5) with
                            | err st6 =>
                              dsimp only; obtain ⟨hi6, hs6⟩ := hEqS.2 st6 hr6
                              exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi6, hs05.trans hs6.toStateStep⟩⟩
                            | ok b6 st6 =>
                              obtain ⟨hi6, hs6, hdef6⟩ := hEqS.1 b6 st6 hr6
                              have hs06 := hs05.trans hs6.toStateStep
                              cases b6 with
                              | false =>
                                exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi6, hs06⟩⟩
                              | true =>
                                dsimp only
                                by_cases hk0B : Nat.beq k 0 = true
                                · rw [ite_eq_left hk0B]
                                  have hkEq0 : k = 0 := Nat.eq_of_beq_eq_true hk0B
                                  cases hfa : hExprAsForall? bt with
                                  | none =>
                                    dsimp only
                                    exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi6, hs06⟩⟩
                                  | some bp =>
                                    dsimp only
                                    obtain ⟨h1, m1, hbtEq⟩ := hExprAsForall?_eq_some_u hfa
                                    by_cases hpw : pwEqFO bp.bmeta.pw pBm.pw = true
                                    · rw [ite_eq_left hpw]
                                      have hpwEq : bp.bmeta.pw = pBm.pw := beq_iff_eq.mp (pwEqFO_eq _ _ ▸ hpw)
                                      exact ⟨fun r' st' h => by
                                        obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
                                        refine ⟨hi6, hs06, ea, expandLets st5.lets bt.toExpr, hAnn, hcrEa, hlpEa, hinfEa, hdef6 rfl, ?_, fun hne => absurd hkEq0 hne⟩
                                        intro _; rw [hbtEq, HExpr.toExpr, expandLets_forallE, hpiSplit]
                                        show some bp.bmeta.pw = some pBm.pw; rw [hpwEq],
                                        fun _ h => nomatch h⟩
                                    · rw [ite_eq_right hpw]
                                      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi6, hs06⟩⟩
                                · rw [ite_eq_right hk0B]
                                  have hkne : k ≠ 0 := fun h => hk0B (by rw [h]; exact Nat.beq_refl _)
                                  have hvl := nbeVerifyLeafPw_sound (fuel := fuel) (k := k) htl htc hdLe hkne hi6
                                    (hs06.limEq.trans hlim) (hs06.limEq ▸ hs6.letsEq ▸ hbtOk) (hs6.letsEq ▸ nbEFrame_wscopedB hfrBt)
                                    (by rw [hs6.letsEq]; exact Or.inl rfl)
                                    (fun ht => by rw [hs06.limEq, hs6.letsEq, hpoExp5]; exact (htp ht).1)
                                  cases hr7 : nbeVerifyLeafPw fuel taskCtx curDepth trustedPi bt piOpen lastPw st6 with
                                  | mk pwOk st7 =>
                                    rw [hr7] at hvl; dsimp only at hvl ⊢
                                    have hs07 := hs06.trans hvl.2.1.toStateStep
                                    cases pwOk with
                                    | false =>
                                      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hvl.1, hs07⟩⟩
                                    | true =>
                                      exact ⟨fun r' st' h => by
                                        obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
                                        exact ⟨hvl.1, hs07, ea, expandLets st5.lets bt.toExpr, hAnn, hcrEa, hlpEa, hinfEa, hdef6 rfl,
                                          fun h0 => absurd h0 hkne, fun _ => hs06.limEq ▸ hvl.2.2 rfl⟩,
                                        fun _ h => nomatch h⟩
      · rw [ite_eq_right hguard]
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hinv, .refl _⟩⟩
    | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | app _ _ _ _
    | lam _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
      exact hleafBranch (fun h0 => by obtain ⟨_, ⟨_, _, _, _, _, heq⟩⟩ := hk0 h0; cases heq)
  | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | app _ _ _ _
  | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
    exact hleafBranch (fun h0 => by obtain ⟨⟨_, _, _, _, _, heq⟩, _⟩ := hk0 h0; cases heq)

/-! ### 3. `nbeCheckUnannAppSpine` -/

private theorem nbeCheckUnannAppSpine_succ (ctx : FinalHEnv .anon) (tLim : Nat) (lps : List LevelParam)
    (baseDepth depth : Nat) (tySpine : HExpr .anon) (cSubsRev args : List (HExpr .anon))
    (expTy : HExpr .anon) (st : NbEWorkerState) :
    nbeCheckUnannAppSpine (fuel + 1) ctx tLim lps baseDepth depth tySpine cSubsRev args expTy st =
    match args with
    | [] =>
      if hEqInstListClosed expTy tySpine cSubsRev 0 then .ok expTy st
      else
        let ⟨resTy, st0⟩ := st.instListClosedS tySpine cSubsRev 0
        if hexprEqFO resTy expTy then .ok resTy st0
        else
          match nbeDefEq fuel ctx depth true resTy expTy st0 with
          | .ok true st1 => .ok resTy st1
          | .ok false st1 => .err st1
          | .err st1 => .err st1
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
                nbeCheckUnannAppSpine fuel ctx tLim lps baseDepth depth
                  p.body (arg :: cSubsRev) rest expTy st1
              else
                let ⟨dom', st1a⟩ := st1.instListClosedS p.ty cSubsRev 0
                match nbeDefEq fuel ctx depth true ta dom' st1a with
                | .err st2 => .err st2
                | .ok false st2 => .err st2
                | .ok true st2 =>
                  nbeCheckUnannAppSpine fuel ctx tLim lps baseDepth depth
                    p.body (arg :: cSubsRev) rest expTy st2
          else if Nat.beq (HExpr.bvarBound p.body) 0 || !hHasBVarAt 0 p.body then
            match arg with
            | .lam _ _ _ _ _ | .letE _ _ _ _ _ _ =>
              let ⟨dom', st0⟩ := st.instListClosedS p.ty cSubsRev 0
              match nbeCheckUnann fuel ctx tLim lps false depth depth arg dom' st0 with
              | .err st1 => .err st1
              | .ok _ st1 =>
                nbeCheckUnannAppSpine fuel ctx tLim lps baseDepth depth
                  p.body (HExpr.mkSort .zero :: cSubsRev) rest expTy st1
            | _ =>
              if arg.hasLet then
                let ⟨dom', st0⟩ := st.instListClosedS p.ty cSubsRev 0
                match nbeCheckUnann fuel ctx tLim lps false depth depth arg dom' st0 with
                | .err st1 => .err st1
                | .ok _ st1 =>
                  nbeCheckUnannAppSpine fuel ctx tLim lps baseDepth depth
                    p.body (HExpr.mkSort .zero :: cSubsRev) rest expTy st1
              else
                match nbeInferUnann fuel ctx tLim lps baseDepth depth arg st with
                | .err st1 => .err st1
                | .ok ta st1 =>
                  if hEqInstListClosed ta p.ty cSubsRev 0 then
                    nbeCheckUnannAppSpine fuel ctx tLim lps baseDepth depth
                      p.body (HExpr.mkSort .zero :: cSubsRev) rest expTy st1
                  else
                    let ⟨dom', st1a⟩ := st1.instListClosedS p.ty cSubsRev 0
                    match nbeDefEq fuel ctx depth true ta dom' st1a with
                    | .err st2 => .err st2
                    | .ok false st2 => .err st2
                    | .ok true st2 =>
                      nbeCheckUnannAppSpine fuel ctx tLim lps baseDepth depth
                        p.body (HExpr.mkSort .zero :: cSubsRev) rest expTy st2
          else
            match nbeAnnotInferUnann fuel ctx tLim lps baseDepth depth arg st with
            | .err st1 => .err st1
            | .ok arg' ta st1 =>
              if hEqInstListClosed ta p.ty cSubsRev 0 then
                nbeCheckUnannAppSpine fuel ctx tLim lps baseDepth depth
                  p.body (arg' :: cSubsRev) rest expTy st1
              else
                let ⟨dom', st1a⟩ := st1.instListClosedS p.ty cSubsRev 0
                match nbeDefEq fuel ctx depth true ta dom' st1a with
                | .err st2 => .err st2
                | .ok false st2 => .err st2
                | .ok true st2 =>
                  nbeCheckUnannAppSpine fuel ctx tLim lps baseDepth depth
                    p.body (arg' :: cSubsRev) rest expTy st2
        | none =>
          let ⟨sp', st0⟩ := st.instListClosedS tySpine cSubsRev 0
          match nbeWhnf fuel ctx depth sp' st0 with
          | .err st1 => .err st1
          | .ok wf st1 =>
            match hExprAsForall? wf with
            | none => .err st1
            | some _ =>
              nbeCheckUnannAppSpine fuel ctx tLim lps baseDepth depth wf [] (arg :: rest) expTy st1 := rfl

/-- Shared helper verifying `ta ≡ pDom[cSubsRev]` via `hEqInstListClosed` or `instListClosedS + nbeDefEq`. -/
theorem nbeSpine_defEqDom
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    {d : Nat} {ta pDom : HExpr .anon} {cSubsRev : List (HExpr .anon)} {st1 : NbEWorkerState}
    {R : Type _} (fErr : NbEWorkerState → R) (fOk : NbEWorkerState → R) (P : R → Prop)
    (hdLe : d ≤ nbeLetFVarBase)
    (hi1 : NbEWorkerInv ctxF envAt lps st1) (hlim1 : st1.taskLimit = UInt32.ofNat tLim)
    (htaOk : NbEExprOk (envAt st1.taskLimit) st1.lets ta)
    (hfrTa : NbEFrame d (expandLets st1.lets ta.toExpr))
    (hpDomW : pDom.Wf) (hpDomBel : pDom.toExpr.letsBelow st1.lets.count.toNat)
    (hsubs : ∀ s ∈ cSubsRev, NbEExprOk (envAt st1.taskLimit) st1.lets s ∧
      NbEFrame d (expandLets st1.lets s.toExpr) ∧ s.toExpr.bvarBound = 0)
    (hdomCr : ((expandLets st1.lets pDom.toExpr).instantiateList
      (cSubsRev.map (fun s => expandLets st1.lets s.toExpr)) 0).constsResolve (envAt st1.taskLimit) = true)
    (hfrDom : NbEFrame d ((expandLets st1.lets pDom.toExpr).instantiateList
      (cSubsRev.map (fun s => expandLets st1.lets s.toExpr)) 0))
    (hErr : ∀ st2, NbEWorkerInv ctxF envAt lps st2 → NbEStateStep st1 st2 → P (fErr st2))
    (hOk : ∀ st2, NbEWorkerInv ctxF envAt lps st2 → NbEStateStep st1 st2 →
      DefEq (envAt st1.taskLimit) d (expandLets st1.lets ta.toExpr)
        ((expandLets st1.lets pDom.toExpr).instantiateList
          (cSubsRev.map (fun s => expandLets st1.lets s.toExpr)) 0) →
      P (fOk st2)) :
    P (if hEqInstListClosed ta pDom cSubsRev 0 then fOk st1
       else
         let ⟨dom', st1a⟩ := st1.instListClosedS pDom cSubsRev 0
         match nbeDefEq fuel taskCtx d true ta dom' st1a with
         | .err st2 => fErr st2
         | .ok false st2 => fErr st2
         | .ok true st2 => fOk st2) := by
  by_cases heqI : hEqInstListClosed ta pDom cSubsRev 0 = true
  · rw [ite_eq_left heqI]
    have hto := hEqInstListClosed_sound (fun s hs => (hsubs s hs).2.2) hpDomW heqI
    have hexpEq : expandLets st1.lets ta.toExpr =
        (expandLets st1.lets pDom.toExpr).instantiateList
          (cSubsRev.map (fun s => expandLets st1.lets s.toExpr)) 0 := by
      rw [hto, expandLets_instList_closed_u hi1.letsInv (fun s hs => ⟨(hsubs s hs).1.2.1, (hsubs s hs).2.2⟩)]
    exact hOk st1 hi1 (.refl _) (by rw [hexpEq]; exact .refl)
  · rw [ite_eq_right heqI]
    have hil := NbEWorkerState.instListClosedS_spec hi1 (d := 0) hpDomW
      (fun s hs => ⟨(hsubs s hs).1.1, (hsubs s hs).2.2⟩)
    cases hr1a : st1.instListClosedS pDom cSubsRev 0 with
    | mk dom' st1a =>
      rw [hr1a] at hil; dsimp only at hil ⊢
      obtain ⟨hdomW, hdomTo, hi1a, hs1a⟩ := hil
      have hdomBel : dom'.toExpr.letsBelow st1a.lets.count.toNat := by
        rw [hdomTo]
        exact instantiateList_letsBelow
          (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).1.2.1.mono hs1a.letsExt.countLe)
          (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).2.2)
          0 (hpDomBel.mono hs1a.letsExt.countLe)
      have hdomExp : expandLets st1a.lets dom'.toExpr =
          (expandLets st1.lets pDom.toExpr).instantiateList
            (cSubsRev.map (fun s => expandLets st1.lets s.toExpr)) 0 := by
        rw [hdomTo, expandLets_instList_closed_u hi1a.letsInv
              (fun s hs => ⟨(hsubs s hs).1.2.1.mono hs1a.letsExt.countLe, (hsubs s hs).2.2⟩),
            hs1a.expandEq hi1 hi1a hpDomBel]
        congr 1; apply List.map_congr_left
        intro s hs; exact hs1a.expandEq hi1 hi1a (hsubs s hs).1.2.1
      have htaOk1a := hs1a.exprOk hi1 hi1a htaOk
      have htaExp1a := hs1a.expandEq hi1 hi1a htaOk.2.1
      have hdomOk1a : NbEExprOk (envAt st1a.taskLimit) st1a.lets dom' :=
        ⟨hdomW, hdomBel, by rw [hs1a.limEq, hdomExp]; exact hdomCr⟩
      have hde := nbeDefEq_sound (fuel := fuel) (useCache := true) htl htc hdLe hi1a
        (hs1a.limEq.trans hlim1) htaOk1a hdomOk1a
        (by rw [htaExp1a]; exact nbEFrame_wscopedB hfrTa)
        (by rw [hdomExp]; exact nbEFrame_wscopedB hfrDom)
      cases hr2 : nbeDefEq fuel taskCtx d true ta dom' st1a with
      | err st2 =>
        dsimp only; obtain ⟨hi2, hs2⟩ := hde.2 st2 hr2
        exact hErr st2 hi2 (hs1a.trans hs2.toStateStep)
      | ok b2 st2 =>
        obtain ⟨hi2, hs2, hdeq⟩ := hde.1 b2 st2 hr2
        cases b2 with
        | false => exact hErr st2 hi2 (hs1a.trans hs2.toStateStep)
        | true =>
          have hd' := hdeq rfl
          rw [hs1a.limEq, htaExp1a, hdomExp] at hd'
          exact hOk st2 hi2 (hs1a.trans hs2.toStateStep) hd'

theorem step_nbeCheckUnannAppSpine
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (ih : NbEUnannSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ baseDepth d fnRaw fnEA tySpine cSubsRev args expTy st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st → st.taskLimit = UInt32.ofNat tLim →
      NbEExprOk (envAt st.taskLimit) st.lets tySpine →
      (∀ s ∈ cSubsRev, NbEExprOk (envAt st.taskLimit) st.lets s ∧
        NbEFrame d (expandLets st.lets s.toExpr) ∧ s.toExpr.bvarBound = 0) →
      (∀ a ∈ args, NbEUnannInOk (envAt st.taskLimit) lps st.lets a ∧
        NbEFrame d (expandLets st.lets a.toExpr)) →
      NbEExprOk (envAt st.taskLimit) st.lets expTy →
      NbEFrame d (expandLets st.lets expTy.toExpr) →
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
      (∀ retTy st', nbeCheckUnannAppSpine (fuel + 1) taskCtx tLim lps baseDepth d tySpine cSubsRev args expTy st = .ok retTy st' →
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
          Infer (envAt st.taskLimit) .full d (Expr.mkAppN fnEA argsEA) (expandLets st'.lets retTy.toExpr) ∧
          DefEq (envAt st.taskLimit) d (expandLets st'.lets retTy.toExpr) (expandLets st.lets expTy.toExpr)) ∧
      (∀ st', nbeCheckUnannAppSpine (fuel + 1) taskCtx tLim lps baseDepth d tySpine cSubsRev args expTy st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st') := by
  intro baseDepth d fnRaw fnEA tySpine cSubsRev args expTy st hdLe hinv hlim
    htyOk hsubs hargs hexpOk hfrExp hfrFnRaw hAnnFn hcrFn hlpFn hinfFnPack
  obtain ⟨fnTy, hinfFn, hredSp, hnilEq⟩ := hinfFnPack
  have htc' := htc st hlim
  have hfrFnEA : NbEFrame d fnEA := (annot_frame hAnnFn hfrFnRaw).1
  have hfrSp : NbEFrame d ((expandLets st.lets tySpine.toExpr).instantiateList
      (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0) :=
    (rules_red_fl htc'.envWF hredSp (rules_infer_fl htc'.envWF hinfFn hfrFnEA).1).1
  have hcrSp : ((expandLets st.lets tySpine.toExpr).instantiateList
      (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0).constsResolve (envAt st.taskLimit) = true :=
    constsResolve_instantiateList _ _ 0 htyOk.2.2
      (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).1.2.2)
  have hsubsC0 : ∀ s ∈ cSubsRev, s.Wf ∧ s.toExpr.bvarBound = 0 :=
    fun s hs => ⟨(hsubs s hs).1.1, (hsubs s hs).2.2⟩
  rw [nbeCheckUnannAppSpine_succ]; dsimp only
  cases args with
  | nil =>
    dsimp only
    have hinfExact : Infer (envAt st.taskLimit) .full d fnEA
        ((expandLets st.lets tySpine.toExpr).instantiateList
          (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0) := by
      rw [← hnilEq rfl]; exact hinfFn
    by_cases heqI : hEqInstListClosed expTy tySpine cSubsRev 0 = true
    · rw [ite_eq_left heqI]
      have hto := hEqInstListClosed_sound (fun s hs => (hsubs s hs).2.2) htyOk.1 heqI
      have hexpEq : expandLets st.lets expTy.toExpr =
          (expandLets st.lets tySpine.toExpr).instantiateList
            (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0 := by
        rw [hto, expandLets_instList_closed_u hinv.letsInv (fun s hs => ⟨(hsubs s hs).1.2.1, (hsubs s hs).2.2⟩)]
      exact ⟨fun retTy st' h => by
        obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
        exact ⟨hinv, .refl _, hexpOk, hfrExp, [], .nil, by rw [hexpEq]; exact hinfExact, .refl⟩,
        fun _ h => nomatch h⟩
    · rw [ite_eq_right heqI]
      have hil := NbEWorkerState.instListClosedS_spec hinv (d := 0) htyOk.1 hsubsC0
      cases hr0 : st.instListClosedS tySpine cSubsRev 0 with
      | mk resTy st0 =>
        rw [hr0] at hil; dsimp only at hil ⊢
        obtain ⟨hresW, hresTo, hi0, hs0⟩ := hil
        have hresBel : resTy.toExpr.letsBelow st0.lets.count.toNat := by
          rw [hresTo]
          exact instantiateList_letsBelow
            (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).1.2.1.mono hs0.letsExt.countLe)
            (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).2.2)
            0 (htyOk.2.1.mono hs0.letsExt.countLe)
        have hresExp : expandLets st0.lets resTy.toExpr =
            (expandLets st.lets tySpine.toExpr).instantiateList
              (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0 := by
          rw [hresTo, expandLets_instList_closed_u hi0.letsInv
                (fun s hs => ⟨(hsubs s hs).1.2.1.mono hs0.letsExt.countLe, (hsubs s hs).2.2⟩),
              hs0.expandEq hinv hi0 htyOk.2.1]
          congr 1; apply List.map_congr_left
          intro s hs; exact hs0.expandEq hinv hi0 (hsubs s hs).1.2.1
        have hresOk : NbEExprOk (envAt st.taskLimit) st0.lets resTy :=
          ⟨hresW, hresBel, by rw [hresExp]; exact hcrSp⟩
        have hfrRes : NbEFrame d (expandLets st0.lets resTy.toExpr) := by rw [hresExp]; exact hfrSp
        have hexpOk0 := hs0.exprOk hinv hi0 hexpOk
        have hexpEq0 := hs0.expandEq hinv hi0 hexpOk.2.1
        by_cases heq : hexprEqFO resTy expTy = true
        · rw [ite_eq_left heq]
          have hto := hexprEqFO_toExpr heq
          exact ⟨fun retTy st' h => by
            obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
            exact ⟨hi0, hs0, hresOk, hfrRes, [], .nil, by rw [hresExp]; exact hinfExact,
              by rw [hto, hexpEq0]; exact .refl⟩,
            fun _ h => nomatch h⟩
        · rw [ite_eq_right heq]
          have hde := nbeDefEq_sound (fuel := fuel) (useCache := true) htl htc hdLe hi0
            (hs0.limEq.trans hlim) (hs0.limEq ▸ hresOk) hexpOk0
            (nbEFrame_wscopedB hfrRes) (by rw [hexpEq0]; exact nbEFrame_wscopedB hfrExp)
          cases hr1 : nbeDefEq fuel taskCtx d true resTy expTy st0 with
          | err st1 =>
            dsimp only; obtain ⟨hi1, hs1⟩ := hde.2 st1 hr1
            exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs0.trans hs1.toStateStep⟩⟩
          | ok b1 st1 =>
            obtain ⟨hi1, hs1, hdeq⟩ := hde.1 b1 st1 hr1
            cases b1 with
            | false =>
              exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs0.trans hs1.toStateStep⟩⟩
            | true =>
              exact ⟨fun retTy st' h => by
                obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
                have hd' := hdeq rfl
                rw [hs0.limEq, hexpEq0] at hd'
                exact ⟨hi1, hs0.trans hs1.toStateStep, hs1.letsEq ▸ hresOk, hs1.letsEq ▸ hfrRes, [], .nil,
                  by rw [hs1.letsEq, hresExp]; exact hinfExact, by rw [hs1.letsEq]; exact hd'⟩,
                fun _ h => nomatch h⟩
  | cons arg rest =>
    dsimp only
    by_cases hbv0 : (!Nat.beq (HExpr.bvarBound arg) 0) = true
    · rw [ite_eq_left hbv0]
      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hinv, .refl _⟩⟩
    · rw [ite_eq_right hbv0]
      have hargB0 : arg.toExpr.bvarBound = 0 := by
        have hnb : Nat.beq (HExpr.bvarBound arg) 0 = true := by
          cases hb : Nat.beq (HExpr.bvarBound arg) 0 with
          | true => rfl
          | false => rw [hb] at hbv0; exact absurd rfl hbv0
        exact (hargs arg (List.mem_cons_self ..)).1.1.bvarBound_eq ▸ Nat.eq_of_beq_eq_true hnb
      obtain ⟨hargIn, hfrArg⟩ := hargs arg (List.mem_cons_self ..)
      have hrestIn : ∀ a ∈ rest, NbEUnannInOk (envAt st.taskLimit) lps st.lets a ∧
          NbEFrame d (expandLets st.lets a.toExpr) :=
        fun a ha => hargs a (List.mem_cons_of_mem _ ha)
      cases hfa : hExprAsForall? tySpine with
      | some p =>
        dsimp only
        obtain ⟨hp1, mp1, htyEq⟩ := hExprAsForall?_eq_some_u hfa
        obtain ⟨hpTyW, hpBodyW⟩ := (htyEq ▸ htyOk.1).inv_forallE
        have htyBelP := htyOk.2.1; rw [htyEq, HExpr.toExpr] at htyBelP
        have htyCrP := htyOk.2.2; rw [htyEq, HExpr.toExpr, expandLets_forallE, Expr.constsResolve, Bool.and_eq_true] at htyCrP
        have hspSplit : (expandLets st.lets tySpine.toExpr).instantiateList
            (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0 =
            .forallE ((expandLets st.lets p.ty.toExpr).instantiateList
                (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0)
              ((expandLets st.lets p.body.toExpr).instantiateList
                (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 1) p.bmeta := by
          rw [htyEq, HExpr.toExpr, expandLets_forallE, Expr.instantiateList.eq_def]
        rw [hspSplit] at hredSp hfrSp hcrSp
        simp only [Expr.constsResolve, Bool.and_eq_true] at hcrSp
        obtain ⟨hwSp, hlbSp, hlSp⟩ := hfrSp
        simp only [Expr.WScoped] at hwSp
        simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlbSp
        have hfrDom : NbEFrame d ((expandLets st.lets p.ty.toExpr).instantiateList
            (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0) :=
          ⟨hwSp.1, hlbSp.1, fun l h => hlSp l (by simp [Expr.fvarLeaves, h])⟩
        -- Shared recursive call to `nbeCheckUnannAppSpine` once `arg` is checked and pushed onto `cSubsRev`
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
              (∀ retTy st', nbeCheckUnannAppSpine fuel taskCtx tLim lps baseDepth d
                  p.body (subH :: cSubsRev) rest expTy st2 = .ok retTy st' →
                NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
                NbEExprOk (envAt st.taskLimit) st'.lets retTy ∧
                NbEFrame d (expandLets st'.lets retTy.toExpr) ∧
                ∃ argsEA,
                  ListRel (fun a ea =>
                    Annot d (expandLets st.lets a.toExpr) ea ∧
                    ea.constsResolve (envAt st.taskLimit) = true ∧
                    ea.allLevelParamsDefined lps = true ∧
                    (exprHasBLP a.toExpr = false ∧ (exprMetaFO a.toExpr).hasLet = false →
                      ea = expandLets st.lets a.toExpr)) (arg :: rest) argsEA ∧
                  Infer (envAt st.taskLimit) .full d (Expr.mkAppN fnEA argsEA) (expandLets st'.lets retTy.toExpr) ∧
                  DefEq (envAt st.taskLimit) d (expandLets st'.lets retTy.toExpr) (expandLets st.lets expTy.toExpr)) ∧
              (∀ st', nbeCheckUnannAppSpine fuel taskCtx tLim lps baseDepth d
                  p.body (subH :: cSubsRev) rest expTy st2 = .err st' →
                NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st') := by
          intro subH eaArg st2 hi2 hs02 hAnnA hcrA hlpA hsimA hsubOk hfrSub hsubB0 hinfApp1
          have hpbOk2 : NbEExprOk (envAt st2.taskLimit) st2.lets p.body :=
            ⟨hpBodyW, htyBelP.2.mono hs02.letsExt.countLe,
             by rw [hs02.limEq, hs02.expandEq hinv hi2 htyBelP.2]; exact htyCrP.2⟩
          have hsubs2 : ∀ s ∈ subH :: cSubsRev, NbEExprOk (envAt st2.taskLimit) st2.lets s ∧
              NbEFrame d (expandLets st2.lets s.toExpr) ∧ s.toExpr.bvarBound = 0 := by
            intro s hs; rcases List.mem_cons.mp hs with rfl | hm
            · exact ⟨hsubOk, hfrSub, hsubB0⟩
            · have h0 := hsubs s hm
              exact ⟨hs02.exprOk hinv hi2 h0.1, by rw [hs02.expandEq hinv hi2 h0.1.2.1]; exact h0.2.1, h0.2.2⟩
          have hrest2 : ∀ a ∈ rest, NbEUnannInOk (envAt st2.taskLimit) lps st2.lets a ∧
              NbEFrame d (expandLets st2.lets a.toExpr) := fun a ha =>
            ⟨hs02.unannInOk hinv hi2 (hrestIn a ha).1,
             by rw [hs02.expandEq hinv hi2 (hrestIn a ha).1.2.1]; exact (hrestIn a ha).2⟩
          have hexpOk2 := hs02.exprOk hinv hi2 hexpOk
          have hexpEq2 := hs02.expandEq hinv hi2 hexpOk.2.1
          have hrec := ih.checkUnannAppSpine baseDepth d (.app fnRaw (expandLets st.lets arg.toExpr))
            (.app fnEA eaArg) p.body (subH :: cSubsRev) rest expTy st2 hdLe hi2 (hs02.limEq.trans hlim)
            hpbOk2 hsubs2 hrest2 hexpOk2 (by rw [hexpEq2]; exact hfrExp)
            (nbEFrame_app_iff.mpr ⟨hfrFnRaw, hfrArg⟩) (.app hAnnFn hAnnA)
            (by rw [hs02.limEq, Expr.constsResolve, Bool.and_eq_true]; exact ⟨hcrFn, hcrA⟩)
            (by simp only [Expr.allLevelParamsDefined, Bool.and_eq_true]; exact ⟨hlpFn, hlpA⟩)
            (by rw [hs02.limEq]; exact ⟨_, hinfApp1, .refl, fun _ => rfl⟩)
          refine ⟨fun retTy st' h => ?_, fun st' h => let r := hrec.2 st' h; ⟨r.1, hs02.trans r.2⟩⟩
          obtain ⟨hi', hs', hretOk, hfrRet, restEA, hrelR, hinfR, hdefR⟩ := hrec.1 retTy st' h
          rw [hs02.limEq] at hretOk hinfR hdefR; rw [hexpEq2] at hdefR
          have hrelR0 : ListRel (fun a ea => Annot d (expandLets st.lets a.toExpr) ea ∧
              ea.constsResolve (envAt st.taskLimit) = true ∧ ea.allLevelParamsDefined lps = true ∧
              (exprHasBLP a.toExpr = false ∧ (exprMetaFO a.toExpr).hasLet = false →
                ea = expandLets st.lets a.toExpr)) rest restEA := by
            have hgo : ∀ {as : List (HExpr .anon)} {eas : List (Expr .anon)},
                (∀ a ∈ as, a.toExpr.letsBelow st.lets.count.toNat) →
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
                have heq := hs02.expandEq hinv hi2 (hbel _ (List.mem_cons_self ..))
                exact .cons ⟨by rw [← heq]; exact h1.1, hs02.limEq ▸ h1.2.1, h1.2.2.1,
                             fun hs' => by rw [← heq]; exact h1.2.2.2 hs'⟩
                  (ihR (fun x hx => hbel x (List.mem_cons_of_mem _ hx)))
            exact hgo (fun a ha => (hrestIn a ha).1.2.1) hrelR
          exact ⟨hi', hs02.trans hs', hretOk, hfrRet, eaArg :: restEA,
                 .cons ⟨hAnnA, hcrA, hlpA, hsimA⟩ hrelR0, hinfR, hdefR⟩
        by_cases hargSim : (!HExpr.hasBLP arg && !HExpr.hasLet arg) = true
        · rw [ite_eq_left hargSim]
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hargSim
          have hblpF : exprHasBLP arg.toExpr = false := by rw [← hargIn.1.hasBLP_eq]; exact hargSim.1
          have hletF : (exprMetaFO arg.toExpr).hasLet = false := by rw [← hargIn.1.hasLet_eq]; exact hargSim.2
          have hinfA := ih.inferUnann baseDepth d arg st hdLe hinv hlim hargIn hfrArg
          cases hr1 : nbeInferUnann fuel taskCtx tLim lps baseDepth d arg st with
          | err st1 =>
            dsimp only; obtain ⟨hi1, hs1⟩ := hinfA.2 st1 hr1
            exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs1⟩⟩
          | ok ta st1 =>
            dsimp only
            obtain ⟨hi1, hs1, htaOk, hfrTa, eaArg, hAnnA, hcrA, hlpA, hinfEaA, hsimA⟩ := hinfA.1 ta st1 hr1
            have heaEq : eaArg = expandLets st.lets arg.toExpr := hsimA ⟨hblpF, hletF⟩
            have hsubs1 : ∀ s ∈ cSubsRev, NbEExprOk (envAt st1.taskLimit) st1.lets s ∧
                NbEFrame d (expandLets st1.lets s.toExpr) ∧ s.toExpr.bvarBound = 0 := fun s hs =>
              ⟨hs1.exprOk hinv hi1 (hsubs s hs).1, by rw [hs1.expandEq hinv hi1 (hsubs s hs).1.2.1]; exact (hsubs s hs).2.1, (hsubs s hs).2.2⟩
            have hcSubsEq1 : cSubsRev.map (fun s => expandLets st1.lets s.toExpr) =
                cSubsRev.map (fun s => expandLets st.lets s.toExpr) := by
              apply List.map_congr_left; intro s hs; exact hs1.expandEq hinv hi1 (hsubs s hs).1.2.1
            have hpTyEq1 := hs1.expandEq hinv hi1 htyBelP.1
            exact nbeSpine_defEqDom htl htc NbEExprRes.err
              (fun st2 => nbeCheckUnannAppSpine fuel taskCtx tLim lps baseDepth d p.body (arg :: cSubsRev) rest expTy st2)
              (fun r =>
                (∀ retTy st', r = .ok retTy st' →
                  NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
                  NbEExprOk (envAt st.taskLimit) st'.lets retTy ∧
                  NbEFrame d (expandLets st'.lets retTy.toExpr) ∧
                  ∃ argsEA, ListRel (fun a ea => Annot d (expandLets st.lets a.toExpr) ea ∧
                    ea.constsResolve (envAt st.taskLimit) = true ∧ ea.allLevelParamsDefined lps = true ∧
                    (exprHasBLP a.toExpr = false ∧ (exprMetaFO a.toExpr).hasLet = false →
                      ea = expandLets st.lets a.toExpr)) (arg :: rest) argsEA ∧
                    Infer (envAt st.taskLimit) .full d (Expr.mkAppN fnEA argsEA) (expandLets st'.lets retTy.toExpr) ∧
                    DefEq (envAt st.taskLimit) d (expandLets st'.lets retTy.toExpr) (expandLets st.lets expTy.toExpr)) ∧
                (∀ st', r = .err st' → NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st'))
              hdLe hi1 (hs1.limEq.trans hlim) (hs1.limEq ▸ htaOk) hfrTa hpTyW
              (htyBelP.1.mono hs1.letsExt.countLe) hsubs1
              (by rw [hs1.limEq, hpTyEq1, hcSubsEq1]; exact hcrSp.1)
              (by rw [hpTyEq1, hcSubsEq1]; exact hfrDom)
              (fun st2 hi2 hs2 => ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi2, hs1.trans hs2⟩⟩)
              (fun st2 hi2 hs2 hdefDom => by
                have hs02 := hs1.trans hs2
                rw [hs1.limEq, hpTyEq1, hcSubsEq1] at hdefDom
                have hargExp2 := hs02.expandEq hinv hi2 hargIn.2.1
                have hargOk2 : NbEExprOk (envAt st2.taskLimit) st2.lets arg :=
                  ⟨hargIn.1, hargIn.2.1.mono hs02.letsExt.countLe,
                   by rw [hs02.limEq, hargExp2, ← heaEq]; exact hcrA⟩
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
                  (∀ retTy st', nbeCheckUnannAppSpine fuel taskCtx tLim lps baseDepth d
                      p.body (HExpr.mkSort .zero :: cSubsRev) rest expTy st1 = .ok retTy st' →
                    NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
                    NbEExprOk (envAt st.taskLimit) st'.lets retTy ∧
                    NbEFrame d (expandLets st'.lets retTy.toExpr) ∧
                    ∃ argsEA, ListRel (fun a ea => Annot d (expandLets st.lets a.toExpr) ea ∧
                      ea.constsResolve (envAt st.taskLimit) = true ∧ ea.allLevelParamsDefined lps = true ∧
                      (exprHasBLP a.toExpr = false ∧ (exprMetaFO a.toExpr).hasLet = false →
                        ea = expandLets st.lets a.toExpr)) (arg :: rest) argsEA ∧
                      Infer (envAt st.taskLimit) .full d (Expr.mkAppN fnEA argsEA) (expandLets st'.lets retTy.toExpr) ∧
                      DefEq (envAt st.taskLimit) d (expandLets st'.lets retTy.toExpr) (expandLets st.lets expTy.toExpr)) ∧
                  (∀ st', nbeCheckUnannAppSpine fuel taskCtx tLim lps baseDepth d
                      p.body (HExpr.mkSort .zero :: cSubsRev) rest expTy st1 = .err st' →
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
            -- Shared bidirectional check branch for non-dependent arg (`lam`/`letE`/`arg.hasLet`)
            have hcheckArgBranch :
                let ⟨dom', st0⟩ := st.instListClosedS p.ty cSubsRev 0
                let body : NbEExprRes :=
                  match nbeCheckUnann fuel taskCtx tLim lps false d d arg dom' st0 with
                  | .err st1 => .err st1
                  | .ok _ st1 =>
                    nbeCheckUnannAppSpine fuel taskCtx tLim lps baseDepth d
                      p.body (HExpr.mkSort .zero :: cSubsRev) rest expTy st1
                (∀ retTy st', body = .ok retTy st' →
                  NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
                  NbEExprOk (envAt st.taskLimit) st'.lets retTy ∧
                  NbEFrame d (expandLets st'.lets retTy.toExpr) ∧
                  ∃ argsEA, ListRel (fun a ea => Annot d (expandLets st.lets a.toExpr) ea ∧
                    ea.constsResolve (envAt st.taskLimit) = true ∧ ea.allLevelParamsDefined lps = true ∧
                    (exprHasBLP a.toExpr = false ∧ (exprMetaFO a.toExpr).hasLet = false →
                      ea = expandLets st.lets a.toExpr)) (arg :: rest) argsEA ∧
                    Infer (envAt st.taskLimit) .full d (Expr.mkAppN fnEA argsEA) (expandLets st'.lets retTy.toExpr) ∧
                    DefEq (envAt st.taskLimit) d (expandLets st'.lets retTy.toExpr) (expandLets st.lets expTy.toExpr)) ∧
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
                      nbeCheckUnannAppSpine fuel taskCtx tLim lps baseDepth d
                        p.body (HExpr.mkSort .zero :: cSubsRev) rest expTy st1
                  else
                    match nbeInferUnann fuel taskCtx tLim lps baseDepth d arg st with
                    | .err st1 => .err st1
                    | .ok ta st1 =>
                      if hEqInstListClosed ta p.ty cSubsRev 0 then
                        nbeCheckUnannAppSpine fuel taskCtx tLim lps baseDepth d
                          p.body (HExpr.mkSort .zero :: cSubsRev) rest expTy st1
                      else
                        let ⟨dom', st1a⟩ := st1.instListClosedS p.ty cSubsRev 0
                        match nbeDefEq fuel taskCtx d true ta dom' st1a with
                        | .err st2 => .err st2
                        | .ok false st2 => .err st2
                        | .ok true st2 =>
                          nbeCheckUnannAppSpine fuel taskCtx tLim lps baseDepth d
                            p.body (HExpr.mkSort .zero :: cSubsRev) rest expTy st2
                (∀ retTy st', body = .ok retTy st' →
                  NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
                  NbEExprOk (envAt st.taskLimit) st'.lets retTy ∧
                  NbEFrame d (expandLets st'.lets retTy.toExpr) ∧
                  ∃ argsEA, ListRel (fun a ea => Annot d (expandLets st.lets a.toExpr) ea ∧
                    ea.constsResolve (envAt st.taskLimit) = true ∧ ea.allLevelParamsDefined lps = true ∧
                    (exprHasBLP a.toExpr = false ∧ (exprMetaFO a.toExpr).hasLet = false →
                      ea = expandLets st.lets a.toExpr)) (arg :: rest) argsEA ∧
                    Infer (envAt st.taskLimit) .full d (Expr.mkAppN fnEA argsEA) (expandLets st'.lets retTy.toExpr) ∧
                    DefEq (envAt st.taskLimit) d (expandLets st'.lets retTy.toExpr) (expandLets st.lets expTy.toExpr)) ∧
                (∀ st', body = .err st' → NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st') := by
              dsimp only
              by_cases hlet : arg.hasLet = true
              · rw [ite_eq_left hlet]; exact hcheckArgBranch
              · rw [ite_eq_right hlet]
                have hinfA := ih.inferUnann baseDepth d arg st hdLe hinv hlim hargIn hfrArg
                cases hr1 : nbeInferUnann fuel taskCtx tLim lps baseDepth d arg st with
                | err st1 =>
                  dsimp only; obtain ⟨hi1, hs1⟩ := hinfA.2 st1 hr1
                  exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs1⟩⟩
                | ok ta st1 =>
                  dsimp only
                  obtain ⟨hi1, hs1, htaOk, hfrTa, eaArg, hAnnA, hcrA, hlpA, hinfA', _⟩ := hinfA.1 ta st1 hr1
                  have hsubs1 : ∀ s ∈ cSubsRev, NbEExprOk (envAt st1.taskLimit) st1.lets s ∧
                      NbEFrame d (expandLets st1.lets s.toExpr) ∧ s.toExpr.bvarBound = 0 := fun s hs =>
                    ⟨hs1.exprOk hinv hi1 (hsubs s hs).1, by rw [hs1.expandEq hinv hi1 (hsubs s hs).1.2.1]; exact (hsubs s hs).2.1, (hsubs s hs).2.2⟩
                  have hcSubsEq1 : cSubsRev.map (fun s => expandLets st1.lets s.toExpr) =
                      cSubsRev.map (fun s => expandLets st.lets s.toExpr) := by
                    apply List.map_congr_left; intro s hs; exact hs1.expandEq hinv hi1 (hsubs s hs).1.2.1
                  have hpTyEq1 := hs1.expandEq hinv hi1 htyBelP.1
                  exact nbeSpine_defEqDom htl htc NbEExprRes.err
                    (fun st2 => nbeCheckUnannAppSpine fuel taskCtx tLim lps baseDepth d
                      p.body (HExpr.mkSort .zero :: cSubsRev) rest expTy st2)
                    (fun r =>
                      (∀ retTy st', r = .ok retTy st' →
                        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
                        NbEExprOk (envAt st.taskLimit) st'.lets retTy ∧
                        NbEFrame d (expandLets st'.lets retTy.toExpr) ∧
                        ∃ argsEA, ListRel (fun a ea => Annot d (expandLets st.lets a.toExpr) ea ∧
                          ea.constsResolve (envAt st.taskLimit) = true ∧ ea.allLevelParamsDefined lps = true ∧
                          (exprHasBLP a.toExpr = false ∧ (exprMetaFO a.toExpr).hasLet = false →
                            ea = expandLets st.lets a.toExpr)) (arg :: rest) argsEA ∧
                          Infer (envAt st.taskLimit) .full d (Expr.mkAppN fnEA argsEA) (expandLets st'.lets retTy.toExpr) ∧
                          DefEq (envAt st.taskLimit) d (expandLets st'.lets retTy.toExpr) (expandLets st.lets expTy.toExpr)) ∧
                      (∀ st', r = .err st' → NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st'))
                    hdLe hi1 (hs1.limEq.trans hlim) (hs1.limEq ▸ htaOk) hfrTa hpTyW
                    (htyBelP.1.mono hs1.letsExt.countLe) hsubs1
                    (by rw [hs1.limEq, hpTyEq1, hcSubsEq1]; exact hcrSp.1)
                    (by rw [hpTyEq1, hcSubsEq1]; exact hfrDom)
                    (fun st2 hi2 hs2 => ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi2, hs1.trans hs2⟩⟩)
                    (fun st2 hi2 hs2 hdefDom => by
                      rw [hs1.limEq, hpTyEq1, hcSubsEq1] at hdefDom
                      exact hsortStep eaArg (expandLets st1.lets ta.toExpr) st2 hi2 (hs1.trans hs2)
                        hAnnA hcrA hlpA hinfA' hdefDom)
            cases arg with
            | lam _ _ _ _ _ | letE _ _ _ _ _ _ => exact hcheckArgBranch
            | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | app _ _ _ _
            | forallE _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ => exact hinferArgBranch
          · rw [ite_eq_right hnonDep]
            have han := ih.annotInferUnann baseDepth d arg st hdLe hinv hlim hargIn hfrArg
            cases hr1 : nbeAnnotInferUnann fuel taskCtx tLim lps baseDepth d arg st with
            | err st1 =>
              dsimp only; obtain ⟨hi1, hs1⟩ := han.2 st1 hr1
              exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs1⟩⟩
            | ok arg' ta st1 =>
              dsimp only
              obtain ⟨hi1, hs1, harg'Ok, htaOk, hfrArg', hfrTa, hAnnA, hlpA, hinfA', hsimA⟩ := han.1 arg' ta st1 hr1
              have hsubs1 : ∀ s ∈ cSubsRev, NbEExprOk (envAt st1.taskLimit) st1.lets s ∧
                  NbEFrame d (expandLets st1.lets s.toExpr) ∧ s.toExpr.bvarBound = 0 := fun s hs =>
                ⟨hs1.exprOk hinv hi1 (hsubs s hs).1, by rw [hs1.expandEq hinv hi1 (hsubs s hs).1.2.1]; exact (hsubs s hs).2.1, (hsubs s hs).2.2⟩
              have hcSubsEq1 : cSubsRev.map (fun s => expandLets st1.lets s.toExpr) =
                  cSubsRev.map (fun s => expandLets st.lets s.toExpr) := by
                apply List.map_congr_left; intro s hs; exact hs1.expandEq hinv hi1 (hsubs s hs).1.2.1
              have hpTyEq1 := hs1.expandEq hinv hi1 htyBelP.1
              exact nbeSpine_defEqDom htl htc NbEExprRes.err
                (fun st2 => nbeCheckUnannAppSpine fuel taskCtx tLim lps baseDepth d p.body (arg' :: cSubsRev) rest expTy st2)
                (fun r =>
                  (∀ retTy st', r = .ok retTy st' →
                    NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
                    NbEExprOk (envAt st.taskLimit) st'.lets retTy ∧
                    NbEFrame d (expandLets st'.lets retTy.toExpr) ∧
                    ∃ argsEA, ListRel (fun a ea => Annot d (expandLets st.lets a.toExpr) ea ∧
                      ea.constsResolve (envAt st.taskLimit) = true ∧ ea.allLevelParamsDefined lps = true ∧
                      (exprHasBLP a.toExpr = false ∧ (exprMetaFO a.toExpr).hasLet = false →
                        ea = expandLets st.lets a.toExpr)) (arg :: rest) argsEA ∧
                      Infer (envAt st.taskLimit) .full d (Expr.mkAppN fnEA argsEA) (expandLets st'.lets retTy.toExpr) ∧
                      DefEq (envAt st.taskLimit) d (expandLets st'.lets retTy.toExpr) (expandLets st.lets expTy.toExpr)) ∧
                  (∀ st', r = .err st' → NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st'))
                hdLe hi1 (hs1.limEq.trans hlim) (hs1.limEq ▸ htaOk) hfrTa hpTyW
                (htyBelP.1.mono hs1.letsExt.countLe) hsubs1
                (by rw [hs1.limEq, hpTyEq1, hcSubsEq1]; exact hcrSp.1)
                (by rw [hpTyEq1, hcSubsEq1]; exact hfrDom)
                (fun st2 hi2 hs2 => ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi2, hs1.trans hs2⟩⟩)
                (fun st2 hi2 hs2 hdefDom => by
                  have hs02 := hs1.trans hs2
                  rw [hs1.limEq, hpTyEq1, hcSubsEq1] at hdefDom
                  have harg'Ok2 := hs2.exprOk hi1 hi2 (hs1.limEq ▸ harg'Ok)
                  have harg'Exp2 := hs2.expandEq hi1 hi2 harg'Ok.2.1
                  have harg'B0 : arg'.toExpr.bvarBound = 0 := by
                    rw [← expandLets_bvarBound_eq hi1.letsInv harg'Ok.2.1]
                    exact bvarBound_eq_zero_iff_lbb0.mpr hfrArg'.2.1
                  have hinfApp1 : Infer (envAt st.taskLimit) .full d (.app fnEA (expandLets st1.lets arg'.toExpr))
                      ((expandLets st2.lets p.body.toExpr).instantiateList
                        ((arg' :: cSubsRev).map (fun s => expandLets st2.lets s.toExpr)) 0) := by
                    have hsubEq2 : (arg' :: cSubsRev).map (fun s => expandLets st2.lets s.toExpr) =
                        expandLets st1.lets arg'.toExpr :: cSubsRev.map (fun s => expandLets st.lets s.toExpr) := by
                      simp only [List.map_cons, harg'Exp2]
                      congr 1; apply List.map_congr_left
                      intro s hs; exact hs02.expandEq hinv hi2 (hsubs s hs).1.2.1
                    rw [hs02.expandEq hinv hi2 htyBelP.2, hsubEq2, Expr.instantiateList_cons]
                    exact .app hinfFn hredSp hinfA' hdefDom
                  exact hrecStep arg' (expandLets st1.lets arg'.toExpr) st2 hi2 hs02
                    hAnnA harg'Ok.2.2 hlpA hsimA harg'Ok2 (by rw [harg'Exp2]; exact hfrArg') harg'B0 hinfApp1)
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
          have hspOk : NbEExprOk (envAt st0.taskLimit) st0.lets sp' :=
            ⟨hspW, hspBel, by rw [hs0.limEq, hspExp]; exact hcrSp⟩
          have hw := nbeWhnf_sound (fuel := fuel) htl htc hdLe hi0 (hs0.limEq.trans hlim)
            hspOk (by rw [hspExp]; exact nbEFrame_wscopedB hfrSp)
          cases hr1 : nbeWhnf fuel taskCtx d sp' st0 with
          | err st1 =>
            dsimp only; obtain ⟨hi1, hs1⟩ := hw.2 st1 hr1
            exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs0.trans hs1.toStateStep⟩⟩
          | ok wf st1 =>
            dsimp only; obtain ⟨hi1, hs1, hwfOk, _, hredWf⟩ := hw.1 wf st1 hr1
            have hs01 := hs0.trans hs1.toStateStep
            rw [hs0.limEq, hspExp] at hredWf
            cases hfaW : hExprAsForall? wf with
            | none =>
              dsimp only
              exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs01⟩⟩
            | some pW =>
              dsimp only
              have hargs1 : ∀ a ∈ arg :: rest, NbEUnannInOk (envAt st1.taskLimit) lps st1.lets a ∧
                  NbEFrame d (expandLets st1.lets a.toExpr) := fun a ha =>
                ⟨hs01.unannInOk hinv hi1 (hargs a ha).1,
                 by rw [hs01.expandEq hinv hi1 (hargs a ha).1.2.1]; exact (hargs a ha).2⟩
              have hexpOk1 := hs01.exprOk hinv hi1 hexpOk
              have hexpEq1 := hs01.expandEq hinv hi1 hexpOk.2.1
              have hrec := ih.checkUnannAppSpine baseDepth d fnRaw fnEA wf [] (arg :: rest) expTy st1
                hdLe hi1 (hs01.limEq.trans hlim) (hs1.limEq ▸ hs1.letsEq ▸ hwfOk)
                (fun _ hm => nomatch hm) hargs1 hexpOk1 (by rw [hexpEq1]; exact hfrExp)
                hfrFnRaw hAnnFn (hs01.limEq ▸ hcrFn) hlpFn
                ⟨fnTy, hs01.limEq ▸ hinfFn,
                 by simp only [List.map_nil, Expr.instantiateList_nil, hs01.limEq, hs1.letsEq]
                    exact .trans hredSp hredWf,
                 fun h => nomatch h⟩
              refine ⟨fun retTy st' h => ?_, fun st' h => let r := hrec.2 st' h; ⟨r.1, hs01.trans r.2⟩⟩
              obtain ⟨hi', hs', hretOk, hfrRet, argsEA, hrelA, hinfA, hdefA⟩ := hrec.1 retTy st' h
              rw [hs01.limEq] at hretOk hinfA hdefA; rw [hexpEq1] at hdefA
              have hrelA0 : ListRel (fun a ea => Annot d (expandLets st.lets a.toExpr) ea ∧
                  ea.constsResolve (envAt st.taskLimit) = true ∧ ea.allLevelParamsDefined lps = true ∧
                  (exprHasBLP a.toExpr = false ∧ (exprMetaFO a.toExpr).hasLet = false →
                    ea = expandLets st.lets a.toExpr)) (arg :: rest) argsEA := by
                have hgo : ∀ {as : List (HExpr .anon)} {eas : List (Expr .anon)},
                    (∀ a ∈ as, a.toExpr.letsBelow st.lets.count.toNat) →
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
                    have heq := hs01.expandEq hinv hi1 (hbel _ (List.mem_cons_self ..))
                    exact .cons ⟨by rw [← heq]; exact h1.1, hs01.limEq ▸ h1.2.1, h1.2.2.1,
                                 fun hs' => by rw [← heq]; exact h1.2.2.2 hs'⟩
                      (ihR (fun x hx => hbel x (List.mem_cons_of_mem _ hx)))
                exact hgo (fun a ha => (hargs a ha).1.2.1) hrelA
              exact ⟨hi', hs01.trans hs', hretOk, hfrRet, argsEA, hrelA0, hinfA, hdefA⟩

/-! ### 4. `nbeInferUnann` -/

private theorem nbeInferUnann_succ (ctx : FinalHEnv .anon) (tLim : Nat) (lps : List LevelParam)
    (baseDepth depth : Nat) (e : HExpr .anon) (st : NbEWorkerState) :
    nbeInferUnann (fuel + 1) ctx tLim lps baseDepth depth e st =
    match e with
    | .bvar _ _ _ => .err st
    | .fvar _ _ idx ty =>
      if Nat.blt idx depth then .ok ty st
      else if st.lets.checkLetFVar idx depth ty then .ok ty st
      else .err st
    | .sort _ _ u => .ok (HExpr.mkSort (.succ u)) st
    | .const _ _ n us =>
      match ctx.findSlot? n with
      | none => .err st
      | some (slot, ci) =>
        if !Nat.ble slot.toNat tLim || ci.isTowerEntry then .err st
        else
          let cv := ci.toConstantVal
          if Nat.beq us.length cv.levelParams.length then
            let ⟨ty, st1⟩ := nbeConstTyAt slot cv us st
            .ok ty st1
          else .err st
    | .lit _ _ (.natVal _) => if ctx.hasNat then .ok (HExpr.mkConst natName []) st else .err st
    | .lit _ _ (.strVal _) => if ctx.hasStr then .ok (HExpr.mkConst stringName []) st else .err st
    | .app _ _ _ _ | .lam _ _ _ _ _ | .forallE _ _ _ _ _ | .letE _ _ _ _ _ _ | .proj _ _ _ _ _ =>
      if nbeCanCrossCacheSimple depth e then
        let k := HExpr.fvarBound e
        match st.inferC.get? e k st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
        | some hit => .ok hit st
        | none =>
          match nbeInferUnannStep fuel ctx tLim lps (natMin baseDepth k) k e st with
          | .err st1 => .err st1
          | .ok ty st1 =>
            if hHasNoLetFVar ty && HExpr.fvarBoundLe k ty then .ok ty (st1.setInfer e ty k)
            else if HExpr.fvarBoundLe k ty then .ok ty st1
            else .err st1
      else
        let effDepth :=
          if hHasNoLetFVar e && Nat.ble (HExpr.fvarBound e) depth then HExpr.fvarBound e else depth
        match st.inferUnannC.get? e effDepth st.taskEpoch with
        | some hit => .ok hit st
        | none =>
          match nbeInferUnannStep fuel ctx tLim lps (natMin baseDepth effDepth) effDepth e st with
          | .err st1 => .err st1
          | .ok ty st1 => .ok ty (st1.setInferUnann e ty effDepth) := rfl

theorem step_nbeInferUnann
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (ih : NbEUnannSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ baseDepth d e st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st → st.taskLimit = UInt32.ofNat tLim →
      NbEUnannInOk (envAt st.taskLimit) lps st.lets e →
      NbEFrame d (expandLets st.lets e.toExpr) →
      (∀ ty st', nbeInferUnann (fuel + 1) taskCtx tLim lps baseDepth d e st = .ok ty st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
        NbEExprOk (envAt st.taskLimit) st'.lets ty ∧
        NbEFrame d (expandLets st'.lets ty.toExpr) ∧
        ∃ ea, Annot d (expandLets st.lets e.toExpr) ea ∧
          ea.constsResolve (envAt st.taskLimit) = true ∧
          ea.allLevelParamsDefined lps = true ∧
          Infer (envAt st.taskLimit) .full d ea (expandLets st'.lets ty.toExpr) ∧
          (exprHasBLP e.toExpr = false ∧ (exprMetaFO e.toExpr).hasLet = false →
            ea = expandLets st.lets e.toExpr)) ∧
      (∀ st', nbeInferUnann (fuel + 1) taskCtx tLim lps baseDepth d e st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st') := by
  intro baseDepth d e st hdLe hinv hlim he hfrE
  have htc' := htc st hlim
  have hcompound :
      let body : NbEExprRes :=
        if nbeCanCrossCacheSimple d e then
          let k := HExpr.fvarBound e
          match st.inferC.get? e k st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
          | some hit => .ok hit st
          | none =>
            match nbeInferUnannStep fuel taskCtx tLim lps (natMin baseDepth k) k e st with
            | .err st1 => .err st1
            | .ok ty st1 =>
              if hHasNoLetFVar ty && HExpr.fvarBoundLe k ty then .ok ty (st1.setInfer e ty k)
              else if HExpr.fvarBoundLe k ty then .ok ty st1
              else .err st1
        else
          let effDepth :=
            if hHasNoLetFVar e && Nat.ble (HExpr.fvarBound e) d then HExpr.fvarBound e else d
          match st.inferUnannC.get? e effDepth st.taskEpoch with
          | some hit => .ok hit st
          | none =>
            match nbeInferUnannStep fuel taskCtx tLim lps (natMin baseDepth effDepth) effDepth e st with
            | .err st1 => .err st1
            | .ok ty st1 => .ok ty (st1.setInferUnann e ty effDepth)
      (∀ ty st', body = .ok ty st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
        NbEExprOk (envAt st.taskLimit) st'.lets ty ∧
        NbEFrame d (expandLets st'.lets ty.toExpr) ∧
        ∃ ea, Annot d (expandLets st.lets e.toExpr) ea ∧
          ea.constsResolve (envAt st.taskLimit) = true ∧
          ea.allLevelParamsDefined lps = true ∧
          Infer (envAt st.taskLimit) .full d ea (expandLets st'.lets ty.toExpr) ∧
          (exprHasBLP e.toExpr = false ∧ (exprMetaFO e.toExpr).hasLet = false →
            ea = expandLets st.lets e.toExpr)) ∧
      (∀ st', body = .err st' → NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st') := by
    dsimp only
    by_cases hsim : nbeCanCrossCacheSimple d e = true
    · rw [ite_eq_left hsim]
      unfold nbeCanCrossCacheSimple at hsim
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hsim
      have hblpF : exprHasBLP e.toExpr = false := by rw [← he.1.hasBLP_eq]; exact hsim.1.1.1
      have hletF : (exprMetaFO e.toExpr).hasLet = false := by rw [← he.1.hasLet_eq]; exact hsim.1.1.2
      have hnoLet : hHasNoLetFVar e = true := hsim.1.2
      have hkLe : HExpr.fvarBound e ≤ d := Nat.le_of_ble_eq_true hsim.2
      let k := HExpr.fvarBound e
      have hkEq : fvarBoundDeep e.toExpr = k := he.1.fvarBound_eq.symm
      have hexpE : expandLets st.lets e.toExpr = e.toExpr := expandLets_of_hHasNoLetFVar st.lets he.1 hnoLet
      have hkLt64 : k < 2 ^ 64 := by unfold nbeLetFVarBase at hdLe; omega
      have hfrK : NbEFrame k (expandLets st.lets e.toExpr) :=
        nbEFrame_of_fvarBoundDeep_le hfrE (by rw [hexpE, hkEq]; exact Nat.le_refl _)
      cases hget : st.inferC.get? e k st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
      | some hit =>
        dsimp only
        obtain ⟨hhW, hhBel, hinfK, hfvH, _, hcrE, hcrH⟩ :=
          NbEWorkerInv.inferCache_hit htl hinv hinv.inferOk he.1 hkLt64
            (by rw [hexpE, hkEq]; exact Nat.le_refl _) hget
        have hinfD : Infer (envAt st.taskLimit) .full d (expandLets st.lets e.toExpr) (expandLets st.lets hit.toExpr) :=
          Ix.Kernel.Infer.lift_fvarBound (htl.storeClosed st.taskLimit) hkLe
            (by rw [hexpE, hkEq]; exact Nat.le_refl _) hfvH hinfK
        have hAnnE : Annot d (expandLets st.lets e.toExpr) (expandLets st.lets e.toExpr) :=
          annot_refl_of_noLet_wscopedB (exprNoLet_of_infer_full hinfD) (nbEFrame_wscopedB hfrE) hfrE.2.1
        have hfrH : NbEFrame d (expandLets st.lets hit.toExpr) := (rules_infer_fl htc'.envWF hinfD hfrE).1
        exact ⟨fun ty st' h => by
          obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
          exact ⟨hinv, .refl _, ⟨hhW, hhBel, hcrH⟩, hfrH, expandLets st.lets e.toExpr,
            hAnnE, hcrE, he.2.2.2, hinfD, fun _ => rfl⟩,
          fun _ h => nomatch h⟩
      | none =>
        dsimp only
        have hst := ih.inferUnannStep (natMin baseDepth k) k e st (Nat.le_trans hkLe hdLe) hinv hlim he hfrK
        cases hr1 : nbeInferUnannStep fuel taskCtx tLim lps (natMin baseDepth k) k e st with
        | err st1 =>
          dsimp only; obtain ⟨hi1, hs1⟩ := hst.2 st1 hr1
          exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs1⟩⟩
        | ok ty st1 =>
          dsimp only
          obtain ⟨hi1, hs1, htyOk, hfrTyK, ea, hAnnK, hcrEa, hlpEa, hinfEaK, hsimEa⟩ := hst.1 ty st1 hr1
          have heaEq : ea = expandLets st.lets e.toExpr := hsimEa ⟨hblpF, hletF⟩
          rw [heaEq] at hAnnK hcrEa hlpEa hinfEaK
          have hfvTyK : fvarBoundDeep (expandLets st1.lets ty.toExpr) ≤ k := fvarBoundDeep_le_of_wscoped hfrTyK.1
          have hinfD : Infer (envAt st.taskLimit) .full d (expandLets st.lets e.toExpr) (expandLets st1.lets ty.toExpr) :=
            Ix.Kernel.Infer.lift_fvarBound (htl.storeClosed st.taskLimit) hkLe
              (by rw [hexpE, hkEq]; exact Nat.le_refl _) hfvTyK hinfEaK
          have hAnnD : Annot d (expandLets st.lets e.toExpr) (expandLets st.lets e.toExpr) :=
            annot_refl_of_noLet_wscopedB (exprNoLet_of_infer_full hinfD) (nbEFrame_wscopedB hfrE) hfrE.2.1
          have hfrTyD : NbEFrame d (expandLets st1.lets ty.toExpr) := nbEFrame_mono hkLe hfrTyK
          by_cases hca : (hHasNoLetFVar ty && HExpr.fvarBoundLe k ty) = true
          · rw [ite_eq_left hca]
            simp only [Bool.and_eq_true] at hca
            have htyExp : expandLets st1.lets ty.toExpr = ty.toExpr :=
              expandLets_of_hHasNoLetFVar st1.lets htyOk.1 hca.1
            have hset := NbEWorkerInv.setInfer hi1 (k := e) (v := ty) (depth := k) hkLt64
              (fun _ => ⟨he.1, htyOk.1, hnoLet, hca.1,
                by rw [hkEq, hs1.limEq, ← hexpE, ← htyExp]; exact hinfEaK,
                by rw [hkEq, ← htyExp]; exact hfvTyK,
                by rw [hkEq, ← htyExp]; exact nbEFrame_wscopedB hfrTyK,
                by rw [hs1.limEq, ← hexpE]; exact hcrEa,
                by rw [hs1.limEq, ← htyExp]; exact htyOk.2.2⟩)
              (fun _ => ⟨he.1, htyOk.1, he.2.1.mono hs1.letsExt.countLe, htyOk.2.1,
                by rw [hs1.limEq, hs1.expandEq hinv hi1 he.2.1]; exact hinfEaK,
                by rw [hs1.expandEq hinv hi1 he.2.1, hexpE, hkEq]; exact Nat.le_refl _,
                hfvTyK, nbEFrame_wscopedB hfrTyK,
                by rw [hs1.limEq, hs1.expandEq hinv hi1 he.2.1]; exact hcrEa,
                hs1.limEq ▸ htyOk.2.2⟩)
            exact ⟨fun ty' st' h => by
              obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
              exact ⟨hset.1, hs1.trans hset.2, htyOk, hfrTyD, expandLets st.lets e.toExpr,
                hAnnD, hcrEa, hlpEa, hinfD, fun _ => rfl⟩,
              fun _ h => nomatch h⟩
          · rw [ite_eq_right hca]
            by_cases hfb : HExpr.fvarBoundLe k ty = true
            · rw [ite_eq_left hfb]
              exact ⟨fun ty' st' h => by
                obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
                exact ⟨hi1, hs1, htyOk, hfrTyD, expandLets st.lets e.toExpr,
                  hAnnD, hcrEa, hlpEa, hinfD, fun _ => rfl⟩,
                fun _ h => nomatch h⟩
            · rw [ite_eq_right hfb]
              exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs1⟩⟩
    · rw [ite_eq_right hsim]
      let effDepth := if hHasNoLetFVar e && Nat.ble (HExpr.fvarBound e) d then HExpr.fvarBound e else d
      have heffProps : effDepth ≤ d ∧ fvarBoundDeep (expandLets st.lets e.toExpr) ≤ effDepth := by
        dsimp only [effDepth]
        by_cases hc : (hHasNoLetFVar e && Nat.ble (HExpr.fvarBound e) d) = true
        · rw [ite_eq_left hc]; simp only [Bool.and_eq_true] at hc
          rw [expandLets_of_hHasNoLetFVar st.lets he.1 hc.1]
          exact ⟨Nat.le_of_ble_eq_true hc.2, Nat.le_of_eq he.1.fvarBound_eq.symm⟩
        · rw [ite_eq_right hc]; exact ⟨Nat.le_refl _, fvarBoundDeep_le_of_wscoped hfrE.1⟩
      have heffLt64 : effDepth < 2 ^ 64 := by unfold nbeLetFVarBase at hdLe; omega
      have hfrEff : NbEFrame effDepth (expandLets st.lets e.toExpr) :=
        nbEFrame_of_fvarBoundDeep_le hfrE heffProps.2
      cases hget : st.inferUnannC.get? e effDepth st.taskEpoch with
      | some hit =>
        dsimp only
        obtain ⟨hhW, hhBel, hfvH, _, hcrH, ea, hAnnEff, hinfEff, hfvEa, _, hcrEa, hlpEa, hsimEa⟩ :=
          NbEWorkerInv.inferUnann_hit htl hinv heffLt64 hget
        have hAnnD : Annot d (expandLets st.lets e.toExpr) ea :=
          Ix.Kernel.Annot.lift_fvarBound heffProps.1 heffProps.2 hfvEa hAnnEff
        have hinfD : Infer (envAt st.taskLimit) .full d ea (expandLets st.lets hit.toExpr) :=
          Ix.Kernel.Infer.lift_fvarBound (htl.storeClosed st.taskLimit) heffProps.1 hfvEa hfvH hinfEff
        have hfrH : NbEFrame d (expandLets st.lets hit.toExpr) :=
          (rules_infer_fl htc'.envWF hinfD (annot_frame hAnnD hfrE).1).1
        exact ⟨fun ty' st' h => by
          obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
          exact ⟨hinv, .refl _, ⟨hhW, hhBel, hcrH⟩, hfrH, ea, hAnnD, hcrEa, hlpEa, hinfD, hsimEa⟩,
          fun _ h => nomatch h⟩
      | none =>
        dsimp only
        have hst := ih.inferUnannStep (natMin baseDepth effDepth) effDepth e st
          (Nat.le_trans heffProps.1 hdLe) hinv hlim he hfrEff
        cases hr1 : nbeInferUnannStep fuel taskCtx tLim lps (natMin baseDepth effDepth) effDepth e st with
        | err st1 =>
          dsimp only; obtain ⟨hi1, hs1⟩ := hst.2 st1 hr1
          exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs1⟩⟩
        | ok ty st1 =>
          dsimp only
          obtain ⟨hi1, hs1, htyOk, hfrTyEff, ea, hAnnEff, hcrEa, hlpEa, hinfEff, hsimEa⟩ := hst.1 ty st1 hr1
          have hfrEaEff : NbEFrame effDepth ea := (annot_frame hAnnEff hfrEff).1
          have hfvEa : fvarBoundDeep ea ≤ effDepth := fvarBoundDeep_le_of_wscoped hfrEaEff.1
          have hfvTy : fvarBoundDeep (expandLets st1.lets ty.toExpr) ≤ effDepth := fvarBoundDeep_le_of_wscoped hfrTyEff.1
          have heExp1 := hs1.expandEq hinv hi1 he.2.1
          have hset := NbEWorkerInv.setInferUnann hi1 (e := e) (ty := ty) (depth := effDepth) heffLt64
            ⟨he.1, htyOk.1, he.2.1.mono hs1.letsExt.countLe, htyOk.2.1,
             by rw [heExp1]; exact heffProps.2, hfvTy, nbEFrame_wscopedB hfrTyEff, hs1.limEq ▸ htyOk.2.2,
             ea, by rw [heExp1]; exact hAnnEff, hs1.limEq ▸ hinfEff, hfvEa, nbEFrame_wscopedB hfrEaEff,
             hs1.limEq ▸ hcrEa, hlpEa, fun hs' => by rw [heExp1]; exact hsimEa hs'⟩
          have hAnnD : Annot d (expandLets st.lets e.toExpr) ea :=
            Ix.Kernel.Annot.lift_fvarBound heffProps.1 heffProps.2 hfvEa hAnnEff
          have hinfD : Infer (envAt st.taskLimit) .full d ea (expandLets st1.lets ty.toExpr) :=
            Ix.Kernel.Infer.lift_fvarBound (htl.storeClosed st.taskLimit) heffProps.1 hfvEa hfvTy hinfEff
          exact ⟨fun ty' st' h => by
            obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
            exact ⟨hset.1, hs1.trans hset.2, htyOk, nbEFrame_mono heffProps.1 hfrTyEff,
              ea, hAnnD, hcrEa, hlpEa, hinfD, hsimEa⟩,
            fun _ h => nomatch h⟩
  rw [nbeInferUnann_succ]; dsimp only
  cases e with
  | bvar _ _ _ =>
    exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hinv, .refl _⟩⟩
  | fvar hh mm idx ty =>
    dsimp only
    by_cases hlt : Nat.blt idx d = true
    · rw [ite_eq_left hlt]
      have hidxLt : idx < d := nat_lt_of_blt_u hlt
      have hltBase : idx < nbeLetFVarBase := Nat.lt_of_lt_of_le hidxLt hdLe
      have hnone : st.lets.getVal? idx = none := by
        unfold NbELetStore.getVal?
        rw [ite_eq_left (show Nat.blt idx nbeLetFVarBase = true from Nat.ble_eq_true_of_le hltBase)]
      have hexpF : expandLets st.lets (HExpr.fvar hh mm idx ty).toExpr =
          .fvar idx (expandLets st.lets ty.toExpr) :=
        expandLets_fvar_of_getVal_none st.lets hnone
      have htyCr : (expandLets st.lets ty.toExpr).constsResolve (envAt st.taskLimit) = true :=
        he.2.2.1 (idx, expandLets st.lets ty.toExpr) (by rw [hexpF]; simp [Expr.fvarLeaves])
      have hinfF : Infer (envAt st.taskLimit) .full d (expandLets st.lets (HExpr.fvar hh mm idx ty).toExpr)
          (expandLets st.lets ty.toExpr) := by rw [hexpF]; exact .fvar hidxLt
      exact ⟨fun ty' st' h => by
        obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
        exact ⟨hinv, .refl _, ⟨he.1.inv_fvar, he.2.1.2, htyCr⟩, (rules_infer_fl htc'.envWF hinfF hfrE).1,
          expandLets st.lets (HExpr.fvar hh mm idx ty).toExpr, by rw [hexpF]; exact .fvar hidxLt,
          by rw [hexpF]; exact htyCr, he.2.2.2, hinfF, fun _ => rfl⟩,
        fun _ h => nomatch h⟩
    · rw [ite_eq_right hlt]
      by_cases hchk : st.lets.checkLetFVar idx d ty = true
      · rw [ite_eq_left hchk]
        obtain ⟨v, hgv, hexpF, _, _, htyCr, hvCr, hlpV, hinfF⟩ :=
          NbELetStore.checkLetFVar_sound hinv.letsInv (htl.storeClosed st.taskLimit) hchk
        have hAnnF : Annot d (expandLets st.lets (HExpr.fvar hh mm idx ty).toExpr)
            (expandLets st.lets (HExpr.fvar hh mm idx ty).toExpr) :=
          annot_refl_of_noLet_wscopedB (exprNoLet_of_infer_full hinfF) (nbEFrame_wscopedB hfrE) hfrE.2.1
        exact ⟨fun ty' st' h => by
          obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
          exact ⟨hinv, .refl _, ⟨he.1.inv_fvar, he.2.1.2, htyCr⟩, (rules_infer_fl htc'.envWF hinfF hfrE).1,
            expandLets st.lets (HExpr.fvar hh mm idx ty).toExpr, hAnnF,
            by rw [HExpr.toExpr, hexpF]; exact hvCr, by rw [HExpr.toExpr, hexpF]; exact hlpV, hinfF, fun _ => rfl⟩,
          fun _ h => nomatch h⟩
      · rw [ite_eq_right hchk]
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hinv, .refl _⟩⟩
  | sort hh mm u =>
    dsimp only
    exact ⟨fun ty' st' h => by
      obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
      refine ⟨hinv, .refl _, ⟨.sort (.succ u), by rw [HExpr.toExpr_mkSort]; trivial,
          by rw [HExpr.toExpr_mkSort, expandLets_sort]; rfl⟩,
        by rw [HExpr.toExpr_mkSort, expandLets_sort]; exact nbEFrame_of_not_hasFvar rfl rfl,
        .sort u, by rw [HExpr.toExpr, expandLets_sort]; exact .sort, rfl, he.2.2.2,
        by rw [HExpr.toExpr_mkSort, expandLets_sort]; exact .sort, fun _ => rfl⟩,
      fun _ h => nomatch h⟩
  | const hh mm n us =>
    dsimp only
    cases hfs : taskCtx.findSlot? n with
    | none =>
      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hinv, .refl _⟩⟩
    | some pair =>
      rcases pair with ⟨slot, ci⟩; dsimp only
      by_cases hbad : (!Nat.ble slot.toNat tLim || ci.isTowerEntry) = true
      · rw [ite_eq_left hbad]
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hinv, .refl _⟩⟩
      · rw [ite_eq_right hbad]
        have hbadF : (!Nat.ble slot.toNat tLim || ci.isTowerEntry) = false := Bool.eq_false_iff.mpr hbad
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hbadF
        have hle := Nat.le_of_ble_eq_true hbadF.1
        obtain ⟨hfind, hciW⟩ := htc'.findSlot_of_le_limit hfs hle
        have htow : ci.toConstInfo.isTowerEntry = false := by cases ci <;> exact hbadF.2
        by_cases hlen : Nat.beq us.length ci.toConstantVal.levelParams.length = true
        · rw [ite_eq_left hlen]
          have hlenEq : us.length = ci.toConstantVal.levelParams.length := Nat.eq_of_beq_eq_true hlen
          have hct := nbeConstTyAt_spec (us := us) htl htc' hinv hfs hbadF.2 hfind hciW
          cases hr1 : nbeConstTyAt slot ci.toConstantVal us st with
          | mk ty st1 =>
            rw [hr1] at hct; dsimp only at hct ⊢
            obtain ⟨htyW, htyNo, htyTo, htyCr0, _, hi1, hs1⟩ := hct
            have htyExp : expandLets st1.lets ty.toExpr = ty.toExpr :=
              expandLets_of_hHasNoLetFVar st1.lets htyW htyNo
            have hinfC : Infer (envAt st.taskLimit) .full d (.const n us) (expandLets st1.lets ty.toExpr) := by
              rw [htyExp, htyTo]
              have hcvEq : ci.toConstantVal.toConstantVal = ci.toConstInfo.toConstantVal := by cases ci <;> rfl
              have hlpEq : ci.toConstantVal.levelParams = ci.toConstInfo.toConstantVal.levelParams := by
                rw [← hcvEq]; rfl
              have htyEq : ci.toConstantVal.type.toExpr = ci.toConstInfo.toConstantVal.type := by
                rw [← hcvEq]; rfl
              rw [hlpEq, htyEq]; exact .const hfind htow (hlpEq ▸ hlenEq)
            have hcrTy : (expandLets st1.lets ty.toExpr).constsResolve (envAt st.taskLimit) = true := by
              rw [htyExp]; exact htyCr0
            exact ⟨fun ty' st' h => by
              obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
              exact ⟨hi1, hs1.toStateStep, ⟨htyW, (letsBelow_zero_of_hHasNoLetFVar htyW htyNo).mono (Nat.zero_le _), hcrTy⟩,
                (rules_infer_fl htc'.envWF hinfC (nbEFrame_of_not_hasFvar rfl rfl)).1,
                .const n us, by rw [HExpr.toExpr, expandLets_const]; exact .const,
                by simp only [Expr.constsResolve, hfind]; rfl, he.2.2.2, hinfC, fun _ => rfl⟩,
              fun _ h => nomatch h⟩
        · rw [ite_eq_right hlen]
          exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hinv, .refl _⟩⟩
  | lit hh mm l =>
    cases l with
    | natVal n =>
      dsimp only
      by_cases hnat : taskCtx.hasNat = true
      · rw [ite_eq_left hnat]
        have hsup : Ix.Kernel.natLitSupported (envAt st.taskLimit) = true :=
          htc'.agree.caps.1 ▸ hnat
        have hnatR := Ix.Kernel.constsResolve_natLit_of_supported hsup
        exact ⟨fun ty' st' h => by
          obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
          refine ⟨hinv, .refl _, ⟨.const natName [], by rw [HExpr.toExpr_mkConst]; trivial,
              by rw [HExpr.toExpr_mkConst, expandLets_const]; simp [Expr.constsResolve, hnatR.1]⟩,
            by rw [HExpr.toExpr_mkConst, expandLets_const]; exact nbEFrame_of_not_hasFvar rfl rfl,
            .lit (.natVal n), by rw [HExpr.toExpr, expandLets_lit]; exact .lit,
            by simp [Expr.constsResolve, hnatR.1, hnatR.2.1, hnatR.2.2], rfl,
            by rw [HExpr.toExpr_mkConst, expandLets_const]; exact .natLit hsup, fun _ => rfl⟩,
          fun _ h => nomatch h⟩
      · rw [ite_eq_right hnat]
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hinv, .refl _⟩⟩
    | strVal s =>
      dsimp only
      by_cases hstr : taskCtx.hasStr = true
      · rw [ite_eq_left hstr]
        have hsup : Ix.Kernel.strLitSupported (envAt st.taskLimit) = true :=
          htc'.agree.caps.2.1 ▸ hstr
        have hstrR := Ix.Kernel.constsResolve_strLit_of_supported hsup
        have hnatR := Ix.Kernel.constsResolve_natLit_of_supported hstrR.1
        exact ⟨fun ty' st' h => by
          obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
          refine ⟨hinv, .refl _, ⟨.const stringName [], by rw [HExpr.toExpr_mkConst]; trivial,
              by rw [HExpr.toExpr_mkConst, expandLets_const]; simp [Expr.constsResolve, hstrR.2.1]⟩,
            by rw [HExpr.toExpr_mkConst, expandLets_const]; exact nbEFrame_of_not_hasFvar rfl rfl,
            .lit (.strVal s), by rw [HExpr.toExpr, expandLets_lit]; exact .lit,
            by simp [Expr.constsResolve, hnatR.1, hnatR.2.1, hnatR.2.2,
                     hstrR.2.1, hstrR.2.2.1, hstrR.2.2.2.1, hstrR.2.2.2.2.1,
                     hstrR.2.2.2.2.2.1, hstrR.2.2.2.2.2.2.1, hstrR.2.2.2.2.2.2.2], rfl,
            by rw [HExpr.toExpr_mkConst, expandLets_const]; exact .strLit hsup, fun _ => rfl⟩,
          fun _ h => nomatch h⟩
      · rw [ite_eq_right hstr]
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hinv, .refl _⟩⟩
  | app _ _ _ _ | lam _ _ _ _ _ | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | proj _ _ _ _ _ => exact hcompound

/-! ### 5. `nbeInferUnannStep` -/

private theorem nbeInferUnannStep_succ (ctx : FinalHEnv .anon) (tLim : Nat) (lps : List LevelParam)
    (baseDepth depth : Nat) (e : HExpr .anon) (st : NbEWorkerState) :
    nbeInferUnannStep (fuel + 1) ctx tLim lps baseDepth depth e st =
    match e with
    | .app _ _ _ _ =>
      let sp := hCollectAppSpineAcc e []
      match nbeInferUnann fuel ctx tLim lps baseDepth depth sp.fn st with
      | .err st1 => .err st1
      | .ok tf st1 =>
        nbeInferUnannAppSpine fuel ctx tLim lps baseDepth depth tf [] sp.args st1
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
                nbeInferUnann fuel ctx tLim lps baseDepth depth bOpen st6
              else
                let letFv := HExpr.mkFVar letIdx tv
                let ⟨bOpen, st6⟩ := st5.inst1S b letFv 0
                nbeInferUnann fuel ctx tLim lps baseDepth depth bOpen st6
    | .forallE _ _ _ _ _ =>
      match nbeInferUnannForallTele fuel ctx tLim lps baseDepth depth e [] st with
      | .err st1 => .err st1
      | .ok u _ st1 => .ok (HExpr.mkSort u) st1
    | .lam _ _ _ _ _ =>
      match nbeInferUnannLamTele fuel ctx tLim lps baseDepth depth 0 e [] st with
      | .err st1 => .err st1
      | .ok tyOut _ st1 => .ok tyOut st1
    | .proj _ _ sn i pe =>
      if !ctx.hasAt tLim sn then .err st
      else
        let peStep : NbEAnnotInferRes :=
          if !HExpr.hasBLP pe && !HExpr.hasLet pe then
            match nbeInferUnann fuel ctx tLim lps baseDepth depth pe st with
            | .err st1 => .err st1
            | .ok tpe st1 => .ok pe tpe st1
          else nbeAnnotInferUnann fuel ctx tLim lps baseDepth depth pe st
        match peStep with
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
                  nbeProjEntryTypeAtClosedRevS entry hd.levels sp.argsRev pe' st2
                else .err st2
              | none => .err st2
    | _ => nbeInferUnann fuel ctx tLim lps baseDepth depth e st := rfl

theorem step_nbeInferUnannStep
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (ih : NbEUnannSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ baseDepth d e st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st → st.taskLimit = UInt32.ofNat tLim →
      NbEUnannInOk (envAt st.taskLimit) lps st.lets e →
      NbEFrame d (expandLets st.lets e.toExpr) →
      (∀ ty st', nbeInferUnannStep (fuel + 1) taskCtx tLim lps baseDepth d e st = .ok ty st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
        NbEExprOk (envAt st.taskLimit) st'.lets ty ∧
        NbEFrame d (expandLets st'.lets ty.toExpr) ∧
        ∃ ea, Annot d (expandLets st.lets e.toExpr) ea ∧
          ea.constsResolve (envAt st.taskLimit) = true ∧
          ea.allLevelParamsDefined lps = true ∧
          Infer (envAt st.taskLimit) .full d ea (expandLets st'.lets ty.toExpr) ∧
          (exprHasBLP e.toExpr = false ∧ (exprMetaFO e.toExpr).hasLet = false →
            ea = expandLets st.lets e.toExpr)) ∧
      (∀ st', nbeInferUnannStep (fuel + 1) taskCtx tLim lps baseDepth d e st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st') := by
  intro baseDepth d e st hdLe hinv hlim he hfrE
  have htc' := htc st hlim
  rw [nbeInferUnannStep_succ]; dsimp only
  cases e with
  | app hh mm f a =>
    dsimp only
    let eApp := HExpr.app hh mm f a
    have hspSpec : Expr.mkAppN (hCollectAppSpineAcc eApp []).fn.toExpr
        ((hCollectAppSpineAcc eApp []).args.map HExpr.toExpr) = eApp.toExpr := by
      have hs := hCollectAppSpineAcc_spec he.1 (acc := []) (fun _ hx => nomatch hx)
      rw [hs.2.2.1, hs.2.2.2, List.map_nil, List.append_nil]
      exact expr_mkAppN_getApp eApp.toExpr
    have hspIn := hCollectAppSpineAcc_unannInOk (acc := []) he (fun _ hm => nomatch hm)
    have hspExp : expandLets st.lets eApp.toExpr =
        Expr.mkAppN (expandLets st.lets (hCollectAppSpineAcc eApp []).fn.toExpr)
          ((hCollectAppSpineAcc eApp []).args.map (fun x => expandLets st.lets x.toExpr)) := by
      rw [← hspSpec, expandLets_mkAppN, List.map_map]; rfl
    have hfrSp := nbEFrame_mkAppN_inv (hspExp ▸ hfrE)
    have hinfFn := ih.inferUnann baseDepth d (hCollectAppSpineAcc eApp []).fn st hdLe hinv hlim hspIn.1 hfrSp.1
    cases hr1 : nbeInferUnann fuel taskCtx tLim lps baseDepth d (hCollectAppSpineAcc eApp []).fn st with
    | err st1 =>
      dsimp only; obtain ⟨hi1, hs1⟩ := hinfFn.2 st1 hr1
      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs1⟩⟩
    | ok tf st1 =>
      dsimp only
      obtain ⟨hi1, hs1, htfOk, _, fnEA, hAnnFn, hcrFn, hlpFn, hinfFnEA, hsimFn⟩ := hinfFn.1 tf st1 hr1
      have hargs1 : ∀ x ∈ (hCollectAppSpineAcc eApp []).args,
          NbEUnannInOk (envAt st1.taskLimit) lps st1.lets x ∧ NbEFrame d (expandLets st1.lets x.toExpr) :=
        fun x hx => ⟨hs1.unannInOk hinv hi1 (hspIn.2 x hx),
          by rw [hs1.expandEq hinv hi1 (hspIn.2 x hx).2.1]
             exact hfrSp.2 _ (List.mem_map_of_mem hx)⟩
      have hsp := ih.inferUnannAppSpine baseDepth d
        (expandLets st.lets (hCollectAppSpineAcc eApp []).fn.toExpr) fnEA tf []
        (hCollectAppSpineAcc eApp []).args st1 hdLe hi1 (hs1.limEq.trans hlim)
        (hs1.limEq ▸ htfOk) (fun _ hm => nomatch hm) hargs1
        hfrSp.1 hAnnFn (hs1.limEq ▸ hcrFn) hlpFn
        (by simp only [List.map_nil, Expr.instantiateList_nil, hs1.limEq]
            exact ⟨expandLets st1.lets tf.toExpr, hinfFnEA, .refl, fun _ => rfl⟩)
      refine ⟨fun ty st' h => ?_, fun st' h => let r := hsp.2 st' h; ⟨r.1, hs1.trans r.2⟩⟩
      obtain ⟨hi2, hs2, htyOk, hfrTy, argsEA, hrelArgs, hinfApp⟩ := hsp.1 ty st' h
      rw [hs1.limEq] at htyOk hinfApp
      have hAnnArgs : ListRel (Annot d)
          ((hCollectAppSpineAcc eApp []).args.map (fun x => expandLets st.lets x.toExpr)) argsEA := by
        have hgo : ∀ {as : List (HExpr .anon)} {eas : List (Expr .anon)},
            (∀ x ∈ as, x.toExpr.letsBelow st.lets.count.toNat) →
            ListRel (fun x ea => Annot d (expandLets st1.lets x.toExpr) ea ∧
              ea.constsResolve (envAt st1.taskLimit) = true ∧ ea.allLevelParamsDefined lps = true ∧
              (exprHasBLP x.toExpr = false ∧ (exprMetaFO x.toExpr).hasLet = false →
                ea = expandLets st1.lets x.toExpr)) as eas →
            ListRel (Annot d) (as.map (fun x => expandLets st.lets x.toExpr)) eas := by
          intro as eas hbel hr; induction hr with
          | nil => exact .nil
          | cons h1 _ ihR =>
            exact .cons (by dsimp only; rw [← hs1.expandEq hinv hi1 (hbel _ (List.mem_cons_self ..))]; exact h1.1)
              (ihR (fun x hx => hbel x (List.mem_cons_of_mem _ hx)))
        exact hgo (fun x hx => (hspIn.2 x hx).2.1) hrelArgs
      have hcrArgs : ∀ ea ∈ argsEA, ea.constsResolve (envAt st.taskLimit) = true := by
        have hgo : ∀ {as : List (HExpr .anon)} {eas : List (Expr .anon)},
            ListRel (fun x ea => Annot d (expandLets st1.lets x.toExpr) ea ∧
              ea.constsResolve (envAt st1.taskLimit) = true ∧ ea.allLevelParamsDefined lps = true ∧
              (exprHasBLP x.toExpr = false ∧ (exprMetaFO x.toExpr).hasLet = false →
                ea = expandLets st1.lets x.toExpr)) as eas →
            ∀ ea ∈ eas, ea.constsResolve (envAt st.taskLimit) = true := by
          intro as eas hr; induction hr with
          | nil => intro _ hm; exact nomatch hm
          | cons h1 _ ihR =>
            intro x hx; rcases List.mem_cons.mp hx with rfl | hm
            · exact hs1.limEq ▸ h1.2.1
            · exact ihR x hm
        exact hgo hrelArgs
      have hlpArgs : ∀ ea ∈ argsEA, ea.allLevelParamsDefined lps = true := by
        have hgo : ∀ {as : List (HExpr .anon)} {eas : List (Expr .anon)},
            ListRel (fun x ea => Annot d (expandLets st1.lets x.toExpr) ea ∧
              ea.constsResolve (envAt st1.taskLimit) = true ∧ ea.allLevelParamsDefined lps = true ∧
              (exprHasBLP x.toExpr = false ∧ (exprMetaFO x.toExpr).hasLet = false →
                ea = expandLets st1.lets x.toExpr)) as eas →
            ∀ ea ∈ eas, ea.allLevelParamsDefined lps = true := by
          intro as eas hr; induction hr with
          | nil => intro _ hm; exact nomatch hm
          | cons h1 _ ihR =>
            intro x hx; rcases List.mem_cons.mp hx with rfl | hm
            · exact h1.2.2.1
            · exact ihR x hm
        exact hgo hrelArgs
      refine ⟨hi2, hs1.trans hs2, htyOk, hfrTy, Expr.mkAppN fnEA argsEA,
        by rw [hspExp]; exact annot_mkAppN hAnnArgs hAnnFn,
        constsResolve_mkAppN argsEA fnEA hcrFn hcrArgs, allLevelParamsDefined_mkAppN hlpFn hlpArgs, hinfApp, ?_⟩
      rintro ⟨hblp, hlet⟩
      rw [← hspSpec] at hblp hlet
      obtain ⟨hbf, hba⟩ := exprHasBLP_mkAppN_inv hblp
      obtain ⟨hlf, hla⟩ := hasLet_mkAppN_inv hlet
      have hfnEq := hsimFn ⟨hbf, hlf⟩
      have hargsEq : argsEA = (hCollectAppSpineAcc eApp []).args.map (fun x => expandLets st.lets x.toExpr) := by
        have hgo : ∀ {as : List (HExpr .anon)} {eas : List (Expr .anon)},
            (∀ x ∈ as, x.toExpr.letsBelow st.lets.count.toNat) →
            (∀ x ∈ as, exprHasBLP x.toExpr = false ∧ (exprMetaFO x.toExpr).hasLet = false) →
            ListRel (fun x ea => Annot d (expandLets st1.lets x.toExpr) ea ∧
              ea.constsResolve (envAt st1.taskLimit) = true ∧ ea.allLevelParamsDefined lps = true ∧
              (exprHasBLP x.toExpr = false ∧ (exprMetaFO x.toExpr).hasLet = false →
                ea = expandLets st1.lets x.toExpr)) as eas →
            eas = as.map (fun x => expandLets st.lets x.toExpr) := by
          intro as eas hbel hs' hr; induction hr with
          | nil => rfl
          | cons h1 _ ihR =>
            simp only [List.map_cons]; congr 1
            · rw [h1.2.2.2 (hs' _ (List.mem_cons_self ..)), hs1.expandEq hinv hi1 (hbel _ (List.mem_cons_self ..))]
            · exact ihR (fun x hx => hbel x (List.mem_cons_of_mem _ hx))
                        (fun x hx => hs' x (List.mem_cons_of_mem _ hx))
        exact hgo (fun x hx => (hspIn.2 x hx).2.1)
          (fun x hx => ⟨hba _ (List.mem_map_of_mem hx), hla _ (List.mem_map_of_mem hx)⟩) hrelArgs
      rw [hspExp, hfnEq, hargsEq]
  | letE hh mm ty v b lm =>
    dsimp only
    exact nbeUnann_letE_prep htl htc ih NbEExprRes.err
      (fun bOpen st6 => nbeInferUnann fuel taskCtx tLim lps baseDepth d bOpen st6)
      (fun r =>
        (∀ ty' st', r = .ok ty' st' →
          NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
          NbEExprOk (envAt st.taskLimit) st'.lets ty' ∧
          NbEFrame d (expandLets st'.lets ty'.toExpr) ∧
          ∃ ea, Annot d (expandLets st.lets (HExpr.letE hh mm ty v b lm).toExpr) ea ∧
            ea.constsResolve (envAt st.taskLimit) = true ∧
            ea.allLevelParamsDefined lps = true ∧
            Infer (envAt st.taskLimit) .full d ea (expandLets st'.lets ty'.toExpr) ∧
            (exprHasBLP (HExpr.letE hh mm ty v b lm).toExpr = false ∧
              (exprMetaFO (HExpr.letE hh mm ty v b lm).toExpr).hasLet = false →
              ea = expandLets st.lets (HExpr.letE hh mm ty v b lm).toExpr)) ∧
        (∀ st', r = .err st' → NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st'))
      hdLe hinv hlim he hfrE
      (fun st' hi' hs' => ⟨(fun _ _ h => nomatch h), fun st'' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi', hs'⟩⟩)
      (fun bOpen st6 vExp hi6 hs06 hboIn hfrBo hAnnV hboExp => by
        have hinfB := ih.inferUnann baseDepth d bOpen st6 hdLe hi6 (hs06.limEq.trans hlim) hboIn hfrBo
        refine ⟨fun ty' st' h => ?_, fun st' h => let r := hinfB.2 st' h; ⟨r.1, hs06.trans r.2⟩⟩
        obtain ⟨hi', hs', hty'Ok, hfrTy', ea, hAnnB, hcrEa, hlpEa, hinfEa, _⟩ := hinfB.1 ty' st' h
        rw [hs06.limEq] at hty'Ok hcrEa hinfEa; rw [hboExp] at hAnnB
        exact ⟨hi', hs06.trans hs', hty'Ok, hfrTy', ea,
          by rw [HExpr.toExpr, expandLets_letE]; exact .letE' hAnnV hAnnB,
          hcrEa, hlpEa, hinfEa, fun h => nomatch h.1⟩)
  | forallE hh mm ty b mb =>
    dsimp only
    have hft := ih.inferUnannForallTele baseDepth d (.forallE hh mm ty b mb) [] st hdLe hinv hlim
      he.1 he.2.1 (fun _ hm => nomatch hm)
      (by simp only [List.map_nil, Expr.instantiateList_nil]; exact hfrE)
      (by simp only [List.map_nil, Expr.instantiateList_nil]; exact he.2.2.1)
      (by simp only [List.map_nil, Expr.instantiateList_nil]; exact he.2.2.2)
    cases hr1 : nbeInferUnannForallTele fuel taskCtx tLim lps baseDepth d (.forallE hh mm ty b mb) [] st with
    | err st1 =>
      dsimp only; obtain ⟨hi1, hs1⟩ := hft.2 st1 hr1
      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs1⟩⟩
    | ok u pv st1 =>
      dsimp only
      obtain ⟨hi1, hs1, _, _, ea, s, hAnn, hcrEa, hlpEa, hinfEa, hredS⟩ := hft.1 u pv st1 hr1
      simp only [List.map_nil, Expr.instantiateList_nil] at hAnn
      have hsortEq : s = .sort u := by
        cases hAnn with
        | forallE _ _ =>
          obtain ⟨_, u1, _, v1, _, _, _, _, _, rfl⟩ := Ix.Kernel.Rules.Infer.forallE_inv hinfEa
          exact congrArg Expr.sort (Ix.Kernel.Rules.Red.sort_eq hredS).symm
      rw [hsortEq] at hinfEa
      exact ⟨fun ty' st' h => by
        obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
        exact ⟨hi1, hs1, ⟨.sort u, by rw [HExpr.toExpr_mkSort]; trivial,
            by rw [HExpr.toExpr_mkSort, expandLets_sort]; rfl⟩,
          by rw [HExpr.toExpr_mkSort, expandLets_sort]; exact nbEFrame_of_not_hasFvar rfl rfl,
          ea, hAnn, hcrEa, hlpEa, by rw [HExpr.toExpr_mkSort, expandLets_sort]; exact hinfEa,
          fun h => nomatch h.1⟩,
        fun _ h => nomatch h⟩
  | lam hh mm ty b mb =>
    dsimp only
    have hlt := ih.inferUnannLamTele baseDepth d 0 (.lam hh mm ty b mb) [] st (by omega) hinv hlim
      he.1 he.2.1 trivial rfl (fun _ hm => nomatch hm)
      (by simp only [Nat.add_zero, List.map_nil, Expr.instantiateList_nil]; exact hfrE)
      (by simp only [List.map_nil, Expr.instantiateList_nil]; exact he.2.2.1)
      (by simp only [List.map_nil, Expr.instantiateList_nil]; exact he.2.2.2)
    cases hr1 : nbeInferUnannLamTele fuel taskCtx tLim lps baseDepth d 0 (.lam hh mm ty b mb) [] st with
    | err st1 =>
      dsimp only; obtain ⟨hi1, hs1⟩ := hlt.2 st1 hr1
      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs1⟩⟩
    | ok tyOut pw st1 =>
      dsimp only
      obtain ⟨hi1, hs1, htyOk, _, _, ea, tyOutE, hAnn, hcrEa, hlpEa, _, hinfEa, htyEq⟩ := hlt.1 tyOut pw st1 hr1
      simp only [Nat.add_zero, List.map_nil, Expr.instantiateList_nil, abstractRange_zero] at hAnn hinfEa htyEq
      have hfrTy : NbEFrame d (expandLets st1.lets tyOut.toExpr) := by
        rw [htyEq]; exact (rules_infer_fl htc'.envWF hinfEa (annot_frame hAnn hfrE).1).1
      exact ⟨fun ty' st' h => by
        obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
        exact ⟨hi1, hs1, htyOk, hfrTy, ea, hAnn, hcrEa, hlpEa, by rw [htyEq]; exact hinfEa,
          fun h => nomatch h.1⟩,
        fun _ h => nomatch h⟩
  | proj hh mm sn i pe =>
    dsimp only
    by_cases hhas : (!taskCtx.hasAt tLim sn) = true
    · rw [ite_eq_left hhas]
      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hinv, .refl _⟩⟩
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
      have hpeStep :
          let peStep : NbEAnnotInferRes :=
            if !HExpr.hasBLP pe && !HExpr.hasLet pe then
              match nbeInferUnann fuel taskCtx tLim lps baseDepth d pe st with
              | .err st1 => .err st1
              | .ok tpe st1 => .ok pe tpe st1
            else nbeAnnotInferUnann fuel taskCtx tLim lps baseDepth d pe st
          (∀ pe' tpe st1, peStep = .ok pe' tpe st1 →
            NbEWorkerInv ctxF envAt lps st1 ∧ NbEStateStep st st1 ∧
            NbEExprOk (envAt st.taskLimit) st1.lets pe' ∧
            NbEExprOk (envAt st.taskLimit) st1.lets tpe ∧
            NbEFrame d (expandLets st1.lets pe'.toExpr) ∧
            NbEFrame d (expandLets st1.lets tpe.toExpr) ∧
            Annot d (expandLets st.lets pe.toExpr) (expandLets st1.lets pe'.toExpr) ∧
            (expandLets st1.lets pe'.toExpr).allLevelParamsDefined lps = true ∧
            Infer (envAt st.taskLimit) .full d (expandLets st1.lets pe'.toExpr) (expandLets st1.lets tpe.toExpr)) ∧
          (∀ st1, peStep = .err st1 → NbEWorkerInv ctxF envAt lps st1 ∧ NbEStateStep st st1) := by
        dsimp only
        by_cases hps : (!HExpr.hasBLP pe && !HExpr.hasLet pe) = true
        · rw [ite_eq_left hps]
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hps
          have hblpF : exprHasBLP pe.toExpr = false := by rw [← hpeIn.1.hasBLP_eq]; exact hps.1
          have hletF : (exprMetaFO pe.toExpr).hasLet = false := by rw [← hpeIn.1.hasLet_eq]; exact hps.2
          have hinfP := ih.inferUnann baseDepth d pe st hdLe hinv hlim hpeIn hfrPe
          cases hr1 : nbeInferUnann fuel taskCtx tLim lps baseDepth d pe st with
          | err st1 =>
            dsimp only; obtain ⟨hi1, hs1⟩ := hinfP.2 st1 hr1
            exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbEAnnotInferRes.err.inj h; exact ⟨hi1, hs1⟩⟩
          | ok tpe st1 =>
            dsimp only; obtain ⟨hi1, hs1, htpeOk, hfrTpe, eaPe, hAnnPe, hcrPe, hlpPe, hinfPe, hsimPe⟩ := hinfP.1 tpe st1 hr1
            have heaEq : eaPe = expandLets st.lets pe.toExpr := hsimPe ⟨hblpF, hletF⟩
            have hpeExp1 := hs1.expandEq hinv hi1 hpeIn.2.1
            rw [heaEq] at hAnnPe hcrPe hlpPe hinfPe
            exact ⟨fun pe' tpe' st' h => by
              obtain ⟨rfl, rfl, rfl⟩ := NbEAnnotInferRes.ok.inj h
              exact ⟨hi1, hs1, ⟨hpeIn.1, hpeIn.2.1.mono hs1.letsExt.countLe, by rw [hpeExp1]; exact hcrPe⟩,
                htpeOk, by rw [hpeExp1]; exact hfrPe, hfrTpe, by rw [hpeExp1]; exact hAnnPe,
                by rw [hpeExp1]; exact hlpPe, by rw [hpeExp1]; exact hinfPe⟩,
              fun _ h => nomatch h⟩
        · rw [ite_eq_right hps]
          have han := ih.annotInferUnann baseDepth d pe st hdLe hinv hlim hpeIn hfrPe
          exact ⟨fun pe' tpe st1 h => let r := han.1 pe' tpe st1 h; ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1,
            r.2.2.2.2.2.1, r.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.1⟩, han.2⟩
      cases hr1 : (if !HExpr.hasBLP pe && !HExpr.hasLet pe then
          match nbeInferUnann fuel taskCtx tLim lps baseDepth d pe st with
          | .err st1 => .err st1
          | .ok tpe st1 => .ok pe tpe st1
        else nbeAnnotInferUnann fuel taskCtx tLim lps baseDepth d pe st) with
      | err st1 =>
        dsimp only; obtain ⟨hi1, hs1⟩ := hpeStep.2 st1 hr1
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs1⟩⟩
      | ok pe' tpe st1 =>
        dsimp only
        obtain ⟨hi1, hs1, hpe'Ok, htpeOk, hfrPe', hfrTpe, hAnnPe, hlpPe', hinfPe⟩ := hpeStep.1 pe' tpe st1 hr1
        have hw := nbeWhnf_sound (fuel := fuel) htl htc hdLe hi1 (hs1.limEq.trans hlim)
          (hs1.limEq ▸ htpeOk) (nbEFrame_wscopedB hfrTpe)
        cases hr2 : nbeWhnf fuel taskCtx d tpe st1 with
        | err st2 =>
          dsimp only; obtain ⟨hi2, hs2⟩ := hw.2 st2 hr2
          exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi2, hs1.trans hs2.toStateStep⟩⟩
        | ok te st2 =>
          dsimp only; obtain ⟨hi2, hs2, hteOk, _, hredTe⟩ := hw.1 te st2 hr2
          have hs02 := hs1.trans hs2.toStateStep
          rw [hs1.limEq] at hredTe
          have hspOk := hCollectAppSpineRev_exprOk (hs1.limEq ▸ hteOk)
          have hspSpec := hCollectAppSpineRev_spec hteOk.1
          have hspMk := expandLets_eq_mkAppN_spineRev st1.lets hteOk.1
          have hteFr : NbEFrame d (expandLets st1.lets te.toExpr) := (rules_red_fl htc'.envWF hredTe hfrTpe).1
          have hspWs := wscopedB_mkAppN_inv (hspMk ▸ nbEFrame_wscopedB hteFr)
          cases hhd : hExprAsConst? (hCollectAppSpineRev te).fn with
          | none =>
            exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi2, hs02⟩⟩
          | some hd =>
            dsimp only
            have hfnRaw : (hCollectAppSpineRev te).fn.toExpr = .const hd.name hd.levels := hExprAsConst?_eq_some_u hhd
            cases hfp : taskCtx.findProj? hd.name i with
            | none =>
              exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi2, hs02⟩⟩
            | some entry =>
              dsimp only
              by_cases hok : (keyEqArr hd.name sn && Nat.beq (hCollectAppSpineRev te).argsRev.length entry.numParams &&
                  Nat.beq hd.levels.length entry.levelParams.length && entry.fireOk hd.levels) = true
              · rw [ite_eq_left hok]
                simp only [Bool.and_eq_true] at hok
                obtain ⟨⟨⟨hsnEq0, halen0⟩, hulen0⟩, hfire0⟩ := hok
                have hnameEq : hd.name = sn := keyEqArr_sound hsnEq0
                have hlenArgs : (hCollectAppSpineRev te).argsRev.length = entry.numParams := Nat.eq_of_beq_eq_true halen0
                have hlenLvls : hd.levels.length = entry.levelParams.length := Nat.eq_of_beq_eq_true hulen0
                have hfire : Ix.Kernel.Rules.FireSem entry.toProjEntry hd.levels :=
                  Ix.Kernel.HProjEntry.fireOk_sound hfire0
                have hfpE : (envAt st.taskLimit).findProj? sn i = some entry.toProjEntry := by
                  have h1 := htc'.agree.findProj_of_isSome i hsnRes
                  have hfp' : taskCtx.findProj? sn i = some entry := hnameEq ▸ hfp
                  rw [hfp'] at h1; exact h1.symm
                have hga := expandLets_getApp_of_nonLetFn st1.lets te.toExpr
                  (fun _ _ hfv => by rw [← hspSpec.2.2.1, hfnRaw] at hfv; exact nomatch hfv)
                have hteFn : (expandLets st1.lets te.toExpr).getAppFn = .const sn hd.levels := by
                  rw [hga.1, ← hspSpec.2.2.1, hfnRaw, expandLets_const, hnameEq]
                have hargsE : (hCollectAppSpineRev te).argsRev.reverse.map (fun a => expandLets st1.lets a.toExpr) =
                    (expandLets st1.lets te.toExpr).getAppArgs := by
                  have h1 : (hCollectAppSpineRev te).argsRev.map (fun a => expandLets st1.lets a.toExpr) =
                      ((hCollectAppSpineRev te).argsRev.map HExpr.toExpr).map (expandLets st1.lets) := by
                    rw [List.map_map]; rfl
                  rw [hga.2, List.map_reverse, h1, hspSpec.2.2.2, ← List.map_reverse, List.reverse_reverse]
                have halenE : (expandLets st1.lets te.toExpr).getAppArgs.length = entry.numParams := by
                  rw [← hargsE, List.length_map, List.length_reverse]; exact hlenArgs
                have hbodyWf : entry.body.Wf := htc'.agree.findProj_wf hsnRes (hnameEq ▸ hfp)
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
                exact ⟨fun out st' h => by
                  obtain ⟨hoOk0, _, hto0, hi3, hs3⟩ := hproj.1 out st' h
                  have hto := hs2.letsEq ▸ hto0
                  have hinfProj : Infer (envAt st.taskLimit) .full d
                      (.proj sn i (expandLets st1.lets pe'.toExpr)) (expandLets st'.lets out.toExpr) := by
                    rw [hs3.letsEq, hs2.letsEq, hto, hargsE]
                    exact .proj hinfPe hredTe hteFn hfpE halenE hlenLvls hfire
                  have hAnnProj : Annot d (expandLets st.lets (HExpr.proj hh mm sn i pe).toExpr)
                      (.proj sn i (expandLets st1.lets pe'.toExpr)) := by
                    rw [HExpr.toExpr, expandLets_proj]; exact .proj hAnnPe
                  have hfrProj : NbEFrame d (.proj sn i (expandLets st1.lets pe'.toExpr)) :=
                    (annot_frame hAnnProj hfrE).1
                  exact ⟨hi3, hs02.trans hs3.toStateStep,
                    hs02.limEq ▸ hs3.letsEq ▸ hoOk0,
                    (rules_infer_fl htc'.envWF hinfProj hfrProj).1,
                    .proj sn i (expandLets st1.lets pe'.toExpr), hAnnProj,
                    by simp only [Expr.constsResolve, Bool.and_eq_true]; exact ⟨hsnRes, hpe'Ok.2.2⟩,
                    hlpPe', hinfProj, fun h => nomatch h.1⟩,
                  fun st' h => by obtain ⟨hi3, hs3⟩ := hproj.2 st' h; exact ⟨hi3, hs02.trans hs3.toStateStep⟩⟩
              · rw [ite_eq_right hok]
                exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi2, hs02⟩⟩
  | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | lit _ _ _ =>
    exact ih.inferUnann baseDepth d _ st hdLe hinv hlim he hfrE

/-! ### 6. `nbeInferUnannForallTele` -/

private theorem nbeInferUnannForallTele_succ (ctx : FinalHEnv .anon) (tLim : Nat) (lps : List LevelParam)
    (baseDepth depth : Nat) (e : HExpr .anon) (fvsRev : List (HExpr .anon)) (st : NbEWorkerState) :
    nbeInferUnannForallTele (fuel + 1) ctx tLim lps baseDepth depth e fvsRev st =
    match e with
    | .forallE _ _ ty body _ =>
      if !Nat.blt depth nbeLetFVarBase then .err st
      else
        let ⟨tyOpen, st0⟩ := st.instListClosedS ty fvsRev 0
        match nbeAnnotInferUnann fuel ctx tLim lps baseDepth depth tyOpen st0 with
        | .err st1 => .err st1
        | .ok ty' sty st1 =>
          let (uOpt, st2) := nbeEnsureSort fuel ctx depth sty st1
          match uOpt with
          | none => .err st2
          | some u =>
            let ⟨fv, st2a⟩ := st2.internFVarS depth ty'
            match nbeInferUnannForallTele fuel ctx tLim lps baseDepth (depth + 1) body (fv :: fvsRev) st2a with
            | .err st3 => .err st3
            | .ok v pv st3 => .ok (.imax u v) pv st3
    | _ =>
      let ⟨eOpen, st0⟩ := st.instListClosedS e fvsRev 0
      match nbeInferUnann fuel ctx tLim lps baseDepth depth eOpen st0 with
      | .err st1 => .err st1
      | .ok sb st1 =>
        let (vOpt, st2) := nbeEnsureSort fuel ctx depth sb st1
        match vOpt with
        | none => .err st2
        | some v =>
          let pv := Level.zeronessOf v
          if pwParamsDefinedFO lps pv then .ok v pv st2 else .err st2 := rfl

theorem step_nbeInferUnannForallTele
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (ih : NbEUnannSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ baseDepth d e fvsRev st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st → st.taskLimit = UInt32.ofNat tLim →
      e.Wf → e.toExpr.letsBelow st.lets.count.toNat →
      (∀ s ∈ fvsRev, NbEExprOk (envAt st.taskLimit) st.lets s ∧
        NbEFrame d (expandLets st.lets s.toExpr) ∧ s.toExpr.bvarBound = 0) →
      let eOpen := (expandLets st.lets e.toExpr).instantiateList
        (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 0
      NbEFrame d eOpen →
      NbEFVarTypesRes (envAt st.taskLimit) eOpen →
      eOpen.allLevelParamsDefined lps = true →
      (∀ u pv st', nbeInferUnannForallTele (fuel + 1) taskCtx tLim lps baseDepth d e fvsRev st = .ok u pv st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
        Level.zeronessOf u = pv ∧ pv.paramsDefined lps = true ∧
        ∃ ea s, Annot d eOpen ea ∧
          ea.constsResolve (envAt st.taskLimit) = true ∧
          ea.allLevelParamsDefined lps = true ∧
          Infer (envAt st.taskLimit) .full d ea s ∧ Red (envAt st.taskLimit) d s (.sort u)) ∧
      (∀ st', nbeInferUnannForallTele (fuel + 1) taskCtx tLim lps baseDepth d e fvsRev st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st') := by
  intro baseDepth d e fvsRev st hdLe hinv hlim heW heBel hfvs eOpen hfrOpen hfvrOpen hlpOpen
  have htc' := htc st hlim
  have hfvsC0 : ∀ s ∈ fvsRev, s.Wf ∧ s.toExpr.bvarBound = 0 :=
    fun s hs => ⟨(hfvs s hs).1.1, (hfvs s hs).2.2⟩
  have hleaf :
      let ⟨eOpenH, st0⟩ := st.instListClosedS e fvsRev 0
      let body : NbELvlPwRes :=
        match nbeInferUnann fuel taskCtx tLim lps baseDepth d eOpenH st0 with
        | .err st1 => .err st1
        | .ok sb st1 =>
          let (vOpt, st2) := nbeEnsureSort fuel taskCtx d sb st1
          match vOpt with
          | none => .err st2
          | some v =>
            let pv := Level.zeronessOf v
            if pwParamsDefinedFO lps pv then .ok v pv st2 else .err st2
      (∀ u pv st', body = .ok u pv st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
        Level.zeronessOf u = pv ∧ pv.paramsDefined lps = true ∧
        ∃ ea s, Annot d eOpen ea ∧
          ea.constsResolve (envAt st.taskLimit) = true ∧
          ea.allLevelParamsDefined lps = true ∧
          Infer (envAt st.taskLimit) .full d ea s ∧ Red (envAt st.taskLimit) d s (.sort u)) ∧
      (∀ st', body = .err st' → NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st') := by
    dsimp only
    have hil := NbEWorkerState.instListClosedS_spec hinv (d := 0) heW hfvsC0
    cases hr0 : st.instListClosedS e fvsRev 0 with
    | mk eOpenH st0 =>
      rw [hr0] at hil; dsimp only at hil ⊢
      obtain ⟨heoW, heoTo, hi0, hs0⟩ := hil
      have heoBel : eOpenH.toExpr.letsBelow st0.lets.count.toNat := by
        rw [heoTo]
        exact instantiateList_letsBelow
          (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).1.2.1.mono hs0.letsExt.countLe)
          (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).2.2)
          0 (heBel.mono hs0.letsExt.countLe)
      have heoExp : expandLets st0.lets eOpenH.toExpr = eOpen := by
        rw [heoTo, expandLets_instList_closed_u hi0.letsInv
              (fun s hs => ⟨(hfvs s hs).1.2.1.mono hs0.letsExt.countLe, (hfvs s hs).2.2⟩),
            hs0.expandEq hinv hi0 heBel]
        congr 1; apply List.map_congr_left
        intro s hs; exact hs0.expandEq hinv hi0 (hfvs s hs).1.2.1
      have heoIn : NbEUnannInOk (envAt st0.taskLimit) lps st0.lets eOpenH :=
        ⟨heoW, heoBel, by rw [hs0.limEq, heoExp]; exact hfvrOpen, by rw [heoExp]; exact hlpOpen⟩
      have hinf := ih.inferUnann baseDepth d eOpenH st0 hdLe hi0 (hs0.limEq.trans hlim)
        heoIn (by rw [heoExp]; exact hfrOpen)
      cases hr1 : nbeInferUnann fuel taskCtx tLim lps baseDepth d eOpenH st0 with
      | err st1 =>
        dsimp only; obtain ⟨hi1, hs1⟩ := hinf.2 st1 hr1
        exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbELvlPwRes.err.inj h; exact ⟨hi1, hs0.trans hs1⟩⟩
      | ok sb st1 =>
        dsimp only
        obtain ⟨hi1, hs1, hsbOk, hfrSb, ea, hAnn, hcrEa, hlpEa, hinfEa, _⟩ := hinf.1 sb st1 hr1
        have hs01 := hs0.trans hs1
        rw [hs0.limEq] at hsbOk hcrEa hinfEa; rw [heoExp] at hAnn
        have hes := nbeEnsureSort_sound (fuel := fuel) htl htc hdLe hi1 (hs01.limEq.trans hlim)
          (hs01.limEq ▸ hsbOk) (nbEFrame_wscopedB hfrSb)
        cases hr2 : nbeEnsureSort fuel taskCtx d sb st1 with
        | mk vOpt st2 =>
          rw [hr2] at hes; dsimp only at hes ⊢
          have hs02 := hs01.trans hes.2.1.toStateStep
          cases vOpt with
          | none =>
            exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbELvlPwRes.err.inj h; exact ⟨hes.1, hs02⟩⟩
          | some v =>
            dsimp only
            by_cases hpw : pwParamsDefinedFO lps (Level.zeronessOf v) = true
            · rw [ite_eq_left hpw]
              have hredV := hes.2.2 v rfl; rw [hs01.limEq] at hredV
              exact ⟨fun u' pv' st' h => by
                obtain ⟨rfl, rfl, rfl⟩ := NbELvlPwRes.ok.inj h
                exact ⟨hes.1, hs02, rfl, by rwa [pwParamsDefinedFO_eq] at hpw,
                  ea, expandLets st1.lets sb.toExpr, hAnn, hcrEa, hlpEa, hinfEa, hredV⟩,
                fun _ h => nomatch h⟩
            · rw [ite_eq_right hpw]
              exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbELvlPwRes.err.inj h; exact ⟨hes.1, hs02⟩⟩
  rw [nbeInferUnannForallTele_succ]; dsimp only
  cases e with
  | forallE hh mm ty body mb =>
    dsimp only
    by_cases hdLtB : (!Nat.blt d nbeLetFVarBase) = true
    · rw [ite_eq_left hdLtB]
      exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbELvlPwRes.err.inj h; exact ⟨hinv, .refl _⟩⟩
    · rw [ite_eq_right hdLtB]
      have hdStrict : d < nbeLetFVarBase := by
        cases hb : Nat.blt d nbeLetFVarBase with
        | true => exact nat_lt_of_blt_u hb
        | false => rw [hb] at hdLtB; exact absurd rfl hdLtB
      obtain ⟨htyW, hboW⟩ := heW.inv_forallE
      simp only [HExpr.toExpr, Expr.letsBelow] at heBel
      have heSplit : eOpen = .forallE
          ((expandLets st.lets ty.toExpr).instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 0)
          ((expandLets st.lets body.toExpr).instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 1) mb := by
        simp only [eOpen, HExpr.toExpr, expandLets_forallE]
        rw [Expr.instantiateList.eq_def]
      let tyE := (expandLets st.lets ty.toExpr).instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 0
      let boE := (expandLets st.lets body.toExpr).instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 1
      rw [heSplit] at hfrOpen hfvrOpen hlpOpen
      simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at hlpOpen
      obtain ⟨hwO, hlbO, hlO⟩ := hfrOpen
      simp only [Expr.WScoped] at hwO
      simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlbO
      have hfrTyE : NbEFrame d tyE := ⟨hwO.1, hlbO.1, fun l h => hlO l (by simp only [Expr.fvarLeaves, List.mem_append]; exact Or.inl h)⟩
      have hfvrTyE : NbEFVarTypesRes (envAt st.taskLimit) tyE := fun l h => hfvrOpen l (by simp only [Expr.fvarLeaves, List.mem_append]; exact Or.inl h)
      have hilT := NbEWorkerState.instListClosedS_spec hinv (d := 0) htyW hfvsC0
      cases hr0 : st.instListClosedS ty fvsRev 0 with
      | mk tyOpen st0 =>
        rw [hr0] at hilT; dsimp only at hilT ⊢
        obtain ⟨htoW, htoTo, hi0, hs0⟩ := hilT
        have htoBel : tyOpen.toExpr.letsBelow st0.lets.count.toNat := by
          rw [htoTo]
          exact instantiateList_letsBelow
            (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).1.2.1.mono hs0.letsExt.countLe)
            (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).2.2)
            0 (heBel.1.mono hs0.letsExt.countLe)
        have htoExp : expandLets st0.lets tyOpen.toExpr = tyE := by
          rw [htoTo, expandLets_instList_closed_u hi0.letsInv
                (fun s hs => ⟨(hfvs s hs).1.2.1.mono hs0.letsExt.countLe, (hfvs s hs).2.2⟩),
              hs0.expandEq hinv hi0 heBel.1]
          congr 1; apply List.map_congr_left
          intro s hs; exact hs0.expandEq hinv hi0 (hfvs s hs).1.2.1
        have htoIn : NbEUnannInOk (envAt st0.taskLimit) lps st0.lets tyOpen :=
          ⟨htoW, htoBel, by rw [hs0.limEq, htoExp]; exact hfvrTyE, by rw [htoExp]; exact hlpOpen.1.1⟩
        have hanT := ih.annotInferUnann baseDepth d tyOpen st0 hdLe hi0 (hs0.limEq.trans hlim)
          htoIn (by rw [htoExp]; exact hfrTyE)
        cases hr1 : nbeAnnotInferUnann fuel taskCtx tLim lps baseDepth d tyOpen st0 with
        | err st1 =>
          dsimp only; obtain ⟨hi1, hs1⟩ := hanT.2 st1 hr1
          exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbELvlPwRes.err.inj h; exact ⟨hi1, hs0.trans hs1⟩⟩
        | ok ty' sty st1 =>
          dsimp only
          obtain ⟨hi1, hs1, hty'Ok, hstyOk, hfrTy', hfrSty, hAnnTy, hlpTy', hinfTy, _⟩ := hanT.1 ty' sty st1 hr1
          have hs01 := hs0.trans hs1
          rw [hs0.limEq] at hty'Ok hstyOk hinfTy; rw [htoExp] at hAnnTy
          have hes := nbeEnsureSort_sound (fuel := fuel) htl htc hdLe hi1 (hs01.limEq.trans hlim)
            (hs01.limEq ▸ hstyOk) (nbEFrame_wscopedB hfrSty)
          cases hr2 : nbeEnsureSort fuel taskCtx d sty st1 with
          | mk uOpt st2 =>
            rw [hr2] at hes; dsimp only at hes ⊢
            have hs02 := hs01.trans hes.2.1.toStateStep
            cases uOpt with
            | none =>
              exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbELvlPwRes.err.inj h; exact ⟨hes.1, hs02⟩⟩
            | some u =>
              dsimp only
              have hredU := hes.2.2 u rfl; rw [hs01.limEq] at hredU
              have hifv := NbEWorkerState.internFVarS_spec hes.1 d hty'Ok.1
              cases hr2a : st2.internFVarS d ty' with
              | mk fv st2a =>
                rw [hr2a] at hifv; dsimp only at hifv ⊢
                obtain ⟨hfvW, hfvTo, hi2a, hs2a⟩ := hifv
                have hs02a := hs02.trans hs2a
                have hnoneD : st2a.lets.getVal? d = none := by
                  unfold NbELetStore.getVal?
                  rw [ite_eq_left (show Nat.blt d nbeLetFVarBase = true from Nat.ble_eq_true_of_le hdStrict)]
                have hty'Exp2a : expandLets st2a.lets ty'.toExpr = expandLets st1.lets ty'.toExpr := by
                  rw [hs2a.expandEq hes.1 hi2a (hes.2.1.letsEq ▸ hty'Ok.2.1), hes.2.1.letsEq]
                have hfvExp : expandLets st2a.lets fv.toExpr = .fvar d (expandLets st1.lets ty'.toExpr) := by
                  rw [hfvTo, expandLets_fvar_of_getVal_none st2a.lets hnoneD, hty'Exp2a]
                have hfvBel : fv.toExpr.letsBelow st2a.lets.count.toNat := by
                  rw [hfvTo]
                  exact ⟨fun hge => by omega, (hes.2.1.letsEq ▸ hty'Ok.2.1).mono hs2a.letsExt.countLe⟩
                have hfvFr : NbEFrame (d + 1) (.fvar d (expandLets st1.lets ty'.toExpr)) :=
                  ⟨by simp only [Expr.WScoped]; exact ⟨Nat.lt_succ_self d, hfrTy'.1⟩, rfl, fun l h => by
                    simp only [Expr.fvarLeaves, List.mem_cons] at h
                    rcases h with rfl | hm; exact hfrTy'.2.1; exact hfrTy'.2.2 l hm⟩
                have hfvs' : ∀ s ∈ fv :: fvsRev, NbEExprOk (envAt st2a.taskLimit) st2a.lets s ∧
                    NbEFrame (d + 1) (expandLets st2a.lets s.toExpr) ∧ s.toExpr.bvarBound = 0 := by
                  intro s hs; rcases List.mem_cons.mp hs with rfl | hm
                  · exact ⟨⟨hfvW, hfvBel, by rw [hs02a.limEq, hfvExp]; exact hty'Ok.2.2⟩,
                           by rw [hfvExp]; exact hfvFr, by rw [hfvTo]; rfl⟩
                  · have h0 := hfvs s hm
                    exact ⟨hs02a.exprOk hinv hi2a h0.1,
                           by rw [hs02a.expandEq hinv hi2a h0.1.2.1]; exact nbEFrame_mono (Nat.le_succ _) h0.2.1, h0.2.2⟩
                have hboOpen : (expandLets st2a.lets body.toExpr).instantiateList
                    ((fv :: fvsRev).map (fun s => expandLets st2a.lets s.toExpr)) 0 =
                    boE.instantiate1 (.fvar d (expandLets st1.lets ty'.toExpr)) 0 := by
                  have hmap : (fv :: fvsRev).map (fun s => expandLets st2a.lets s.toExpr) =
                      .fvar d (expandLets st1.lets ty'.toExpr) :: fvsRev.map (fun s => expandLets st.lets s.toExpr) := by
                    simp only [List.map_cons, hfvExp]
                    congr 1; apply List.map_congr_left
                    intro s hs; exact hs02a.expandEq hinv hi2a (hfvs s hs).1.2.1
                  rw [hs02a.expandEq hinv hi2a heBel.2, hmap, Expr.instantiateList_cons]
                have hfrBo : NbEFrame (d + 1) (boE.instantiate1 (.fvar d (expandLets st1.lets ty'.toExpr)) 0) :=
                  ⟨Expr.WScoped.instantiate1_gen hfvFr.1 0
                     (Expr.WScoped.of_wscopedB (wscopedB_mono (Nat.le_succ _) (Expr.WScoped.to_wscopedB hwO.2))),
                   lbb_inst1_u rfl hlbO.2, fun l h => by
                     rcases Expr.fvarLeaves_instantiate1 _ 0 h with h1 | h2
                     · exact hlO l (by simp only [Expr.fvarLeaves, List.mem_append]; exact Or.inr h1)
                     · exact hfvFr.2.2 l h2⟩
                have hfvrFv : NbEFVarTypesRes (envAt st.taskLimit) (.fvar d (expandLets st1.lets ty'.toExpr)) := by
                  intro l h; simp only [Expr.fvarLeaves, List.mem_cons] at h
                  rcases h with rfl | hm; exact hty'Ok.2.2; exact nbEFVarTypesRes_of_constsResolve hty'Ok.2.2 l hm
                have hfvrBo : NbEFVarTypesRes (envAt st.taskLimit)
                    (boE.instantiate1 (.fvar d (expandLets st1.lets ty'.toExpr)) 0) :=
                  nbEFVarTypesRes_instantiate1 (fun l h => hfvrOpen l (by simp only [Expr.fvarLeaves, List.mem_append]; exact Or.inr h)) hfvrFv
                have hlpBo : (boE.instantiate1 (.fvar d (expandLets st1.lets ty'.toExpr)) 0).allLevelParamsDefined lps = true :=
                  allLevelParamsDefined_instantiate1_gen (by simpa [Expr.allLevelParamsDefined] using hlpTy') 0 hlpOpen.1.2
                have hrec := ih.inferUnannForallTele baseDepth (d + 1) body (fv :: fvsRev) st2a (by omega)
                  hi2a (hs02a.limEq.trans hlim) hboW (heBel.2.mono hs02a.letsExt.countLe) hfvs'
                  (by rw [hboOpen]; exact hfrBo) (by rw [hs02a.limEq, hboOpen]; exact hfvrBo)
                  (by rw [hboOpen]; exact hlpBo)
                cases hr3 : nbeInferUnannForallTele fuel taskCtx tLim lps baseDepth (d + 1) body (fv :: fvsRev) st2a with
                | err st3 =>
                  dsimp only; obtain ⟨hi3, hs3⟩ := hrec.2 st3 hr3
                  exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbELvlPwRes.err.inj h; exact ⟨hi3, hs02a.trans hs3⟩⟩
                | ok v pv st3 =>
                  dsimp only
                  obtain ⟨hi3, hs3, hzv, hpwDef, eaB, sB, hAnnB, hcrB, hlpB, hinfB, hredB⟩ := hrec.1 v pv st3 hr3
                  rw [hboOpen] at hAnnB
                  rw [hs02a.limEq] at hcrB hinfB hredB
                  have hfrEaB := annot_frame hAnnB hfrBo
                  have hround := abstract1_instantiate1_of_leavesSub hwO.2 hfrTy'.1 hfrEaB.1.2.1 hfrEaB.2
                  let eaOut := Expr.forallE (expandLets st1.lets ty'.toExpr) (eaB.abstract1 d 0) { mb with pw := pv }
                  have hinfOut : Infer (envAt st.taskLimit) .full d eaOut (.sort (.imax u v)) :=
                    .forallE hinfTy hredU (by rw [hround]; exact hinfB) hredB hzv
                  exact ⟨fun u' pv' st' h => by
                    obtain ⟨rfl, rfl, rfl⟩ := NbELvlPwRes.ok.inj h
                    refine ⟨hi3, hs02a.trans hs3, hzv, hpwDef, eaOut, .sort (.imax u v),
                      by rw [heSplit]; exact .forallE hAnnTy hAnnB,
                      by simp only [eaOut, Expr.constsResolve, Bool.and_eq_true]
                         exact ⟨hty'Ok.2.2, constsResolve_abstract1 d _ 0 hcrB⟩,
                      by simp only [eaOut, Expr.allLevelParamsDefined, Bool.and_eq_true]
                         exact ⟨⟨hlpTy', allLevelParamsDefined_abstract1 0 hlpB⟩, hpwDef⟩,
                      hinfOut, .refl⟩,
                    fun _ h => nomatch h⟩
  | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | app _ _ _ _
  | lam _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ => exact hleaf

end UnannHelpers

end Ix.ConIx.Verify
