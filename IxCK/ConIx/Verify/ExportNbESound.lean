import IxCK.ConIx.ABI
import IxCK.ConIx.Verify.NbESound
import IxCK.ConIx.Verify.IngressSound
import IxCK.ConIx.Audit.CoreCapstone
import IxCK.Kernel.Model.Capstone
import IxCK.Kernel.Audit.Axioms

/-!
# Enclosing ZFC+ω Soundness for `modeExport` & `modeOlean` Direct Zero-Translation NbE (`IxCK.ConIx.Verify.ExportNbESound`)

Closes `qc-conix07-nbe` `P2-1` end-to-end:
1. **`checkOneExportOleanTaskBody_sound`**: proves that whenever `checkOneExportOleanTaskBody`
   returns `fallbackAccept (0)` on ANY `modeExport` (`.ndjson`) or `modeOlean` (`.olean`) task —
   whether via direct zero-translation `NbE` + Proof-Blanking (`nbeCheckValTask` /
   `nbeCheckTypeTask` with `preAnn = true`, `valPreAnn = isDefn`, `chkTyRes = true`,
   `chkValRes = true`) OR via verified `IxCK.Native` fallback (`checkValPairHExprNative` /
   `checkTypeOnlyHExprNative`) — it:
   - preserves cross-task `NbECrossOnlyInv` on `wcOut.cfkState`,
   - preserves `CheckCache.Ok` on `wcOut.nativeCache`, and
   - certifies full ZFC-model `Ix.Kernel.Rules.{Annot, Infer, Red, DefEq}` typing, sort,
     theorem-`Prop` level-0, `constsResolve`, and `allLevelParamsDefined` judgements!
2. **`checkConIxBatchLoop_export_sound`**: lifts `checkOneExportOleanTaskBody_sound` across
   any accepted `modeExport` / `modeOlean` slice checked by `checkConIxBatchLoop` /
   `conix_check_batch_cached` / `conix_check_batch` returning `result < conixDeclineBit`.
3. **`conIxABI_export_has_model_all`**, **`conIxABI_export_no_proof_of_False_all`**, and
   **`conIxABI_export_no_proof_of_Empty_all`**: composes Phase-A synchronous verified steps
   with Phase-B accepted `modeExport`/`modeOlean` tasks (`checkOneExportOleanTaskBody_sound`)
   directly into a full ZFC+ω `EnvModelT V .verified envMod` and `Nonempty (StrongModel V envMod)`!

Strictly fenced to `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Ix.ConIx.Verify

open Ix.ConIx
open Ix.Kernel (CheckMode Env Expr HExpr Key Level LevelParam ConstantVal ConstantInfo
  Declaration ReducibilityHint FinalHEnv CheckCache WorkerCache EnvWF RecCtorsResolved
  NatOpGuardInv FinalHEnvAgree HEnvAgree SetTheory reservedBasisNames falseName emptyName
  natOpNames natDivModNames natOpGuard natOpDeps natOpStoredOk natOpEquations
  hAllLevelParamsDefined hAllLevelParamsDefined_eq natListNodupFO_eq)
open Ix.Kernel.Rules (Grade Annot Infer Red DefEq)
open Ix.Kernel.Semantics (ConstantValRunJ ValueFrontRunJ NatEqsRunJ DivModCertRunJ
  DeclDefnRunJ DeclThmRunJ DeclOpaqueRunJ DeclRunJ DeclUniformRunJ)
open Ix.Kernel.Model (rulesJ rulesJ_thmValue judgeSound_rulesJ_of axiomBits_rulesJ
  EnvModelT EnvModelTU declStep_preservesTU no_constant_of_False no_constant_of_Empty)

universe w

private local instance (priority := high) : BEq UInt8 := ⟨beqU8⟩
private local instance (priority := high) : BEq UInt32 := ⟨beqU32⟩
private local instance (priority := high) : BEq UInt64 := ⟨beqU64⟩
private local instance (priority := high) : BEq Nat := ⟨Nat.beq⟩
private local instance (priority := high) : BEq Bool := ⟨beqBool⟩

/-! ## Section 1: Accessor Projections Matching `checkOneExportOleanTaskBody` Definitionally -/

def exportOleanOrigIdx (env : ConIxPhaseAEnv) (isExportSrc : Bool) (i : Nat) : Nat :=
  if isExportSrc then
    match env.exportRes with
    | some er => (er.perm.getD i (UInt32.ofNat i)).toNat
    | none => i
  else
    match env.oleanRes with
    | some ol => (ol.perm.getD i (UInt32.ofNat i)).toNat
    | none => i

def exportOleanNumLvls (env : ConIxPhaseAEnv) (isExportSrc : Bool) (origIdx : Nat) : Nat :=
  if isExportSrc then
    match env.exportRes with
    | some er => (er.taskLpsLen.getD origIdx 0).toNat
    | none => 0
  else
    match env.oleanRes with
    | some ol => (ol.taskLpLen.getD origIdx 0).toNat
    | none => 0

def exportOleanTyH (env : ConIxPhaseAEnv) (isExportSrc : Bool) (origIdx : Nat) : HExpr .anon :=
  if isExportSrc then
    match env.exportRes with
    | some er => er.taskTyH.getD origIdx HExpr.dummy
    | none => HExpr.dummy
  else
    match env.oleanRes with
    | some ol => ol.taskTyH.getD origIdx HExpr.dummy
    | none => HExpr.dummy

def exportOleanValH (env : ConIxPhaseAEnv) (isExportSrc isDefn hasVal : Bool)
    (origIdx : Nat) (pOff pLen : UInt32) : UInt32 × HExpr .anon :=
  if !hasVal then (arenaAccept, HExpr.dummy)
  else if isDefn then
    (arenaAccept,
     if isExportSrc then
       match env.exportRes with
       | some er => er.taskValH.getD origIdx HExpr.dummy
       | none => HExpr.dummy
     else
       match env.oleanRes with
       | some ol => ol.taskValH.getD origIdx HExpr.dummy
       | none => HExpr.dummy)
  else if isExportSrc then
    match env.exportRes with
    | some er => decodeExportTaskValHExpr er origIdx pOff
    | none => (arenaReject, HExpr.dummy)
  else
    match env.oleanRes with
    | some ol => decodeOleanTaskValHExpr env.rawBytes ol origIdx pOff pLen
    | none => (arenaReject, HExpr.dummy)

def exportOleanTaskCtx (env : ConIxPhaseAEnv) (caps : UInt32) : FinalHEnv .anon :=
  { env.nativeEnv.ctx with
    hasNat   := capsHasNat caps
    hasStr   := capsHasStr caps
    hasPUnit := capsHasPUnit caps
    natOps   := (caps &&& capBitNatOps) != (0 : UInt32) }

private theorem mkFreshNativeCheckCache_ok (env : Env .anon) (wcSmall : Bool) :
    (mkFreshNativeCheckCache wcSmall).Ok env := by
  unfold mkFreshNativeCheckCache
  exact Ix.Kernel.CheckCache.Ok.empty env

private theorem u32_ofNat_toNat_self (x : UInt32) : UInt32.ofNat x.toNat = x :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
    simp only [UInt32.toNat_ofNat', Nat.mod_eq_of_lt x.toBitVec.isLt]))

private theorem export_ite_pos {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]
  · exact absurd h hc

private theorem export_ite_neg {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  by_cases hc : c
  · exact absurd hc h
  · simp only [hc, ↓reduceIte]

private theorem export_u32_eq_of_beq {a b : UInt32} (h : (a == b) = true) : a = b :=
  (beqU32_eq_true a b).mp h

/-! ## Section 2: Enclosing Soundness of `checkOneExportOleanTaskBody` (`P2-1`) -/

/-- Unified ZFC-model typing conclusion certified by `checkOneExportOleanTaskBody` returning
`fallbackAccept (0)` (covering BOTH direct zero-translation NbE + Proof-Blanking AND
verified `IxCK.Native` fallback!). -/
def ExportOleanTaskSoundResult (env : Env .anon) (lps : List LevelParam)
    (isThm hasVal : Bool) (tyH valH : HExpr .anon) : Prop :=
  tyH.toExpr.looseBVarsBounded 0 = true ∧ tyH.toExpr.hasFvar = false ∧
  (hasVal = true →
    LevelParam.nodup lps = true ∧
    valH.toExpr.looseBVarsBounded 0 = true ∧ valH.toExpr.hasFvar = false ∧
    ∃ tyA valA stype vtype : Expr .anon, ∃ u : Level,
      tyA.allLevelParamsDefined lps = true ∧
      tyA.constsResolve env = true ∧
      valA.allLevelParamsDefined lps = true ∧
      valA.constsResolve env = true ∧
      Annot 0 tyH.toExpr tyA ∧
      Infer env .full 0 tyA stype ∧
      Red env 0 stype (.sort u) ∧
      (isThm = true → ∀ φ, Level.eval φ u = 0) ∧
      Annot 0 valH.toExpr valA ∧
      Infer env .full 0 valA vtype ∧
      DefEq env 0 vtype tyA) ∧
  (hasVal = false →
    ∃ tyA stype : Expr .anon, ∃ u : Level,
      tyA.allLevelParamsDefined lps = true ∧
      tyA.constsResolve env = true ∧
      Annot 0 tyH.toExpr tyA ∧
      Infer env .full 0 tyA stype ∧
      Red env 0 stype (.sort u))

/-- **Enclosing Soundness of `checkOneExportOleanTaskBody` (`checkOneExportOleanTaskBody_sound`):**
Whenever `checkOneExportOleanTaskBody` accepts a `modeExport` (`.ndjson`) or `modeOlean`
(`.olean`) task (`verdict = fallbackAccept = 0`), it preserves both `NbECrossOnlyInv` and
`CheckCache.Ok` and unconditionally certifies `ExportOleanTaskSoundResult` in `Ix.Kernel.Rules`
(whether accepted by direct zero-translation NbE + Proof-Blanking OR by `IxCK.Native` fallback)! -/
theorem checkOneExportOleanTaskBody_sound
    {env : ConIxPhaseAEnv} {envAt : UInt32 → Env .anon}
    {wcSmall isBound : Bool} {wOpt : Option ConIxWorker} {cfkOpt : Option CfkWorkerState}
    {ncCache0 : CheckCache .anon} {ncLimit0 i nativeFuel : Nat}
    {lim caps pOff pLen : UInt32} {isExportSrc isThm isDefn hasVal : Bool}
    (htl : NbETimeline env.nativeEnv.ctx envAt)
    (htc : NbETaskCtx env.nativeEnv.ctx (exportOleanTaskCtx env caps) (envAt lim) lim.toNat)
    (hcIn : ∀ st, cfkOpt = some st → NbECrossOnlyInv env.nativeEnv.ctx envAt st)
    (hncIn : ncLimit0 ≤ lim.toNat → ncCache0.Ok (envAt lim))
    (htyW : (exportOleanTyH env isExportSrc (exportOleanOrigIdx env isExportSrc i)).Wf)
    (hvalW : hasVal = true →
      (exportOleanValH env isExportSrc isDefn hasVal (exportOleanOrigIdx env isExportSrc i) pOff pLen).2.Wf)
    (hAcc : (checkOneExportOleanTaskBody env wcSmall isBound wOpt cfkOpt ncCache0 ncLimit0 i
        lim caps pOff pLen nativeFuel isExportSrc isThm isDefn hasVal).1 = fallbackAccept) :
    let origIdx := exportOleanOrigIdx env isExportSrc i
    let numLvls := exportOleanNumLvls env isExportSrc origIdx
    let tyH := exportOleanTyH env isExportSrc origIdx
    let valPair := exportOleanValH env isExportSrc isDefn hasVal origIdx pOff pLen
    let wcOut := (checkOneExportOleanTaskBody env wcSmall isBound wOpt cfkOpt ncCache0 ncLimit0 i
        lim caps pOff pLen nativeFuel isExportSrc isThm isDefn hasVal).2
    valPair.1 = arenaAccept ∧
    (∀ st', wcOut.cfkState = some st' → NbECrossOnlyInv env.nativeEnv.ctx envAt st') ∧
    (wcOut.nativeCache.limit ≤ lim.toNat → wcOut.nativeCache.cache.Ok (envAt lim)) ∧
    ExportOleanTaskSoundResult (envAt lim) (mkLvlParamList numLvls) isThm hasVal tyH valPair.2 := by
  let origIdx := exportOleanOrigIdx env isExportSrc i
  let numLvls := exportOleanNumLvls env isExportSrc origIdx
  let tyH := exportOleanTyH env isExportSrc origIdx
  let lps := mkLvlParamList numLvls
  let nbeCtx := exportOleanTaskCtx env caps
  have htcFn : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat lim.toNat →
      NbETaskCtx env.nativeEnv.ctx nbeCtx (envAt st.taskLimit) lim.toNat := by
    intro st hst; rw [hst, u32_ofNat_toNat_self]; exact htc
  have hagLim : HEnvAgree nbeCtx lim.toNat (envAt lim) := ⟨htc.idxAgree⟩
  dsimp only
  unfold checkOneExportOleanTaskBody at hAcc ⊢
  change (let origIdx0 := origIdx
    let numLvls0 := numLvls
    let tyH0 := tyH
    let (valStatus, valH) := exportOleanValH env isExportSrc isDefn hasVal origIdx0 pOff pLen
    if valStatus == arenaDecline then
      (fallbackDecline, ⟨wcSmall, isBound, wOpt, cfkOpt, ⟨ncCache0, ncLimit0⟩⟩)
    else if valStatus != arenaAccept then
      (fallbackReject, ⟨wcSmall, isBound, wOpt, cfkOpt, ⟨ncCache0, ncLimit0⟩⟩)
    else
      let nbeCtx0 := nbeCtx
      let lps0 := lps
      let nbeLpOk :=
        hAllLevelParamsDefined lps0 tyH0 &&
        (!hasVal || !isDefn || hAllLevelParamsDefined lps0 valH)
      let stNbe0 := match cfkOpt with
        | some s => s
        | none => NbEWorkerState.init (wcSmall || Nat.ble env.conixEnv.tasks.size 2048)
      let (stNbe1, vNbe) :=
        if !nbeLpOk then (stNbe0, nbeFallbackVerdict32)
        else if hasVal then
          nbeCheckValTask nbeCtx0 stNbe0 isThm false true isDefn true true lim.toNat lps0 tyH0 valH nativeFuel
        else
          nbeCheckTypeTask nbeCtx0 stNbe0 true true lim.toNat lps0 tyH0 nativeFuel
      if vNbe == nbeAcceptVerdict32 then
        (fallbackAccept, ⟨wcSmall, isBound, wOpt, some stNbe1, ⟨ncCache0, ncLimit0⟩⟩)
      else
        let ncIn :=
          if Nat.ble ncLimit0 lim.toNat then ncCache0
          else mkFreshNativeCheckCache wcSmall
        let (vOut, ncOutCache) :=
          if hasVal then
            checkValPairHExprNative nbeCtx0 ncIn lim.toNat numLvls0 isThm tyH0 valH nativeFuel
          else
            checkTypeOnlyHExprNative nbeCtx0 ncIn lim.toNat numLvls0 tyH0 nativeFuel
        (vOut, ⟨wcSmall, isBound, wOpt, some stNbe1, ⟨ncOutCache, lim.toNat⟩⟩)).1 = fallbackAccept at hAcc
  rcases hVP : exportOleanValH env isExportSrc isDefn hasVal origIdx pOff pLen with ⟨valStatus, valH⟩
  rw [hVP] at hAcc hvalW ⊢
  dsimp only at hAcc hvalW ⊢
  cases hDec : (valStatus == arenaDecline) with
  | true =>
    rw [export_ite_pos hDec] at hAcc
    exact absurd hAcc (by decide)
  | false =>
    rw [export_ite_neg (by rw [hDec]; decide)] at hAcc
    cases hNotAcc : (valStatus != arenaAccept) with
    | true =>
      rw [export_ite_pos hNotAcc] at hAcc
      exact absurd hAcc (by decide)
    | false =>
      rw [export_ite_neg (by rw [hNotAcc]; decide)] at hAcc
      have hvsEq : valStatus = arenaAccept := by
        have hEqB : (valStatus == arenaAccept) = true := by
          cases hb : (valStatus == arenaAccept) with
          | true => rfl
          | false =>
            have : (valStatus != arenaAccept) = true := by
              change (!beqU32 valStatus arenaAccept) = true
              change beqU32 valStatus arenaAccept = false at hb
              rw [hb]; rfl
            rw [this] at hNotAcc; exact Bool.noConfusion hNotAcc
        exact export_u32_eq_of_beq hEqB
      have hSt0Inv : NbECrossOnlyInv env.nativeEnv.ctx envAt
          (match cfkOpt with
           | some s => s
           | none => NbEWorkerState.init (wcSmall || Nat.ble env.conixEnv.tasks.size 2048)) := by
        cases hcfk : cfkOpt with
        | none => exact NbECrossOnlyInv.init env.nativeEnv.ctx envAt _
        | some s => exact hcIn s hcfk
      let stNbe0 := match cfkOpt with
        | some s => s
        | none => NbEWorkerState.init (wcSmall || Nat.ble env.conixEnv.tasks.size 2048)
      let nbeLpOk :=
        hAllLevelParamsDefined lps tyH &&
        (!hasVal || !isDefn || hAllLevelParamsDefined lps valH)
      -- Establish `NbECrossOnlyInv` on `stNbe1` and soundness when `vNbe = nbeAcceptVerdict32`
      have hNbeRun :
          let (stNbe1, vNbe) :=
            if !nbeLpOk then (stNbe0, nbeFallbackVerdict32)
            else if hasVal then
              nbeCheckValTask nbeCtx stNbe0 isThm false true isDefn true true lim.toNat lps tyH valH nativeFuel
            else
              nbeCheckTypeTask nbeCtx stNbe0 true true lim.toNat lps tyH nativeFuel
          NbECrossOnlyInv env.nativeEnv.ctx envAt stNbe1 ∧
          (vNbe = nbeAcceptVerdict32 →
            ExportOleanTaskSoundResult (envAt lim) lps isThm hasVal tyH valH) := by
        by_cases hlpBad : (!nbeLpOk) = true
        · rw [export_ite_pos hlpBad]
          exact ⟨hSt0Inv, fun h => absurd h (by decide)⟩
        · rw [export_ite_neg hlpBad]
          have hlpT : nbeLpOk = true := by
            cases hb : nbeLpOk with
            | true => rfl
            | false => exact absurd (by simp [hb]) hlpBad
          obtain ⟨htyLpB, hvalLpB⟩ := Bool.and_eq_true _ _ |>.mp hlpT
          have htyLp : tyH.toExpr.allLevelParamsDefined lps = true := by
            rw [← hAllLevelParamsDefined_eq lps htyW]; exact htyLpB
          cases hhv : hasVal with
          | true =>
            rw [export_ite_pos rfl]
            have hsd := nbeCheckValTask_sound (ctxF := env.nativeEnv.ctx) (taskCtx := nbeCtx)
              (envAt := envAt) (st0 := stNbe0) (isThm := isThm) (checkValEq := false)
              (preAnn := true) (valPreAnn := isDefn) (chkTyRes := true) (chkValRes := true)
              (tLim := lim.toNat) (fuel := nativeFuel) (lps := lps) (tyH := tyH) (valH := valH)
              htl htcFn hSt0Inv htyW (hvalW rfl)
              (fun h => nomatch h) (fun _ h => nomatch h) htyLp
            refine ⟨hsd.1, fun hv => ?_⟩
            obtain ⟨_, _, _, hnd, htyLb, htyHf, hvalLb, hvalHf, htyCr,
                    ⟨sty, u, hInfT, hRedU, hThmZ⟩,
                    ⟨valA, vtype, hAnnV, hvalCr, hvalPreEq, hvalUnannLp, hInfV, hDefV⟩⟩ := hsd.2 hv
            rw [u32_ofNat_toNat_self] at htyCr hInfT hRedU hvalCr hInfV hDefV
            have htyFr : NbEFrame 0 tyH.toExpr := nbEFrame_of_not_hasFvar htyHf htyLb
            have hAnnT : Annot 0 tyH.toExpr tyH.toExpr :=
              annot_refl_of_noLet_wscopedB (exprNoLet_of_infer_full hInfT) (nbEFrame_wscopedB htyFr) htyFr.2.1
            have hvalALP : valA.allLevelParamsDefined lps = true := by
              cases hd : isDefn with
              | false => exact hvalUnannLp hd
              | true =>
                rw [hvalPreEq hd]
                have hvl : hAllLevelParamsDefined lps valH = true := by
                  simpa [hhv, hd] using hvalLpB
                rw [← hAllLevelParamsDefined_eq lps (hvalW rfl)]; exact hvl
            refine ⟨htyLb, htyHf, fun _ => ?_, fun h => nomatch h⟩
            exact ⟨natListNodupFO_eq lps ▸ hnd, hvalLb, hvalHf,
              tyH.toExpr, valA, sty, vtype, u,
              htyLp, htyCr, hvalALP, hvalCr, hAnnT, hInfT, hRedU, hThmZ, hAnnV, hInfV, hDefV⟩
          | false =>
            rw [export_ite_neg (by decide)]
            have hsd := nbeCheckTypeTask_sound (ctxF := env.nativeEnv.ctx) (taskCtx := nbeCtx)
              (envAt := envAt) (st0 := stNbe0) (preAnn := true) (chkTyRes := true)
              (tLim := lim.toNat) (fuel := nativeFuel) (lps := lps) (tyH := tyH)
              htl htcFn hSt0Inv htyW (fun _ h => nomatch h)
            refine ⟨hsd.1, fun hv => ?_⟩
            obtain ⟨_, _, htyLb, htyHf, tyA, sty, u, hAnnT, htyCr, htyEq, _, hInfT, hRedU⟩ := hsd.2 hv
            rw [u32_ofNat_toNat_self] at htyCr hInfT hRedU
            have htyAEq : tyA = tyH.toExpr := htyEq rfl
            subst htyAEq
            exact ⟨htyLb, htyHf, fun h => nomatch h, fun _ =>
              ⟨tyH.toExpr, sty, u, htyLp, htyCr, hAnnT, hInfT, hRedU⟩⟩
      rcases hPairNbe : (if !nbeLpOk then (stNbe0, nbeFallbackVerdict32)
        else if hasVal then
          nbeCheckValTask nbeCtx stNbe0 isThm false true isDefn true true lim.toNat lps tyH valH nativeFuel
        else
          nbeCheckTypeTask nbeCtx stNbe0 true true lim.toNat lps tyH nativeFuel) with ⟨stNbe1, vNbe⟩
      rw [hPairNbe] at hNbeRun
      dsimp only at hNbeRun
      -- Rewrite the goal's `checkOneExportOleanTaskBody` to use `hVP`, `hDec`, `hNotAcc`, `hPairNbe`
      have hBodyEq :
          checkOneExportOleanTaskBody env wcSmall isBound wOpt cfkOpt ncCache0 ncLimit0 i
            lim caps pOff pLen nativeFuel isExportSrc isThm isDefn hasVal =
          (if vNbe == nbeAcceptVerdict32 then
             (fallbackAccept, ⟨wcSmall, isBound, wOpt, some stNbe1, ⟨ncCache0, ncLimit0⟩⟩)
           else
             let ncIn :=
               if Nat.ble ncLimit0 lim.toNat then ncCache0
               else mkFreshNativeCheckCache wcSmall
             let (vOut, ncOutCache) :=
               if hasVal then
                 checkValPairHExprNative nbeCtx ncIn lim.toNat numLvls isThm tyH valH nativeFuel
               else
                 checkTypeOnlyHExprNative nbeCtx ncIn lim.toNat numLvls tyH nativeFuel
             (vOut, ⟨wcSmall, isBound, wOpt, some stNbe1, ⟨ncOutCache, lim.toNat⟩⟩)) := by
        unfold checkOneExportOleanTaskBody
        change (let origIdx0 := origIdx
          let numLvls0 := numLvls
          let tyH0 := tyH
          let (valStatus0, valH0) := exportOleanValH env isExportSrc isDefn hasVal origIdx0 pOff pLen
          if valStatus0 == arenaDecline then
            (fallbackDecline, ⟨wcSmall, isBound, wOpt, cfkOpt, ⟨ncCache0, ncLimit0⟩⟩)
          else if valStatus0 != arenaAccept then
            (fallbackReject, ⟨wcSmall, isBound, wOpt, cfkOpt, ⟨ncCache0, ncLimit0⟩⟩)
          else
            let (stNbe1', vNbe') :=
              if !nbeLpOk then (stNbe0, nbeFallbackVerdict32)
              else if hasVal then
                nbeCheckValTask nbeCtx stNbe0 isThm false true isDefn true true lim.toNat lps tyH0 valH0 nativeFuel
              else
                nbeCheckTypeTask nbeCtx stNbe0 true true lim.toNat lps tyH0 nativeFuel
            if vNbe' == nbeAcceptVerdict32 then
              (fallbackAccept, ⟨wcSmall, isBound, wOpt, some stNbe1', ⟨ncCache0, ncLimit0⟩⟩)
            else
              let ncIn :=
                if Nat.ble ncLimit0 lim.toNat then ncCache0
                else mkFreshNativeCheckCache wcSmall
              let (vOut, ncOutCache) :=
                if hasVal then
                  checkValPairHExprNative nbeCtx ncIn lim.toNat numLvls0 isThm tyH0 valH0 nativeFuel
                else
                  checkTypeOnlyHExprNative nbeCtx ncIn lim.toNat numLvls0 tyH0 nativeFuel
              (vOut, ⟨wcSmall, isBound, wOpt, some stNbe1', ⟨ncOutCache, lim.toNat⟩⟩)) = _
        rw [hVP]; dsimp only
        rw [export_ite_neg (by rw [hDec]; decide), export_ite_neg (by rw [hNotAcc]; decide), hPairNbe]
      rw [hBodyEq]
      cases hHit : (vNbe == nbeAcceptVerdict32) with
      | true =>
        rw [export_ite_pos hHit]
        dsimp only
        have hvEq : vNbe = nbeAcceptVerdict32 := export_u32_eq_of_beq hHit
        refine ⟨hvsEq, fun st' hst' => by cases hst'; exact hNbeRun.1, hncIn, hNbeRun.2 hvEq⟩
      | false =>
        rw [export_ite_neg (by rw [hHit]; decide)]
        dsimp only
        have hAccFb : (if hasVal then
            checkValPairHExprNative nbeCtx
              (if Nat.ble ncLimit0 lim.toNat then ncCache0 else mkFreshNativeCheckCache wcSmall)
              lim.toNat numLvls isThm tyH valH nativeFuel
          else
            checkTypeOnlyHExprNative nbeCtx
              (if Nat.ble ncLimit0 lim.toNat then ncCache0 else mkFreshNativeCheckCache wcSmall)
              lim.toNat numLvls tyH nativeFuel).1 = fallbackAccept := by
          rw [hPairNbe] at hAcc
          dsimp only at hAcc
          rw [export_ite_neg (by rw [hHit]; decide)] at hAcc
          exact hAcc
        have hncInOk : (if Nat.ble ncLimit0 lim.toNat then ncCache0
            else mkFreshNativeCheckCache wcSmall).Ok (envAt lim) := by
          cases hble : Nat.ble ncLimit0 lim.toNat with
          | true => rw [export_ite_pos rfl]; exact hncIn (Nat.le_of_ble_eq_true hble)
          | false => rw [export_ite_neg (by decide)]; exact mkFreshNativeCheckCache_ok (envAt lim) wcSmall
        cases hhv : hasVal with
        | true =>
          rw [hhv] at hAccFb ⊢
          simp only [↓reduceIte] at hAccFb ⊢
          have hNat := checkValPairHExprNative_sound htc.agree hagLim htc.envWF htc.recCtors
            htc.natOpGuard htyW (hvalW rfl) hncInOk hAccFb
          obtain ⟨hncOutOk, hnd, htyLb, htyHf, hvalLb, hvalHf,
                  tyA, valA, stype, vtype, u, _, htyLP, htyCr, hvalLP, hvalCr,
                  hAnnT, hInfT, hRedU, hThmZ, hAnnV, hInfV, hDefV⟩ := hNat
          refine ⟨hvsEq, fun st' hst' => by cases hst'; exact hNbeRun.1,
            fun _ => hncOutOk,
            ⟨htyLb, htyHf, fun _ => ⟨hnd, hvalLb, hvalHf, tyA, valA, stype, vtype, u,
              htyLP, htyCr, hvalLP, hvalCr, hAnnT, hInfT, hRedU, hThmZ, hAnnV, hInfV, hDefV⟩,
             fun h => nomatch h⟩⟩
        | false =>
          rw [hhv] at hAccFb ⊢
          simp only [Bool.false_eq_true, ↓reduceIte] at hAccFb ⊢
          have hNat := checkTypeOnlyHExprNative_sound htc.agree hagLim htc.envWF htc.recCtors
            htc.natOpGuard htyW hncInOk hAccFb
          obtain ⟨hncOutOk, htyLb, htyHf, _, tyA, stype, u, htyLP, htyCr, hAnnT, hInfT, hRedU⟩ := hNat
          refine ⟨hvsEq, fun st' hst' => by cases hst'; exact hNbeRun.1,
            fun _ => hncOutOk,
            ⟨htyLb, htyHf, fun h => nomatch h, fun _ => ⟨tyA, stype, u, htyLP, htyCr, hAnnT, hInfT, hRedU⟩⟩⟩

/-! ## Section 3: Enclosing `modeExport` / `modeOlean` ZFC Model Capstone (`conIxABI_export_has_model_all`) -/

/-- One chronological declaration step installed in `modeExport` / `modeOlean` Phase A,
whose value/type body is either certified synchronously in Phase A (`syncRule`) OR
dispatched to Phase-B task `i` (`exportOleanTask`) verified by `checkOneExportOleanTaskBody`! -/
inductive ExportPhaseAStep (env : ConIxPhaseAEnv) (envAt : UInt32 → Env .anon) (fuel : Nat) :
    Env .anon → Env .anon → Prop where
  | syncRule {e e' : Env .anon} {d : Declaration .anon} :
      DeclRunJ rulesJ (DeclUniformRunJ rulesJ Red e) e d e' →
      ExportPhaseAStep env envAt fuel e e'
  | defnTask {i : Nat} {lim caps pOff pLen : UInt32} {isExportSrc : Bool}
      {cv : ConstantVal .anon} {val : Expr .anon} {hint : ReducibilityHint}
      (hi : i < env.conixEnv.tasks.size)
      (hLim : env.conixEnv.tasks.taskDeclLimit.getD i 0 = lim)
      (hCaps : env.conixEnv.tasks.taskCapsSnap.getD i 0 = caps)
      (hOff : env.conixEnv.tasks.proofByteOff.getD i 0 = pOff)
      (hLen : env.conixEnv.tasks.proofByteLen.getD i 0 = pLen)
      (hNoDecl : (env.conixEnv.tasks.taskFlags.getD i 0 &&& taskFlagPhaseADecline) = 0)
      (hSrc : ((env.conixEnv.tasks.taskFlags.getD i 0 &&& taskFlagSrcExport) != 0) = isExportSrc ∧
        (isExportSrc = true ∨ (env.conixEnv.tasks.taskFlags.getD i 0 &&& taskFlagSrcOlean) != 0))
      (hFlags : ((env.conixEnv.tasks.taskFlags.getD i 0 &&& taskFlagIsThm) != 0) = false ∧
        ((env.conixEnv.tasks.taskFlags.getD i 0 &&& taskFlagIsDefn) != 0) = true ∧
        ((env.conixEnv.tasks.taskFlags.getD i 0 &&& taskFlagIsOpaque) != 0) = false)
      (htc : NbETaskCtx env.nativeEnv.ctx (exportOleanTaskCtx env caps) (envAt lim) lim.toNat)
      (htyW : (exportOleanTyH env isExportSrc (exportOleanOrigIdx env isExportSrc i)).Wf)
      (hvalW : (exportOleanValH env isExportSrc true true (exportOleanOrigIdx env isExportSrc i) pOff pLen).2.Wf)
      (hLpEq : cv.levelParams = mkLvlParamList (exportOleanNumLvls env isExportSrc (exportOleanOrigIdx env isExportSrc i)))
      (hTyEq : (exportOleanTyH env isExportSrc (exportOleanOrigIdx env isExportSrc i)).toExpr = cv.type)
      (hValEq : (exportOleanValH env isExportSrc true true (exportOleanOrigIdx env isExportSrc i) pOff pLen).2.toExpr = val)
      (hFresh : ((envAt lim).find? cv.name).isNone = true)
      (hNoRes : reservedBasisNames.contains cv.name = false)
      (hNoProj : cv.name.isProjFnShape = false)
      (hNotNatOp : natOpNames.contains cv.name = false)
      (hNotDivMod : natDivModNames.contains cv.name = false)
      (hAccept : ∀ wc,
        (∀ st, wc.cfkState = some st → NbECrossOnlyInv env.nativeEnv.ctx envAt st) →
        (wc.nativeCache.limit ≤ lim.toNat → wc.nativeCache.cache.Ok (envAt lim)) →
        (checkOneConIxTask env wc i fuel).1 = fallbackAccept →
        ∃ tyA valA,
          Annot 0 cv.type tyA ∧ Annot 0 val valA ∧
          e' = ⟨.defnInfo ⟨cv.name, cv.levelParams, tyA⟩ valA hint :: (envAt lim).consts⟩) :
      ExportPhaseAStep env envAt fuel (envAt lim) e'
  | thmTask {i : Nat} {lim caps pOff pLen : UInt32} {isExportSrc : Bool}
      {cv : ConstantVal .anon} {val : Expr .anon}
      (hi : i < env.conixEnv.tasks.size)
      (hLim : env.conixEnv.tasks.taskDeclLimit.getD i 0 = lim)
      (hCaps : env.conixEnv.tasks.taskCapsSnap.getD i 0 = caps)
      (hOff : env.conixEnv.tasks.proofByteOff.getD i 0 = pOff)
      (hLen : env.conixEnv.tasks.proofByteLen.getD i 0 = pLen)
      (hNoDecl : (env.conixEnv.tasks.taskFlags.getD i 0 &&& taskFlagPhaseADecline) = 0)
      (hSrc : ((env.conixEnv.tasks.taskFlags.getD i 0 &&& taskFlagSrcExport) != 0) = isExportSrc ∧
        (isExportSrc = true ∨ (env.conixEnv.tasks.taskFlags.getD i 0 &&& taskFlagSrcOlean) != 0))
      (hFlags : ((env.conixEnv.tasks.taskFlags.getD i 0 &&& taskFlagIsThm) != 0) = true ∧
        ((env.conixEnv.tasks.taskFlags.getD i 0 &&& taskFlagIsDefn) != 0) = false ∧
        ((env.conixEnv.tasks.taskFlags.getD i 0 &&& taskFlagIsOpaque) != 0) = false)
      (htc : NbETaskCtx env.nativeEnv.ctx (exportOleanTaskCtx env caps) (envAt lim) lim.toNat)
      (htyW : (exportOleanTyH env isExportSrc (exportOleanOrigIdx env isExportSrc i)).Wf)
      (hvalW : (exportOleanValH env isExportSrc false true (exportOleanOrigIdx env isExportSrc i) pOff pLen).2.Wf)
      (hLpEq : cv.levelParams = mkLvlParamList (exportOleanNumLvls env isExportSrc (exportOleanOrigIdx env isExportSrc i)))
      (hTyEq : (exportOleanTyH env isExportSrc (exportOleanOrigIdx env isExportSrc i)).toExpr = cv.type)
      (hValEq : (exportOleanValH env isExportSrc false true (exportOleanOrigIdx env isExportSrc i) pOff pLen).2.toExpr = val)
      (hFresh : ((envAt lim).find? cv.name).isNone = true)
      (hNoRes : reservedBasisNames.contains cv.name = false)
      (hNoProj : cv.name.isProjFnShape = false)
      (hOut : ∃ tyA valA, e' = ⟨.thmInfo ⟨cv.name, cv.levelParams, tyA⟩ valA :: (envAt lim).consts⟩) :
      ExportPhaseAStep env envAt fuel (envAt lim) e'

/-- Chronological `modeExport` / `modeOlean` environment trace whose deferred `.defn`/`.thm`/`.opaque`
tasks live in `env.conixEnv.tasks` and are verified in Phase B by `conix_check_batch` /
`conix_check_batch_cached` (unifying direct zero-translation NbE + `IxCK.Native` fallback!). -/
inductive ExportPhaseAChain (env : ConIxPhaseAEnv) (envAt : UInt32 → Env .anon) (fuel : Nat) :
    Env .anon → Env .anon → Prop where
  | nil {e : Env .anon} : ExportPhaseAChain env envAt fuel e e
  | consSync {e e₁ e₂ : Env .anon} {d : Declaration .anon} :
      DeclRunJ rulesJ (DeclUniformRunJ rulesJ Red e) e d e₁ →
      ExportPhaseAChain env envAt fuel e₁ e₂ →
      ExportPhaseAChain env envAt fuel e e₂
  | consTask {i : Nat} {lim caps pOff pLen : UInt32} {isExportSrc isThm isDefn : Bool}
      {cv : ConstantVal .anon} {val : Expr .anon} {hint : ReducibilityHint}
      {e₂ : Env .anon}
      (hi : i < env.conixEnv.tasks.size)
      (hLim : env.conixEnv.tasks.taskDeclLimit.getD i 0 = lim)
      (hCaps : env.conixEnv.tasks.taskCapsSnap.getD i 0 = caps)
      (hOff : env.conixEnv.tasks.proofByteOff.getD i 0 = pOff)
      (hLen : env.conixEnv.tasks.proofByteLen.getD i 0 = pLen)
      (hNoDecl : (env.conixEnv.tasks.taskFlags.getD i 0 &&& taskFlagPhaseADecline) = 0)
      (hSrc : ((env.conixEnv.tasks.taskFlags.getD i 0 &&& taskFlagSrcExport) != 0) = isExportSrc ∧
        (isExportSrc = true ∨ (env.conixEnv.tasks.taskFlags.getD i 0 &&& taskFlagSrcOlean) != 0))
      (hKind : ((env.conixEnv.tasks.taskFlags.getD i 0 &&& taskFlagIsThm) != 0) = isThm ∧
        ((env.conixEnv.tasks.taskFlags.getD i 0 &&& taskFlagIsDefn) != 0) = isDefn ∧
        (isThm = true ∨ isDefn = true ∨ (env.conixEnv.tasks.taskFlags.getD i 0 &&& taskFlagIsOpaque) != 0))
      (htc : NbETaskCtx env.nativeEnv.ctx (exportOleanTaskCtx env caps) (envAt lim) lim.toNat)
      (htyW : (exportOleanTyH env isExportSrc (exportOleanOrigIdx env isExportSrc i)).Wf)
      (hvalW : (exportOleanValH env isExportSrc isDefn true (exportOleanOrigIdx env isExportSrc i) pOff pLen).2.Wf)
      (hLpEq : cv.levelParams = mkLvlParamList (exportOleanNumLvls env isExportSrc (exportOleanOrigIdx env isExportSrc i)))
      (hTyEq : (exportOleanTyH env isExportSrc (exportOleanOrigIdx env isExportSrc i)).toExpr = cv.type)
      (hValEq : (exportOleanValH env isExportSrc isDefn true (exportOleanOrigIdx env isExportSrc i) pOff pLen).2.toExpr = val)
      (hFresh : ((envAt lim).find? cv.name).isNone = true)
      (hNoRes : reservedBasisNames.contains cv.name = false)
      (hNoProj : cv.name.isProjFnShape = false)
      (hNotNatOp : isDefn = true → natOpNames.contains cv.name = false ∧ natDivModNames.contains cv.name = false)
      (hCont : ∀ tyA valA,
        Annot 0 cv.type tyA → Annot 0 val valA →
        let ci : ConstantInfo .anon :=
          if isDefn then .defnInfo ⟨cv.name, cv.levelParams, tyA⟩ valA hint
          else if isThm then .thmInfo ⟨cv.name, cv.levelParams, tyA⟩ valA
          else .axiomInfo ⟨cv.name, cv.levelParams, tyA⟩
        ExportPhaseAChain env envAt fuel ⟨ci :: (envAt lim).consts⟩ e₂) :
      ExportPhaseAChain env envAt fuel (envAt lim) e₂

/-- Reduction of `checkOneConIxTask` on a `modeExport` / `modeOlean` task directly to
`checkOneExportOleanTaskBody` (ZERO `ConIxWorker` allocation!). -/
theorem checkOneConIxTask_exportOlean_eq
    {env : ConIxPhaseAEnv} {wc : ConIxWorkerCache} {i fuel : Nat}
    {lim caps pOff pLen : UInt32} {isExportSrc isThm isDefn : Bool}
    (hLim : env.conixEnv.tasks.taskDeclLimit.getD i 0 = lim)
    (hCaps : env.conixEnv.tasks.taskCapsSnap.getD i 0 = caps)
    (hOff : env.conixEnv.tasks.proofByteOff.getD i 0 = pOff)
    (hLen : env.conixEnv.tasks.proofByteLen.getD i 0 = pLen)
    (hNoDecl : (env.conixEnv.tasks.taskFlags.getD i 0 &&& taskFlagPhaseADecline) = 0)
    (hSrc : ((env.conixEnv.tasks.taskFlags.getD i 0 &&& taskFlagSrcExport) != 0) = isExportSrc ∧
      (isExportSrc = true ∨ (env.conixEnv.tasks.taskFlags.getD i 0 &&& taskFlagSrcOlean) != 0))
    (hKind : ((env.conixEnv.tasks.taskFlags.getD i 0 &&& taskFlagIsThm) != 0) = isThm ∧
      ((env.conixEnv.tasks.taskFlags.getD i 0 &&& taskFlagIsDefn) != 0) = isDefn ∧
      (isThm = true ∨ isDefn = true ∨ (env.conixEnv.tasks.taskFlags.getD i 0 &&& taskFlagIsOpaque) != 0)) :
    checkOneConIxTask env wc i fuel =
      checkOneExportOleanTaskBody env wc.small wc.bound wc.worker wc.cfkState
        wc.nativeCache.cache wc.nativeCache.limit i lim caps pOff pLen
        (if Nat.blt fuel 1000 then 100000 else fuel) isExportSrc isThm isDefn true := by
  rcases wc with ⟨wcSmall, isBound, wOpt, cfkOpt, ⟨ncCache0, ncLimit0⟩⟩
  unfold checkOneConIxTask checkOneExportOleanTask checkOneExportOleanTaskGo
  have hDecF : ((env.conixEnv.tasks.taskFlags.getD i 0 &&& taskFlagPhaseADecline) != (0 : UInt32)) = false := by
    rw [hNoDecl]; decide
  have hSrcOr : (((env.conixEnv.tasks.taskFlags.getD i 0 &&& taskFlagSrcExport) != (0 : UInt32)) ||
      ((env.conixEnv.tasks.taskFlags.getD i 0 &&& taskFlagSrcOlean) != (0 : UInt32))) = true := by
    rw [hSrc.1]
    rcases hSrc.2 with h1 | h2
    · rw [h1]; rfl
    · rw [h2]; simp
  have hHasVal : (isThm || isDefn ||
      ((env.conixEnv.tasks.taskFlags.getD i 0 &&& taskFlagIsOpaque) != (0 : UInt32))) = true := by
    rcases hKind.2.2 with h1 | h2 | h3
    · rw [h1]; rfl
    · rw [h2]; simp
    · rw [h3]; simp
  dsimp only
  rw [hLim, hCaps, hOff, hLen, hKind.1, hKind.2.1, hSrc.1, hDecF]
  rw [export_ite_neg (by decide)]
  rw [show (isExportSrc || ((env.conixEnv.tasks.taskFlags.getD i 0 &&& taskFlagSrcOlean) != (0 : UInt32))) = true from by
    rw [← hSrc.1]; exact hSrcOr]
  rw [export_ite_pos rfl, hHasVal]

/-- **Per-Slice Soundness of `checkConIxBatchLoop` on `modeExport` / `modeOlean`:**
Whenever `checkConIxBatchLoop` returns `result < conixDeclineBit` starting from an invariant
worker cache over a monotone timeline `envAt`, EVERY task `k ∈ [i, min (i + rem) hi)` satisfies
`ExportOleanTaskSoundResult`! -/
theorem checkConIxBatchLoop_export_sound
    {env : ConIxPhaseAEnv} {envAt : UInt32 → Env .anon} {hi fuel : Nat}
    (htl : NbETimeline env.nativeEnv.ctx envAt)
    (hMonoLim : ∀ j k, j ≤ k → k < hi →
      (env.conixEnv.tasks.taskDeclLimit.getD j 0).toNat ≤
      (env.conixEnv.tasks.taskDeclLimit.getD k 0).toNat)
    (hTasks : ∀ k, k < hi →
      let flags := env.conixEnv.tasks.taskFlags.getD k 0
      let lim := env.conixEnv.tasks.taskDeclLimit.getD k 0
      let caps := env.conixEnv.tasks.taskCapsSnap.getD k 0
      let pOff := env.conixEnv.tasks.proofByteOff.getD k 0
      let pLen := env.conixEnv.tasks.proofByteLen.getD k 0
      let isExportSrc := (flags &&& taskFlagSrcExport) != 0
      let isThm := (flags &&& taskFlagIsThm) != 0
      let isDefn := (flags &&& taskFlagIsDefn) != 0
      (flags &&& taskFlagPhaseADecline) = 0 ∧
      (isExportSrc = true ∨ (flags &&& taskFlagSrcOlean) != 0) ∧
      (isThm = true ∨ isDefn = true ∨ (flags &&& taskFlagIsOpaque) != 0) ∧
      NbETaskCtx env.nativeEnv.ctx (exportOleanTaskCtx env caps) (envAt lim) lim.toNat ∧
      (exportOleanTyH env isExportSrc (exportOleanOrigIdx env isExportSrc k)).Wf ∧
      (exportOleanValH env isExportSrc isDefn true (exportOleanOrigIdx env isExportSrc k) pOff pLen).2.Wf) :
    ∀ (rem i checked : Nat) (wc : ConIxWorkerCache),
      (∀ st, wc.cfkState = some st → NbECrossOnlyInv env.nativeEnv.ctx envAt st) →
      (∀ k, i ≤ k → k < hi → wc.nativeCache.limit ≤ (env.conixEnv.tasks.taskDeclLimit.getD k 0).toNat →
        wc.nativeCache.cache.Ok (envAt (env.conixEnv.tasks.taskDeclLimit.getD k 0))) →
      (checkConIxBatchLoop env hi fuel rem i checked wc).result < conixDeclineBit →
      ∀ k, i ≤ k → k < hi → k < i + rem →
        let flags := env.conixEnv.tasks.taskFlags.getD k 0
        let lim := env.conixEnv.tasks.taskDeclLimit.getD k 0
        let pOff := env.conixEnv.tasks.proofByteOff.getD k 0
        let pLen := env.conixEnv.tasks.proofByteLen.getD k 0
        let isExportSrc := (flags &&& taskFlagSrcExport) != 0
        let isThm := (flags &&& taskFlagIsThm) != 0
        let isDefn := (flags &&& taskFlagIsDefn) != 0
        let origIdx := exportOleanOrigIdx env isExportSrc k
        ExportOleanTaskSoundResult (envAt lim)
          (mkLvlParamList (exportOleanNumLvls env isExportSrc origIdx)) isThm true
          (exportOleanTyH env isExportSrc origIdx)
          (exportOleanValH env isExportSrc isDefn true origIdx pOff pLen).2
  | 0, _, _, _, _, _, _, _, h1, _, h3 => by omega
  | rem + 1, i, checked, wc, hcfk, hnc, hLt, k, hik, hkh, hkr => by
    have hilt : i < hi := by omega
    unfold checkConIxBatchLoop at hLt
    have hNotBle : Nat.ble hi i = false := by
      cases hb : Nat.ble hi i with
      | false => rfl
      | true => have := Nat.le_of_ble_eq_true hb; omega
    simp only [hNotBle, Bool.false_eq_true, ↓reduceIte] at hLt
    rcases hOne : checkOneConIxTask env wc i fuel with ⟨v, wc1⟩
    simp only [hOne] at hLt
    cases hvA : (v == fallbackAccept) with
    | false =>
      simp only [hvA, Bool.false_eq_true, ↓reduceIte] at hLt
      cases hvD : (v == fallbackDecline) with
      | true => simp only [hvD, ↓reduceIte] at hLt; omega
      | false =>
        simp only [hvD, Bool.false_eq_true, ↓reduceIte] at hLt
        have : conixDeclineBit < conixCheckErrBit := by decide
        omega
    | true =>
      simp only [hvA, ↓reduceIte] at hLt
      have hvEq : v = fallbackAccept := export_u32_eq_of_beq hvA
      obtain ⟨hNoDecl, hSrcOr, hKindOr, htcI, htyWI, hvalWI⟩ := hTasks i hilt
      have hEqI := checkOneConIxTask_exportOlean_eq (env := env) (wc := wc) (i := i) (fuel := fuel)
        rfl rfl rfl rfl hNoDecl ⟨rfl, hSrcOr⟩ ⟨rfl, rfl, hKindOr⟩
      have hAccI : (checkOneExportOleanTaskBody env wc.small wc.bound wc.worker wc.cfkState
          wc.nativeCache.cache wc.nativeCache.limit i
          (env.conixEnv.tasks.taskDeclLimit.getD i 0)
          (env.conixEnv.tasks.taskCapsSnap.getD i 0)
          (env.conixEnv.tasks.proofByteOff.getD i 0)
          (env.conixEnv.tasks.proofByteLen.getD i 0)
          (if Nat.blt fuel 1000 then 100000 else fuel)
          ((env.conixEnv.tasks.taskFlags.getD i 0 &&& taskFlagSrcExport) != 0)
          ((env.conixEnv.tasks.taskFlags.getD i 0 &&& taskFlagIsThm) != 0)
          ((env.conixEnv.tasks.taskFlags.getD i 0 &&& taskFlagIsDefn) != 0) true).1 = fallbackAccept := by
        rw [← hEqI, hOne]; exact hvEq
      obtain ⟨_, hcfk1, hnc1, hResI⟩ := checkOneExportOleanTaskBody_sound htl htcI hcfk
        (hnc i (Nat.le_refl _) hilt) htyWI (fun _ => hvalWI) hAccI
      have hwc1Eq : (checkOneExportOleanTaskBody env wc.small wc.bound wc.worker wc.cfkState
          wc.nativeCache.cache wc.nativeCache.limit i
          (env.conixEnv.tasks.taskDeclLimit.getD i 0)
          (env.conixEnv.tasks.taskCapsSnap.getD i 0)
          (env.conixEnv.tasks.proofByteOff.getD i 0)
          (env.conixEnv.tasks.proofByteLen.getD i 0)
          (if Nat.blt fuel 1000 then 100000 else fuel)
          ((env.conixEnv.tasks.taskFlags.getD i 0 &&& taskFlagSrcExport) != 0)
          ((env.conixEnv.tasks.taskFlags.getD i 0 &&& taskFlagIsThm) != 0)
          ((env.conixEnv.tasks.taskFlags.getD i 0 &&& taskFlagIsDefn) != 0) true).2 = wc1 := by
        rw [← hEqI, hOne]
      rw [hwc1Eq] at hcfk1 hnc1
      by_cases hki : k = i
      · subst hki; exact hResI
      · refine checkConIxBatchLoop_export_sound htl hMonoLim hTasks rem (i + 1) (checked + 1) wc1
          hcfk1 (fun j hj1 hj2 hlimJ => ?_) hLt k (by omega) hkh (by omega)
        have hleIJ : (env.conixEnv.tasks.taskDeclLimit.getD i 0).toNat ≤
            (env.conixEnv.tasks.taskDeclLimit.getD j 0).toNat := hMonoLim i j (by omega) hj2
        have hExtIJ : EnvExt (envAt (env.conixEnv.tasks.taskDeclLimit.getD i 0))
            (envAt (env.conixEnv.tasks.taskDeclLimit.getD j 0)) := htl.mono hleIJ
        -- Either `wc1.nativeCache` was updated at `i` (so `limit = lim_i`) or kept from `wc`
        by_cases hLeI : wc1.nativeCache.limit ≤ (env.conixEnv.tasks.taskDeclLimit.getD i 0).toNat
        · exact (hnc1 hLeI).weaken hExtIJ
        · -- `wc1.nativeCache` was NOT replaced at `i` (NbE hit!) so `wc1.nativeCache = wc.nativeCache`!
          have hKeep : wc1.nativeCache = wc.nativeCache ∨
              wc1.nativeCache.limit = (env.conixEnv.tasks.taskDeclLimit.getD i 0).toNat := by
            rw [← hwc1Eq]; unfold checkOneExportOleanTaskBody; dsimp only
            split
            · exact Or.inl rfl
            · split
              · exact Or.inl rfl
              · split
                · exact Or.inl rfl
                · exact Or.inr rfl
          rcases hKeep with hEqN | hLimI
          · rw [hEqN] at hlimJ ⊢; exact hnc j (by omega) hj2 hlimJ
          · omega

private theorem exportPhaseAChain_preserves_modelTU (V : Type w) [SetTheory V]
    {env : ConIxPhaseAEnv} {envAt : UInt32 → Env .anon} {fuel : Nat}
    {e₀ eFin : Env .anon}
    (hchain : ExportPhaseAChain env envAt fuel e₀ eFin)
    (hAllRes : ∀ k, k < env.conixEnv.tasks.size →
      let flags := env.conixEnv.tasks.taskFlags.getD k 0
      let lim := env.conixEnv.tasks.taskDeclLimit.getD k 0
      let pOff := env.conixEnv.tasks.proofByteOff.getD k 0
      let pLen := env.conixEnv.tasks.proofByteLen.getD k 0
      let isExportSrc := (flags &&& taskFlagSrcExport) != 0
      let isThm := (flags &&& taskFlagIsThm) != 0
      let isDefn := (flags &&& taskFlagIsDefn) != 0
      let origIdx := exportOleanOrigIdx env isExportSrc k
      ExportOleanTaskSoundResult (envAt lim)
        (mkLvlParamList (exportOleanNumLvls env isExportSrc origIdx)) isThm true
        (exportOleanTyH env isExportSrc origIdx)
        (exportOleanValH env isExportSrc isDefn true origIdx pOff pLen).2)
    (hM0 : EnvModelTU V .verified e₀) :
    EnvModelTU V .verified eFin := by
  induction hchain with
  | nil => exact hM0
  | consSync hR _ ih =>
    obtain ⟨⟨u, hT⟩, hE⟩ := hM0
    exact ih (declStep_preservesTU rulesJ_thmValue u hT (judgeSound_rulesJ_of u.mp)
      (axiomBits_rulesJ _) hE (fun hI => Ix.Kernel.Model.Uniform.declUniformRunJ_rulesJ u hT hE hI) hR)
  | @consTask i lim caps pOff pLen isExportSrc isThm isDefn cv val hint e₂
      hi hLim hCaps hOff hLen hNoDecl hSrc hKind htc htyW hvalW hLpEq hTyEq hValEq
      hFresh hNoRes hNoProj hNotNatOp hCont ih =>
    have hRes := hAllRes i hi
    dsimp only at hRes
    rw [hLim, hOff, hLen, hSrc.1, hKind.1, hKind.2.1] at hRes
    obtain ⟨htyLb, htyHf, hValPart, _⟩ := hRes
    obtain ⟨hnd, hvalLb, hvalHf, tyA, valA, stype, vtype, u,
            htyLP, htyCr, hvalLP, hvalCr, hAnnT, hInfT, hRedU, hThmZ, hAnnV, hInfV, hDefV⟩ := hValPart rfl
    rw [hTyEq] at htyLb htyHf hAnnT
    rw [hValEq] at hvalLb hvalHf hAnnV
    rw [← hLpEq] at hnd htyLP hvalLP
    have hcvJ : ConstantValRunJ rulesJ (envAt lim) cv tyA :=
      ⟨hFresh, hNoRes, hNoProj, hnd, htyLb, htyHf, hAnnT, htyLP, htyCr, ⟨stype, u, hInfT, hRedU⟩⟩
    have hvfJ : ValueFrontRunJ rulesJ (envAt lim) cv val tyA valA :=
      ⟨hvalLb, hvalHf, hAnnV, hvalLP, hvalCr, ⟨vtype, hInfV, hDefV⟩⟩
    obtain ⟨⟨um, hT⟩, hE⟩ := hM0
    cases hd : isDefn with
    | true =>
      have hno := hNotNatOp hd
      have hD : DeclDefnRunJ rulesJ (envAt lim) cv val hint
          ⟨.defnInfo ⟨cv.name, cv.levelParams, tyA⟩ valA hint :: (envAt lim).consts⟩ :=
        ⟨tyA, valA, hcvJ, hvfJ, rfl,
          fun h => by rw [hno.1] at h; exact Bool.noConfusion h,
          fun h => by rw [hno.2] at h; exact Bool.noConfusion h⟩
      have hM1 := declStep_preservesTU (Ind := DeclUniformRunJ rulesJ Red _) (d := .defnDecl _ _ _)
        rulesJ_thmValue um hT (judgeSound_rulesJ_of um.mp)
        (axiomBits_rulesJ _) hE (fun hI => Ix.Kernel.Model.Uniform.declUniformRunJ_rulesJ um hT hE hI) hD
      exact ih tyA valA hAnnT hAnnV hM1
    | false =>
      cases ht : isThm with
      | true =>
        have hD : DeclThmRunJ rulesJ (envAt lim) cv val
            ⟨.thmInfo ⟨cv.name, cv.levelParams, tyA⟩ valA :: (envAt lim).consts⟩ :=
          ⟨tyA, valA, hcvJ, ⟨stype, u, hInfT, hRedU, hThmZ ht⟩, hvfJ, by simp [rulesJ_thmValue]⟩
        have hM1 := declStep_preservesTU (Ind := DeclUniformRunJ rulesJ Red _) (d := .thmDecl _ _)
          rulesJ_thmValue um hT (judgeSound_rulesJ_of um.mp)
          (axiomBits_rulesJ _) hE (fun hI => Ix.Kernel.Model.Uniform.declUniformRunJ_rulesJ um hT hE hI) hD
        exact ih tyA valA hAnnT hAnnV hM1
      | false =>
        have hD : DeclOpaqueRunJ rulesJ (envAt lim) cv val
            ⟨.axiomInfo ⟨cv.name, cv.levelParams, tyA⟩ :: (envAt lim).consts⟩ :=
          ⟨tyA, valA, hcvJ, hvfJ, rfl⟩
        have hM1 := declStep_preservesTU (Ind := DeclUniformRunJ rulesJ Red _) (d := .opaqueDecl _ _)
          rulesJ_thmValue um hT (judgeSound_rulesJ_of um.mp)
          (axiomBits_rulesJ _) hE (fun hI => Ix.Kernel.Model.Uniform.declUniformRunJ_rulesJ um hT hE hI) hD
        exact ih tyA valA hAnnT hAnnV hM1

/-- **HEADLINE `modeExport` / `modeOlean` ZFC+ω MODEL CAPSTONE (`conIxABI_export_has_model_all`):**
For ANY `modeExport` (`.ndjson`) or `modeOlean` (`.olean`) environment built by a Phase-A
`ExportPhaseAChain` over timeline `envAt` and verified across all tasks `[0, tc)` via live
`conix_check_batch` (or `conix_check_batch_cached`) returning `result < conixDeclineBit` —
running BOTH direct zero-translation NbE + Proof-Blanking AND verified `IxCK.Native` fallback —
the resulting environment `envMod` admits a full ZFC+ω `EnvModelT V .verified envMod` and
`Nonempty (StrongModel V envMod)`! -/
theorem conIxABI_export_has_model_all (V : Type w) [SetTheory V]
    {env : ConIxPhaseAEnv} {envAt : UInt32 → Env .anon} {envMod : Env .anon} {fuel : Nat}
    (hMode : env.mode = modeExport ∨ env.mode = modeOlean)
    (hNotFail : env.failed = false)
    (htl : NbETimeline env.nativeEnv.ctx envAt)
    (hMonoLim : ∀ j k, j ≤ k → k < env.conixEnv.tasks.size →
      (env.conixEnv.tasks.taskDeclLimit.getD j 0).toNat ≤
      (env.conixEnv.tasks.taskDeclLimit.getD k 0).toNat)
    (hTasks : ∀ k, k < env.conixEnv.tasks.size →
      let flags := env.conixEnv.tasks.taskFlags.getD k 0
      let lim := env.conixEnv.tasks.taskDeclLimit.getD k 0
      let caps := env.conixEnv.tasks.taskCapsSnap.getD k 0
      let pOff := env.conixEnv.tasks.proofByteOff.getD k 0
      let pLen := env.conixEnv.tasks.proofByteLen.getD k 0
      let isExportSrc := (flags &&& taskFlagSrcExport) != 0
      let isThm := (flags &&& taskFlagIsThm) != 0
      let isDefn := (flags &&& taskFlagIsDefn) != 0
      (flags &&& taskFlagPhaseADecline) = 0 ∧
      (isExportSrc = true ∨ (flags &&& taskFlagSrcOlean) != 0) ∧
      (isThm = true ∨ isDefn = true ∨ (flags &&& taskFlagIsOpaque) != 0) ∧
      NbETaskCtx env.nativeEnv.ctx (exportOleanTaskCtx env caps) (envAt lim) lim.toNat ∧
      (exportOleanTyH env isExportSrc (exportOleanOrigIdx env isExportSrc k)).Wf ∧
      (exportOleanValH env isExportSrc isDefn true (exportOleanOrigIdx env isExportSrc k) pOff pLen).2.Wf)
    (hchain : ExportPhaseAChain env envAt fuel Env.empty envMod)
    (hpass : conix_check_batch env 0 env.conixEnv.tasks.size fuel < conixDeclineBit) :
    EnvModelT V .verified envMod ∧ Nonempty (Ix.Kernel.Cached.StrongModel V envMod) := by
  have hNotStr : (env.mode == modeStreaming) = false := by
    rcases hMode with h | h <;> rw [h] <;> decide
  have hNotCfk : (env.mode == modeCfk1) = false := by
    rcases hMode with h | h <;> rw [h] <;> decide
  have hAllRes : ∀ k, k < env.conixEnv.tasks.size →
      let flags := env.conixEnv.tasks.taskFlags.getD k 0
      let lim := env.conixEnv.tasks.taskDeclLimit.getD k 0
      let pOff := env.conixEnv.tasks.proofByteOff.getD k 0
      let pLen := env.conixEnv.tasks.proofByteLen.getD k 0
      let isExportSrc := (flags &&& taskFlagSrcExport) != 0
      let isThm := (flags &&& taskFlagIsThm) != 0
      let isDefn := (flags &&& taskFlagIsDefn) != 0
      let origIdx := exportOleanOrigIdx env isExportSrc k
      ExportOleanTaskSoundResult (envAt lim)
        (mkLvlParamList (exportOleanNumLvls env isExportSrc origIdx)) isThm true
        (exportOleanTyH env isExportSrc origIdx)
        (exportOleanValH env isExportSrc isDefn true origIdx pOff pLen).2 := by
    intro k hk
    unfold conix_check_batch at hpass
    simp only [hNotFail, hNotStr, hNotCfk, Bool.false_eq_true, ↓reduceIte,
      Nat.ble_eq_true_of_le (Nat.le_refl _)] at hpass
    have hPos : Nat.ble env.conixEnv.tasks.size 0 = false := by
      cases hb : Nat.ble env.conixEnv.tasks.size 0 with
      | false => rfl
      | true => have := Nat.le_of_ble_eq_true hb; omega
    simp only [hPos, Bool.false_eq_true, ↓reduceIte] at hpass
    unfold conix_check_batch_cached at hpass
    simp only [hNotFail, hNotStr, hNotCfk, Bool.false_eq_true, ↓reduceIte,
      Nat.ble_eq_true_of_le (Nat.le_refl _), hPos, Nat.sub_zero] at hpass
    exact checkConIxBatchLoop_export_sound htl hMonoLim hTasks env.conixEnv.tasks.size 0 0
      (conix_worker_cache_empty (if Nat.ble env.conixEnv.tasks.size 8 then 1 else 0))
      (fun _ h => nomatch h)
      (fun j _ _ _ => by
        unfold conix_worker_cache_empty Ix.Kernel.nativeWorkerCacheEmpty
        dsimp only; split <;> exact Ix.Kernel.CheckCache.Ok.empty _)
      hpass k (Nat.zero_le _) hk (by omega)
  have hTU := exportPhaseAChain_preserves_modelTU V hchain hAllRes EnvModelTU.empty
  obtain ⟨⟨u, hT⟩, hE⟩ := hTU
  exact ⟨⟨⟨u.mp, hT⟩, hE⟩, ⟨⟨u.mp⟩⟩⟩

/-- **Consistency (`False`) for `modeExport` / `modeOlean` Direct Zero-Translation NbE:** -/
theorem conIxABI_export_no_proof_of_False_all (V : Type w) [SetTheory V]
    {env : ConIxPhaseAEnv} {envAt : UInt32 → Env .anon} {envMod : Env .anon} {fuel : Nat}
    (hMode : env.mode = modeExport ∨ env.mode = modeOlean)
    (hNotFail : env.failed = false)
    (htl : NbETimeline env.nativeEnv.ctx envAt)
    (hMonoLim : ∀ j k, j ≤ k → k < env.conixEnv.tasks.size →
      (env.conixEnv.tasks.taskDeclLimit.getD j 0).toNat ≤
      (env.conixEnv.tasks.taskDeclLimit.getD k 0).toNat)
    (hTasks : ∀ k, k < env.conixEnv.tasks.size →
      let flags := env.conixEnv.tasks.taskFlags.getD k 0
      let lim := env.conixEnv.tasks.taskDeclLimit.getD k 0
      let caps := env.conixEnv.tasks.taskCapsSnap.getD k 0
      let pOff := env.conixEnv.tasks.proofByteOff.getD k 0
      let pLen := env.conixEnv.tasks.proofByteLen.getD k 0
      let isExportSrc := (flags &&& taskFlagSrcExport) != 0
      let isThm := (flags &&& taskFlagIsThm) != 0
      let isDefn := (flags &&& taskFlagIsDefn) != 0
      (flags &&& taskFlagPhaseADecline) = 0 ∧
      (isExportSrc = true ∨ (flags &&& taskFlagSrcOlean) != 0) ∧
      (isThm = true ∨ isDefn = true ∨ (flags &&& taskFlagIsOpaque) != 0) ∧
      NbETaskCtx env.nativeEnv.ctx (exportOleanTaskCtx env caps) (envAt lim) lim.toNat ∧
      (exportOleanTyH env isExportSrc (exportOleanOrigIdx env isExportSrc k)).Wf ∧
      (exportOleanValH env isExportSrc isDefn true (exportOleanOrigIdx env isExportSrc k) pOff pLen).2.Wf)
    (hchain : ExportPhaseAChain env envAt fuel Env.empty envMod)
    (hpass : conix_check_batch env 0 env.conixEnv.tasks.size fuel < conixDeclineBit)
    (c : ConstantInfo .anon) (hc : c ∈ envMod.consts)
    (hty : c.toConstantVal.type = .const falseName []) : False := by
  obtain ⟨⟨⟨mp, _⟩, _⟩, _⟩ :=
    conIxABI_export_has_model_all V hMode hNotFail htl hMonoLim hTasks hchain hpass
  exact no_constant_of_False mp c hc hty

/-- **Consistency (`Empty`) for `modeExport` / `modeOlean` Direct Zero-Translation NbE:** -/
theorem conIxABI_export_no_proof_of_Empty_all (V : Type w) [SetTheory V]
    {env : ConIxPhaseAEnv} {envAt : UInt32 → Env .anon} {envMod : Env .anon} {fuel : Nat}
    (hMode : env.mode = modeExport ∨ env.mode = modeOlean)
    (hNotFail : env.failed = false)
    (htl : NbETimeline env.nativeEnv.ctx envAt)
    (hMonoLim : ∀ j k, j ≤ k → k < env.conixEnv.tasks.size →
      (env.conixEnv.tasks.taskDeclLimit.getD j 0).toNat ≤
      (env.conixEnv.tasks.taskDeclLimit.getD k 0).toNat)
    (hTasks : ∀ k, k < env.conixEnv.tasks.size →
      let flags := env.conixEnv.tasks.taskFlags.getD k 0
      let lim := env.conixEnv.tasks.taskDeclLimit.getD k 0
      let caps := env.conixEnv.tasks.taskCapsSnap.getD k 0
      let pOff := env.conixEnv.tasks.proofByteOff.getD k 0
      let pLen := env.conixEnv.tasks.proofByteLen.getD k 0
      let isExportSrc := (flags &&& taskFlagSrcExport) != 0
      let isThm := (flags &&& taskFlagIsThm) != 0
      let isDefn := (flags &&& taskFlagIsDefn) != 0
      (flags &&& taskFlagPhaseADecline) = 0 ∧
      (isExportSrc = true ∨ (flags &&& taskFlagSrcOlean) != 0) ∧
      (isThm = true ∨ isDefn = true ∨ (flags &&& taskFlagIsOpaque) != 0) ∧
      NbETaskCtx env.nativeEnv.ctx (exportOleanTaskCtx env caps) (envAt lim) lim.toNat ∧
      (exportOleanTyH env isExportSrc (exportOleanOrigIdx env isExportSrc k)).Wf ∧
      (exportOleanValH env isExportSrc isDefn true (exportOleanOrigIdx env isExportSrc k) pOff pLen).2.Wf)
    (hchain : ExportPhaseAChain env envAt fuel Env.empty envMod)
    (hpass : conix_check_batch env 0 env.conixEnv.tasks.size fuel < conixDeclineBit)
    (c : ConstantInfo .anon) (hc : c ∈ envMod.consts)
    (hty : c.toConstantVal.type = .const emptyName []) : False := by
  obtain ⟨⟨⟨mp, _⟩, _⟩, _⟩ :=
    conIxABI_export_has_model_all V hMode hNotFail htl hMonoLim hTasks hchain hpass
  exact no_constant_of_Empty mp c hc hty

#guard_kernel_axioms Ix.ConIx.Verify.checkOneExportOleanTaskBody_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.checkConIxBatchLoop_export_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.conIxABI_export_has_model_all [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.conIxABI_export_no_proof_of_False_all [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.conIxABI_export_no_proof_of_Empty_all [propext, Classical.choice, Quot.sound]

end Ix.ConIx.Verify
