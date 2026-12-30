import IxCK.ConIx.Verify.EpochTable
import IxCK.ConIx.Verify.BVarMask
import IxCK.ConIx.Verify.NonProofMask
import IxCK.ConIx.Verify.RenameFVar
import IxCK.ConIx.Verify.MachineRed
import IxCK.ConIx.Verify.FastSound
import IxCK.Kernel.Model.JudgeRules
import IxCK.Kernel.Model.Capstone
import IxCK.Kernel.Audit.Axioms

/-!
# Core ZFC Soundness Capstone for `ConIx-KHM` (`IxCK.ConIx.Audit.CoreCapstone`)

Composes all six machine-checked verification modules of `ConIx-KHM` (`Ix 0.6.0` "Bourbaki"):
1. `IxCK.ConIx.Verify.EpochTable` — epoch-stamped positive cache soundness & weakening monotonicity
2. `IxCK.ConIx.Verify.BVarMask` — 64-bit `bvarMask` invariants & closedness/substitution-skip soundness
3. `IxCK.ConIx.Verify.NonProofMask` — per-constant non-proof masks & proof-blanking soundness
4. `IxCK.ConIx.Verify.RenameFVar` — scoped canonical `fvar` reuse renaming-invariance
5. `IxCK.ConIx.Verify.MachineRed` — Krivine Head Machine (`WmArea`) reduction soundness into `Rules.Red`
6. `IxCK.ConIx.Verify.FastSound` — 17-way mutual soundness & `checkTypeFast_accept_sound` / `conIxFast_accept_sound`

Lifts every `ConIx-KHM` fast-path acceptance directly into `IxCK`'s existing ZFC model-existence
and consistency theorems (`Ix.Kernel.Model.foldRulesRoutes`, `EnvModelT`, `no_constant_of_False`,
`no_constant_of_Empty`), and enforces strict standard-axiom boundaries
(`⊆ [propext, Classical.choice, Quot.sound]`, zero `sorry`/`admit`/`axiom`/`native_decide`/`bv_decide`).
-/

set_option autoImplicit false

namespace Ix.ConIx.Audit

open Ix.ConIx
open Ix.ConIx.Verify
open Ix.Kernel (CheckMode Env Expr Key Level LevelParam ConstantVal ConstantInfo
  Declaration ReducibilityHint reservedBasisNames falseName emptyName
  natOpNames natDivModNames natOpGuard natOpDeps natOpStoredOk natOpEquations
  SetTheory)
open Ix.Kernel.Semantics (ConstantValRunJ ValueFrontRunJ NatEqsRunJ DivModCertRunJ
  DeclDefnRunJ DeclThmRunJ DeclOpaqueRunJ DeclRunJ DeclsRunJ IndRoutesJ)
open Ix.Kernel.Model (rulesJ rulesJ_thmValue judgeSound_rulesJ_of axiomBits_rulesJ
  EnvModelM EnvModelT ThmValOk declStep_preservesT foldRulesRoutes
  no_constant_of_False no_constant_of_Empty)

universe w

/-! ## 1. Lifting Fast-Path Acceptance into `IxCK` Declaration Records (`rulesJ`) -/

/-- Lift an accepted `checkTypeFast` run plus declaration front-door guards into
`ConstantValRunJ rulesJ (envAt declLimit) cv (zeta cv.type)`. -/
theorem conIxFast_constantValRunJ {envAt : UInt32 → Env .anon}
    {w : ConIxWorker} {declLimit capsSnap : UInt32} {tyId : ExprId} {fuel : Nat}
    {cv : ConstantVal .anon}
    (hw : WorkerInv envAt w)
    (hcs : CapsSound w.arena.env envAt declLimit capsSnap)
    (hTy : ExprDenotes w.arena tyId cv.type)
    (hLive : isScratchHandle tyId = false ∨ (w.arena.needsReset = false ∧ w.fvars.needsReset = false))
    (hAcc : FastAcceptOutcome (checkTypeFast w declLimit capsSnap tyId fuel).2)
    (hFresh : ((envAt declLimit).find? cv.name).isNone = true)
    (hNoRes : reservedBasisNames.contains cv.name = false)
    (hNoProj : cv.name.isProjFnShape = false)
    (hNodup : LevelParam.nodup cv.levelParams = true)
    (hTyLP : (zeta cv.type).allLevelParamsDefined cv.levelParams = true)
    (hTyRes : (zeta cv.type).constsResolve (envAt declLimit) = true) :
    ConstantValRunJ rulesJ (envAt declLimit) cv (zeta cv.type) := by
  obtain ⟨_, hTyBnd, hTyNoFV, hAnnTy, stype, u, hInfTy, hRedU⟩ :=
    checkTypeFast_accept_sound hw hcs hTy hLive hAcc
  exact ⟨hFresh, hNoRes, hNoProj, hNodup, hTyBnd, hTyNoFV, hAnnTy, hTyLP, hTyRes,
         ⟨stype, u, hInfTy, hRedU⟩⟩

/-- Lift an accepted `checkValTaskFast` run plus front-door guards into
`ConstantValRunJ rulesJ` and `ValueFrontRunJ rulesJ` (plus the Prop-sort zero-level witness
when `isThm = true`). -/
theorem conIxFast_valueFrontRunJ {envAt : UInt32 → Env .anon}
    {w : ConIxWorker} {declLimit capsSnap : UInt32} {isThm : Bool}
    {tyId valId : ExprId} {fuel : Nat}
    {cv : ConstantVal .anon} {val : Expr .anon}
    (hw : WorkerInv envAt w)
    (hcs : CapsSound w.arena.env envAt declLimit capsSnap)
    (hTy : ExprDenotes w.arena tyId cv.type)
    (hVal : ExprDenotes w.arena valId val)
    (hLiveTy : isScratchHandle tyId = false ∨ (w.arena.needsReset = false ∧ w.fvars.needsReset = false))
    (hLiveVal : isScratchHandle valId = false ∨ (w.arena.needsReset = false ∧ w.fvars.needsReset = false))
    (hAcc : FastAcceptOutcome (checkValTaskFast w declLimit capsSnap isThm tyId valId fuel).2)
    (hFresh : ((envAt declLimit).find? cv.name).isNone = true)
    (hNoRes : reservedBasisNames.contains cv.name = false)
    (hNoProj : cv.name.isProjFnShape = false)
    (hNodup : LevelParam.nodup cv.levelParams = true)
    (hTyLP : (zeta cv.type).allLevelParamsDefined cv.levelParams = true)
    (hTyRes : (zeta cv.type).constsResolve (envAt declLimit) = true)
    (hValLP : (zeta val).allLevelParamsDefined cv.levelParams = true)
    (hValRes : (zeta val).constsResolve (envAt declLimit) = true) :
    ConstantValRunJ rulesJ (envAt declLimit) cv (zeta cv.type) ∧
    ValueFrontRunJ rulesJ (envAt declLimit) cv val (zeta cv.type) (zeta val) ∧
    (isThm = true →
      ∃ stype u,
        rulesJ.infer (envAt declLimit) 0 (zeta cv.type) stype ∧
        rulesJ.sort (envAt declLimit) 0 stype u ∧
        (rulesJ (md := .anon)).isZero u) := by
  obtain ⟨_, hTyBnd, hTyNoFV, hValBnd, hValNoFV, hAnnTy, hAnnVal,
          ⟨stype, u, hInfTy, hRedU, hThmZ⟩, ⟨vtype, hInfVal, hDefEq⟩⟩ :=
    conIxFast_accept_sound hw hcs hTy hVal hLiveTy hLiveVal hAcc
  refine ⟨⟨hFresh, hNoRes, hNoProj, hNodup, hTyBnd, hTyNoFV, hAnnTy, hTyLP, hTyRes,
           ⟨stype, u, hInfTy, hRedU⟩⟩,
          ⟨hValBnd, hValNoFV, hAnnVal, hValLP, hValRes, ⟨vtype, hInfVal, hDefEq⟩⟩,
          fun ht => ⟨stype, u, hInfTy, hRedU, hThmZ ht⟩⟩

/-- Lift an accepted `checkValTaskFast` definition task into `DeclDefnRunJ rulesJ`. -/
theorem conIxFast_defnRunJ {envAt : UInt32 → Env .anon}
    {w : ConIxWorker} {declLimit capsSnap : UInt32}
    {tyId valId : ExprId} {fuel : Nat}
    {cv : ConstantVal .anon} {val : Expr .anon} {hint : ReducibilityHint}
    (hw : WorkerInv envAt w)
    (hcs : CapsSound w.arena.env envAt declLimit capsSnap)
    (hTy : ExprDenotes w.arena tyId cv.type)
    (hVal : ExprDenotes w.arena valId val)
    (hLiveTy : isScratchHandle tyId = false ∨ (w.arena.needsReset = false ∧ w.fvars.needsReset = false))
    (hLiveVal : isScratchHandle valId = false ∨ (w.arena.needsReset = false ∧ w.fvars.needsReset = false))
    (hAcc : FastAcceptOutcome (checkValTaskFast w declLimit capsSnap false tyId valId fuel).2)
    (hFresh : ((envAt declLimit).find? cv.name).isNone = true)
    (hNoRes : reservedBasisNames.contains cv.name = false)
    (hNoProj : cv.name.isProjFnShape = false)
    (hNodup : LevelParam.nodup cv.levelParams = true)
    (hTyLP : (zeta cv.type).allLevelParamsDefined cv.levelParams = true)
    (hTyRes : (zeta cv.type).constsResolve (envAt declLimit) = true)
    (hValLP : (zeta val).allLevelParamsDefined cv.levelParams = true)
    (hValRes : (zeta val).constsResolve (envAt declLimit) = true)
    (hNatOp : natOpNames.contains cv.name = true →
      let env₂ : Env .anon := ⟨.defnInfo ⟨cv.name, cv.levelParams, zeta cv.type⟩ (zeta val) hint :: (envAt declLimit).consts⟩
      natOpGuard env₂ cv.name = true ∧
      (natOpDeps cv.name).all (natOpStoredOk env₂) = true ∧
      NatEqsRunJ rulesJ (envAt declLimit)
        ((natOpEquations 0 cv.name).map fun eq =>
          (Expr.substConst0 cv.name (zeta val) eq.1,
           Expr.substConst0 cv.name (zeta val) eq.2)))
    (hDivMod : natDivModNames.contains cv.name = true →
      let env₂ : Env .anon := ⟨.defnInfo ⟨cv.name, cv.levelParams, zeta cv.type⟩ (zeta val) hint :: (envAt declLimit).consts⟩
      DivModCertRunJ rulesJ (envAt declLimit) env₂ cv.name (zeta val)) :
    DeclDefnRunJ rulesJ (envAt declLimit) cv val hint
      ⟨.defnInfo ⟨cv.name, cv.levelParams, zeta cv.type⟩ (zeta val) hint :: (envAt declLimit).consts⟩ := by
  obtain ⟨hCV, hVF, _⟩ :=
    conIxFast_valueFrontRunJ hw hcs hTy hVal hLiveTy hLiveVal hAcc
      hFresh hNoRes hNoProj hNodup hTyLP hTyRes hValLP hValRes
  exact ⟨zeta cv.type, zeta val, hCV, hVF, rfl, hNatOp, hDivMod⟩

/-- Lift an accepted `checkValTaskFast` theorem task (`isThm = true`) into `DeclThmRunJ rulesJ`. -/
theorem conIxFast_thmRunJ {envAt : UInt32 → Env .anon}
    {w : ConIxWorker} {declLimit capsSnap : UInt32}
    {tyId valId : ExprId} {fuel : Nat}
    {cv : ConstantVal .anon} {val : Expr .anon}
    (hw : WorkerInv envAt w)
    (hcs : CapsSound w.arena.env envAt declLimit capsSnap)
    (hTy : ExprDenotes w.arena tyId cv.type)
    (hVal : ExprDenotes w.arena valId val)
    (hLiveTy : isScratchHandle tyId = false ∨ (w.arena.needsReset = false ∧ w.fvars.needsReset = false))
    (hLiveVal : isScratchHandle valId = false ∨ (w.arena.needsReset = false ∧ w.fvars.needsReset = false))
    (hAcc : FastAcceptOutcome (checkValTaskFast w declLimit capsSnap true tyId valId fuel).2)
    (hFresh : ((envAt declLimit).find? cv.name).isNone = true)
    (hNoRes : reservedBasisNames.contains cv.name = false)
    (hNoProj : cv.name.isProjFnShape = false)
    (hNodup : LevelParam.nodup cv.levelParams = true)
    (hTyLP : (zeta cv.type).allLevelParamsDefined cv.levelParams = true)
    (hTyRes : (zeta cv.type).constsResolve (envAt declLimit) = true)
    (hValLP : (zeta val).allLevelParamsDefined cv.levelParams = true)
    (hValRes : (zeta val).constsResolve (envAt declLimit) = true) :
    DeclThmRunJ rulesJ (envAt declLimit) cv val
      ⟨.thmInfo ⟨cv.name, cv.levelParams, zeta cv.type⟩ (zeta val) :: (envAt declLimit).consts⟩ := by
  obtain ⟨hCV, hVF, hProp⟩ :=
    conIxFast_valueFrontRunJ hw hcs hTy hVal hLiveTy hLiveVal hAcc
      hFresh hNoRes hNoProj hNodup hTyLP hTyRes hValLP hValRes
  exact ⟨zeta cv.type, zeta val, hCV, hProp rfl, hVF, rfl⟩

/-- Lift an accepted `checkValTaskFast` opaque task into `DeclOpaqueRunJ rulesJ`. -/
theorem conIxFast_opaqueRunJ {envAt : UInt32 → Env .anon}
    {w : ConIxWorker} {declLimit capsSnap : UInt32}
    {tyId valId : ExprId} {fuel : Nat}
    {cv : ConstantVal .anon} {val : Expr .anon}
    (hw : WorkerInv envAt w)
    (hcs : CapsSound w.arena.env envAt declLimit capsSnap)
    (hTy : ExprDenotes w.arena tyId cv.type)
    (hVal : ExprDenotes w.arena valId val)
    (hLiveTy : isScratchHandle tyId = false ∨ (w.arena.needsReset = false ∧ w.fvars.needsReset = false))
    (hLiveVal : isScratchHandle valId = false ∨ (w.arena.needsReset = false ∧ w.fvars.needsReset = false))
    (hAcc : FastAcceptOutcome (checkValTaskFast w declLimit capsSnap false tyId valId fuel).2)
    (hFresh : ((envAt declLimit).find? cv.name).isNone = true)
    (hNoRes : reservedBasisNames.contains cv.name = false)
    (hNoProj : cv.name.isProjFnShape = false)
    (hNodup : LevelParam.nodup cv.levelParams = true)
    (hTyLP : (zeta cv.type).allLevelParamsDefined cv.levelParams = true)
    (hTyRes : (zeta cv.type).constsResolve (envAt declLimit) = true)
    (hValLP : (zeta val).allLevelParamsDefined cv.levelParams = true)
    (hValRes : (zeta val).constsResolve (envAt declLimit) = true) :
    DeclOpaqueRunJ rulesJ (envAt declLimit) cv val
      ⟨.axiomInfo ⟨cv.name, cv.levelParams, zeta cv.type⟩ :: (envAt declLimit).consts⟩ := by
  obtain ⟨hCV, hVF, _⟩ :=
    conIxFast_valueFrontRunJ hw hcs hTy hVal hLiveTy hLiveVal hAcc
      hFresh hNoRes hNoProj hNodup hTyLP hTyRes hValLP hValRes
  exact ⟨zeta cv.type, zeta val, hCV, hVF, rfl⟩

/-! ## 2. Hybrid Fast-Path / Fallback Declaration Stream & ZFC Model Existence -/

/-- A single declaration step accepted either via `ConIx-KHM`'s fast path (`checkValTaskFast`
returning `1 = acceptVerdict32`) for definitions, theorems, and opaques, or via `IxCK`'s
verified rules-tier record (`DeclRunJ rulesJ (IndRoutesJ rulesJ)`) for basis, axiom,
inductive, quotient, or fallback-checked declarations. -/
inductive ConIxFastStep : Env .anon → Declaration .anon → Env .anon → Prop where
  | defnFast {envAt : UInt32 → Env .anon} {w : ConIxWorker} {declLimit capsSnap : UInt32}
      {tyId valId : ExprId} {fuel : Nat}
      {cv : ConstantVal .anon} {val : Expr .anon} {hint : ReducibilityHint}
      (hw : WorkerInv envAt w)
      (hcs : CapsSound w.arena.env envAt declLimit capsSnap)
      (hTy : ExprDenotes w.arena tyId cv.type)
      (hVal : ExprDenotes w.arena valId val)
      (hLiveTy : isScratchHandle tyId = false ∨ (w.arena.needsReset = false ∧ w.fvars.needsReset = false))
      (hLiveVal : isScratchHandle valId = false ∨ (w.arena.needsReset = false ∧ w.fvars.needsReset = false))
      (hAcc : FastAcceptOutcome (checkValTaskFast w declLimit capsSnap false tyId valId fuel).2)
      (hFresh : ((envAt declLimit).find? cv.name).isNone = true)
      (hNoRes : reservedBasisNames.contains cv.name = false)
      (hNoProj : cv.name.isProjFnShape = false)
      (hNodup : LevelParam.nodup cv.levelParams = true)
      (hTyLP : (zeta cv.type).allLevelParamsDefined cv.levelParams = true)
      (hTyRes : (zeta cv.type).constsResolve (envAt declLimit) = true)
      (hValLP : (zeta val).allLevelParamsDefined cv.levelParams = true)
      (hValRes : (zeta val).constsResolve (envAt declLimit) = true)
      (hNatOp : natOpNames.contains cv.name = true →
        let env₂ : Env .anon := ⟨.defnInfo ⟨cv.name, cv.levelParams, zeta cv.type⟩ (zeta val) hint :: (envAt declLimit).consts⟩
        natOpGuard env₂ cv.name = true ∧
        (natOpDeps cv.name).all (natOpStoredOk env₂) = true ∧
        NatEqsRunJ rulesJ (envAt declLimit)
          ((natOpEquations 0 cv.name).map fun eq =>
            (Expr.substConst0 cv.name (zeta val) eq.1,
             Expr.substConst0 cv.name (zeta val) eq.2)))
      (hDivMod : natDivModNames.contains cv.name = true →
        let env₂ : Env .anon := ⟨.defnInfo ⟨cv.name, cv.levelParams, zeta cv.type⟩ (zeta val) hint :: (envAt declLimit).consts⟩
        DivModCertRunJ rulesJ (envAt declLimit) env₂ cv.name (zeta val)) :
      ConIxFastStep (envAt declLimit) (.defnDecl cv val hint)
        ⟨.defnInfo ⟨cv.name, cv.levelParams, zeta cv.type⟩ (zeta val) hint :: (envAt declLimit).consts⟩
  | thmFast {envAt : UInt32 → Env .anon} {w : ConIxWorker} {declLimit capsSnap : UInt32}
      {tyId valId : ExprId} {fuel : Nat}
      {cv : ConstantVal .anon} {val : Expr .anon}
      (hw : WorkerInv envAt w)
      (hcs : CapsSound w.arena.env envAt declLimit capsSnap)
      (hTy : ExprDenotes w.arena tyId cv.type)
      (hVal : ExprDenotes w.arena valId val)
      (hLiveTy : isScratchHandle tyId = false ∨ (w.arena.needsReset = false ∧ w.fvars.needsReset = false))
      (hLiveVal : isScratchHandle valId = false ∨ (w.arena.needsReset = false ∧ w.fvars.needsReset = false))
      (hAcc : FastAcceptOutcome (checkValTaskFast w declLimit capsSnap true tyId valId fuel).2)
      (hFresh : ((envAt declLimit).find? cv.name).isNone = true)
      (hNoRes : reservedBasisNames.contains cv.name = false)
      (hNoProj : cv.name.isProjFnShape = false)
      (hNodup : LevelParam.nodup cv.levelParams = true)
      (hTyLP : (zeta cv.type).allLevelParamsDefined cv.levelParams = true)
      (hTyRes : (zeta cv.type).constsResolve (envAt declLimit) = true)
      (hValLP : (zeta val).allLevelParamsDefined cv.levelParams = true)
      (hValRes : (zeta val).constsResolve (envAt declLimit) = true) :
      ConIxFastStep (envAt declLimit) (.thmDecl cv val)
        ⟨.thmInfo ⟨cv.name, cv.levelParams, zeta cv.type⟩ (zeta val) :: (envAt declLimit).consts⟩
  | opaqueFast {envAt : UInt32 → Env .anon} {w : ConIxWorker} {declLimit capsSnap : UInt32}
      {tyId valId : ExprId} {fuel : Nat}
      {cv : ConstantVal .anon} {val : Expr .anon}
      (hw : WorkerInv envAt w)
      (hcs : CapsSound w.arena.env envAt declLimit capsSnap)
      (hTy : ExprDenotes w.arena tyId cv.type)
      (hVal : ExprDenotes w.arena valId val)
      (hLiveTy : isScratchHandle tyId = false ∨ (w.arena.needsReset = false ∧ w.fvars.needsReset = false))
      (hLiveVal : isScratchHandle valId = false ∨ (w.arena.needsReset = false ∧ w.fvars.needsReset = false))
      (hAcc : FastAcceptOutcome (checkValTaskFast w declLimit capsSnap false tyId valId fuel).2)
      (hFresh : ((envAt declLimit).find? cv.name).isNone = true)
      (hNoRes : reservedBasisNames.contains cv.name = false)
      (hNoProj : cv.name.isProjFnShape = false)
      (hNodup : LevelParam.nodup cv.levelParams = true)
      (hTyLP : (zeta cv.type).allLevelParamsDefined cv.levelParams = true)
      (hTyRes : (zeta cv.type).constsResolve (envAt declLimit) = true)
      (hValLP : (zeta val).allLevelParamsDefined cv.levelParams = true)
      (hValRes : (zeta val).constsResolve (envAt declLimit) = true) :
      ConIxFastStep (envAt declLimit) (.opaqueDecl cv val)
        ⟨.axiomInfo ⟨cv.name, cv.levelParams, zeta cv.type⟩ :: (envAt declLimit).consts⟩
  | rulesStep {env env₂ : Env .anon} {d : Declaration .anon} :
      DeclRunJ rulesJ (IndRoutesJ rulesJ env) env d env₂ →
      ConIxFastStep env d env₂

/-- Every `ConIxFastStep` refines `DeclRunJ rulesJ (IndRoutesJ rulesJ)`. -/
theorem ConIxFastStep.toDeclRunJ {env env₂ : Env .anon} {d : Declaration .anon}
    (h : ConIxFastStep env d env₂) :
    DeclRunJ rulesJ (IndRoutesJ rulesJ env) env d env₂ := by
  cases h with
  | defnFast hw hcs hTy hVal hLT hLV hAcc hF hNR hNP hNd hTL hTR hVL hVR hNO hDM =>
    exact conIxFast_defnRunJ hw hcs hTy hVal hLT hLV hAcc hF hNR hNP hNd hTL hTR hVL hVR hNO hDM
  | thmFast hw hcs hTy hVal hLT hLV hAcc hF hNR hNP hNd hTL hTR hVL hVR =>
    exact conIxFast_thmRunJ hw hcs hTy hVal hLT hLV hAcc hF hNR hNP hNd hTL hTR hVL hVR
  | opaqueFast hw hcs hTy hVal hLT hLV hAcc hF hNR hNP hNd hTL hTR hVL hVR =>
    exact conIxFast_opaqueRunJ hw hcs hTy hVal hLT hLV hAcc hF hNR hNP hNd hTL hTR hVL hVR
  | rulesStep hR => exact hR

/-- A full declaration stream accepted by the hybrid `ConIx-KHM` fast-path + fallback pipeline. -/
inductive ConIxFastDeclsRun : Env .anon → List (Declaration .anon) → Env .anon → Prop where
  | nil {env : Env .anon} : ConIxFastDeclsRun env [] env
  | cons {env env₁ env₂ : Env .anon} {d : Declaration .anon} {ds : List (Declaration .anon)} :
      ConIxFastStep env d env₁ →
      ConIxFastDeclsRun env₁ ds env₂ →
      ConIxFastDeclsRun env (d :: ds) env₂

/-- Every `ConIxFastDeclsRun` stream refines `DeclsRunJ rulesJ (IndRoutesJ rulesJ)`. -/
theorem ConIxFastDeclsRun.toDeclsRunJ {env env' : Env .anon} {ds : List (Declaration .anon)}
    (h : ConIxFastDeclsRun env ds env') :
    DeclsRunJ rulesJ (IndRoutesJ rulesJ) env ds env' := by
  induction h with
  | nil => exact .nil
  | cons hd _ ih => exact .cons hd.toDeclRunJ ih

/-- **Single-Step ZFC Model Preservation for `ConIx-KHM`:**
Any `ConIxFastStep` preserves `EnvModelT V μ` (a ZFC set-theoretic model with theorem values
and η-family closure) for every ZFC universe `V` and check mode `μ`. -/
theorem conIxFast_step_preserves_model (V : Type w) [SetTheory V] {μ : CheckMode}
    {env env₂ : Env .anon} {d : Declaration .anon}
    (hM : EnvModelT V μ env) (hstep : ConIxFastStep env d env₂) :
    EnvModelT V μ env₂ :=
  foldRulesRoutes (.cons hstep.toDeclRunJ .nil) hM

/-- **ZFC Model Existence Capstone (`conIxFast_has_model`):**
Every declaration stream accepted from `Env.empty` by `ConIx-KHM` (`ConIxFastDeclsRun`)
admits a full ZFC set-theoretic model `EnvModelT V μ env'` (hence `∃ mp : EnvModelM V μ env', ThmValOk mp`)
in every ZFC universe `V [SetTheory V]`! -/
theorem conIxFast_has_model (V : Type w) [SetTheory V] {μ : CheckMode}
    {ds : List (Declaration .anon)} {env' : Env .anon}
    (hrun : ConIxFastDeclsRun Env.empty ds env') :
    EnvModelT V μ env' :=
  foldRulesRoutes hrun.toDeclsRunJ EnvModelT.empty

/-- **ZFC Consistency Capstone — No Proof of `False` (`conIxFast_no_proof_of_False`):**
No declaration stream accepted from `Env.empty` by `ConIx-KHM` can ever install a constant
whose type is `False` (`.const falseName []`)! -/
theorem conIxFast_no_proof_of_False (V : Type w) [SetTheory V] {μ : CheckMode}
    {ds : List (Declaration .anon)} {env' : Env .anon}
    (hrun : ConIxFastDeclsRun Env.empty ds env')
    (c : ConstantInfo .anon) (hc : c ∈ env'.consts)
    (hty : c.toConstantVal.type = .const falseName []) : False := by
  obtain ⟨⟨mp, _⟩, _⟩ := conIxFast_has_model V (μ := μ) hrun
  exact no_constant_of_False mp c hc hty

/-- **ZFC Consistency Capstone — No Proof of `Empty` (`conIxFast_no_proof_of_Empty`):**
No declaration stream accepted from `Env.empty` by `ConIx-KHM` can ever install a constant
whose type is `Empty` (`.const emptyName []`)! -/
theorem conIxFast_no_proof_of_Empty (V : Type w) [SetTheory V] {μ : CheckMode}
    {ds : List (Declaration .anon)} {env' : Env .anon}
    (hrun : ConIxFastDeclsRun Env.empty ds env')
    (c : ConstantInfo .anon) (hc : c ∈ env'.consts)
    (hty : c.toConstantVal.type = .const emptyName []) : False := by
  obtain ⟨⟨mp, _⟩, _⟩ := conIxFast_has_model V (μ := μ) hrun
  exact no_constant_of_Empty mp c hc hty

/-- **Direct Single-Task ZFC Refutation — No Accepted Proof of `False`:**
Given any modeled prefix environment `EnvModelT V μ (envAt declLimit)`, `checkValTaskFast`
can NEVER return `1` (`acceptVerdict32`) on a theorem whose type is `False` (`.const falseName []`)! -/
theorem conIxFast_accept_no_proof_of_False (V : Type w) [SetTheory V] {μ : CheckMode}
    {envAt : UInt32 → Env .anon} {w : ConIxWorker} {declLimit capsSnap : UInt32}
    {tyId valId : ExprId} {fuel : Nat}
    {cv : ConstantVal .anon} {val : Expr .anon}
    (hM : EnvModelT V μ (envAt declLimit))
    (hw : WorkerInv envAt w)
    (hcs : CapsSound w.arena.env envAt declLimit capsSnap)
    (hTy : ExprDenotes w.arena tyId cv.type)
    (hVal : ExprDenotes w.arena valId val)
    (hLiveTy : isScratchHandle tyId = false ∨ (w.arena.needsReset = false ∧ w.fvars.needsReset = false))
    (hLiveVal : isScratchHandle valId = false ∨ (w.arena.needsReset = false ∧ w.fvars.needsReset = false))
    (hAcc : FastAcceptOutcome (checkValTaskFast w declLimit capsSnap true tyId valId fuel).2)
    (hFresh : ((envAt declLimit).find? cv.name).isNone = true)
    (hNoRes : reservedBasisNames.contains cv.name = false)
    (hNoProj : cv.name.isProjFnShape = false)
    (hNodup : LevelParam.nodup cv.levelParams = true)
    (hTyLP : (zeta cv.type).allLevelParamsDefined cv.levelParams = true)
    (hTyRes : (zeta cv.type).constsResolve (envAt declLimit) = true)
    (hValLP : (zeta val).allLevelParamsDefined cv.levelParams = true)
    (hValRes : (zeta val).constsResolve (envAt declLimit) = true)
    (hFalseTy : cv.type = .const falseName []) : False := by
  have hStep : ConIxFastStep (envAt declLimit) (.thmDecl cv val)
      ⟨.thmInfo ⟨cv.name, cv.levelParams, zeta cv.type⟩ (zeta val) :: (envAt declLimit).consts⟩ :=
    .thmFast hw hcs hTy hVal hLiveTy hLiveVal hAcc hFresh hNoRes hNoProj hNodup hTyLP hTyRes hValLP hValRes
  obtain ⟨⟨mp, _⟩, _⟩ := conIxFast_step_preserves_model V hM hStep
  refine no_constant_of_False mp
    (.thmInfo ⟨cv.name, cv.levelParams, zeta cv.type⟩ (zeta val))
    (List.Mem.head _) ?_
  dsimp only [ConstantInfo.toConstantVal]
  rw [hFalseTy]; rfl

/-- **Direct Single-Task ZFC Refutation — No Accepted Proof of `Empty`:**
Given any modeled prefix environment `EnvModelT V μ (envAt declLimit)`, `checkValTaskFast`
can NEVER return `1` (`acceptVerdict32`) on a definition/opaque whose type is `Empty`
(`.const emptyName []`)! -/
theorem conIxFast_accept_no_proof_of_Empty (V : Type w) [SetTheory V] {μ : CheckMode}
    {envAt : UInt32 → Env .anon} {w : ConIxWorker} {declLimit capsSnap : UInt32}
    {tyId valId : ExprId} {fuel : Nat}
    {cv : ConstantVal .anon} {val : Expr .anon}
    (hM : EnvModelT V μ (envAt declLimit))
    (hw : WorkerInv envAt w)
    (hcs : CapsSound w.arena.env envAt declLimit capsSnap)
    (hTy : ExprDenotes w.arena tyId cv.type)
    (hVal : ExprDenotes w.arena valId val)
    (hLiveTy : isScratchHandle tyId = false ∨ (w.arena.needsReset = false ∧ w.fvars.needsReset = false))
    (hLiveVal : isScratchHandle valId = false ∨ (w.arena.needsReset = false ∧ w.fvars.needsReset = false))
    (hAcc : FastAcceptOutcome (checkValTaskFast w declLimit capsSnap false tyId valId fuel).2)
    (hFresh : ((envAt declLimit).find? cv.name).isNone = true)
    (hNoRes : reservedBasisNames.contains cv.name = false)
    (hNoProj : cv.name.isProjFnShape = false)
    (hNodup : LevelParam.nodup cv.levelParams = true)
    (hTyLP : (zeta cv.type).allLevelParamsDefined cv.levelParams = true)
    (hTyRes : (zeta cv.type).constsResolve (envAt declLimit) = true)
    (hValLP : (zeta val).allLevelParamsDefined cv.levelParams = true)
    (hValRes : (zeta val).constsResolve (envAt declLimit) = true)
    (hEmptyTy : cv.type = .const emptyName []) : False := by
  have hStep : ConIxFastStep (envAt declLimit) (.opaqueDecl cv val)
      ⟨.axiomInfo ⟨cv.name, cv.levelParams, zeta cv.type⟩ :: (envAt declLimit).consts⟩ :=
    .opaqueFast hw hcs hTy hVal hLiveTy hLiveVal hAcc hFresh hNoRes hNoProj hNodup hTyLP hTyRes hValLP hValRes
  obtain ⟨⟨mp, _⟩, _⟩ := conIxFast_step_preserves_model V hM hStep
  refine no_constant_of_Empty mp
    (.axiomInfo ⟨cv.name, cv.levelParams, zeta cv.type⟩)
    (List.Mem.head _) ?_
  dsimp only [ConstantInfo.toConstantVal]
  rw [hEmptyTy]; rfl

/-! ## 3. Machine-Checked Standard-Axiom Audit (`⊆ [propext, Classical.choice, Quot.sound]`) -/

#guard_module_axioms
  IxCK.ConIx.Verify.EpochTable
  IxCK.ConIx.Verify.BVarMask
  IxCK.ConIx.Verify.NonProofMask
  IxCK.ConIx.Verify.RenameFVar
  IxCK.ConIx.Verify.MachineRed
  IxCK.ConIx.Verify.FastSound

#guard_kernel_axioms Ix.ConIx.Verify.checkTypeFast_accept_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.conIxFast_accept_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Audit.conIxFast_has_model [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Audit.conIxFast_no_proof_of_False [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Audit.conIxFast_no_proof_of_Empty [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Audit.conIxFast_accept_no_proof_of_False [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Audit.conIxFast_accept_no_proof_of_Empty [propext, Classical.choice, Quot.sound]

end Ix.ConIx.Audit
