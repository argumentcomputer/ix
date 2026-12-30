module

public import IxCK.ConIx.Verify.MachineRedPrims
import all IxCK.ConIx.Verify.MachineRedLvls
import all IxCK.Kernel.Verify.Level

public section

set_option autoImplicit false

namespace Ix.ConIx.Verify

open Ix.ConIx
open Ix.Kernel (Env Expr Key Level LevelParam Literal BinderMeta ConstantInfo ConstantVal
  RecRule ProjEntry PropWhen EnvExt StoreClosed unfoldDefinition natLitSupported
  strLitSupported natOpStored natOpResult natLitToConstructor rawNatLit?
  piResidual recFireComparands isProofFast isUnitLikeTy natName natZeroName natSuccName
  natPredName natAddName natSubName natMulName natPowName natDivName natModName natGcdName
  natLandName natLorName natXorName natShiftLeftName natShiftRightName natBeqName natBleName
  stringName boolFalseName boolTrueName punitName)
open Ix.Kernel.Rules (Grade FireSem natBinOpNames)

private local instance (priority := high) : BEq UInt8 := ⟨beqU8⟩
private local instance (priority := high) : BEq UInt32 := ⟨beqU32⟩
private local instance (priority := high) : BEq UInt64 := ⟨beqU64⟩
private local instance (priority := high) : BEq Nat := ⟨Nat.beq⟩
private local instance (priority := high) : BEq Bool := ⟨beqBool⟩

/-! ### 7.5 4-Way Mutual Krivine Head Machine (`wmNatLit`, `wmIota`, `wmFinishStuck`, `wmRunLoop`, `wmRun`) -/

/-- Postcondition of `wmNatLit` (`Red.natSucc`, `Red.natPred`, `Red.natOp`). -/
@[expose] def WmNatLitPost (envAt : UInt32 → Env .anon) (st : WmState)
    (argBase : UInt32) (Head : Expr .anon) (args : List (Expr .anon))
    (res : WmState × ExprId) : Prop :=
  let (st', r) := res
  ArenaExt st.arena st'.arena ∧
  WmFullStateInv envAt st' ∧
  st'.curEpoch = st.curEpoch ∧ st'.taskLimit = st.taskLimit ∧
  st'.taskCaps = st.taskCaps ∧ st.maxReadLim.toNat ≤ st'.maxReadLim.toNat ∧
  st'.wm.argCap = st.wm.argCap ∧
  st'.wm.projCap = st.wm.projCap ∧
  st'.wm.projSp = st.wm.projSp ∧
  (∀ idx : Nat, idx < st.wm.projSp.toNat →
    st'.wm.projStruct.getD idx 0 = st.wm.projStruct.getD idx 0 ∧
    st'.wm.projField.getD idx 0 = st.wm.projField.getD idx 0 ∧
    st'.wm.projArgMark.getD idx 0 = st.wm.projArgMark.getD idx 0) ∧
  if r = notFound32 then
    st'.wm.argSp = st.wm.argSp ∧
    (∀ idx : UInt32, idx.toNat < st.wm.argSp.toNat → st'.wm.argAt idx = st.wm.argAt idx)
  else if isSentinel32 r = true then
    ∀ idx : UInt32, idx.toNat < argBase.toNat → st'.wm.argAt idx = st.wm.argAt idx
  else
    ∃ (nConsumed : Nat) (Out : Expr .anon),
      nConsumed ≤ args.length ∧
      st'.wm.argSp.toNat = st.wm.argSp.toNat - nConsumed ∧
      argBase.toNat ≤ st'.wm.argSp.toNat ∧
      (∀ idx : UInt32, idx.toNat < st'.wm.argSp.toNat → st'.wm.argAt idx = st.wm.argAt idx) ∧
      ExprDenotes st'.arena r Out ∧
      ArgStackDenotes st'.arena st'.wm argBase st'.wm.argSp (args.drop nConsumed) ∧
      (∀ S : Nat → Prop, FVarsOrdered S Out) ∧
      ∀ (lim caps : UInt32) (d : Nat),
        st'.maxReadLim.toNat ≤ lim.toNat →
        capsCompatible st.taskCaps caps = true →
        CapsSound st.arena.env envAt lim caps →
        KhmRedLE (envAt lim) d (Expr.mkAppN Head args) (Expr.mkAppN Out (args.drop nConsumed))

/-- Unified postcondition of `wmRunLoop` and `wmFinishStuck` covering all 5 `WmStepRes` outcomes. -/
@[expose] def WmStepPost (envAt : UInt32 → Env .anon) (st : WmState)
    (rootArgBase projBase : UInt32) (Target : Expr .anon)
    (res : WmState × WmStepRes) : Prop :=
  let (st', sr) := res
  ArenaExt st.arena st'.arena ∧
  WmFullStateInv envAt st' ∧
  st'.curEpoch = st.curEpoch ∧ st'.taskLimit = st.taskLimit ∧
  st'.taskCaps = st.taskCaps ∧ st.maxReadLim.toNat ≤ st'.maxReadLim.toNat ∧
  st'.wm.argCap = st.wm.argCap ∧
  st'.wm.projCap = st.wm.projCap ∧
  (∀ idx : UInt32, idx.toNat < rootArgBase.toNat → st'.wm.argAt idx = st.wm.argAt idx) ∧
  (∀ idx : Nat, idx < projBase.toNat →
    st'.wm.projStruct.getD idx 0 = st.wm.projStruct.getD idx 0 ∧
    st'.wm.projField.getD idx 0 = st.wm.projField.getD idx 0 ∧
    st'.wm.projArgMark.getD idx 0 = st.wm.projArgMark.getD idx 0) ∧
  match sr with
  | .done out =>
    st'.wm.argSp = rootArgBase ∧
    st'.wm.projSp = projBase ∧
    ∃ Out, ExprDenotes st'.arena out Out ∧
      (∀ S : Nat → Prop, FVarsOrdered S Target → FVarsOrdered S Out) ∧
      ∀ (lim caps : UInt32) (d : Nat),
        st'.maxReadLim.toNat ≤ lim.toNat →
        capsCompatible st.taskCaps caps = true →
        CapsSound st.arena.env envAt lim caps →
        KhmRedLE (envAt lim) d Target Out
  | .needBeta ty body arg ab pb =>
    pb = projBase ∧
    rootArgBase.toNat ≤ ab.toNat ∧
    ab.toNat ≤ st'.wm.argSp.toNat ∧
    projBase.toNat ≤ st'.wm.projSp.toNat ∧
    ∃ (Dom Body Arg : Expr .anon) (remArgs : List (Expr .anon)) (curCtx : Expr .anon → Expr .anon),
      ExprDenotes st'.arena ty Dom ∧
      ExprDenotes st'.arena body Body ∧
      ExprDenotes st'.arena arg Arg ∧
      ArgStackDenotes st'.arena st'.wm ab st'.wm.argSp remArgs ∧
      ProjStackDenotes st'.arena st'.wm projBase rootArgBase st'.wm.projSp ab curCtx ∧
      (∀ S : Nat → Prop, FVarsOrdered S Target →
        FVarsOrdered S Dom ∧ FVarsOrdered S Body ∧ FVarsOrdered S Arg ∧
        (∀ X : Expr .anon, FVarsOrdered S X → FVarsOrdered S (curCtx (Expr.mkAppN X remArgs)))) ∧
      ∀ (lim caps : UInt32) (d : Nat) (Ta : Expr .anon),
        st'.maxReadLim.toNat ≤ lim.toNat →
        capsCompatible st.taskCaps caps = true →
        CapsSound st.arena.env envAt lim caps →
        KhmInfer (envAt lim) .io d (zeta Arg) Ta →
        KhmDefEq (envAt lim) d Ta (zeta Dom) →
        zeta (Body.instantiate1 Arg 0) = (zeta Body).instantiate1 (zeta Arg) 0 →
        KhmRedLE (envAt lim) d Target (curCtx (Expr.mkAppN (Body.instantiate1 Arg 0) remArgs))
  | .needProjCert ctorTy cBase cCount fVal oAB oPB =>
    oPB = projBase ∧
    rootArgBase.toNat ≤ oAB.toNat ∧
    oAB.toNat ≤ cBase.toNat ∧
    st'.wm.argSp.toNat = cBase.toNat + cCount.toNat ∧
    projBase.toNat ≤ st'.wm.projSp.toNat ∧
    ∃ (CtorTy FVal : Expr .anon) (cArgs outerArgs : List (Expr .anon)) (curCtx : Expr .anon → Expr .anon),
      ExprDenotes st'.arena ctorTy CtorTy ∧
      ExprDenotes st'.arena fVal FVal ∧
      ArgStackDenotes st'.arena st'.wm cBase st'.wm.argSp cArgs ∧
      ArgStackDenotes st'.arena st'.wm oAB cBase outerArgs ∧
      ProjStackDenotes st'.arena st'.wm projBase rootArgBase st'.wm.projSp oAB curCtx ∧
      (∀ S : Nat → Prop, FVarsOrdered S Target →
        FVarsOrdered S CtorTy ∧ (∀ a ∈ cArgs, FVarsOrdered S a) ∧
        FVarsOrdered S (curCtx (Expr.mkAppN FVal outerArgs))) ∧
      ∀ (lim caps : UInt32) (d : Nat),
        st'.maxReadLim.toNat ≤ lim.toNat →
        capsCompatible st.taskCaps caps = true →
        CapsSound st.arena.env envAt lim caps →
        KhmCerts (envAt lim) d true (zeta CtorTy) (cArgs.map zeta) →
        KhmRedLE (envAt lim) d Target (curCtx (Expr.mkAppN FVal outerArgs))
  | .needIotaCert recTy ctorTy recArgBase majorIdx rulePrefix
      majArgBase ctorParams nfields majPrep rhsApp needParamsEq needIdxEq oAB oPB =>
    oPB = projBase ∧
    rootArgBase.toNat ≤ oAB.toNat ∧
    oAB.toNat ≤ recArgBase.toNat ∧
    recArgBase + (majorIdx + (1 : UInt32)) = majArgBase ∧
    recArgBase.toNat + (majorIdx.toNat + 1) = majArgBase.toNat ∧
    ctorParams.toNat ≤ rulePrefix.toNat ∧
    rulePrefix.toNat ≤ majorIdx.toNat ∧
    ctorParams.toNat + nfields.toNat < 2 ^ 32 ∧
    st'.wm.argSp.toNat = majArgBase.toNat + (ctorParams.toNat + nfields.toNat) ∧
    projBase.toNat ≤ st'.wm.projSp.toNat ∧
    ∃ (RecTy CtorTy MajPrep RhsApp : Expr .anon)
      (remRecArgs headRecArgs majArgs : List (Expr .anon))
      (curCtx : Expr .anon → Expr .anon),
      ExprDenotes st'.arena recTy RecTy ∧
      ExprDenotes st'.arena ctorTy CtorTy ∧
      ExprDenotes st'.arena majPrep MajPrep ∧
      ExprDenotes st'.arena rhsApp RhsApp ∧
      headRecArgs.length = majorIdx.toNat + 1 ∧
      ArgStackDenotes st'.arena st'.wm oAB recArgBase remRecArgs ∧
      ArgStackDenotes st'.arena st'.wm recArgBase majArgBase headRecArgs ∧
      ArgStackDenotes st'.arena st'.wm majArgBase st'.wm.argSp majArgs ∧
      ProjStackDenotes st'.arena st'.wm projBase rootArgBase st'.wm.projSp oAB curCtx ∧
      (∀ S : Nat → Prop, FVarsOrdered S Target →
        FVarsOrdered S RecTy ∧ FVarsOrdered S CtorTy ∧ FVarsOrdered S MajPrep ∧
        (∀ a ∈ headRecArgs, FVarsOrdered S a) ∧
        (∀ a ∈ majArgs, FVarsOrdered S a) ∧
        FVarsOrdered S (curCtx (Expr.mkAppN RhsApp remRecArgs))) ∧
      ∀ (lim caps : UInt32) (d : Nat),
        st'.maxReadLim.toNat ≤ lim.toNat →
        capsCompatible st.taskCaps caps = true →
        CapsSound st.arena.env envAt lim caps →
        KhmCerts (envAt lim) d true (zeta CtorTy) (majArgs.map zeta) →
        (needParamsEq = true →
          KhmDefEqList (envAt lim) d
            ((headRecArgs.take ctorParams.toNat).map zeta)
            ((majArgs.take ctorParams.toNat).map zeta)) →
        (needIdxEq = true →
          ∃ Residual,
            piResidual (zeta CtorTy) (majArgs.map zeta) = some Residual ∧
            KhmDefEqList (envAt lim) d
              (Residual.getAppArgs.drop ctorParams.toNat)
              (((headRecArgs.take majorIdx.toNat).drop rulePrefix.toNat).map zeta)) →
        KhmCerts (envAt lim) d true (zeta RecTy)
          ((headRecArgs.take majorIdx.toNat ++ [MajPrep]).map zeta) →
        KhmRedLE (envAt lim) d Target (curCtx (Expr.mkAppN RhsApp remRecArgs))
  | .needIotaMajorWhnf recHead majorRaw recCid majorIdx rulePrefix needArgs numLvls recTop oAB oPB =>
    oPB = projBase ∧
    rootArgBase.toNat ≤ oAB.toNat ∧
    oAB.toNat ≤ st'.wm.argSp.toNat ∧
    projBase.toNat ≤ st'.wm.projSp.toNat ∧
    recTop = st'.wm.argSp - (1 : UInt32) ∧
    majorIdx = hi16 (st.arena.env.consts.aux0At recCid) ∧
    rulePrefix = lo16 (st.arena.env.consts.aux0At recCid) ∧
    needArgs = majorIdx + (1 : UInt32) ∧
    numLvls = cmetaNumLvls (st.arena.env.consts.meta0At recCid) ∧
    st.arena.env.consts.isVisibleAt recCid st.taskLimit = true ∧
    cmetaKind (st.arena.env.consts.meta0At recCid) = ckindRec ∧
    (st.arena.env.consts.declLimitAt recCid + (1 : UInt32)).toNat ≤ st'.maxReadLim.toNat ∧
    ∃ (us : List Level) (recArgs : List (Expr .anon)) (curCtx : Expr .anon → Expr .anon)
      (hle : majorIdx.toNat + 1 ≤ recArgs.length),
      us.length = numLvls.toNat ∧
      ExprDenotes st'.arena recHead (.const (st.arena.env.keyOfCid recCid) us) ∧
      ExprDenotes st'.arena majorRaw (recArgs[majorIdx.toNat]'(by omega)) ∧
      ArgStackDenotes st'.arena st'.wm oAB st'.wm.argSp recArgs ∧
      ProjStackDenotes st'.arena st'.wm projBase rootArgBase st'.wm.projSp oAB curCtx ∧
      (∀ S : Nat → Prop, FVarsOrdered S Target →
        FVarsOrdered S (curCtx (Expr.mkAppN (.const (st.arena.env.keyOfCid recCid) us) recArgs))) ∧
      ∀ (lim caps : UInt32) (d : Nat),
        st'.maxReadLim.toNat ≤ lim.toNat →
        capsCompatible st.taskCaps caps = true →
        CapsSound st.arena.env envAt lim caps →
        KhmRedLE (envAt lim) d Target
          (curCtx (Expr.mkAppN (.const (st.arena.env.keyOfCid recCid) us) recArgs))
  | .fallback => True

/-- Compose a single head-reduction transition `st → st1` (`Target ↦ Target'`) before a
recursive `WmStepPost` result across all 5 `WmStepRes` variants. -/
theorem WmStepPost.prepend_step {envAt : UInt32 → Env .anon} {st st1 : WmState}
    {rootArgBase projBase : UInt32} {Target Target' : Expr .anon} {res : WmState × WmStepRes}
    (hst : WmFullStateInv envAt st)
    (hext01 : ArenaExt st.arena st1.arena)
    (hep1 : st1.curEpoch = st.curEpoch) (htl1 : st1.taskLimit = st.taskLimit)
    (htc1 : st1.taskCaps = st.taskCaps) (hmr1 : st.maxReadLim.toNat ≤ st1.maxReadLim.toNat)
    (haC1 : st1.wm.argCap = st.wm.argCap) (hpC1 : st1.wm.projCap = st.wm.projCap)
    (haKeep1 : ∀ idx : UInt32, idx.toNat < rootArgBase.toNat → st1.wm.argAt idx = st.wm.argAt idx)
    (hpKeep1 : ∀ idx : Nat, idx < projBase.toNat →
      st1.wm.projStruct.getD idx 0 = st.wm.projStruct.getD idx 0 ∧
      st1.wm.projField.getD idx 0 = st.wm.projField.getD idx 0 ∧
      st1.wm.projArgMark.getD idx 0 = st.wm.projArgMark.getD idx 0)
    (hstepRaw : ∀ S : Nat → Prop, FVarsOrdered S Target → FVarsOrdered S Target')
    (hstep : ∀ (lim caps : UInt32) (d : Nat),
      st1.maxReadLim.toNat ≤ lim.toNat →
      capsCompatible st.taskCaps caps = true →
      CapsSound st.arena.env envAt lim caps →
      KhmRedLE (envAt lim) d Target Target')
    (hpost : WmStepPost envAt st1 rootArgBase projBase Target' res) :
    WmStepPost envAt st rootArgBase projBase Target res := by
  rcases res with ⟨st', sr⟩
  obtain ⟨hext1', hst', hep', htl', htc', hmr', haC', hpC', haK', hpK', hsr⟩ := hpost
  refine ⟨hext01.trans hext1', hst', hep'.trans hep1, htl'.trans htl1, htc'.trans htc1,
          Nat.le_trans hmr1 hmr', haC'.trans haC1, hpC'.trans hpC1,
          fun idx hidx => (haK' idx hidx).trans (haKeep1 idx hidx),
          fun idx hidx =>
            ⟨(hpK' idx hidx).1.trans (hpKeep1 idx hidx).1,
             (hpK' idx hidx).2.1.trans (hpKeep1 idx hidx).2.1,
             (hpK' idx hidx).2.2.trans (hpKeep1 idx hidx).2.2⟩, ?_⟩
  cases sr with
  | fallback => exact trivial
  | done out =>
    obtain ⟨haSp, hpSp, Out, hOutD, hOutOrd, hRed⟩ := hsr
    exact ⟨haSp, hpSp, Out, hOutD, fun S hTO => hOutOrd S (hstepRaw S hTO),
      fun lim caps d hlim hcomp hcsLim =>
      (hstep lim caps d (Nat.le_trans hmr' hlim) hcomp hcsLim).trans
        (hst.envSim.storeNoLetE lim)
        (hRed lim caps d hlim (htc1 ▸ hcomp) (hext01.env_eq_get ▸ hcsLim))⟩
  | needBeta ty body arg ab pb =>
    obtain ⟨h1, h2, h3, h4, Dom, Body, Arg, remArgs, curCtx, hd1, hd2, hd3, haS, hpS, hfv, hRed⟩ := hsr
    exact ⟨h1, h2, h3, h4, Dom, Body, Arg, remArgs, curCtx, hd1, hd2, hd3, haS, hpS,
      fun S hTO => hfv S (hstepRaw S hTO),
      fun lim caps d Ta hlim hcomp hcsLim hInf hDE hZ =>
        (hstep lim caps d (Nat.le_trans hmr' hlim) hcomp hcsLim).trans
          (hst.envSim.storeNoLetE lim)
          (hRed lim caps d Ta hlim (htc1 ▸ hcomp) (hext01.env_eq_get ▸ hcsLim) hInf hDE hZ)⟩
  | needProjCert ctorTy cBase cCount fVal oAB oPB =>
    obtain ⟨h1, h2, h3, h4, h5, CtorTy, FVal, cArgs, outerArgs, curCtx, hd1, hd2, ha1, ha2, hpS, hfv, hRed⟩ := hsr
    exact ⟨h1, h2, h3, h4, h5, CtorTy, FVal, cArgs, outerArgs, curCtx, hd1, hd2, ha1, ha2, hpS,
      fun S hTO => hfv S (hstepRaw S hTO),
      fun lim caps d hlim hcomp hcsLim hCert =>
        (hstep lim caps d (Nat.le_trans hmr' hlim) hcomp hcsLim).trans
          (hst.envSim.storeNoLetE lim)
          (hRed lim caps d hlim (htc1 ▸ hcomp) (hext01.env_eq_get ▸ hcsLim) hCert)⟩
  | needIotaCert recTy ctorTy recArgBase majorIdx rulePrefix
      majArgBase ctorParams nfields majPrep rhsApp needParamsEq needIdxEq oAB oPB =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
            RecTy, CtorTy, MajPrep, RhsApp, remRecArgs, headRecArgs, majArgs, curCtx,
            hd1, hd2, hd3, hd4, hlen, ha1, ha2, ha3, hpS, hfv, hRed⟩ := hsr
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      RecTy, CtorTy, MajPrep, RhsApp, remRecArgs, headRecArgs, majArgs, curCtx,
      hd1, hd2, hd3, hd4, hlen, ha1, ha2, ha3, hpS,
      fun S hTO => hfv S (hstepRaw S hTO),
      fun lim caps d hlim hcomp hcsLim hC1 hP hIdx hC2 =>
        (hstep lim caps d (Nat.le_trans hmr' hlim) hcomp hcsLim).trans
          (hst.envSim.storeNoLetE lim)
          (hRed lim caps d hlim (htc1 ▸ hcomp) (hext01.env_eq_get ▸ hcsLim) hC1 hP hIdx hC2)⟩
  | needIotaMajorWhnf recHead majorRaw recCid majorIdx rulePrefix needArgs numLvls recTop oAB oPB =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
            us, recArgs, curCtx, hle, husL, hd1, hd2, haS, hpS, hfv, hRed⟩ := hsr
    refine ⟨h1, h2, h3, h4, h5, by rw [← hext01.env_eq_get]; exact h6,
      by rw [← hext01.env_eq_get]; exact h7, h8,
      by rw [← hext01.env_eq_get]; exact h9,
      by rw [← hext01.env_eq_get, ← htl1]; exact h10,
      by rw [← hext01.env_eq_get]; exact h11,
      by rw [← hext01.env_eq_get]; exact h12,
      us, recArgs, curCtx, hle, husL,
      by rw [← hext01.env_eq_get]; exact hd1, hd2, haS, hpS,
      fun S hTO => by rw [← hext01.env_eq_get]; exact hfv S (hstepRaw S hTO),
      fun lim caps d hlim hcomp hcsLim => ?_⟩
    rw [← hext01.env_eq_get]
    exact (hstep lim caps d (Nat.le_trans hmr' hlim) hcomp hcsLim).trans
      (hst.envSim.storeNoLetE lim)
      (hRed lim caps d hlim (htc1 ▸ hcomp) (hext01.env_eq_get ▸ hcsLim))

private theorem brec_succ_4_step {A B C D : Type}
    (f1 : ∀ t, Nat.below (motive := fun _ => PProd A (PProd B (PProd C D))) t → A)
    (f2 : ∀ t, Nat.below (motive := fun _ => PProd A (PProd B (PProd C D))) t → B)
    (f3 : ∀ t, Nat.below (motive := fun _ => PProd A (PProd B (PProd C D))) t → C)
    (f4 : ∀ t, Nat.below (motive := fun _ => PProd A (PProd B (PProd C D))) t → D)
    (n : Nat) :
    let M : Nat → Type := fun _ => PProd A (PProd B (PProd C D))
    let F : ∀ t, Nat.below (motive := M) t → M t := fun t h => ⟨f1 t h, ⟨f2 t h, ⟨f3 t h, f4 t h⟩⟩⟩
    ∃ rest : Nat.below (motive := M) n,
      Nat.brecOn (motive := M) (n + 1) F =
      F (n + 1) ⟨⟨(Nat.brecOn (motive := M) n F).1,
                 ⟨(Nat.brecOn (motive := M) n F).2.1,
                 ⟨(Nat.brecOn (motive := M) n F).2.2.1,
                  (Nat.brecOn (motive := M) n F).2.2.2⟩⟩⟩, rest⟩ := by
  let M : Nat → Type := fun _ => PProd A (PProd B (PProd C D))
  let F : ∀ t, Nat.below (motive := M) t → M t := fun t h => ⟨f1 t h, ⟨f2 t h, ⟨f3 t h, f4 t h⟩⟩⟩
  have h0 : ∃ rest : Nat.below (motive := M) n,
      Nat.brecOn (motive := M) (n + 1) F = F (n + 1) ⟨Nat.brecOn (motive := M) n F, rest⟩ := ⟨_, rfl⟩
  obtain ⟨rest, hr⟩ := h0
  refine ⟨rest, ?_⟩
  have heta : ∀ x : PProd A (PProd B (PProd C D)), x = ⟨x.1, ⟨x.2.1, ⟨x.2.2.1, x.2.2.2⟩⟩⟩ :=
    fun ⟨_, ⟨_, ⟨_, _⟩⟩⟩ => rfl
  exact hr.trans (congrArg (fun p => F (n + 1) ⟨p, rest⟩) (heta (Nat.brecOn (motive := M) n F)))

private theorem wmNatLit_zero (st : WmState) (h : ExprId) (n : UInt32) :
    wmNatLit 0 st h n = (st, fallbackSentinel32) := by delta wmNatLit; rfl

private theorem wmIota_zero (st : WmState) (h : ExprId) (n ab pb : UInt32) :
    wmIota 0 st h n ab pb = (st, .fallback) := by delta wmIota; rfl

private theorem wmFinishStuck_zero (az : Bool) (st : WmState) (cur ab pb : UInt32) :
    wmFinishStuck 0 az st cur ab pb =
      ({ st with wm := (st.wm.setArgSp ab).setProjSp pb }, .fallback) := by delta wmFinishStuck; rfl

private theorem wmRunLoop_zero (dd az : Bool) (st : WmState) (cur ab pb : UInt32) :
    wmRunLoop 0 dd az st cur ab pb =
      ({ st with wm := (st.wm.setArgSp ab).setProjSp pb }, .fallback) := by delta wmRunLoop; rfl

private def wmNatArgEval (fuel : Nat) (st : WmState) (arg aSp0 pSp0 : UInt32) : WmState × ExprId :=
  match wmRawNatLit? st.arena arg with
  | some _ => (st, arg)
  | none =>
    let wHit := st.rawWhnfC.getHit arg st.curEpoch st.taskLimit st.taskCaps
    if wHit.isHit then (st.noteReadLim wHit.reqLim, wHit.val)
    else
      let savedLim := st.maxReadLim
      let (stR, r0) := wmRunLoop fuel true true { st with maxReadLim := (0 : UInt32) } arg aSp0 pSp0
      wmNatRunFinish stR arg r0 aSp0 pSp0 savedLim

private theorem ite_branch_eq {p : Prop} [Decidable p] {α : Type _} {a b c d : α}
    (ht : p → a = c) (he : ¬ p → b = d) :
    (if p then a else b) = (if p then c else d) := by
  by_cases h : p
  · simp only [h, ↓reduceIte]; exact ht h
  · simp only [h, ↓reduceIte]; exact he h

private theorem wmNatLit_succ (fuel : Nat) (st : WmState) (headExpr : ExprId) (nArgs : UInt32) :
    wmNatLit (fuel + 1) st headExpr nArgs =
      if (st.arena.exprTag headExpr != etagConst0) = true then (st, notFound32)
      else if (st.arena.exprArg0 headExpr == cidNatSucc && u32Le (1 : UInt32) nArgs && capsHasNat st.taskCaps) = true then
        let arg0 := st.wm.argAt (st.wm.argSp - (1 : UInt32))
        if st.arena.exprHasFVar arg0 = true then (st, notFound32)
        else
        let p1 := wmNatArgEval fuel st arg0 st.wm.argSp st.wm.projSp
        let st1 := p1.1
        let w0 := p1.2
        if (w0 == notFound32) = true then (st1, notFound32)
        else
          match wmRawNatLit? st1.arena w0 with
          | some n =>
            let st2 := st1.noteReadLim (st1.arena.env.consts.declLimitAt cidNatSucc + (1 : UInt32))
            let (a1, res) := st2.arena.mkNatLit (n + 1) st2.curEpoch
            if isSentinel32 res = true then ({ st2 with arena := a1 }, fallbackSentinel32)
            else ({ st2 with arena := a1, wm := st2.wm.setArgSp (st2.wm.argSp - (1 : UInt32)) }, res)
          | none => (st1, notFound32)
      else if (natOpIdxOfCid (st.arena.exprArg0 headExpr) == notFound32 ||
               !capsHasNatOp st.taskCaps (natOpIdxOfCid (st.arena.exprArg0 headExpr))) = true then (st, notFound32)
      else if (!st.arena.env.consts.isVisibleAt (st.arena.exprArg0 headExpr) st.taskLimit) = true then (st, notFound32)
      else if (st.arena.exprArg0 headExpr == cidNatPred && u32Le (1 : UInt32) nArgs) = true then
        let arg0 := st.wm.argAt (st.wm.argSp - (1 : UInt32))
        if st.arena.exprHasFVar arg0 = true then (st, notFound32)
        else
        let p1 := wmNatArgEval fuel st arg0 st.wm.argSp st.wm.projSp
        let st1 := p1.1
        let w0 := p1.2
        if (w0 == notFound32) = true then (st1, notFound32)
        else
          match wmRawNatLit? st1.arena w0 with
          | some n =>
            let st2 := st1.noteReadLim (st1.arena.env.consts.declLimitAt (st.arena.exprArg0 headExpr) + (1 : UInt32))
            let (st3, res) := wmNatOpEval st2 (st.arena.exprArg0 headExpr) n 0
            if (res == notFound32 || isSentinel32 res) = true then (st3, res)
            else ({ st3 with wm := st3.wm.setArgSp (st3.wm.argSp - (1 : UInt32)) }, res)
          | none => (st1, notFound32)
      else if (st.arena.exprArg0 headExpr != cidNatPred && u32Le (2 : UInt32) nArgs) = true then
        let arg0 := st.wm.argAt (st.wm.argSp - (1 : UInt32))
        let arg1 := st.wm.argAt (st.wm.argSp - (2 : UInt32))
        if (st.arena.exprHasFVar arg0 || st.arena.exprHasFVar arg1) = true then (st, notFound32)
        else
        let p1 := wmNatArgEval fuel st arg0 st.wm.argSp st.wm.projSp
        let st1 := p1.1
        let w0 := p1.2
        if (w0 == notFound32) = true then (st1, notFound32)
        else
          match wmRawNatLit? st1.arena w0 with
          | some n1 =>
            let p2 := wmNatArgEval fuel st1 arg1 st.wm.argSp st.wm.projSp
            let st2 := p2.1
            let w1 := p2.2
            if (w1 == notFound32) = true then (st2, notFound32)
            else
              match wmRawNatLit? st2.arena w1 with
              | some n2 =>
                let st3 := st2.noteReadLim (st2.arena.env.consts.declLimitAt (st.arena.exprArg0 headExpr) + (1 : UInt32))
                let (st4, res) := wmNatOpEval st3 (st.arena.exprArg0 headExpr) n1 n2
                if (res == notFound32 || isSentinel32 res) = true then (st4, res)
                else ({ st4 with wm := st4.wm.setArgSp (st4.wm.argSp - (2 : UInt32)) }, res)
              | none => (st2, notFound32)
          | none => (st1, notFound32)
      else (st, notFound32) := by
  obtain ⟨rest, h⟩ := brec_succ_4_step wmNatLit._f wmRunLoop._f wmFinishStuck._f wmIota._f fuel
  have h1 : (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) fuel
      (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).1 = wmNatLit fuel := by
    funext a b c; delta wmNatLit; rfl
  have h2 : (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) fuel
      (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).2.1 = wmRunLoop fuel := by
    funext a b c d e g; delta wmRunLoop; rfl
  have h3 : (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) fuel
      (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).2.2.1 = wmFinishStuck fuel := by
    funext a b c d e; delta wmFinishStuck; rfl
  have h4 : (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) fuel
      (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).2.2.2 = wmIota fuel := by
    funext a b c d e; delta wmIota; rfl
  have hstep : (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) (fuel + 1)
      (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).1 =
      wmNatLit._f (fuel + 1) ⟨⟨wmNatLit fuel, ⟨wmRunLoop fuel, ⟨wmFinishStuck fuel, wmIota fuel⟩⟩⟩, rest⟩ := by
    rw [congrArg PProd.fst h, h1, h2, h3, h4]
  have h0 : wmNatLit (fuel + 1) st headExpr nArgs =
      (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) (fuel + 1)
        (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).1 st headExpr nArgs := by
    delta wmNatLit; rfl
  rw [h0, congrFun (congrFun (congrFun hstep st) headExpr) nArgs]
  delta wmNatLit._f
  refine ite_branch_eq (fun _ => rfl) (fun _ => ?_)
  refine ite_branch_eq (fun _ => ?_) (fun _ => ?_)
  · refine ite_branch_eq (fun _ => rfl) (fun _ => ?_)
    refine congrArg (fun p1 : WmState × ExprId =>
      let st1 := p1.1
      let w0 := p1.2
      if (w0 == notFound32) = true then (st1, notFound32)
      else
        match wmRawNatLit? st1.arena w0 with
        | some n =>
          let st2 := st1.noteReadLim (st1.arena.env.consts.declLimitAt cidNatSucc + (1 : UInt32))
          let (a1, res) := st2.arena.mkNatLit (n + 1) st2.curEpoch
          if isSentinel32 res = true then ({ st2 with arena := a1 }, fallbackSentinel32)
          else ({ st2 with arena := a1, wm := st2.wm.setArgSp (st2.wm.argSp - (1 : UInt32)) }, res)
        | none => (st1, notFound32)) ?_
    unfold wmNatArgEval
    cases wmRawNatLit? st.arena (st.wm.argAt (st.wm.argSp - 1)) with
    | some _ => rfl
    | none => rfl
  · refine ite_branch_eq (fun _ => rfl) (fun _ => ?_)
    refine ite_branch_eq (fun _ => rfl) (fun _ => ?_)
    refine ite_branch_eq (fun _ => ?_) (fun _ => ?_)
    · refine ite_branch_eq (fun _ => rfl) (fun _ => ?_)
      refine congrArg (fun p1 : WmState × ExprId =>
        let st1 := p1.1
        let w0 := p1.2
        if (w0 == notFound32) = true then (st1, notFound32)
        else
          match wmRawNatLit? st1.arena w0 with
          | some n =>
            let st2 := st1.noteReadLim (st1.arena.env.consts.declLimitAt (st.arena.exprArg0 headExpr) + (1 : UInt32))
            let (st3, res) := wmNatOpEval st2 (st.arena.exprArg0 headExpr) n 0
            if (res == notFound32 || isSentinel32 res) = true then (st3, res)
            else ({ st3 with wm := st3.wm.setArgSp (st3.wm.argSp - (1 : UInt32)) }, res)
          | none => (st1, notFound32)) ?_
      unfold wmNatArgEval
      cases wmRawNatLit? st.arena (st.wm.argAt (st.wm.argSp - 1)) with
      | some _ => rfl
      | none => rfl
    · refine ite_branch_eq (fun _ => ?_) (fun _ => rfl)
      refine ite_branch_eq (fun _ => rfl) (fun _ => ?_)
      have hp1 :
          (match wmRawNatLit? st.arena (st.wm.argAt (st.wm.argSp - 1)) with
          | some _ => (st, st.wm.argAt (st.wm.argSp - 1))
          | none =>
            let wHit := st.rawWhnfC.getHit (st.wm.argAt (st.wm.argSp - 1)) st.curEpoch st.taskLimit st.taskCaps
            if wHit.isHit then (st.noteReadLim wHit.reqLim, wHit.val)
            else
              let savedLim := st.maxReadLim
              let (stR, r0) := wmRunLoop fuel true true { st with maxReadLim := (0 : UInt32) } (st.wm.argAt (st.wm.argSp - 1)) st.wm.argSp st.wm.projSp
              wmNatRunFinish stR (st.wm.argAt (st.wm.argSp - 1)) r0 st.wm.argSp st.wm.projSp savedLim) =
          wmNatArgEval fuel st (st.wm.argAt (st.wm.argSp - 1)) st.wm.argSp st.wm.projSp := by
        unfold wmNatArgEval
        cases wmRawNatLit? st.arena (st.wm.argAt (st.wm.argSp - 1)) with
        | some _ => rfl
        | none => rfl
      have hStep1 : ∀ (p1 : WmState × ExprId),
          (let st1 := p1.1
          let w0 := p1.2
          if (w0 == notFound32) = true then (st1, notFound32)
          else
            match wmRawNatLit? st1.arena w0 with
            | some n1 =>
              let p2 :=
                match wmRawNatLit? st1.arena (st.wm.argAt (st.wm.argSp - 2)) with
                | some _ => (st1, st.wm.argAt (st.wm.argSp - 2))
                | none =>
                  let wHit := st1.rawWhnfC.getHit (st.wm.argAt (st.wm.argSp - 2)) st1.curEpoch st1.taskLimit st1.taskCaps
                  if wHit.isHit then (st1.noteReadLim wHit.reqLim, wHit.val)
                  else
                    let savedLim := st1.maxReadLim
                    let (stR, r1) := wmRunLoop fuel true true { st1 with maxReadLim := (0 : UInt32) } (st.wm.argAt (st.wm.argSp - 2)) st.wm.argSp st.wm.projSp
                    wmNatRunFinish stR (st.wm.argAt (st.wm.argSp - 2)) r1 st.wm.argSp st.wm.projSp savedLim
              let st2 := p2.1
              let w1 := p2.2
              if (w1 == notFound32) = true then (st2, notFound32)
              else
                match wmRawNatLit? st2.arena w1 with
                | some n2 =>
                  let st3 := st2.noteReadLim (st2.arena.env.consts.declLimitAt (st.arena.exprArg0 headExpr) + (1 : UInt32))
                  let (st4, res) := wmNatOpEval st3 (st.arena.exprArg0 headExpr) n1 n2
                  if (res == notFound32 || isSentinel32 res) = true then (st4, res)
                  else ({ st4 with wm := st4.wm.setArgSp (st4.wm.argSp - (2 : UInt32)) }, res)
                | none => (st2, notFound32)
            | none => (st1, notFound32)) =
          (let st1 := p1.1
          let w0 := p1.2
          if (w0 == notFound32) = true then (st1, notFound32)
          else
            match wmRawNatLit? st1.arena w0 with
            | some n1 =>
              let p2 := wmNatArgEval fuel st1 (st.wm.argAt (st.wm.argSp - 2)) st.wm.argSp st.wm.projSp
              let st2 := p2.1
              let w1 := p2.2
              if (w1 == notFound32) = true then (st2, notFound32)
              else
                match wmRawNatLit? st2.arena w1 with
                | some n2 =>
                  let st3 := st2.noteReadLim (st2.arena.env.consts.declLimitAt (st.arena.exprArg0 headExpr) + (1 : UInt32))
                  let (st4, res) := wmNatOpEval st3 (st.arena.exprArg0 headExpr) n1 n2
                  if (res == notFound32 || isSentinel32 res) = true then (st4, res)
                  else ({ st4 with wm := st4.wm.setArgSp (st4.wm.argSp - (2 : UInt32)) }, res)
                | none => (st2, notFound32)
            | none => (st1, notFound32)) := by
        intro p1
        refine ite_branch_eq (fun _ => rfl) (fun _ => ?_)
        cases wmRawNatLit? p1.1.arena p1.2 with
        | none => rfl
        | some n1 =>
          refine congrArg (fun p2 : WmState × ExprId =>
            let st2 := p2.1
            let w1 := p2.2
            if (w1 == notFound32) = true then (st2, notFound32)
            else
              match wmRawNatLit? st2.arena w1 with
              | some n2 =>
                let st3 := st2.noteReadLim (st2.arena.env.consts.declLimitAt (st.arena.exprArg0 headExpr) + (1 : UInt32))
                let (st4, res) := wmNatOpEval st3 (st.arena.exprArg0 headExpr) n1 n2
                if (res == notFound32 || isSentinel32 res) = true then (st4, res)
                else ({ st4 with wm := st4.wm.setArgSp (st4.wm.argSp - (2 : UInt32)) }, res)
              | none => (st2, notFound32)) ?_
          unfold wmNatArgEval
          cases wmRawNatLit? p1.1.arena (st.wm.argAt (st.wm.argSp - 2)) with
          | some _ => rfl
          | none => rfl
      refine Eq.trans ?_ (hStep1 (wmNatArgEval fuel st (st.wm.argAt (st.wm.argSp - 1)) st.wm.argSp st.wm.projSp))
      refine congrArg (fun p1 : WmState × ExprId =>
        let st1 := p1.1
        let w0 := p1.2
        if (w0 == notFound32) = true then (st1, notFound32)
        else
          match wmRawNatLit? st1.arena w0 with
          | some n1 =>
            let p2 :=
              match wmRawNatLit? st1.arena (st.wm.argAt (st.wm.argSp - 2)) with
              | some _ => (st1, st.wm.argAt (st.wm.argSp - 2))
              | none =>
                let wHit := st1.rawWhnfC.getHit (st.wm.argAt (st.wm.argSp - 2)) st1.curEpoch st1.taskLimit st1.taskCaps
                if wHit.isHit then (st1.noteReadLim wHit.reqLim, wHit.val)
                else
                  let savedLim := st1.maxReadLim
                  let (stR, r1) := wmRunLoop fuel true true { st1 with maxReadLim := (0 : UInt32) } (st.wm.argAt (st.wm.argSp - 2)) st.wm.argSp st.wm.projSp
                  wmNatRunFinish stR (st.wm.argAt (st.wm.argSp - 2)) r1 st.wm.argSp st.wm.projSp savedLim
            let st2 := p2.1
            let w1 := p2.2
            if (w1 == notFound32) = true then (st2, notFound32)
            else
              match wmRawNatLit? st2.arena w1 with
              | some n2 =>
                let st3 := st2.noteReadLim (st2.arena.env.consts.declLimitAt (st.arena.exprArg0 headExpr) + (1 : UInt32))
                let (st4, res) := wmNatOpEval st3 (st.arena.exprArg0 headExpr) n1 n2
                if (res == notFound32 || isSentinel32 res) = true then (st4, res)
                else ({ st4 with wm := st4.wm.setArgSp (st4.wm.argSp - (2 : UInt32)) }, res)
              | none => (st2, notFound32)
          | none => (st1, notFound32)) ?_
      exact hp1

private theorem wmIota_succ (fuel : Nat) (st : WmState) (recHead : ExprId)
    (nArgs outerArgBase outerProjBase : UInt32) :
    wmIota (fuel + 1) st recHead nArgs outerArgBase outerProjBase =
      if (!st.arena.env.consts.isVisibleAt (st.arena.exprArg0 recHead) st.taskLimit) = true then (st, .done nullHandle)
      else if (cmetaKind (st.arena.env.consts.meta0At (st.arena.exprArg0 recHead)) != ckindRec) = true then (st, .done nullHandle)
      else if (u32Lt nArgs (hi16 (st.arena.env.consts.aux0At (st.arena.exprArg0 recHead)) + (1 : UInt32)) ||
               !Nat.beq (st.arena.exprConstLvlCount recHead)
                 (cmetaNumLvls (st.arena.env.consts.meta0At (st.arena.exprArg0 recHead))).toNat) = true then
        (st, .done nullHandle)
      else
        let st0 := st.noteReadLim (st.arena.env.consts.declLimitAt (st.arena.exprArg0 recHead) + (1 : UInt32))
        let majorRaw := st0.wm.argAt (st0.wm.argSp - (1 : UInt32) - hi16 (st.arena.env.consts.aux0At (st.arena.exprArg0 recHead)))
        if isMajorAlreadyCtor st0.arena majorRaw = true then
          wmIotaAfterMajor 1024 512 st0 st.arena.env.consts recHead majorRaw (st.arena.exprArg0 recHead)
            (hi16 (st.arena.env.consts.aux0At (st.arena.exprArg0 recHead)))
            (lo16 (st.arena.env.consts.aux0At (st.arena.exprArg0 recHead)))
            (hi16 (st.arena.env.consts.aux0At (st.arena.exprArg0 recHead)) + (1 : UInt32))
            (cmetaNumLvls (st.arena.env.consts.meta0At (st.arena.exprArg0 recHead)))
            (st0.wm.argSp - (1 : UInt32)) outerArgBase outerProjBase
        else
          let wHit := st0.rawWhnfC.getHit majorRaw st0.curEpoch st0.taskLimit st0.taskCaps
          if wHit.isHit = true then
            wmIotaAfterMajor 1024 512 (st0.noteReadLim wHit.reqLim) st.arena.env.consts recHead wHit.val (st.arena.exprArg0 recHead)
              (hi16 (st.arena.env.consts.aux0At (st.arena.exprArg0 recHead)))
              (lo16 (st.arena.env.consts.aux0At (st.arena.exprArg0 recHead)))
              (hi16 (st.arena.env.consts.aux0At (st.arena.exprArg0 recHead)) + (1 : UInt32))
              (cmetaNumLvls (st.arena.env.consts.meta0At (st.arena.exprArg0 recHead)))
              (st0.wm.argSp - (1 : UInt32)) outerArgBase outerProjBase
          else
            let savedLim := st0.maxReadLim
            Prod.casesOn (wmRunLoop fuel true true { st0 with maxReadLim := (0 : UInt32) }
                majorRaw st0.wm.argSp st0.wm.projSp) fun st1 rMaj =>
              match rMaj with
              | .done majW =>
                let subReq := st1.maxReadLim
                let st1c := { st1 with
                  rawWhnfC := st1.rawWhnfC.insert majorRaw majW subReq st1.taskCaps st1.curEpoch
                  maxReadLim := u32Max savedLim subReq }
                wmIotaAfterMajor 1024 512 st1c st.arena.env.consts recHead majW (st.arena.exprArg0 recHead)
                  (hi16 (st.arena.env.consts.aux0At (st.arena.exprArg0 recHead)))
                  (lo16 (st.arena.env.consts.aux0At (st.arena.exprArg0 recHead)))
                  (hi16 (st.arena.env.consts.aux0At (st.arena.exprArg0 recHead)) + (1 : UInt32))
                  (cmetaNumLvls (st.arena.env.consts.meta0At (st.arena.exprArg0 recHead)))
                  (st0.wm.argSp - (1 : UInt32)) outerArgBase outerProjBase
              | .fallback =>
                ({ st1 with
                   wm := (st1.wm.setArgSp st0.wm.argSp).setProjSp st0.wm.projSp
                   maxReadLim := u32Max savedLim st1.maxReadLim }, .fallback)
              | _ =>
                ({ st1 with
                   wm := (st1.wm.setArgSp st0.wm.argSp).setProjSp st0.wm.projSp
                   maxReadLim := u32Max savedLim st1.maxReadLim },
                 .needIotaMajorWhnf recHead majorRaw (st.arena.exprArg0 recHead)
                   (hi16 (st.arena.env.consts.aux0At (st.arena.exprArg0 recHead)))
                   (lo16 (st.arena.env.consts.aux0At (st.arena.exprArg0 recHead)))
                   (hi16 (st.arena.env.consts.aux0At (st.arena.exprArg0 recHead)) + (1 : UInt32))
                   (cmetaNumLvls (st.arena.env.consts.meta0At (st.arena.exprArg0 recHead)))
                   (st0.wm.argSp - (1 : UInt32)) outerArgBase outerProjBase) := by
  obtain ⟨rest, h⟩ := brec_succ_4_step wmNatLit._f wmRunLoop._f wmFinishStuck._f wmIota._f fuel
  have h1 : (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) fuel
      (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).1 = wmNatLit fuel := by
    funext a b c; delta wmNatLit; rfl
  have h2 : (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) fuel
      (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).2.1 = wmRunLoop fuel := by
    funext a b c d e g; delta wmRunLoop; rfl
  have h3 : (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) fuel
      (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).2.2.1 = wmFinishStuck fuel := by
    funext a b c d e; delta wmFinishStuck; rfl
  have h4 : (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) fuel
      (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).2.2.2 = wmIota fuel := by
    funext a b c d e; delta wmIota; rfl
  have hstep : (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) (fuel + 1)
      (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).2.2.2 =
      wmIota._f (fuel + 1) ⟨⟨wmNatLit fuel, ⟨wmRunLoop fuel, ⟨wmFinishStuck fuel, wmIota fuel⟩⟩⟩, rest⟩ := by
    rw [congrArg (fun x => x.2.2.2) h, h1, h2, h3, h4]
  have h0 : wmIota (fuel + 1) st recHead nArgs outerArgBase outerProjBase =
      (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) (fuel + 1)
        (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).2.2.2
        st recHead nArgs outerArgBase outerProjBase := by
    delta wmIota; rfl
  exact h0.trans (congrFun (congrFun (congrFun (congrFun (congrFun hstep st) recHead) nArgs) outerArgBase) outerProjBase)

private theorem wmFinishStuck_succ (fuel : Nat) (allowZeta : Bool) (st : WmState) (cur : ExprId)
    (argBase projBase : UInt32) :
    wmFinishStuck (fuel + 1) allowZeta st cur argBase projBase =
      Prod.casesOn (rebuildArgsLoop argBase st.curEpoch 1024 st.arena st.wm cur) fun a1 rest1 =>
        Prod.casesOn rest1 fun wm1 rebuilt =>
          if isSentinel32 rebuilt = true then
            ({ st with arena := a1, wm := (wm1.setArgSp argBase).setProjSp projBase }, .fallback)
          else if u32Lt projBase wm1.projSp = true then
            Prod.casesOn (wmProj { st with arena := a1, wm := wm1.setProjSp (wm1.projSp - (1 : UInt32)) }
              ((wm1.projStruct.getD (wm1.projSp - (1 : UInt32)).toNat (0 : UInt32)) ||| (0 : UInt32))
              (((wm1.projField.getD (wm1.projSp - (1 : UInt32)).toNat (0 : UInt32)) ||| (0 : UInt32)) &&& (0x7FFFFFFF : UInt32))
              rebuilt
              ((wm1.projArgMark.getD (wm1.projSp - (1 : UInt32)).toNat (0 : UInt32)) ||| (0 : UInt32))
              projBase) fun stP pRes =>
              match pRes with
              | .done fVal =>
                if (fVal != nullHandle) = true then
                  wmRunLoop fuel
                    ((((wm1.projField.getD (wm1.projSp - (1 : UInt32)).toNat (0 : UInt32)) ||| (0 : UInt32)) &&& (0x80000000 : UInt32)) != (0 : UInt32))
                    allowZeta stP fVal
                    ((wm1.projArgMark.getD (wm1.projSp - (1 : UInt32)).toNat (0 : UInt32)) ||| (0 : UInt32))
                    projBase
                else
                  Prod.casesOn (stP.arena.mkProj
                    ((wm1.projStruct.getD (wm1.projSp - (1 : UInt32)).toNat (0 : UInt32)) ||| (0 : UInt32))
                    (((wm1.projField.getD (wm1.projSp - (1 : UInt32)).toNat (0 : UInt32)) ||| (0 : UInt32)) &&& (0x7FFFFFFF : UInt32))
                    rebuilt stP.curEpoch) fun a2 stuckProj =>
                    if isSentinel32 stuckProj = true then
                      ({ stP with arena := a2, wm := (stP.wm.setArgSp ((wm1.projArgMark.getD (wm1.projSp - (1 : UInt32)).toNat (0 : UInt32)) ||| (0 : UInt32))).setProjSp projBase }, .fallback)
                    else
                      wmFinishStuck fuel allowZeta { stP with arena := a2 } stuckProj
                        ((wm1.projArgMark.getD (wm1.projSp - (1 : UInt32)).toNat (0 : UInt32)) ||| (0 : UInt32))
                        projBase
              | other => (stP, other)
          else
            ({ st with arena := a1, wm := wm1 }, .done rebuilt) := by
  obtain ⟨rest, h⟩ := brec_succ_4_step wmNatLit._f wmRunLoop._f wmFinishStuck._f wmIota._f fuel
  have h1 : (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) fuel
      (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).1 = wmNatLit fuel := by
    funext a b c; delta wmNatLit; rfl
  have h2 : (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) fuel
      (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).2.1 = wmRunLoop fuel := by
    funext a b c d e g; delta wmRunLoop; rfl
  have h3 : (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) fuel
      (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).2.2.1 = wmFinishStuck fuel := by
    funext a b c d e; delta wmFinishStuck; rfl
  have h4 : (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) fuel
      (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).2.2.2 = wmIota fuel := by
    funext a b c d e; delta wmIota; rfl
  have hstep : (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) (fuel + 1)
      (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).2.2.1 =
      wmFinishStuck._f (fuel + 1) ⟨⟨wmNatLit fuel, ⟨wmRunLoop fuel, ⟨wmFinishStuck fuel, wmIota fuel⟩⟩⟩, rest⟩ := by
    rw [congrArg (fun x => x.2.2.1) h, h1, h2, h3, h4]
  have h0 : wmFinishStuck (fuel + 1) allowZeta st cur argBase projBase =
      (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) (fuel + 1)
        (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).2.2.1
        allowZeta st cur argBase projBase := by
    delta wmFinishStuck; rfl
  exact h0.trans (congrFun (congrFun (congrFun (congrFun (congrFun hstep allowZeta) st) cur) argBase) projBase)

private theorem wmRunLoop_succ (fuel : Nat) (doDelta allowZeta : Bool) (st : WmState) (cur : ExprId)
    (argBase projBase : UInt32) :
    wmRunLoop (fuel + 1) doDelta allowZeta st cur argBase projBase =
      if (!isValidHandle32 cur) = true then
        ({ st with wm := (st.wm.setArgSp argBase).setProjSp projBase }, .fallback)
      else if (st.arena.exprTag cur == etagApp) = true then
        Prod.casesOn (st.wm.pushArg (st.arena.exprArg1 cur)) fun wm1 ok =>
          if (!ok) = true then ({ st with wm := (wm1.setArgSp argBase).setProjSp projBase }, .fallback)
          else wmRunLoop fuel doDelta allowZeta { st with wm := wm1 } (st.arena.exprArg0 cur) argBase projBase
      else if (st.arena.exprTag cur == etagProj) = true then
        if (!u32Lt (st.arena.extra0At (st.arena.exprArg1 cur)) (0x80000000 : UInt32)) = true then
          ({ st with wm := (st.wm.setArgSp argBase).setProjSp projBase }, .fallback)
        else
          Prod.casesOn (st.wm.pushProj (st.arena.exprArg0 cur)
            (st.arena.extra0At (st.arena.exprArg1 cur) ||| (if doDelta = true then (0x80000000 : UInt32) else (0 : UInt32)))
            argBase) fun wm1 ok =>
            if (!ok) = true then ({ st with wm := (wm1.setArgSp argBase).setProjSp projBase }, .fallback)
            else wmRunLoop fuel doDelta allowZeta { st with wm := wm1 } (st.arena.extra1At (st.arena.exprArg1 cur)) wm1.argSp projBase
      else if (st.arena.exprTag cur == etagLetE) = true then
        Prod.casesOn (wmZeta st cur allowZeta 1024) fun st1 rZ =>
          match rZ with
          | .done red => wmRunLoop fuel doDelta allowZeta st1 red argBase projBase
          | _ => ({ st1 with wm := (st1.wm.setArgSp argBase).setProjSp projBase }, .fallback)
      else if (st.arena.exprTag cur == etagLam && u32Lt argBase st.wm.argSp) = true then
        Prod.casesOn (wmBetaSpine st cur argBase projBase 1024) fun st1 rB =>
          match rB with
          | .done red => wmRunLoop fuel doDelta allowZeta st1 red argBase projBase
          | .needBeta ty body a ab pb => (st1, .needBeta ty body a ab pb)
          | _ => ({ st1 with wm := (st1.wm.setArgSp argBase).setProjSp projBase }, .fallback)
      else if isConstTag (st.arena.exprTag cur) = true then
        Prod.casesOn (if ((st.wm.argSp - argBase) != (0 : UInt32)) = true then wmNatLit fuel st cur (st.wm.argSp - argBase) else (st, notFound32)) fun stN natRes =>
          if (isSentinel32 natRes && natRes != notFound32) = true then
            ({ stN with wm := (stN.wm.setArgSp argBase).setProjSp projBase }, .fallback)
          else if (natRes != notFound32) = true then
            wmRunLoop fuel doDelta allowZeta stN natRes argBase projBase
          else
            Prod.casesOn (if (cmetaKind (stN.arena.env.consts.meta0At (stN.arena.exprArg0 cur)) == ckindRec &&
                              (st.wm.argSp - argBase) != (0 : UInt32)) = true then
                wmIota fuel stN cur (st.wm.argSp - argBase) argBase projBase
              else (stN, .done nullHandle)) fun stI iotaRes =>
              match iotaRes with
              | .done rIota =>
                if (rIota != nullHandle) = true then
                  wmRunLoop fuel doDelta allowZeta stI rIota argBase projBase
                else
                  Prod.casesOn (if doDelta = true then wmDelta stI cur 1024 else (stI, notFound32)) fun stD dRes =>
                    if (isSentinel32 dRes && dRes != notFound32) = true then
                      ({ stD with wm := (stD.wm.setArgSp argBase).setProjSp projBase }, .fallback)
                    else if (dRes != notFound32) = true then
                      wmRunLoop fuel doDelta allowZeta stD dRes argBase projBase
                    else
                      wmFinishStuck fuel allowZeta stD cur argBase projBase
              | other => (stI, other)
      else
        wmFinishStuck fuel allowZeta st cur argBase projBase := by
  obtain ⟨rest, h⟩ := brec_succ_4_step wmNatLit._f wmRunLoop._f wmFinishStuck._f wmIota._f fuel
  have h1 : (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) fuel
      (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).1 = wmNatLit fuel := by
    funext a b c; delta wmNatLit; rfl
  have h2 : (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) fuel
      (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).2.1 = wmRunLoop fuel := by
    funext a b c d e g; delta wmRunLoop; rfl
  have h3 : (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) fuel
      (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).2.2.1 = wmFinishStuck fuel := by
    funext a b c d e; delta wmFinishStuck; rfl
  have h4 : (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) fuel
      (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).2.2.2 = wmIota fuel := by
    funext a b c d e; delta wmIota; rfl
  have hstep : (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) (fuel + 1)
      (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).2.1 =
      wmRunLoop._f (fuel + 1) ⟨⟨wmNatLit fuel, ⟨wmRunLoop fuel, ⟨wmFinishStuck fuel, wmIota fuel⟩⟩⟩, rest⟩ := by
    rw [congrArg (fun x => x.2.1) h, h1, h2, h3, h4]
  have h0 : wmRunLoop (fuel + 1) doDelta allowZeta st cur argBase projBase =
      (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) (fuel + 1)
        (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).2.1
        doDelta allowZeta st cur argBase projBase := by
    delta wmRunLoop; rfl
  exact h0.trans (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun hstep doDelta) allowZeta) st) cur) argBase) projBase)

/-- Inductive hypothesis bundle at fuel `f` for the 4-way mutual Krivine Head Machine. -/
@[expose] def WmMutualIH (envAt : UInt32 → Env .anon) (f : Nat) : Prop :=
  (∀ (st : WmState) (headExpr : ExprId) (argBase nArgs : UInt32)
     (Head : Expr .anon) (args : List (Expr .anon)),
    WmFullStateInv envAt st → ExprDenotes st.arena headExpr Head →
    ArgStackDenotes st.arena st.wm argBase st.wm.argSp args →
    nArgs = st.wm.argSp - argBase →
    WmNatLitPost envAt st argBase Head args (wmNatLit f st headExpr nArgs)) ∧
  (∀ (st : WmState) (recHead : ExprId) (nArgs outerArgBase outerProjBase : UInt32)
     (recCid : ConstId) (us : List Level) (recArgs : List (Expr .anon)),
    WmFullStateInv envAt st →
    isConstTag (st.arena.exprTag recHead) = true →
    st.arena.exprArg0 recHead = recCid →
    ExprDenotes st.arena recHead (.const (st.arena.env.keyOfCid recCid) us) →
    ArgStackDenotes st.arena st.wm outerArgBase st.wm.argSp recArgs →
    nArgs = st.wm.argSp - outerArgBase →
    WmIotaPost envAt st recCid us recArgs outerArgBase outerProjBase
      (wmIota f st recHead nArgs outerArgBase outerProjBase)) ∧
  (∀ (allowZeta : Bool) (st : WmState) (cur : ExprId) (argBase projBase rootArgBase : UInt32)
     (Cur : Expr .anon) (args : List (Expr .anon)) (ctx : Expr .anon → Expr .anon),
    WmFullStateInv envAt st → ExprDenotes st.arena cur Cur →
    ArgStackDenotes st.arena st.wm argBase st.wm.argSp args →
    ProjStackDenotes st.arena st.wm projBase rootArgBase st.wm.projSp argBase ctx →
    WmStepPost envAt st rootArgBase projBase (ctx (Expr.mkAppN Cur args))
      (wmFinishStuck f allowZeta st cur argBase projBase)) ∧
  (∀ (doDelta allowZeta : Bool) (st : WmState) (cur : ExprId) (argBase projBase rootArgBase : UInt32)
     (Cur : Expr .anon) (args : List (Expr .anon)) (ctx : Expr .anon → Expr .anon),
    WmFullStateInv envAt st → ExprDenotes st.arena cur Cur →
    ArgStackDenotes st.arena st.wm argBase st.wm.argSp args →
    ProjStackDenotes st.arena st.wm projBase rootArgBase st.wm.projSp argBase ctx →
    WmStepPost envAt st rootArgBase projBase (ctx (Expr.mkAppN Cur args))
      (wmRunLoop f doDelta allowZeta st cur argBase projBase))

private theorem natOpResult_noLetE {n : Key .anon} {a b : Nat} {e : Expr .anon}
    (h : natOpResult n a b = some e) : NoLetE e := by
  have hm : (natOpResult n a b).map (fun x => NoLetE x) =
      (natOpResult n a b).map (fun _ => True) := by
    simp only [natOpResult, apply_ite (Option.map _), Option.map_some, Option.map_none, NoLetE]
  rw [h] at hm
  exact of_eq_true (Option.some.inj hm)

private theorem natOpResult_noFVar {n : Key .anon} {a b : Nat} {e : Expr .anon}
    (h : natOpResult n a b = some e) : e.hasFvar = false := by
  have hm : (natOpResult n a b).map (fun x => x.hasFvar) =
      (natOpResult n a b).map (fun _ => false) := by
    simp only [natOpResult, apply_ite (Option.map _), Option.map_some, Option.map_none, Expr.hasFvar]
  rw [h] at hm
  exact Option.some.inj hm

private theorem wmNatArgReduce_sound {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ihRun : ∀ (doDelta allowZeta : Bool) (st : WmState) (cur : ExprId) (argBase projBase rootArgBase : UInt32)
      (Cur : Expr .anon) (args : List (Expr .anon)) (ctx : Expr .anon → Expr .anon),
      WmFullStateInv envAt st → ExprDenotes st.arena cur Cur →
      ArgStackDenotes st.arena st.wm argBase st.wm.argSp args →
      ProjStackDenotes st.arena st.wm projBase rootArgBase st.wm.projSp argBase ctx →
      WmStepPost envAt st rootArgBase projBase (ctx (Expr.mkAppN Cur args))
        (wmRunLoop fuel doDelta allowZeta st cur argBase projBase))
    {st : WmState} {arg aSp0 pSp0 : UInt32} {Arg : Expr .anon}
    (hst : WmFullStateInv envAt st) (harg : ExprDenotes st.arena arg Arg)
    (haSp0 : st.wm.argSp = aSp0) (hpSp0 : st.wm.projSp = pSp0) :
    let res : WmState × ExprId := wmNatArgEval fuel st arg aSp0 pSp0
    ArenaExt st.arena res.1.arena ∧
    WmFullStateInv envAt res.1 ∧
    res.1.curEpoch = st.curEpoch ∧
    res.1.taskLimit = st.taskLimit ∧
    res.1.taskCaps = st.taskCaps ∧
    st.maxReadLim.toNat ≤ res.1.maxReadLim.toNat ∧
    res.1.wm.argCap = st.wm.argCap ∧
    res.1.wm.projCap = st.wm.projCap ∧
    res.1.wm.argSp = aSp0 ∧
    res.1.wm.projSp = pSp0 ∧
    (∀ idx : UInt32, idx.toNat < aSp0.toNat → res.1.wm.argAt idx = st.wm.argAt idx) ∧
    (∀ idx : Nat, idx < pSp0.toNat →
      res.1.wm.projStruct.getD idx 0 = st.wm.projStruct.getD idx 0 ∧
      res.1.wm.projField.getD idx 0 = st.wm.projField.getD idx 0 ∧
      res.1.wm.projArgMark.getD idx 0 = st.wm.projArgMark.getD idx 0) ∧
    (res.2 ≠ notFound32 →
      ∃ W, ExprDenotes res.1.arena res.2 W ∧
        (∀ (lim caps : UInt32) (d : Nat),
          res.1.maxReadLim.toNat ≤ lim.toNat → capsCompatible st.taskCaps caps = true →
          CapsSound st.arena.env envAt lim caps →
          KhmRedLE (envAt lim) d Arg W)) := by
  subst haSp0; subst hpSp0
  unfold wmNatArgEval
  cases hraw : wmRawNatLit? st.arena arg with
  | some _ =>
    exact ⟨ArenaExt.refl _, hst, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl, rfl,
           fun _ _ => rfl, fun _ _ => ⟨rfl, rfl, rfl⟩,
           fun _ => ⟨Arg, harg, fun _ _ _ _ _ _ => KhmRedLE.refl _⟩⟩
  | none =>
    dsimp only
    cases hhit : (st.rawWhnfC.getHit arg st.curEpoch st.taskLimit st.taskCaps).isHit with
    | true =>
      simp only [↓reduceIte]
      have hgh := EpochMap32.getHit_sound hst.rawWhnfCache arg st.taskLimit st.taskCaps hhit
      obtain ⟨hreqLe, _, hcomp0, E0, W, hE0, hWD, _, hWRed⟩ := hgh
      have hEeq : E0 = Arg := hE0.det harg
      rw [hEeq] at hWRed
      have hnr := noteReadLim_spec hst hreqLe
      obtain ⟨ha1, hwm1, _, hep1, htl1, htc1, hmr1, hreqRead, hst1⟩ := hnr
      exact ⟨ha1 ▸ ArenaExt.refl _, hst1, hep1, htl1, htc1, hmr1,
             congrArg WmArea.argCap hwm1, congrArg WmArea.projCap hwm1,
             congrArg WmArea.argSp hwm1, congrArg WmArea.projSp hwm1,
             fun _ _ => by rw [hwm1], fun _ _ => by rw [hwm1]; exact ⟨rfl, rfl, rfl⟩,
             fun _ => ⟨W, ha1 ▸ hWD, fun lim caps d hlim hcomp hcs =>
               hWRed lim caps d (Nat.le_trans hreqRead hlim) (capsCompatible_trans hcomp0 hcomp) hcs⟩⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hstz : WmFullStateInv envAt { st with maxReadLim := (0 : UInt32) } :=
        ⟨hst.arenaInv, hst.wmWF, hst.rawWhnfCache, hst.deltaCache, hst.instCache,
         hst.lvlCache, hst.envSim, hst.capsSound, Nat.zero_le _⟩
      have hrun := ihRun true true { st with maxReadLim := (0 : UInt32) } arg
        st.wm.argSp st.wm.projSp st.wm.argSp Arg [] id hstz harg
        (ArgStackDenotes.nil (Nat.le_refl _))
        (ProjStackDenotes.nil (Nat.le_refl _) (Nat.le_refl _))
      rcases hr0 : wmRunLoop fuel true true { st with maxReadLim := (0 : UInt32) } arg st.wm.argSp st.wm.projSp with ⟨stR, r0⟩
      rw [hr0] at hrun; dsimp only [Prod.fst, Prod.snd]
      obtain ⟨hextR, hstR, hepR, htlR, htcR, _, haCR, hpCR, haKR, hpKR, hsr0⟩ := hrun
      have hmaxLe : (u32Max st.maxReadLim stR.maxReadLim).toNat ≤ stR.taskLimit.toNat := by
        unfold u32Max; split
        · exact hstR.readLimLe
        · rw [htlR]; exact hst.readLimLe
      have hwmRWF : ((stR.wm.setArgSp st.wm.argSp).setProjSp st.wm.projSp).WellFormed :=
        WmArea.setProjSp_wf (WmArea.setArgSp_wf hstR.wmWF (by rw [haCR]; exact hst.wmWF.1))
          (by change st.wm.projSp.toNat ≤ stR.wm.projCap.toNat; rw [hpCR]; exact hst.wmWF.2.2.2.2.1)
      have hfail : ArenaExt st.arena stR.arena ∧
          WmFullStateInv envAt { stR with wm := (stR.wm.setArgSp st.wm.argSp).setProjSp st.wm.projSp, maxReadLim := u32Max st.maxReadLim stR.maxReadLim } ∧
          stR.curEpoch = st.curEpoch ∧ stR.taskLimit = st.taskLimit ∧ stR.taskCaps = st.taskCaps ∧
          st.maxReadLim.toNat ≤ (u32Max st.maxReadLim stR.maxReadLim).toNat ∧
          stR.wm.argCap = st.wm.argCap ∧ stR.wm.projCap = st.wm.projCap ∧
          st.wm.argSp = st.wm.argSp ∧ st.wm.projSp = st.wm.projSp ∧
          (∀ idx : UInt32, idx.toNat < st.wm.argSp.toNat → stR.wm.argAt idx = st.wm.argAt idx) ∧
          (∀ idx : Nat, idx < st.wm.projSp.toNat →
            stR.wm.projStruct.getD idx 0 = st.wm.projStruct.getD idx 0 ∧
            stR.wm.projField.getD idx 0 = st.wm.projField.getD idx 0 ∧
            stR.wm.projArgMark.getD idx 0 = st.wm.projArgMark.getD idx 0) ∧
          (notFound32 ≠ notFound32 →
            ∃ W, ExprDenotes stR.arena notFound32 W ∧
              (∀ (lim caps : UInt32) (d : Nat),
                (u32Max st.maxReadLim stR.maxReadLim).toNat ≤ lim.toNat → capsCompatible st.taskCaps caps = true →
                CapsSound st.arena.env envAt lim caps → KhmRedLE (envAt lim) d Arg W)) :=
        ⟨hextR, ⟨hstR.arenaInv, hwmRWF, hstR.rawWhnfCache, hstR.deltaCache, hstR.instCache,
                 hstR.lvlCache, hstR.envSim, hstR.capsSound, hmaxLe⟩,
         hepR, htlR, htcR, u32Max_le_left _ _, haCR, hpCR, rfl, rfl, haKR, hpKR, fun h => absurd rfl h⟩
      dsimp only [wmNatRunFinish]
      cases r0 with
      | needBeta _ _ _ _ _ | needProjCert _ _ _ _ _ _ | needIotaCert _ _ _ _ _ _ _ _ _ _ _ _ _ _ | needIotaMajorWhnf _ _ _ _ _ _ _ _ _ _ | fallback =>
        exact hfail
      | done w0 =>
        dsimp only
        obtain ⟨haSpR, hpSpR, W0, hW0D, hW0Ord, hW0Red⟩ := hsr0
        have hrwc1 : (stR.rawWhnfC.insert arg w0 stR.maxReadLim stR.taskCaps stR.curEpoch).Inv
            (WmWhnfCacheEntry envAt stR.arena) stR.curEpoch :=
          EpochMap32.insert_inv hstR.rawWhnfCache
            ⟨Arg, W0, harg.mono hextR, hW0D, hW0Ord,
             fun lim caps d hlim hcomp hcsLim =>
               hW0Red lim caps d hlim (htcR ▸ hcomp) (hextR.env_eq_get ▸ hcsLim)⟩
        have hstC : WmFullStateInv envAt
            { stR with rawWhnfC := stR.rawWhnfC.insert arg w0 stR.maxReadLim stR.taskCaps stR.curEpoch,
                       maxReadLim := u32Max st.maxReadLim stR.maxReadLim } :=
          ⟨hstR.arenaInv, hstR.wmWF, hrwc1, hstR.deltaCache, hstR.instCache,
           hstR.lvlCache, hstR.envSim, hstR.capsSound, hmaxLe⟩
        exact ⟨hextR, hstC, hepR, htlR, htcR, u32Max_le_left _ _, haCR, hpCR,
               haSpR, hpSpR, haKR, hpKR,
               fun _ => ⟨W0, hW0D, fun lim caps d hlim hcomp hcs =>
                 hW0Red lim caps d (Nat.le_trans (u32Max_le_right _ _) hlim) hcomp hcs⟩⟩

private theorem wmNatLit_step {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ihRun : ∀ (doDelta allowZeta : Bool) (st : WmState) (cur : ExprId) (argBase projBase rootArgBase : UInt32)
      (Cur : Expr .anon) (args : List (Expr .anon)) (ctx : Expr .anon → Expr .anon),
      WmFullStateInv envAt st → ExprDenotes st.arena cur Cur →
      ArgStackDenotes st.arena st.wm argBase st.wm.argSp args →
      ProjStackDenotes st.arena st.wm projBase rootArgBase st.wm.projSp argBase ctx →
      WmStepPost envAt st rootArgBase projBase (ctx (Expr.mkAppN Cur args))
        (wmRunLoop fuel doDelta allowZeta st cur argBase projBase))
    {st : WmState} {headExpr : ExprId} {argBase nArgs : UInt32}
    {Head : Expr .anon} {args : List (Expr .anon)}
    (hst : WmFullStateInv envAt st) (hhead : ExprDenotes st.arena headExpr Head)
    (hargs : ArgStackDenotes st.arena st.wm argBase st.wm.argSp args)
    (hnArgs : nArgs = st.wm.argSp - argBase) :
    WmNatLitPost envAt st argBase Head args (wmNatLit (fuel + 1) st headExpr nArgs) := by
  have hmiss : WmNatLitPost envAt st argBase Head args (st, notFound32) :=
    ⟨ArenaExt.refl _, hst, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl,
     fun _ _ => ⟨rfl, rfl, rfl⟩, by rw [prop_ite_true rfl]; exact ⟨rfl, fun _ _ => rfl⟩⟩
  have hnArgsNat : nArgs.toNat = args.length := by
    rw [hnArgs, u32_sub_toNat hargs.1, hargs.2.2.1]
  rw [wmNatLit_succ]
  refine ite_elim (fun _ => hmiss) (fun htagF => ?_)
  have htagEq : st.arena.exprTag headExpr = etagConst0 := by
    cases hb : (st.arena.exprTag headExpr == etagConst0) with
    | true => exact (beqU32_eq_true _ _).mp hb
    | false =>
      have : (st.arena.exprTag headExpr != etagConst0) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
      rw [this] at htagF; exact Bool.noConfusion htagF
  have hHeadEq : Head = .const (st.arena.env.keyOfCid (st.arena.exprArg0 headExpr)) [] := by
    cases hhead with
    | const0 _ _ ha0 => rw [ha0]
    | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const1 _ ht _ _ _ | const _ ht _ _ _ _ _
    | app _ ht _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _ | letE _ ht _ _ _ _ _ _ _ _
    | natImm _ ht _ _ | natBig _ ht _ _ | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ =>
      rw [htagEq] at ht; exact absurd ht (by decide)
  let cid := st.arena.exprArg0 headExpr
  -- Branch 1: `Nat.succ`
  refine ite_elim (fun hsucc => ?_) (fun _ => ?_)
  · have ⟨h12, hcapNat⟩ := (Bool.and_eq_true _ _).mp hsucc
    have ⟨hcidB, hge1B⟩ := (Bool.and_eq_true _ _).mp h12
    have hcidEq : cid = cidNatSucc := (beqU32_eq_true _ _).mp hcidB
    have hge1 : 1 ≤ args.length := by
      have h0 := (u32Le_eq_true _ _).mp hge1B
      change 1 ≤ nArgs.toNat at h0; omega
    have harg0D : ExprDenotes st.arena (st.wm.argAt (st.wm.argSp - (1 : UInt32))) args[0] := by
      have h0 := hargs.2.2.2 0 hge1
      have hsub0 : st.wm.argSp - (1 : UInt32) - UInt32.ofNat 0 = st.wm.argSp - (1 : UInt32) := by
        apply u32_eq_of_toNat_eq; rw [u32_sub_toNat (by show (0 : UInt32).toNat ≤ _; exact Nat.zero_le _)]; simp
      rwa [hsub0] at h0
    refine ite_elim (fun _ => hmiss) (fun _ => ?_)
    have hred0 := wmNatArgReduce_sound ihRun hst harg0D rfl rfl
    rcases hr0 : wmNatArgEval fuel st (st.wm.argAt (st.wm.argSp - (1 : UInt32))) st.wm.argSp st.wm.projSp with ⟨st1, w0⟩
    rw [hr0] at hred0; dsimp only [Prod.fst, Prod.snd]
    obtain ⟨hext1, hst1, hep1, htl1, htc1, hmr1, haC1, hpC1, haSp1, hpSp1, haK1, hpK1, hW0Ok⟩ := hred0
    refine ite_elim (fun _ =>
      ⟨hext1, hst1, hep1, htl1, htc1, hmr1, haC1, hpC1, hpSp1, hpK1,
       by rw [prop_ite_true rfl]; exact ⟨haSp1, haK1⟩⟩) (fun hne0 => ?_)
    have hne0' : w0 ≠ notFound32 := fun h => Bool.noConfusion (((beqU32_eq_true _ _).mpr h).symm.trans hne0)
    obtain ⟨W0, hW0D, hW0Red⟩ := hW0Ok hne0'
    cases hraw : wmRawNatLit? st1.arena w0 with
    | none =>
      dsimp only
      exact ⟨hext1, hst1, hep1, htl1, htc1, hmr1, haC1, hpC1, hpSp1, hpK1,
             by rw [prop_ite_true rfl]; exact ⟨haSp1, haK1⟩⟩
    | some n =>
      dsimp only
      have hvisSucc := (hst.capsSound.natLit hcapNat).2
      have hnr := noteReadLim_spec (lim := st1.arena.env.consts.declLimitAt cidNatSucc + (1 : UInt32))
        hst1 (by rw [htl1, hext1.env_eq_get]; exact (declLimit_succ_le_of_visible hvisSucc).2)
      generalize hst2Eq : st1.noteReadLim (st1.arena.env.consts.declLimitAt cidNatSucc + (1 : UInt32)) = st2
      rw [hst2Eq] at hnr
      obtain ⟨ha2, hwm2, _, hep2, htl2, htc2, hmr2, _, hst2⟩ := hnr
      have hml := mkNatLit_spec st2.arena (n + 1) st2.curEpoch hst2.arenaInv
      rcases hrm : st2.arena.mkNatLit (n + 1) st2.curEpoch with ⟨a1, res⟩
      rw [hrm] at hml; dsimp only at hml
      obtain ⟨hext2, hi1, hresD⟩ := hml
      have hsp2 : st2.wm.argSp = st.wm.argSp := (congrArg WmArea.argSp hwm2).trans haSp1
      have hsub1 : (st2.wm.argSp - (1 : UInt32)).toNat = st.wm.argSp.toNat - 1 := by
        rw [hsp2, u32_sub_toNat (by show 1 ≤ st.wm.argSp.toNat; have := hargs.1; have := hargs.2.2.1; omega)]; rfl
      have hwmPopWF : (st2.wm.setArgSp (st2.wm.argSp - (1 : UInt32))).WellFormed :=
        WmArea.setArgSp_wf hst2.wmWF (by rw [hsub1]; have := hst2.wmWF.1; rw [hsp2] at this; omega)
      have hkeepPop : ∀ idx : UInt32, idx.toNat < (st2.wm.argSp - (1 : UInt32)).toNat →
          st2.wm.argAt idx = st.wm.argAt idx := by
        intro idx hidx; rw [hwm2]; exact haK1 idx (by omega)
      refine ite_elim (fun _ => ?_) (fun hs => ?_)
      · refine ⟨(hext1.trans (ha2 ▸ ArenaExt.refl _)).trans hext2,
                hst2.withArena hext2 hi1,
                hep2.trans hep1, htl2.trans htl1, htc2.trans htc1, Nat.le_trans hmr1 hmr2,
                (congrArg WmArea.argCap hwm2).trans haC1, (congrArg WmArea.projCap hwm2).trans hpC1,
                (congrArg WmArea.projSp hwm2).trans hpSp1,
                fun idx hidx => by rw [hwm2]; exact hpK1 idx hidx, ?_⟩
        rw [prop_ite_false (by decide), prop_ite_true isSentinel32_fallback]
        intro idx hidx; rw [hwm2]; exact haK1 idx (by have := hargs.1; omega)
      · have hneNF : res ≠ notFound32 := fun h0 => by
          rw [h0, show isSentinel32 notFound32 = true by decide] at hs; exact Bool.noConfusion hs
        have hsplit := argStack_split_top (n := 1)
          ((hargs.mono ((hext1.trans (ha2 ▸ ArenaExt.refl _)).trans hext2)).agree
            (by rw [hsp2]; exact Nat.le_refl _) (fun idx hidx => by rw [hwm2]; exact haK1 idx hidx))
          hge1
        have hremD : ArgStackDenotes a1 (st2.wm.setArgSp (st2.wm.argSp - (1 : UInt32)))
            argBase (st2.wm.argSp - (1 : UInt32)) (args.drop 1) := by
          have h0 := hsplit.2.2.2.agree (wm' := st2.wm.setArgSp (st2.wm.argSp - (1 : UInt32)))
            (by change (st.wm.argSp - (1 : UInt32)).toNat ≤ (st2.wm.argSp - (1 : UInt32)).toNat; rw [hsp2]; exact Nat.le_refl _)
            (fun _ _ => rfl)
          rwa [← hsp2] at h0
        refine ⟨(hext1.trans (ha2 ▸ ArenaExt.refl _)).trans hext2,
                hst2.withArenaWm hext2 hi1 hwmPopWF,
                hep2.trans hep1, htl2.trans htl1, htc2.trans htc1, Nat.le_trans hmr1 hmr2,
                (congrArg WmArea.argCap hwm2).trans haC1, (congrArg WmArea.projCap hwm2).trans hpC1,
                (congrArg WmArea.projSp hwm2).trans hpSp1,
                fun idx hidx => by rw [hwm2]; exact hpK1 idx hidx, ?_⟩
        rw [prop_ite_false hneNF, prop_ite_false (by rw [hs]; decide)]
        refine ⟨1, .lit (.natVal (n + 1)), hge1, hsub1,
                by change argBase.toNat ≤ (st2.wm.argSp - (1 : UInt32)).toNat; rw [hsub1]; have := hargs.1; have := hargs.2.2.1; omega,
                hkeepPop, hresD hs, hremD, fun _ => trivial, fun lim caps d hlim hcomp hcsLim => ?_⟩
        obtain ⟨K, hKR, hKLE⟩ := hW0Red lim caps d (Nat.le_trans hmr2 hlim) hcomp hcsLim
        have hrawW0 := wmRawNatLit?_sound (hext1.env_eq_get ▸ hst.envSim) hW0D hraw
        have hrawK : rawNatLit? K = some n := (LevelEquivExpr.rawNatLit?_eq hKLE).trans hrawW0
        have hnatSup := (hcsLim.natLit (capsCompatible_hasNat hcomp hcapNat)).1
        have hStep : KhmRedLE (envAt lim) d (.app Head args[0]) (.lit (.natVal (n + 1))) := by
          apply KhmRedLE.of_red
          rw [hHeadEq, show st.arena.env.keyOfCid cid = natSuccName from
            by rw [hcidEq, hst.envSim.pinnedRoles cidNatSucc .natSucc rfl]]
          exact .natSucc hnatSup hKR hrawK
        cases args with
        | nil => simp at hge1
        | cons a0 rest => exact hStep.mkAppN_fn rest
  -- Branch 2: `Nat` ops (`Nat.pred` or binary)
  · refine ite_elim (fun _ => hmiss) (fun hopOk => ?_)
    have ⟨hopNe, hcapOp⟩ := Bool.or_eq_false_iff.mp hopOk
    have hopNe' : natOpIdxOfCid cid ≠ notFound32 := fun h =>
      Bool.noConfusion (((beqU32_eq_true _ _).mpr h).symm.trans hopNe)
    have hcapOp' : capsHasNatOp st.taskCaps (natOpIdxOfCid cid) = true := by
      cases hb : capsHasNatOp st.taskCaps (natOpIdxOfCid cid) with | true => rfl | false => rw [hb] at hcapOp; exact Bool.noConfusion hcapOp
    refine ite_not_elim (fun _ => hmiss) (fun hvisOp => ?_)
    -- Branch 2a: `Nat.pred`
    refine ite_elim (fun hpred => ?_) (fun _ => ?_)
    · have ⟨hcidB, hge1B⟩ := (Bool.and_eq_true _ _).mp hpred
      have hcidEq : cid = cidNatPred := (beqU32_eq_true _ _).mp hcidB
      have hge1 : 1 ≤ args.length := by
        have h0 := (u32Le_eq_true _ _).mp hge1B
        change 1 ≤ nArgs.toNat at h0; omega
      have harg0D : ExprDenotes st.arena (st.wm.argAt (st.wm.argSp - (1 : UInt32))) args[0] := by
        have h0 := hargs.2.2.2 0 hge1
        have hsub0 : st.wm.argSp - (1 : UInt32) - UInt32.ofNat 0 = st.wm.argSp - (1 : UInt32) := by
          apply u32_eq_of_toNat_eq; rw [u32_sub_toNat (by show (0 : UInt32).toNat ≤ _; exact Nat.zero_le _)]; simp
        rwa [hsub0] at h0
      refine ite_elim (fun _ => hmiss) (fun _ => ?_)
      have hred0 := wmNatArgReduce_sound ihRun hst harg0D rfl rfl
      rcases hr0 : wmNatArgEval fuel st (st.wm.argAt (st.wm.argSp - (1 : UInt32))) st.wm.argSp st.wm.projSp with ⟨st1, w0⟩
      rw [hr0] at hred0; dsimp only [Prod.fst, Prod.snd]
      obtain ⟨hext1, hst1, hep1, htl1, htc1, hmr1, haC1, hpC1, haSp1, hpSp1, haK1, hpK1, hW0Ok⟩ := hred0
      refine ite_elim (fun _ =>
        ⟨hext1, hst1, hep1, htl1, htc1, hmr1, haC1, hpC1, hpSp1, hpK1,
         by rw [prop_ite_true rfl]; exact ⟨haSp1, haK1⟩⟩) (fun hne0 => ?_)
      have hne0' : w0 ≠ notFound32 := fun h => Bool.noConfusion (((beqU32_eq_true _ _).mpr h).symm.trans hne0)
      obtain ⟨W0, hW0D, hW0Red⟩ := hW0Ok hne0'
      cases hraw : wmRawNatLit? st1.arena w0 with
      | none =>
        dsimp only
        exact ⟨hext1, hst1, hep1, htl1, htc1, hmr1, haC1, hpC1, hpSp1, hpK1,
               by rw [prop_ite_true rfl]; exact ⟨haSp1, haK1⟩⟩
      | some n =>
        dsimp only
        have hlimOp := declLimit_succ_le_of_visible hvisOp
        have hnr := noteReadLim_spec (lim := st1.arena.env.consts.declLimitAt cid + (1 : UInt32))
          hst1 (by rw [htl1, hext1.env_eq_get]; exact hlimOp.2)
        generalize hst2Eq : st1.noteReadLim (st1.arena.env.consts.declLimitAt cid + (1 : UInt32)) = st2
        rw [hst2Eq] at hnr
        obtain ⟨ha2, hwm2, _, hep2, htl2, htc2, hmr2, hOpRead, hst2⟩ := hnr
        have hev := wmNatOpEval_sound cid n 0 hst2
        rcases hre : wmNatOpEval st2 cid n 0 with ⟨st3, res⟩
        rw [hre] at hev
        obtain ⟨hext3, hst3, hwm3, hep3, htl3, htc3, hmr3, hresOk⟩ := hev
        have hext03 : ArenaExt st.arena st3.arena := (hext1.trans (ha2 ▸ ArenaExt.refl _)).trans hext3
        have hsp3 : st3.wm.argSp = st.wm.argSp := (congrArg WmArea.argSp (hwm3.trans hwm2)).trans haSp1
        have haC3 : st3.wm.argCap = st.wm.argCap := (congrArg WmArea.argCap (hwm3.trans hwm2)).trans haC1
        have hpC3 : st3.wm.projCap = st.wm.projCap := (congrArg WmArea.projCap (hwm3.trans hwm2)).trans hpC1
        have hpSp3 : st3.wm.projSp = st.wm.projSp := (congrArg WmArea.projSp (hwm3.trans hwm2)).trans hpSp1
        have haK3 : ∀ idx : UInt32, idx.toNat < st.wm.argSp.toNat → st3.wm.argAt idx = st.wm.argAt idx := by
          intro idx hidx; rw [hwm3, hwm2]; exact haK1 idx hidx
        have hpK3 : ∀ idx : Nat, idx < st.wm.projSp.toNat →
            st3.wm.projStruct.getD idx 0 = st.wm.projStruct.getD idx 0 ∧
            st3.wm.projField.getD idx 0 = st.wm.projField.getD idx 0 ∧
            st3.wm.projArgMark.getD idx 0 = st.wm.projArgMark.getD idx 0 := by
          intro idx hidx; rw [hwm3, hwm2]; exact hpK1 idx hidx
        refine ite_elim (fun hbad => ?_) (fun hgood => ?_)
        · refine ⟨hext03, hst3, hep3.trans (hep2.trans hep1), htl3.trans (htl2.trans htl1),
                  htc3.trans (htc2.trans htc1), hmr3 ▸ Nat.le_trans hmr1 hmr2,
                  haC3, hpC3, hpSp3, hpK3, ?_⟩
          by_cases hnf : res = notFound32
          · rw [prop_ite_true hnf]; exact ⟨hsp3, haK3⟩
          · rw [prop_ite_false hnf]
            have hsT : isSentinel32 res = true := by
              rcases (Bool.or_eq_true _ _).mp hbad with h1 | h2
              · exact absurd ((beqU32_eq_true _ _).mp h1) hnf
              · exact h2
            rw [prop_ite_true hsT]
            intro idx hidx; exact haK3 idx (by have := hargs.1; omega)
        · have ⟨hnfB, hnsB⟩ := Bool.or_eq_false_iff.mp hgood
          have hnf : res ≠ notFound32 := fun h => Bool.noConfusion (((beqU32_eq_true _ _).mpr h).symm.trans hnfB)
          obtain ⟨Out, hOutD, hOpRes, _⟩ := hresOk hnsB
          have hsub1 : (st3.wm.argSp - (1 : UInt32)).toNat = st.wm.argSp.toNat - 1 := by
            rw [hsp3, u32_sub_toNat (by show 1 ≤ st.wm.argSp.toNat; have := hargs.1; have := hargs.2.2.1; omega)]; rfl
          have hwmPopWF : (st3.wm.setArgSp (st3.wm.argSp - (1 : UInt32))).WellFormed :=
            WmArea.setArgSp_wf hst3.wmWF (by rw [hsub1]; have := hst3.wmWF.1; rw [hsp3] at this; omega)
          have hsplit := argStack_split_top (n := 1)
            ((hargs.mono hext03).agree (by rw [hsp3]; exact Nat.le_refl _) haK3) hge1
          have hremD : ArgStackDenotes st3.arena (st3.wm.setArgSp (st3.wm.argSp - (1 : UInt32)))
              argBase (st3.wm.argSp - (1 : UInt32)) (args.drop 1) := by
            have h0 := hsplit.2.2.2.agree (wm' := st3.wm.setArgSp (st3.wm.argSp - (1 : UInt32)))
              (by change (st.wm.argSp - (1 : UInt32)).toNat ≤ (st3.wm.argSp - (1 : UInt32)).toNat; rw [hsp3]; exact Nat.le_refl _)
              (fun _ _ => rfl)
            rwa [← hsp3] at h0
          refine ⟨hext03, hst3.withWm hwmPopWF, hep3.trans (hep2.trans hep1),
                  htl3.trans (htl2.trans htl1), htc3.trans (htc2.trans htc1),
                  hmr3 ▸ Nat.le_trans hmr1 hmr2, haC3, hpC3, hpSp3, hpK3, ?_⟩
          rw [prop_ite_false hnf, prop_ite_false (by rw [hnsB]; decide)]
          refine ⟨1, Out, hge1, hsub1,
                  by change argBase.toNat ≤ (st3.wm.argSp - (1 : UInt32)).toNat; rw [hsub1]; have := hargs.1; have := hargs.2.2.1; omega,
                  fun idx hidx => haK3 idx (by change idx.toNat < (st3.wm.argSp - (1 : UInt32)).toNat at hidx; rw [hsub1] at hidx; omega),
                  hOutD, hremD, fun S => fVarsOrdered_of_not_hasFvar S (natOpResult_noFVar hOpRes),
                  fun lim caps d hlim hcomp hcsLim => ?_⟩
          obtain ⟨K, hKR, hKLE⟩ := hW0Red lim caps d (Nat.le_trans hmr2 (hmr3 ▸ hlim)) hcomp hcsLim
          have hrawK : rawNatLit? K = some n :=
            (LevelEquivExpr.rawNatLit?_eq hKLE).trans (wmRawNatLit?_sound (hext1.env_eq_get ▸ hst.envSim) hW0D hraw)
          have hvisLim : st.arena.env.consts.isVisibleAt cid lim = true :=
            isVisibleAt_of_declLimit_succ_le hvisOp (Nat.le_trans (hext1.env_eq_get ▸ hOpRead) (hmr3 ▸ hlim))
          have hstored := hcsLim.natOp cid hopNe' (capsCompatible_hasNatOp hcomp hcapOp') hvisLim
          have hpredName : st.arena.env.keyOfCid cid = natPredName := by
            rw [hcidEq, hst.envSim.pinnedRoles cidNatPred .natPred rfl]
          rw [hpredName] at hstored
          have hOutEq : Out = .lit (.natVal (n - 1)) := by
            rw [ha2, hext1.env_eq_get, hpredName] at hOpRes
            simp [natOpResult, natPredName] at hOpRes; exact hOpRes.symm
          have hStep : KhmRedLE (envAt lim) d (.app Head args[0]) Out := by
            apply KhmRedLE.of_red
            rw [hHeadEq, hpredName, hOutEq]
            exact .natPred hstored hKR hrawK
          cases args with
          | nil => simp at hge1
          | cons a0 rest => exact hStep.mkAppN_fn rest
    -- Branch 2b: binary `Nat` ops
    · refine ite_elim (fun hbin => ?_) (fun _ => hmiss)
      have ⟨hnePredB, hge2B⟩ := (Bool.and_eq_true _ _).mp hbin
      have hnePred : cid ≠ cidNatPred := (bneU32_eq_true _ _).mp hnePredB
      have hge2 : 2 ≤ args.length := by
        have h0 := (u32Le_eq_true _ _).mp hge2B
        change 2 ≤ nArgs.toNat at h0; omega
      have harg0D : ExprDenotes st.arena (st.wm.argAt (st.wm.argSp - (1 : UInt32))) args[0] := by
        have h0 := hargs.2.2.2 0 (by omega)
        have hsub0 : st.wm.argSp - (1 : UInt32) - UInt32.ofNat 0 = st.wm.argSp - (1 : UInt32) := by
          apply u32_eq_of_toNat_eq; rw [u32_sub_toNat (by show (0 : UInt32).toNat ≤ _; exact Nat.zero_le _)]; simp
        rwa [hsub0] at h0
      have harg1D : ExprDenotes st.arena (st.wm.argAt (st.wm.argSp - (2 : UInt32))) args[1] := by
        have h1 := hargs.2.2.2 1 (by omega)
        have hsub1 : st.wm.argSp - (1 : UInt32) - UInt32.ofNat 1 = st.wm.argSp - (2 : UInt32) := by
          apply u32_eq_of_toNat_eq
          have hge : 2 ≤ st.wm.argSp.toNat := by have := hargs.1; have := hargs.2.2.1; omega
          have h1u : UInt32.ofNat 1 = (1 : UInt32) := rfl
          have h1n : (1 : UInt32).toNat = 1 := rfl
          have h2n : (2 : UInt32).toNat = 2 := rfl
          have hs1 : (st.wm.argSp - (1 : UInt32)).toNat = st.wm.argSp.toNat - 1 := u32_sub_toNat (by omega)
          rw [h1u, u32_sub_toNat (by rw [hs1, h1n]; omega), hs1,
              u32_sub_toNat (by rw [h2n]; omega), h1n, h2n]; omega
        rwa [hsub1] at h1
      refine ite_elim (fun _ => hmiss) (fun _ => ?_)
      have hred0 := wmNatArgReduce_sound ihRun hst harg0D rfl rfl
      rcases hr0 : wmNatArgEval fuel st (st.wm.argAt (st.wm.argSp - (1 : UInt32))) st.wm.argSp st.wm.projSp with ⟨st1, w0⟩
      rw [hr0] at hred0; dsimp only [Prod.fst, Prod.snd]
      obtain ⟨hext1, hst1, hep1, htl1, htc1, hmr1, haC1, hpC1, haSp1, hpSp1, haK1, hpK1, hW0Ok⟩ := hred0
      refine ite_elim (fun _ =>
        ⟨hext1, hst1, hep1, htl1, htc1, hmr1, haC1, hpC1, hpSp1, hpK1,
         by rw [prop_ite_true rfl]; exact ⟨haSp1, haK1⟩⟩) (fun hne0 => ?_)
      have hne0' : w0 ≠ notFound32 := fun h => Bool.noConfusion (((beqU32_eq_true _ _).mpr h).symm.trans hne0)
      obtain ⟨W0, hW0D, hW0Red⟩ := hW0Ok hne0'
      cases hraw0 : wmRawNatLit? st1.arena w0 with
      | none =>
        dsimp only
        exact ⟨hext1, hst1, hep1, htl1, htc1, hmr1, haC1, hpC1, hpSp1, hpK1,
               by rw [prop_ite_true rfl]; exact ⟨haSp1, haK1⟩⟩
      | some n1 =>
        dsimp only
        have hred1 := wmNatArgReduce_sound ihRun hst1 (harg1D.mono hext1) haSp1 hpSp1
        rcases hr1 : wmNatArgEval fuel st1 (st.wm.argAt (st.wm.argSp - (2 : UInt32))) st.wm.argSp st.wm.projSp with ⟨st2, w1⟩
        rw [hr1] at hred1; dsimp only [Prod.fst, Prod.snd]
        obtain ⟨hext2, hst2, hep2, htl2, htc2, hmr2, haC2, hpC2, haSp02, hpSp02, haK2, hpK2, hW1Ok⟩ := hred1
        have hext02 : ArenaExt st.arena st2.arena := hext1.trans hext2
        have haK02 : ∀ idx : UInt32, idx.toNat < st.wm.argSp.toNat → st2.wm.argAt idx = st.wm.argAt idx :=
          fun idx hidx => (haK2 idx hidx).trans (haK1 idx hidx)
        have hpK02 : ∀ idx : Nat, idx < st.wm.projSp.toNat →
            st2.wm.projStruct.getD idx 0 = st.wm.projStruct.getD idx 0 ∧
            st2.wm.projField.getD idx 0 = st.wm.projField.getD idx 0 ∧
            st2.wm.projArgMark.getD idx 0 = st.wm.projArgMark.getD idx 0 :=
          fun idx hidx =>
            ⟨(hpK2 idx hidx).1.trans (hpK1 idx hidx).1,
             (hpK2 idx hidx).2.1.trans (hpK1 idx hidx).2.1,
             (hpK2 idx hidx).2.2.trans (hpK1 idx hidx).2.2⟩
        refine ite_elim (fun _ =>
          ⟨hext02, hst2, hep2.trans hep1, htl2.trans htl1, htc2.trans htc1,
           Nat.le_trans hmr1 hmr2, haC2.trans haC1, hpC2.trans hpC1, hpSp02, hpK02,
           by rw [prop_ite_true rfl]; exact ⟨haSp02, haK02⟩⟩) (fun hne1 => ?_)
        have hne1' : w1 ≠ notFound32 := fun h => Bool.noConfusion (((beqU32_eq_true _ _).mpr h).symm.trans hne1)
        obtain ⟨W1, hW1D, hW1Red⟩ := hW1Ok hne1'
        cases hraw1 : wmRawNatLit? st2.arena w1 with
        | none =>
          dsimp only
          exact ⟨hext02, hst2, hep2.trans hep1, htl2.trans htl1, htc2.trans htc1,
                 Nat.le_trans hmr1 hmr2, haC2.trans haC1, hpC2.trans hpC1, hpSp02, hpK02,
                 by rw [prop_ite_true rfl]; exact ⟨haSp02, haK02⟩⟩
        | some n2 =>
          dsimp only
          have hlimOp := declLimit_succ_le_of_visible hvisOp
          have hnr := noteReadLim_spec (lim := st2.arena.env.consts.declLimitAt cid + (1 : UInt32))
            hst2 (by rw [htl2, htl1, hext02.env_eq_get]; exact hlimOp.2)
          generalize hst3Eq : st2.noteReadLim (st2.arena.env.consts.declLimitAt cid + (1 : UInt32)) = st3
          rw [hst3Eq] at hnr
          obtain ⟨ha3, hwm3, _, hep3, htl3, htc3, hmr3, hOpRead, hst3⟩ := hnr
          have hev := wmNatOpEval_sound cid n1 n2 hst3
          rcases hre : wmNatOpEval st3 cid n1 n2 with ⟨st4, res⟩
          rw [hre] at hev
          obtain ⟨hext4, hst4, hwm4, hep4, htl4, htc4, hmr4, hresOk⟩ := hev
          have hext04 : ArenaExt st.arena st4.arena := (hext02.trans (ha3 ▸ ArenaExt.refl _)).trans hext4
          have hsp4 : st4.wm.argSp = st.wm.argSp := (congrArg WmArea.argSp (hwm4.trans hwm3)).trans haSp02
          have haC4 : st4.wm.argCap = st.wm.argCap := (congrArg WmArea.argCap (hwm4.trans hwm3)).trans (haC2.trans haC1)
          have hpC4 : st4.wm.projCap = st.wm.projCap := (congrArg WmArea.projCap (hwm4.trans hwm3)).trans (hpC2.trans hpC1)
          have hpSp4 : st4.wm.projSp = st.wm.projSp := (congrArg WmArea.projSp (hwm4.trans hwm3)).trans hpSp02
          have haK4 : ∀ idx : UInt32, idx.toNat < st.wm.argSp.toNat → st4.wm.argAt idx = st.wm.argAt idx := by
            intro idx hidx; rw [hwm4, hwm3]; exact haK02 idx hidx
          have hpK4 : ∀ idx : Nat, idx < st.wm.projSp.toNat →
              st4.wm.projStruct.getD idx 0 = st.wm.projStruct.getD idx 0 ∧
              st4.wm.projField.getD idx 0 = st.wm.projField.getD idx 0 ∧
              st4.wm.projArgMark.getD idx 0 = st.wm.projArgMark.getD idx 0 := by
            intro idx hidx; rw [hwm4, hwm3]; exact hpK02 idx hidx
          refine ite_elim (fun hbad => ?_) (fun hgood => ?_)
          · refine ⟨hext04, hst4, hep4.trans (hep3.trans (hep2.trans hep1)),
                    htl4.trans (htl3.trans (htl2.trans htl1)),
                    htc4.trans (htc3.trans (htc2.trans htc1)),
                    hmr4 ▸ Nat.le_trans (Nat.le_trans hmr1 hmr2) hmr3,
                    haC4, hpC4, hpSp4, hpK4, ?_⟩
            by_cases hnf : res = notFound32
            · rw [prop_ite_true hnf]; exact ⟨hsp4, haK4⟩
            · rw [prop_ite_false hnf]
              have hsT : isSentinel32 res = true := by
                rcases (Bool.or_eq_true _ _).mp hbad with h1 | h2
                · exact absurd ((beqU32_eq_true _ _).mp h1) hnf
                · exact h2
              rw [prop_ite_true hsT]
              intro idx hidx; exact haK4 idx (by have := hargs.1; omega)
          · have ⟨hnfB, hnsB⟩ := Bool.or_eq_false_iff.mp hgood
            have hnf : res ≠ notFound32 := fun h => Bool.noConfusion (((beqU32_eq_true _ _).mpr h).symm.trans hnfB)
            obtain ⟨Out, hOutD, hOpRes, hOpBin⟩ := hresOk hnsB
            have hsub2 : (st4.wm.argSp - (2 : UInt32)).toNat = st.wm.argSp.toNat - 2 := by
              rw [hsp4, u32_sub_toNat (by have := hargs.1; have := hargs.2.2.1; show 2 ≤ _; omega)]; rfl
            have hwmPopWF : (st4.wm.setArgSp (st4.wm.argSp - (2 : UInt32))).WellFormed :=
              WmArea.setArgSp_wf hst4.wmWF (by rw [hsub2]; have := hst4.wmWF.1; rw [hsp4] at this; omega)
            have hsplit := argStack_split_top (n := 2)
              ((hargs.mono hext04).agree (by rw [hsp4]; exact Nat.le_refl _) haK4) hge2
            have hremD : ArgStackDenotes st4.arena (st4.wm.setArgSp (st4.wm.argSp - (2 : UInt32)))
                argBase (st4.wm.argSp - (2 : UInt32)) (args.drop 2) := by
              have h0 := hsplit.2.2.2.agree (wm' := st4.wm.setArgSp (st4.wm.argSp - (2 : UInt32)))
                (by change (st.wm.argSp - (2 : UInt32)).toNat ≤ (st4.wm.argSp - (2 : UInt32)).toNat; rw [hsp4]; exact Nat.le_refl _)
                (fun _ _ => rfl)
              rwa [← hsp4] at h0
            refine ⟨hext04, hst4.withWm hwmPopWF,
                    hep4.trans (hep3.trans (hep2.trans hep1)),
                    htl4.trans (htl3.trans (htl2.trans htl1)),
                    htc4.trans (htc3.trans (htc2.trans htc1)),
                    hmr4 ▸ Nat.le_trans (Nat.le_trans hmr1 hmr2) hmr3,
                    haC4, hpC4, hpSp4, hpK4, ?_⟩
            rw [prop_ite_false hnf, prop_ite_false (by rw [hnsB]; decide)]
            refine ⟨2, Out, hge2, hsub2,
                    by change argBase.toNat ≤ (st4.wm.argSp - (2 : UInt32)).toNat; rw [hsub2]; have := hargs.1; have := hargs.2.2.1; omega,
                    fun idx hidx => haK4 idx (by change idx.toNat < (st4.wm.argSp - (2 : UInt32)).toNat at hidx; rw [hsub2] at hidx; omega),
                    hOutD, hremD, fun S => fVarsOrdered_of_not_hasFvar S (natOpResult_noFVar hOpRes),
                    fun lim caps d hlim hcomp hcsLim => ?_⟩
            obtain ⟨K0, hK0R, hK0LE⟩ := hW0Red lim caps d
              (Nat.le_trans (Nat.le_trans hmr2 hmr3) (hmr4 ▸ hlim)) hcomp hcsLim
            obtain ⟨K1, hK1R, hK1LE⟩ := hW1Red lim caps d
              (Nat.le_trans hmr3 (hmr4 ▸ hlim)) (htc1 ▸ hcomp) (hext1.env_eq_get ▸ hcsLim)
            have hrawK0 : rawNatLit? K0 = some n1 :=
              (LevelEquivExpr.rawNatLit?_eq hK0LE).trans (wmRawNatLit?_sound (hext1.env_eq_get ▸ hst.envSim) hW0D hraw0)
            have hrawK1 : rawNatLit? K1 = some n2 :=
              (LevelEquivExpr.rawNatLit?_eq hK1LE).trans (wmRawNatLit?_sound (hext02.env_eq_get ▸ hst.envSim) hW1D hraw1)
            have hvisLim : st.arena.env.consts.isVisibleAt cid lim = true :=
              isVisibleAt_of_declLimit_succ_le hvisOp (Nat.le_trans (hext02.env_eq_get ▸ hOpRead) (hmr4 ▸ hlim))
            have hstored := hcsLim.natOp cid hopNe' (capsCompatible_hasNatOp hcomp hcapOp') hvisLim
            rw [ha3, hext02.env_eq_get] at hOpRes hOpBin
            have hOutZeta : zeta Out = Out := zeta_of_noLetE (natOpResult_noLetE hOpRes)
            have hStep : KhmRedLE (envAt lim) d (.app (.app Head args[0]) args[1]) Out := by
              apply KhmRedLE.of_red
              rw [hHeadEq, hOutZeta]
              exact .natOp (hOpBin hnePred) hstored hK0R hrawK0 hK1R hrawK1 hOpRes
            cases args with
            | nil => simp at hge2
            | cons a0 tl => cases tl with
              | nil => simp at hge2
              | cons a1 rest => exact hStep.mkAppN_fn rest

private theorem wmIota_step {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ihRun : ∀ (doDelta allowZeta : Bool) (st : WmState) (cur : ExprId) (argBase projBase rootArgBase : UInt32)
      (Cur : Expr .anon) (args : List (Expr .anon)) (ctx : Expr .anon → Expr .anon),
      WmFullStateInv envAt st → ExprDenotes st.arena cur Cur →
      ArgStackDenotes st.arena st.wm argBase st.wm.argSp args →
      ProjStackDenotes st.arena st.wm projBase rootArgBase st.wm.projSp argBase ctx →
      WmStepPost envAt st rootArgBase projBase (ctx (Expr.mkAppN Cur args))
        (wmRunLoop fuel doDelta allowZeta st cur argBase projBase))
    {st : WmState} {recHead : ExprId} {nArgs outerArgBase outerProjBase : UInt32}
    {recCid : ConstId} {us : List Level} {recArgs : List (Expr .anon)}
    (hst : WmFullStateInv envAt st)
    (hct : isConstTag (st.arena.exprTag recHead) = true)
    (hrcid : st.arena.exprArg0 recHead = recCid)
    (hhead : ExprDenotes st.arena recHead (.const (st.arena.env.keyOfCid recCid) us))
    (hargs : ArgStackDenotes st.arena st.wm outerArgBase st.wm.argSp recArgs)
    (hnArgs : nArgs = st.wm.argSp - outerArgBase) :
    WmIotaPost envAt st recCid us recArgs outerArgBase outerProjBase
      (wmIota (fuel + 1) st recHead nArgs outerArgBase outerProjBase) := by
  subst hrcid
  have hstuck : WmIotaPost envAt st (st.arena.exprArg0 recHead) us recArgs outerArgBase outerProjBase (st, .done nullHandle) :=
    ⟨ArenaExt.refl _, hst, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl,
     fun _ _ => rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, rfl,
     by dsimp only; rw [prop_ite_true rfl]; exact ⟨rfl, fun _ _ => rfl⟩⟩
  rw [wmIota_succ]
  refine ite_not_elim (fun _ => hstuck) (fun hvisR => ?_)
  refine ite_elim (fun _ => hstuck) (fun hkindB => ?_)
  have hkindR : cmetaKind (st.arena.env.consts.meta0At (st.arena.exprArg0 recHead)) = ckindRec := by
    cases hb : (cmetaKind (st.arena.env.consts.meta0At (st.arena.exprArg0 recHead)) == ckindRec) with
    | true => exact (beqU32_eq_true _ _).mp hb
    | false =>
      have : (cmetaKind (st.arena.env.consts.meta0At (st.arena.exprArg0 recHead)) != ckindRec) = true := by
        show (!beqU32 _ _) = true; exact congrArg (!·) hb
      rw [this] at hkindB; exact Bool.noConfusion hkindB
  refine ite_elim (fun _ => hstuck) (fun hchk => ?_)
  have ⟨hltA, hlvB⟩ := Bool.or_eq_false_iff.mp hchk
  have hneedNat : (hi16 (st.arena.env.consts.aux0At (st.arena.exprArg0 recHead)) + (1 : UInt32)).toNat =
      (hi16 (st.arena.env.consts.aux0At (st.arena.exprArg0 recHead))).toNat + 1 := by
    have := hi16_lt (st.arena.env.consts.aux0At (st.arena.exprArg0 recHead))
    rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hneedLe : (hi16 (st.arena.env.consts.aux0At (st.arena.exprArg0 recHead))).toNat + 1 ≤ recArgs.length := by
    have hnNat : nArgs.toNat = recArgs.length := by rw [hnArgs, u32_sub_toNat hargs.1, hargs.2.2.1]
    by_cases h0 : (hi16 (st.arena.env.consts.aux0At (st.arena.exprArg0 recHead))).toNat + 1 ≤ recArgs.length
    · exact h0
    · exfalso
      have : u32Lt nArgs (hi16 (st.arena.env.consts.aux0At (st.arena.exprArg0 recHead)) + (1 : UInt32)) = true :=
        (u32Lt_eq_true _ _).mpr (by rw [hneedNat, hnNat]; omega)
      rw [this] at hltA; exact Bool.noConfusion hltA
  obtain ⟨us', hEqU, husLen, _⟩ := hhead.const_inv hct
  have husEq : us = us' := by injection hEqU
  subst husEq
  have hlvEq : us.length = (cmetaNumLvls (st.arena.env.consts.meta0At (st.arena.exprArg0 recHead))).toNat := by
    rw [husLen]
    cases hb : Nat.beq (st.arena.exprConstLvlCount recHead)
        (cmetaNumLvls (st.arena.env.consts.meta0At (st.arena.exprArg0 recHead))).toNat with
    | true => exact Nat.eq_of_beq_eq_true hb
    | false => rw [hb] at hlvB; exact Bool.noConfusion hlvB
  have hlimR := declLimit_succ_le_of_visible hvisR
  let st0 := st.noteReadLim (st.arena.env.consts.declLimitAt (st.arena.exprArg0 recHead) + (1 : UInt32))
  have hnr : st0.arena = st.arena ∧ st0.wm = st.wm ∧ st0.lvlLeqC = st.lvlLeqC ∧
      st0.curEpoch = st.curEpoch ∧ st0.taskLimit = st.taskLimit ∧ st0.taskCaps = st.taskCaps ∧
      st.maxReadLim.toNat ≤ st0.maxReadLim.toNat ∧
      (st.arena.env.consts.declLimitAt (st.arena.exprArg0 recHead) + (1 : UInt32)).toNat ≤ st0.maxReadLim.toNat ∧
      WmFullStateInv envAt st0 := noteReadLim_spec hst hlimR.2
  obtain ⟨ha0, hwm0, _, hep0, htl0, htc0, hmr0, hRRead, hst0⟩ := hnr
  let majorIdx := hi16 (st.arena.env.consts.aux0At (st.arena.exprArg0 recHead))
  let majorRaw := st0.wm.argAt (st0.wm.argSp - (1 : UInt32) - majorIdx)
  have hmajD : ExprDenotes st0.arena majorRaw recArgs[majorIdx.toNat] := by
    dsimp only [majorRaw]
    rw [ha0, hwm0]
    have h0 := hargs.2.2.2 majorIdx.toNat (by dsimp only [majorIdx]; omega)
    have hmu : UInt32.ofNat majorIdx.toNat = majorIdx := u32_eq_of_toNat_eq (u32_ofNat_toNat (UInt32.toNat_lt majorIdx))
    rwa [hmu] at h0
  refine ite_elim (P := WmIotaPost envAt st (st.arena.exprArg0 recHead) us recArgs outerArgBase outerProjBase)
    (fun _ => ?_) (fun _ => ?_)
  · exact wmIotaAfterMajor_sound (fUnw := 1024) (fInst := 512)
      (st := st) (st1 := st0) (cs := st.arena.env.consts)
      (recHead := recHead) (majW := majorRaw) (recCid := st.arena.exprArg0 recHead)
      (majorIdx := majorIdx) (rulePrefix := lo16 (st.arena.env.consts.aux0At (st.arena.exprArg0 recHead)))
      (needArgs := majorIdx + 1)
      (numLvls := cmetaNumLvls (st.arena.env.consts.meta0At (st.arena.exprArg0 recHead)))
      (recTop := st0.wm.argSp - 1) (outerArgBase := outerArgBase) (outerProjBase := outerProjBase)
      rfl (by omega) (by rw [hwm0]) rfl rfl rfl rfl
      hst hst0 (ha0 ▸ ArenaExt.refl _) hep0 htl0 htc0 hmr0
      (congrArg WmArea.argSp hwm0) (congrArg WmArea.argCap hwm0) (congrArg WmArea.projCap hwm0)
      (congrArg WmArea.projSp hwm0)
      (fun idx _ => by rw [hwm0]) (fun idx _ => by rw [hwm0]; exact ⟨rfl, rfl, rfl⟩)
      hvisR hkindR hRRead
      (ha0 ▸ hhead) hlvEq (fun j hj => (ha0 ▸ hhead).const_lvl_denotes j hj)
      (by rw [ha0, hwm0]; exact hargs)
      hneedLe hmajD (fun _ h => h) (fun _ _ _ _ _ _ _ => KhmRedLE.refl _)
  · refine ite_elim (P := WmIotaPost envAt st (st.arena.exprArg0 recHead) us recArgs outerArgBase outerProjBase)
      (fun hhit => ?_) (fun _ => ?_)
    · have hgh := EpochMap32.getHit_sound hst0.rawWhnfCache majorRaw st0.taskLimit st0.taskCaps hhit
      obtain ⟨hreqLe, _, hcomp0, E0, MajW, hE0, hMajWD, hMajWOrd, hMajWRed⟩ := hgh
      have hEeq : E0 = recArgs[majorIdx.toNat] := hE0.det hmajD
      rw [hEeq] at hMajWOrd hMajWRed
      let st1 := st0.noteReadLim (st0.rawWhnfC.getHit majorRaw st0.curEpoch st0.taskLimit st0.taskCaps).reqLim
      have hnrH : st1.arena = st0.arena ∧ st1.wm = st0.wm ∧ st1.lvlLeqC = st0.lvlLeqC ∧
          st1.curEpoch = st0.curEpoch ∧ st1.taskLimit = st0.taskLimit ∧ st1.taskCaps = st0.taskCaps ∧
          st0.maxReadLim.toNat ≤ st1.maxReadLim.toNat ∧
          (st0.rawWhnfC.getHit majorRaw st0.curEpoch st0.taskLimit st0.taskCaps).reqLim.toNat ≤ st1.maxReadLim.toNat ∧
          WmFullStateInv envAt st1 := noteReadLim_spec hst0 hreqLe
      obtain ⟨ha1, hwm1, _, hep1, htl1, htc1, hmr1, hreqRead, hst1⟩ := hnrH
      exact wmIotaAfterMajor_sound (fUnw := 1024) (fInst := 512)
        (st := st) (st1 := st1) (cs := st.arena.env.consts)
        (recHead := recHead)
        (majW := (st0.rawWhnfC.getHit majorRaw st0.curEpoch st0.taskLimit st0.taskCaps).val)
        (recCid := st.arena.exprArg0 recHead)
        (majorIdx := majorIdx) (rulePrefix := lo16 (st.arena.env.consts.aux0At (st.arena.exprArg0 recHead)))
        (needArgs := majorIdx + 1)
        (numLvls := cmetaNumLvls (st.arena.env.consts.meta0At (st.arena.exprArg0 recHead)))
        (recTop := st0.wm.argSp - 1) (outerArgBase := outerArgBase) (outerProjBase := outerProjBase)
        rfl (by omega) (by rw [hwm0]) rfl rfl rfl rfl
        hst hst1 ((ha1.trans ha0) ▸ ArenaExt.refl _) (hep1.trans hep0) (htl1.trans htl0) (htc1.trans htc0)
        (Nat.le_trans hmr0 hmr1)
        (congrArg WmArea.argSp (hwm1.trans hwm0)) (congrArg WmArea.argCap (hwm1.trans hwm0))
        (congrArg WmArea.projCap (hwm1.trans hwm0)) (congrArg WmArea.projSp (hwm1.trans hwm0))
        (fun idx _ => by rw [hwm1, hwm0]) (fun idx _ => by rw [hwm1, hwm0]; exact ⟨rfl, rfl, rfl⟩)
        hvisR hkindR (Nat.le_trans hRRead hmr1)
        ((ha1.trans ha0) ▸ hhead) hlvEq (fun j hj => ((ha1.trans ha0) ▸ hhead).const_lvl_denotes j hj)
        (by rw [ha1, ha0, hwm1, hwm0]; exact hargs)
        hneedLe (ha1 ▸ hMajWD) hMajWOrd
        (fun lim caps d _ hlim hcomp hcsLim =>
          hMajWRed lim caps d (Nat.le_trans hreqRead hlim)
            (capsCompatible_trans hcomp0 (htc0 ▸ hcomp)) (ha0 ▸ hcsLim))
    · have hst0z : WmFullStateInv envAt { st0 with maxReadLim := (0 : UInt32) } :=
        ⟨hst0.arenaInv, hst0.wmWF, hst0.rawWhnfCache, hst0.deltaCache, hst0.instCache,
         hst0.lvlCache, hst0.envSim, hst0.capsSound, Nat.zero_le _⟩
      have hrun := ihRun true true { st0 with maxReadLim := (0 : UInt32) } majorRaw
        st0.wm.argSp st0.wm.projSp st0.wm.argSp recArgs[majorIdx.toNat] [] id hst0z hmajD
        (ArgStackDenotes.nil (Nat.le_refl _)) (ProjStackDenotes.nil (Nat.le_refl _) (Nat.le_refl _))
      rcases hrm : wmRunLoop fuel true true { st0 with maxReadLim := (0 : UInt32) }
          majorRaw st0.wm.argSp st0.wm.projSp with ⟨st1, rMaj⟩
      rw [hrm] at hrun
      obtain ⟨hext1, hst1, hep1, htl1, htc1, _, haC1, hpC1, haK1, hpK1, hsrM⟩ := hrun
      have hext01 : ArenaExt st.arena st1.arena := ha0 ▸ hext1
      have hmaxLe1 : (u32Max st0.maxReadLim st1.maxReadLim).toNat ≤ st1.taskLimit.toNat := by
        unfold u32Max; split
        · exact hst1.readLimLe
        · rw [htl1]; exact hst0.readLimLe
      have hwmR1WF : ((st1.wm.setArgSp st0.wm.argSp).setProjSp st0.wm.projSp).WellFormed :=
        WmArea.setProjSp_wf (WmArea.setArgSp_wf hst1.wmWF (by rw [haC1, hwm0]; exact hst.wmWF.1))
          (by change st0.wm.projSp.toNat ≤ st1.wm.projCap.toNat; rw [hpC1, hwm0]; exact hst.wmWF.2.2.2.2.1)
      have hst1Fall : WmFullStateInv envAt
          { st1 with wm := (st1.wm.setArgSp st0.wm.argSp).setProjSp st0.wm.projSp,
                     maxReadLim := u32Max st0.maxReadLim st1.maxReadLim } :=
        ⟨hst1.arenaInv, hwmR1WF, hst1.rawWhnfCache, hst1.deltaCache, hst1.instCache,
         hst1.lvlCache, hst1.envSim, hst1.capsSound, hmaxLe1⟩
      have hfallR : WmIotaPost envAt st (st.arena.exprArg0 recHead) us recArgs outerArgBase outerProjBase
          ({ st1 with wm := (st1.wm.setArgSp st0.wm.argSp).setProjSp st0.wm.projSp,
                      maxReadLim := u32Max st0.maxReadLim st1.maxReadLim }, .fallback) :=
        ⟨hext01, hst1Fall, hep1.trans hep0, htl1.trans htl0, htc1.trans htc0,
         Nat.le_trans hmr0 (u32Max_le_left _ _), haC1.trans (congrArg WmArea.argCap hwm0),
         hpC1.trans (congrArg WmArea.projCap hwm0),
         fun idx hidx => (haK1 idx (by rw [hwm0]; have := hargs.1; omega)).trans (by rw [hwm0]),
         fun idx hidx => by rw [hwm0] at hpK1; exact hpK1 idx hidx,
         by change st0.wm.projSp = _; rw [hwm0],
         by change st0.wm.argSp = _; rw [hwm0]⟩
      have hneedMajR : WmIotaPost envAt st (st.arena.exprArg0 recHead) us recArgs outerArgBase outerProjBase
          ({ st1 with wm := (st1.wm.setArgSp st0.wm.argSp).setProjSp st0.wm.projSp,
                      maxReadLim := u32Max st0.maxReadLim st1.maxReadLim },
           .needIotaMajorWhnf recHead majorRaw (st.arena.exprArg0 recHead)
             majorIdx (lo16 (st.arena.env.consts.aux0At (st.arena.exprArg0 recHead)))
             (majorIdx + (1 : UInt32))
             (cmetaNumLvls (st.arena.env.consts.meta0At (st.arena.exprArg0 recHead)))
             (st0.wm.argSp - (1 : UInt32)) outerArgBase outerProjBase) :=
        ⟨hext01, hst1Fall, hep1.trans hep0, htl1.trans htl0, htc1.trans htc0,
         Nat.le_trans hmr0 (u32Max_le_left _ _), haC1.trans (congrArg WmArea.argCap hwm0),
         hpC1.trans (congrArg WmArea.projCap hwm0),
         fun idx hidx => (haK1 idx (by rw [hwm0]; have := hargs.1; omega)).trans (by rw [hwm0]),
         fun idx hidx => by rw [hwm0] at hpK1; exact hpK1 idx hidx,
         by change st0.wm.projSp = _; rw [hwm0],
         rfl, rfl, rfl,
         by change st0.wm.argSp = _; rw [hwm0],
         fun idx hidx => (haK1 idx (by rw [hwm0]; exact hidx)).trans (by rw [hwm0]),
         rfl, rfl, rfl, rfl, rfl, hvisR, hkindR,
         Nat.le_trans hRRead (u32Max_le_left _ _),
         hhead.mono hext01, hlvEq, hneedLe, hmajD.mono hext1⟩
      cases rMaj with
      | fallback => exact hfallR
      | needBeta _ _ _ _ _ | needProjCert _ _ _ _ _ _ | needIotaCert _ _ _ _ _ _ _ _ _ _ _ _ _ _ | needIotaMajorWhnf _ _ _ _ _ _ _ _ _ _ =>
        exact hneedMajR
      | done majW =>
        obtain ⟨haSp1, hpSp1, MajW, hMajWD, hMajWOrd, hMajWRed⟩ := hsrM
        have hrwc1 : (st1.rawWhnfC.insert majorRaw majW st1.maxReadLim st1.taskCaps st1.curEpoch).Inv
            (WmWhnfCacheEntry envAt st1.arena) st1.curEpoch :=
          EpochMap32.insert_inv hst1.rawWhnfCache
            ⟨recArgs[majorIdx.toNat], MajW, hmajD.mono hext1, hMajWD, hMajWOrd,
             fun lim caps d hlim hcomp hcsLim =>
               hMajWRed lim caps d hlim (htc1 ▸ hcomp) (hext1.env_eq_get ▸ hcsLim)⟩
        let st1c : WmState := { st1 with
          rawWhnfC := st1.rawWhnfC.insert majorRaw majW st1.maxReadLim st1.taskCaps st1.curEpoch
          maxReadLim := u32Max st0.maxReadLim st1.maxReadLim }
        have hst1c : WmFullStateInv envAt st1c :=
          ⟨hst1.arenaInv, hst1.wmWF, hrwc1, hst1.deltaCache, hst1.instCache,
           hst1.lvlCache, hst1.envSim, hst1.capsSound, hmaxLe1⟩
        have hrecHeadD1 : ExprDenotes st1.arena recHead (.const (st.arena.env.keyOfCid (st.arena.exprArg0 recHead)) us) :=
          hhead.mono hext01
        exact wmIotaAfterMajor_sound (fUnw := 1024) (fInst := 512)
          (st := st) (st1 := st1c) (cs := st.arena.env.consts)
          (recHead := recHead) (majW := majW) (recCid := st.arena.exprArg0 recHead)
          (majorIdx := majorIdx) (rulePrefix := lo16 (st.arena.env.consts.aux0At (st.arena.exprArg0 recHead)))
          (needArgs := majorIdx + 1)
          (numLvls := cmetaNumLvls (st.arena.env.consts.meta0At (st.arena.exprArg0 recHead)))
          (recTop := st0.wm.argSp - 1) (outerArgBase := outerArgBase) (outerProjBase := outerProjBase)
          rfl (by omega) (by rw [hwm0]) rfl rfl rfl rfl
          hst hst1c hext01 (hep1.trans hep0) (htl1.trans htl0) (htc1.trans htc0)
          (Nat.le_trans hmr0 (u32Max_le_left _ _))
          (haSp1.trans (congrArg WmArea.argSp hwm0))
          (haC1.trans (congrArg WmArea.argCap hwm0)) (hpC1.trans (congrArg WmArea.projCap hwm0))
          (hpSp1.trans (congrArg WmArea.projSp hwm0))
          (fun idx hidx => (haK1 idx (by rw [hwm0]; exact hidx)).trans (by rw [hwm0]))
          (fun idx hidx => by rw [hwm0] at hpK1; exact hpK1 idx hidx)
          hvisR hkindR (Nat.le_trans hRRead (u32Max_le_left _ _))
          hrecHeadD1 hlvEq (fun j hj => hrecHeadD1.const_lvl_denotes j hj)
          ((hargs.mono hext01).agree (by rw [haSp1, hwm0]; exact Nat.le_refl _)
            (fun idx hidx => (haK1 idx (by rw [hwm0]; exact hidx)).trans (by rw [hwm0])))
          hneedLe hMajWD hMajWOrd
          (fun lim caps d _ hlim hcomp hcsLim =>
            hMajWRed lim caps d (Nat.le_trans (u32Max_le_right _ _) hlim) (htc0 ▸ hcomp) (ha0 ▸ hcsLim))

private theorem wmFinishStuck_step {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ihRun : ∀ (doDelta allowZeta : Bool) (st : WmState) (cur : ExprId) (argBase projBase rootArgBase : UInt32)
      (Cur : Expr .anon) (args : List (Expr .anon)) (ctx : Expr .anon → Expr .anon),
      WmFullStateInv envAt st → ExprDenotes st.arena cur Cur →
      ArgStackDenotes st.arena st.wm argBase st.wm.argSp args →
      ProjStackDenotes st.arena st.wm projBase rootArgBase st.wm.projSp argBase ctx →
      WmStepPost envAt st rootArgBase projBase (ctx (Expr.mkAppN Cur args))
        (wmRunLoop fuel doDelta allowZeta st cur argBase projBase))
    (ihFin : ∀ (allowZeta : Bool) (st : WmState) (cur : ExprId) (argBase projBase rootArgBase : UInt32)
      (Cur : Expr .anon) (args : List (Expr .anon)) (ctx : Expr .anon → Expr .anon),
      WmFullStateInv envAt st → ExprDenotes st.arena cur Cur →
      ArgStackDenotes st.arena st.wm argBase st.wm.argSp args →
      ProjStackDenotes st.arena st.wm projBase rootArgBase st.wm.projSp argBase ctx →
      WmStepPost envAt st rootArgBase projBase (ctx (Expr.mkAppN Cur args))
        (wmFinishStuck fuel allowZeta st cur argBase projBase))
    {allowZeta : Bool} {st : WmState} {cur : ExprId} {argBase projBase rootArgBase : UInt32}
    {Cur : Expr .anon} {args : List (Expr .anon)} {ctx : Expr .anon → Expr .anon}
    (hst : WmFullStateInv envAt st) (hcur : ExprDenotes st.arena cur Cur)
    (hargs : ArgStackDenotes st.arena st.wm argBase st.wm.argSp args)
    (hproj : ProjStackDenotes st.arena st.wm projBase rootArgBase st.wm.projSp argBase ctx) :
    WmStepPost envAt st rootArgBase projBase (ctx (Expr.mkAppN Cur args))
      (wmFinishStuck (fuel + 1) allowZeta st cur argBase projBase) := by
  have ⟨hpLo, hpHi, hrLo, _⟩ := hproj.bounds
  rw [wmFinishStuck_succ]
  have hreb := rebuildArgsLoop_spec argBase st.curEpoch 1024 st.arena st.wm cur
    hst.arenaInv hst.wmWF hcur hargs
  rcases hrr : rebuildArgsLoop argBase st.curEpoch 1024 st.arena st.wm cur with ⟨a1, wm1, rebuilt⟩
  rw [hrr] at hreb; dsimp only at hreb
  obtain ⟨hext1, hi1, hwm1, haS1, haSp1, haC1, _, _, _, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, _, _, _, hrebOk⟩ := hreb
  have haK1 : ∀ idx : UInt32, idx.toNat < rootArgBase.toNat → wm1.argAt idx = st.wm.argAt idx := by
    intro idx _; unfold WmArea.argAt; rw [haS1]
  have hpK1 : ∀ idx : Nat, idx < projBase.toNat →
      wm1.projStruct.getD idx 0 = st.wm.projStruct.getD idx 0 ∧
      wm1.projField.getD idx 0 = st.wm.projField.getD idx 0 ∧
      wm1.projArgMark.getD idx 0 = st.wm.projArgMark.getD idx 0 := by
    intro idx _; rw [hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩
  refine ite_elim (fun _ => ?_) (fun hnsReb => ?_)
  · have hwmRWF : ((wm1.setArgSp argBase).setProjSp projBase).WellFormed :=
      WmArea.setProjSp_wf (WmArea.setArgSp_wf hwm1 (by rw [← haSp1]; exact hwm1.1))
        (by change projBase.toNat ≤ wm1.projCap.toNat; rw [hpC1]; exact Nat.le_trans hpLo (Nat.le_trans hpHi hst.wmWF.2.2.2.2.1))
    exact ⟨hext1, hst.withArenaWm hext1 hi1 hwmRWF, rfl, rfl, rfl, Nat.le_refl _,
           haC1, hpC1, haK1, hpK1, trivial⟩
  · have hRebD := hrebOk hnsReb
    refine ite_elim (fun hltP => ?_) (fun hgeP => ?_)
    · have hltNat : projBase.toNat < st.wm.projSp.toNat := by
        rw [← hpSp1]; exact (u32Lt_eq_true _ _).mp hltP
      have hpop := hproj.pop_top hltNat
      dsimp only at hpop
      obtain ⟨outerArgs, outerCtx, hpLo', hpHi', hrLo', hoABle, hOuterArgs, hOuterProj, hctxEq⟩ := hpop
      let topP := wm1.projSp - (1 : UInt32)
      have htopPEq : topP = st.wm.projSp - (1 : UInt32) := by dsimp only [topP]; rw [hpSp1]
      have hwmPopWF : (wm1.setProjSp topP).WellFormed :=
        WmArea.setProjSp_wf hwm1 (by rw [htopPEq, hpC1]; exact Nat.le_trans (Nat.le_of_lt hpHi') hst.wmWF.2.2.2.2.1)
      let stPre : WmState := { st with arena := a1, wm := wm1.setProjSp topP }
      have hstPre : WmFullStateInv envAt stPre := hst.withArenaWm hext1 hi1 hwmPopWF
      let pStruct := (wm1.projStruct.getD topP.toNat (0 : UInt32)) ||| (0 : UInt32)
      let pFieldRaw := (wm1.projField.getD topP.toNat (0 : UInt32)) ||| (0 : UInt32)
      let pField := pFieldRaw &&& (0x7FFFFFFF : UInt32)
      let outerArgBase := (wm1.projArgMark.getD topP.toNat (0 : UInt32)) ||| (0 : UInt32)
      have hpSEq : pStruct = (st.wm.projStruct.getD (st.wm.projSp - (1 : UInt32)).toNat 0) ||| 0 := by
        dsimp only [pStruct]; rw [hpSt1, htopPEq]
      have hpFEq : pField = ((st.wm.projField.getD (st.wm.projSp - (1 : UInt32)).toNat 0) ||| 0) &&& (0x7FFFFFFF : UInt32) := by
        dsimp only [pField, pFieldRaw]; rw [hpFd1, htopPEq]
      have hoABEq : outerArgBase = (st.wm.projArgMark.getD (st.wm.projSp - (1 : UInt32)).toNat 0) ||| 0 := by
        dsimp only [outerArgBase]; rw [hpMk1, htopPEq]
      have hprojCall := wmProj_sound (structCid := pStruct) (fieldIdx := pField)
        (outerArgBase := outerArgBase) (outerProjBase := projBase) hstPre hRebD
      rcases hrp : wmProj stPre pStruct pField rebuilt outerArgBase projBase with ⟨stP, pRes⟩
      rw [hrp] at hprojCall
      obtain ⟨hextP, hstP, hepP, htlP, htcP, hmrP, haLeP, haCP, haKP, hpStP, hpFdP, hpMkP, hpSpP, hpCP, hsrP⟩ := hprojCall
      have hext0P : ArenaExt st.arena stP.arena := hext1.trans hextP
      have haKP0 : ∀ idx : UInt32, idx.toNat < argBase.toNat → stP.wm.argAt idx = st.wm.argAt idx := by
        intro idx hidx
        have h1 := haKP idx (by change idx.toNat < wm1.argSp.toNat; rw [haSp1]; exact hidx)
        exact h1.trans (by unfold WmArea.argAt; dsimp only [stPre, WmArea.setProjSp]; rw [haS1])
      have hpKP0 : ∀ idx : Nat, idx < (st.wm.projSp - (1 : UInt32)).toNat →
          stP.wm.projStruct.getD idx 0 = st.wm.projStruct.getD idx 0 ∧
          stP.wm.projField.getD idx 0 = st.wm.projField.getD idx 0 ∧
          stP.wm.projArgMark.getD idx 0 = st.wm.projArgMark.getD idx 0 := by
        intro idx _; rw [hpStP, hpFdP, hpMkP]; dsimp only [stPre, WmArea.setProjSp]
        rw [hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩
      have hOuterArgsP : ArgStackDenotes stP.arena stP.wm outerArgBase argBase outerArgs := by
        rw [hoABEq]
        exact (hOuterArgs.mono hext0P).agree (by rw [← haSp1]; exact haLeP) haKP0
      have hOuterProjP : ProjStackDenotes stP.arena stP.wm projBase rootArgBase stP.wm.projSp outerArgBase outerCtx := by
        have h0 := (hOuterProj.mono hext0P).agree (by rw [hpSpP]; change (st.wm.projSp - (1 : UInt32)).toNat ≤ topP.toNat; rw [htopPEq]; exact Nat.le_refl _)
          (Nat.le_trans hoABle (by rw [← haSp1]; exact haLeP))
          (fun idx hidx => haKP0 idx (by omega)) hpKP0
        rw [hpSpP, hoABEq]; change ProjStackDenotes stP.arena stP.wm projBase rootArgBase topP _ outerCtx
        rwa [htopPEq]
      have hctxReb : ctx (Expr.mkAppN Cur args) =
          outerCtx (Expr.mkAppN (.proj (st.arena.env.keyOfCid pStruct) pField.toNat (Expr.mkAppN Cur args)) outerArgs) := by
        rw [hpSEq, hpFEq]; exact hctxEq (Expr.mkAppN Cur args)
      cases pRes with
      | needBeta _ _ _ _ _ | needIotaCert _ _ _ _ _ _ _ _ _ _ _ _ _ _ | needIotaMajorWhnf _ _ _ _ _ _ _ _ _ _ => exact False.elim hsrP
      | fallback =>
        exact ⟨hext0P, hstP, hepP, htlP, htcP, hmrP,
               haCP.trans haC1, hpCP.trans hpC1,
               fun idx hidx => haKP0 idx (by omega),
               fun idx hidx => hpKP0 idx (by omega), trivial⟩
      | needProjCert ctorTy cBase cCount fVal oAB oPB =>
        obtain ⟨hcB, hoAB, hoPB, hspC, CtorTy, FVal, cArgs, hCtorD, hFValD, hcArgsD, hfvP, hprojRule⟩ := hsrP
        have hcBEq : cBase = argBase := hcB.trans haSp1
        refine ⟨hext0P, hstP, hepP, htlP, htcP, hmrP,
                haCP.trans haC1, hpCP.trans hpC1,
                fun idx hidx => haKP0 idx (by omega),
                fun idx hidx => hpKP0 idx (by omega),
                hoPB, by rw [hoAB, hoABEq]; exact hrLo', by rw [hoAB, hoABEq, hcBEq]; exact hoABle,
                by rw [hcB]; exact hspC,
                by rw [hpSpP]; change projBase.toNat ≤ topP.toNat; rw [htopPEq]; exact hpLo',
                CtorTy, FVal, cArgs, outerArgs, outerCtx, hCtorD, hFValD, hcArgsD,
                by rw [hoAB, hcBEq]; exact hOuterArgsP,
                by rw [hoAB]; exact hOuterProjP,
                fun S hTO => ?_,
                fun lim caps d hlim _ _ hCert => ?_⟩
        · rw [hctxReb] at hTO
          have ⟨hIn, hWrap⟩ := hOuterProjP.fVarsOrdered_iff_raw _ hTO
          rw [fVarsOrdered_mkAppN_iff_mr] at hIn
          have ⟨hCtorO, hcArgsO, hFValO⟩ := hfvP S hIn.1
          exact ⟨hCtorO, hcArgsO, hWrap _ ((fVarsOrdered_mkAppN_iff_mr _ _).mpr ⟨hFValO, hIn.2⟩)⟩
        · rw [hctxReb, ← hext1.env_eq_get]
          exact hOuterProjP.congr_redLE ((hprojRule lim d hlim hCert).mkAppN_fn outerArgs)
      | done fVal =>
        obtain ⟨haSpP, hokF⟩ := hsrP
        have haSpPEq : stP.wm.argSp = argBase := haSpP.trans haSp1
        refine ite_elim (fun hne0 => ?_) (fun heq0 => ?_)
        · obtain ⟨FVal, hFValD, hFValOrd, hFValRed⟩ := hokF ((bneU32_eq_true _ _).mp hne0)
          have hcall := ihRun ((pFieldRaw &&& (0x80000000 : UInt32)) != (0 : UInt32)) allowZeta
            stP fVal outerArgBase projBase rootArgBase FVal outerArgs outerCtx hstP hFValD
            (by rw [haSpPEq]; exact hOuterArgsP) hOuterProjP
          exact WmStepPost.prepend_step hst hext0P hepP htlP htcP hmrP
            (haCP.trans haC1) (hpCP.trans hpC1)
            (fun idx hidx => haKP0 idx (by omega))
            (fun idx hidx => hpKP0 idx (by omega))
            (fun S hTO => by
              rw [hctxReb] at hTO
              have ⟨hIn, hWrap⟩ := hOuterProjP.fVarsOrdered_iff_raw _ hTO
              rw [fVarsOrdered_mkAppN_iff_mr] at hIn
              exact hWrap _ ((fVarsOrdered_mkAppN_iff_mr _ _).mpr ⟨hFValOrd S hIn.1, hIn.2⟩))
            (fun lim caps d hlim _ _ => by
              rw [hctxReb, ← hext1.env_eq_get]
              exact hOuterProjP.congr_redLE ((hFValRed lim d hlim).mkAppN_fn outerArgs))
            hcall
        · have hmp := mkProj_spec stP.arena pStruct pField rebuilt stP.curEpoch hstP.arenaInv (hRebD.mono hextP)
          rcases hrm : stP.arena.mkProj pStruct pField rebuilt stP.curEpoch with ⟨a2, stuckProj⟩
          rw [hrm] at hmp; dsimp only at hmp
          obtain ⟨hext2, hi2, hokMP⟩ := hmp
          have hext02 : ArenaExt st.arena a2 := hext0P.trans hext2
          refine ite_elim (fun _ => ?_) (fun hnsMP => ?_)
          · have hwmR2WF : ((stP.wm.setArgSp outerArgBase).setProjSp projBase).WellFormed :=
              WmArea.setProjSp_wf (WmArea.setArgSp_wf hstP.wmWF
                (by rw [hoABEq]; exact Nat.le_trans hoABle (by rw [← haSpPEq]; exact hstP.wmWF.1)))
                (by change projBase.toNat ≤ stP.wm.projCap.toNat; rw [hpCP]; change projBase.toNat ≤ wm1.projCap.toNat; rw [hpC1]; exact Nat.le_trans hpLo (Nat.le_trans hpHi hst.wmWF.2.2.2.2.1))
            exact ⟨hext02, hstP.withArenaWm hext2 hi2 hwmR2WF, hepP, htlP, htcP, hmrP,
                   haCP.trans haC1, hpCP.trans hpC1,
                   fun idx hidx => haKP0 idx (by omega),
                   fun idx hidx => hpKP0 idx (by omega), trivial⟩
          · have hStuckD : ExprDenotes a2 stuckProj (.proj (st.arena.env.keyOfCid pStruct) pField.toNat (Expr.mkAppN Cur args)) := by
              rw [← hext0P.env_eq_get]; exact hokMP hnsMP
            have hcall := ihFin allowZeta { stP with arena := a2 } stuckProj outerArgBase projBase rootArgBase
              (.proj (st.arena.env.keyOfCid pStruct) pField.toNat (Expr.mkAppN Cur args)) outerArgs outerCtx
              (hstP.withArena hext2 hi2) hStuckD
              (by rw [haSpPEq]; exact hOuterArgsP.mono hext2) (hOuterProjP.mono hext2)
            rw [hctxReb]
            exact WmStepPost.prepend_step (st1 := { stP with arena := a2 }) hst hext02 hepP htlP htcP hmrP
              (haCP.trans haC1) (hpCP.trans hpC1)
              (fun idx hidx => haKP0 idx (by omega))
              (fun idx hidx => hpKP0 idx (by omega))
              (fun _ h => h)
              (fun _ _ _ _ _ _ => KhmRedLE.refl _) hcall
    · have hpEq : st.wm.projSp = projBase := by
        apply u32_eq_of_toNat_eq
        by_cases h0 : projBase.toNat < st.wm.projSp.toNat
        · exfalso; rw [← hpSp1] at h0; rw [(u32Lt_eq_true _ _).mpr h0] at hgeP; exact Bool.noConfusion hgeP
        · omega
      generalize hpsp : st.wm.projSp = psp at hproj hpEq
      cases hproj with
      | nil _ _ =>
        exact ⟨hext1, hst.withArenaWm hext1 hi1 hwm1, rfl, rfl, rfl, Nat.le_refl _,
               haC1, hpC1, haK1, hpK1, haSp1, hpSp1.trans (hpsp.trans hpEq),
               Expr.mkAppN Cur args, hRebD, fun _ h => h, fun _ _ _ _ _ _ => KhmRedLE.refl _⟩
      | @cons topP0 _ _ _ _ h1 h2 _ _ _ _ _ _ =>
        exfalso
        have hlt32 := UInt32.toNat_lt st.wm.projSp
        have hadd : (topP0 + (1 : UInt32)).toNat = topP0.toNat + 1 := by
          rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
        have := congrArg UInt32.toNat hpEq
        omega

private theorem wmRunLoop_step {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : WmMutualIH envAt fuel)
    {doDelta allowZeta : Bool} {st : WmState} {cur : ExprId} {argBase projBase rootArgBase : UInt32}
    {Cur : Expr .anon} {args : List (Expr .anon)} {ctx : Expr .anon → Expr .anon}
    (hst : WmFullStateInv envAt st) (hcur : ExprDenotes st.arena cur Cur)
    (hargs : ArgStackDenotes st.arena st.wm argBase st.wm.argSp args)
    (hproj : ProjStackDenotes st.arena st.wm projBase rootArgBase st.wm.projSp argBase ctx) :
    WmStepPost envAt st rootArgBase projBase (ctx (Expr.mkAppN Cur args))
      (wmRunLoop (fuel + 1) doDelta allowZeta st cur argBase projBase) := by
  obtain ⟨ihNat, ihIota, ihFin, ihRun⟩ := ih
  have ⟨hpLo, hpHi, hrLo, hrHi⟩ := hproj.bounds
  have hwmResetSelf : ((st.wm.setArgSp argBase).setProjSp projBase).WellFormed :=
    WmArea.setProjSp_wf (WmArea.setArgSp_wf hst.wmWF (Nat.le_trans hargs.1 hst.wmWF.1))
      (by change projBase.toNat ≤ st.wm.projCap.toNat; exact Nat.le_trans hpLo (Nat.le_trans hpHi hst.wmWF.2.2.2.2.1))
  have hfallSelf : WmStepPost envAt st rootArgBase projBase (ctx (Expr.mkAppN Cur args))
      ({ st with wm := (st.wm.setArgSp argBase).setProjSp projBase }, .fallback) :=
    ⟨ArenaExt.refl _, hst.withWm hwmResetSelf, rfl, rfl, rfl, Nat.le_refl _,
     rfl, rfl, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, trivial⟩
  rw [wmRunLoop_succ]
  refine ite_not_elim (fun _ => hfallSelf) (fun _ => ?_)
  -- 1. `etagApp`
  refine ite_elim (fun htApp => ?_) (fun _ => ?_)
  · have htEq := (beqU32_eq_true _ _).mp htApp
    cases hcur with
    | @app _ f x F X _ _ ha0 ha1 hf hx =>
      rw [ha0, ha1]
      have hp := WmArea.pushArg_spec hst.wmWF x
      rcases hrp : st.wm.pushArg x with ⟨wm1, ok⟩
      rw [hrp] at hp; dsimp only at hp
      obtain ⟨hwm1, haC1, _, _, _, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, _, _, _, hfail1, hok1⟩ := hp
      refine ite_not_elim (fun hokF => ?_) (fun hokT => ?_)
      · rw [hfail1 hokF]; exact hfallSelf
      · obtain ⟨haSp1, htop1, hkeep1⟩ := hok1 hokT
        have hargs1 : ArgStackDenotes st.arena wm1 argBase wm1.argSp (X :: args) := by
          refine ⟨by have := hargs.1; omega, Nat.le_refl _,
                  by simp [hargs.2.2.1]; have := hargs.1; omega, fun k hk => ?_⟩
          cases k with
          | zero =>
            have hidx : wm1.argSp - (1 : UInt32) - UInt32.ofNat 0 = st.wm.argSp := by
              apply u32_eq_of_toNat_eq
              have h1n : (1 : UInt32).toNat = 1 := rfl
              have h0n : (UInt32.ofNat 0).toNat = 0 := rfl
              rw [u32_sub_toNat (by rw [h0n]; exact Nat.zero_le _),
                  u32_sub_toNat (by rw [h1n]; omega), h1n, h0n]; omega
            rw [hidx, htop1]; exact hx
          | succ k' =>
            have hk' : k' < args.length := by simp at hk; omega
            have h1n : (1 : UInt32).toNat = 1 := rfl
            have hidx : wm1.argSp - (1 : UInt32) - UInt32.ofNat (k' + 1) =
                st.wm.argSp - (1 : UInt32) - UInt32.ofNat k' := by
              apply u32_eq_of_toNat_eq
              have hlt32 := UInt32.toNat_lt wm1.argSp
              have hlen := hargs.2.2.1; have hlo := hargs.1
              have hs1 : (wm1.argSp - (1 : UInt32)).toNat = st.wm.argSp.toNat := by
                rw [u32_sub_toNat (by rw [h1n]; omega), h1n]; omega
              have hs2 : (st.wm.argSp - (1 : UInt32)).toNat = st.wm.argSp.toNat - 1 :=
                u32_sub_toNat (by rw [h1n]; omega)
              rw [u32_sub_toNat (by rw [hs1, u32_ofNat_toNat (by omega)]; omega),
                  hs1, u32_ofNat_toNat (by omega),
                  u32_sub_toNat (by rw [hs2, u32_ofNat_toNat (by omega)]; omega),
                  hs2, u32_ofNat_toNat (by omega)]
              omega
            have hltSp : (st.wm.argSp - (1 : UInt32) - UInt32.ofNat k').toNat < st.wm.argSp.toNat := by
              have hlt32 := UInt32.toNat_lt st.wm.argSp
              have hlen := hargs.2.2.1; have hlo := hargs.1
              have hs2 : (st.wm.argSp - (1 : UInt32)).toNat = st.wm.argSp.toNat - 1 :=
                u32_sub_toNat (by rw [h1n]; omega)
              rw [u32_sub_toNat (by rw [hs2, u32_ofNat_toNat (by omega)]; omega),
                  hs2, u32_ofNat_toNat (by omega)]
              omega
            rw [hidx, hkeep1 _ hltSp]; exact hargs.2.2.2 k' hk'
        have hproj1 : ProjStackDenotes st.arena wm1 projBase rootArgBase wm1.projSp argBase ctx := by
          have h0 := hproj.agree (by rw [hpSp1]; exact Nat.le_refl _)
            (by have := hargs.1; omega)
            (fun idx hidx => hkeep1 idx (by have := hargs.1; omega))
            (fun idx _ => by rw [hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩)
          rwa [← hpSp1] at h0
        have hcall := ihRun doDelta allowZeta { st with wm := wm1 } f argBase projBase rootArgBase
          F (X :: args) ctx (hst.withWm hwm1) hf hargs1 hproj1
        exact WmStepPost.prepend_step (st1 := { st with wm := wm1 }) hst (ArenaExt.refl _) rfl rfl rfl (Nat.le_refl _)
          haC1 hpC1 (fun idx hidx => hkeep1 idx (by omega))
          (fun idx _ => by rw [hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩)
          (fun _ h => h)
          (fun _ _ _ _ _ _ => KhmRedLE.refl _) hcall
    | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
    | const _ ht _ _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
    | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
    | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ =>
      rw [htEq] at ht; exact absurd ht (by decide)
  -- 2. `etagProj`
  refine ite_elim (fun htProj => ?_) (fun _ => ?_)
  · have htEq := (beqU32_eq_true _ _).mp htProj
    cases hcur with
    | @proj _ scid ex fidx sub Sub _ _ ha0 ha1 _ hx0 hx1 hsub =>
      rw [ha0, ha1, hx0, hx1]
      refine ite_not_elim (fun _ => hfallSelf) (fun hfLt => ?_)
      have hfLtNat : fidx.toNat < 2 ^ 31 := (u32Lt_eq_true _ _).mp hfLt
      let fieldEncoded := fidx ||| (if doDelta then (0x80000000 : UInt32) else (0 : UInt32))
      have hp := WmArea.pushProj_spec hst.wmWF scid fieldEncoded argBase
      rcases hrp : st.wm.pushProj scid fieldEncoded argBase with ⟨wm1, ok⟩
      rw [hrp] at hp; dsimp only at hp
      obtain ⟨hwm1, haS1, haSp1, haC1, _, _, _, hpC1, _, _, _, hfail1, hok1⟩ := hp
      refine ite_not_elim (fun hokF => ?_) (fun hokT => ?_)
      · rw [hfail1 hokF]; exact hfallSelf
      · obtain ⟨hpSp1, htopS, htopF, htopM, hkeepP⟩ := hok1 hokT
        have htopPEq : wm1.projSp = st.wm.projSp + (1 : UInt32) := by
          apply u32_eq_of_toNat_eq
          have hlt32 := UInt32.toNat_lt wm1.projSp
          rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]; exact hpSp1
        have hproj0 : ProjStackDenotes st.arena wm1 projBase rootArgBase st.wm.projSp argBase ctx :=
          hproj.agree (by omega) (by rw [haSp1]; exact hargs.1)
            (fun idx _ => by unfold WmArea.argAt; rw [haS1]) hkeepP
        have hargs1 : ArgStackDenotes st.arena wm1 argBase wm1.argSp args := by
          have h0 := hargs.agree (by rw [haSp1]; exact Nat.le_refl _) (fun idx _ => by unfold WmArea.argAt; rw [haS1])
          rwa [← haSp1] at h0
        have hproj1 := ProjStackDenotes.cons hpLo (by omega) hrLo (by rw [haSp1]; exact hargs.1)
          (Nat.le_refl _) hargs1 htopM hproj0
        have hfieldDecode : (((wm1.projField.getD st.wm.projSp.toNat 0) ||| 0) &&& (0x7FFFFFFF : UInt32)) = fidx := by
          rw [htopF]; exact u32_or_msb_and_low31 fidx doDelta hfLtNat
        have hproj1' : ProjStackDenotes st.arena wm1 projBase rootArgBase wm1.projSp wm1.argSp
            (fun inner => ctx (Expr.mkAppN (.proj (st.arena.env.keyOfCid scid) fidx.toNat inner) args)) := by
          rw [htopPEq]
          simpa only [htopS, hfieldDecode] using hproj1
        have hcall := ihRun doDelta allowZeta { st with wm := wm1 } sub wm1.argSp projBase rootArgBase
          Sub [] _ (hst.withWm hwm1) hsub (ArgStackDenotes.nil (Nat.le_refl _)) hproj1'
        exact WmStepPost.prepend_step (st1 := { st with wm := wm1 }) hst (ArenaExt.refl _) rfl rfl rfl (Nat.le_refl _)
          haC1 hpC1 (fun idx _ => by unfold WmArea.argAt; rw [haS1])
          (fun idx hidx => hkeepP idx (by omega))
          (fun _ h => h)
          (fun _ _ _ _ _ _ => KhmRedLE.refl _) hcall
    | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
    | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
    | natImm _ ht _ _ | natBig _ ht _ _ | strLit _ ht _ _ _ | letE _ ht _ _ _ _ _ _ _ _ =>
      rw [htEq] at ht; exact absurd ht (by decide)
  -- 3. `etagLetE`
  refine ite_elim (fun htLet => ?_) (fun _ => ?_)
  · have htEq := (beqU32_eq_true _ _).mp htLet
    cases hcur with
    | @letE _ ty ex val body Ty V B _ ht _ _ _ _ _ _ _ _ =>
      have hletOrig : ExprDenotes st.arena cur (.letE Ty V B { nonDep := false }) :=
        .letE ‹_› ht ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
      have hz := wmZeta_sound (allowZeta := allowZeta) (instFuel := 1024) hst hletOrig (by decide)
      rcases hrz : wmZeta st cur allowZeta 1024 with ⟨st1, rZ⟩
      rw [hrz] at hz; dsimp only
      obtain ⟨hext1, hst1, hep1, htl1, htc1, hmr1, haS1, haSp1, haC1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, hsrZ⟩ := hz
      have hwmR1WF : ((st1.wm.setArgSp argBase).setProjSp projBase).WellFormed :=
        WmArea.setProjSp_wf (WmArea.setArgSp_wf hst1.wmWF (by rw [haC1]; exact Nat.le_trans hargs.1 hst.wmWF.1))
          (by change projBase.toNat ≤ st1.wm.projCap.toNat; rw [hpC1]; exact Nat.le_trans hpLo (Nat.le_trans hpHi hst.wmWF.2.2.2.2.1))
      have hfallZ : WmStepPost envAt st rootArgBase projBase (ctx (Expr.mkAppN (.letE Ty V B { nonDep := false }) args))
          ({ st1 with wm := (st1.wm.setArgSp argBase).setProjSp projBase }, .fallback) :=
        ⟨hext1, hst1.withWm hwmR1WF, hep1, htl1, htc1, hmr1 ▸ Nat.le_refl _,
         haC1, hpC1, fun idx _ => by dsimp only [WmArea.argAt, WmArea.setArgSp, WmArea.setProjSp]; rw [haS1],
         fun idx _ => by dsimp only [WmArea.setArgSp, WmArea.setProjSp]; rw [hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩, trivial⟩
      cases rZ with
      | needBeta _ _ _ _ _ | needProjCert _ _ _ _ _ _ | needIotaCert _ _ _ _ _ _ _ _ _ _ _ _ _ _ | needIotaMajorWhnf _ _ _ _ _ _ _ _ _ _ | fallback =>
        exact hfallZ
      | done red =>
        obtain ⟨hredD, hredR⟩ := hsrZ
        have hargs1 : ArgStackDenotes st1.arena st1.wm argBase st1.wm.argSp args := by
          have h0 := (hargs.mono hext1).agree (by rw [haSp1]; exact Nat.le_refl _) (fun idx _ => by unfold WmArea.argAt; rw [haS1])
          rwa [← haSp1] at h0
        have hproj1 : ProjStackDenotes st1.arena st1.wm projBase rootArgBase st1.wm.projSp argBase ctx := by
          have h0 := (hproj.mono hext1).agree (by rw [hpSp1]; exact Nat.le_refl _)
            (by rw [haSp1]; exact hargs.1) (fun idx _ => by unfold WmArea.argAt; rw [haS1])
            (fun idx _ => by rw [hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩)
          rwa [← hpSp1] at h0
        have hcall := ihRun doDelta allowZeta st1 red argBase projBase rootArgBase
          (B.instantiate1 V 0) args ctx hst1 hredD hargs1 hproj1
        exact WmStepPost.prepend_step hst hext1 hep1 htl1 htc1 (hmr1 ▸ Nat.le_refl _)
          haC1 hpC1 (fun idx _ => by unfold WmArea.argAt; rw [haS1])
          (fun idx _ => by rw [hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩)
          (fun S hTO => by
            have ⟨hIn, hWrap⟩ := hproj.fVarsOrdered_iff_raw _ hTO
            rw [fVarsOrdered_mkAppN_iff_mr] at hIn
            exact hWrap _ ((fVarsOrdered_mkAppN_iff_mr _ _).mpr ⟨fVarsOrdered_instantiate1 hIn.1.2.1 0 hIn.1.2.2, hIn.2⟩))
          (fun lim _ d _ _ _ => hproj.congr_redLE ((hredR lim d).mkAppN_fn args)) hcall
    | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
    | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
    | natImm _ ht _ _ | natBig _ ht _ _ | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ =>
      rw [htEq] at ht; exact absurd ht (by decide)
  -- 4. `etagLam && u32Lt argBase st.wm.argSp`
  refine ite_elim (fun hlamCond => ?_) (fun _ => ?_)
  · have ⟨htLam, hltArg⟩ := (Bool.and_eq_true _ _).mp hlamCond
    have htEq := (beqU32_eq_true _ _).mp htLam
    have hltNat : argBase.toNat < st.wm.argSp.toNat := (u32Lt_eq_true _ _).mp hltArg
    cases hcur with
    | @lam _ dom body Dom Body _ ht _ _ _ _ =>
      have hlamOrig : ExprDenotes st.arena cur (.lam Dom Body { pw := decodePwCode8 (st.arena.exprPwCode cur) }) :=
        .lam ‹_› ht ‹_› ‹_› ‹_› ‹_›
      have hb := wmBetaSpine_sound (argBase := argBase) (projBase := projBase) (instFuel := 1024)
        hst hlamOrig hargs hltNat (by decide)
      rcases hrb : wmBetaSpine st cur argBase projBase 1024 with ⟨st1, rB⟩
      rw [hrb] at hb; dsimp only
      obtain ⟨hext1, hst1, hep1, htl1, htc1, hmr1, haS1, haC1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, hsrB⟩ := hb
      have hwmR1WF : ((st1.wm.setArgSp argBase).setProjSp projBase).WellFormed :=
        WmArea.setProjSp_wf (WmArea.setArgSp_wf hst1.wmWF (by rw [haC1]; exact Nat.le_trans hargs.1 hst.wmWF.1))
          (by change projBase.toNat ≤ st1.wm.projCap.toNat; rw [hpC1]; exact Nat.le_trans hpLo (Nat.le_trans hpHi hst.wmWF.2.2.2.2.1))
      have hfallB : WmStepPost envAt st rootArgBase projBase
          (ctx (Expr.mkAppN (.lam Dom Body { pw := decodePwCode8 (st.arena.exprPwCode cur) }) args))
          ({ st1 with wm := (st1.wm.setArgSp argBase).setProjSp projBase }, .fallback) :=
        ⟨hext1, hst1.withWm hwmR1WF, hep1, htl1, htc1, hmr1 ▸ Nat.le_refl _,
         haC1, hpC1,
         fun idx _ => by dsimp only [WmArea.argAt, WmArea.setArgSp, WmArea.setProjSp]; rw [haS1],
         fun idx _ => by dsimp only [WmArea.setArgSp, WmArea.setProjSp]; rw [hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩, trivial⟩
      cases rB with
      | needProjCert _ _ _ _ _ _ | needIotaCert _ _ _ _ _ _ _ _ _ _ _ _ _ _ | needIotaMajorWhnf _ _ _ _ _ _ _ _ _ _ | fallback => exact hfallB
      | done red =>
        obtain ⟨RedE, remArgs, hredD, hremArgs, hfvB, hredR⟩ := hsrB
        have hproj1 : ProjStackDenotes st1.arena st1.wm projBase rootArgBase st1.wm.projSp argBase ctx := by
          have h0 := (hproj.mono hext1).agree (by rw [hpSp1]; exact Nat.le_refl _)
            hremArgs.1 (fun idx _ => by unfold WmArea.argAt; rw [haS1])
            (fun idx _ => by rw [hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩)
          rwa [← hpSp1] at h0
        have hcall := ihRun doDelta allowZeta st1 red argBase projBase rootArgBase
          RedE remArgs ctx hst1 hredD hremArgs hproj1
        exact WmStepPost.prepend_step hst hext1 hep1 htl1 htc1 (hmr1 ▸ Nat.le_refl _)
          haC1 hpC1
          (fun idx _ => by unfold WmArea.argAt; rw [haS1])
          (fun idx _ => by rw [hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩)
          (fun S hTO => by
            have ⟨hIn, hWrap⟩ := hproj.fVarsOrdered_iff_raw _ hTO
            exact hWrap _ (hfvB S hIn))
          (fun lim _ d _ _ _ => hproj.congr_redLE (hredR lim d)) hcall
      | needBeta ty body a ab pb =>
        obtain ⟨Arg, remArgs, hargsEq, htyD, hbodyD, hargD, hremArgs, rfl, rfl⟩ := hsrB
        subst hargsEq
        have hproj1 : ProjStackDenotes st1.arena st1.wm pb rootArgBase st1.wm.projSp ab ctx := by
          have h0 := (hproj.mono hext1).agree (by rw [hpSp1]; exact Nat.le_refl _)
            hremArgs.1 (fun idx _ => by unfold WmArea.argAt; rw [haS1])
            (fun idx _ => by rw [hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩)
          rwa [← hpSp1] at h0
        refine ⟨hext1, hst1, hep1, htl1, htc1, hmr1 ▸ Nat.le_refl _,
                haC1, hpC1, fun idx _ => by unfold WmArea.argAt; rw [haS1],
                fun idx _ => by rw [hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩,
                rfl, hrLo, hremArgs.1, by rw [hpSp1]; exact hpLo,
                Dom, Body, Arg, remArgs, ctx, htyD, hbodyD, hargD, hremArgs, hproj1,
                fun S hTO => ?_,
                fun lim _ d Ta _ _ _ hInf hDE hZeta => ?_⟩
        · have ⟨hIn, hWrap⟩ := hproj.fVarsOrdered_iff_raw _ hTO
          rw [Expr.mkAppN, fVarsOrdered_mkAppN_iff_mr] at hIn
          exact ⟨hIn.1.1.1, hIn.1.1.2, hIn.1.2,
                 fun X hXO => hWrap _ ((fVarsOrdered_mkAppN_iff_mr _ _).mpr ⟨hXO, hIn.2⟩)⟩
        · have hStep : KhmRedLE (envAt lim) d
              (.app (.lam Dom Body { pw := decodePwCode8 (st.arena.exprPwCode cur) }) Arg)
              (Body.instantiate1 Arg 0) := by
            apply KhmRedLE.of_red
            rw [hZeta]
            exact .beta hInf hDE
          exact hproj.congr_redLE (hStep.mkAppN_fn remArgs)
    | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
    | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | forallE _ ht _ _ _ _ | letE _ ht _ _ _ _ _ _ _ _
    | natImm _ ht _ _ | natBig _ ht _ _ | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ =>
      rw [htEq] at ht; exact absurd ht (by decide)
  -- 5. `isConstTag t`
  refine ite_elim (fun hct => ?_) (fun _ => ihFin allowZeta st cur argBase projBase rootArgBase Cur args ctx hst hcur hargs hproj)
  obtain ⟨us, hCurEq, _, _⟩ := hcur.const_inv hct
  subst hCurEq
  let nArgs := st.wm.argSp - argBase
  have hnatSpec : WmNatLitPost envAt st argBase (.const (st.arena.env.keyOfCid (st.arena.exprArg0 cur)) us) args
      (if nArgs != (0 : UInt32) then wmNatLit fuel st cur nArgs else (st, notFound32)) :=
    ite_elim (fun _ => ihNat st cur argBase nArgs _ args hst hcur hargs rfl)
      (fun _ => ⟨ArenaExt.refl _, hst, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl,
                 fun _ _ => ⟨rfl, rfl, rfl⟩, by rw [prop_ite_true rfl]; exact ⟨rfl, fun _ _ => rfl⟩⟩)
  rcases hrn : (if nArgs != (0 : UInt32) then wmNatLit fuel st cur nArgs else (st, notFound32)) with ⟨stN, natRes⟩
  rw [hrn] at hnatSpec
  obtain ⟨hextN, hstN, hepN, htlN, htcN, hmrN, haCN, hpCN, hpSpN, hpKN, hnatBody⟩ := hnatSpec
  refine ite_elim (fun hsentN => ?_) (fun hnsentN => ?_)
  · have ⟨hsN, hneNF⟩ := (Bool.and_eq_true _ _).mp hsentN
    have hnf' : natRes ≠ notFound32 := (bneU32_eq_true _ _).mp hneNF
    rw [prop_ite_false hnf', prop_ite_true hsN] at hnatBody
    have hwmRNWF : ((stN.wm.setArgSp argBase).setProjSp projBase).WellFormed :=
      WmArea.setProjSp_wf (WmArea.setArgSp_wf hstN.wmWF (by rw [haCN]; exact Nat.le_trans hargs.1 hst.wmWF.1))
        (by change projBase.toNat ≤ stN.wm.projCap.toNat; rw [hpCN]; exact Nat.le_trans hpLo (Nat.le_trans hpHi hst.wmWF.2.2.2.2.1))
    exact ⟨hextN, hstN.withWm hwmRNWF, hepN, htlN, htcN, hmrN, haCN, hpCN,
           fun idx hidx => hnatBody idx (by omega),
           fun idx hidx => hpKN idx (by omega), trivial⟩
  · refine ite_elim (fun hneNF => ?_) (fun heqNF => ?_)
    · have hnf' : natRes ≠ notFound32 := (bneU32_eq_true _ _).mp hneNF
      have hsF : isSentinel32 natRes = false := by
        cases hb : isSentinel32 natRes with
        | false => rfl
        | true => rw [hb, hneNF] at hnsentN; exact Bool.noConfusion hnsentN
      rw [prop_ite_false hnf', prop_ite_false (by rw [hsF]; decide)] at hnatBody
      obtain ⟨nCons, Out, hleC, hspN, habLeN, haKN, hOutD, hremArgsN, hOutOrd, hNatRed⟩ := hnatBody
      have hprojN : ProjStackDenotes stN.arena stN.wm projBase rootArgBase stN.wm.projSp argBase ctx := by
        have h0 := (hproj.mono hextN).agree (by rw [hpSpN]; exact Nat.le_refl _)
          habLeN (fun idx hidx => haKN idx (by omega)) hpKN
        rwa [← hpSpN] at h0
      have hcall := ihRun doDelta allowZeta stN natRes argBase projBase rootArgBase
        Out (args.drop nCons) ctx hstN hOutD hremArgsN hprojN
      exact WmStepPost.prepend_step hst hextN hepN htlN htcN hmrN haCN hpCN
        (fun idx hidx => haKN idx (by omega)) (fun idx hidx => hpKN idx (by omega))
        (fun S hTO => by
          have ⟨hIn, hWrap⟩ := hproj.fVarsOrdered_iff_raw _ hTO
          rw [fVarsOrdered_mkAppN_iff_mr] at hIn
          exact hWrap _ ((fVarsOrdered_mkAppN_iff_mr _ _).mpr ⟨hOutOrd S, fun a ha => hIn.2 a (List.mem_of_mem_drop ha)⟩))
        (fun lim caps d hlim hcomp hcsLim => hproj.congr_redLE (hNatRed lim caps d hlim hcomp hcsLim)) hcall
    · have hnfEq : natRes = notFound32 := by
        cases hb : (natRes == notFound32) with
        | true => exact (beqU32_eq_true _ _).mp hb
        | false =>
          have : (natRes != notFound32) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
          rw [this] at heqNF; exact Bool.noConfusion heqNF
      rw [prop_ite_true hnfEq] at hnatBody
      obtain ⟨haSpN, haKN⟩ := hnatBody
      have hcurN : ExprDenotes stN.arena cur (.const (stN.arena.env.keyOfCid (stN.arena.exprArg0 cur)) us) := by
        rw [hextN.env_eq_get, hextN.exprArg0_eq hcur.live]; exact hcur.mono hextN
      have hargsN : ArgStackDenotes stN.arena stN.wm argBase stN.wm.argSp args := by
        have h0 := (hargs.mono hextN).agree (by rw [haSpN]; exact Nat.le_refl _) haKN
        rwa [← haSpN] at h0
      have hprojN : ProjStackDenotes stN.arena stN.wm projBase rootArgBase stN.wm.projSp argBase ctx := by
        have h0 := (hproj.mono hextN).agree (by rw [hpSpN]; exact Nat.le_refl _)
          (by rw [haSpN]; exact hargs.1) (fun idx hidx => haKN idx (by have := hargs.1; omega)) hpKN
        rwa [← hpSpN] at h0
      let cid := stN.arena.exprArg0 cur
      have hcidEq : cid = st.arena.exprArg0 cur := hextN.exprArg0_eq hcur.live
      have hiotaSpec : WmIotaPost envAt stN cid us args argBase projBase
          (if cmetaKind (stN.arena.env.consts.meta0At cid) == ckindRec && nArgs != (0 : UInt32) then
            wmIota fuel stN cur nArgs argBase projBase
           else (stN, .done nullHandle)) :=
        ite_elim
          (fun _ => ihIota stN cur nArgs argBase projBase cid us args hstN
            (by rw [hextN.exprTag_eq hcur.live]; exact hct) rfl hcurN hargsN (by rw [haSpN]))
          (fun _ => ⟨ArenaExt.refl _, hstN, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl,
                     fun _ _ => rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, rfl,
                     by dsimp only; rw [prop_ite_true rfl]; exact ⟨rfl, fun _ _ => rfl⟩⟩)
      rcases hri : (if cmetaKind (stN.arena.env.consts.meta0At cid) == ckindRec && nArgs != (0 : UInt32) then
            wmIota fuel stN cur nArgs argBase projBase
           else (stN, .done nullHandle)) with ⟨stI, iotaRes⟩
      rw [hri] at hiotaSpec
      obtain ⟨hextI, hstI, hepI, htlI, htcI, hmrI, haCI, hpCI, haKI, hpKI, hpSpI, hsrI⟩ := hiotaSpec
      have hext0I : ArenaExt st.arena stI.arena := hextN.trans hextI
      have haKI0 : ∀ idx : UInt32, idx.toNat < rootArgBase.toNat → stI.wm.argAt idx = st.wm.argAt idx :=
        fun idx hidx => (haKI idx (by omega)).trans (haKN idx (by have := hargs.1; omega))
      have hpKI0 : ∀ idx : Nat, idx < projBase.toNat →
          stI.wm.projStruct.getD idx 0 = st.wm.projStruct.getD idx 0 ∧
          stI.wm.projField.getD idx 0 = st.wm.projField.getD idx 0 ∧
          stI.wm.projArgMark.getD idx 0 = st.wm.projArgMark.getD idx 0 :=
        fun idx hidx =>
          ⟨(hpKI idx (by rw [hpSpN]; omega)).1.trans (hpKN idx (by omega)).1,
           (hpKI idx (by rw [hpSpN]; omega)).2.1.trans (hpKN idx (by omega)).2.1,
           (hpKI idx (by rw [hpSpN]; omega)).2.2.trans (hpKN idx (by omega)).2.2⟩
      cases iotaRes with
      | needBeta _ _ _ _ _ | needProjCert _ _ _ _ _ _ => exact False.elim hsrI
      | fallback =>
        exact ⟨hext0I, hstI, hepI.trans hepN, htlI.trans htlN, htcI.trans htcN,
               Nat.le_trans hmrN hmrI, haCI.trans haCN, hpCI.trans hpCN, haKI0, hpKI0, trivial⟩
      | needIotaMajorWhnf recHead majorRaw recCid' majorIdx rulePrefix needArgs numLvls recTop oAB oPB =>
        obtain ⟨hrcidEq, hoAB, hoPB, haSpI, haKIAll, hrecTop, hmI, hrP, hneed, hnl,
                hvisR, hkindR, hRRead, hRecHeadD, husL, hneedLe, hMajRawD⟩ := hsrI
        subst hrcidEq
        have hprojI : ProjStackDenotes stI.arena stI.wm projBase rootArgBase stI.wm.projSp oAB ctx := by
          have h0 := (hprojN.mono hextI).agree (by rw [hpSpI]; exact Nat.le_refl _)
            (by rw [haSpI, haSpN]; exact hargs.1) (fun idx hidx => haKI idx hidx) hpKI
          rw [hoAB]; rwa [← hpSpI] at h0
        have hargsI : ArgStackDenotes stI.arena stI.wm oAB stI.wm.argSp args := by
          have h0 := (hargsN.mono hextI).agree (by rw [haSpI]; exact Nat.le_refl _) haKIAll
          rw [hoAB]; rwa [← haSpI] at h0
        refine ⟨hext0I, hstI, hepI.trans hepN, htlI.trans htlN, htcI.trans htcN,
                Nat.le_trans hmrN hmrI, haCI.trans haCN, hpCI.trans hpCN, haKI0, hpKI0,
                hoPB, by rw [hoAB]; exact hrLo, by rw [hoAB, haSpI, haSpN]; exact hargs.1,
                by rw [hpSpI, hpSpN]; exact hpLo, hrecTop,
                by rw [← hextN.env_eq_get]; exact hmI,
                by rw [← hextN.env_eq_get]; exact hrP,
                hneed,
                by rw [← hextN.env_eq_get]; exact hnl,
                by rw [← hextN.env_eq_get, ← htlN]; exact hvisR,
                by rw [← hextN.env_eq_get]; exact hkindR,
                by rw [← hextN.env_eq_get]; exact hRRead,
                us, args, ctx, hneedLe, husL,
                by rw [← hextN.env_eq_get]; exact hRecHeadD, hMajRawD, hargsI, hprojI,
                fun _ hTO => by rw [← hcidEq] at hTO; exact hTO,
                fun _ _ _ _ _ _ => by rw [hcidEq]; exact KhmRedLE.refl _⟩
      | needIotaCert recTy ctorTy recArgBase majorIdx rulePrefix
          majArgBase ctorParams nfields majPrep rhsApp needParamsEq needIdxEq oAB oPB =>
        obtain ⟨hoAB, hoPB, hmajAB, haKIAll, hneedLe, hrecABNat, hoABleRec, hrecAdd,
                hcpLe, hrpLe, hcpnf32, hspI, _,
                RecTy, CtorTy, MajPrep, RhsApp, majArgs,
                hRecD, hCtorD, hMajD, hAppD, hRemD, hHeadD, hMajArgsD, hfvI, hIotaRed⟩ := hsrI
        have hprojI : ProjStackDenotes stI.arena stI.wm projBase rootArgBase stI.wm.projSp oAB ctx := by
          have h0 := (hprojN.mono hextI).agree (by rw [hpSpI]; exact Nat.le_refl _)
            (by rw [hspI, hmajAB, haSpN]; have := hargs.1; omega)
            (fun idx hidx => haKI idx hidx) hpKI
          rw [hoAB]; rwa [← hpSpI] at h0
        refine ⟨hext0I, hstI, hepI.trans hepN, htlI.trans htlN, htcI.trans htcN,
                Nat.le_trans hmrN hmrI, haCI.trans haCN, hpCI.trans hpCN, haKI0, hpKI0,
                hoPB, by rw [hoAB]; exact hrLo, by rw [hoAB]; exact hoABleRec,
                hrecAdd,
                by rw [hrecABNat, hmajAB]; have := hargsN.1; have := hargsN.2.2.1; omega,
                hcpLe, hrpLe, hcpnf32, hspI, by rw [hpSpI, hpSpN]; exact hpLo,
                RecTy, CtorTy, MajPrep, RhsApp,
                args.drop (majorIdx.toNat + 1), args.take (majorIdx.toNat + 1), majArgs, ctx,
                hRecD, hCtorD, hMajD, hAppD,
                by rw [List.length_take, Nat.min_eq_left hneedLe],
                by rw [hoAB]; exact hRemD, hHeadD, hMajArgsD, hprojI,
                fun S hTO => ?_,
                fun lim caps d hlim hcomp hcsLim hC1 hP hIdx hC2 => ?_⟩
        · have ⟨hIn, hWrap⟩ := hproj.fVarsOrdered_iff_raw _ hTO
          rw [← hextN.env_eq_get, ← hcidEq] at hIn
          have ⟨h1, h2, h3, h4, h5, h6⟩ := hfvI S hIn
          exact ⟨h1, h2, h3, h4, h5, hWrap _ h6⟩
        · have hTakeEq : (args.take (majorIdx.toNat + 1)).take ctorParams.toNat = args.take ctorParams.toNat := by
            rw [List.take_take, Nat.min_eq_left (by omega)]
          have hTakeMI : (args.take (majorIdx.toNat + 1)).take majorIdx.toNat = args.take majorIdx.toNat := by
            rw [List.take_take, Nat.min_eq_left (by omega)]
          rw [hTakeEq] at hP; rw [hTakeMI] at hIdx hC2
          have hR := hIotaRed lim caps d trivial hlim (htcN ▸ hcomp) (hextN.env_eq_get ▸ hcsLim) hC1 hP hIdx hC2
          rw [hextN.env_eq_get, hcidEq] at hR
          exact hproj.congr_redLE hR
      | done rIota =>
        dsimp only at hsrI
        refine ite_elim (fun hrNe0 => ?_) (fun hrEq0 => ?_)
        · have hrNe0' : rIota ≠ nullHandle := (bneU32_eq_true _ _).mp hrNe0
          rw [prop_ite_false hrNe0'] at hsrI
          obtain ⟨nCons, RhsApp, hleC, hspI, habLeI, haKI', hAppD, hremArgsI, hIotaOrd, hIotaRed⟩ := hsrI
          have hprojI : ProjStackDenotes stI.arena stI.wm projBase rootArgBase stI.wm.projSp argBase ctx := by
            have h0 := (hprojN.mono hextI).agree (by rw [hpSpI]; exact Nat.le_refl _)
              habLeI (fun idx hidx => haKI idx hidx) hpKI
            rwa [← hpSpI] at h0
          have hcall := ihRun doDelta allowZeta stI rIota argBase projBase rootArgBase
            RhsApp (args.drop nCons) ctx hstI hAppD hremArgsI hprojI
          exact WmStepPost.prepend_step hst hext0I (hepI.trans hepN) (htlI.trans htlN)
            (htcI.trans htcN) (Nat.le_trans hmrN hmrI) (haCI.trans haCN) (hpCI.trans hpCN)
            haKI0 hpKI0
            (fun S hTO => by
              have ⟨hIn, hWrap⟩ := hproj.fVarsOrdered_iff_raw _ hTO
              rw [← hextN.env_eq_get, ← hcidEq] at hIn
              exact hWrap _ (hIotaOrd S hIn))
            (fun lim caps d hlim hcomp hcsLim => by
              have hR := hIotaRed lim caps d trivial hlim (htcN ▸ hcomp) (hextN.env_eq_get ▸ hcsLim)
              rw [hextN.env_eq_get, hcidEq] at hR
              exact hproj.congr_redLE hR) hcall
        · have hrEq0' : rIota = nullHandle := by
            cases hb : (rIota == nullHandle) with
            | true => exact (beqU32_eq_true _ _).mp hb
            | false =>
              have : (rIota != nullHandle) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
              rw [this] at hrEq0; exact Bool.noConfusion hrEq0
          rw [prop_ite_true hrEq0'] at hsrI
          obtain ⟨haSpI, haKIAll⟩ := hsrI
          have hcurI : ExprDenotes stI.arena cur (.const (st.arena.env.keyOfCid (st.arena.exprArg0 cur)) us) :=
            hcur.mono hext0I
          have hargsI : ArgStackDenotes stI.arena stI.wm argBase stI.wm.argSp args := by
            have h0 := (hargsN.mono hextI).agree (by rw [haSpI]; exact Nat.le_refl _) haKIAll
            rwa [← haSpI] at h0
          have hprojI : ProjStackDenotes stI.arena stI.wm projBase rootArgBase stI.wm.projSp argBase ctx := by
            have h0 := (hprojN.mono hextI).agree (by rw [hpSpI]; exact Nat.le_refl _)
              (by rw [haSpI, haSpN]; exact hargs.1) (fun idx hidx => haKI idx hidx) hpKI
            rwa [← hpSpI] at h0
          have hdelSpec : WmDeltaPost envAt stI (st.arena.env.keyOfCid (st.arena.exprArg0 cur)) us
              (if doDelta then wmDelta stI cur 1024 else (stI, notFound32)) :=
            ite_elim
              (fun _ => wmDelta_sound hstI hcurI (by rw [hext0I.exprTag_eq hcur.live]; exact hct))
              (fun _ => ⟨ArenaExt.refl _, hstI, rfl, rfl, rfl, Nat.le_refl _,
                         rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                         fun h => by rw [show isSentinel32 notFound32 = true by decide] at h; exact Bool.noConfusion h⟩)
          rcases hrd : (if doDelta then wmDelta stI cur 1024 else (stI, notFound32)) with ⟨stD, dRes⟩
          rw [hrd] at hdelSpec
          obtain ⟨hextD, hstD, hepD, htlD, htcD, hmrD, haSD, haSpD, haCD, hpStD, hpFdD, hpMkD, hpSpD, hpCD, hdOk⟩ := hdelSpec
          have hext0D : ArenaExt st.arena stD.arena := hext0I.trans hextD
          have haKD0 : ∀ idx : UInt32, idx.toNat < rootArgBase.toNat → stD.wm.argAt idx = st.wm.argAt idx :=
            fun idx hidx => (by unfold WmArea.argAt; rw [haSD] : stD.wm.argAt idx = stI.wm.argAt idx).trans (haKI0 idx hidx)
          have hpKD0 : ∀ idx : Nat, idx < projBase.toNat →
              stD.wm.projStruct.getD idx 0 = st.wm.projStruct.getD idx 0 ∧
              stD.wm.projField.getD idx 0 = st.wm.projField.getD idx 0 ∧
              stD.wm.projArgMark.getD idx 0 = st.wm.projArgMark.getD idx 0 :=
            fun idx hidx => by rw [hpStD, hpFdD, hpMkD]; exact hpKI0 idx hidx
          have hargsD : ArgStackDenotes stD.arena stD.wm argBase stD.wm.argSp args := by
            have h0 := (hargsI.mono hextD).agree (by rw [haSpD]; exact Nat.le_refl _) (fun idx _ => by unfold WmArea.argAt; rw [haSD])
            rwa [← haSpD] at h0
          have hprojD : ProjStackDenotes stD.arena stD.wm projBase rootArgBase stD.wm.projSp argBase ctx := by
            have h0 := (hprojI.mono hextD).agree (by rw [hpSpD]; exact Nat.le_refl _)
              (by rw [haSpD, haSpI, haSpN]; exact hargs.1)
              (fun idx _ => by unfold WmArea.argAt; rw [haSD])
              (fun idx _ => by rw [hpStD, hpFdD, hpMkD]; exact ⟨rfl, rfl, rfl⟩)
            rwa [← hpSpD] at h0
          refine ite_elim (fun _ => ?_) (fun hnsD => ?_)
          · have hwmRDWF : ((stD.wm.setArgSp argBase).setProjSp projBase).WellFormed :=
              WmArea.setProjSp_wf (WmArea.setArgSp_wf hstD.wmWF
                (by rw [haCD, haCI, haCN]; exact Nat.le_trans hargs.1 hst.wmWF.1))
                (by change projBase.toNat ≤ stD.wm.projCap.toNat; rw [hpCD, hpCI, hpCN]; exact Nat.le_trans hpLo (Nat.le_trans hpHi hst.wmWF.2.2.2.2.1))
            exact ⟨hext0D, hstD.withWm hwmRDWF, hepD.trans (hepI.trans hepN),
                   htlD.trans (htlI.trans htlN), htcD.trans (htcI.trans htcN),
                   Nat.le_trans (Nat.le_trans hmrN hmrI) hmrD,
                   haCD.trans (haCI.trans haCN), hpCD.trans (hpCI.trans hpCN),
                   haKD0, hpKD0, trivial⟩
          · refine ite_elim (fun hdNeNF => ?_) (fun _ => ?_)
            · have hsDF : isSentinel32 dRes = false := by
                cases hb : isSentinel32 dRes with
                | false => rfl
                | true => rw [hb, hdNeNF] at hnsD; exact Bool.noConfusion hnsD
              obtain ⟨Out, hOutD, hOutOrd, hDelRed⟩ := hdOk hsDF
              have hcall := ihRun doDelta allowZeta stD dRes argBase projBase rootArgBase
                Out args ctx hstD hOutD hargsD hprojD
              exact WmStepPost.prepend_step hst hext0D
                (hepD.trans (hepI.trans hepN)) (htlD.trans (htlI.trans htlN))
                (htcD.trans (htcI.trans htcN)) (Nat.le_trans (Nat.le_trans hmrN hmrI) hmrD)
                (haCD.trans (haCI.trans haCN)) (hpCD.trans (hpCI.trans hpCN))
                haKD0 hpKD0
                (fun S hTO => by
                  have ⟨hIn, hWrap⟩ := hproj.fVarsOrdered_iff_raw _ hTO
                  rw [fVarsOrdered_mkAppN_iff_mr] at hIn
                  exact hWrap _ ((fVarsOrdered_mkAppN_iff_mr _ _).mpr ⟨hOutOrd S, hIn.2⟩))
                (fun lim _ d hlim _ _ => hproj.congr_redLE ((hDelRed lim d hlim).mkAppN_fn args)) hcall
            · have hcall := ihFin allowZeta stD cur argBase projBase rootArgBase
                (.const (st.arena.env.keyOfCid (st.arena.exprArg0 cur)) us) args ctx
                hstD (hcurI.mono hextD) hargsD hprojD
              exact WmStepPost.prepend_step hst hext0D
                (hepD.trans (hepI.trans hepN)) (htlD.trans (htlI.trans htlN))
                (htcD.trans (htcI.trans htcN)) (Nat.le_trans (Nat.le_trans hmrN hmrI) hmrD)
                (haCD.trans (haCI.trans haCN)) (hpCD.trans (hpCI.trans hpCN))
                haKD0 hpKD0 (fun _ h => h) (fun _ _ _ _ _ _ => KhmRedLE.refl _) hcall

theorem wmMutual_sound (envAt : UInt32 → Env .anon) : ∀ fuel : Nat, WmMutualIH envAt fuel
  | 0 => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro st h ab n H args hst _ hargs _
      rw [wmNatLit_zero]
      refine ⟨ArenaExt.refl _, hst, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl,
              fun _ _ => ⟨rfl, rfl, rfl⟩, ?_⟩
      rw [prop_ite_false (by decide), prop_ite_true isSentinel32_fallback]
      intro _ _; rfl
    · intro st h n ab pb rcid us args hst _ _ _ _ _
      rw [wmIota_zero]
      exact ⟨ArenaExt.refl _, hst, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl,
             fun _ _ => rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
    · intro az st cur ab pb rab Cur args ctx hst _ hargs hproj
      have ⟨hpLo, hpHi, _, _⟩ := hproj.bounds
      rw [wmFinishStuck_zero]
      have hwmR : ((st.wm.setArgSp ab).setProjSp pb).WellFormed :=
        WmArea.setProjSp_wf (WmArea.setArgSp_wf hst.wmWF (Nat.le_trans hargs.1 hst.wmWF.1))
          (by change pb.toNat ≤ st.wm.projCap.toNat; exact Nat.le_trans hpLo (Nat.le_trans hpHi hst.wmWF.2.2.2.2.1))
      exact ⟨ArenaExt.refl _, hst.withWm hwmR, rfl, rfl, rfl, Nat.le_refl _,
             rfl, rfl, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, trivial⟩
    · intro dd az st cur ab pb rab Cur args ctx hst _ hargs hproj
      have ⟨hpLo, hpHi, _, _⟩ := hproj.bounds
      rw [wmRunLoop_zero]
      have hwmR : ((st.wm.setArgSp ab).setProjSp pb).WellFormed :=
        WmArea.setProjSp_wf (WmArea.setArgSp_wf hst.wmWF (Nat.le_trans hargs.1 hst.wmWF.1))
          (by change pb.toNat ≤ st.wm.projCap.toNat; exact Nat.le_trans hpLo (Nat.le_trans hpHi hst.wmWF.2.2.2.2.1))
      exact ⟨ArenaExt.refl _, hst.withWm hwmR, rfl, rfl, rfl, Nat.le_refl _,
             rfl, rfl, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, trivial⟩
  | fuel + 1 => by
    have ih := wmMutual_sound envAt fuel
    exact ⟨fun _ _ _ _ _ _ h1 h2 h3 h4 => wmNatLit_step ih.2.2.2 h1 h2 h3 h4,
           fun _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 => wmIota_step ih.2.2.2 h1 h2 h3 h4 h5 h6,
           fun _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 => wmFinishStuck_step ih.2.2.2 ih.2.2.1 h1 h2 h3 h4,
           fun _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 => wmRunLoop_step ih h1 h2 h3 h4⟩

theorem wmFinishStuck_sound {envAt : UInt32 → Env .anon} {fuel : Nat}
    {allowZeta : Bool} {st : WmState} {cur : ExprId}
    {argBase projBase rootArgBase : UInt32}
    {Cur : Expr .anon} {args : List (Expr .anon)} {ctx : Expr .anon → Expr .anon}
    (hst : WmFullStateInv envAt st) (hcur : ExprDenotes st.arena cur Cur)
    (hargs : ArgStackDenotes st.arena st.wm argBase st.wm.argSp args)
    (hproj : ProjStackDenotes st.arena st.wm projBase rootArgBase st.wm.projSp argBase ctx) :
    WmStepPost envAt st rootArgBase projBase (ctx (Expr.mkAppN Cur args))
      (wmFinishStuck fuel allowZeta st cur argBase projBase) :=
  (wmMutual_sound envAt fuel).2.2.1 allowZeta st cur argBase projBase rootArgBase Cur args ctx
    hst hcur hargs hproj

/-- **Main Krivine Head Machine Soundness (`wmRunLoop`):**
Every non-fallback outcome (`.done`, `.needBeta`, `.needProjCert`, `.needIotaCert`)
preserves `WmFullStateInv`, extends the arena monotonically, preserves LIFO stack slices
below `(rootArgBase, projBase)`, and establishes `KhmRedLE` for every `(lim, caps)`
satisfying `st'.maxReadLim ≤ lim` and `capsCompatible st.taskCaps caps`. -/
theorem wmRunLoop_sound {envAt : UInt32 → Env .anon} {fuel : Nat}
    {doDelta allowZeta : Bool} {st : WmState} {cur : ExprId}
    {argBase projBase rootArgBase : UInt32}
    {Cur : Expr .anon} {args : List (Expr .anon)} {ctx : Expr .anon → Expr .anon}
    (hst : WmFullStateInv envAt st) (hcur : ExprDenotes st.arena cur Cur)
    (hargs : ArgStackDenotes st.arena st.wm argBase st.wm.argSp args)
    (hproj : ProjStackDenotes st.arena st.wm projBase rootArgBase st.wm.projSp argBase ctx) :
    WmStepPost envAt st rootArgBase projBase (ctx (Expr.mkAppN Cur args))
      (wmRunLoop fuel doDelta allowZeta st cur argBase projBase) :=
  (wmMutual_sound envAt fuel).2.2.2 doDelta allowZeta st cur argBase projBase rootArgBase Cur args ctx
    hst hcur hargs hproj

/-- Top-level resumable step soundness (`wmRunStep`). -/
theorem wmRunStep_sound {envAt : UInt32 → Env .anon} {fuel : Nat}
    {doDelta allowZeta : Bool} {st : WmState} {e : ExprId} {E : Expr .anon}
    (hst : WmFullStateInv envAt st) (he : ExprDenotes st.arena e E) :
    WmStepPost envAt st st.wm.argSp st.wm.projSp E
      (wmRunStep fuel doDelta allowZeta st e) :=
  wmRunLoop_sound hst he (ArgStackDenotes.nil (Nat.le_refl _))
    (ProjStackDenotes.nil (Nat.le_refl _) (Nat.le_refl _))

/-- Standalone Krivine Head Machine soundness (`wmRun`):
whenever `wmRun` returns a non-sentinel `out`, `out` denotes `Out` with
`KhmRedLE (envAt lim) d E Out` for every `(lim, caps)` with `st'.maxReadLim ≤ lim`
and `capsCompatible st.taskCaps caps`, restoring `wm.argSp` and `wm.projSp`. -/
theorem wmRun_sound {envAt : UInt32 → Env .anon} {fuel : Nat}
    {doDelta allowZeta : Bool} {st : WmState} {e : ExprId} {E : Expr .anon}
    (hst : WmFullStateInv envAt st) (he : ExprDenotes st.arena e E) :
    let (st', out) := wmRun fuel doDelta allowZeta st e
    ArenaExt st.arena st'.arena ∧
    WmFullStateInv envAt st' ∧
    st'.curEpoch = st.curEpoch ∧ st'.taskLimit = st.taskLimit ∧
    st'.taskCaps = st.taskCaps ∧ st.maxReadLim.toNat ≤ st'.maxReadLim.toNat ∧
    st'.wm.argSp = st.wm.argSp ∧ st'.wm.projSp = st.wm.projSp ∧
    (∀ idx : UInt32, idx.toNat < st.wm.argSp.toNat → st'.wm.argAt idx = st.wm.argAt idx) ∧
    (∀ idx : Nat, idx < st.wm.projSp.toNat →
      st'.wm.projStruct.getD idx 0 = st.wm.projStruct.getD idx 0 ∧
      st'.wm.projField.getD idx 0 = st.wm.projField.getD idx 0 ∧
      st'.wm.projArgMark.getD idx 0 = st.wm.projArgMark.getD idx 0) ∧
    (isSentinel32 out = false →
      ∃ Out, ExprDenotes st'.arena out Out ∧
        ∀ (lim caps : UInt32) (d : Nat),
          st'.maxReadLim.toNat ≤ lim.toNat →
          capsCompatible st.taskCaps caps = true →
          CapsSound st.arena.env envAt lim caps →
          KhmRedLE (envAt lim) d E Out) := by
  unfold wmRun; dsimp only
  have hrun := wmRunLoop_sound (fuel := fuel) (doDelta := doDelta) (allowZeta := allowZeta)
    hst he (ArgStackDenotes.nil (Nat.le_refl _)) (ProjStackDenotes.nil (Nat.le_refl _) (Nat.le_refl _))
  rcases hrl : wmRunLoop fuel doDelta allowZeta st e st.wm.argSp st.wm.projSp with ⟨st1, res⟩
  rw [hrl] at hrun
  obtain ⟨hext1, hst1, hep1, htl1, htc1, hmr1, haC1, hpC1, haK1, hpK1, hsr⟩ := hrun
  have hwmRWF : ((st1.wm.setArgSp st.wm.argSp).setProjSp st.wm.projSp).WellFormed :=
    WmArea.setProjSp_wf (WmArea.setArgSp_wf hst1.wmWF (by rw [haC1]; exact hst.wmWF.1))
      (by change st.wm.projSp.toNat ≤ st1.wm.projCap.toNat; rw [hpC1]; exact hst.wmWF.2.2.2.2.1)
  cases res with
  | done out =>
    obtain ⟨haSp1, hpSp1, Out, hOutD, _, hRed⟩ := hsr
    exact ⟨hext1, hst1, hep1, htl1, htc1, hmr1, haSp1, hpSp1, haK1, hpK1,
           fun _ => ⟨Out, hOutD, hRed⟩⟩
  | needBeta _ _ _ _ _ | needProjCert _ _ _ _ _ _ | needIotaCert _ _ _ _ _ _ _ _ _ _ _ _ _ _ | needIotaMajorWhnf _ _ _ _ _ _ _ _ _ _ | fallback =>
    exact ⟨hext1, hst1.withWm hwmRWF, hep1, htl1, htc1, hmr1, rfl, rfl, haK1, hpK1,
           fun h => by rw [isSentinel32_fallback] at h; exact Bool.noConfusion h⟩

/-! ### 7.6 Unconditional `WmArea.envExprs` / `envSp` / `envCap` LIFO Preservation -/

/-- LIFO preservation of `WmArea.envExprs` below `wm.envSp` (required by `Fast.inferSpineWalkKhm`,
which holds a live lazy substitution slice on `wm.envExprs` across recursive `whnfKhm` calls). -/
@[expose] def WmEnvKept (wm wm' : WmArea) : Prop :=
  wm'.envSp = wm.envSp ∧ wm'.envCap = wm.envCap ∧
  ∀ idx : UInt32, idx.toNat < wm.envSp.toNat → wm'.envAt idx = wm.envAt idx

theorem WmEnvKept.refl (wm : WmArea) : WmEnvKept wm wm := ⟨rfl, rfl, fun _ _ => rfl⟩

theorem WmEnvKept.trans {w₁ w₂ w₃ : WmArea} (h1 : WmEnvKept w₁ w₂) (h2 : WmEnvKept w₂ w₃) :
    WmEnvKept w₁ w₃ :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1,
   fun idx hidx => (h2.2.2 idx (h1.1.symm ▸ hidx)).trans (h1.2.2 idx hidx)⟩

private theorem wmEnvKept_of_fields {w₁ w₂ : WmArea}
    (hs : w₂.envSp = w₁.envSp) (hc : w₂.envCap = w₁.envCap) (he : w₂.envExprs = w₁.envExprs) :
    WmEnvKept w₁ w₂ :=
  ⟨hs, hc, fun idx _ => by unfold WmArea.envAt; rw [he]⟩

private theorem wmInst1_envKept (fuel : Nat) (a : ConIxArena) (wm : WmArea) (body arg ep : UInt32) :
    WmEnvKept wm (wmInst1 fuel a wm body arg ep).2.1 := by
  unfold wmInst1
  split; · exact .refl _
  split; · exact .refl _
  split; · exact .refl _
  dsimp only
  unfold WmArea.pushEnv
  split
  · simp only [Bool.not_false, ↓reduceIte]; exact .refl _
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    dsimp only [WmArea.setEnvSp]
    refine ⟨rfl, rfl, fun idx hidx => ?_⟩
    unfold WmArea.envAt
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
    have hne : wm.envSp.toNat ≠ idx.toNat := by omega
    simp [hne]

private abbrev WmEq {α : Type} (wm : WmArea) (res : WmState × α) : Prop := res.1.wm = wm
private abbrev WmEK {α : Type} (wm : WmArea) (res : WmState × α) : Prop := WmEnvKept wm res.1.wm
private abbrev WmEnvPref {α : Type} (wm : WmArea) (res : WmArea × α) : Prop :=
  wm.envSp.toNat ≤ res.1.envSp.toNat ∧ res.1.envCap = wm.envCap ∧
  ∀ idx : UInt32, idx.toNat < wm.envSp.toNat → res.1.envAt idx = wm.envAt idx

private theorem wmBetaPeelLoop_envPref (a : ConIxArena) (argBase : UInt32) :
    ∀ (rem : Nat) (wm : WmArea) (cur cnt : UInt32),
      WmEnvPref wm (wmBetaPeelLoop a argBase rem wm cur cnt)
  | 0, _, _, _ => ⟨Nat.le_refl _, rfl, fun _ _ => rfl⟩
  | rem + 1, wm, cur, cnt => by
    unfold wmBetaPeelLoop
    refine ite_elim (fun hcond => ?_) (fun _ => ⟨Nat.le_refl _, rfl, fun _ _ => rfl⟩)
    refine ite_elim (fun _ => ⟨Nat.le_refl _, rfl, fun _ _ => rfl⟩) (fun _ => ?_)
    have hltCap : wm.envSp.toNat < wm.envCap.toNat :=
      (u32Lt_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hcond).2
    have h1 : WmEnvPref wm ((wm.setArgSp (wm.argSp - 1)).pushEnv (wm.argAt (wm.argSp - 1))) := by
      unfold WmArea.pushEnv WmArea.setArgSp; dsimp only
      refine ite_elim (fun _ => ⟨Nat.le_refl _, rfl, fun _ _ => rfl⟩) (fun _ => ?_)
      have hlt32 := UInt32.toNat_lt wm.envCap
      have hadd : (wm.envSp + (1 : UInt32)).toNat = wm.envSp.toNat + 1 := by
        rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      dsimp only [WmEnvPref]
      refine ⟨by omega, rfl, fun idx hidx => ?_⟩
      unfold WmArea.envAt
      rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
      have hne : wm.envSp.toNat ≠ idx.toNat := by omega
      simp [hne]
    have hpeEq : wmAreaPopArgPushEnv wm (wm.argSp - 1) (wm.argAt (wm.argSp - 1)) =
        (wm.setArgSp (wm.argSp - 1)).pushEnv (wm.argAt (wm.argSp - 1)) := by
      cases wm; rfl
    rw [hpeEq]
    rcases hp : (wm.setArgSp (wm.argSp - 1)).pushEnv (wm.argAt (wm.argSp - 1)) with ⟨wm1, ok⟩
    rw [hp] at h1; dsimp only at h1 ⊢
    refine ite_elim (fun _ => h1) (fun _ => ?_)
    have ih := wmBetaPeelLoop_envPref a argBase rem wm1 (a.exprArg1 cur) (cnt + (1 : UInt32))
    exact ⟨Nat.le_trans h1.1 ih.1, ih.2.1.trans h1.2.1,
           fun idx hidx => (ih.2.2 idx (Nat.lt_of_lt_of_le hidx h1.1)).trans (h1.2.2 idx hidx)⟩

private theorem wmBetaSpine_envKept (st : WmState) (lam ab pb : UInt32) (f : Nat) :
    WmEK st.wm (wmBetaSpine st lam ab pb f) := by
  unfold wmBetaSpine
  refine ite_elim (fun _ => ?_) (fun _ => ?_)
  · rcases hp : st.wm.popArg with ⟨wm1, arg⟩
    unfold WmArea.popArg at hp; split at hp <;> (rcases Prod.mk.inj hp with ⟨rfl, _⟩; exact .refl _)
  · rcases st with ⟨ar0, wm0, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩
    dsimp only
    have hpref := wmBetaPeelLoop_envPref ar0 ab 64 wm0 lam (0 : UInt32)
    rcases hr : wmBetaPeelLoop ar0 ab 64 wm0 lam (0 : UInt32) with ⟨wm1, body, cnt⟩
    rw [hr] at hpref; dsimp only at hpref ⊢
    have hkept : WmEnvKept wm0 (wm1.setEnvSp wm0.envSp) := ⟨rfl, hpref.2.1, hpref.2.2⟩
    refine ite_elim (fun _ => hkept) (fun _ => ?_)
    refine ite_elim (fun _ => hkept) (fun _ => ?_)
    refine ite_elim (fun _ => hkept) (fun _ => ?_)
    rcases hri : wmInstEnv wm1 wm0.envSp cnt ep0 f ar0 (0 : UInt32) body with ⟨a1, red⟩
    dsimp only; refine ite_elim (fun _ => hkept) (fun _ => hkept)

private theorem wmZeta_envKept (st : WmState) (e : ExprId) (az : Bool) (f : Nat) :
    WmEnvKept st.wm (wmZeta st e az f).1.wm := by
  unfold wmZeta
  split
  · exact .refl _
  · dsimp only
    rcases hr : wmInst1 f st.arena st.wm (st.arena.extra1At (st.arena.exprArg1 e))
        (st.arena.extra0At (st.arena.exprArg1 e)) st.curEpoch with ⟨a1, wm1, red⟩
    have h := wmInst1_envKept f st.arena st.wm (st.arena.extra1At (st.arena.exprArg1 e))
        (st.arena.extra0At (st.arena.exprArg1 e)) st.curEpoch
    rw [hr] at h
    split <;> exact h

private theorem pushConstLvlsLoop_envFields (a : ConIxArena) (e : ExprId) (n : Nat) :
    ∀ (rem i : Nat) (wm : WmArea),
      let wm' := (pushConstLvlsLoop a e n rem i wm).1
      wm'.envSp = wm.envSp ∧ wm'.envCap = wm.envCap ∧ wm'.envExprs = wm.envExprs
  | 0, _, _ => ⟨rfl, rfl, rfl⟩
  | rem + 1, i, wm => by
    unfold pushConstLvlsLoop
    split; · exact ⟨rfl, rfl, rfl⟩
    dsimp only
    have hp : (wm.pushLvl (a.exprConstLvlAt e i)).1.envSp = wm.envSp ∧
              (wm.pushLvl (a.exprConstLvlAt e i)).1.envCap = wm.envCap ∧
              (wm.pushLvl (a.exprConstLvlAt e i)).1.envExprs = wm.envExprs := by
      unfold WmArea.pushLvl; split <;> exact ⟨rfl, rfl, rfl⟩
    split
    · exact hp
    · have ih := pushConstLvlsLoop_envFields a e n rem (i + 1) (wm.pushLvl (a.exprConstLvlAt e i)).1
      exact ⟨ih.1.trans hp.1, ih.2.1.trans hp.2.1, ih.2.2.trans hp.2.2⟩

private theorem unwindAppToStackLoop_envFields (a : ConIxArena) :
    ∀ (f : Nat) (wm : WmArea) (e : ExprId),
      let wm' := (unwindAppToStackLoop a f wm e).1
      wm'.envSp = wm.envSp ∧ wm'.envCap = wm.envCap ∧ wm'.envExprs = wm.envExprs
  | 0, _, _ => ⟨rfl, rfl, rfl⟩
  | f + 1, wm, e => by
    unfold unwindAppToStackLoop
    split
    · dsimp only
      have hp : (wm.pushArg (a.exprArg1 e)).1.envSp = wm.envSp ∧
                (wm.pushArg (a.exprArg1 e)).1.envCap = wm.envCap ∧
                (wm.pushArg (a.exprArg1 e)).1.envExprs = wm.envExprs := by
        unfold WmArea.pushArg; split <;> exact ⟨rfl, rfl, rfl⟩
      split
      · exact hp
      · have ih := unwindAppToStackLoop_envFields a f (wm.pushArg (a.exprArg1 e)).1 (a.exprArg0 e)
        exact ⟨ih.1.trans hp.1, ih.2.1.trans hp.2.1, ih.2.2.trans hp.2.2⟩
    · exact ⟨rfl, rfl, rfl⟩

private theorem rebuildArgsLoop_envFields (ab ep : UInt32) :
    ∀ (f : Nat) (a : ConIxArena) (wm : WmArea) (cur : ExprId),
      let wm' := (rebuildArgsLoop ab ep f a wm cur).2.1
      wm'.envSp = wm.envSp ∧ wm'.envCap = wm.envCap ∧ wm'.envExprs = wm.envExprs
  | 0, _, _, _ => ⟨rfl, rfl, rfl⟩
  | f + 1, a, wm, cur => by
    unfold rebuildArgsLoop
    split; · exact ⟨rfl, rfl, rfl⟩
    dsimp only
    have hp : wm.popArg.1.envSp = wm.envSp ∧ wm.popArg.1.envCap = wm.envCap ∧ wm.popArg.1.envExprs = wm.envExprs := by
      unfold WmArea.popArg; split <;> exact ⟨rfl, rfl, rfl⟩
    split
    · exact hp
    · have ih := rebuildArgsLoop_envFields ab ep f (a.mkApp cur wm.popArg.2 ep).1 wm.popArg.1 (a.mkApp cur wm.popArg.2 ep).2
      exact ⟨ih.1.trans hp.1, ih.2.1.trans hp.2.1, ih.2.2.trans hp.2.2⟩

private theorem wmNoteReadLim_wm (st : WmState) (x : UInt32) : (st.noteReadLim x).wm = st.wm := by
  unfold WmState.noteReadLim; split <;> rfl

private theorem wmEK_arena_prod {wm : WmArea} {st : WmState} (h : WmEnvKept wm st.wm)
    (p : ConIxArena × ExprId) :
    WmEK wm (Prod.casesOn (motive := fun _ => WmState × ExprId) p (fun a r => ({ st with arena := a }, r))) := by
  rcases p with ⟨a, r⟩; exact h

private theorem lvlLeqCoreInner_wm
    {fSplit : WmState → UInt32 → LevelId → Nat → LevelId → Nat → WmState × Bool}
    {fCore : WmState → LevelId → Nat → LevelId → Nat → WmState × Bool}
    (hSplit : ∀ st p u ku v kv, WmEq st.wm (fSplit st p u ku v kv))
    (hCore : ∀ st u ku v kv, WmEq st.wm (fCore st u ku v kv))
    (st : WmState) (u : LevelId) (ku : Nat) (v : LevelId) (kv : Nat) :
    WmEq st.wm (lvlLeqCoreInner fSplit fCore st u ku v kv) := by
  unfold lvlLeqCoreInner
  refine ite_elim (fun _ => ?_) (fun _ => ?_)
  · rcases hr : fCore st (st.arena.lvlArg0 u) ku v kv with ⟨st1, ok1⟩
    have h1 : st1.wm = st.wm := by have := hCore st (st.arena.lvlArg0 u) ku v kv; rwa [hr] at this
    rw [prod_casesOn_mk]; refine ite_elim (fun _ => h1) (fun _ => (hCore st1 _ ku v kv).trans h1)
  refine ite_elim (fun _ => ?_) (fun _ => ?_)
  · refine ite_elim (fun _ => hCore st 0 ku v kv) (fun _ => ?_)
    refine ite_elim (fun _ => ?_) (fun _ => ?_)
    · rcases hr : fCore st (st.arena.lvlArg0 u) ku v kv with ⟨st1, ok1⟩
      have h1 : st1.wm = st.wm := by have := hCore st (st.arena.lvlArg0 u) ku v kv; rwa [hr] at this
      rw [prod_casesOn_mk]; refine ite_elim (fun _ => h1) (fun _ => (hCore st1 _ ku v kv).trans h1)
    refine ite_elim (fun _ => hSplit st _ u ku v kv) (fun _ => ?_)
    refine ite_elim (fun _ => ?_) (fun _ => ?_)
    · rcases hr1 : st.arena.mkLvlIMax (st.arena.lvlArg0 u) (st.arena.lvlArg0 (st.arena.lvlArg1 u)) st.curEpoch with ⟨a1, ia⟩
      rw [prod_casesOn_mk]
      rcases hr2 : a1.mkLvlIMax (st.arena.lvlArg0 u) (st.arena.lvlArg1 (st.arena.lvlArg1 u)) st.curEpoch with ⟨a2, ib⟩
      rw [prod_casesOn_mk]; refine ite_elim (fun _ => rfl) (fun _ => ?_)
      rcases hrc : fCore { st with arena := a2 } ia ku v kv with ⟨st1, ok1⟩
      have h1 : st1.wm = st.wm := by have := hCore { st with arena := a2 } ia ku v kv; rwa [hrc] at this
      dsimp only [Prod.fst, Prod.snd]; refine ite_elim (fun _ => h1) (fun _ => (hCore st1 ib ku v kv).trans h1)
    refine ite_elim (fun _ => ?_) (fun _ => rfl)
    · rcases hr1 : st.arena.mkLvlIMax (st.arena.lvlArg0 u) (st.arena.lvlArg1 (st.arena.lvlArg1 u)) st.curEpoch with ⟨a1, ia⟩
      rw [prod_casesOn_mk]; refine ite_elim (fun _ => rfl) (fun _ => ?_)
      rcases hrc : fCore { st with arena := a1 } ia ku v kv with ⟨st1, ok1⟩
      have h1 : st1.wm = st.wm := by have := hCore { st with arena := a1 } ia ku v kv; rwa [hrc] at this
      rw [prod_casesOn_mk]; refine ite_elim (fun _ => h1) (fun _ => (hCore st1 _ ku v kv).trans h1)
  refine ite_elim (fun _ => ?_) (fun _ => ?_)
  · rcases hr1 : fCore st u ku (st.arena.lvlArg0 v) kv with ⟨st1, ok1⟩
    have h1 : st1.wm = st.wm := by have := hCore st u ku (st.arena.lvlArg0 v) kv; rwa [hr1] at this
    rw [prod_casesOn_mk]; refine ite_elim (fun _ => h1) (fun _ => ?_)
    rcases hr2 : fCore st1 u ku (st.arena.lvlArg1 v) kv with ⟨st2, ok2⟩
    have h2 : st2.wm = st1.wm := by have := hCore st1 u ku (st.arena.lvlArg1 v) kv; rwa [hr2] at this
    rw [prod_casesOn_mk]; refine ite_elim (fun _ => h2.trans h1) (fun _ => ?_)
    refine ite_elim (fun _ => h2.trans h1) (fun _ => (hSplit st2 _ u ku v kv).trans (h2.trans h1))
  refine ite_elim (fun _ => ?_) (fun _ => rfl)
  · refine ite_elim (fun _ => hCore st u ku 0 kv) (fun _ => ?_)
    refine ite_elim (fun _ => ?_) (fun _ => ?_)
    · rcases hr1 : fCore st u ku (st.arena.lvlArg0 v) kv with ⟨st1, ok1⟩
      have h1 : st1.wm = st.wm := by have := hCore st u ku (st.arena.lvlArg0 v) kv; rwa [hr1] at this
      rw [prod_casesOn_mk]; refine ite_elim (fun _ => h1) (fun _ => (hCore st1 u ku _ kv).trans h1)
    refine ite_elim (fun _ => hSplit st _ u ku v kv) (fun _ => ?_)
    refine ite_elim (fun _ => ?_) (fun _ => ?_)
    · rcases hr1 : st.arena.mkLvlIMax (st.arena.lvlArg0 v) (st.arena.lvlArg0 (st.arena.lvlArg1 v)) st.curEpoch with ⟨a1, ia⟩
      rw [prod_casesOn_mk]
      rcases hr2 : a1.mkLvlIMax (st.arena.lvlArg0 v) (st.arena.lvlArg1 (st.arena.lvlArg1 v)) st.curEpoch with ⟨a2, ib⟩
      rw [prod_casesOn_mk]; refine ite_elim (fun _ => rfl) (fun _ => ?_)
      rcases hrc : fCore { st with arena := a2 } u ku ia kv with ⟨st1, ok1⟩
      have h1 : st1.wm = st.wm := by have := hCore { st with arena := a2 } u ku ia kv; rwa [hrc] at this
      dsimp only [Prod.fst, Prod.snd]; refine ite_elim (fun _ => h1) (fun _ => (hCore st1 u ku ib kv).trans h1)
    refine ite_elim (fun _ => ?_) (fun _ => rfl)
    · rcases hr1 : st.arena.mkLvlIMax (st.arena.lvlArg0 v) (st.arena.lvlArg1 (st.arena.lvlArg1 v)) st.curEpoch with ⟨a1, ia⟩
      rw [prod_casesOn_mk]; refine ite_elim (fun _ => rfl) (fun _ => ?_)
      rcases hrc : fCore { st with arena := a1 } u ku ia kv with ⟨st1, ok1⟩
      have h1 : st1.wm = st.wm := by have := hCore { st with arena := a1 } u ku ia kv; rwa [hrc] at this
      rw [prod_casesOn_mk]; refine ite_elim (fun _ => h1) (fun _ => (hCore st1 u ku _ kv).trans h1)

private theorem lvlLeq_mutual_wm : ∀ f : Nat,
    (∀ st p u ku v kv, WmEq st.wm (lvlLeqSplitParam f st p u ku v kv)) ∧
    (∀ st u ku v kv, WmEq st.wm (lvlLeqCore f st u ku v kv))
  | 0 => ⟨fun _ _ _ _ _ _ => by rw [lvlLeqSplitParam_zero], fun _ _ _ _ _ => by rw [lvlLeqCore_zero]⟩
  | f + 1 => by
    obtain ⟨ihS, ihC⟩ := lvlLeq_mutual_wm f
    refine ⟨fun st p u ku v kv => ?_, fun st u ku v kv => ?_⟩
    · rw [lvlLeqSplitParam_succ]
      rcases h1 : lvlSubstParamGo p 0 st.curEpoch 64 st.arena u with ⟨a1, uz⟩
      rw [prod_casesOn_mk]; refine ite_elim (fun _ => rfl) (fun _ => ?_)
      rcases h2 : lvlSubstParamGo p 0 st.curEpoch 64 a1 v with ⟨a2, vz⟩
      rw [prod_casesOn_mk]; refine ite_elim (fun _ => rfl) (fun _ => ?_)
      rcases hc1 : lvlLeqCore f { st with arena := a2 } uz ku vz kv with ⟨st1, okZ⟩
      have hwm1 : st1.wm = st.wm := by have := ihC { st with arena := a2 } uz ku vz kv; rwa [hc1] at this
      rw [prod_casesOn_mk]; refine ite_elim (fun _ => hwm1) (fun _ => ?_)
      rcases h3 : st1.arena.mkLvlParam p st.curEpoch with ⟨a3, lp⟩
      rw [prod_casesOn_mk]; refine ite_elim (fun _ => hwm1) (fun _ => ?_)
      rcases h4 : a3.mkLvlSucc lp st.curEpoch with ⟨a4, lps⟩
      rw [prod_casesOn_mk]; refine ite_elim (fun _ => hwm1) (fun _ => ?_)
      rcases h5 : lvlSubstParamGo p lps st.curEpoch 64 a4 u with ⟨a5, us⟩
      rw [prod_casesOn_mk]; refine ite_elim (fun _ => hwm1) (fun _ => ?_)
      rcases h6 : lvlSubstParamGo p lps st.curEpoch 64 a5 v with ⟨a6, vs⟩
      rw [prod_casesOn_mk]; refine ite_elim (fun _ => hwm1) (fun _ => ?_)
      exact (ihC { st1 with arena := a6 } us ku vs kv).trans hwm1
    · rw [lvlLeqCore_succ]
      rcases hp1 : peelLvlSucc st.arena u with ⟨u0, du⟩
      rcases hp2 : peelLvlSucc st.arena v with ⟨v0, dv⟩
      rw [prod_casesOn_mk, prod_casesOn_mk]
      refine ite_elim (fun _ => rfl) (fun _ => ite_elim (fun _ => rfl) (fun _ => ite_elim (fun _ => rfl) (fun _ => ite_elim (fun _ => rfl) (fun _ => ?_))))
      refine ite_elim (fun _ => rfl) (fun _ => ?_)
      rcases hi : lvlLeqCoreInner (lvlLeqSplitParam f) (lvlLeqCore f) st u0
          (ku + du - natMin (ku + du) (kv + dv)) v0 (kv + dv - natMin (ku + du) (kv + dv)) with ⟨st1, ok⟩
      have h1 : st1.wm = st.wm := by
        have := lvlLeqCoreInner_wm ihS ihC st u0 (ku + du - natMin (ku + du) (kv + dv)) v0 (kv + dv - natMin (ku + du) (kv + dv))
        rwa [hi] at this
      dsimp only [Prod.fst, Prod.snd]; refine ite_elim (fun _ => ite_elim (fun _ => h1) (fun _ => h1)) (fun _ => h1)

private theorem lvlIsEquiv_wm (st : WmState) (a b : LevelId) (f : Nat) :
    WmEq st.wm (lvlIsEquiv st a b f) := by
  unfold lvlIsEquiv
  refine ite_elim (fun _ => rfl) (fun _ => ?_)
  have h1 := (lvlLeq_mutual_wm f).2 st a 0 b 0
  rcases hr : lvlLeqCore f st a 0 b 0 with ⟨st1, ok1⟩
  rw [hr] at h1
  dsimp only
  refine ite_elim (fun _ => h1) (fun _ => ((lvlLeq_mutual_wm f).2 st1 b 0 a 0).trans h1)

private theorem wmIotaCheckLvls_wm (cH rH : ExprId) (n off : Nat) :
    ∀ (rem j : Nat) (st : WmState), WmEq st.wm (wmIotaCheckLvls cH rH n off rem j st)
  | 0, _, _ => rfl
  | rem + 1, j, st => by
    unfold wmIotaCheckLvls
    refine ite_elim (fun _ => rfl) (fun _ => ?_)
    dsimp only
    have h1 := lvlIsEquiv_wm st (st.arena.exprConstLvlAt cH j) (st.arena.exprConstLvlAt rH (off + j)) 64
    rcases hr : lvlIsEquiv st (st.arena.exprConstLvlAt cH j) (st.arena.exprConstLvlAt rH (off + j)) 64 with ⟨st1, ok⟩
    rw [hr] at h1
    dsimp only
    refine ite_elim (fun _ => h1) (fun _ => (wmIotaCheckLvls_wm cH rH n off rem (j + 1) st1).trans h1)

private theorem wmDeltaAfterNote_envKept (st1 : WmState) (e valId declReq : ExprId) (nLvls f : Nat) :
    WmEK st1.wm (wmDeltaAfterNote st1 e valId declReq nLvls f) := by
  unfold wmDeltaAfterNote
  dsimp (config := { zeta := true, iota := false }) only
  refine ite_elim (fun _ => .refl _) (fun _ => ?_)
  have hp := pushConstLvlsLoop_envFields st1.arena e nLvls nLvls 0 st1.wm
  rcases hr : pushConstLvlsLoop st1.arena e nLvls nLvls 0 st1.wm with ⟨wm1, ok⟩
  rw [hr] at hp
  have h1 : WmEnvKept st1.wm wm1 := wmEnvKept_of_fields hp.1 hp.2.1 hp.2.2
  refine ite_elim (fun _ => h1) (fun _ => ?_)
  rcases hri : exprInstLevels wm1 st1.wm.lvlSp (UInt32.ofNat nLvls) st1.curEpoch f st1.arena valId with ⟨a1, res⟩
  refine ite_elim (fun _ => h1) (fun _ => h1)

private theorem wmDeltaMiss_envKept (st : WmState) (e : ExprId) (f : Nat) :
    WmEK st.wm (wmDeltaMiss st e f) := by
  unfold wmDeltaMiss
  refine ite_elim (fun _ => .refl _) (fun _ => ite_elim (fun _ => .refl _) (fun _ => ite_elim (fun _ => .refl _) (fun _ => ite_elim (fun _ => .refl _) (fun _ => ?_))))
  have h := wmDeltaAfterNote_envKept
    (st.noteReadLim (st.arena.env.consts.declLimitAt (st.arena.exprArg0 e) + 1))
    e (st.arena.env.consts.valAt (st.arena.exprArg0 e))
    (st.arena.env.consts.declLimitAt (st.arena.exprArg0 e) + 1)
    (st.arena.exprConstLvlCount e) f
  rwa [wmNoteReadLim_wm] at h

private theorem wmDelta_envKept (st : WmState) (e : ExprId) (f : Nat) :
    WmEK st.wm (wmDelta st e f) := by
  unfold wmDelta
  refine ite_elim (fun _ => ?_) (fun _ => wmDeltaMiss_envKept st e f)
  refine ite_elim (fun _ => by change WmEnvKept st.wm (st.noteReadLim _).wm; rw [wmNoteReadLim_wm]; exact .refl _)
    (fun _ => wmDeltaMiss_envKept st e f)

private theorem wmNatOpEval_envKept (st : WmState) (cid : ConstId) (n1 n2 : Nat) :
    WmEK st.wm (wmNatOpEval st cid n1 n2) := by
  unfold wmNatOpEval
  repeat
    refine ite_elim (fun _ => ?_) (fun _ => ?_)
    · first
      | exact wmEK_arena_prod (.refl _) _
      | exact ite_elim (fun _ => .refl _) (fun _ => wmEK_arena_prod (.refl _) _)
      | exact .refl _
  exact .refl _

private theorem wmInstLevelsCached_envKept (st : WmState) (cE rE : ExprId) (n f : Nat) :
    WmEK st.wm (wmInstLevelsCached st cE rE n f) := by
  unfold wmInstLevelsCached
  by_cases hn : (n.beq 0 || !st.arena.exprHasLP rE) = true
  · rw [prop_ite_true hn]; exact .refl _
  · rw [prop_ite_false hn]
    change WmEK st.wm (if (st.instC.getSessionRaw (packPair30 cE rE) st.curEpoch != notFound32) = true then _ else _)
    by_cases hhit : (st.instC.getSessionRaw (packPair30 cE rE) st.curEpoch != notFound32) = true
    · rw [prop_ite_true hhit]; exact .refl _
    · rw [prop_ite_false hhit]
      dsimp (config := { zeta := true, iota := false }) only
      have hp := pushConstLvlsLoop_envFields st.arena cE n n 0 st.wm
      rcases hrp : pushConstLvlsLoop st.arena cE n n 0 st.wm with ⟨wm1, okL⟩
      rw [hrp] at hp
      have he1 : WmEnvKept st.wm wm1 := wmEnvKept_of_fields hp.1 hp.2.1 hp.2.2
      cases okL with
      | false => exact he1
      | true =>
        dsimp only
        rw [prop_ite_false (show ¬ ((!true) = true) by decide)]
        rcases hri : exprInstLevels wm1 st.wm.lvlSp (UInt32.ofNat n) st.curEpoch f st.arena rE with ⟨a1, res⟩
        dsimp only
        refine ite_elim (P := WmEK st.wm) (fun _ => he1) (fun _ => he1)

private theorem pushClosedStackSliceLoop_envPref (a : ConIxArena) (topIdx : UInt32) :
    ∀ (rem k : Nat) (wm : WmArea), WmEnvPref wm (pushClosedStackSliceLoop a topIdx rem k wm)
  | 0, _, _ => ⟨Nat.le_refl _, rfl, fun _ _ => rfl⟩
  | rem + 1, k, wm => by
    unfold pushClosedStackSliceLoop
    refine ite_elim (fun _ => ⟨Nat.le_refl _, rfl, fun _ _ => rfl⟩) (fun _ => ?_)
    have h1 : WmEnvPref wm (wm.pushEnv (wm.argAt (topIdx - UInt32.ofNat k))) := by
      unfold WmArea.pushEnv; dsimp only
      refine ite_elim (fun _ => ⟨Nat.le_refl _, rfl, fun _ _ => rfl⟩) (fun hnf => ?_)
      have hltCap : wm.envSp.toNat < wm.envCap.toNat := by
        by_cases h : wm.envSp.toNat < wm.envCap.toNat
        · exact h
        · exfalso; rw [(u32Le_eq_true _ _).mpr (by omega)] at hnf; exact Bool.noConfusion hnf
      have hlt32 := UInt32.toNat_lt wm.envCap
      have hadd : (wm.envSp + (1 : UInt32)).toNat = wm.envSp.toNat + 1 := by
        rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      dsimp only [WmEnvPref]
      refine ⟨by omega, rfl, fun idx hidx => ?_⟩
      unfold WmArea.envAt
      rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
      have hne : wm.envSp.toNat ≠ idx.toNat := by omega
      simp [hne]
    rcases hp : wm.pushEnv (wm.argAt (topIdx - UInt32.ofNat k)) with ⟨wm1, ok⟩
    rw [hp] at h1; dsimp only at h1 ⊢
    refine ite_elim (fun _ => h1) (fun _ => ?_)
    have ih := pushClosedStackSliceLoop_envPref a topIdx rem (k + 1) wm1
    exact ⟨Nat.le_trans h1.1 ih.1, ih.2.1.trans h1.2.1,
           fun idx hidx => (ih.2.2 idx (Nat.lt_of_lt_of_le hidx h1.1)).trans (h1.2.2 idx hidx)⟩

private theorem wmProjAfterNote_envKept (fLvl fBody : Nat) (st1 : WmState)
    (cs : ConstSoA) (pt : ProjTableSoA) (ti : Nat)
    (fieldIdx ctorCid numParams numLvls ctorArgBase cHead cArity ab pb : UInt32) :
    WmEK st1.wm (wmProjAfterNote fLvl fBody st1 cs pt ti fieldIdx ctorCid numParams numLvls
      ctorArgBase cHead cArity ab pb) := by
  rcases st1 with ⟨ar0, wm0, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩
  rw [wmProjAfterNote]
  have hp := pushConstLvlsLoop_envFields ar0 cHead numLvls.toNat numLvls.toNat 0 wm0
  rcases hrp : pushConstLvlsLoop ar0 cHead numLvls.toNat numLvls.toNat 0 wm0 with ⟨wm2, okL⟩
  rw [hrp] at hp
  have he2 : WmEnvKept wm0 wm2 := wmEnvKept_of_fields hp.1 hp.2.1 hp.2.2
  cases okL with
  | false => exact he2
  | true =>
    let fCont : ConIxArena × Bool → WmState × WmStepRes := fun (a1, fireOk) =>
      if !fireOk then
        (⟨a1, (wm2.setLvlSp wm0.lvlSp).setArgSp ctorArgBase, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩, .done nullHandle)
      else
        let fieldPos := numParams + fieldIdx
        let fieldVal := wm2.argAt (wm2.argSp - (1 : UInt32) - fieldPos)
        let rawCtorTy := cs.typeIdAt ctorCid
        if telescopeSlotsAllNever a1 cArity.toNat rawCtorTy then
          (⟨a1, (wm2.setLvlSp wm0.lvlSp).setArgSp ctorArgBase, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩, .done fieldVal)
        else
          let st2a : WmState := ⟨a1, wm2.setLvlSp wm0.lvlSp, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩
          let (st2, ctorTyInst) := wmInstLevelsCached st2a cHead rawCtorTy numLvls.toNat fBody
          if isSentinel32 ctorTyInst then
            ({ st2 with wm := st2.wm.setArgSp ctorArgBase }, .fallback)
          else if telescopeSlotsAllNever st2.arena cArity.toNat ctorTyInst then
            ({ st2 with wm := st2.wm.setArgSp ctorArgBase }, .done fieldVal)
          else
            (st2, .needProjCert ctorTyInst ctorArgBase cArity fieldVal ab pb)
    suffices hRest : ∀ fireRes : ConIxArena × Bool, WmEK wm0 (fCont fireRes) by
      exact hRest _
    rintro ⟨a1, fireOk⟩
    cases fireOk with
    | false => exact he2
    | true =>
      change WmEK wm0 (if telescopeSlotsAllNever a1 cArity.toNat (cs.typeIdAt ctorCid) = true then _ else _)
      by_cases htn : telescopeSlotsAllNever a1 cArity.toNat (cs.typeIdAt ctorCid) = true
      · rw [prop_ite_true htn]; exact he2
      · rw [prop_ite_false htn]
        dsimp (config := { zeta := true, iota := false }) only
        have hi := wmInstLevelsCached_envKept
          ⟨a1, wm2.setLvlSp wm0.lvlSp, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩
          cHead (cs.typeIdAt ctorCid) numLvls.toNat fBody
        rcases hri : wmInstLevelsCached
          ⟨a1, wm2.setLvlSp wm0.lvlSp, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩
          cHead (cs.typeIdAt ctorCid) numLvls.toNat fBody with ⟨st2, cti⟩
        rw [hri] at hi
        have he3 : WmEnvKept wm0 st2.wm := he2.trans hi
        dsimp only
        refine ite_elim (P := WmEK wm0) (fun _ => he3) (fun _ => ?_)
        refine ite_elim (P := WmEK wm0) (fun _ => he3) (fun _ => he3)

private theorem wmProj_envKept (st : WmState) (sCid fIdx scr ab pb : UInt32) :
    WmEK st.wm (wmProj st sCid fIdx scr ab pb) := by
  unfold wmProj wmProjCore
  dsimp (config := { zeta := true, iota := false }) only
  refine ite_elim (fun _ => .refl _) (fun _ => ite_elim (fun _ => .refl _) (fun _ => ite_elim (fun _ => .refl _) (fun _ => ?_)))
  have hu := unwindAppToStackLoop_envFields st.arena 1024 st.wm scr
  rcases hru : unwindAppToStackLoop st.arena 1024 st.wm scr with ⟨wm1, cHead, okU⟩
  rw [hru] at hu
  have he1 : WmEnvKept st.wm wm1 := wmEnvKept_of_fields hu.1 hu.2.1 hu.2.2
  dsimp only
  refine ite_elim (fun _ => he1) (fun _ => ite_elim (fun _ => he1) (fun _ => ?_))
  refine he1.trans ?_
  have h := wmProjAfterNote_envKept 64 512
    ({ st with wm := wm1 }.noteReadLim (u32Max (st.arena.env.consts.declLimitAt sCid + 1)
      (st.arena.env.consts.declLimitAt ((st.arena.env.projTbls.ctorCid.getD (st.arena.env.consts.aux1At sCid).toNat 0) ||| 0) + 1)))
    st.arena.env.consts st.arena.env.projTbls (st.arena.env.consts.aux1At sCid).toNat fIdx
    ((st.arena.env.projTbls.ctorCid.getD (st.arena.env.consts.aux1At sCid).toNat 0) ||| 0)
    ((st.arena.env.projTbls.numParams.getD (st.arena.env.consts.aux1At sCid).toNat 0) ||| 0)
    ((st.arena.env.projTbls.numLvls.getD (st.arena.env.consts.aux1At sCid).toNat 0) ||| 0)
    st.wm.argSp cHead (wm1.argSp - st.wm.argSp) ab pb
  rwa [wmNoteReadLim_wm] at h

private theorem wmIotaAfterCtorTy_envKept (st4 : WmState)
    (rhsInst recTyInst ctorTyInst majPrep majorIdx rulePrefix needArgs
     recTop majArgBase majArity ctorParams nfields rFlags outerArgBase outerProjBase : UInt32) :
    WmEK st4.wm (wmIotaAfterCtorTy st4 rhsInst recTyInst ctorTyInst majPrep majorIdx
      rulePrefix needArgs recTop majArgBase majArity ctorParams nfields rFlags
      outerArgBase outerProjBase) := by
  unfold wmIotaAfterCtorTy
  dsimp (config := { zeta := true, iota := false }) only
  split
  refine ite_elim (fun _ => .refl _) (fun _ => ?_)
  split
  refine ite_elim (fun _ => .refl _) (fun _ => ?_)
  refine ite_elim (fun _ => .refl _) (fun _ => .refl _)

private theorem wmIotaAfterRec_envKept (fInst : Nat) (st5 : WmState) (cs : ConstSoA)
    (cHead rhsInst recTyInst majPrep ctorCid majorIdx rulePrefix needArgs ctorNumLvls
     recTop majArgBase majArity ctorParams nfields rFlags outerArgBase outerProjBase : UInt32) :
    WmEK st5.wm (wmIotaAfterRec fInst st5 cs cHead rhsInst recTyInst majPrep ctorCid majorIdx
      rulePrefix needArgs ctorNumLvls recTop majArgBase majArity ctorParams nfields rFlags
      outerArgBase outerProjBase) := by
  unfold wmIotaAfterRec
  have hi := wmInstLevelsCached_envKept st5 cHead (cs.typeIdAt ctorCid) ctorNumLvls.toNat fInst
  rcases hri : wmInstLevelsCached st5 cHead (cs.typeIdAt ctorCid) ctorNumLvls.toNat fInst with ⟨st6, cti⟩
  rw [hri] at hi
  dsimp only
  refine ite_elim (P := WmEK st5.wm) (fun _ => hi) (fun _ => ?_)
  exact hi.trans (wmIotaAfterCtorTy_envKept st6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

private theorem wmEK_instEnv {wm : WmArea} {st : WmState} {wmX : WmArea} {ab1 ab2 : UInt32}
    (h : WmEnvKept wm wmX) (p : ConIxArena × ExprId) :
    WmEK wm (match p with
      | (aRed, red) =>
        if isSentinel32 red then ({ st with arena := aRed, wm := wmX.setArgSp ab1 }, WmStepRes.fallback)
        else ({ st with arena := aRed, wm := wmX.setArgSp ab2 }, WmStepRes.done red)) := by
  rcases p with ⟨aRed, red⟩
  dsimp only
  by_cases hs : isSentinel32 red = true
  · rw [prop_ite_true hs]; exact h
  · rw [prop_ite_false hs]; exact h

private theorem wmEK_applySlice2 {wm : WmArea} {st : WmState} {wmX : WmArea} {ab1 ab2 : UInt32}
    (h : WmEnvKept wm wmX) (p1 : ConIxArena × ExprId)
    (f2 : ConIxArena → ExprId → ConIxArena × ExprId) :
    WmEK wm (match p1 with
      | (a4, r1) =>
        if isSentinel32 r1 then ({ st with arena := a4, wm := wmX.setArgSp ab1 }, WmStepRes.fallback)
        else match f2 a4 r1 with
          | (a5, r2) =>
            if isSentinel32 r2 then ({ st with arena := a5, wm := wmX.setArgSp ab1 }, WmStepRes.fallback)
            else ({ st with arena := a5, wm := wmX.setArgSp ab2 }, WmStepRes.done r2)) := by
  rcases p1 with ⟨a4, r1⟩
  dsimp only
  by_cases hs1 : isSentinel32 r1 = true
  · rw [prop_ite_true hs1]; exact h
  · rw [prop_ite_false hs1]
    rcases f2 a4 r1 with ⟨a5, r2⟩
    dsimp only
    by_cases hs2 : isSentinel32 r2 = true
    · rw [prop_ite_true hs2]; exact h
    · rw [prop_ite_false hs2]; exact h

private theorem wmIotaAfterCtor_fuse_envKept {st3 st5 : WmState}
    {recTop majArgBase needArgs rulePrefix ctorParams nfields rhsInst : UInt32} {fInst : Nat}
    (hiR : WmEnvKept st3.wm st5.wm) (pPeel : ExprId × Bool) :
    WmEK st3.wm (match pPeel with
      | (innerBody, canFuse) =>
        if canFuse && (rulePrefix + nfields) != (0 : UInt32) then
          let envBase := st5.wm.envSp
          let majFieldTop := st5.wm.argSp - (1 : UInt32) - ctorParams
          let (wmP1, ok1) := pushClosedStackSliceLoop st5.arena recTop rulePrefix.toNat 0 st5.wm
          let (wmP2, ok2) :=
            if ok1 then pushClosedStackSliceLoop st5.arena majFieldTop nfields.toNat 0 wmP1
            else (wmP1, false)
          if ok2 then
            if st5.arena.isClosedExact innerBody then
              ({ st5 with wm := (wmP2.setEnvSp envBase).setArgSp (majArgBase - needArgs) }, WmStepRes.done innerBody)
            else if st5.arena.exprTag innerBody == etagBVar && u32Lt (st5.arena.exprArg0 innerBody) (rulePrefix + nfields) then
              let rep := wmP2.envAt (envBase + (rulePrefix + nfields) - (1 : UInt32) - st5.arena.exprArg0 innerBody)
              ({ st5 with wm := (wmP2.setEnvSp envBase).setArgSp (majArgBase - needArgs) }, WmStepRes.done rep)
            else
              let (aRed, red) := wmInstEnv wmP2 envBase (rulePrefix + nfields) st5.curEpoch fInst st5.arena (0 : UInt32) innerBody
              if isSentinel32 red then
                ({ st5 with arena := aRed, wm := (wmP2.setEnvSp envBase).setArgSp majArgBase }, WmStepRes.fallback)
              else
                ({ st5 with arena := aRed, wm := (wmP2.setEnvSp envBase).setArgSp (majArgBase - needArgs) }, WmStepRes.done red)
          else
            let wm3 := wmP2.setEnvSp envBase
            let (a4, rhsWithPrefix) :=
              applyStackSliceLoop wm3 recTop st5.curEpoch rulePrefix.toNat 0 st5.arena rhsInst
            if isSentinel32 rhsWithPrefix then
              ({ st5 with arena := a4, wm := wm3.setArgSp majArgBase }, WmStepRes.fallback)
            else
              let (a5, rhsApp) :=
                applyStackSliceLoop wm3 (wm3.argSp - (1 : UInt32) - ctorParams) st5.curEpoch nfields.toNat 0 a4 rhsWithPrefix
              if isSentinel32 rhsApp then
                ({ st5 with arena := a5, wm := wm3.setArgSp majArgBase }, WmStepRes.fallback)
              else
                ({ st5 with arena := a5, wm := wm3.setArgSp (majArgBase - needArgs) }, WmStepRes.done rhsApp)
        else
          let (a4, rhsWithPrefix) :=
            applyStackSliceLoop st5.wm recTop st5.curEpoch rulePrefix.toNat 0 st5.arena rhsInst
          if isSentinel32 rhsWithPrefix then
            ({ st5 with arena := a4, wm := st5.wm.setArgSp majArgBase }, WmStepRes.fallback)
          else
            let (a5, rhsApp) :=
              applyStackSliceLoop st5.wm (st5.wm.argSp - (1 : UInt32) - ctorParams) st5.curEpoch nfields.toNat 0 a4 rhsWithPrefix
            if isSentinel32 rhsApp then
              ({ st5 with arena := a5, wm := st5.wm.setArgSp majArgBase }, WmStepRes.fallback)
            else
              ({ st5 with arena := a5, wm := st5.wm.setArgSp (majArgBase - needArgs) }, WmStepRes.done rhsApp)) := by
  rcases pPeel with ⟨innerBody, canFuse⟩
  by_cases hcf : (canFuse && (rulePrefix + nfields) != (0 : UInt32)) = true
  · change WmEK st3.wm (if (canFuse && (rulePrefix + nfields) != (0 : UInt32)) = true then _ else _)
    rw [prop_ite_true hcf]
    suffices hP1 : ∀ (p1 : WmArea × Bool), WmEnvPref st5.wm p1 →
        WmEK st3.wm (match p1 with
        | (wmP1, ok1) =>
          let (wmP2, ok2) :=
            if ok1 then pushClosedStackSliceLoop st5.arena (st5.wm.argSp - (1 : UInt32) - ctorParams) nfields.toNat 0 wmP1
            else (wmP1, false)
          if ok2 then
            if st5.arena.isClosedExact innerBody then
              ({ st5 with wm := (wmP2.setEnvSp st5.wm.envSp).setArgSp (majArgBase - needArgs) }, WmStepRes.done innerBody)
            else if st5.arena.exprTag innerBody == etagBVar && u32Lt (st5.arena.exprArg0 innerBody) (rulePrefix + nfields) then
              let rep := wmP2.envAt (st5.wm.envSp + (rulePrefix + nfields) - (1 : UInt32) - st5.arena.exprArg0 innerBody)
              ({ st5 with wm := (wmP2.setEnvSp st5.wm.envSp).setArgSp (majArgBase - needArgs) }, WmStepRes.done rep)
            else
              let (aRed, red) := wmInstEnv wmP2 st5.wm.envSp (rulePrefix + nfields) st5.curEpoch fInst st5.arena (0 : UInt32) innerBody
              if isSentinel32 red then
                ({ st5 with arena := aRed, wm := (wmP2.setEnvSp st5.wm.envSp).setArgSp majArgBase }, WmStepRes.fallback)
              else
                ({ st5 with arena := aRed, wm := (wmP2.setEnvSp st5.wm.envSp).setArgSp (majArgBase - needArgs) }, WmStepRes.done red)
          else
            let wm3 := wmP2.setEnvSp st5.wm.envSp
            let (a4, rhsWithPrefix) :=
              applyStackSliceLoop wm3 recTop st5.curEpoch rulePrefix.toNat 0 st5.arena rhsInst
            if isSentinel32 rhsWithPrefix then
              ({ st5 with arena := a4, wm := wm3.setArgSp majArgBase }, WmStepRes.fallback)
            else
              let (a5, rhsApp) :=
                applyStackSliceLoop wm3 (wm3.argSp - (1 : UInt32) - ctorParams) st5.curEpoch nfields.toNat 0 a4 rhsWithPrefix
              if isSentinel32 rhsApp then
                ({ st5 with arena := a5, wm := wm3.setArgSp majArgBase }, WmStepRes.fallback)
              else
                ({ st5 with arena := a5, wm := wm3.setArgSp (majArgBase - needArgs) }, WmStepRes.done rhsApp)) by
      exact hP1 _ (pushClosedStackSliceLoop_envPref st5.arena recTop rulePrefix.toNat 0 st5.wm)
    rintro ⟨wmP1, ok1⟩ hp1
    have hp2 : WmEnvPref st5.wm
        (if ok1 = true then pushClosedStackSliceLoop st5.arena (st5.wm.argSp - 1 - ctorParams) nfields.toNat 0 wmP1 else (wmP1, false)) := by
      cases ok1 with
      | false => exact hp1
      | true =>
        have h2 := pushClosedStackSliceLoop_envPref st5.arena (st5.wm.argSp - 1 - ctorParams) nfields.toNat 0 wmP1
        exact ⟨Nat.le_trans hp1.1 h2.1, h2.2.1.trans hp1.2.1,
               fun idx hidx => (h2.2.2 idx (Nat.lt_of_lt_of_le hidx hp1.1)).trans (hp1.2.2 idx hidx)⟩
    suffices hP2 : ∀ (p2 : WmArea × Bool), WmEnvPref st5.wm p2 →
        WmEK st3.wm (match p2 with
        | (wmP2, ok2) =>
          if ok2 then
            if st5.arena.isClosedExact innerBody then
              ({ st5 with wm := (wmP2.setEnvSp st5.wm.envSp).setArgSp (majArgBase - needArgs) }, WmStepRes.done innerBody)
            else if st5.arena.exprTag innerBody == etagBVar && u32Lt (st5.arena.exprArg0 innerBody) (rulePrefix + nfields) then
              let rep := wmP2.envAt (st5.wm.envSp + (rulePrefix + nfields) - (1 : UInt32) - st5.arena.exprArg0 innerBody)
              ({ st5 with wm := (wmP2.setEnvSp st5.wm.envSp).setArgSp (majArgBase - needArgs) }, WmStepRes.done rep)
            else
              let (aRed, red) := wmInstEnv wmP2 st5.wm.envSp (rulePrefix + nfields) st5.curEpoch fInst st5.arena (0 : UInt32) innerBody
              if isSentinel32 red then
                ({ st5 with arena := aRed, wm := (wmP2.setEnvSp st5.wm.envSp).setArgSp majArgBase }, WmStepRes.fallback)
              else
                ({ st5 with arena := aRed, wm := (wmP2.setEnvSp st5.wm.envSp).setArgSp (majArgBase - needArgs) }, WmStepRes.done red)
          else
            let wm3 := wmP2.setEnvSp st5.wm.envSp
            let (a4, rhsWithPrefix) :=
              applyStackSliceLoop wm3 recTop st5.curEpoch rulePrefix.toNat 0 st5.arena rhsInst
            if isSentinel32 rhsWithPrefix then
              ({ st5 with arena := a4, wm := wm3.setArgSp majArgBase }, WmStepRes.fallback)
            else
              let (a5, rhsApp) :=
                applyStackSliceLoop wm3 (wm3.argSp - (1 : UInt32) - ctorParams) st5.curEpoch nfields.toNat 0 a4 rhsWithPrefix
              if isSentinel32 rhsApp then
                ({ st5 with arena := a5, wm := wm3.setArgSp majArgBase }, WmStepRes.fallback)
              else
                ({ st5 with arena := a5, wm := wm3.setArgSp (majArgBase - needArgs) }, WmStepRes.done rhsApp)) by
      exact hP2 _ hp2
    rintro ⟨wmP2, ok2⟩ hp2'
    have heP2 : WmEnvKept st3.wm (wmP2.setEnvSp st5.wm.envSp) := hiR.trans ⟨rfl, hp2'.2.1, hp2'.2.2⟩
    cases ok2 with
    | true =>
      change WmEK st3.wm (if st5.arena.isClosedExact innerBody = true then _ else _)
      by_cases hcl : st5.arena.isClosedExact innerBody = true
      · rw [prop_ite_true hcl]; exact heP2
      · rw [prop_ite_false hcl]
        by_cases hbv : (st5.arena.exprTag innerBody == etagBVar && u32Lt (st5.arena.exprArg0 innerBody) (rulePrefix + nfields)) = true
        · rw [prop_ite_true hbv]; exact heP2
        · rw [prop_ite_false hbv]
          exact wmEK_instEnv heP2 _
    | false =>
      exact wmEK_applySlice2 heP2 _ (fun a4 r1 =>
        applyStackSliceLoop (wmP2.setEnvSp st5.wm.envSp) ((wmP2.setEnvSp st5.wm.envSp).argSp - 1 - ctorParams)
          st5.curEpoch nfields.toNat 0 a4 r1)
  · change WmEK st3.wm (if (canFuse && (rulePrefix + nfields) != (0 : UInt32)) = true then _ else _)
    rw [prop_ite_false hcf]
    exact wmEK_applySlice2 hiR _ (fun a4 r1 =>
      applyStackSliceLoop st5.wm (st5.wm.argSp - 1 - ctorParams) st5.curEpoch nfields.toNat 0 a4 r1)

private theorem wmIotaAfterCtor_envKept (fInst : Nat) (st3 : WmState) (cs : ConstSoA)
    (recHead cHead majPrep recCid ctorCid majorIdx rulePrefix needArgs numLvls ctorNumLvls
     recTop majArgBase majArity ctorParams nfields rFlags rhsRaw outerArgBase outerProjBase : UInt32)
    (lvlOff : Nat) :
    WmEK st3.wm (wmIotaAfterCtor fInst st3 cs recHead cHead majPrep recCid ctorCid majorIdx rulePrefix
      needArgs numLvls ctorNumLvls recTop majArgBase majArity ctorParams nfields rFlags rhsRaw
      outerArgBase outerProjBase lvlOff) := by
  unfold wmIotaAfterCtor
  have hcl := wmIotaCheckLvls_wm cHead recHead ctorNumLvls.toNat lvlOff ctorNumLvls.toNat 0 st3
  rcases h1 : wmIotaCheckLvls cHead recHead ctorNumLvls.toNat lvlOff ctorNumLvls.toNat 0 st3 with ⟨st4, lvlsOk⟩
  rw [h1] at hcl; dsimp only [WmEq] at hcl
  refine ite_not_elim (P := WmEK st3.wm)
    (fun _ => by change WmEnvKept st3.wm (st4.wm.setArgSp majArgBase); dsimp only [WmArea.setArgSp]; rw [hcl]; exact .refl _)
    (fun _ => ?_)
  have hiR0 := wmInstLevelsCached_envKept st4 recHead rhsRaw numLvls.toNat fInst
  rcases h2 : wmInstLevelsCached st4 recHead rhsRaw numLvls.toNat fInst with ⟨st5, rhsInst⟩
  rw [h2] at hiR0
  have hiR : WmEnvKept st3.wm st5.wm := by change WmEnvKept st3.wm st5.wm; rw [← hcl]; exact hiR0
  refine ite_elim (P := WmEK st3.wm) (fun _ => hiR) (fun _ => ?_)
  refine ite_elim (P := WmEK st3.wm) (fun _ => ?_) (fun _ => ?_)
  · dsimp (config := { zeta := true, iota := false }) only
    exact wmIotaAfterCtor_fuse_envKept hiR (peelNeverLamsLoop st5.arena (rulePrefix + nfields).toNat rhsInst)
  · have hiRec := wmInstLevelsCached_envKept st5 recHead (cs.typeIdAt recCid) numLvls.toNat fInst
    rcases h3 : wmInstLevelsCached st5 recHead (cs.typeIdAt recCid) numLvls.toNat fInst with ⟨st6, recTyInst⟩
    rw [h3] at hiRec
    refine ite_elim (P := WmEK st3.wm) (fun _ => hiR.trans hiRec) (fun _ => ?_)
    exact (hiR.trans hiRec).trans (wmIotaAfterRec_envKept fInst st6 cs cHead rhsInst recTyInst majPrep ctorCid majorIdx
      rulePrefix needArgs ctorNumLvls recTop majArgBase majArity ctorParams nfields rFlags outerArgBase outerProjBase)

private theorem wmNatLitToCtor_wm (st : WmState) (e : ExprId) :
    WmEq st.wm (wmNatLitToCtor st e) := by
  unfold wmNatLitToCtor
  dsimp only [WmState.withMkConst0]
  refine ite_elim (P := WmEq st.wm) (fun _ => rfl) (fun _ => ?_)
  refine ite_elim (P := WmEq st.wm) (fun _ => ?_) (fun _ => ?_)
  · let st1 := st.noteReadLim (st.arena.env.consts.declLimitAt cidNatSucc + 1)
    have hw1 : st1.wm = st.wm := wmNoteReadLim_wm st _
    cases st.arena.exprNatVal e with
    | zero =>
      dsimp only
      rcases st1.arena.mkConst0 cidNatZero st1.curEpoch with ⟨a1, r⟩
      exact hw1
    | succ k =>
      dsimp only
      rcases st1.arena.mkConst0 cidNatSucc st1.curEpoch with ⟨a1, sHead⟩
      dsimp only
      refine ite_elim (P := WmEq st.wm) (fun _ => hw1) (fun _ => ?_)
      rcases a1.mkNatLit k st1.curEpoch with ⟨a2, kLit⟩
      dsimp only
      refine ite_elim (P := WmEq st.wm) (fun _ => hw1) (fun _ => ?_)
      rcases a2.mkApp sHead kLit st1.curEpoch with ⟨a3, r⟩
      exact hw1
  · refine ite_elim (P := WmEq st.wm) (fun _ => ?_) (fun _ => rfl)
    refine ite_elim (P := WmEq st.wm) (fun _ => ?_) (fun _ => rfl)
    have hw1 : (st.noteReadLim (u32Max (st.arena.env.consts.declLimitAt cidNatSucc + 1)
      (st.arena.env.consts.declLimitAt cidNatAdd + 1))).wm = st.wm := wmNoteReadLim_wm st _
    generalize hst1 : st.noteReadLim (u32Max (st.arena.env.consts.declLimitAt cidNatSucc + 1)
      (st.arena.env.consts.declLimitAt cidNatAdd + 1)) = st1 at hw1 ⊢
    dsimp only [WmEq]
    cases wmRawNatLit? st1.arena (st.arena.exprArg1 e) with
    | none => rfl
    | some n =>
      cases n with
      | zero => exact hw1
      | succ k =>
        dsimp only
        split
        · split
          · exact hw1
          · split
            · exact hw1
            · split
              · exact hw1
              · split
                · exact hw1
                · split
                  · exact hw1
                  · split
                    · exact hw1
                    · exact hw1
        · rfl

theorem wmIotaAfterMajor_preserves_env (fUnw fInst : Nat) (st1 : WmState) (cs : ConstSoA)
    (recHead majW recCid majorIdx rulePrefix needArgs numLvls recTop outerArgBase outerProjBase : UInt32) :
    WmEnvKept st1.wm (wmIotaAfterMajor fUnw fInst st1 cs recHead majW recCid majorIdx rulePrefix
      needArgs numLvls recTop outerArgBase outerProjBase).1.wm := by
  unfold wmIotaAfterMajor
  have h2 := wmNatLitToCtor_wm st1 majW
  rcases hnc : wmNatLitToCtor st1 majW with ⟨st2, majPrep⟩
  rw [hnc] at h2
  dsimp only
  refine ite_elim (P := WmEK st1.wm) (fun _ => by change WmEnvKept st1.wm st2.wm; rw [h2]; exact .refl _) (fun _ => ?_)
  have hu := unwindAppToStackLoop_envFields st2.arena fUnw st2.wm majPrep
  rcases hru : unwindAppToStackLoop st2.arena fUnw st2.wm majPrep with ⟨wm1, cHead, okU⟩
  rw [hru, h2] at hu
  have he1 : WmEnvKept st1.wm wm1 := wmEnvKept_of_fields hu.1 hu.2.1 hu.2.2
  dsimp only
  refine ite_elim (P := WmEK st1.wm) (fun _ => he1)
    (fun _ => ite_elim (P := WmEK st1.wm) (fun _ => he1)
      (fun _ => ite_elim (P := WmEK st1.wm) (fun _ => he1) (fun _ => ?_)))
  refine ite_elim (P := WmEK st1.wm) (fun _ => he1)
    (fun _ => ite_elim (P := WmEK st1.wm) (fun _ => he1)
      (fun _ => ite_elim (P := WmEK st1.wm) (fun _ => he1)
        (fun _ => ite_elim (P := WmEK st1.wm) (fun _ => he1) (fun _ => ?_))))
  refine he1.trans ?_
  have h := wmIotaAfterCtor_envKept fInst
    ({ st2 with wm := wm1 }.noteReadLim (cs.declLimitAt (st2.arena.exprArg0 cHead) + 1))
    cs recHead cHead majPrep recCid (st2.arena.exprArg0 cHead) majorIdx rulePrefix needArgs numLvls
    (cmetaNumLvls (cs.meta0At (st2.arena.exprArg0 cHead))) recTop st2.wm.argSp (wm1.argSp - st2.wm.argSp)
    ((st2.arena.env.recRules.ctorParams.getD (findRecRuleLoop st2.arena.env.recRules (st2.arena.exprArg0 cHead) (recRulesCount (cs.aux1At recCid)) (recRulesStart (cs.aux1At recCid))).toNat 0) ||| 0)
    ((st2.arena.env.recRules.nfields.getD (findRecRuleLoop st2.arena.env.recRules (st2.arena.exprArg0 cHead) (recRulesCount (cs.aux1At recCid)) (recRulesStart (cs.aux1At recCid))).toNat 0) ||| 0)
    ((st2.arena.env.recRules.flags.getD (findRecRuleLoop st2.arena.env.recRules (st2.arena.exprArg0 cHead) (recRulesCount (cs.aux1At recCid)) (recRulesStart (cs.aux1At recCid))).toNat 0) ||| 0)
    ((st2.arena.env.recRules.rhs.getD (findRecRuleLoop st2.arena.env.recRules (st2.arena.exprArg0 cHead) (recRulesCount (cs.aux1At recCid)) (recRulesStart (cs.aux1At recCid))).toNat nullHandle) ||| 0)
    outerArgBase outerProjBase (numLvls.toNat - (cmetaNumLvls (cs.meta0At (st2.arena.exprArg0 cHead))).toNat)
  rwa [wmNoteReadLim_wm] at h

private theorem wmMutual_envKept : ∀ fuel : Nat,
    (∀ st h n, WmEK st.wm (wmNatLit fuel st h n)) ∧
    (∀ st h n ab pb, WmEK st.wm (wmIota fuel st h n ab pb)) ∧
    (∀ az st c ab pb, WmEK st.wm (wmFinishStuck fuel az st c ab pb)) ∧
    (∀ dd az st c ab pb, WmEK st.wm (wmRunLoop fuel dd az st c ab pb))
  | 0 => ⟨fun _ _ _ => by rw [wmNatLit_zero]; exact .refl _,
          fun _ _ _ _ _ => by rw [wmIota_zero]; exact .refl _,
          fun _ _ _ _ _ => by rw [wmFinishStuck_zero]; exact .refl _,
          fun _ _ _ _ _ _ => by rw [wmRunLoop_zero]; exact .refl _⟩
  | fuel + 1 => by
    obtain ⟨ihNat, ihIota, ihFin, ihRun⟩ := wmMutual_envKept fuel
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro st h n
      have hArgEK : ∀ (st0 : WmState) (arg aSp0 pSp0 : UInt32),
          WmEK st0.wm (wmNatArgEval fuel st0 arg aSp0 pSp0) := by
        intro st0 arg aSp0 pSp0
        unfold wmNatArgEval
        cases wmRawNatLit? st0.arena arg with
        | some _ => exact .refl _
        | none =>
          dsimp only
          cases (st0.rawWhnfC.getHit arg st0.curEpoch st0.taskLimit st0.taskCaps).isHit with
          | true => simp only [↓reduceIte]; change WmEnvKept st0.wm (st0.noteReadLim _).wm; rw [wmNoteReadLim_wm]; exact .refl _
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rcases hr0 : wmRunLoop fuel true true { st0 with maxReadLim := (0 : UInt32) } arg aSp0 pSp0 with ⟨stR, r0⟩
            have h1 : WmEnvKept st0.wm stR.wm := by have := ihRun true true { st0 with maxReadLim := (0 : UInt32) } arg aSp0 pSp0; rwa [hr0] at this
            dsimp only [Prod.fst, Prod.snd, wmNatRunFinish]
            cases r0 <;> exact h1
      rw [wmNatLit_succ]
      refine ite_elim (fun _ => .refl _) (fun _ => ?_)
      refine ite_elim (fun _ => ?_) (fun _ => ?_)
      · refine ite_elim (fun _ => .refl _) (fun _ => ?_)
        have h1 := hArgEK st (st.wm.argAt (st.wm.argSp - 1)) st.wm.argSp st.wm.projSp
        rcases hr0 : wmNatArgEval fuel st (st.wm.argAt (st.wm.argSp - 1)) st.wm.argSp st.wm.projSp with ⟨st1, w0⟩
        rw [hr0] at h1; dsimp only [Prod.fst, Prod.snd]
        refine ite_elim (fun _ => h1) (fun _ => ?_)
        cases wmRawNatLit? st1.arena w0 with
        | none => exact h1
        | some k =>
          dsimp only
          rcases hmk : (st1.noteReadLim (st1.arena.env.consts.declLimitAt cidNatSucc + 1)).arena.mkNatLit (k + 1)
              (st1.noteReadLim (st1.arena.env.consts.declLimitAt cidNatSucc + 1)).curEpoch with ⟨a1, res⟩
          dsimp only [Prod.fst, Prod.snd]
          refine ite_elim
            (fun _ => by change WmEnvKept st.wm (st1.noteReadLim _).wm; rwa [wmNoteReadLim_wm])
            (fun _ => by change WmEnvKept st.wm ((st1.noteReadLim _).wm.setArgSp _); dsimp only [WmArea.setArgSp]; rwa [wmNoteReadLim_wm])
      · refine ite_elim (fun _ => .refl _) (fun _ => ite_elim (fun _ => .refl _) (fun _ => ?_))
        refine ite_elim (fun _ => ?_) (fun _ => ite_elim (fun _ => ?_) (fun _ => .refl _))
        · refine ite_elim (fun _ => .refl _) (fun _ => ?_)
          have h1 := hArgEK st (st.wm.argAt (st.wm.argSp - 1)) st.wm.argSp st.wm.projSp
          rcases hr0 : wmNatArgEval fuel st (st.wm.argAt (st.wm.argSp - 1)) st.wm.argSp st.wm.projSp with ⟨st1, w0⟩
          rw [hr0] at h1; dsimp only [Prod.fst, Prod.snd]
          refine ite_elim (fun _ => h1) (fun _ => ?_)
          cases wmRawNatLit? st1.arena w0 with
          | none => exact h1
          | some k =>
            dsimp only
            have hev := wmNatOpEval_envKept (st1.noteReadLim (st1.arena.env.consts.declLimitAt (st.arena.exprArg0 h) + 1)) (st.arena.exprArg0 h) k 0
            rcases hrev : wmNatOpEval (st1.noteReadLim (st1.arena.env.consts.declLimitAt (st.arena.exprArg0 h) + 1)) (st.arena.exprArg0 h) k 0 with ⟨st3, res⟩
            rw [hrev, wmNoteReadLim_wm] at hev
            dsimp only [Prod.fst, Prod.snd]
            refine ite_elim (fun _ => h1.trans hev) (fun _ => h1.trans hev)
        · refine ite_elim (fun _ => .refl _) (fun _ => ?_)
          have h1 := hArgEK st (st.wm.argAt (st.wm.argSp - 1)) st.wm.argSp st.wm.projSp
          rcases hr0 : wmNatArgEval fuel st (st.wm.argAt (st.wm.argSp - 1)) st.wm.argSp st.wm.projSp with ⟨st1, w0⟩
          rw [hr0] at h1; dsimp only [Prod.fst, Prod.snd]
          refine ite_elim (fun _ => h1) (fun _ => ?_)
          cases wmRawNatLit? st1.arena w0 with
          | none => exact h1
          | some k1 =>
            dsimp only
            have h2 := hArgEK st1 (st.wm.argAt (st.wm.argSp - 2)) st.wm.argSp st.wm.projSp
            rcases hr1 : wmNatArgEval fuel st1 (st.wm.argAt (st.wm.argSp - 2)) st.wm.argSp st.wm.projSp with ⟨st2, w1⟩
            rw [hr1] at h2; dsimp only [Prod.fst, Prod.snd]
            refine ite_elim (fun _ => h1.trans h2) (fun _ => ?_)
            cases wmRawNatLit? st2.arena w1 with
            | none => exact h1.trans h2
            | some k2 =>
              dsimp only
              have hev := wmNatOpEval_envKept (st2.noteReadLim (st2.arena.env.consts.declLimitAt (st.arena.exprArg0 h) + 1)) (st.arena.exprArg0 h) k1 k2
              rcases hrev : wmNatOpEval (st2.noteReadLim (st2.arena.env.consts.declLimitAt (st.arena.exprArg0 h) + 1)) (st.arena.exprArg0 h) k1 k2 with ⟨st4, res⟩
              rw [hrev, wmNoteReadLim_wm] at hev
              dsimp only [Prod.fst, Prod.snd]
              refine ite_elim (fun _ => (h1.trans h2).trans hev) (fun _ => (h1.trans h2).trans hev)
    · intro st h n ab pb
      rw [wmIota_succ]
      refine ite_elim (fun _ => .refl _) (fun _ => ite_elim (fun _ => .refl _) (fun _ => ite_elim (fun _ => .refl _) (fun _ => ?_)))
      dsimp only
      let st0 := st.noteReadLim (st.arena.env.consts.declLimitAt (st.arena.exprArg0 h) + 1)
      have hw0 : st0.wm = st.wm := wmNoteReadLim_wm st _
      have htr0 : WmEnvKept st.wm st0.wm := by rw [hw0]; exact .refl _
      refine ite_elim (P := WmEK st.wm) (fun _ => ?_) (fun _ => ?_)
      · exact htr0.trans (wmIotaAfterMajor_preserves_env 1024 512 st0 st.arena.env.consts h
          (st0.wm.argAt (st0.wm.argSp - 1 - hi16 (st.arena.env.consts.aux0At (st.arena.exprArg0 h))))
          (st.arena.exprArg0 h)
          (hi16 (st.arena.env.consts.aux0At (st.arena.exprArg0 h)))
          (lo16 (st.arena.env.consts.aux0At (st.arena.exprArg0 h)))
          (hi16 (st.arena.env.consts.aux0At (st.arena.exprArg0 h)) + 1)
          (cmetaNumLvls (st.arena.env.consts.meta0At (st.arena.exprArg0 h)))
          (st0.wm.argSp - 1) ab pb)
      · refine ite_elim (P := WmEK st.wm) (fun _ => ?_) (fun _ => ?_)
        · let wHit := st0.rawWhnfC.getHit
            (st0.wm.argAt (st0.wm.argSp - 1 - hi16 (st.arena.env.consts.aux0At (st.arena.exprArg0 h))))
            st0.curEpoch st0.taskLimit st0.taskCaps
          have htr1 : WmEnvKept st.wm (st0.noteReadLim wHit.reqLim).wm := by
            rw [wmNoteReadLim_wm, hw0]; exact .refl _
          exact htr1.trans (wmIotaAfterMajor_preserves_env 1024 512 (st0.noteReadLim wHit.reqLim) st.arena.env.consts h
            wHit.val (st.arena.exprArg0 h)
            (hi16 (st.arena.env.consts.aux0At (st.arena.exprArg0 h)))
            (lo16 (st.arena.env.consts.aux0At (st.arena.exprArg0 h)))
            (hi16 (st.arena.env.consts.aux0At (st.arena.exprArg0 h)) + 1)
            (cmetaNumLvls (st.arena.env.consts.meta0At (st.arena.exprArg0 h)))
            (st0.wm.argSp - 1) ab pb)
        · have hrun := ihRun true true { st0 with maxReadLim := 0 }
              (st0.wm.argAt (st0.wm.argSp - 1 - hi16 (st.arena.env.consts.aux0At (st.arena.exprArg0 h))))
              st0.wm.argSp st0.wm.projSp
          rcases hr0 : wmRunLoop fuel true true { st0 with maxReadLim := 0 }
              (st0.wm.argAt (st0.wm.argSp - 1 - hi16 (st.arena.env.consts.aux0At (st.arena.exprArg0 h))))
              st0.wm.argSp st0.wm.projSp with ⟨st1, rMaj⟩
          rw [hr0, hw0] at hrun
          try rw [prod_casesOn_mk]
          dsimp only [Prod.fst, Prod.snd]
          cases rMaj with
          | done majW =>
            exact hrun.trans (wmIotaAfterMajor_preserves_env 1024 512
              { st1 with rawWhnfC := st1.rawWhnfC.insert _ majW st1.maxReadLim st1.taskCaps st1.curEpoch,
                         maxReadLim := u32Max st0.maxReadLim st1.maxReadLim }
              st.arena.env.consts h majW _ _ _ _ _ _ ab pb)
          | fallback => exact hrun
          | _ => exact hrun
    · intro az st cur ab pb
      rw [wmFinishStuck_succ]
      rcases hrb : rebuildArgsLoop ab st.curEpoch 1024 st.arena st.wm cur with ⟨a1, wm1, rebuilt⟩
      have h1 : WmEnvKept st.wm wm1 := by
        have hf := rebuildArgsLoop_envFields ab st.curEpoch 1024 st.arena st.wm cur
        rw [hrb] at hf; exact wmEnvKept_of_fields hf.1 hf.2.1 hf.2.2
      rw [prod_casesOn_mk, prod_casesOn_mk]
      refine ite_elim (fun _ => h1) (fun _ => ite_elim (fun _ => ?_) (fun _ => h1))
      let wm2 := wm1.setProjSp (wm1.projSp - (1 : UInt32))
      rcases hrp : wmProj { st with arena := a1, wm := wm2 }
          (wm1.projStruct.getD (wm1.projSp - 1).toNat 0 ||| 0)
          ((wm1.projField.getD (wm1.projSp - 1).toNat 0 ||| 0) &&& 2147483647) rebuilt
          (wm1.projArgMark.getD (wm1.projSp - 1).toNat 0 ||| 0) pb with ⟨stP, pRes⟩
      have h2 : WmEnvKept wm1 stP.wm := by
        have := wmProj_envKept { st with arena := a1, wm := wm2 }
          (wm1.projStruct.getD (wm1.projSp - 1).toNat 0 ||| 0)
          ((wm1.projField.getD (wm1.projSp - 1).toNat 0 ||| 0) &&& 2147483647) rebuilt
          (wm1.projArgMark.getD (wm1.projSp - 1).toNat 0 ||| 0) pb
        rw [hrp] at this; exact this
      dsimp only [Prod.fst, Prod.snd]
      cases pRes with
      | done val =>
        refine ite_elim (fun _ => (h1.trans h2).trans (ihRun _ az stP val _ pb)) (fun _ => ?_)
        rcases hmp : stP.arena.mkProj (wm1.projStruct.getD (wm1.projSp - 1).toNat 0 ||| 0)
            ((wm1.projField.getD (wm1.projSp - 1).toNat 0 ||| 0) &&& 2147483647) rebuilt stP.curEpoch with ⟨a2, sp⟩
        dsimp only [Prod.fst, Prod.snd]
        refine ite_elim (fun _ => h1.trans h2) (fun _ => (h1.trans h2).trans (ihFin az { stP with arena := a2 } sp _ pb))
      | needProjCert _ _ _ _ _ _ => exact h1.trans h2
      | _ => exact h1.trans h2
    · intro dd az st cur ab pb
      rw [wmRunLoop_succ]
      refine ite_elim (fun _ => .refl _) (fun _ => ?_)
      refine ite_elim (fun _ => ?_) (fun _ => ?_)
      · rcases hp : st.wm.pushArg (st.arena.exprArg1 cur) with ⟨wm1, ok⟩
        have h1 : WmEnvKept st.wm wm1 := by
          unfold WmArea.pushArg at hp; split at hp <;> (rcases Prod.mk.inj hp with ⟨rfl, _⟩; exact .refl _)
        rw [prod_casesOn_mk]; refine ite_elim (fun _ => h1) (fun _ => h1.trans (ihRun dd az { st with wm := wm1 } (st.arena.exprArg0 cur) ab pb))
      refine ite_elim (fun _ => ?_) (fun _ => ?_)
      · refine ite_elim (fun _ => .refl _) (fun _ => ?_)
        rcases hp : st.wm.pushProj (st.arena.exprArg0 cur)
            ((st.arena.extra0At (st.arena.exprArg1 cur)) ||| (if dd = true then (2147483648 : UInt32) else (0 : UInt32))) ab with ⟨wm1, ok⟩
        have h1 : WmEnvKept st.wm wm1 := by
          unfold WmArea.pushProj at hp; split at hp <;> (rcases Prod.mk.inj hp with ⟨rfl, _⟩; exact .refl _)
        rw [prod_casesOn_mk]; refine ite_elim (fun _ => h1) (fun _ => h1.trans (ihRun dd az { st with wm := wm1 } (st.arena.extra1At (st.arena.exprArg1 cur)) wm1.argSp pb))
      refine ite_elim (fun _ => ?_) (fun _ => ?_)
      · rcases hrz : wmZeta st cur az 1024 with ⟨st1, rZ⟩
        have h1 : WmEnvKept st.wm st1.wm := by have := wmZeta_envKept st cur az 1024; rwa [hrz] at this
        rw [prod_casesOn_mk]; cases rZ with
        | done red => exact h1.trans (ihRun dd az st1 red ab pb)
        | _ => exact h1
      refine ite_elim (fun _ => ?_) (fun _ => ?_)
      · rcases hrb : wmBetaSpine st cur ab pb 1024 with ⟨st1, rB⟩
        have h1 : WmEnvKept st.wm st1.wm := by have := wmBetaSpine_envKept st cur ab pb 1024; rwa [hrb] at this
        rw [prod_casesOn_mk]; cases rB with
        | done red => exact h1.trans (ihRun dd az st1 red ab pb)
        | _ => exact h1
      refine ite_elim (fun _ => ?_) (fun _ => ihFin az st cur ab pb)
      · rcases hrn : (if (st.wm.argSp - ab != 0) = true then wmNatLit fuel st cur (st.wm.argSp - ab) else (st, notFound32)) with ⟨stN, nRes⟩
        have h1 : WmEnvKept st.wm stN.wm := by
          have : WmEK st.wm (if (st.wm.argSp - ab != 0) = true then wmNatLit fuel st cur (st.wm.argSp - ab) else (st, notFound32)) :=
            ite_elim (fun _ => ihNat st cur (st.wm.argSp - ab)) (fun _ => .refl _)
          rwa [hrn] at this
        rw [prod_casesOn_mk]; refine ite_elim (fun _ => h1) (fun _ => ?_)
        refine ite_elim (fun _ => h1.trans (ihRun dd az stN nRes ab pb)) (fun _ => ?_)
        rcases hri : (if (cmetaKind (stN.arena.env.consts.meta0At (stN.arena.exprArg0 cur)) == ckindRec && st.wm.argSp - ab != 0) = true then wmIota fuel stN cur (st.wm.argSp - ab) ab pb else (stN, .done nullHandle)) with ⟨stI, iRes⟩
        have h2 : WmEnvKept stN.wm stI.wm := by
          have : WmEK stN.wm (if (cmetaKind (stN.arena.env.consts.meta0At (stN.arena.exprArg0 cur)) == ckindRec && st.wm.argSp - ab != 0) = true then wmIota fuel stN cur (st.wm.argSp - ab) ab pb else (stN, .done nullHandle)) :=
            ite_elim (fun _ => ihIota stN cur (st.wm.argSp - ab) ab pb) (fun _ => .refl _)
          rwa [hri] at this
        rw [prod_casesOn_mk]; cases iRes with
        | done rIota =>
          refine ite_elim (fun _ => (h1.trans h2).trans (ihRun dd az stI rIota ab pb)) (fun _ => ?_)
          rcases hrd : (if dd = true then wmDelta stI cur 1024 else (stI, notFound32)) with ⟨stD, dRes⟩
          have h3 : WmEnvKept stI.wm stD.wm := by
            have : WmEK stI.wm (if dd = true then wmDelta stI cur 1024 else (stI, notFound32)) :=
              ite_elim (fun _ => wmDelta_envKept stI cur 1024) (fun _ => .refl _)
            rwa [hrd] at this
          rw [prod_casesOn_mk]; refine ite_elim (fun _ => (h1.trans h2).trans h3) (fun _ => ?_)
          refine ite_elim (fun _ => ((h1.trans h2).trans h3).trans (ihRun dd az stD dRes ab pb))
            (fun _ => ((h1.trans h2).trans h3).trans (ihFin az stD cur ab pb))
        | _ => exact h1.trans h2

/-- Unconditional LIFO preservation of `WmArea.envExprs`, `envSp`, and `envCap` across `wmFinishStuck`. -/
theorem wmFinishStuck_preserves_env (fuel : Nat) (allowZeta : Bool) (st : WmState)
    (cur argBase projBase : UInt32) :
    WmEnvKept st.wm (wmFinishStuck fuel allowZeta st cur argBase projBase).1.wm :=
  (wmMutual_envKept fuel).2.2.1 allowZeta st cur argBase projBase

/-- Unconditional LIFO preservation of `WmArea.envExprs`, `envSp`, and `envCap` across `wmRunLoop`. -/
theorem wmRunLoop_preserves_env (fuel : Nat) (doDelta allowZeta : Bool) (st : WmState)
    (cur argBase projBase : UInt32) :
    WmEnvKept st.wm (wmRunLoop fuel doDelta allowZeta st cur argBase projBase).1.wm :=
  (wmMutual_envKept fuel).2.2.2 doDelta allowZeta st cur argBase projBase


end Ix.ConIx.Verify
