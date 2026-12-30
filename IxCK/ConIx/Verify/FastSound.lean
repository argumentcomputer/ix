module

public import IxCK.ConIx.Verify.FastSoundStep1
import all IxCK.ConIx.Verify.MachineRedLvls
import all IxCK.ConIx.Verify.MachineRed
import all IxCK.ConIx.Verify.FastSoundBase
import all IxCK.ConIx.Verify.FastSoundStep1
import all IxCK.Kernel.PropWhen

public section

set_option autoImplicit false

namespace Ix.ConIx.Verify

open Ix.ConIx
open Ix.ConIx.ScopedFVarTable (OccFVarExpr renFVarExpr)
open Ix.Kernel (Env Expr Key Level LevelParam Literal BinderMeta ConstantInfo ConstantVal
  RecRule ProjEntry PropWhen EnvExt StoreClosed unfoldDefinition natLitSupported
  strLitSupported natOpStored natOpResult natLitToConstructor strLitToConstructor rawNatLit?
  piResidual recFireComparands isProofFast isUnitLikeTy typeSortPW
  natName natZeroName natSuccName natAddName stringName stringOfListName
  listNilName listConsName charName charOfNatName punitName)
open Ix.Kernel.Rules (Grade FireSem Annot Infer Red DefEq Certs DefEqList
  natAddTyOk natOffsetOf natOffsetAdd natOffsetStep)

private local instance (priority := high) : BEq UInt8 := ⟨beqU8⟩
private local instance (priority := high) : BEq UInt32 := ⟨beqU32⟩
private local instance (priority := high) : BEq UInt64 := ⟨beqU64⟩
private local instance (priority := high) : BEq Nat := ⟨Nat.beq⟩
private local instance (priority := high) : BEq Bool := ⟨beqBool⟩

private theorem withUnwindApp_eq_fs2 (w : ConIxWorker) (fuel : Nat) (e : ExprId) :
    w.withUnwindApp fuel e =
      Prod.casesOn (unwindAppToStackLoop w.arena fuel w.wm e) fun wm1 p2 =>
        Prod.casesOn p2 fun hd ok => ({ w with wm := wm1 }, hd, ok) := by
  cases w; rfl

private theorem withPushEnv_eq_fs2 (w : ConIxWorker) (arg : ExprId) :
    w.withPushEnv arg =
      Prod.casesOn (w.wm.pushEnv arg) fun wm1 ok => ({ w with wm := wm1 }, ok) := by
  cases w; rfl

private theorem withMkConst0_eq_fs2 (w : ConIxWorker) (cid : ConstId) :
    w.withMkConst0 cid =
      Prod.casesOn (w.arena.mkConst0 cid w.curEpoch) fun ar1 id => ({ w with arena := ar1 }, id) := by
  cases w; rfl

private theorem withMkNatLit_eq_fs2 (w : ConIxWorker) (n : Nat) :
    w.withMkNatLit n =
      Prod.casesOn (w.arena.mkNatLit n w.curEpoch) fun ar1 id => ({ w with arena := ar1 }, id) := by
  cases w; rfl

private theorem withMkLvlSuccSort_eq_fs2 (w : ConIxWorker) (u : LevelId) :
    w.withMkLvlSuccSort u =
      Prod.casesOn (w.arena.mkLvlSucc u w.curEpoch) fun ar1 su =>
        if isSentinel32 su = true then ({ w with arena := ar1 }, fallbackSentinel32)
        else Prod.casesOn (ar1.mkSort su w.curEpoch) fun ar2 res => ({ w with arena := ar2 }, res) := by
  cases w; rfl

private theorem withMkLvlIMaxSort_eq_fs2 (w : ConIxWorker) (u v : LevelId) :
    w.withMkLvlIMaxSort u v =
      Prod.casesOn (w.arena.mkLvlIMax u v w.curEpoch) fun ar1 im =>
        if isSentinel32 im = true then ({ w with arena := ar1 }, fallbackSentinel32)
        else Prod.casesOn (ar1.mkSort im w.curEpoch) fun ar2 res => ({ w with arena := ar2 }, res) := by
  cases w; rfl

private theorem withAbstractForallE_eq_fs2 (w : ConIxWorker) (fvId : UInt32) (wmFuel : Nat)
    (dom body pw : ExprId) :
    w.withAbstractForallE fvId wmFuel dom body pw =
      Prod.casesOn (wmAbstract1 fvId w.curEpoch wmFuel w.arena (0 : UInt32) body) fun ar1 bAbs =>
        if isSentinel32 bAbs = true then ({ w with arena := ar1 }, fallbackSentinel32)
        else Prod.casesOn (ar1.mkForallE dom bAbs pw w.curEpoch) fun ar2 res => ({ w with arena := ar2 }, res) := by
  cases w; rfl

private theorem withWmInst1_eq_fs2 (w : ConIxWorker) (wmFuel : Nat) (body val : ExprId) :
    w.withWmInst1 wmFuel body val =
      Prod.casesOn (wmInst1 wmFuel w.arena w.wm body val w.curEpoch) fun ar1 p2 =>
        Prod.casesOn p2 fun wm1 b => ({ w with arena := ar1, wm := wm1 }, b) := by
  cases w; rfl

private theorem withOpenBinderInst1_eq_fs2 (w : ConIxWorker) (wmFuel : Nat) (dom body : ExprId)
    (domIsProp : Bool) :
    w.withOpenBinderInst1 wmFuel dom body domIsProp =
      Prod.casesOn (w.fvars.openBinder w.arena dom w.curEpoch domIsProp) fun fv1 openRes =>
        if isSentinel32 openRes.fvarExpr = true then
          ({ w with arena := openRes.arena, fvars := fv1 }, (0 : UInt32), fallbackSentinel32)
        else
          Prod.casesOn (wmInst1 wmFuel openRes.arena w.wm body openRes.fvarExpr w.curEpoch) fun ar2 p2 =>
            Prod.casesOn p2 fun wm2 bodyOpen =>
              if isSentinel32 bodyOpen = true then
                ({ w with arena := ar2, wm := wm2, fvars := fv1.closeBinder }, (0 : UInt32), fallbackSentinel32)
              else
                ({ w with arena := ar2, wm := wm2, fvars := fv1 }, openRes.fvarId, bodyOpen) := by
  cases w; rfl

private theorem withOpenBinderInst2_eq_fs2 (w : ConIxWorker) (wmFuel : Nat) (dom bodyA bodyB : ExprId) :
    w.withOpenBinderInst2 wmFuel dom bodyA bodyB =
      Prod.casesOn (w.fvars.openBinder w.arena dom w.curEpoch false) fun fv1 openRes =>
        if isSentinel32 openRes.fvarExpr = true then
          ({ w with arena := openRes.arena, fvars := fv1 }, fallbackSentinel32, fallbackSentinel32)
        else
          Prod.casesOn (wmInst1 wmFuel openRes.arena w.wm bodyA openRes.fvarExpr w.curEpoch) fun ar1 p1 =>
            Prod.casesOn p1 fun wm1 b1 =>
              Prod.casesOn (if isSentinel32 b1 = true then (ar1, wm1, fallbackSentinel32)
                            else wmInst1 wmFuel ar1 wm1 bodyB openRes.fvarExpr w.curEpoch) fun ar2 p2 =>
                Prod.casesOn p2 fun wm2 b2 =>
                  if isSentinel32 b2 = true then
                    ({ w with arena := ar2, wm := wm2, fvars := fv1.closeBinder }, b1, fallbackSentinel32)
                  else
                    ({ w with arena := ar2, wm := wm2, fvars := fv1 }, b1, b2) := by
  cases w; rfl

private theorem runConstLvlsIsEquivSelf_eq_fs2 (w : ConIxWorker) (h1 h2 : ExprId) :
    w.runConstLvlsIsEquivSelf h1 h2 = w.runConstLvlsIsEquiv w.wm h1 h2 := by
  cases w; rfl

/-! ### 5.4 Batch B3 Step Proofs (`defEqCoreKhm`, `defEqStuckKhm`, `inferKhm`, `inferSpineWalkKhm`, `inferCoreKhm`, `fastMutual_sound`) -/

private theorem defEqCoreKhm_binder {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel)
    {w : ConIxWorker} {a b dom1 dom2 : ExprId}
    {Dom1 Body1 Dom2 Body2 : Expr .anon} {mb1 mb2 : BinderMeta} (isLam : Bool)
    (hw : WorkerInv envAt w)
    (hALive : LiveExprHandle w.arena a) (hBLive : LiveExprHandle w.arena b)
    (hD1 : ExprDenotes w.arena dom1 Dom1)
    (hB1 : ExprDenotes w.arena (w.arena.exprArg1 a) Body1)
    (hD2 : ExprDenotes w.arena dom2 Dom2)
    (hB2 : ExprDenotes w.arena (w.arena.exprArg1 b) Body2)
    (hm1 : mb1 = { pw := decodePwCode8 (w.arena.exprPwCode a) })
    (hm2 : mb2 = { pw := decodePwCode8 (w.arena.exprPwCode b) })
    (hActA : ActiveExpr w.fvars (if isLam then .lam Dom1 Body1 mb1 else .forallE Dom1 Body1 mb1))
    (hActB : ActiveExpr w.fvars (if isLam then .lam Dom2 Body2 mb2 else .forallE Dom2 Body2 mb2)) :
    DefEqKhmPost envAt w
      (if isLam then .lam Dom1 Body1 mb1 else .forallE Dom1 Body1 mb1)
      (if isLam then .lam Dom2 Body2 mb2 else .forallE Dom2 Body2 mb2)
      (if (!pwCodeValid (w.arena.exprPwCode a) || w.arena.exprPwCode a != w.arena.exprPwCode b) = true then
        (w, fallbackVerdict32)
       else
        whnfResumeLoop.match_6 (fun _ => ConIxWorker × UInt32) (defEqKhm fuel w dom1 dom2) fun w1 okDom =>
          if (okDom != acceptVerdict32) = true then (w1, fallbackVerdict32)
          else
            let bodyA := w1.arena.exprArg1 a
            let bodyB := w1.arena.exprArg1 b
            tryFunEtaKhm.match_1 (fun _ => ConIxWorker × UInt32)
              (w1.withOpenBinderInst2 1024 dom2 bodyA bodyB) fun w1o b1 b2 =>
              if isSentinel32 b2 = true then (w1o, fallbackVerdict32)
              else
                whnfResumeLoop.match_6 (fun _ => ConIxWorker × UInt32)
                  (defEqKhm fuel w1o b1 b2)
                  fun w2 okBody => ({ w2 with fvars := w2.fvars.closeBinder }, okBody)) := by
  let A := if isLam then Expr.lam Dom1 Body1 mb1 else .forallE Dom1 Body1 mb1
  let B := if isLam then Expr.lam Dom2 Body2 mb2 else .forallE Dom2 Body2 mb2
  have hAct1 : ActiveExpr w.fvars Dom1 ∧ ActiveExpr w.fvars Body1 := by
    cases isLam <;> exact hActA
  have hAct2 : ActiveExpr w.fvars Dom2 ∧ ActiveExpr w.fvars Body2 := by
    cases isLam <;> exact hActB
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B)
    (fun _ => ⟨WorkerPostBase.refl hw, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hpwChk => ?_)
  have ⟨_, hpwNe⟩ := Bool.or_eq_false_iff.mp hpwChk
  have hpwEq : w.arena.exprPwCode a = w.arena.exprPwCode b := by
    cases hb : (w.arena.exprPwCode a == w.arena.exprPwCode b) with
    | true => exact (beqU32_eq_true _ _).mp hb
    | false =>
      have : (w.arena.exprPwCode a != w.arena.exprPwCode b) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
      rw [this] at hpwNe; exact Bool.noConfusion hpwNe
  have hDom := ih.hDefEq w dom1 dom2 Dom1 Dom2 hw hD1 hD2 hAct1.1 hAct2.1
  rcases hrDom : defEqKhm fuel w dom1 dom2 with ⟨w1, okDom⟩
  rw [hrDom] at hDom
  delta whnfResumeLoop.match_6; rw [prod_casesOn_mk_fs]
  obtain ⟨hpb1, hDomOk⟩ := hDom
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B)
    (fun _ => ⟨hpb1, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hokD => ?_)
  have hokDT : okDom = acceptVerdict32 := by
    cases hb : (okDom == acceptVerdict32) with
    | true => exact (beqU32_eq_true _ _).mp hb
    | false =>
      have : (okDom != acceptVerdict32) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
      rw [this] at hokD; exact Bool.noConfusion hokD
  extract_lets bodyA bodyB
  rw [withOpenBinderInst2_eq_fs2]
  have hOpen := openBinder_spec (isPrf := false) hpb1.inv'.arenaInv hpb1.inv'.fvarValid
    hpb1.inv'.fvarChain hpb1.inv'.fvarEntries (hD2.mono hpb1.arenaExt) (fun h => Bool.noConfusion h)
  rcases hrOp : w1.fvars.openBinder w1.arena dom2 w1.curEpoch false with ⟨fv1, openRes⟩
  rw [hrOp] at hOpen
  rw [prod_casesOn_mk_fs]
  obtain ⟨hextOp, hiOp, hfvExtOp, hsvOp, hacOp, hentOp, hFailOp, hOkOp⟩ := hOpen
  cases hSensOp : isSentinel32 openRes.fvarExpr with
  | true =>
    rw [ite_true_fs]; delta tryFunEtaKhm.match_1
    simp (config := { zeta := false, zetaDelta := false, iota := false, proj := false, decide := false }) only [prod_casesOn_mk_fs, isSentinel32_fallback_fs]
    have hfvEq := hFailOp hSensOp
    have hpbOp : WorkerPostBase envAt w1 { w1 with arena := openRes.arena, fvars := fv1 } :=
      ⟨hextOp, (hpb1.inv'.withArena hextOp hiOp).withFVars hfvExtOp hsvOp hacOp hentOp,
       hfvEq ▸ FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
       rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, WmEnvKept.refl _⟩
    exact ⟨hpb1.trans hpbOp, fun h => absurd h acceptVerdict_ne_fallback_fs⟩
  | false =>
    rw [ite_false_fs]
    obtain ⟨hadOp, hstkOldOp, hstkTopOp, _, _, hltOp, hcdOp, hfvExprD, hsaClose⟩ := hOkOp hSensOp
    have ha1Eq : w1.arena.exprArg1 a = w.arena.exprArg1 a := hpb1.arenaExt.exprArg1_eq hALive
    have hb1Eq : w1.arena.exprArg1 b = w.arena.exprArg1 b := hpb1.arenaExt.exprArg1_eq hBLive
    have hB1Op : ExprDenotes openRes.arena bodyA Body1 := by
      dsimp only [bodyA]; rw [ha1Eq]; exact (hB1.mono hpb1.arenaExt).mono hextOp
    have hB2Op : ExprDenotes openRes.arena bodyB Body2 := by
      dsimp only [bodyB]; rw [hb1Eq]; exact (hB2.mono hpb1.arenaExt).mono hextOp
    have hi1 := wmInst1_sound 1024 openRes.arena w1.wm bodyA openRes.fvarExpr w1.curEpoch
      hiOp hpb1.inv'.wmWF hB1Op hfvExprD (by decide)
    rcases hri1 : wmInst1 1024 openRes.arena w1.wm bodyA openRes.fvarExpr w1.curEpoch with ⟨ar1, wm1, b1⟩
    rw [hri1] at hi1
    simp (config := { zeta := false, zetaDelta := false, iota := false, proj := false, decide := false }) only [prod_casesOn_mk_fs]
    obtain ⟨hext1, hiA1, hwm1, haS1, haSp1, haC1, heSp1, heC1, heK1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, _, _, _, hb1Ok⟩ := hi1
    have hPair2 : ∃ ar2 wm2 b2,
        (if isSentinel32 b1 = true then (ar1, wm1, fallbackSentinel32)
         else wmInst1 1024 ar1 wm1 bodyB openRes.fvarExpr w1.curEpoch) = (ar2, wm2, b2) ∧
        ArenaExt ar1 ar2 ∧ ArenaInv ar2 ∧ wm2.WellFormed ∧
        wm2.argStack = wm1.argStack ∧ wm2.argSp = wm1.argSp ∧ wm2.argCap = wm1.argCap ∧
        WmEnvKept wm1 wm2 ∧
        wm2.projStruct = wm1.projStruct ∧ wm2.projField = wm1.projField ∧ wm2.projArgMark = wm1.projArgMark ∧
        wm2.projSp = wm1.projSp ∧ wm2.projCap = wm1.projCap ∧
        (isSentinel32 b2 = false → isSentinel32 b1 = false ∧
          ExprDenotes ar2 b2 (Body2.instantiate1 (.fvar openRes.fvarId.toNat Dom2) 0) ∧
          zeta (Body2.instantiate1 (.fvar openRes.fvarId.toNat Dom2) 0) =
            (zeta Body2).instantiate1 (.fvar openRes.fvarId.toNat (zeta Dom2)) 0) := by
      cases hsb1 : isSentinel32 b1 with
      | true =>
        exact ⟨ar1, wm1, fallbackSentinel32, rfl, ArenaExt.refl _, hiA1, hwm1, rfl, rfl, rfl,
               WmEnvKept.refl _, rfl, rfl, rfl, rfl, rfl,
               fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
      | false =>
        rw [ite_false_fs]
        have hi2 := wmInst1_sound 1024 ar1 wm1 bodyB openRes.fvarExpr w1.curEpoch
          hiA1 hwm1 (hB2Op.mono hext1) (hfvExprD.mono hext1) (by decide)
        rcases hri2 : wmInst1 1024 ar1 wm1 bodyB openRes.fvarExpr w1.curEpoch with ⟨ar2, wm2, b2⟩
        rw [hri2] at hi2
        obtain ⟨hext2, hiA2, hwm2, haS2, haSp2, haC2, heSp2, heC2, heK2, hpSt2, hpFd2, hpMk2, hpSp2, hpC2, _, _, _, hb2Ok⟩ := hi2
        exact ⟨ar2, wm2, b2, rfl, hext2, hiA2, hwm2, haS2, haSp2, haC2, ⟨heSp2, heC2, heK2⟩,
               hpSt2, hpFd2, hpMk2, hpSp2, hpC2, fun hns2 =>
               ⟨rfl, hb2Ok hns2, wmInst1_zeta_eq hiA1 (hB2Op.mono hext1) (hfvExprD.mono hext1) (by rw [hri2]; exact hns2)⟩⟩
    obtain ⟨ar2, wm2, b2, hr2, hext2, hiA2, hwm2, haS2, haSp2, haC2, hEnv2, hpSt2, hpFd2, hpMk2, hpSp2, hpC2, hb2Ok⟩ := hPair2
    rw [hr2]
    simp (config := { zeta := false, zetaDelta := false, iota := false, proj := false, decide := false }) only [prod_casesOn_mk_fs]
    have hext12 : ArenaExt w1.arena ar2 := (hextOp.trans hext1).trans hext2
    have hEnv12 : WmEnvKept w1.wm wm2 := WmEnvKept.trans ⟨heSp1, heC1, heK1⟩ hEnv2
    have ⟨hsvCl, hacCl, hentCl, hfvCl⟩ := closeBinder_spec hsvOp hacOp (hentOp.mono (hext1.trans hext2))
    cases hsb2 : isSentinel32 b2 with
    | true =>
      rw [ite_true_fs]; delta tryFunEtaKhm.match_1
      simp (config := { zeta := false, zetaDelta := false, iota := false, proj := false, decide := false }) only [prod_casesOn_mk_fs, isSentinel32_fallback_fs]
      have hwFail : WorkerInv envAt { w1 with arena := ar2, wm := wm2, fvars := fv1.closeBinder } :=
        (hpb1.inv'.withArenaWm hext12 hiA2 hwm2).withFVars (hfvExtOp.trans hfvCl) hsvCl hacCl hentCl
      exact ⟨hpb1.trans ⟨hext12, hwFail, hsaClose, rfl, rfl, rfl, Nat.le_refl _,
               haSp2.trans haSp1, haC2.trans haC1,
               fun _ _ => by unfold WmArea.argAt; rw [haS2, haS1],
               hpSp2.trans hpSp1, hpC2.trans hpC1,
               fun _ _ => by rw [hpSt2, hpFd2, hpMk2, hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩,
               hEnv12⟩,
             fun h => absurd h acceptVerdict_ne_fallback_fs⟩
    | false =>
      rw [ite_false_fs]; delta tryFunEtaKhm.match_1
      simp (config := { zeta := false, zetaDelta := false, iota := false, proj := false, decide := false }) only [prod_casesOn_mk_fs, hsb2, ite_false_fs]
      obtain ⟨hns1, hB2D, hZeta2⟩ := hb2Ok hsb2
      have hB1D := (hb1Ok hns1).mono hext2
      have hZeta1 : zeta (Body1.instantiate1 (.fvar openRes.fvarId.toNat Dom2) 0) =
          (zeta Body1).instantiate1 (.fvar openRes.fvarId.toNat (zeta Dom2)) 0 :=
        wmInst1_zeta_eq hiOp hB1Op hfvExprD (by rw [hri1]; exact hns1)
      have ⟨hActB1Op, hRCB1Op⟩ := renCanon_open_binder hpb1.inv'.fvarValid hsvOp hpb1.inv'.fvarChain hacOp
        hfvExtOp hadOp hstkOldOp hstkTopOp hltOp hcdOp
        ((hpb1.activeExpr_iff Dom2).mpr hAct2.1) ((hpb1.activeExpr_iff Body1).mpr hAct1.2)
      have ⟨hActB2Op, hRCB2Op⟩ := renCanon_open_binder hpb1.inv'.fvarValid hsvOp hpb1.inv'.fvarChain hacOp
        hfvExtOp hadOp hstkOldOp hstkTopOp hltOp hcdOp
        ((hpb1.activeExpr_iff Dom2).mpr hAct2.1) ((hpb1.activeExpr_iff Body2).mpr hAct2.2)
      let wOp := { w1 with arena := ar2, wm := wm2, fvars := fv1 }
      have hwOp : WorkerInv envAt wOp :=
        (hpb1.inv'.withArenaWm hext12 hiA2 hwm2).withFVars hfvExtOp hsvOp hacOp (hentOp.mono (hext1.trans hext2))
      have hBody := ih.hDefEq wOp b1 b2
        (Body1.instantiate1 (.fvar openRes.fvarId.toNat Dom2) 0)
        (Body2.instantiate1 (.fvar openRes.fvarId.toNat Dom2) 0)
        hwOp hB1D hB2D hActB1Op hActB2Op
      rcases hrBody : defEqKhm fuel wOp b1 b2 with ⟨w2, okBody⟩
      rw [hrBody] at hBody
      rw [prod_casesOn_mk_fs]
      obtain ⟨hpb2, hBodyOk⟩ := hBody
      have ⟨hsvCl2, hacCl2, hentCl2, hfvCl2⟩ := closeBinder_spec hpb2.inv'.fvarValid hpb2.inv'.fvarChain hpb2.inv'.fvarEntries
      have hsaClose2 : FVarSameActive w1.fvars w2.fvars.closeBinder := by
        have h1 : FVarSameActive fv1.closeBinder w2.fvars.closeBinder := by
          obtain ⟨hextF, hadF, hstkF⟩ := hpb2.fvarSame
          unfold ScopedFVarTable.closeBinder
          have hne1 : (fv1.activeDepth == (0 : UInt32)) = false := by
            cases hb : (fv1.activeDepth == (0 : UInt32)) with
            | false => rfl
            | true =>
              have h0 : (0 : UInt32).toNat = 0 := rfl
              have := congrArg UInt32.toNat ((beqU32_eq_true _ _).mp hb); omega
          have hne2 : (w2.fvars.activeDepth == (0 : UInt32)) = false := by rw [hadF]; exact hne1
          rw [hne1, hne2, ite_false_fs, ite_false_fs]
          refine ⟨⟨hextF.maxFVars_eq, hextF.activeCap_eq, hextF.nextFVar_le, hextF.parent_agree⟩,
                  by dsimp only; rw [hadF], fun m hm => ?_⟩
          have h1n : (1 : UInt32).toNat = 1 := rfl
          have hsub : (fv1.activeDepth - (1 : UInt32)).toNat = w1.fvars.activeDepth.toNat := by
            rw [u32_sub_toNat_fs (by show 1 ≤ fv1.activeDepth.toNat; omega), hadOp]; omega
          have hm' : m < wOp.fvars.activeDepth.toNat := by
            change m < (fv1.activeDepth - (1 : UInt32)).toNat at hm
            change m < fv1.activeDepth.toNat; omega
          exact hstkF m hm'
        exact hsaClose.trans h1
      have hpb12 : WorkerPostBase envAt w1 { w2 with fvars := w2.fvars.closeBinder } :=
        ⟨hext12.trans hpb2.arenaExt, hpb2.inv'.withFVars hfvCl2 hsvCl2 hacCl2 hentCl2, hsaClose2,
         hpb2.epEq, hpb2.tlEq, hpb2.tcEq, hpb2.mrLe,
         hpb2.argSpEq.trans (haSp2.trans haSp1), hpb2.argCapEq.trans (haC2.trans haC1),
         fun idx hidx => (hpb2.argKept idx (by change idx.toNat < wm2.argSp.toNat; rw [haSp2, haSp1]; exact hidx)).trans
           (by unfold WmArea.argAt; rw [haS2, haS1]),
         hpb2.projSpEq.trans (hpSp2.trans hpSp1), hpb2.projCapEq.trans (hpC2.trans hpC1),
         fun idx hidx => by
           have ⟨p1, p2, p3⟩ := hpb2.projKept idx (by change idx < wm2.projSp.toNat; rw [hpSp2, hpSp1]; exact hidx)
           rw [p1, p2, p3]; change wm2.projStruct.getD idx 0 = _ ∧ _ ∧ _
           rw [hpSt2, hpFd2, hpMk2, hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩,
         hEnv12.trans hpb2.envKept⟩
      refine ⟨hpb1.trans hpb12, fun hacc lim caps hlim hcomp hcs => ?_⟩
      have hDEdom := hDomOk hokDT lim caps (Nat.le_trans hpb2.mrLe hlim) hcomp hcs
      have hDEbod := hBodyOk hacc lim caps hlim (hpb1.tcEq ▸ hcomp) ((hpb1.arenaExt.trans hext12).env_eq_get ▸ hcs)
      rw [hpb2.activeDepth_eq, hadOp, hpb2.renCanon_eq hwOp hActB1Op, hpb2.renCanon_eq hwOp hActB2Op,
          hRCB1Op hZeta1, hRCB2Op hZeta2] at hDEbod
      have hdCl : w2.fvars.closeBinder.activeDepth = w1.fvars.activeDepth := hsaClose2.activeDepth_eq
      have hrcA : renCanon w2.fvars.closeBinder A = renCanon w1.fvars A :=
        renCanon_sameActive hpb1.inv'.fvarValid (hpb2.epEq ▸ hsvCl2) hsaClose2 ((hpb1.activeExpr_iff A).mpr hActA)
      have hrcB : renCanon w2.fvars.closeBinder B = renCanon w1.fvars B :=
        renCanon_sameActive hpb1.inv'.fvarValid (hpb2.epEq ▸ hsvCl2) hsaClose2 ((hpb1.activeExpr_iff B).mpr hActB)
      change KhmDefEq (envAt lim) w2.fvars.closeBinder.activeDepth.toNat
        (renCanon w2.fvars.closeBinder A) (renCanon w2.fvars.closeBinder B)
      rw [hdCl, hrcA, hrcB]
      have hpwMeta : mb1.pw = mb2.pw := by rw [hm1, hm2, hpwEq]
      cases isLam with
      | false => exact .forallE hDEdom hDEbod hpwMeta
      | true => exact .lam hDEdom hDEbod hpwMeta

private theorem prod_casesOn_elim_fs {α β γ : Type _} {P : γ → Prop}
    {p : α × β} {k : α → β → γ}
    (h : ∀ a b, p = (a, b) → P (k a b)) :
    P (Prod.casesOn p k) := by
  rcases p with ⟨a, b⟩; exact h a b rfl

private theorem defEqNatOffsetPrep_sound {envAt : UInt32 → Env .anon}
    {w2b : ConIxWorker} {a1 b1 : ExprId} {A1 B1 : Expr .anon}
    (hw2b : WorkerInv envAt w2b)
    (hA1D : ExprDenotes w2b.arena a1 A1) (hB1D : ExprDenotes w2b.arena b1 B1)
    (hActA1 : ActiveExpr w2b.fvars A1) (hActB1 : ActiveExpr w2b.fvars B1) :
    let (wN1, baExpr, bbExpr, offReady) := defEqNatOffsetPrep w2b a1 b1
    WorkerPostBase envAt w2b wN1 ∧
    (offReady = true →
      capsHasNat w2b.taskCaps = true ∧
      ∃ (BaseA BaseB : Expr .anon) (k : Nat) (addA addB : Bool),
        ExprDenotes wN1.arena baExpr BaseA ∧ ExprDenotes wN1.arena bbExpr BaseB ∧
        ActiveExpr wN1.fvars BaseA ∧ ActiveExpr wN1.fvars BaseB ∧
        natOffsetOf (renCanon wN1.fvars A1) = some (renCanon wN1.fvars BaseA, k) ∧
        natOffsetAdd (renCanon wN1.fvars A1) = addA ∧
        natOffsetOf (renCanon wN1.fvars B1) = some (renCanon wN1.fvars BaseB, k) ∧
        natOffsetAdd (renCanon wN1.fvars B1) = addB ∧
        ((addA = true ∨ addB = true) → ∀ lim, wN1.maxReadLim.toNat ≤ lim.toNat →
          natAddTyOk ((envAt lim).find? natAddName) = true)) := by
  unfold defEqNatOffsetPrep
  cases hGate : (capsHasNat w2b.taskCaps && w2b.arena.env.consts.isVisibleAt cidNatSucc w2b.taskLimit &&
      Nat.blt cidNatAdd.toNat w2b.arena.env.consts.size) with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨WorkerPostBase.refl hw2b, fun h => nomatch h⟩
  | true =>
    simp only [↓reduceIte]
    have ⟨hGate1, hAddBlt⟩ := (Bool.and_eq_true _ _).mp hGate
    have ⟨hCapN, hVisS⟩ := (Bool.and_eq_true _ _).mp hGate1
    have hSuccLt := constCid_lt_size_of_visible hVisS
    have hAddLt : cidNatAdd.toNat < w2b.arena.env.consts.size := (nat_blt_eq_true _ _).mp hAddBlt
    have hNoA := natOffsetOfArena_sound (t := w2b.fvars) hw2b.envSim hSuccLt hAddLt 64 a1 A1 hA1D hActA1
    rcases hpA : natOffsetOfArena w2b.arena 64 a1 with ⟨stA, bA, kA, addA⟩
    rw [hpA] at hNoA; dsimp only at hNoA ⊢
    cases hstA : (stA != (1 : UInt32)) with
    | true =>
      simp only [↓reduceIte]
      exact ⟨WorkerPostBase.refl hw2b, fun h => nomatch h⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hstA1 : stA = (1 : UInt32) := by
        cases h : beqU32 stA 1 with
        | true => exact (beqU32_eq_true _ _).mp h
        | false =>
          have : (stA != (1 : UInt32)) = true := by show (!beqU32 stA 1) = true; rw [h]; rfl
          rw [this] at hstA; exact Bool.noConfusion hstA
      have hNoB := natOffsetOfArena_sound (t := w2b.fvars) hw2b.envSim hSuccLt hAddLt 64 b1 B1 hB1D hActB1
      rcases hpB : natOffsetOfArena w2b.arena 64 b1 with ⟨stB, bB, kB, addB⟩
      rw [hpB] at hNoB; dsimp only at hNoB ⊢
      cases hstB : (stB != (1 : UInt32) || !Nat.beq kA kB) with
      | true =>
        simp only [↓reduceIte]
        exact ⟨WorkerPostBase.refl hw2b, fun h => nomatch h⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have ⟨hstB', hkB⟩ := Bool.or_eq_false_iff.mp hstB
        have hstB1 : stB = (1 : UInt32) := by
          cases h : beqU32 stB 1 with
          | true => exact (beqU32_eq_true _ _).mp h
          | false =>
            have : (stB != (1 : UInt32)) = true := by show (!beqU32 stB 1) = true; rw [h]; rfl
            rw [this] at hstB'; exact Bool.noConfusion hstB'
        have hkEq : kA = kB := by
          cases h : Nat.beq kA kB with
          | true => exact Nat.eq_of_beq_eq_true h
          | false => rw [h] at hkB; exact Bool.noConfusion hkB
        subst hkEq
        let needAdd := addA || addB
        cases hAddChk : (needAdd && !isNatAddTyOk w2b) with
        | true =>
          simp only [↓reduceIte]
          exact ⟨WorkerPostBase.refl hw2b, fun h => nomatch h⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hpbN0, haN0, _, hfvN0, _⟩ := noteReadLim_workerInv hw2b (declLimit_succ_le_of_visible hVisS).2
          let wN0 := w2b.noteReadLim (w2b.arena.env.consts.declLimitAt cidNatSucc + (1 : UInt32))
          let wN1 := if needAdd = true then wN0.noteReadLim (wN0.arena.env.consts.declLimitAt cidNatAdd + (1 : UInt32)) else wN0
          have hWN1 : WorkerPostBase envAt w2b wN1 ∧ wN1.arena = w2b.arena ∧ wN1.fvars = w2b.fvars ∧
              (needAdd = true → ∀ lim, wN1.maxReadLim.toNat ≤ lim.toNat →
                natAddTyOk ((envAt lim).find? natAddName) = true) := by
            cases hna : needAdd with
            | false =>
              dsimp only [wN1]; rw [hna, ite_false_fs]
              exact ⟨hpbN0, haN0, hfvN0, fun h => Bool.noConfusion h⟩
            | true =>
              dsimp only [wN1]; rw [hna, ite_true_fs]
              have hAddOk : isNatAddTyOk w2b = true := by
                rw [hna, Bool.true_and] at hAddChk
                cases h : isNatAddTyOk w2b <;> simp [h] at hAddChk ⊢
              obtain ⟨hVisAdd, hAddSound⟩ := isNatAddTyOk_sound hw2b hAddOk
              have hVisAdd0 : wN0.arena.env.consts.isVisibleAt cidNatAdd wN0.taskLimit = true := by
                rw [haN0, hpbN0.tlEq]; exact hVisAdd
              obtain ⟨hpbN1, haN1, _, hfvN1, hLimAdd⟩ := noteReadLim_workerInv hpbN0.inv' (declLimit_succ_le_of_visible hVisAdd0).2
              refine ⟨hpbN0.trans hpbN1, haN1.trans haN0, hfvN1.trans hfvN0, fun _ lim hlim => ?_⟩
              exact hAddSound lim (Nat.le_trans (haN0 ▸ hLimAdd) hlim)
          obtain ⟨hpbN1, haN1, hfvN1, hAddTyOk1⟩ := hWN1
          have hBaseA : ∃ arA baExpr,
              (if (bA == nullHandle) = true then wN1.arena.mkNatLit 0 wN1.curEpoch else (wN1.arena, bA)) = (arA, baExpr) ∧
              ArenaExt wN1.arena arA ∧ ArenaInv arA ∧
              (isSentinel32 baExpr = false →
                ∃ BaseA, ExprDenotes arA baExpr BaseA ∧ ActiveExpr wN1.fvars BaseA ∧
                  natOffsetOf (renCanon wN1.fvars A1) = some (renCanon wN1.fvars BaseA, kA) ∧
                  natOffsetAdd (renCanon wN1.fvars A1) = addA) := by
            cases hbA0 : (bA == nullHandle) with
            | true =>
              rw [ite_true_fs]
              have hmk := mkNatLit_spec wN1.arena 0 wN1.curEpoch hpbN1.inv'.arenaInv
              rcases hrmk : wN1.arena.mkNatLit 0 wN1.curEpoch with ⟨arA, baExpr⟩
              rw [hrmk] at hmk
              obtain ⟨hextA, hiA, hLitOk⟩ := hmk
              refine ⟨arA, baExpr, rfl, hextA, hiA, fun hns => ?_⟩
              have hbAeq : bA = nullHandle := (beqU32_eq_true _ _).mp hbA0
              rcases hNoA.2 hstA1 with ⟨_, hoA, haA⟩ | ⟨hbNe, _, _, _, _, _⟩
              · exact ⟨.lit (.natVal 0), hLitOk hns, trivial, hfvN1 ▸ hoA, hfvN1 ▸ haA⟩
              · exact absurd hbAeq hbNe
            | false =>
              rw [ite_false_fs]
              have hbAne : bA ≠ nullHandle := fun h => by
                have : (bA == nullHandle) = true := (beqU32_eq_true _ _).mpr h
                rw [this] at hbA0; exact Bool.noConfusion hbA0
              refine ⟨wN1.arena, bA, rfl, ArenaExt.refl _, hpbN1.inv'.arenaInv, fun _ => ?_⟩
              rcases hNoA.2 hstA1 with ⟨hb0, _, _⟩ | ⟨_, BaseA, hBD, hBA, hoA, haA⟩
              · exact absurd hb0 hbAne
              · exact ⟨BaseA, haN1 ▸ hBD, hfvN1 ▸ hBA, hfvN1 ▸ hoA, hfvN1 ▸ haA⟩
          obtain ⟨arA, baExpr, hrA, hextA, hiA, hBaOk⟩ := hBaseA
          have hBaseB : ∃ arB bbExpr,
              (if (bB == nullHandle) = true then arA.mkNatLit 0 wN1.curEpoch else (arA, bB)) = (arB, bbExpr) ∧
              ArenaExt arA arB ∧ ArenaInv arB ∧
              (isSentinel32 bbExpr = false →
                ∃ BaseB, ExprDenotes arB bbExpr BaseB ∧ ActiveExpr wN1.fvars BaseB ∧
                  natOffsetOf (renCanon wN1.fvars B1) = some (renCanon wN1.fvars BaseB, kA) ∧
                  natOffsetAdd (renCanon wN1.fvars B1) = addB) := by
            cases hbB0 : (bB == nullHandle) with
            | true =>
              rw [ite_true_fs]
              have hmk := mkNatLit_spec arA 0 wN1.curEpoch hiA
              rcases hrmk : arA.mkNatLit 0 wN1.curEpoch with ⟨arB, bbExpr⟩
              rw [hrmk] at hmk
              obtain ⟨hextB, hiB, hLitOk⟩ := hmk
              refine ⟨arB, bbExpr, rfl, hextB, hiB, fun hns => ?_⟩
              have hbBeq : bB = nullHandle := (beqU32_eq_true _ _).mp hbB0
              rcases hNoB.2 hstB1 with ⟨_, hoB, haB⟩ | ⟨hbNe, _, _, _, _, _⟩
              · exact ⟨.lit (.natVal 0), hLitOk hns, trivial, hfvN1 ▸ hoB, hfvN1 ▸ haB⟩
              · exact absurd hbBeq hbNe
            | false =>
              rw [ite_false_fs]
              have hbBne : bB ≠ nullHandle := fun h => by
                have : (bB == nullHandle) = true := (beqU32_eq_true _ _).mpr h
                rw [this] at hbB0; exact Bool.noConfusion hbB0
              refine ⟨arA, bB, rfl, ArenaExt.refl _, hiA, fun _ => ?_⟩
              rcases hNoB.2 hstB1 with ⟨hb0, _, _⟩ | ⟨_, BaseB, hBD, hBA, hoB, haB⟩
              · exact absurd hb0 hbBne
              · exact ⟨BaseB, (haN1 ▸ hBD).mono hextA, hfvN1 ▸ hBA, hfvN1 ▸ hoB, hfvN1 ▸ haB⟩
          obtain ⟨arB, bbExpr, hrB, hextB, hiB, hBbOk⟩ := hBaseB
          have hextAB : ArenaExt wN1.arena arB := hextA.trans hextB
          have hpbNAB : WorkerPostBase envAt wN1 { wN1 with arena := arB } :=
            ⟨hextAB, hpbN1.inv'.withArena hextAB hiB, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
             rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, WmEnvKept.refl _⟩
          change (let (arA', baExpr') := if (bA == nullHandle) = true then wN1.arena.mkNatLit 0 wN1.curEpoch else (wN1.arena, bA)
            let (arB', bbExpr') := if (bB == nullHandle) = true then arA'.mkNatLit 0 wN1.curEpoch else (arA', bB)
            let p := if (isSentinel32 baExpr' || isSentinel32 bbExpr') = true then ({ wN1 with arena := arB' }, nullHandle, nullHandle, false)
              else ({ wN1 with arena := arB' }, baExpr', bbExpr', true)
            _)
          rw [hrA]; dsimp only
          rw [hrB]; dsimp only
          cases hSensAB : (isSentinel32 baExpr || isSentinel32 bbExpr) with
          | true =>
            simp only [↓reduceIte]
            exact ⟨hpbN1.trans hpbNAB, fun h => nomatch h⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have ⟨hnsA, hnsB⟩ := Bool.or_eq_false_iff.mp hSensAB
            obtain ⟨BaseA, hBaD, hBaAct, hoA, haA⟩ := hBaOk hnsA
            obtain ⟨BaseB, hBbD, hBbAct, hoB, haB⟩ := hBbOk hnsB
            refine ⟨hpbN1.trans hpbNAB, fun _ => ⟨hCapN, BaseA, BaseB, kA, addA, addB,
              hBaD.mono hextB, hBbD, hBaAct, hBbAct, hoA, haA, hoB, haB, fun hneed lim hlim => ?_⟩⟩
            have hnaT : needAdd = true := by
              dsimp only [needAdd]; rcases hneed with h | h <;> simp [h]
            exact hAddTyOk1 hnaT lim hlim

private theorem defEqCoreKhm_step {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel) :
    ∀ (w : ConIxWorker) (a b : ExprId) (A B : Expr .anon),
      WorkerInv envAt w → ExprDenotes w.arena a A → ExprDenotes w.arena b B →
      ActiveExpr w.fvars A → ActiveExpr w.fvars B →
      DefEqKhmPost envAt w A B (defEqCoreKhm (fuel + 1) w a b) := by
  intro w a b A B hw hA hB hActA hActB
  obtain ⟨rest, _, _, _, _, hEq, _, _, _, _, _, _, _, _, _, _, _, _⟩ := fastBrec_all_eqs fuel
  rw [congrFun (congrFun (congrFun hEq w) a) b]
  refine unfold_brec_step_fs (M := FastBrecM) (P := DefEqKhmPost envAt w A B)
    (fun m bm => defEqCoreKhm._f m bm w a b) (fun m bm hm hbm => ?_)
  delta defEqCoreKhm._f
  refine whnfKhm_match3_elim_fs (M := FastBrecM) (P := DefEqKhmPost envAt w A B)
    m (fun n b' hm' hb' => ?_) (hm ▸ Nat.succ_ne_zero fuel)
  cases hm; cases hm'; cases hbm; cases hb'
  simp (config := { iota := false, zeta := false, zetaDelta := false, decide := false }) only
  extract_lets ta tb dom1 dom2
  -- 1. Sort / Sort
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hSS => ?_) (fun _ => ?_)
  · have ⟨hSa, hSb⟩ := (Bool.and_eq_true _ _).mp hSS
    have hta : w.arena.exprTag a = etagSort := (beqU32_eq_true _ _).mp hSa
    have htb : w.arena.exprTag b = etagSort := (beqU32_eq_true _ _).mp hSb
    cases hA with
    | sort _ _ ha0 huA =>
      cases hB with
      | sort _ _ hb0 huB =>
        have hlv := lvlIsEquiv_sound w.toWmState (w.arena.exprArg0 a) (w.arena.exprArg0 b) 64
          hw.toWmLvlState_inv (ha0 ▸ huA) (hb0 ▸ huB)
        have hdcL := lvlIsEquiv_caches w.toWmState (w.arena.exprArg0 a) (w.arena.exprArg0 b) 64
        rcases hrlvW : w.runLvlIsEquiv (w.arena.exprArg0 a) (w.arena.exprArg0 b) 64 with ⟨w1', ok⟩
        obtain ⟨st1, hrlv, rfl⟩ := runLvlIsEquiv_inv hrlvW
        rw [hrlv] at hlv hdcL
        dsimp (config := { proj := false, zeta := false, zetaDelta := false, etaStruct := .none }) only [trySameConstSpineKhm.match_3]
        obtain ⟨hext1, hexpr1, hwm1, hep1, htl1, htc1, hmr1, hlvl1, hlvOk⟩ := hlv
        dsimp only [WmCachesEq, ConIxWorker.toWmState] at hdcL
        have hpb1 := hw.ofWmLvlState_post hext1 hexpr1 hwm1
          ⟨congrArg Prod.fst hdcL, congrArg (fun p => p.2.1) hdcL, congrArg (fun p => p.2.2) hdcL⟩
          hep1 htl1 htc1 hmr1 hlvl1
        refine ⟨hpb1, fun hacc lim caps _ _ _ => ?_⟩
        cases ok with
        | false => rw [ite_false_fs] at hacc; exact absurd hacc acceptVerdict_ne_fallback_fs
        | true => exact .sort (hlvOk rfl)
      | bvar _ ht _ | fvar _ ht _ _ _ | const0 _ ht _ | const1 _ ht _ _ _
      | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _
      | forallE _ ht _ _ _ _ | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
      | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [htb] at ht; exact absurd ht (by decide)
    | bvar _ ht _ | fvar _ ht _ _ _ | const0 _ ht _ | const1 _ ht _ _ _
    | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _
    | forallE _ ht _ _ _ _ | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
    | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [hta] at ht; exact absurd ht (by decide)
  -- 2. FVar / FVar with equal fvarId
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hFF => ?_) (fun _ => ?_)
  · have ⟨hF12, hEqId⟩ := (Bool.and_eq_true _ _).mp hFF
    have ⟨hFa, hFb⟩ := (Bool.and_eq_true _ _).mp hF12
    have hta : w.arena.exprTag a = etagFVar := (beqU32_eq_true _ _).mp hFa
    have htb : w.arena.exprTag b = etagFVar := (beqU32_eq_true _ _).mp hFb
    have hId : w.arena.exprArg0 a = w.arena.exprArg0 b := (beqU32_eq_true _ _).mp hEqId
    cases hA with
    | fvar _ _ ha0 _ _ =>
      cases hB with
      | fvar _ _ hb0 _ _ =>
        have hfid : _ = _ := ha0.symm.trans (hId.trans hb0)
        subst hfid
        exact ⟨WorkerPostBase.refl hw, fun _ _ _ _ _ _ => .fvar⟩
      | bvar _ ht _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
      | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _
      | forallE _ ht _ _ _ _ | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
      | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [htb] at ht; exact absurd ht (by decide)
    | bvar _ ht _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
    | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _
    | forallE _ ht _ _ _ _ | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
    | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [hta] at ht; exact absurd ht (by decide)
  -- 3. NatLit / NatLit
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hNN => ?_) (fun _ => ?_)
  · have ⟨hNa, hNb⟩ := (Bool.and_eq_true _ _).mp hNN
    have hAeq := hA.nat_inv hNa
    have hBeq := hB.nat_inv hNb
    refine ⟨WorkerPostBase.refl hw, fun hacc _ _ _ _ _ => ?_⟩
    cases hbq : (w.arena.exprNatVal a).beq (w.arena.exprNatVal b) with
    | false => rw [hbq, ite_false_fs] at hacc; exact absurd hacc acceptVerdict_ne_fallback_fs
    | true =>
      have hEqN := Nat.eq_of_beq_eq_true hbq
      rw [hAeq, hBeq, hEqN]; exact .refl
  -- 4. StrLit / StrLit
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun _ => ?_) (fun _ => ?_)
  · refine ⟨WorkerPostBase.refl hw, fun hacc _ _ _ _ _ => ?_⟩
    cases hsq : w.arena.strLitEq a b with
    | false => rw [hsq, ite_false_fs] at hacc; exact absurd hacc acceptVerdict_ne_fallback_fs
    | true =>
      obtain rfl := strLitEq_sound w.arena a b hA hB hsq
      exact .refl
  -- 5. ForallE/ForallE or Lam/Lam
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hBind => ?_) (fun _ => ?_)
  · rcases (Bool.or_eq_true _ _).mp hBind with hForall | hLam
    · have ⟨hFa, hFb⟩ := (Bool.and_eq_true _ _).mp hForall
      have hta : w.arena.exprTag a = etagForallE := (beqU32_eq_true _ _).mp hFa
      have htb : w.arena.exprTag b = etagForallE := (beqU32_eq_true _ _).mp hFb
      have hALive := hA.live; have hBLive := hB.live
      cases hA with
      | @forallE _ _ _ D1 B1 _ _ ha0 ha1 hD1 hB1 =>
        cases hB with
        | @forallE _ _ _ D2 B2 _ _ hb0 hb1 hD2 hB2 =>
          exact defEqCoreKhm_binder (dom1 := dom1) (dom2 := dom2) ih false hw hALive hBLive
            (by dsimp only [dom1]; rw [ha0]; exact hD1) (ha1 ▸ hB1)
            (by dsimp only [dom2]; rw [hb0]; exact hD2) (hb1 ▸ hB2) rfl rfl hActA hActB
        | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
        | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _
        | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
        | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [htb] at ht; exact absurd ht (by decide)
      | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
      | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _
      | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
      | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [hta] at ht; exact absurd ht (by decide)
    · have ⟨hLa, hLb⟩ := (Bool.and_eq_true _ _).mp hLam
      have hta : w.arena.exprTag a = etagLam := (beqU32_eq_true _ _).mp hLa
      have htb : w.arena.exprTag b = etagLam := (beqU32_eq_true _ _).mp hLb
      have hALive := hA.live; have hBLive := hB.live
      cases hA with
      | @lam _ _ _ D1 B1 _ _ ha0 ha1 hD1 hB1 =>
        cases hB with
        | @lam _ _ _ D2 B2 _ _ hb0 hb1 hD2 hB2 =>
          exact defEqCoreKhm_binder (dom1 := dom1) (dom2 := dom2) ih true hw hALive hBLive
            (by dsimp only [dom1]; rw [ha0]; exact hD1) (ha1 ▸ hB1)
            (by dsimp only [dom2]; rw [hb0]; exact hD2) (hb1 ▸ hB2) rfl rfl hActA hActB
        | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
        | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | forallE _ ht _ _ _ _
        | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
        | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [htb] at ht; exact absurd ht (by decide)
      | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
      | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | forallE _ ht _ _ _ _
      | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
      | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [hta] at ht; exact absurd ht (by decide)
  -- 6. WHNF core both -> fast proof-irrel -> lazy delta -> fast proof-irrel -> stuck
  have hWa := ih.hWhnf false w a A hw hA hActA
  rcases hrWa : whnfKhm fuel false w a with ⟨w1, a1⟩
  rw [hrWa] at hWa
  delta whnfKhm.match_1; dsimp (config := { zeta := false, zetaDelta := false, proj := false, etaStruct := .none }) only
  obtain ⟨hpb1, hWaOk⟩ := hWa
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B)
    (fun _ => ⟨hpb1, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hns1 => ?_)
  obtain ⟨A1, hA1D, _, _, hActA1, hRedA1⟩ := hWaOk hns1
  have hWb := ih.hWhnf false w1 b B hpb1.inv' (hB.mono hpb1.arenaExt) ((hpb1.activeExpr_iff B).mpr hActB)
  rcases hrWb : whnfKhm fuel false w1 b with ⟨w2, b1⟩
  rw [hrWb] at hWb
  dsimp (config := { zeta := false, zetaDelta := false, proj := false, etaStruct := .none }) only
  obtain ⟨hpb2, hWbOk⟩ := hWb
  have hpb12 := hpb1.trans hpb2
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B)
    (fun _ => ⟨hpb12, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hns2 => ?_)
  obtain ⟨B1, hB1D, _, _, hActB1, hRedB1⟩ := hWbOk hns2
  have hA1D2 : ExprDenotes w2.arena a1 A1 := hA1D.mono hpb2.arenaExt
  have hActA12 : ActiveExpr w2.fvars A1 := (hpb2.activeExpr_iff A1).mpr hActA1
  have hLift12 : ∀ (wX : ConIxWorker) (hpbX : WorkerPostBase envAt w2 wX),
      (∀ lim caps, wX.maxReadLim.toNat ≤ lim.toNat →
        capsCompatible w2.taskCaps caps = true → CapsSound w2.arena.env envAt lim caps →
        KhmDefEq (envAt lim) wX.fvars.activeDepth.toNat (renCanon wX.fvars A1) (renCanon wX.fvars B1)) →
      ∀ lim caps, wX.maxReadLim.toNat ≤ lim.toNat →
        capsCompatible w.taskCaps caps = true → CapsSound w.arena.env envAt lim caps →
        KhmDefEq (envAt lim) wX.fvars.activeDepth.toNat (renCanon wX.fvars A) (renCanon wX.fvars B) := by
    intro wX hpbX hDE1 lim caps hlim hcomp hcs
    have hDE := hDE1 lim caps hlim (hpb12.tcEq ▸ hcomp) (hpb12.arenaExt.env_eq_get ▸ hcs)
    have hRA := hRedA1 lim caps (Nat.le_trans (Nat.le_trans hpb2.mrLe hpbX.mrLe) hlim) hcomp hcs
    have hRB := hRedB1 lim caps (Nat.le_trans hpbX.mrLe hlim) (hpb1.tcEq ▸ hcomp) (hpb1.arenaExt.env_eq_get ▸ hcs)
    have hpb2X := hpb2.trans hpbX
    rw [hpb2X.activeDepth_eq, hpb2X.renCanon_eq hpb1.inv' ((hpb1.activeExpr_iff A).mpr hActA),
        hpbX.renCanon_eq hpb2.inv' ((hpb12.activeExpr_iff B).mpr hActB)]
    rw [hpb2X.renCanon_eq hpb1.inv' hActA1, hpbX.renCanon_eq hpb2.inv' hActB1] at hDE
    have hDE' : KhmDefEq (envAt lim) w1.fvars.activeDepth.toNat (renCanon w1.fvars A1) (renCanon w2.fvars B1) := by
      rw [← hpb2X.activeDepth_eq]; exact hDE
    have hRB' : KhmRedLE_C (envAt lim) w1.fvars.activeDepth.toNat (renCanon w2.fvars B) (renCanon w2.fvars B1) := by
      rw [← hpb2.activeDepth_eq]; exact hRB
    exact khmRedLE_C_defEq_left (hw.envSim.storeNoLetE lim) hRA
      (khmRedLE_C_defEq_right (hw.envSim.storeNoLetE lim) hRB' hDE' (renCanon_noLetE _ _))
      (renCanon_noLetE _ _)
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun heq1 => ?_) (fun _ => ?_)
  · obtain rfl := (beqU32_eq_true _ _).mp heq1
    obtain rfl := hA1D2.det hB1D
    exact ⟨hpb12, fun _ => hLift12 w2 (WorkerPostBase.refl hpb2.inv') (fun _ _ _ _ _ => .refl)⟩
  · have hPF1a := checkProofFastVisible_sound hpb2.inv' hA1D2
    rcases hrPF1a : checkProofFastVisible w2 a1 with ⟨w2a, pf1a⟩
    rw [hrPF1a] at hPF1a
    delta inferSpineWalkKhm.match_3; dsimp (config := { zeta := false, zetaDelta := false, proj := false, etaStruct := .none }) only
    obtain ⟨hpb2a, ha2a, _, hfv2a, hpf1aOk⟩ := hPF1a
    have hPair1b : ∃ w2b pf1b,
        (if pf1a = true then checkProofFastVisible w2a b1 else (w2a, false)) = (w2b, pf1b) ∧
        WorkerPostBase envAt w2a w2b ∧ w2b.fvars = w2a.fvars ∧
        (pf1b = true → pf1a = true ∧ ∀ lim, w2b.maxReadLim.toNat ≤ lim.toNat →
          isProofFast (envAt lim).find? (renCanon w2b.fvars B1) = true) := by
      cases pf1a with
      | false => exact ⟨w2a, false, rfl, WorkerPostBase.refl hpb2a.inv', rfl, fun h => Bool.noConfusion h⟩
      | true =>
        rw [ite_true_fs]
        have hPF1b := checkProofFastVisible_sound hpb2a.inv' (ha2a ▸ hB1D)
        rcases hrPF1b : checkProofFastVisible w2a b1 with ⟨w2b, pf1b⟩
        rw [hrPF1b] at hPF1b
        obtain ⟨hpb2b, _, _, hfv2b, hpf1bOk⟩ := hPF1b
        exact ⟨w2b, pf1b, rfl, hpb2b, hfv2b, fun ht => ⟨rfl, hfv2b ▸ hpf1bOk ht⟩⟩
    obtain ⟨w2b, pf1b, hrPF1b, hpb2b, hfv2b, hpf1bOk⟩ := hPair1b
    rw [hrPF1b]; dsimp (config := { zeta := false, zetaDelta := false, etaStruct := .none }) only
    have hpb2ab := hpb2a.trans hpb2b
    refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hpf1T => ?_) (fun _ => ?_)
    · obtain ⟨hpf1aT, hpf1B⟩ := hpf1bOk hpf1T
      refine ⟨hpb12.trans hpb2ab, fun _ => hLift12 w2b hpb2ab (fun lim _ hlim _ _ => ?_)⟩
      rw [hfv2b, hfv2a]
      exact .proofFast (hpf1aOk hpf1aT lim (Nat.le_trans hpb2b.mrLe hlim)) (hfv2a ▸ hfv2b ▸ hpf1B lim hlim)
    · -- `DefEq.natOffset` fast path before lazy delta
      have hPrep := defEqNatOffsetPrep_sound hpb2b.inv'
        (hA1D2.mono hpb2ab.arenaExt) (hB1D.mono hpb2ab.arenaExt)
        ((hpb2ab.activeExpr_iff A1).mpr hActA12) ((hpb2ab.activeExpr_iff B1).mpr hActB1)
      rcases hrPrep : defEqNatOffsetPrep w2b a1 b1 with ⟨wN1, baExpr, bbExpr, offReady⟩
      rw [hrPrep] at hPrep
      delta defEqCoreKhm.match_1; dsimp (config := { zeta := false, zetaDelta := false, proj := false, etaStruct := .none }) only
      obtain ⟨hpbN1, hPrepOk⟩ := hPrep
      have hPairOff : ∃ w2c offHit,
          (if offReady = true then
             whnfResumeLoop.match_6 (fun _ => ConIxWorker × Bool)
               (defEqKhm fuel wN1 baExpr bbExpr) fun wN2 okBase => (wN2, beqU32 okBase acceptVerdict32)
           else (wN1, false)) = (w2c, offHit) ∧
          WorkerPostBase envAt w2b w2c ∧
          (offHit = true → ∀ lim caps, w2c.maxReadLim.toNat ≤ lim.toNat →
            capsCompatible w2b.taskCaps caps = true → CapsSound w2b.arena.env envAt lim caps →
            KhmDefEq (envAt lim) w2c.fvars.activeDepth.toNat (renCanon w2c.fvars A1) (renCanon w2c.fvars B1)) := by
        cases offReady with
        | false =>
          rw [ite_false_fs]
          exact ⟨wN1, false, rfl, hpbN1, fun h => Bool.noConfusion h⟩
        | true =>
          rw [ite_true_fs]
          obtain ⟨hCapN, BaseA, BaseB, k, addA, addB, hBaD, hBbD, hBaAct, hBbAct, hoA, haA, hoB, haB, hAddOk⟩ := hPrepOk rfl
          have hDEBase := ih.hDefEq wN1 baExpr bbExpr BaseA BaseB hpbN1.inv' hBaD hBbD hBaAct hBbAct
          rcases hrDEBase : defEqKhm fuel wN1 baExpr bbExpr with ⟨wN2, okBase⟩
          rw [hrDEBase] at hDEBase
          obtain ⟨hpbN2, hDEBaseOk⟩ := hDEBase
          refine ⟨wN2, beqU32 okBase acceptVerdict32, rfl, hpbN1.trans hpbN2, fun hokB lim caps hlim hcomp hcs => ?_⟩
          have haccB : okBase = acceptVerdict32 := (beqU32_eq_true _ _).mp hokB
          have hDE2 := hDEBaseOk haccB lim caps hlim (hpbN1.tcEq ▸ hcomp) (hpbN1.arenaExt.env_eq_get ▸ hcs)
          have hSupNat : natLitSupported (envAt lim) = true :=
            (hcs.natLit (capsCompatible_hasNat hcomp hCapN)).1
          have hActA1N1 : ActiveExpr wN1.fvars A1 := (hpbN1.activeExpr_iff A1).mpr ((hpb2ab.activeExpr_iff A1).mpr hActA12)
          have hActB1N1 : ActiveExpr wN1.fvars B1 := (hpbN1.activeExpr_iff B1).mpr ((hpb2ab.activeExpr_iff B1).mpr hActB1)
          rw [hpbN2.renCanon_eq hpbN1.inv' hActA1N1, hpbN2.renCanon_eq hpbN1.inv' hActB1N1]
          rw [hpbN2.renCanon_eq hpbN1.inv' hBaAct, hpbN2.renCanon_eq hpbN1.inv' hBbAct] at hDE2
          refine .natOffset hSupNat (fun hneed => ?_) hoA hoB hDE2
          rw [haA, haB] at hneed
          exact hAddOk hneed lim (Nat.le_trans hpbN2.mrLe hlim)
      obtain ⟨w2c, offHit, hrOff, hpb2c, hOffOk⟩ := hPairOff
      rw [hrOff]; dsimp (config := { zeta := false, zetaDelta := false, etaStruct := .none }) only
      have hpb2ac := hpb2ab.trans hpb2c
      refine ite_elim_fs (P := DefEqKhmPost envAt w A B)
        (fun hOffT => ⟨hpb12.trans hpb2ac, fun _ => hLift12 w2c hpb2ac (fun lim caps hlim hcomp hcs =>
          hOffOk hOffT lim caps hlim (hpb2ab.tcEq ▸ hcomp) (hpb2ab.arenaExt.env_eq_get ▸ hcs))⟩)
        (fun _ => ?_)
      -- `Red.strLitFold` fast path (`String.ofList` vs `strLit`)
      refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hStrHit => ?_) (fun _ => ?_)
      · have ⟨hcStr, hStrOr⟩ := (Bool.and_eq_true _ _).mp hStrHit
        refine ⟨hpb12.trans hpb2ac, fun _ => hLift12 w2c hpb2ac (fun lim caps _ hcomp hcs => ?_)⟩
        have hSupStr : strLitSupported (envAt lim) = true :=
          hcs.strLit (capsCompatible_hasStr (hpb2ac.tcEq ▸ hcomp) hcStr)
        rcases (Bool.or_eq_true _ _).mp hStrOr with hAB | hBA
        · exact strLitMatchesOfList_sound hpb2c.inv'.arenaInv hpb2c.inv'.envSim
            (hA1D2.mono hpb2ac.arenaExt) (hB1D.mono hpb2ac.arenaExt)
            ((Bool.and_eq_true _ _).mp hAB).2 hSupStr
        · exact .symm (strLitMatchesOfList_sound hpb2c.inv'.arenaInv hpb2c.inv'.envSim
            (hB1D.mono hpb2ac.arenaExt) (hA1D2.mono hpb2ac.arenaExt)
            ((Bool.and_eq_true _ _).mp hBA).2 hSupStr)
      -- Lazy delta loop (skipped when neither side unfolds!)
      refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun _ => ?_) (fun _ => ?_)
      · -- Check `DefEq.proofIrrel` BEFORE lazy delta on potential proofs
        have hPairPrf : ∃ w2p prfHit,
            (if (isNeverProofFast w2c.arena a1 || isNeverProofFast w2c.arena b1) = true then (w2c, false)
             else
               inferSpineWalkKhm.match_3 (fun _ => ConIxWorker × Bool) (isProofSlowKhm fuel w2c a1) fun wP1 p1 =>
                 if (!p1) = true then (wP1, false)
                 else isProofSlowKhm fuel wP1 b1) = (w2p, prfHit) ∧
            WorkerPostBase envAt w2c w2p ∧
            (prfHit = true → ∀ lim caps, w2p.maxReadLim.toNat ≤ lim.toNat →
              capsCompatible w2c.taskCaps caps = true → CapsSound w2c.arena.env envAt lim caps →
              KhmDefEq (envAt lim) w2p.fvars.activeDepth.toNat (renCanon w2p.fvars A1) (renCanon w2p.fvars B1)) := by
          cases (isNeverProofFast w2c.arena a1 || isNeverProofFast w2c.arena b1) with
          | true =>
            rw [ite_true_fs]
            exact ⟨w2c, false, rfl, WorkerPostBase.refl hpb2c.inv', fun h => Bool.noConfusion h⟩
          | false =>
            rw [ite_false_fs]
            have hP1 := ih.hIsProofSlow w2c a1 A1 hpb2c.inv' (hA1D2.mono hpb2ac.arenaExt) ((hpb2ac.activeExpr_iff A1).mpr hActA12)
            rcases hrP1 : isProofSlowKhm fuel w2c a1 with ⟨wP1, p1⟩
            rw [hrP1] at hP1; delta inferSpineWalkKhm.match_3; rw [prod_casesOn_mk_fs]
            obtain ⟨hpbP1, hP1Ok⟩ := hP1
            cases p1 with
            | false =>
              rw [Bool.not_false, ite_true_fs]
              exact ⟨wP1, false, rfl, hpbP1, fun h => Bool.noConfusion h⟩
            | true =>
              rw [Bool.not_true, ite_false_fs]
              have hP2 := ih.hIsProofSlow wP1 b1 B1 hpbP1.inv'
                (hB1D.mono (hpb2ac.arenaExt.trans hpbP1.arenaExt))
                ((hpbP1.activeExpr_iff B1).mpr ((hpb2ac.activeExpr_iff B1).mpr hActB1))
              rcases hrP2 : isProofSlowKhm fuel wP1 b1 with ⟨wP2, p2⟩
              rw [hrP2] at hP2
              obtain ⟨hpbP2, hP2Ok⟩ := hP2
              refine ⟨wP2, p2, rfl, hpbP1.trans hpbP2, fun hp2 lim caps hlim hcomp hcs => ?_⟩
              obtain ⟨Ta, Tta, U, hIa, hITa, hRU, hU0⟩ := hP1Ok rfl lim caps (Nat.le_trans hpbP2.mrLe hlim) hcomp hcs
              obtain ⟨Tb, Ttb, V, hIb, hITb, hRV, hV0⟩ := hP2Ok hp2 lim caps hlim (hpbP1.tcEq ▸ hcomp) (hpbP1.arenaExt.env_eq_get ▸ hcs)
              rw [hpbP2.activeDepth_eq, hpbP2.renCanon_eq hpbP1.inv' ((hpbP1.activeExpr_iff A1).mpr ((hpb2ac.activeExpr_iff A1).mpr hActA12))]
              rw [hpbP2.activeDepth_eq] at hIb hITb hRV
              exact .proofIrrel hIa hITa hRU hU0 hIb hITb hRV hV0
        obtain ⟨w2p, prfHit, hrPrf, hpb2p, hPrfOk⟩ := hPairPrf
        rw [hrPrf]; dsimp (config := { zeta := false, zetaDelta := false, proj := false, etaStruct := .none }) only
        have hpb2ap := hpb2ac.trans hpb2p
        refine ite_elim_fs (P := DefEqKhmPost envAt w A B)
          (fun hPrfT => ⟨hpb12.trans hpb2ap, fun _ => hLift12 w2p hpb2ap (fun lim caps hlim hcomp hcs =>
            hPrfOk hPrfT lim caps hlim (hpb2ac.tcEq ▸ hcomp) (hpb2ac.arenaExt.env_eq_get ▸ hcs))⟩)
          (fun _ => ?_)
        have hLazy := ih.hLazyDelta w2p a1 b1 A1 B1 hpb2p.inv'
          (hA1D2.mono hpb2ap.arenaExt) (hB1D.mono hpb2ap.arenaExt)
          ((hpb2ap.activeExpr_iff A1).mpr hActA12) ((hpb2ap.activeExpr_iff B1).mpr hActB1)
        rcases hrLazy : defEqLazyDeltaKhm fuel w2p a1 b1 with ⟨w3, a2, b2, matched⟩
        rw [hrLazy] at hLazy
        dsimp (config := { zeta := false, zetaDelta := false, etaStruct := .none }) only
        obtain ⟨hpb3, A2, B2, hA2D, hB2D, _, _, hActA2, _, _, hActB2, hReds3, hM3⟩ := hLazy
        have hpb23 := hpb2ap.trans hpb3
        have hLift23 : ∀ (wX : ConIxWorker) (hpbX : WorkerPostBase envAt w3 wX),
            (∀ lim caps, wX.maxReadLim.toNat ≤ lim.toNat →
              capsCompatible w3.taskCaps caps = true → CapsSound w3.arena.env envAt lim caps →
              KhmDefEq (envAt lim) wX.fvars.activeDepth.toNat (renCanon wX.fvars A2) (renCanon wX.fvars B2)) →
            ∀ lim caps, wX.maxReadLim.toNat ≤ lim.toNat →
              capsCompatible w.taskCaps caps = true → CapsSound w.arena.env envAt lim caps →
              KhmDefEq (envAt lim) wX.fvars.activeDepth.toNat (renCanon wX.fvars A) (renCanon wX.fvars B) := by
          intro wX hpbX hDE2
          refine hLift12 wX (hpb23.trans hpbX) (fun lim caps hlim hcomp hcs => ?_)
          have hDE := hDE2 lim caps hlim (hpb23.tcEq ▸ hcomp) (hpb23.arenaExt.env_eq_get ▸ hcs)
          have ⟨hRA2, hRB2⟩ := hReds3 lim caps (Nat.le_trans hpbX.mrLe hlim) (hpb2ap.tcEq ▸ hcomp) (hpb2ap.arenaExt.env_eq_get ▸ hcs)
          rw [hpbX.activeDepth_eq, hpbX.renCanon_eq hpb3.inv' ((hpb23.activeExpr_iff A1).mpr hActA12),
              hpbX.renCanon_eq hpb3.inv' ((hpb23.activeExpr_iff B1).mpr hActB1)]
          rw [hpbX.activeDepth_eq, hpbX.renCanon_eq hpb3.inv' hActA2, hpbX.renCanon_eq hpb3.inv' hActB2] at hDE
          exact khmRedLE_C_defEq_left (hw.envSim.storeNoLetE lim) hRA2
            (khmRedLE_C_defEq_right (hw.envSim.storeNoLetE lim) hRB2 hDE (renCanon_noLetE _ _))
            (renCanon_noLetE _ _)
        refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hmb => ?_) (fun _ => ?_)
        · rcases (Bool.or_eq_true _ _).mp hmb with hmT | heq2
          · refine ⟨hpb12.trans hpb23, fun _ => hLift12 w3 hpb23 (fun lim caps hlim hcomp hcs => ?_)⟩
            exact hM3 hmT lim caps hlim (hpb2ap.tcEq ▸ hcomp) (hpb2ap.arenaExt.env_eq_get ▸ hcs)
          · obtain rfl := (beqU32_eq_true _ _).mp heq2
            obtain rfl := hA2D.det hB2D
            exact ⟨hpb12.trans hpb23, fun _ => hLift23 w3 (WorkerPostBase.refl hpb3.inv') (fun _ _ _ _ _ => .refl)⟩
        · refine ite_elim_fs (P := DefEqKhmPost envAt w A B)
            (fun _ => ⟨hpb12.trans hpb23, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun _ => ?_)
          have hPF2a := checkProofFastVisible_sound hpb3.inv' hA2D
          rcases hrPF2a : checkProofFastVisible w3 a2 with ⟨w3a, pf2a⟩
          rw [hrPF2a] at hPF2a
          dsimp (config := { zeta := false, zetaDelta := false, etaStruct := .none }) only
          obtain ⟨hpb3a, ha3a, _, hfv3a, hpf2aOk⟩ := hPF2a
          have hPair2b : ∃ w3b pf2b,
              (if pf2a = true then checkProofFastVisible w3a b2 else (w3a, false)) = (w3b, pf2b) ∧
              WorkerPostBase envAt w3a w3b ∧ w3b.fvars = w3a.fvars ∧
              (pf2b = true → pf2a = true ∧ ∀ lim, w3b.maxReadLim.toNat ≤ lim.toNat →
                isProofFast (envAt lim).find? (renCanon w3b.fvars B2) = true) := by
            cases pf2a with
            | false => exact ⟨w3a, false, rfl, WorkerPostBase.refl hpb3a.inv', rfl, fun h => Bool.noConfusion h⟩
            | true =>
              rw [ite_true_fs]
              have hPF2b := checkProofFastVisible_sound hpb3a.inv' (ha3a ▸ hB2D)
              rcases hrPF2b : checkProofFastVisible w3a b2 with ⟨w3b, pf2b⟩
              rw [hrPF2b] at hPF2b
              obtain ⟨hpb3b, _, _, hfv3b, hpf2bOk⟩ := hPF2b
              exact ⟨w3b, pf2b, rfl, hpb3b, hfv3b, fun ht => ⟨rfl, hfv3b ▸ hpf2bOk ht⟩⟩
          obtain ⟨w3b, pf2b, hrPF2b, hpb3b, hfv3b, hpf2bOk⟩ := hPair2b
          rw [hrPF2b]; dsimp (config := { zeta := false, zetaDelta := false, etaStruct := .none }) only
          have hpb3ab := hpb3a.trans hpb3b
          refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hpf2T => ?_) (fun _ => ?_)
          · obtain ⟨hpf2aT, hpf2B⟩ := hpf2bOk hpf2T
            refine ⟨(hpb12.trans hpb23).trans hpb3ab, fun _ => hLift23 w3b hpb3ab (fun lim _ hlim _ _ => ?_)⟩
            rw [hfv3b, hfv3a]
            exact .proofFast (hpf2aOk hpf2aT lim (Nat.le_trans hpb3b.mrLe hlim)) (hfv3a ▸ hfv3b ▸ hpf2B lim hlim)
          · have hStuck := ih.hDefEqStuck w3b a2 b2 A2 B2 hpb3b.inv'
              (hA2D.mono hpb3ab.arenaExt) (hB2D.mono hpb3ab.arenaExt)
              ((hpb3ab.activeExpr_iff A2).mpr hActA2) ((hpb3ab.activeExpr_iff B2).mpr hActB2)
            rcases hrStuck : defEqStuckKhm fuel w3b a2 b2 with ⟨w4, verdict⟩
            rw [hrStuck] at hStuck
            obtain ⟨hpb4, hStuckOk⟩ := hStuck
            refine ⟨((hpb12.trans hpb23).trans hpb3ab).trans hpb4, fun hacc => hLift23 w4 (hpb3ab.trans hpb4) (fun lim caps hlim hcomp hcs => ?_)⟩
            exact hStuckOk hacc lim caps hlim (hpb3ab.tcEq ▸ hcomp) (hpb3ab.arenaExt.env_eq_get ▸ hcs)
      · have hStuck := ih.hDefEqStuck w2c a1 b1 A1 B1 hpb2c.inv'
          (hA1D2.mono hpb2ac.arenaExt) (hB1D.mono hpb2ac.arenaExt)
          ((hpb2ac.activeExpr_iff A1).mpr hActA12) ((hpb2ac.activeExpr_iff B1).mpr hActB1)
        rcases hrStuck : defEqStuckKhm fuel w2c a1 b1 with ⟨w4, verdict⟩
        rw [hrStuck] at hStuck
        obtain ⟨hpb4, hStuckOk⟩ := hStuck
        refine ⟨(hpb12.trans hpb2ac).trans hpb4, fun hacc => hLift12 w4 (hpb2ac.trans hpb4) (fun lim caps hlim hcomp hcs => ?_)⟩
        exact hStuckOk hacc lim caps hlim (hpb2ac.tcEq ▸ hcomp) (hpb2ac.arenaExt.env_eq_get ▸ hcs)

private theorem defEqStuckKhm_step {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel) :
    ∀ (w : ConIxWorker) (a b : ExprId) (A B : Expr .anon),
      WorkerInv envAt w → ExprDenotes w.arena a A → ExprDenotes w.arena b B →
      ActiveExpr w.fvars A → ActiveExpr w.fvars B →
      DefEqKhmPost envAt w A B (defEqStuckKhm (fuel + 1) w a b) := by
  intro w a b A B hw hA hB hActA hActB
  obtain ⟨rest, _, _, _, _, _, hEq, _, _, _, _, _, _, _, _, _, _, _⟩ := fastBrec_all_eqs fuel
  rw [congrFun (congrFun (congrFun hEq w) a) b]
  refine unfold_brec_step_fs (M := FastBrecM) (P := DefEqKhmPost envAt w A B)
    (fun m bm => defEqStuckKhm._f m bm w a b) (fun m bm hm hbm => ?_)
  delta defEqStuckKhm._f
  refine whnfKhm_match3_elim_fs (M := FastBrecM) (P := DefEqKhmPost envAt w A B)
    m (fun n b' hm' hb' => ?_) (hm ▸ Nat.succ_ne_zero fuel)
  cases hm; cases hm'; cases hbm; cases hb'
  simp (config := { iota := false, zeta := false, zetaDelta := false, decide := false }) only [setWorkerArgSp_eq]
  extract_lets ta tb na bArg nb aArg
  -- 1. Sort / Sort
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hSS => ?_) (fun _ => ?_)
  · have ⟨hSa, hSb⟩ := (Bool.and_eq_true _ _).mp hSS
    have hta : w.arena.exprTag a = etagSort := (beqU32_eq_true _ _).mp hSa
    have htb : w.arena.exprTag b = etagSort := (beqU32_eq_true _ _).mp hSb
    cases hA with
    | sort _ _ ha0 huA =>
      cases hB with
      | sort _ _ hb0 huB =>
        have hlv := lvlIsEquiv_sound w.toWmState (w.arena.exprArg0 a) (w.arena.exprArg0 b) 64
          hw.toWmLvlState_inv (ha0 ▸ huA) (hb0 ▸ huB)
        have hdcL := lvlIsEquiv_caches w.toWmState (w.arena.exprArg0 a) (w.arena.exprArg0 b) 64
        rcases hrlvW : w.runLvlIsEquiv (w.arena.exprArg0 a) (w.arena.exprArg0 b) 64 with ⟨w1', ok⟩
        obtain ⟨st1, hrlv, rfl⟩ := runLvlIsEquiv_inv hrlvW
        rw [hrlv] at hlv hdcL
        dsimp (config := { proj := false, zeta := false, zetaDelta := false, etaStruct := .none }) only [trySameConstSpineKhm.match_3]
        obtain ⟨hext1, hexpr1, hwm1, hep1, htl1, htc1, hmr1, hlvl1, hlvOk⟩ := hlv
        dsimp only [WmCachesEq, ConIxWorker.toWmState] at hdcL
        have hpb1 := hw.ofWmLvlState_post hext1 hexpr1 hwm1
          ⟨congrArg Prod.fst hdcL, congrArg (fun p => p.2.1) hdcL, congrArg (fun p => p.2.2) hdcL⟩
          hep1 htl1 htc1 hmr1 hlvl1
        refine ⟨hpb1, fun hacc _ _ _ _ _ => ?_⟩
        cases ok with
        | false => rw [ite_false_fs] at hacc; exact absurd hacc acceptVerdict_ne_fallback_fs
        | true => exact .sort (hlvOk rfl)
      | bvar _ ht _ | fvar _ ht _ _ _ | const0 _ ht _ | const1 _ ht _ _ _
      | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _
      | forallE _ ht _ _ _ _ | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
      | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [htb] at ht; exact absurd ht (by decide)
    | bvar _ ht _ | fvar _ ht _ _ _ | const0 _ ht _ | const1 _ ht _ _ _
    | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _
    | forallE _ ht _ _ _ _ | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
    | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [hta] at ht; exact absurd ht (by decide)
  -- 2. FVar / FVar
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hFF => ?_) (fun _ => ?_)
  · have ⟨hF12, hEqId⟩ := (Bool.and_eq_true _ _).mp hFF
    have ⟨hFa, hFb⟩ := (Bool.and_eq_true _ _).mp hF12
    have hta : w.arena.exprTag a = etagFVar := (beqU32_eq_true _ _).mp hFa
    have htb : w.arena.exprTag b = etagFVar := (beqU32_eq_true _ _).mp hFb
    have hId : w.arena.exprArg0 a = w.arena.exprArg0 b := (beqU32_eq_true _ _).mp hEqId
    cases hA with
    | fvar _ _ ha0 _ _ =>
      cases hB with
      | fvar _ _ hb0 _ _ =>
        have hfid : _ = _ := ha0.symm.trans (hId.trans hb0)
        subst hfid
        exact ⟨WorkerPostBase.refl hw, fun _ _ _ _ _ _ => .fvar⟩
      | bvar _ ht _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
      | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _
      | forallE _ ht _ _ _ _ | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
      | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [htb] at ht; exact absurd ht (by decide)
    | bvar _ ht _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
    | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _
    | forallE _ ht _ _ _ _ | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
    | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [hta] at ht; exact absurd ht (by decide)
  -- 3. Const / Const
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hCC => ?_) (fun _ => ?_)
  · have ⟨hCa, hCb⟩ := (Bool.and_eq_true _ _).mp hCC
    obtain ⟨us1, hAeq, _, _⟩ := hA.const_inv hCa
    obtain ⟨us2, hBeq, _, _⟩ := hB.const_inv hCb
    refine ite_elim_fs (P := DefEqKhmPost envAt w A B)
      (fun _ => ⟨WorkerPostBase.refl hw, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hcidF => ?_)
    have hcidEq : w.arena.exprArg0 a = w.arena.exprArg0 b := by
      cases hb : (w.arena.exprArg0 a == w.arena.exprArg0 b) with
      | true => exact (beqU32_eq_true _ _).mp hb
      | false =>
        have : (w.arena.exprArg0 a != w.arena.exprArg0 b) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
        rw [this] at hcidF; exact Bool.noConfusion hcidF
    rw [runConstLvlsIsEquivSelf_eq_fs2]
    have hcl := constLvlsIsEquiv_sound w.toWmState a b hw.toWmLvlState_inv
      (hAeq ▸ hA) (hBeq ▸ hB) hCa hCb
    have hdcCL := constLvlsIsEquiv_caches w.toWmState a b
    rcases hrCLW : w.runConstLvlsIsEquiv w.wm a b with ⟨w1', ok⟩
    obtain ⟨st1, hrCL, rfl⟩ := runConstLvlsIsEquiv_inv hrCLW
    rw [hrCL] at hcl hdcCL
    dsimp (config := { proj := false, zeta := false, zetaDelta := false, etaStruct := .none }) only [trySameConstSpineKhm.match_3]
    obtain ⟨hext1, hexpr1, hwm1, hep1, htl1, htc1, hmr1, hlvl1, hclOk⟩ := hcl
    dsimp only [WmCachesEq, ConIxWorker.toWmState] at hdcCL
    have hpb1 := hw.ofWmLvlState_post hext1 hexpr1 hwm1
      ⟨congrArg Prod.fst hdcCL, congrArg (fun p => p.2.1) hdcCL, congrArg (fun p => p.2.2) hdcCL⟩
      hep1 htl1 htc1 hmr1 hlvl1
    refine ⟨hpb1, fun hacc _ _ _ _ _ => ?_⟩
    cases ok with
    | false => rw [ite_false_fs] at hacc; exact absurd hacc acceptVerdict_ne_fallback_fs
    | true =>
      rw [hAeq, hBeq, hcidEq]
      exact .const (hclOk rfl)
  -- 4. ForallE/ForallE or Lam/Lam -> defEqCoreKhm
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun _ => ih.hDefEqCore w a b A B hw hA hB hActA hActB) (fun _ => ?_)
  -- 5. NatLit / NatLit
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hNN => ?_) (fun _ => ?_)
  · have ⟨hNa, hNb⟩ := (Bool.and_eq_true _ _).mp hNN
    have hAeq := hA.nat_inv hNa; have hBeq := hB.nat_inv hNb
    refine ⟨WorkerPostBase.refl hw, fun hacc _ _ _ _ _ => ?_⟩
    cases hbq : (w.arena.exprNatVal a).beq (w.arena.exprNatVal b) with
    | false => rw [hbq, ite_false_fs] at hacc; exact absurd hacc acceptVerdict_ne_fallback_fs
    | true => rw [hAeq, hBeq, Nat.eq_of_beq_eq_true hbq]; exact .refl
  -- 6. StrLit / StrLit
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun _ => ?_) (fun _ => ?_)
  · refine ⟨WorkerPostBase.refl hw, fun hacc _ _ _ _ _ => ?_⟩
    cases hsq : w.arena.strLitEq a b with
    | false => rw [hsq, ite_false_fs] at hacc; exact absurd hacc acceptVerdict_ne_fallback_fs
    | true => obtain rfl := strLitEq_sound w.arena a b hA hB hsq; exact .refl
  -- 7. NatLit 0 vs Nat.zero
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hNZ => ?_) (fun _ => ?_)
  · have ⟨hNZ12, hcidZ⟩ := (Bool.and_eq_true _ _).mp hNZ
    have ⟨hNa, hC0b⟩ := (Bool.and_eq_true _ _).mp hNZ12
    have hAeq := hA.nat_inv hNa
    have htb : w.arena.exprTag b = etagConst0 := (beqU32_eq_true _ _).mp hC0b
    have hZcid : w.arena.exprArg0 b = cidNatZero := (beqU32_eq_true _ _).mp hcidZ
    have hBeq : B = .const natZeroName [] := by
      cases hB with
      | const0 _ _ hb0 => rw [← hb0, hZcid]; exact congrArg (Expr.const · []) (hw.envSim.pinnedRoles cidNatZero .natZero rfl)
      | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const1 _ ht _ _ _
      | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _
      | forallE _ ht _ _ _ _ | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
      | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [htb] at ht; exact absurd ht (by decide)
    refine ⟨WorkerPostBase.refl hw, fun hacc _ _ _ _ _ => ?_⟩
    cases hbq : (w.arena.exprNatVal a).beq 0 with
    | false => rw [hbq, ite_false_fs] at hacc; exact absurd hacc acceptVerdict_ne_fallback_fs
    | true => rw [hAeq, hBeq, Nat.eq_of_beq_eq_true hbq]; exact .natZero
  -- 8. Nat.zero vs NatLit 0
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hZN => ?_) (fun _ => ?_)
  · have ⟨hZN12, hcidZ⟩ := (Bool.and_eq_true _ _).mp hZN
    have ⟨hNb, hC0a⟩ := (Bool.and_eq_true _ _).mp hZN12
    have hBeq := hB.nat_inv hNb
    have hta : w.arena.exprTag a = etagConst0 := (beqU32_eq_true _ _).mp hC0a
    have hZcid : w.arena.exprArg0 a = cidNatZero := (beqU32_eq_true _ _).mp hcidZ
    have hAeq : A = .const natZeroName [] := by
      cases hA with
      | const0 _ _ ha0 => rw [← ha0, hZcid]; exact congrArg (Expr.const · []) (hw.envSim.pinnedRoles cidNatZero .natZero rfl)
      | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const1 _ ht _ _ _
      | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _
      | forallE _ ht _ _ _ _ | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
      | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [hta] at ht; exact absurd ht (by decide)
    refine ⟨WorkerPostBase.refl hw, fun hacc _ _ _ _ _ => ?_⟩
    cases hbq : (w.arena.exprNatVal b).beq 0 with
    | false => rw [hbq, ite_false_fs] at hacc; exact absurd hacc acceptVerdict_ne_fallback_fs
    | true => rw [hAeq, hBeq, Nat.eq_of_beq_eq_true hbq]; exact .symm .natZero
  -- 9. NatLit (k+1) vs Nat.succ x
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hNS => ?_) (fun _ => ?_)
  · have ⟨hNS123, hcidS⟩ := (Bool.and_eq_true _ _).mp hNS
    have ⟨hNS12, hC0bf⟩ := (Bool.and_eq_true _ _).mp hNS123
    have ⟨hNa, hAppB⟩ := (Bool.and_eq_true _ _).mp hNS12
    have hAeq := hA.nat_inv hNa
    have htb : w.arena.exprTag b = etagApp := (beqU32_eq_true _ _).mp hAppB
    have htbf : w.arena.exprTag (w.arena.exprArg0 b) = etagConst0 := (beqU32_eq_true _ _).mp hC0bf
    have hScid : w.arena.exprArg0 (w.arena.exprArg0 b) = cidNatSucc := (beqU32_eq_true _ _).mp hcidS
    cases hB with
    | @app _ _ _ Fb Xb _ _ hb0 hb1 hBf hBx =>
      have hBfeq : Fb = Expr.const natSuccName [] := by
        cases hBf with
        | const0 _ _ hbf0 =>
          rw [← hbf0, ← hb0, hScid]; exact congrArg (Expr.const · []) (hw.envSim.pinnedRoles cidNatSucc .natSucc rfl)
        | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const1 _ ht _ _ _
        | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _
        | forallE _ ht _ _ _ _ | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
        | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [← hb0, htbf] at ht; exact absurd ht (by decide)
      refine ite_elim_fs (P := DefEqKhmPost envAt w A _)
        (fun _ => ⟨WorkerPostBase.refl hw, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hn0 => ?_)
      have hnpos : na ≠ 0 := fun h => by
        rw [h] at hn0; exact Bool.noConfusion ((by decide : Nat.beq 0 0 = true).symm.trans hn0)
      rw [withMkNatLit_eq_fs2]
      have hmk := mkNatLit_spec w.arena (na - 1) w.curEpoch hw.arenaInv
      rcases hrmk : w.arena.mkNatLit (na - 1) w.curEpoch with ⟨ar1, litPrev⟩
      rw [hrmk] at hmk
      delta whnfKhm.match_1
      simp (config := { zeta := false, zetaDelta := false, iota := false, proj := false, decide := false }) only [prod_casesOn_mk_fs]
      obtain ⟨hext1, hi1, hLitOk⟩ := hmk
      have hpb1 : WorkerPostBase envAt w { w with arena := ar1 } :=
        ⟨hext1, hw.withArena hext1 hi1, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
         rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, WmEnvKept.refl _⟩
      refine ite_elim_fs (P := DefEqKhmPost envAt w A _)
        (fun _ => ⟨hpb1, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hnsL => ?_)
      have hLitD := hLitOk hnsL
      have hDE := ih.hDefEq { w with arena := ar1 } litPrev (w.arena.exprArg1 b) (.lit (.natVal (na - 1))) _
        (hw.withArena hext1 hi1) hLitD ((hb1 ▸ hBx).mono hext1) trivial hActB.2
      rcases hrDE : defEqKhm fuel { w with arena := ar1 } litPrev (w.arena.exprArg1 b) with ⟨w2, ok⟩
      rw [hrDE] at hDE
      obtain ⟨hpb2, hDEOk⟩ := hDE
      refine ⟨hpb1.trans hpb2, fun hacc lim caps hlim hcomp hcs => ?_⟩
      have h1 := hDEOk hacc lim caps hlim hcomp (hext1.env_eq_get ▸ hcs)
      rw [hAeq, hBfeq]
      show KhmDefEq (envAt lim) w2.fvars.activeDepth.toNat (.lit (.natVal na)) (.app (.const natSuccName []) (renCanon w2.fvars _))
      rw [show na = (na - 1) + 1 by omega]
      exact .natSucc h1
    | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
    | const _ ht _ _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
    | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
    | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [htb] at ht; exact absurd ht (by decide)
  -- 10. Nat.succ x vs NatLit (k+1)
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hSN => ?_) (fun _ => ?_)
  · have ⟨hSN123, hcidS⟩ := (Bool.and_eq_true _ _).mp hSN
    have ⟨hSN12, hC0af⟩ := (Bool.and_eq_true _ _).mp hSN123
    have ⟨hNb, hAppA⟩ := (Bool.and_eq_true _ _).mp hSN12
    have hBeq := hB.nat_inv hNb
    have hta : w.arena.exprTag a = etagApp := (beqU32_eq_true _ _).mp hAppA
    have htaf : w.arena.exprTag (w.arena.exprArg0 a) = etagConst0 := (beqU32_eq_true _ _).mp hC0af
    have hScid : w.arena.exprArg0 (w.arena.exprArg0 a) = cidNatSucc := (beqU32_eq_true _ _).mp hcidS
    cases hA with
    | @app _ _ _ Fa Xa _ _ ha0 ha1 hAf hAx =>
      have hAfeq : Fa = Expr.const natSuccName [] := by
        cases hAf with
        | const0 _ _ haf0 =>
          rw [← haf0, ← ha0, hScid]; exact congrArg (Expr.const · []) (hw.envSim.pinnedRoles cidNatSucc .natSucc rfl)
        | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const1 _ ht _ _ _
        | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _
        | forallE _ ht _ _ _ _ | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
        | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [← ha0, htaf] at ht; exact absurd ht (by decide)
      refine ite_elim_fs (P := DefEqKhmPost envAt w _ B)
        (fun _ => ⟨WorkerPostBase.refl hw, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hn0 => ?_)
      have hnpos : nb ≠ 0 := fun h => by
        rw [h] at hn0; exact Bool.noConfusion ((by decide : Nat.beq 0 0 = true).symm.trans hn0)
      rw [withMkNatLit_eq_fs2]
      have hmk := mkNatLit_spec w.arena (nb - 1) w.curEpoch hw.arenaInv
      rcases hrmk : w.arena.mkNatLit (nb - 1) w.curEpoch with ⟨ar1, litPrev⟩
      rw [hrmk] at hmk
      delta whnfKhm.match_1
      simp (config := { zeta := false, zetaDelta := false, iota := false, proj := false, decide := false }) only [prod_casesOn_mk_fs]
      obtain ⟨hext1, hi1, hLitOk⟩ := hmk
      have hpb1 : WorkerPostBase envAt w { w with arena := ar1 } :=
        ⟨hext1, hw.withArena hext1 hi1, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
         rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, WmEnvKept.refl _⟩
      refine ite_elim_fs (P := DefEqKhmPost envAt w _ B)
        (fun _ => ⟨hpb1, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hnsL => ?_)
      have hLitD := hLitOk hnsL
      have hDE := ih.hDefEq { w with arena := ar1 } (w.arena.exprArg1 a) litPrev _ (.lit (.natVal (nb - 1)))
        (hw.withArena hext1 hi1) ((ha1 ▸ hAx).mono hext1) hLitD hActA.2 trivial
      rcases hrDE : defEqKhm fuel { w with arena := ar1 } (w.arena.exprArg1 a) litPrev with ⟨w2, ok⟩
      rw [hrDE] at hDE
      obtain ⟨hpb2, hDEOk⟩ := hDE
      refine ⟨hpb1.trans hpb2, fun hacc lim caps hlim hcomp hcs => ?_⟩
      have h1 := hDEOk hacc lim caps hlim hcomp (hext1.env_eq_get ▸ hcs)
      rw [hBeq, hAfeq]
      show KhmDefEq (envAt lim) w2.fvars.activeDepth.toNat (.app (.const natSuccName []) (renCanon w2.fvars _)) (.lit (.natVal nb))
      rw [show nb = (nb - 1) + 1 by omega]
      exact .symm (.natSucc (.symm h1))
    | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
    | const _ ht _ _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
    | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
    | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [hta] at ht; exact absurd ht (by decide)
  -- 11. App / App
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hAA => ?_) (fun _ => ?_)
  · have ⟨hAa, hAb⟩ := (Bool.and_eq_true _ _).mp hAA
    have hta : w.arena.exprTag a = etagApp := (beqU32_eq_true _ _).mp hAa
    have htb : w.arena.exprTag b = etagApp := (beqU32_eq_true _ _).mp hAb
    have hA0 := hA; have hB0 := hB
    cases hA with
    | @app _ _ _ Fa Xa _ _ ha0 ha1 hFa hXa =>
      cases hB with
      | @app _ _ _ Fb Xb _ _ hb0 hb1 hFb hXb =>
        have hSC := ih.hSameConst w a b (.app Fa Xa) (.app Fb Xb) hw hA0 hB0 hActA hActB
        rcases hrSC : trySameConstSpineKhm fuel w a b with ⟨w1, okConst⟩
        rw [hrSC] at hSC
        delta whnfResumeLoop.match_6; rw [prod_casesOn_mk_fs]
        obtain ⟨hpb1, hSCOk⟩ := hSC
        refine ite_elim_fs (P := DefEqKhmPost envAt w (.app Fa Xa) (.app Fb Xb))
          (fun hAcc => ⟨hpb1, fun _ => hSCOk ((beqU32_eq_true _ _).mp hAcc)⟩) (fun _ => ?_)
        refine ite_elim_fs (P := DefEqKhmPost envAt w (.app Fa Xa) (.app Fb Xb))
          (fun _ => by
            have hPU := ih.hProofOrUnit w1 a b (.app Fa Xa) (.app Fb Xb) hpb1.inv'
              (hA0.mono hpb1.arenaExt) (hB0.mono hpb1.arenaExt)
              ((hpb1.activeExpr_iff _).mpr hActA) ((hpb1.activeExpr_iff _).mpr hActB)
            rcases hrPU : tryProofIrrelOrUnitKhm fuel w1 a b with ⟨w2, okPU⟩
            rw [hrPU] at hPU
            obtain ⟨hpb2, hPUOk⟩ := hPU
            exact ⟨hpb1.trans hpb2, fun hacc lim caps hlim hcomp hcs =>
              hPUOk hacc lim caps hlim (hpb1.tcEq ▸ hcomp) (hpb1.arenaExt.env_eq_get ▸ hcs)⟩)
          (fun _ => ?_)
        -- Applied `.proj` congruence (`projPairRes`)
        refine ite_elim_fs (P := DefEqKhmPost envAt w (.app Fa Xa) (.app Fb Xb)) (fun _ => ?_) (fun _ => ?_)
        · extract_lets base1
          have hA1 : ExprDenotes w1.arena a (.app Fa Xa) := hA0.mono hpb1.arenaExt
          have hB1 : ExprDenotes w1.arena b (.app Fb Xb) := hB0.mono hpb1.arenaExt
          rw [withUnwindApp_eq_fs2]
          have hu1 := unwindAppToStackLoop_spec w1.arena 1024 w1.wm a hpb1.inv'.wmWF hA1
          rcases hru1 : unwindAppToStackLoop w1.arena 1024 w1.wm a with ⟨wm1, h1, ok1⟩
          rw [hru1] at hu1
          delta whnfResumeLoop.match_8
          simp (config := { zeta := false, zetaDelta := false, iota := false, proj := false, decide := false }) only [prod_casesOn_mk_fs]
          obtain ⟨hwm1, haC1, heE1, heS1, heC1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, _, _, _, haLe1, haK1, hok1⟩ := hu1
          let ar1 := wm1.argSp - base1
          let base2 := wm1.argSp
          have hu2 : ∃ wm2 h2 ok2,
              (if ok1 = true then ({ w1 with wm := wm1 }).withUnwindApp 1024 b else ({ w1 with wm := wm1 }, b, false)) = ({ w1 with wm := wm2 }, h2, ok2) ∧
              wm2.WellFormed ∧ wm2.argCap = wm1.argCap ∧
              wm2.envExprs = wm1.envExprs ∧ wm2.envSp = wm1.envSp ∧ wm2.envCap = wm1.envCap ∧
              wm2.projStruct = wm1.projStruct ∧ wm2.projField = wm1.projField ∧ wm2.projArgMark = wm1.projArgMark ∧
              wm2.projSp = wm1.projSp ∧ wm2.projCap = wm1.projCap ∧
              wm1.argSp.toNat ≤ wm2.argSp.toNat ∧
              (∀ idx : UInt32, idx.toNat < wm1.argSp.toNat → wm2.argAt idx = wm1.argAt idx) ∧
              (ok2 = true → ok1 = true ∧ ExprDenotes w1.arena h2 (Expr.app Fb Xb).getAppFn ∧
                ArgStackDenotes w1.arena wm2 base2 wm2.argSp (Expr.app Fb Xb).getAppArgs) := by
            cases ok1 with
            | false =>
              exact ⟨wm1, b, false, rfl, hwm1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                     Nat.le_refl _, fun _ _ => rfl, fun h => Bool.noConfusion h⟩
            | true =>
              rw [ite_true_fs, withUnwindApp_eq_fs2]
              have hu2' := unwindAppToStackLoop_spec w1.arena 1024 wm1 b hwm1 hB1
              rcases hru2 : unwindAppToStackLoop w1.arena 1024 wm1 b with ⟨wm2, h2, ok2⟩
              rw [hru2] at hu2'
              obtain ⟨hwm2, haC2, heE2, heS2, heC2, hpSt2, hpFd2, hpMk2, hpSp2, hpC2, _, _, _, haLe2, haK2, hok2⟩ := hu2'
              exact ⟨wm2, h2, ok2, rfl, hwm2, haC2, heE2, heS2, heC2, hpSt2, hpFd2, hpMk2, hpSp2, hpC2,
                     haLe2, haK2, fun h => ⟨rfl, hok2 h⟩⟩
          obtain ⟨wm2, h2, ok2, hru2, hwm2, haC2, heE2, heS2, heC2, hpSt2, hpFd2, hpMk2, hpSp2, hpC2, haLe2, haK2, hok2⟩ := hu2
          rw [hru2]
          simp (config := { zeta := false, zetaDelta := false, iota := false, proj := false, decide := false }) only [prod_casesOn_mk_fs]
          let ar2 := wm2.argSp - base2
          have hPostReset : ∀ (wX : ConIxWorker), WorkerPostBase envAt { w1 with wm := wm2 } wX →
              WorkerPostBase envAt w { wX with wm := wX.wm.setArgSp base1 } := by
            intro wX hpbX
            have hwmXR : (wX.wm.setArgSp base1).WellFormed :=
              WmArea.setArgSp_wf hpbX.inv'.wmWF (by rw [hpbX.argCapEq]; change base1.toNat ≤ wm2.argCap.toNat; rw [haC2, haC1]; exact hpb1.inv'.wmWF.1)
            have hpb1X : WorkerPostBase envAt w1 { wX with wm := wX.wm.setArgSp base1 } :=
              ⟨hpbX.arenaExt, hpbX.inv'.withWm hwmXR, hpbX.fvarSame, hpbX.epEq, hpbX.tlEq, hpbX.tcEq, hpbX.mrLe,
               rfl, hpbX.argCapEq.trans (haC2.trans haC1),
               fun idx hidx => by
                 change wX.wm.argAt idx = w1.wm.argAt idx
                 rw [hpbX.argKept idx (by change idx.toNat < wm2.argSp.toNat; omega)]
                 exact (haK2 idx (Nat.lt_of_lt_of_le hidx haLe1)).trans (haK1 idx hidx),
               hpbX.projSpEq.trans (hpSp2.trans hpSp1), hpbX.projCapEq.trans (hpC2.trans hpC1),
               fun idx hidx => by
                 have ⟨p1, p2, p3⟩ := hpbX.projKept idx (by change idx < wm2.projSp.toNat; rw [hpSp2, hpSp1]; exact hidx)
                 dsimp only [WmArea.setArgSp]; rw [p1, p2, p3, hpSt2, hpFd2, hpMk2, hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩,
               ⟨hpbX.envKept.1.trans (heS2.trans heS1), hpbX.envKept.2.1.trans (heC2.trans heC1),
                fun idx hidx => (hpbX.envKept.2.2 idx (by change idx.toNat < wm2.envSp.toNat; rw [heS2, heS1]; exact hidx)).trans
                  (by unfold WmArea.envAt; rw [heE2, heE1])⟩⟩
            exact hpb1.trans hpb1X
          have hFallbackPU : ∀ (wX : ConIxWorker), WorkerPostBase envAt { w1 with wm := wm2 } wX →
              DefEqKhmPost envAt w (.app Fa Xa) (.app Fb Xb)
                (tryProofIrrelOrUnitKhm fuel { wX with wm := wX.wm.setArgSp base1 } a b) := by
            intro wX hpbX
            have hpbR := hPostReset wX hpbX
            have hPU := ih.hProofOrUnit { wX with wm := wX.wm.setArgSp base1 } a b (.app Fa Xa) (.app Fb Xb)
              hpbR.inv' (hA0.mono hpbR.arenaExt) (hB0.mono hpbR.arenaExt)
              ((hpbR.activeExpr_iff _).mpr hActA) ((hpbR.activeExpr_iff _).mpr hActB)
            rcases hrPU : tryProofIrrelOrUnitKhm fuel { wX with wm := wX.wm.setArgSp base1 } a b with ⟨wF, okF⟩
            rw [hrPU] at hPU
            obtain ⟨hpbF, hPUOk⟩ := hPU
            exact ⟨hpbR.trans hpbF, fun hacc lim caps hlim hcomp hcs =>
              hPUOk hacc lim caps hlim (hpbR.tcEq ▸ hcomp) (hpbR.arenaExt.env_eq_get ▸ hcs)⟩
          refine ite_elim_fs (P := DefEqKhmPost envAt w (.app Fa Xa) (.app Fb Xb)) (fun hprojCond => ?_)
            (fun _ => hFallbackPU { w1 with wm := wm2 } (WorkerPostBase.refl (hpb1.inv'.withWm hwm2)))
          have ⟨hc123456, hFldEqB⟩ := (Bool.and_eq_true _ _).mp hprojCond
          have ⟨hc12345, hStrEqB⟩ := (Bool.and_eq_true _ _).mp hc123456
          have ⟨hc1234, ht2ProjB⟩ := (Bool.and_eq_true _ _).mp hc12345
          have ⟨hc123, ht1ProjB⟩ := (Bool.and_eq_true _ _).mp hc1234
          have ⟨hc12, harEqB⟩ := (Bool.and_eq_true _ _).mp hc123
          have ⟨hok1T, hok2T⟩ := (Bool.and_eq_true _ _).mp hc12
          have harEq : ar1 = ar2 := (beqU32_eq_true _ _).mp harEqB
          have ht1Proj : w1.arena.exprTag h1 = etagProj := (beqU32_eq_true _ _).mp ht1ProjB
          have ht2Proj : w1.arena.exprTag h2 = etagProj := (beqU32_eq_true _ _).mp ht2ProjB
          have hStrEq : w1.arena.exprArg0 h1 = w1.arena.exprArg0 h2 := (beqU32_eq_true _ _).mp hStrEqB
          have hFldEq : w1.arena.extra0At (w1.arena.exprArg1 h1) = w1.arena.extra0At (w1.arena.exprArg1 h2) := (beqU32_eq_true _ _).mp hFldEqB
          obtain ⟨hh1D, hArgs1D⟩ := hok1 hok1T
          obtain ⟨_, hh2D, hArgs2D⟩ := hok2 hok2T
          have hActA1 : ActiveExpr w1.fvars (.app Fa Xa) := (hpb1.activeExpr_iff _).mpr hActA
          have hActB1 : ActiveExpr w1.fvars (.app Fb Xb) := (hpb1.activeExpr_iff _).mpr hActB
          have hActFn1 : ActiveExpr w1.fvars (Expr.app Fa Xa).getAppFn := by
            have h0 : FVarsOrdered (ActiveSet w1.fvars) (Expr.app Fa Xa) := hActA1
            rw [← mkAppN_getAppFn_getAppArgs (.app Fa Xa), fVarsOrdered_mkAppN_iff_fs] at h0; exact h0.1
          have hActFn2 : ActiveExpr w1.fvars (Expr.app Fb Xb).getAppFn := by
            have h0 : FVarsOrdered (ActiveSet w1.fvars) (Expr.app Fb Xb) := hActB1
            rw [← mkAppN_getAppFn_getAppArgs (.app Fb Xb), fVarsOrdered_mkAppN_iff_fs] at h0; exact h0.1
          have hActArgs1 : ∀ x ∈ (Expr.app Fa Xa).getAppArgs, ActiveExpr w1.fvars x :=
            fun x hx => fVarsOrdered_getAppArgs hActA1 x hx
          have hActArgs2 : ∀ x ∈ (Expr.app Fb Xb).getAppArgs, ActiveExpr w1.fvars x :=
            fun x hx => fVarsOrdered_getAppArgs hActB1 x hx
          generalize hFn1Eq : (Expr.app Fa Xa).getAppFn = Fn1 at hh1D hActFn1
          generalize hFn2Eq : (Expr.app Fb Xb).getAppFn = Fn2 at hh2D hActFn2
          cases hh1D with
          | @proj _ sc1 _ fi1 sub1 Sub1 _ _ h1a0 h1a1 _ h1x0 h1x1 hSub1 =>
            cases hh2D with
            | @proj _ sc2 _ fi2 sub2 Sub2 _ _ h2a0 h2a1 _ h2x0 h2x1 hSub2 =>
              have hscEq : sc1 = sc2 := h1a0.symm.trans (hStrEq.trans h2a0)
              have hfiEq : fi1 = fi2 := h1x0.symm.trans ((congrArg w1.arena.extra0At h1a1.symm).trans (hFldEq.trans ((congrArg w1.arena.extra0At h2a1).trans h2x0)))
              subst hscEq; subst hfiEq
              have hSub := ih.hDefEq { w1 with wm := wm2 } (w1.arena.extra1At (w1.arena.exprArg1 h1))
                (w1.arena.extra1At (w1.arena.exprArg1 h2)) Sub1 Sub2 (hpb1.inv'.withWm hwm2)
                (by rw [h1a1, h1x1]; exact hSub1) (by rw [h2a1, h2x1]; exact hSub2) hActFn1 hActFn2
              rcases hrSub : defEqKhm fuel { w1 with wm := wm2 } (w1.arena.extra1At (w1.arena.exprArg1 h1))
                  (w1.arena.extra1At (w1.arena.exprArg1 h2)) with ⟨w2, okSub⟩
              rw [hrSub] at hSub
              dsimp (config := { zeta := false, zetaDelta := false, proj := false, etaStruct := .none }) only
              obtain ⟨hpb2, hSubOk⟩ := hSub
              refine ite_elim_fs (P := DefEqKhmPost envAt w (.app Fa Xa) (.app Fb Xb)) (fun hSubAcc => ?_)
                (fun _ => hFallbackPU w2 hpb2)
              extract_lets top1 top2
              have hSubAccT : okSub = acceptVerdict32 := (beqU32_eq_true _ _).mp hSubAcc
              have har1Nat : ar1.toNat = (Expr.app Fa Xa).getAppArgs.length := by
                have h := hArgs1D.2.2.1; dsimp only [ar1]; rw [u32_sub_toNat_fs haLe1]; omega
              have har2Nat : ar2.toNat = (Expr.app Fb Xb).getAppArgs.length := by
                have h := hArgs2D.2.2.1; dsimp only [ar2, base2] at h ⊢; rw [u32_sub_toNat_fs haLe2]; omega
              have hArgs1W2 : ArgStackDenotes w2.arena w2.wm base1 base2 (Expr.app Fa Xa).getAppArgs :=
                (hArgs1D.mono hpb2.arenaExt).agree (by rw [hpb2.argSpEq]; exact haLe2)
                  (fun idx hidx => by rw [hpb2.argKept idx (Nat.lt_of_lt_of_le hidx haLe2)]; exact haK2 idx hidx)
              have hArgs2W2 : ArgStackDenotes w2.arena w2.wm base2 w2.wm.argSp (Expr.app Fb Xb).getAppArgs := by
                have hspEq : w2.wm.argSp = wm2.argSp := hpb2.argSpEq
                rw [hspEq]
                exact (hArgs2D.mono hpb2.arenaExt).agree (by rw [hspEq]; exact Nat.le_refl _) hpb2.argKept
              have hTop1Eq : top1 = base2 - (1 : UInt32) := by
                have hlt32 := wm1.argSp.toNat_lt
                have hba : base1 + ar1 = base2 := u32_eq_of_toNat_eq_fs (by
                  dsimp only [base1, ar1, base2]
                  rw [u32_add_toNat_fs (by rw [u32_sub_toNat_fs haLe1]; omega), u32_sub_toNat_fs haLe1]; omega)
                dsimp only [top1]; rw [hba]
              have hTop2Eq : top2 = w2.wm.argSp - (1 : UInt32) := by
                have h1 : base2 + ar2 = wm2.argSp := u32_eq_of_toNat_eq_fs (by
                  have hlt32 := wm2.argSp.toNat_lt
                  dsimp only [ar2, base2]
                  rw [u32_add_toNat_fs (by rw [u32_sub_toNat_fs haLe2]; omega), u32_sub_toNat_fs haLe2]; omega)
                dsimp only [top2]; rw [h1, hpb2.argSpEq]
              have hSlots : PairSlotsDenote w2.arena w2.wm w2.fvars top1 top2 ar1.toNat 0
                  (Expr.app Fa Xa).getAppArgs (Expr.app Fb Xb).getAppArgs := by
                refine ⟨har1Nat.symm, by rw [← har2Nat, harEq], Nat.zero_le _, fun j hj _ => ?_⟩
                have h1n : (1 : UInt32).toNat = 1 := rfl
                have hlt1 : (top1 - UInt32.ofNat j).toNat < w2.wm.argSp.toNat := by
                  rw [hTop1Eq]
                  have hb2Le : base2.toNat ≤ w2.wm.argSp.toNat := by rw [hpb2.argSpEq]; exact haLe2
                  have h1' := hArgs1W2.1; have hlen1 := hArgs1W2.2.2.1; have hlt32 := base2.toNat_lt
                  have hs1 : (base2 - (1 : UInt32)).toNat = base2.toNat - 1 := u32_sub_toNat_fs (by omega)
                  rw [u32_sub_toNat_fs (by rw [hs1, u32_ofNat_toNat_fs (by omega)]; omega), hs1, u32_ofNat_toNat_fs (by omega)]
                  omega
                have hlenEq : (Expr.app Fa Xa).getAppArgs.length = (Expr.app Fb Xb).getAppArgs.length := by
                  rw [← har1Nat, ← har2Nat, harEq]
                have hlt2 : (top2 - UInt32.ofNat j).toNat < w2.wm.argSp.toNat := by
                  rw [hTop2Eq]
                  have h1' := hArgs2W2.1; have hlen2 := hArgs2W2.2.2.1; have hlt32 := w2.wm.argSp.toNat_lt
                  have hs1 : (w2.wm.argSp - (1 : UInt32)).toNat = w2.wm.argSp.toNat - 1 := u32_sub_toNat_fs (by omega)
                  rw [u32_sub_toNat_fs (by rw [hs1, u32_ofNat_toNat_fs (by omega)]; omega), hs1, u32_ofNat_toNat_fs (by omega)]
                  omega
                exact ⟨hlt1, hlt2, by rw [hTop1Eq]; exact hArgs1W2.2.2.2 j (by omega),
                       (hpb2.activeExpr_iff _).mpr (hActArgs1 _ (List.getElem_mem (by omega))),
                       by rw [hTop2Eq]; exact hArgs2W2.2.2.2 j (by omega),
                       (hpb2.activeExpr_iff _).mpr (hActArgs2 _ (List.getElem_mem (by omega)))⟩
              have hSl := ih.hSlices w2 top1 top2 ar1.toNat 0 (Expr.app Fa Xa).getAppArgs (Expr.app Fb Xb).getAppArgs hpb2.inv' hSlots
              rcases hrSl : checkArgSlicesDefEq fuel w2 top1 top2 ar1.toNat 0 with ⟨w3, okArgs⟩
              rw [hrSl] at hSl
              dsimp (config := { zeta := false, zetaDelta := false, proj := false, etaStruct := .none }) only
              obtain ⟨hpb3, hSlOk⟩ := hSl
              have hpb23 := hpb2.trans hpb3
              refine ite_elim_fs (P := DefEqKhmPost envAt w (.app Fa Xa) (.app Fb Xb)) (fun hArgsAcc => ?_)
                (fun _ => hFallbackPU w3 hpb23)
              have hArgsAccT : okArgs = acceptVerdict32 := (beqU32_eq_true _ _).mp hArgsAcc
              refine ⟨hPostReset w3 hpb23, fun _ lim caps hlim hcomp hcs => ?_⟩
              have hSubDE := hSubOk hSubAccT lim caps (Nat.le_trans hpb3.mrLe hlim) (hpb1.tcEq ▸ hcomp) (hpb1.arenaExt.env_eq_get ▸ hcs)
              have hArgsDE := hSlOk hArgsAccT lim caps hlim ((hpb2.tcEq.trans hpb1.tcEq) ▸ hcomp) ((hpb2.arenaExt.env_eq_get.trans hpb1.arenaExt.env_eq_get) ▸ hcs)
              rw [List.drop_zero, List.drop_zero] at hArgsDE
              have hAeq : Expr.app Fa Xa = Expr.mkAppN (.proj (w1.arena.env.keyOfCid sc1) fi1.toNat Sub1) (Expr.app Fa Xa).getAppArgs := by
                rw [← hFn1Eq]; exact (mkAppN_getAppFn_getAppArgs _).symm
              have hBeq : Expr.app Fb Xb = Expr.mkAppN (.proj (w1.arena.env.keyOfCid sc1) fi1.toNat Sub2) (Expr.app Fb Xb).getAppArgs := by
                rw [← hFn2Eq]; exact (mkAppN_getAppFn_getAppArgs _).symm
              have hrcA : renCanon w3.fvars (.app Fa Xa) =
                  Expr.mkAppN (.proj (w1.arena.env.keyOfCid sc1) fi1.toNat (renCanon w3.fvars Sub1))
                    ((Expr.app Fa Xa).getAppArgs.map (renCanon w3.fvars)) := by
                conv => lhs; rw [hAeq]
                unfold renCanon; rw [zeta_mkAppN, renFVarExpr_eq_renFV, Expr.renFV_mkAppN, List.map_map]
                congr 1; · simp [zeta, Expr.renFV, renFVarExpr_eq_renFV]
                · apply List.map_congr_left; intro x _; exact (renFVarExpr_eq_renFV _ (zeta x)).symm
              have hrcB : renCanon w3.fvars (.app Fb Xb) =
                  Expr.mkAppN (.proj (w1.arena.env.keyOfCid sc1) fi1.toNat (renCanon w3.fvars Sub2))
                    ((Expr.app Fb Xb).getAppArgs.map (renCanon w3.fvars)) := by
                conv => lhs; rw [hBeq]
                unfold renCanon; rw [zeta_mkAppN, renFVarExpr_eq_renFV, Expr.renFV_mkAppN, List.map_map]
                congr 1; · simp [zeta, Expr.renFV, renFVarExpr_eq_renFV]
                · apply List.map_congr_left; intro x _; exact (renFVarExpr_eq_renFV _ (zeta x)).symm
              change KhmDefEq (envAt lim) w3.fvars.activeDepth.toNat (renCanon w3.fvars (.app Fa Xa)) (renCanon w3.fvars (.app Fb Xb))
              rw [hrcA, hrcB]
              have hSubDE3 : KhmDefEq (envAt lim) w3.fvars.activeDepth.toNat (renCanon w3.fvars Sub1) (renCanon w3.fvars Sub2) := by
                rw [hpb3.activeDepth_eq, hpb3.renCanon_eq hpb2.inv' ((hpb2.activeExpr_iff Sub1).mpr hActFn1),
                    hpb3.renCanon_eq hpb2.inv' ((hpb2.activeExpr_iff Sub2).mpr hActFn2)]
                exact hSubDE
              exact khmDefEq_mkAppN (.proj hSubDE3) hArgsDE
            | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
            | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
            | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
            | strLit _ ht _ _ _ => rw [ht2Proj] at ht; exact absurd ht (by decide)
          | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
          | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
          | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
          | strLit _ ht _ _ _ => rw [ht1Proj] at ht; exact absurd ht (by decide)
        have hFa1 : ExprDenotes w1.arena (w1.arena.exprArg0 a) Fa := by
          rw [hpb1.arenaExt.exprArg0_eq hA0.live, ha0]; exact hFa.mono hpb1.arenaExt
        have hFb1 : ExprDenotes w1.arena (w1.arena.exprArg0 b) Fb := by
          rw [hpb1.arenaExt.exprArg0_eq hB0.live, hb0]; exact hFb.mono hpb1.arenaExt
        have hFn := ih.hDefEq w1 (w1.arena.exprArg0 a) (w1.arena.exprArg0 b) Fa Fb hpb1.inv' hFa1 hFb1
          ((hpb1.activeExpr_iff Fa).mpr hActA.1) ((hpb1.activeExpr_iff Fb).mpr hActB.1)
        rcases hrFn : defEqKhm fuel w1 (w1.arena.exprArg0 a) (w1.arena.exprArg0 b) with ⟨w2, okFn⟩
        rw [hrFn] at hFn
        rw [prod_casesOn_mk_fs]
        obtain ⟨hpb2, hFnOk⟩ := hFn
        have hpb12 := hpb1.trans hpb2
        refine ite_elim_fs (P := DefEqKhmPost envAt w (.app Fa Xa) (.app Fb Xb)) (fun hFnAcc => ?_) (fun _ => ?_)
        · have hFnAccT : okFn = acceptVerdict32 := (beqU32_eq_true _ _).mp hFnAcc
          have hXa2 : ExprDenotes w2.arena (w2.arena.exprArg1 a) Xa := by
            rw [hpb12.arenaExt.exprArg1_eq hA0.live, ha1]; exact hXa.mono hpb12.arenaExt
          have hXb2 : ExprDenotes w2.arena (w2.arena.exprArg1 b) Xb := by
            rw [hpb12.arenaExt.exprArg1_eq hB0.live, hb1]; exact hXb.mono hpb12.arenaExt
          have hArg := ih.hDefEq w2 (w2.arena.exprArg1 a) (w2.arena.exprArg1 b) Xa Xb hpb2.inv' hXa2 hXb2
            ((hpb12.activeExpr_iff Xa).mpr hActA.2) ((hpb12.activeExpr_iff Xb).mpr hActB.2)
          rcases hrArg : defEqKhm fuel w2 (w2.arena.exprArg1 a) (w2.arena.exprArg1 b) with ⟨w3, okArg⟩
          rw [hrArg] at hArg
          rw [prod_casesOn_mk_fs]
          obtain ⟨hpb3, hArgOk⟩ := hArg
          have hpb13 := hpb12.trans hpb3
          refine ite_elim_fs (P := DefEqKhmPost envAt w (.app Fa Xa) (.app Fb Xb)) (fun hArgAcc => ?_) (fun _ => ?_)
          · have hArgAccT : okArg = acceptVerdict32 := (beqU32_eq_true _ _).mp hArgAcc
            refine ⟨hpb13, fun _ lim caps hlim hcomp hcs => ?_⟩
            have h1 := hFnOk hFnAccT lim caps (Nat.le_trans hpb3.mrLe hlim) (hpb1.tcEq ▸ hcomp) (hpb1.arenaExt.env_eq_get ▸ hcs)
            have h2 := hArgOk hArgAccT lim caps hlim (hpb12.tcEq ▸ hcomp) (hpb12.arenaExt.env_eq_get ▸ hcs)
            show KhmDefEq (envAt lim) w3.fvars.activeDepth.toNat
              (.app (renCanon w3.fvars Fa) (renCanon w3.fvars Xa))
              (.app (renCanon w3.fvars Fb) (renCanon w3.fvars Xb))
            rw [hpb3.activeDepth_eq, hpb3.renCanon_eq hpb2.inv' ((hpb12.activeExpr_iff Fa).mpr hActA.1),
                hpb3.renCanon_eq hpb2.inv' ((hpb12.activeExpr_iff Fb).mpr hActB.1)]
            rw [hpb3.activeDepth_eq] at h2
            exact .app h1 h2
          · have hPU := ih.hProofOrUnit w3 a b (.app Fa Xa) (.app Fb Xb) hpb3.inv'
              (hA0.mono hpb13.arenaExt) (hB0.mono hpb13.arenaExt)
              ((hpb13.activeExpr_iff _).mpr hActA) ((hpb13.activeExpr_iff _).mpr hActB)
            rcases hrPU : tryProofIrrelOrUnitKhm fuel w3 a b with ⟨w4, okPU⟩
            rw [hrPU] at hPU
            obtain ⟨hpb4, hPUOk⟩ := hPU
            exact ⟨hpb13.trans hpb4, fun hacc lim caps hlim hcomp hcs =>
              hPUOk hacc lim caps hlim (hpb13.tcEq ▸ hcomp) (hpb13.arenaExt.env_eq_get ▸ hcs)⟩
        · have hPU := ih.hProofOrUnit w2 a b (.app Fa Xa) (.app Fb Xb) hpb2.inv'
            (hA0.mono hpb12.arenaExt) (hB0.mono hpb12.arenaExt)
            ((hpb12.activeExpr_iff _).mpr hActA) ((hpb12.activeExpr_iff _).mpr hActB)
          rcases hrPU : tryProofIrrelOrUnitKhm fuel w2 a b with ⟨w3, okPU⟩
          rw [hrPU] at hPU
          obtain ⟨hpb3, hPUOk⟩ := hPU
          exact ⟨hpb12.trans hpb3, fun hacc lim caps hlim hcomp hcs =>
            hPUOk hacc lim caps hlim (hpb12.tcEq ▸ hcomp) (hpb12.arenaExt.env_eq_get ▸ hcs)⟩
      | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
      | const _ ht _ _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
      | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
      | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [htb] at ht; exact absurd ht (by decide)
    | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
    | const _ ht _ _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
    | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
    | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [hta] at ht; exact absurd ht (by decide)
  -- 12. Proj / Proj
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hPP => ?_) (fun _ => ?_)
  · have ⟨hPP123, hFld⟩ := (Bool.and_eq_true _ _).mp hPP
    have ⟨hPP12, hStr⟩ := (Bool.and_eq_true _ _).mp hPP123
    have ⟨hPa, hPb⟩ := (Bool.and_eq_true _ _).mp hPP12
    have hta : w.arena.exprTag a = etagProj := (beqU32_eq_true _ _).mp hPa
    have htb : w.arena.exprTag b = etagProj := (beqU32_eq_true _ _).mp hPb
    have hStrEq : w.arena.exprArg0 a = w.arena.exprArg0 b := (beqU32_eq_true _ _).mp hStr
    have hFldEq : w.arena.extra0At (w.arena.exprArg1 a) = w.arena.extra0At (w.arena.exprArg1 b) := (beqU32_eq_true _ _).mp hFld
    have hA0 := hA; have hB0 := hB
    cases hA with
    | @proj _ _ _ _ _ Sa _ _ ha0 ha1 _ hex0a hex1a hSa =>
      cases hB with
      | @proj _ _ _ _ _ Sb _ _ hb0 hb1 _ hex0b hex1b hSb =>
        have hSub := ih.hDefEq w (w.arena.extra1At (w.arena.exprArg1 a)) (w.arena.extra1At (w.arena.exprArg1 b)) Sa Sb
          hw (by rw [ha1, hex1a]; exact hSa) (by rw [hb1, hex1b]; exact hSb) hActA hActB
        rcases hrSub : defEqKhm fuel w (w.arena.extra1At (w.arena.exprArg1 a)) (w.arena.extra1At (w.arena.exprArg1 b)) with ⟨w1, okSub⟩
        rw [hrSub] at hSub
        delta whnfResumeLoop.match_6; rw [prod_casesOn_mk_fs]
        obtain ⟨hpb1, hSubOk⟩ := hSub
        refine ite_elim_fs (P := DefEqKhmPost envAt w _ _) (fun hAcc => ?_) (fun _ => ?_)
        · have hAccT : okSub = acceptVerdict32 := (beqU32_eq_true _ _).mp hAcc
          refine ⟨hpb1, fun _ lim caps hlim hcomp hcs => ?_⟩
          have h1 := hSubOk hAccT lim caps hlim hcomp hcs
          have hsc : _ = _ := ha0.symm.trans (hStrEq.trans hb0)
          have hfi : _ = _ := hex0a.symm.trans ((congrArg w.arena.extra0At ha1.symm).trans (hFldEq.trans ((congrArg w.arena.extra0At hb1).trans hex0b)))
          subst hsc; subst hfi
          exact .proj h1
        · have hPU := ih.hProofOrUnit w1 a b _ _ hpb1.inv' (hA0.mono hpb1.arenaExt) (hB0.mono hpb1.arenaExt)
            ((hpb1.activeExpr_iff _).mpr hActA) ((hpb1.activeExpr_iff _).mpr hActB)
          rcases hrPU : tryProofIrrelOrUnitKhm fuel w1 a b with ⟨w2, okPU⟩
          rw [hrPU] at hPU
          obtain ⟨hpb2, hPUOk⟩ := hPU
          exact ⟨hpb1.trans hpb2, fun hacc lim caps hlim hcomp hcs =>
            hPUOk hacc lim caps hlim (hpb1.tcEq ▸ hcomp) (hpb1.arenaExt.env_eq_get ▸ hcs)⟩
      | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
      | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
      | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
      | strLit _ ht _ _ _ => rw [htb] at ht; exact absurd ht (by decide)
    | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
    | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
    | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
    | strLit _ ht _ _ _ => rw [hta] at ht; exact absurd ht (by decide)
  -- 13. Eta left (`ta == etagLam`)
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hLa => ?_) (fun _ => ?_)
  · have hta : w.arena.exprTag a = etagLam := (beqU32_eq_true _ _).mp hLa
    have hA0 := hA
    cases hA with
    | @lam _ _ _ Ty1 Body1 _ _ _ _ _ _ =>
      have hEta := ih.hFunEta w a b Ty1 Body1 B _ hw hA0 hB hActA hActB
      rcases hrEta : tryFunEtaKhm fuel w a b with ⟨w1, okEta⟩
      rw [hrEta] at hEta
      delta whnfResumeLoop.match_6; rw [prod_casesOn_mk_fs]
      obtain ⟨hpb1, hEtaOk⟩ := hEta
      refine ite_elim_fs (P := DefEqKhmPost envAt w _ B)
        (fun hAcc => ⟨hpb1, fun _ => hEtaOk ((beqU32_eq_true _ _).mp hAcc)⟩) (fun _ => ?_)
      have hPU := ih.hProofOrUnit w1 a b _ B hpb1.inv' (hA0.mono hpb1.arenaExt) (hB.mono hpb1.arenaExt)
        ((hpb1.activeExpr_iff _).mpr hActA) ((hpb1.activeExpr_iff B).mpr hActB)
      rcases hrPU : tryProofIrrelOrUnitKhm fuel w1 a b with ⟨w2, okPU⟩
      rw [hrPU] at hPU
      obtain ⟨hpb2, hPUOk⟩ := hPU
      exact ⟨hpb1.trans hpb2, fun hacc lim caps hlim hcomp hcs =>
        hPUOk hacc lim caps hlim (hpb1.tcEq ▸ hcomp) (hpb1.arenaExt.env_eq_get ▸ hcs)⟩
    | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
    | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | forallE _ ht _ _ _ _
    | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
    | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [hta] at ht; exact absurd ht (by decide)
  -- 14. Eta right (`tb == etagLam`)
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hLb => ?_) (fun _ => ?_)
  · have htb : w.arena.exprTag b = etagLam := (beqU32_eq_true _ _).mp hLb
    have hB0 := hB
    cases hB with
    | @lam _ _ _ Ty2 Body2 _ _ _ _ _ _ =>
      have hEta := ih.hFunEta w b a Ty2 Body2 A _ hw hB0 hA hActB hActA
      rcases hrEta : tryFunEtaKhm fuel w b a with ⟨w1, okEta⟩
      rw [hrEta] at hEta
      delta whnfResumeLoop.match_6; rw [prod_casesOn_mk_fs]
      obtain ⟨hpb1, hEtaOk⟩ := hEta
      refine ite_elim_fs (P := DefEqKhmPost envAt w A _)
        (fun hAcc => ⟨hpb1, fun _ lim caps hlim hcomp hcs => .symm (hEtaOk ((beqU32_eq_true _ _).mp hAcc) lim caps hlim hcomp hcs)⟩)
        (fun _ => ?_)
      have hPU := ih.hProofOrUnit w1 a b A _ hpb1.inv' (hA.mono hpb1.arenaExt) (hB0.mono hpb1.arenaExt)
        ((hpb1.activeExpr_iff A).mpr hActA) ((hpb1.activeExpr_iff _).mpr hActB)
      rcases hrPU : tryProofIrrelOrUnitKhm fuel w1 a b with ⟨w2, okPU⟩
      rw [hrPU] at hPU
      obtain ⟨hpb2, hPUOk⟩ := hPU
      exact ⟨hpb1.trans hpb2, fun hacc lim caps hlim hcomp hcs =>
        hPUOk hacc lim caps hlim (hpb1.tcEq ▸ hcomp) (hpb1.arenaExt.env_eq_get ▸ hcs)⟩
    | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
    | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | forallE _ ht _ _ _ _
    | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
    | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [htb] at ht; exact absurd ht (by decide)
  -- 15. Final fallback: proof irrelevance / unit-like
  exact ih.hProofOrUnit w a b A B hw hA hB hActA hActB

private theorem inferKhm_step {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel) :
    ∀ (isIO : Bool) (w : ConIxWorker) (e : ExprId) (E : Expr .anon),
      WorkerInv envAt w → ExprDenotes w.arena e E → ActiveExpr w.fvars E →
      InferKhmPost envAt isIO w E (inferKhm (fuel + 1) isIO w e) := by
  intro isIO w e E hw hE hAct
  obtain ⟨rest, _, _, _, _, _, _, _, hEq, _, _, _, _, _, _, _, _, _⟩ := fastBrec_all_eqs fuel
  rw [congrFun (congrFun (congrFun hEq isIO) w) e]
  refine unfold_brec_step_fs (M := FastBrecM) (P := InferKhmPost envAt isIO w E)
    (fun m bm => inferKhm._f m bm isIO w e) (fun m bm hm hbm => ?_)
  delta inferKhm._f
  refine whnfKhm_match3_elim_fs (M := FastBrecM) (P := InferKhmPost envAt isIO w E)
    m (fun n b' hm' hb' => ?_) (hm ▸ Nat.succ_ne_zero fuel)
  cases hm; cases hm'; cases hbm; cases hb'
  simp (config := { iota := false, zeta := false, zetaDelta := false, decide := false }) only
  refine ite_elim_fs (P := InferKhmPost envAt isIO w E)
    (fun _ => ⟨WorkerPostBase.refl hw, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩)
    (fun _ => ?_)
  extract_lets hit savedLim w0
  refine ite_elim_fs (P := InferKhmPost envAt isIO w E) (fun hHitT => ?_) (fun _ => ?_)
  · have hHitSpec : hit.reqLim.toNat ≤ w.taskLimit.toNat ∧
        ∃ cp, capsCompatible cp w.taskCaps = true ∧
          InferCacheEntry envAt (if isIO then .io else .full) w.arena w.fvars e hit.val hit.reqLim cp := by
      dsimp only [hit] at hHitT ⊢
      cases isIO with
      | true => rw [ite_true_fs] at hHitT ⊢; exact EpochMap32.getHit_sound hw.inferIOInv e w.taskLimit w.taskCaps hHitT
      | false => rw [ite_false_fs] at hHitT ⊢; exact EpochMap32.getHit_sound hw.inferInv e w.taskLimit w.taskCaps hHitT
    obtain ⟨hReqLe, cp, hcpComp, _, E0, T, hE0, hTD, _, hSub, hSelf, hInfE⟩ := hHitSpec
    obtain rfl := hE0.det hE
    obtain ⟨hpbN, haN, _, hfvN, hReqRec⟩ := noteReadLim_workerInv hw hReqLe
    refine ⟨hpbN, fun _ => ?_⟩
    rw [haN, hfvN]
    refine ⟨T, hTD, hSub, hSelf, fVarsOrdered_of_sub hAct hSub hSelf, fun lim caps hlim hcomp hcs => ?_⟩
    exact hInfE lim caps w.fvars.activeDepth.toNat (Nat.le_trans hReqRec hlim)
      (capsCompatible_trans hcpComp hcomp) hcs (activeExpr_renCanon_ordered hw.fvarValid hw.fvarChain hAct)
  · have hw0 : WorkerInv envAt w0 := hw.withMaxReadLim (Nat.zero_le _)
    have hCore := ih.hInferCore isIO w0 e E hw0 hE hAct
    rcases hrCore : inferCoreKhm fuel isIO w0 e with ⟨w1, tyOut⟩
    rw [hrCore] at hCore
    delta whnfKhm.match_1; rw [prod_casesOn_mk_fs]
    obtain ⟨hpb1, hCoreOk⟩ := hCore
    have hMaxLe : (u32Max savedLim w1.maxReadLim).toNat ≤ w1.taskLimit.toNat :=
      u32Max_le_fs (hpb1.tlEq.symm ▸ hw.readLimLe) hpb1.inv'.readLimLe
    refine ite_elim_fs (P := InferKhmPost envAt isIO w E) (fun hSens => ?_) (fun hNs => ?_)
    · have hwF : WorkerInv envAt { w1 with maxReadLim := u32Max savedLim w1.maxReadLim } :=
        hpb1.inv'.withMaxReadLim hMaxLe
      exact ⟨⟨hpb1.arenaExt, hwF, hpb1.fvarSame, hpb1.epEq, hpb1.tlEq, hpb1.tcEq,
              (u32Max_spec_fs savedLim w1.maxReadLim).1,
              hpb1.argSpEq, hpb1.argCapEq, hpb1.argKept,
              hpb1.projSpEq, hpb1.projCapEq, hpb1.projKept, hpb1.envKept⟩,
             fun h => by rw [hSens] at h; exact Bool.noConfusion h⟩
    · obtain ⟨T, hTD, hSub, hSelf, hActT, hInf1⟩ := hCoreOk hNs
      extract_lets subReq w2
      have hCacheEntry : InferCacheEntry envAt (if isIO then .io else .full) w1.arena w1.fvars e tyOut subReq w1.taskCaps := by
        refine ⟨hNs, E, T, hE.mono hpb1.arenaExt, hTD, activeExpr_in_session hpb1.inv'.fvarValid ((hpb1.activeExpr_iff E).mpr hAct),
                hSub, hSelf, fun lim c d hlim hcomp hcs hOrdD => ?_⟩
        have hInf0 := hInf1 lim c hlim (hpb1.tcEq ▸ hcomp) (hpb1.arenaExt.env_eq_get ▸ hcs)
        have hOrdA : FVarsOrdered (· < w1.fvars.activeDepth.toNat) (renCanon w1.fvars E) :=
          activeExpr_renCanon_ordered hpb1.inv'.fvarValid hpb1.inv'.fvarChain ((hpb1.activeExpr_iff E).mpr hAct)
        exact khmInferLE_C_lower_lift (EnvExt.refl _) (hw.envSim.storeClosed lim)
          (Nat.min_le_right d _) (Nat.min_le_left d _) (fVarsOrdered_min hOrdD hOrdA) hInf0
      have hw2Inv : WorkerInv envAt w2 := by
        dsimp only [w2]
        cases isIO with
        | true =>
          rw [ite_true_fs]
          exact ⟨hpb1.inv'.epNe0, hpb1.inv'.arenaInv, hpb1.inv'.wmWF, hpb1.inv'.fvarValid, hpb1.inv'.fvarChain,
                 hpb1.inv'.fvarEntries, hpb1.inv'.whnfCoreInv, hpb1.inv'.whnfInv,
                 hpb1.inv'.rawWhnfInv, hpb1.inv'.deltaInv, hpb1.inv'.instInv,
                 hpb1.inv'.inferInv,
                 EpochMap32.insert_inv hpb1.inv'.inferIOInv hCacheEntry, hpb1.inv'.defeqInv, hpb1.inv'.lvlCacheInv,
                 hpb1.inv'.envSim, hpb1.inv'.capsSound, hMaxLe⟩
        | false =>
          rw [ite_false_fs]
          exact ⟨hpb1.inv'.epNe0, hpb1.inv'.arenaInv, hpb1.inv'.wmWF, hpb1.inv'.fvarValid, hpb1.inv'.fvarChain,
                 hpb1.inv'.fvarEntries, hpb1.inv'.whnfCoreInv, hpb1.inv'.whnfInv,
                 hpb1.inv'.rawWhnfInv, hpb1.inv'.deltaInv, hpb1.inv'.instInv,
                 EpochMap32.insert_inv hpb1.inv'.inferInv hCacheEntry, hpb1.inv'.inferIOInv, hpb1.inv'.defeqInv,
                 hpb1.inv'.lvlCacheInv, hpb1.inv'.envSim, hpb1.inv'.capsSound, hMaxLe⟩
      have hw2Fields : w2.arena = w1.arena ∧ w2.wm = w1.wm ∧ w2.fvars = w1.fvars ∧
          w2.curEpoch = w1.curEpoch ∧ w2.taskLimit = w1.taskLimit ∧ w2.taskCaps = w1.taskCaps ∧
          w2.maxReadLim = u32Max savedLim subReq := by
        dsimp only [w2]
        cases isIO with
        | true => rw [ite_true_fs]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        | false => rw [ite_false_fs]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨ha2, hwm2, hfv2, hep2, htl2, htc2, hmr2⟩ := hw2Fields
      refine ⟨⟨ha2 ▸ hpb1.arenaExt, hw2Inv, hfv2 ▸ hpb1.fvarSame, hep2.trans hpb1.epEq,
               htl2.trans hpb1.tlEq, htc2.trans hpb1.tcEq,
               by rw [hmr2]; exact (u32Max_spec_fs savedLim subReq).1,
               by rw [hwm2]; exact hpb1.argSpEq, by rw [hwm2]; exact hpb1.argCapEq,
               fun idx hidx => by rw [hwm2]; exact hpb1.argKept idx hidx,
               by rw [hwm2]; exact hpb1.projSpEq, by rw [hwm2]; exact hpb1.projCapEq,
               fun idx hidx => by rw [hwm2]; exact hpb1.projKept idx hidx,
               by rw [hwm2]; exact hpb1.envKept⟩,
              fun _ => ?_⟩
      rw [ha2, hfv2]
      refine ⟨T, hTD, hSub, hSelf, hActT, fun lim caps hlim hcomp hcs => ?_⟩
      rw [hmr2] at hlim
      exact hInf1 lim caps (Nat.le_trans (u32Max_spec_fs savedLim subReq).2.1 hlim) hcomp hcs

private theorem fVarsOrdered_instantiateList_closed {S : Nat → Prop} :
    ∀ {vs : List (Expr .anon)},
      (∀ v ∈ vs, v.bvarBound = 0 ∧ FVarsOrdered S v) →
      ∀ (e : Expr .anon) (k : Nat),
        FVarsOrdered S e → FVarsOrdered S (e.instantiateList vs k)
  | [], _, e, k, he => by rw [instantiateList_nil_fs]; exact he
  | a :: vs, hvs, e, k, he => by
    have ⟨haBv, haOrd⟩ := hvs a (List.Mem.head _)
    have hrest : ∀ v ∈ vs, v.bvarBound = 0 ∧ FVarsOrdered S v :=
      fun v hv => hvs v (List.Mem.tail _ hv)
    rw [instantiateList_cons_closed haBv (fun v hv => (hrest v hv).1) e k]
    exact fVarsOrdered_instantiate1 haOrd k (fVarsOrdered_instantiateList_closed hrest e (k + 1) he)

private theorem fVarsSub_instantiateList_closed {Target : Expr .anon}
    {vs : List (Expr .anon)} {e : Expr .anon} (k : Nat)
    (heSub : FVarsSub e Target) (heSelf : FVarsSelfOrdered e)
    (hvs : ∀ v ∈ vs, v.bvarBound = 0 ∧ FVarsSub v Target ∧ FVarsSelfOrdered v) :
    FVarsSub (e.instantiateList vs k) Target ∧
    FVarsSelfOrdered (e.instantiateList vs k) := by
  have hOrd := fVarsOrdered_instantiateList_closed (S := OccFVarExpr Target)
    (fun v hv => ⟨(hvs v hv).1, fVarsOrdered_iff_in_and_self.mpr ⟨(hvs v hv).2.1, (hvs v hv).2.2⟩⟩)
    e k (fVarsOrdered_iff_in_and_self.mpr ⟨heSub, heSelf⟩)
  exact fVarsOrdered_iff_in_and_self.mp hOrd

private theorem hasFvar_instantiateLevelParams_fs (ps : List LevelParam) (ls : List Level) :
    ∀ e : Expr .anon, (e.instantiateLevelParams ps ls).hasFvar = e.hasFvar
  | .bvar _ | .sort _ | .const _ _ | .lit _ => rfl
  | .fvar _ _ => rfl
  | .app f x => by
    simp only [Expr.instantiateLevelParams, Expr.hasFvar,
               hasFvar_instantiateLevelParams_fs ps ls f, hasFvar_instantiateLevelParams_fs ps ls x]
  | .lam t b _ | .forallE t b _ => by
    simp only [Expr.instantiateLevelParams, Expr.hasFvar,
               hasFvar_instantiateLevelParams_fs ps ls t, hasFvar_instantiateLevelParams_fs ps ls b]
  | .letE t v b _ => by
    simp only [Expr.instantiateLevelParams, Expr.hasFvar,
               hasFvar_instantiateLevelParams_fs ps ls t, hasFvar_instantiateLevelParams_fs ps ls v,
               hasFvar_instantiateLevelParams_fs ps ls b]
  | .proj _ _ s => by
    simp only [Expr.instantiateLevelParams, Expr.hasFvar, hasFvar_instantiateLevelParams_fs ps ls s]

private theorem levelEquivExpr_noLetE_right_fs {e₁ e₂ : Expr .anon} (h : LevelEquivExpr e₁ e₂) :
    NoLetE e₂ := by
  induction h with
  | bvar | sort _ | const _ | lit => trivial
  | fvar _ ih | proj _ ih => exact ih
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 => exact ⟨ih1, ih2⟩

private theorem levelEquivExpr_noLetE_left_fs {e₁ e₂ : Expr .anon} (h : LevelEquivExpr e₁ e₂) :
    NoLetE e₁ := by
  induction h with
  | bvar | sort _ | const _ | lit => trivial
  | fvar _ ih | proj _ ih => exact ih
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 => exact ⟨ih1, ih2⟩

private theorem noFVar_ordered_fs {S : Nat → Prop} {e : Expr .anon} (h : e.hasFvar = false) :
    FVarsOrdered S e := by
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => trivial
  | fvar _ _ => exact Bool.noConfusion h
  | app _ _ ih1 ih2 | lam _ _ _ ih1 ih2 | forallE _ _ _ ih1 ih2 =>
    have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h; exact ⟨ih1 h1, ih2 h2⟩
  | letE _ _ _ _ ih1 ih2 ih3 =>
    have ⟨h12, h3⟩ := Bool.or_eq_false_iff.mp h
    have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h12
    exact ⟨ih1 h1, ih2 h2, ih3 h3⟩
  | proj _ _ _ ih => exact ih h

private theorem noFVar_renFV_eq_self_fs (ρ : Nat → Nat) {e : Expr .anon} (h : e.hasFvar = false) :
    e.renFV ρ = e := by
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => rfl
  | fvar _ _ => exact Bool.noConfusion h
  | app _ _ ih1 ih2 | lam _ _ _ ih1 ih2 | forallE _ _ _ ih1 ih2 =>
    have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h
    simp only [Expr.renFV, ih1 h1, ih2 h2]
  | letE _ _ _ _ ih1 ih2 ih3 =>
    have ⟨h12, h3⟩ := Bool.or_eq_false_iff.mp h
    have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h12
    simp only [Expr.renFV, ih1 h1, ih2 h2, ih3 h3]
  | proj _ _ _ ih => simp only [Expr.renFV, ih h]

private theorem levelEquivExpr_hasFvar_fs {e₁ e₂ : Expr .anon} (h : LevelEquivExpr e₁ e₂) :
    e₁.hasFvar = e₂.hasFvar := by
  induction h with
  | bvar | fvar _ | sort _ | const _ | lit => rfl
  | proj _ ih => exact ih
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 => simp only [Expr.hasFvar, ih1, ih2]

private theorem occFVarExpr_instantiate1_mp {v : Expr .anon} {u : Nat} {e : Expr .anon} {k : Nat}
    (h : OccFVarExpr (e.instantiate1 v k) u) : OccFVarExpr e u ∨ OccFVarExpr v u := by
  induction e generalizing k with
  | bvar i =>
    unfold Expr.instantiate1 at h
    split at h
    · exact Or.inr h
    · split at h <;> exact False.elim h
  | fvar _ _ => exact Or.inl h
  | sort _ | const _ _ | lit _ => exact False.elim h
  | app _ _ ih1 ih2 =>
    rcases h with hf | hx
    · exact (ih1 hf).imp Or.inl id
    · exact (ih2 hx).imp Or.inr id
  | lam _ _ _ ih1 ih2 | forallE _ _ _ ih1 ih2 =>
    rcases h with ht | hb
    · exact (ih1 ht).imp Or.inl id
    · exact (ih2 hb).imp Or.inr id
  | letE _ _ _ _ ih1 ih2 ih3 =>
    rcases h with ht | hw | hb
    · exact (ih1 ht).imp Or.inl id
    · exact (ih2 hw).imp (fun h => Or.inr (Or.inl h)) id
    · exact (ih3 hb).imp (fun h => Or.inr (Or.inr h)) id
  | proj _ _ _ ih => exact ih h

private theorem arenaInv_of_lvl_only {a a' : ConIxArena} (hi : ArenaInv a)
    (hext : ArenaExt a a') (hexpr : a'.scratchExprs = a.scratchExprs) (hlvl : ArenaLvlInv a') :
    ArenaInv a' :=
  arenaInv_of_same_exprCount hi hext hlvl (hexpr ▸ hi.sizesOk) (by rw [hexpr])

private theorem fireSem_levelEquiv {entry : ProjEntry .anon} {us₁ us₂ : List Level}
    (h : LevelEquivList us₁ us₂) (hf : FireSem entry us₁) : FireSem entry us₂ := by
  intro hss φ
  rw [Level.eval_subst, ← show Level.substFn φ entry.levelParams us₁ = Level.substFn φ entry.levelParams us₂ from
        funext (Level.substFn_of_evalEqList entry.levelParams (h φ)), ← Level.eval_subst]
  exact hf hss φ

private theorem projTypeAt_levelEquiv (entry : ProjEntry .anon) (hnl : NoLetE entry.body)
    {us₁ us₂ : List Level} {as₁ as₂ : List (Expr .anon)} {p₁ p₂ : Expr .anon}
    (hus : LevelEquivList us₁ us₂) (has : LevelEquivExpr.LevelEquivExprList as₁ as₂)
    (hp : LevelEquivExpr p₁ p₂) :
    LevelEquivExpr (entry.typeAt us₁ as₁ p₁) (entry.typeAt us₂ as₂ p₂) :=
  levelEquivExpr_instantiateList (.cons hp (levelEquivExprList_reverse has)) 0
    (LevelEquivExpr.instantiateLevelParams_congr entry.levelParams hus (noLetE_levelEquiv_refl hnl))

private theorem mkAppN_cons_fs (f a : Expr .anon) (rest : List (Expr .anon)) :
    Expr.mkAppN f (a :: rest) = Expr.mkAppN (.app f a) rest := rfl

private theorem inferSpineWalkKhm_step {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel) :
    ∀ (isIO : Bool) (w : ConIxWorker) (curTy : ExprId)
      (argBase argCount k envBase envLen : UInt32)
      (CurTy CurHead : Expr .anon) (args envVals : List (Expr .anon)),
      WorkerInv envAt w →
      ExprDenotes w.arena curTy CurTy →
      WmEnvSliceDenotes w.arena w.wm envBase envLen envVals →
      w.wm.envSp.toNat = envBase.toNat + envLen.toNat →
      ArgStackDenotes w.arena w.wm argBase w.wm.argSp args →
      w.wm.argSp.toNat = argBase.toNat + argCount.toNat →
      k.toNat ≤ argCount.toNat →
      ActiveExpr w.fvars CurHead →
      ActiveExpr w.fvars CurTy →
      (∀ v ∈ envVals, ActiveExpr w.fvars v) →
      (∀ a ∈ args.drop k.toNat, ActiveExpr w.fvars a) →
      FVarsSub CurTy CurHead →
      (∀ v ∈ envVals, FVarsSub v CurHead) →
      (∀ (lim caps : UInt32),
        w.maxReadLim.toNat ≤ lim.toNat →
        capsCompatible w.taskCaps caps = true →
        CapsSound w.arena.env envAt lim caps →
        KhmInferLE_C (envAt lim) (if isIO then .io else .full) w.fvars.activeDepth.toNat
          (renCanon w.fvars CurHead) (renCanon w.fvars (CurTy.instantiateList envVals 0))) →
      InferSpinePost envAt isIO w argBase envBase (Expr.mkAppN CurHead (args.drop k.toNat))
        (inferSpineWalkKhm (fuel + 1) isIO w curTy argBase argCount k envBase envLen) := by
  intro isIO w curTy argBase argCount k envBase envLen CurTy CurHead args envVals
    hw hCurTy hEnv hEnvSp hArgs hArgSp hkLe hActHead hActCurTy hActEnv hActArgs hSubCurTy hSubEnv hInfHead
  obtain ⟨rest, _, _, _, _, _, _, _, _, _, hEq, _, _, _, _, _, _, _⟩ := fastBrec_all_eqs fuel
  rw [congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun hEq isIO) w) curTy) argBase) argCount) k) envBase) envLen]
  refine unfold_brec_step_fs (M := FastBrecM)
    (P := InferSpinePost envAt isIO w argBase envBase (Expr.mkAppN CurHead (args.drop k.toNat)))
    (fun m bm => inferSpineWalkKhm._f m bm isIO w curTy argBase argCount k envBase envLen)
    (fun m bm hm hbm => ?_)
  delta inferSpineWalkKhm._f
  refine whnfKhm_match3_elim_fs (M := FastBrecM)
    (P := InferSpinePost envAt isIO w argBase envBase (Expr.mkAppN CurHead (args.drop k.toNat)))
    m (fun n b' hm' hb' => ?_) (hm ▸ Nat.succ_ne_zero fuel)
  cases hm; cases hm'; cases hbm; cases hb'
  simp (config := { iota := false, zeta := false, zetaDelta := false, decide := false }) only
  let Target := Expr.mkAppN CurHead (args.drop k.toNat)
  have hArgsLen : args.length = argCount.toNat := by have := hArgs.2.2.1; omega
  have hEnvBv0 : ∀ v ∈ envVals, v.bvarBound = 0 := by
    intro v hv
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hv
    exact (hEnv.2.2 idx hidx).2
  have hFailAt : ∀ (wX : ConIxWorker) (aX : ConIxArena) (wmX : WmArea),
      ArenaExt w.arena wX.arena → WorkerInv envAt wX → FVarSameActive w.fvars wX.fvars →
      wX.curEpoch = w.curEpoch → wX.taskLimit = w.taskLimit → wX.taskCaps = w.taskCaps →
      w.maxReadLim.toNat ≤ wX.maxReadLim.toNat →
      ArenaExt wX.arena aX → ArenaInv aX → wmX.WellFormed →
      wmX.argCap = w.wm.argCap →
      (∀ idx : UInt32, idx.toNat < argBase.toNat → wmX.argAt idx = w.wm.argAt idx) →
      wmX.projSp = w.wm.projSp → wmX.projCap = w.wm.projCap →
      (∀ idx : Nat, idx < w.wm.projSp.toNat →
        wmX.projStruct.getD idx 0 = w.wm.projStruct.getD idx 0 ∧
        wmX.projField.getD idx 0 = w.wm.projField.getD idx 0 ∧
        wmX.projArgMark.getD idx 0 = w.wm.projArgMark.getD idx 0) →
      wmX.envCap = w.wm.envCap →
      (∀ idx : UInt32, idx.toNat < envBase.toNat → wmX.envAt idx = w.wm.envAt idx) →
      InferSpinePost envAt isIO w argBase envBase Target
        ({ wX with arena := aX, wm := (wmX.setEnvSp envBase).setArgSp argBase }, fallbackSentinel32) := by
    intro wX aX wmX hextW hwX hfvW hepW htlW htcW hmrW hextA hiA hwmX haC haK hpSp hpC hpK heC heK
    have hwmR : ((wmX.setEnvSp envBase).setArgSp argBase).WellFormed :=
      WmArea.setArgSp_wf (WmArea.setEnvSp_wf hwmX (by rw [heC]; exact Nat.le_trans (by omega : envBase.toNat ≤ w.wm.envSp.toNat) hw.wmWF.2.2.1))
        (by dsimp only [WmArea.setEnvSp]; rw [haC]; exact Nat.le_trans (by omega : argBase.toNat ≤ w.wm.argSp.toNat) hw.wmWF.1)
    exact ⟨hextW.trans hextA, hwX.withArenaWm hextA hiA hwmR, hfvW, hepW, htlW, htcW, hmrW,
           rfl, haC, haK, hpSp, hpC, hpK, rfl, heC, heK,
           fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
  -- Base case: `argCount ≤ k`
  refine ite_elim_fs (P := InferSpinePost envAt isIO w argBase envBase Target) (fun hle => ?_) (fun hlt => ?_)
  · have hkGe : argCount.toNat ≤ k.toNat := (u32Le_eq_true _ _).mp hle
    have hDropNil : args.drop k.toNat = [] := List.drop_of_length_le (by omega)
    have hTargetEq : Target = CurHead := by dsimp only [Target]; rw [hDropNil]; rfl
    rcases hrIE : w.runWmInstEnv envBase envLen 1024 curTy with ⟨w1', resTy⟩
    obtain ⟨a1, hrB, rfl⟩ := runWmInstEnv_inv hrIE
    dsimp (config := { proj := false, zeta := false, zetaDelta := false, etaStruct := .none }) only [inferSpineWalkKhm.match_1]
    have hResInv : ArenaExt w.arena a1 ∧ ArenaInv a1 ∧
        (isSentinel32 resTy = false → ExprDenotes a1 resTy (CurTy.instantiateList envVals 0)) := by
      dsimp only [BEq.beq] at hrB
      split at hrB
      · rename_i h0
        cases hrB
        have hlen0 : envVals.length = 0 := by rw [hEnv.1, of_decide_eq_true h0]; rfl
        have hnil : envVals = [] := List.eq_nil_of_length_eq_zero hlen0
        exact ⟨ArenaExt.refl _, hw.arenaInv, fun _ => by rw [hnil, instantiateList_nil_fs]; exact hCurTy⟩
      · have hiE := wmInstEnv_sound w.wm envBase envLen w.curEpoch 1024 w.arena 0 curTy hw.arenaInv hEnv hCurTy (by decide)
        rw [hrB] at hiE
        exact hiE
    obtain ⟨hext1, hi1, hResOk⟩ := hResInv
    have hwmR : ((w.wm.setEnvSp envBase).setArgSp argBase).WellFormed :=
      WmArea.setArgSp_wf (WmArea.setEnvSp_wf hw.wmWF (Nat.le_trans (by omega : envBase.toNat ≤ w.wm.envSp.toNat) hw.wmWF.2.2.1))
        (by dsimp only [WmArea.setEnvSp]; exact Nat.le_trans (by omega : argBase.toNat ≤ w.wm.argSp.toNat) hw.wmWF.1)
    refine ⟨hext1, hw.withArenaWm hext1 hi1 hwmR, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
            rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, rfl, rfl, fun _ _ => rfl, fun hns => ?_⟩
    have hResD := hResOk hns
    have ⟨hSubR, hSelfR⟩ := fVarsSub_instantiateList_closed (Target := CurHead) 0 hSubCurTy
      (fVarsOrdered_iff_in_and_self.mp hActCurTy).2
      (fun v hv => ⟨hEnvBv0 v hv, hSubEnv v hv, (fVarsOrdered_iff_in_and_self.mp (hActEnv v hv)).2⟩)
    have hActR : ActiveExpr w.fvars (CurTy.instantiateList envVals 0) :=
      fVarsOrdered_instantiateList_closed (fun v hv => ⟨hEnvBv0 v hv, hActEnv v hv⟩) CurTy 0 hActCurTy
    refine ⟨CurTy.instantiateList envVals 0, hResD, hTargetEq ▸ hSubR, hSelfR, hActR, fun lim caps hlim hcomp hcs => ?_⟩
    rw [hTargetEq]
    exact hInfHead lim caps hlim hcomp hcs
  -- Step case: `k < argCount`
  · have hkLt : k.toNat < argCount.toNat := by
      cases Nat.lt_or_ge k.toNat argCount.toNat with
      | inl h => exact h
      | inr h => rw [(u32Le_eq_true _ _).mpr h] at hlt; exact Bool.noConfusion hlt
    have hPairPi : ∃ w1 piTy curEnvLen,
        (if (w.arena.exprTag curTy == etagForallE) = true then (w, curTy, envLen)
         else
          inferSpineWalkKhm.match_1 (fun _ => ConIxWorker × ExprId × UInt32)
            (w.runWmInstEnv envBase envLen 1024 curTy)
            fun wMat0 matTy =>
              let wMat := { wMat0 with wm := wMat0.wm.setEnvSp envBase }
              if isSentinel32 matTy = true then (wMat, fallbackSentinel32, 0)
              else
                whnfKhm.match_1 (fun _ => ConIxWorker × ExprId × UInt32) (whnfKhm fuel true wMat matTy)
                  fun wW wh => (wW, wh, 0)) = (w1, piTy, curEnvLen) ∧
        ArenaExt w.arena w1.arena ∧ WorkerInv envAt w1 ∧ FVarSameActive w.fvars w1.fvars ∧
        w1.curEpoch = w.curEpoch ∧ w1.taskLimit = w.taskLimit ∧ w1.taskCaps = w.taskCaps ∧
        w.maxReadLim.toNat ≤ w1.maxReadLim.toNat ∧
        w1.wm.argSp = w.wm.argSp ∧ w1.wm.argCap = w.wm.argCap ∧
        (∀ idx : UInt32, idx.toNat < w.wm.argSp.toNat → w1.wm.argAt idx = w.wm.argAt idx) ∧
        w1.wm.projSp = w.wm.projSp ∧ w1.wm.projCap = w.wm.projCap ∧
        (∀ idx : Nat, idx < w.wm.projSp.toNat →
          w1.wm.projStruct.getD idx 0 = w.wm.projStruct.getD idx 0 ∧
          w1.wm.projField.getD idx 0 = w.wm.projField.getD idx 0 ∧
          w1.wm.projArgMark.getD idx 0 = w.wm.projArgMark.getD idx 0) ∧
        w1.wm.envSp.toNat = envBase.toNat + curEnvLen.toNat ∧
        w1.wm.envCap = w.wm.envCap ∧
        (∀ idx : UInt32, idx.toNat < envBase.toNat → w1.wm.envAt idx = w.wm.envAt idx) ∧
        (isSentinel32 piTy = false →
          ∃ (PiTy : Expr .anon) (envVals1 : List (Expr .anon)),
            ExprDenotes w1.arena piTy PiTy ∧
            WmEnvSliceDenotes w1.arena w1.wm envBase curEnvLen envVals1 ∧
            ActiveExpr w1.fvars PiTy ∧ (∀ v ∈ envVals1, ActiveExpr w1.fvars v) ∧
            FVarsSub PiTy CurHead ∧ (∀ v ∈ envVals1, FVarsSub v CurHead) ∧
            ∀ (lim caps : UInt32), w1.maxReadLim.toNat ≤ lim.toNat →
              capsCompatible w.taskCaps caps = true → CapsSound w.arena.env envAt lim caps →
              KhmInferLE_C (envAt lim) (if isIO then .io else .full) w1.fvars.activeDepth.toNat
                (renCanon w1.fvars CurHead) (renCanon w1.fvars (PiTy.instantiateList envVals1 0)) ∨
              ∃ T0 : Expr .anon,
                KhmInferLE_C (envAt lim) (if isIO then .io else .full) w1.fvars.activeDepth.toNat
                  (renCanon w1.fvars CurHead) T0 ∧
                KhmRedLE_C (envAt lim) w1.fvars.activeDepth.toNat T0 (renCanon w1.fvars (PiTy.instantiateList envVals1 0))) := by
      cases htagF : (w.arena.exprTag curTy == etagForallE) with
      | true =>
        rw [ite_true_fs]
        exact ⟨w, curTy, envLen, rfl, ArenaExt.refl _, hw, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
               rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩,
               hEnvSp, rfl, fun _ _ => rfl, fun _ =>
               ⟨CurTy, envVals, hCurTy, hEnv, hActCurTy, hActEnv, hSubCurTy, hSubEnv,
                fun lim caps hlim hcomp hcs => Or.inl (hInfHead lim caps hlim hcomp hcs)⟩⟩
      | false =>
        rw [ite_false_fs]
        rcases hrM : w.runWmInstEnv envBase envLen 1024 curTy with ⟨wMat0, matTy⟩
        obtain ⟨aMat, hrB, rfl⟩ := runWmInstEnv_inv hrM
        dsimp (config := { proj := false, zeta := false, zetaDelta := false, etaStruct := .none }) only [inferSpineWalkKhm.match_1]
        have hMatInv : ArenaExt w.arena aMat ∧ ArenaInv aMat ∧
            (isSentinel32 matTy = false → ExprDenotes aMat matTy (CurTy.instantiateList envVals 0)) := by
          dsimp only [BEq.beq] at hrB
          split at hrB
          · rename_i h0
            cases hrB
            have hlen0 : envVals.length = 0 := by rw [hEnv.1, of_decide_eq_true h0]; rfl
            exact ⟨ArenaExt.refl _, hw.arenaInv, fun _ => by rw [List.eq_nil_of_length_eq_zero hlen0, instantiateList_nil_fs]; exact hCurTy⟩
          · have hiE := wmInstEnv_sound w.wm envBase envLen w.curEpoch 1024 w.arena 0 curTy hw.arenaInv hEnv hCurTy (by decide)
            rw [hrB] at hiE; exact hiE
        obtain ⟨hextM, hiM, hMatOk⟩ := hMatInv
        have hwmM : (w.wm.setEnvSp envBase).WellFormed :=
          WmArea.setEnvSp_wf hw.wmWF (Nat.le_trans (by omega : envBase.toNat ≤ w.wm.envSp.toNat) hw.wmWF.2.2.1)
        let wMat := { w with arena := aMat, wm := w.wm.setEnvSp envBase }
        have hwMat : WorkerInv envAt wMat := hw.withArenaWm hextM hiM hwmM
        cases hsm : isSentinel32 matTy with
        | true =>
          rw [ite_true_fs]
          exact ⟨wMat, fallbackSentinel32, 0, rfl, hextM, hwMat, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
                 rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩,
                 by change envBase.toNat = envBase.toNat + (0 : UInt32).toNat; simp, rfl, fun _ _ => rfl,
                 fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
        | false =>
          rw [ite_false_fs]
          have hMatD := hMatOk hsm
          have hActMat : ActiveExpr wMat.fvars (CurTy.instantiateList envVals 0) :=
            fVarsOrdered_instantiateList_closed (fun v hv => ⟨hEnvBv0 v hv, hActEnv v hv⟩) CurTy 0 hActCurTy
          have ⟨hSubMat, _⟩ := fVarsSub_instantiateList_closed (Target := CurHead) 0 hSubCurTy
            (fVarsOrdered_iff_in_and_self.mp hActCurTy).2
            (fun v hv => ⟨hEnvBv0 v hv, hSubEnv v hv, (fVarsOrdered_iff_in_and_self.mp (hActEnv v hv)).2⟩)
          have hW := ih.hWhnf true wMat matTy (CurTy.instantiateList envVals 0) hwMat hMatD hActMat
          rcases hrW : whnfKhm fuel true wMat matTy with ⟨wW, wh⟩
          rw [hrW] at hW
          delta whnfKhm.match_1; rw [prod_casesOn_mk_fs]
          obtain ⟨hpbW, hWOk⟩ := hW
          refine ⟨wW, wh, 0, rfl, hextM.trans hpbW.arenaExt, hpbW.inv', hpbW.fvarSame,
                  hpbW.epEq, hpbW.tlEq, hpbW.tcEq, hpbW.mrLe,
                  hpbW.argSpEq, hpbW.argCapEq, hpbW.argKept,
                  hpbW.projSpEq, hpbW.projCapEq, hpbW.projKept,
                  by rw [hpbW.envKept.1]; change envBase.toNat = envBase.toNat + (0 : UInt32).toNat; simp,
                  hpbW.envKept.2.1, fun idx hidx => hpbW.envKept.2.2 idx hidx, fun hnsW => ?_⟩
          obtain ⟨Wh, hWhD, hSubWh, _, hActWh, hRedWh⟩ := hWOk hnsW
          refine ⟨Wh, [], hWhD, ⟨rfl, by rw [hpbW.envKept.1]; change envBase.toNat + (0 : UInt32).toNat ≤ envBase.toNat; simp,
                                 fun _ hi => by simp at hi⟩,
                  hActWh, (fun _ h => nomatch h), fVarsSub_trans hSubWh hSubMat, (fun _ h => nomatch h),
                  fun lim caps hlim hcomp hcs => Or.inr ⟨renCanon wW.fvars (CurTy.instantiateList envVals 0), ?_, ?_⟩⟩
          · rw [hpbW.activeDepth_eq, hpbW.renCanon_eq hwMat hActHead, hpbW.renCanon_eq hwMat hActMat]
            exact hInfHead lim caps (Nat.le_trans hpbW.mrLe hlim) hcomp hcs
          · rw [instantiateList_nil_fs]
            exact hRedWh lim caps hlim hcomp (hextM.env_eq_get ▸ hcs)
    obtain ⟨w1, piTy, curEnvLen, hrPi, hext1, hw1, hfv1, hep1, htl1, htc1, hmr1,
            haSp1, haC1, haK1, hpSp1, hpC1, hpK1, heSp1, heC1, heK1, hPiOk⟩ := hPairPi
    rw [hrPi]; delta inferSpineWalkKhm.match_5; rw [prod_casesOn_mk_fs]
    refine ite_elim_fs (P := InferSpinePost envAt isIO w argBase envBase Target)
      (fun _ => hFailAt w1 w1.arena w1.wm hext1 hw1 hfv1 hep1 htl1 htc1 hmr1 (ArenaExt.refl _) hw1.arenaInv hw1.wmWF
        haC1 (fun idx hidx => haK1 idx (by omega)) hpSp1 hpC1 hpK1 heC1 heK1)
      (fun hchkPi => ?_)
    have ⟨hnsPi, hneF⟩ := Bool.or_eq_false_iff.mp hchkPi
    have htagPi : w1.arena.exprTag piTy = etagForallE := by
      cases hb : (w1.arena.exprTag piTy == etagForallE) with
      | true => exact (beqU32_eq_true _ _).mp hb
      | false =>
        have : (w1.arena.exprTag piTy != etagForallE) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
        rw [this] at hneF; exact Bool.noConfusion hneF
    obtain ⟨PiTy, envVals1, hPiD, hEnv1, hActPi, hActEnv1, hSubPi, hSubEnv1, hInfPi⟩ := hPiOk hnsPi
    have hEnv1Bv0 : ∀ v ∈ envVals1, v.bvarBound = 0 := by
      intro v hv; obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hv; exact (hEnv1.2.2 idx hidx).2
    cases hPiD with
    | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
    | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _
    | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
    | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [htagPi] at ht; exact absurd ht (by decide)
    | @forallE _ _ _ DomRaw CodBody _ _ ha0 ha1 hDomRawD hCodBodyD =>
      extract_lets domRaw codBody pw arg
      have hDomRawD' : ExprDenotes w1.arena domRaw DomRaw := by dsimp only [domRaw]; rw [ha0]; exact hDomRawD
      have hCodBodyD' : ExprDenotes w1.arena codBody CodBody := by dsimp only [codBody]; rw [ha1]; exact hCodBodyD
      let Arg := args[k.toNat]'(by omega)
      have hDropCons : args.drop k.toNat = Arg :: args.drop (k.toNat + 1) := by
        simpa only [Arg] using List.drop_eq_getElem_cons (by omega : k.toNat < args.length)
      have hActArg : ActiveExpr w1.fvars Arg :=
        (hfv1.activeExpr_iff Arg).mpr (hActArgs Arg (by rw [hDropCons]; exact List.Mem.head _))
      have hArgD : ExprDenotes w1.arena arg Arg := by
        dsimp only [arg]
        have hlt32 := w.wm.argSp.toNat_lt
        have h1n : (1 : UInt32).toNat = 1 := rfl
        have hadd : argBase + argCount = w.wm.argSp :=
          u32_eq_of_toNat_eq_fs (by rw [u32_add_toNat_fs (by omega), hArgSp])
        have hidxLt : (argBase + argCount - (1 : UInt32) - k).toNat < w.wm.argSp.toNat := by
          rw [hadd]
          have hs1 : (w.wm.argSp - (1 : UInt32)).toNat = w.wm.argSp.toNat - 1 := u32_sub_toNat_fs (by omega)
          rw [u32_sub_toNat_fs (by omega), hs1]; omega
        rw [haK1 _ hidxLt, hadd]
        have hEqK : k = UInt32.ofNat k.toNat := u32_eq_of_toNat_eq_fs (by rw [u32_ofNat_toNat_fs (by omega)])
        rw [hEqK]
        exact (hArgs.2.2.2 k.toNat (by omega)).mono hext1
      refine ite_elim_fs (P := InferSpinePost envAt isIO w argBase envBase Target)
        (fun _ => hFailAt w1 w1.arena w1.wm hext1 hw1 hfv1 hep1 htl1 htc1 hmr1 (ArenaExt.refl _) hw1.arenaInv hw1.wmWF
          haC1 (fun idx hidx => haK1 idx (by omega)) hpSp1 hpC1 hpK1 heC1 heK1)
        (fun hclArgN => ?_)
      have hclArg : w1.arena.isClosedExact arg = true := by
        cases h : w1.arena.isClosedExact arg <;> simp [h] at hclArgN ⊢
      have hArgBv0 : Arg.bvarBound = 0 := bvarBound_zero_of_isClosedExact hw1.arenaInv hArgD hclArg
      have hPairArg : ∃ w2 okArg,
          (if (isIO && pw == pwCodeNever) = true then (w1, acceptVerdict32)
           else
            inferSpineWalkKhm.match_1 (fun _ => ConIxWorker × UInt32)
              (if (curEnvLen == (0 : UInt32) || w1.arena.isClosedExact domRaw) = true then ⟨w1, domRaw⟩
               else w1.runWmInstEnv envBase curEnvLen 1024 domRaw)
              fun wDom domMat =>
                if isSentinel32 domMat = true then (wDom, fallbackVerdict32)
                else
                  whnfKhm.match_1 (fun _ => ConIxWorker × UInt32) (inferKhm fuel isIO wDom arg) fun wA ta =>
                    if isSentinel32 ta = true then (wA, fallbackVerdict32)
                    else defEqKhm fuel wA ta domMat) = (w2, okArg) ∧
          WorkerPostBase envAt w1 w2 ∧
          (okArg = acceptVerdict32 →
            (isIO = true ∧ (decodePwCode8 (w1.arena.exprPwCode piTy)).isNever = true) ∨
            ∀ (lim caps : UInt32), w2.maxReadLim.toNat ≤ lim.toNat →
              capsCompatible w1.taskCaps caps = true → CapsSound w1.arena.env envAt lim caps →
              ∃ Ta : Expr .anon,
                KhmInfer (envAt lim) (if isIO then .io else .full) w2.fvars.activeDepth.toNat
                  (renCanon w2.fvars Arg) Ta ∧
                KhmDefEq (envAt lim) w2.fvars.activeDepth.toNat Ta
                  (renCanon w2.fvars (DomRaw.instantiateList envVals1 0))) := by
        cases hskip : (isIO && pw == pwCodeNever) with
        | true =>
          rw [ite_true_fs]
          have ⟨hioT, hpwN⟩ := (Bool.and_eq_true _ _).mp hskip
          have hpwEq : pw = pwCodeNever := (beqU32_eq_true _ _).mp hpwN
          exact ⟨w1, acceptVerdict32, rfl, WorkerPostBase.refl hw1, fun _ =>
            Or.inl ⟨hioT, by dsimp only [pw] at hpwEq; rw [hpwEq]; rfl⟩⟩
        | false =>
          rw [ite_false_fs]
          have hPairDom : ∃ aDom domMat,
              (if (curEnvLen == (0 : UInt32) || w1.arena.isClosedExact domRaw) = true then ⟨w1, domRaw⟩
               else w1.runWmInstEnv envBase curEnvLen 1024 domRaw) = ⟨{ w1 with arena := aDom }, domMat⟩ ∧
              ArenaExt w1.arena aDom ∧ ArenaInv aDom ∧
              (isSentinel32 domMat = false → ExprDenotes aDom domMat (DomRaw.instantiateList envVals1 0)) := by
            cases hsd : (curEnvLen == (0 : UInt32) || w1.arena.isClosedExact domRaw) with
            | true =>
              rw [ite_true_fs]
              refine ⟨w1.arena, domRaw, rfl, ArenaExt.refl _, hw1.arenaInv, fun _ => ?_⟩
              rcases (Bool.or_eq_true _ _).mp hsd with h0 | hclD
              · have hlen0 : envVals1.length = 0 := by rw [hEnv1.1]; exact congrArg UInt32.toNat ((beqU32_eq_true _ _).mp h0)
                rw [List.eq_nil_of_length_eq_zero hlen0, instantiateList_nil_fs]; exact hDomRawD'
              · rw [isClosedExact_instantiateList_eq_self hw1.arenaInv hDomRawD' hclD]; exact hDomRawD'
            | false =>
              rw [ite_false_fs]
              rcases hriD : w1.runWmInstEnv envBase curEnvLen 1024 domRaw with ⟨wDom0, domMat⟩
              obtain ⟨aDom, hrBD, rfl⟩ := runWmInstEnv_inv hriD
              refine ⟨aDom, domMat, rfl, ?_⟩
              dsimp only [BEq.beq] at hrBD
              split at hrBD
              · rename_i h0
                cases hrBD
                have hlen0 : envVals1.length = 0 := by rw [hEnv1.1, of_decide_eq_true h0]; rfl
                exact ⟨ArenaExt.refl _, hw1.arenaInv, fun _ => by rw [List.eq_nil_of_length_eq_zero hlen0, instantiateList_nil_fs]; exact hDomRawD'⟩
              · have hiD := wmInstEnv_sound w1.wm envBase curEnvLen w1.curEpoch 1024 w1.arena 0 domRaw hw1.arenaInv hEnv1 hDomRawD' (by decide)
                rw [hrBD] at hiD; exact hiD
          obtain ⟨aDom, domMat, hrDom, hextD, hiD, hDomOk⟩ := hPairDom
          rw [hrDom]
          dsimp (config := { proj := false, zeta := false, zetaDelta := false, etaStruct := .none }) only [inferSpineWalkKhm.match_1]
          let wDom := { w1 with arena := aDom }
          have hpbD : WorkerPostBase envAt w1 wDom :=
            ⟨hextD, hw1.withArena hextD hiD, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
             rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, WmEnvKept.refl _⟩
          cases hsdm : isSentinel32 domMat with
          | true =>
            rw [ite_true_fs]
            exact ⟨wDom, fallbackVerdict32, rfl, hpbD, fun h => absurd h acceptVerdict_ne_fallback_fs⟩
          | false =>
            rw [ite_false_fs]
            have hDomMatD := hDomOk hsdm
            have hActDomMat : ActiveExpr w1.fvars (DomRaw.instantiateList envVals1 0) :=
              fVarsOrdered_instantiateList_closed (fun v hv => ⟨hEnv1Bv0 v hv, hActEnv1 v hv⟩) DomRaw 0 hActPi.1
            have hIA := ih.hInfer isIO wDom arg Arg (hw1.withArena hextD hiD) (hArgD.mono hextD) hActArg
            rcases hrIA : inferKhm fuel isIO wDom arg with ⟨wA, ta⟩
            rw [hrIA] at hIA
            delta whnfKhm.match_1; rw [prod_casesOn_mk_fs]
            obtain ⟨hpbA, hIAOk⟩ := hIA
            cases hsta : isSentinel32 ta with
            | true =>
              rw [ite_true_fs]
              exact ⟨wA, fallbackVerdict32, rfl, hpbD.trans hpbA, fun h => absurd h acceptVerdict_ne_fallback_fs⟩
            | false =>
              rw [ite_false_fs]
              obtain ⟨Ta, hTaD, _, _, hActTa, hInfA⟩ := hIAOk hsta
              have hDE := ih.hDefEq wA ta domMat Ta (DomRaw.instantiateList envVals1 0) hpbA.inv'
                hTaD (hDomMatD.mono hpbA.arenaExt) hActTa ((hpbA.activeExpr_iff _).mpr hActDomMat)
              rcases hrDE : defEqKhm fuel wA ta domMat with ⟨w2, okArg⟩
              rw [hrDE] at hDE
              obtain ⟨hpb2, hDEOk⟩ := hDE
              refine ⟨w2, okArg, rfl, (hpbD.trans hpbA).trans hpb2, fun hacc => Or.inr (fun lim caps hlim hcomp hcs => ?_)⟩
              obtain ⟨Ka, hInfKa, hKaLE⟩ := hInfA lim caps (Nat.le_trans hpb2.mrLe hlim) hcomp (hextD.env_eq_get ▸ hcs)
              have hDE2 := hDEOk hacc lim caps hlim (hpbA.tcEq ▸ hcomp) ((hextD.trans hpbA.arenaExt).env_eq_get ▸ hcs)
              rw [hpb2.renCanon_eq hpbA.inv' hActTa] at hDE2
              refine ⟨Ka, ?_, khmDefEq_levelEquiv (hw.envSim.storeNoLetE lim) hDE2 hKaLE.symm (noLetE_levelEquiv_refl (renCanon_noLetE _ _))⟩
              rw [hpb2.activeDepth_eq, hpb2.renCanon_eq hpbA.inv' ((hpbA.activeExpr_iff Arg).mpr hActArg)]
              exact hInfKa
      obtain ⟨w2, okArg, hrArg, hpb2, hArgOk⟩ := hPairArg
      rw [hrArg]; delta whnfResumeLoop.match_6; rw [prod_casesOn_mk_fs]
      have hFailW2 : ∀ (wmX : WmArea), wmX.WellFormed → wmX.argCap = w2.wm.argCap →
          (∀ idx : UInt32, idx.toNat < argBase.toNat → wmX.argAt idx = w2.wm.argAt idx) →
          wmX.projSp = w2.wm.projSp → wmX.projCap = w2.wm.projCap →
          (∀ idx : Nat, idx < w2.wm.projSp.toNat →
            wmX.projStruct.getD idx 0 = w2.wm.projStruct.getD idx 0 ∧
            wmX.projField.getD idx 0 = w2.wm.projField.getD idx 0 ∧
            wmX.projArgMark.getD idx 0 = w2.wm.projArgMark.getD idx 0) →
          wmX.envCap = w2.wm.envCap →
          (∀ idx : UInt32, idx.toNat < envBase.toNat → wmX.envAt idx = w2.wm.envAt idx) →
          InferSpinePost envAt isIO w argBase envBase Target
            ({ w2 with wm := (wmX.setEnvSp envBase).setArgSp argBase }, fallbackSentinel32) := by
        intro wmX hwmX haCX haKX hpSpX hpCX hpKX heCX heKX
        exact hFailAt w2 w2.arena wmX (hext1.trans hpb2.arenaExt) hpb2.inv' (hfv1.trans hpb2.fvarSame)
          (hpb2.epEq.trans hep1) (hpb2.tlEq.trans htl1) (hpb2.tcEq.trans htc1) (Nat.le_trans hmr1 hpb2.mrLe)
          (ArenaExt.refl _) hpb2.inv'.arenaInv hwmX (haCX.trans (hpb2.argCapEq.trans haC1))
          (fun idx hidx => (haKX idx hidx).trans ((hpb2.argKept idx (by rw [haSp1]; omega)).trans (haK1 idx (by omega))))
          (hpSpX.trans (hpb2.projSpEq.trans hpSp1)) (hpCX.trans (hpb2.projCapEq.trans hpC1))
          (fun idx hidx => by
            have ⟨p1, p2, p3⟩ := hpKX idx (by rw [hpb2.projSpEq, hpSp1]; exact hidx)
            have ⟨q1, q2, q3⟩ := hpb2.projKept idx (by rw [hpSp1]; exact hidx)
            exact ⟨p1.trans (q1.trans (hpK1 idx hidx).1),
                   p2.trans (q2.trans (hpK1 idx hidx).2.1),
                   p3.trans (q3.trans (hpK1 idx hidx).2.2)⟩)
          (heCX.trans (hpb2.envKept.2.1.trans heC1))
          (fun idx hidx => (heKX idx hidx).trans ((hpb2.envKept.2.2 idx (by omega)).trans (heK1 idx hidx)))
      refine ite_elim_fs (P := InferSpinePost envAt isIO w argBase envBase Target)
        (fun _ => hFailW2 w2.wm hpb2.inv'.wmWF rfl (fun _ _ => rfl) rfl rfl (fun _ _ => ⟨rfl, rfl, rfl⟩) rfl (fun _ _ => rfl))
        (fun hokArg => ?_)
      have hokArgT : okArg = acceptVerdict32 := by
        cases hb : (okArg == acceptVerdict32) with
        | true => exact (beqU32_eq_true _ _).mp hb
        | false =>
          have : (okArg != acceptVerdict32) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
          rw [this] at hokArg; exact Bool.noConfusion hokArg
      have hkAdd : (k + (1 : UInt32)).toNat = k.toNat + 1 :=
        u32_add_toNat_fs (by have := argCount.toNat_lt; show k.toNat + 1 < 2 ^ 32; omega)
      have hTargetApp : Target = Expr.mkAppN (.app CurHead Arg) (args.drop (k + (1 : UInt32)).toNat) := by
        dsimp only [Target]; rw [hDropCons, hkAdd]; rfl
      have hInfApp : ∀ (lim caps : UInt32), w2.maxReadLim.toNat ≤ lim.toNat →
          capsCompatible w2.taskCaps caps = true → CapsSound w2.arena.env envAt lim caps →
          KhmInferLE_C (envAt lim) (if isIO then .io else .full) w2.fvars.activeDepth.toNat
            (renCanon w2.fvars (.app CurHead Arg))
            (renCanon w2.fvars (CodBody.instantiateList (Arg :: envVals1) 0)) := by
        intro lim caps hlim hcomp hcs
        have hcompW : capsCompatible w.taskCaps caps = true := (hpb2.tcEq.trans htc1) ▸ hcomp
        have hcsW : CapsSound w.arena.env envAt lim caps := (hext1.trans hpb2.arenaExt).env_eq_get ▸ hcs
        have hInstRC : renCanon w2.fvars (Expr.forallE DomRaw CodBody { pw := decodePwCode8 (w1.arena.exprPwCode piTy) } |>.instantiateList envVals1 0) =
            .forallE (renCanon w2.fvars (DomRaw.instantiateList envVals1 0))
              ((renCanon w2.fvars CodBody).instantiateList (envVals1.map (renCanon w2.fvars)) 1)
              { pw := decodePwCode8 (w1.arena.exprPwCode piTy) } := by
          rw [renCanon_instantiateList_closed w2.fvars hEnv1Bv0 _ 0, renCanon_instantiateList_closed w2.fvars hEnv1Bv0 _ 0]
          simp only [renCanon, zeta, renFVarExpr_eq_renFV, Expr.renFV, Expr.instantiateList]
        have hCodRC : renCanon w2.fvars (CodBody.instantiateList (Arg :: envVals1) 0) =
            (((renCanon w2.fvars CodBody).instantiateList (envVals1.map (renCanon w2.fvars)) 1).instantiate1 (renCanon w2.fvars Arg) 0) := by
          rw [renCanon_instantiateList_closed w2.fvars (fun v hv => by
                rcases List.mem_cons.mp hv with rfl | h; exact hArgBv0; exact hEnv1Bv0 v h) CodBody 0]
          have hArgRCBv0 : (renCanon w2.fvars Arg).bvarBound = 0 := by
            unfold renCanon; rw [renFVarExpr_eq_renFV]
            have hbv : ∀ x : Expr .anon, (x.renFV (canonDepth w2.fvars)).bvarBound = x.bvarBound := by
              intro x; induction x with
              | bvar _ | fvar _ _ | sort _ | const _ _ | lit _ => rfl
              | app _ _ ih1 ih2 | lam _ _ _ ih1 ih2 | forallE _ _ _ ih1 ih2 => simp [Expr.renFV, Expr.bvarBound, ih1, ih2]
              | letE _ _ _ _ ih1 ih2 ih3 => simp [Expr.renFV, Expr.bvarBound, ih1, ih2, ih3]
              | proj _ _ _ ih => simp [Expr.renFV, Expr.bvarBound, ih]
            rw [hbv]; exact Nat.le_zero.mp (Nat.le_trans (bvarBound_zeta Arg) (by omega))
          have hEnvRCBv0 : ∀ v ∈ envVals1.map (renCanon w2.fvars), v.bvarBound = 0 := by
            intro v hv; rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
            unfold renCanon; rw [renFVarExpr_eq_renFV]
            have hbv : ∀ x : Expr .anon, (x.renFV (canonDepth w2.fvars)).bvarBound = x.bvarBound := by
              intro x; induction x with
              | bvar _ | fvar _ _ | sort _ | const _ _ | lit _ => rfl
              | app _ _ ih1 ih2 | lam _ _ _ ih1 ih2 | forallE _ _ _ ih1 ih2 => simp [Expr.renFV, Expr.bvarBound, ih1, ih2]
              | letE _ _ _ _ ih1 ih2 ih3 => simp [Expr.renFV, Expr.bvarBound, ih1, ih2, ih3]
              | proj _ _ _ ih => simp [Expr.renFV, Expr.bvarBound, ih]
            rw [hbv]; exact Nat.le_zero.mp (Nat.le_trans (bvarBound_zeta u) (by rw [hEnv1Bv0 u hu]; exact Nat.le_refl 0))
          rw [List.map_cons, instantiateList_cons_closed hArgRCBv0 hEnvRCBv0]
        have hPiInf2 : ∃ Tf Dom' Cod',
            KhmInfer (envAt lim) (if isIO then .io else .full) w2.fvars.activeDepth.toNat (renCanon w2.fvars CurHead) Tf ∧
            KhmRed (envAt lim) w2.fvars.activeDepth.toNat Tf (.forallE Dom' Cod' { pw := decodePwCode8 (w1.arena.exprPwCode piTy) }) ∧
            LevelEquivExpr Dom' (renCanon w2.fvars (DomRaw.instantiateList envVals1 0)) ∧
            LevelEquivExpr Cod' ((renCanon w2.fvars CodBody).instantiateList (envVals1.map (renCanon w2.fvars)) 1) := by
          have hActInst : ActiveExpr w1.fvars ((Expr.forallE DomRaw CodBody { pw := decodePwCode8 (w1.arena.exprPwCode piTy) }).instantiateList envVals1 0) :=
            fVarsOrdered_instantiateList_closed (fun v hv => ⟨hEnv1Bv0 v hv, hActEnv1 v hv⟩) _ 0 hActPi
          rcases hInfPi lim caps (Nat.le_trans hpb2.mrLe hlim) hcompW hcsW with hInfDirect | ⟨T0, hInfT0, hRedT0⟩
          · obtain ⟨Tf, hTfInf, hTfLE⟩ := hInfDirect
            rw [← hpb2.activeDepth_eq, ← hpb2.renCanon_eq hw1 ((hfv1.activeExpr_iff CurHead).mpr hActHead)] at hTfInf
            rw [← hpb2.renCanon_eq hw1 hActInst, hInstRC] at hTfLE
            cases hTfLE with
            | @forallE Dom' Cod' _ _ _ hDomLE hCodLE =>
              exact ⟨.forallE Dom' Cod' _, Dom', Cod', hTfInf, .refl, hDomLE, hCodLE⟩
          · obtain ⟨Tf, hTfInf, hTfLE⟩ := hInfT0
            obtain ⟨W0, hRedW0, hW0LE⟩ := hRedT0
            obtain ⟨W1, hW1LE2, hRedW1⟩ := khmRed_levelEquiv (hw.envSim.storeNoLetE lim) hRedW0 hTfLE.symm
            have hW1F := hW1LE2.symm.trans hW0LE
            rw [← hpb2.activeDepth_eq, ← hpb2.renCanon_eq hw1 ((hfv1.activeExpr_iff CurHead).mpr hActHead)] at hTfInf
            rw [← hpb2.activeDepth_eq] at hRedW1
            rw [← hpb2.renCanon_eq hw1 hActInst, hInstRC] at hW1F
            cases hW1F with
            | @forallE Dom' Cod' _ _ _ hDomLE hCodLE =>
              exact ⟨Tf, Dom', Cod', hTfInf, hRedW1, hDomLE, hCodLE⟩
        obtain ⟨Tf, Dom', Cod', hTfInf, hTfRed, hDomLE, hCodLE⟩ := hPiInf2
        rw [hCodRC]
        have hSubLE : LevelEquivExpr (Cod'.instantiate1 (renCanon w2.fvars Arg) 0)
            (((renCanon w2.fvars CodBody).instantiateList (envVals1.map (renCanon w2.fvars)) 1).instantiate1 (renCanon w2.fvars Arg) 0) :=
          LevelEquivExpr.instantiate1 hCodLE (noLetE_levelEquiv_refl (renCanon_noLetE _ _)) 0
        rcases hArgOk hokArgT with ⟨hioT, hpwNev⟩ | hArgCheck
        · subst hioT
          exact ⟨Cod'.instantiate1 (renCanon w2.fvars Arg) 0, .appSkip hTfInf hTfRed hpwNev, hSubLE⟩
        · obtain ⟨Ta, hInfTa, hDETa⟩ := hArgCheck lim caps hlim (hpb2.tcEq ▸ hcomp) (hpb2.arenaExt.env_eq_get ▸ hcs)
          have hTaNL : NoLetE Ta :=
            levelEquivExpr_noLetE_left_fs (khmInfer_levelEquiv (hw.envSim.storeNoLetE lim) hInfTa
              (noLetE_levelEquiv_refl (renCanon_noLetE _ _))).choose_spec.1
          have hDETa' : KhmDefEq (envAt lim) w2.fvars.activeDepth.toNat Ta Dom' :=
            khmDefEq_levelEquiv (hw.envSim.storeNoLetE lim) hDETa (noLetE_levelEquiv_refl hTaNL) hDomLE.symm
          exact ⟨Cod'.instantiate1 (renCanon w2.fvars Arg) 0, .app hTfInf hTfRed hInfTa hDETa', hSubLE⟩
      have hSubCod : FVarsSub CodBody (.app CurHead Arg) :=
        fun v hv => Or.inl (hSubPi v (Or.inr hv))
      have hArgs2 : ArgStackDenotes w2.arena w2.wm argBase w2.wm.argSp args := by
        rw [hpb2.argSpEq, haSp1]
        exact (hArgs.mono (hext1.trans hpb2.arenaExt)).agree (by rw [hpb2.argSpEq, haSp1]; exact Nat.le_refl _)
          (fun idx hidx => (hpb2.argKept idx (by rw [haSp1]; exact hidx)).trans (haK1 idx hidx))
      have hLiftRec : ∀ {wNext : ConIxWorker} {res : ConIxWorker × ExprId}
          (hext2N : ArenaExt w2.arena wNext.arena) (hfv2N : FVarSameActive w2.fvars wNext.fvars)
          (hep2N : wNext.curEpoch = w2.curEpoch) (htl2N : wNext.taskLimit = w2.taskLimit)
          (htc2N : wNext.taskCaps = w2.taskCaps) (hmr2N : w2.maxReadLim.toNat ≤ wNext.maxReadLim.toNat)
          (haC2N : wNext.wm.argCap = w2.wm.argCap)
          (haK2N : ∀ idx : UInt32, idx.toNat < argBase.toNat → wNext.wm.argAt idx = w2.wm.argAt idx)
          (hpSp2N : wNext.wm.projSp = w2.wm.projSp) (hpC2N : wNext.wm.projCap = w2.wm.projCap)
          (hpK2N : ∀ idx : Nat, idx < w2.wm.projSp.toNat →
            wNext.wm.projStruct.getD idx 0 = w2.wm.projStruct.getD idx 0 ∧
            wNext.wm.projField.getD idx 0 = w2.wm.projField.getD idx 0 ∧
            wNext.wm.projArgMark.getD idx 0 = w2.wm.projArgMark.getD idx 0)
          (heC2N : wNext.wm.envCap = w2.wm.envCap)
          (heK2N : ∀ idx : UInt32, idx.toNat < envBase.toNat → wNext.wm.envAt idx = w2.wm.envAt idx),
          InferSpinePost envAt isIO wNext argBase envBase (Expr.mkAppN (.app CurHead Arg) (args.drop (k + (1 : UInt32)).toNat)) res →
          InferSpinePost envAt isIO w argBase envBase Target res := by
        intro wNext res hext2N hfv2N hep2N htl2N htc2N hmr2N haC2N haK2N hpSp2N hpC2N hpK2N heC2N heK2N hPost
        rcases res with ⟨w', tyOut⟩
        obtain ⟨hext', hw', hfv', hep', htl', htc', hmr', haSp', haC', haK', hpSp', hpC', hpK', heSp', heC', heK', hOk'⟩ := hPost
        refine ⟨(hext1.trans hpb2.arenaExt).trans (hext2N.trans hext'), hw',
                (hfv1.trans hpb2.fvarSame).trans (hfv2N.trans hfv'),
                hep'.trans (hep2N.trans (hpb2.epEq.trans hep1)),
                htl'.trans (htl2N.trans (hpb2.tlEq.trans htl1)),
                htc'.trans (htc2N.trans (hpb2.tcEq.trans htc1)),
                Nat.le_trans hmr1 (Nat.le_trans hpb2.mrLe (Nat.le_trans hmr2N hmr')),
                haSp', haC'.trans (haC2N.trans (hpb2.argCapEq.trans haC1)),
                fun idx hidx => (haK' idx hidx).trans ((haK2N idx hidx).trans ((hpb2.argKept idx (by rw [haSp1]; omega)).trans (haK1 idx (by omega)))),
                hpSp'.trans (hpSp2N.trans (hpb2.projSpEq.trans hpSp1)),
                hpC'.trans (hpC2N.trans (hpb2.projCapEq.trans hpC1)),
                fun idx hidx => by
                  have ⟨r1, r2, r3⟩ := hpK' idx (by rw [hpSp2N, hpb2.projSpEq, hpSp1]; exact hidx)
                  have ⟨p1, p2, p3⟩ := hpK2N idx (by rw [hpb2.projSpEq, hpSp1]; exact hidx)
                  have ⟨q1, q2, q3⟩ := hpb2.projKept idx (by rw [hpSp1]; exact hidx)
                  exact ⟨r1.trans (p1.trans (q1.trans (hpK1 idx hidx).1)),
                         r2.trans (p2.trans (q2.trans (hpK1 idx hidx).2.1)),
                         r3.trans (p3.trans (q3.trans (hpK1 idx hidx).2.2))⟩,
                heSp', heC'.trans (heC2N.trans (hpb2.envKept.2.1.trans heC1)),
                fun idx hidx => (heK' idx hidx).trans ((heK2N idx hidx).trans ((hpb2.envKept.2.2 idx (by omega)).trans (heK1 idx hidx))),
                fun hns => ?_⟩
        obtain ⟨T, hTD, hSubT, hSelfT, hActT, hInfT⟩ := hOk' hns
        rw [hTargetApp]
        exact ⟨T, hTD, hSubT, hSelfT, hActT, fun lim caps hlim hcomp hcs =>
          hInfT lim caps hlim ((htc2N.trans (hpb2.tcEq.trans htc1)) ▸ hcomp)
            (((hext1.trans hpb2.arenaExt).trans hext2N).env_eq_get ▸ hcs)⟩
      -- Branch A: `curEnvLen == 0 && w2.arena.isClosedExact codBody`
      refine ite_elim_fs (P := InferSpinePost envAt isIO w argBase envBase Target) (fun hSkipEnv => ?_) (fun _ => ?_)
      · have ⟨hLen0, hClCod⟩ := (Bool.and_eq_true _ _).mp hSkipEnv
        have hce0 : curEnvLen.toNat = 0 := congrArg UInt32.toNat ((beqU32_eq_true _ _).mp hLen0)
        have hEnvNil : envVals1 = [] := List.eq_nil_of_length_eq_zero (by rw [hEnv1.1, hce0])
        have hCodClosed : CodBody.instantiateList (Arg :: envVals1) 0 = CodBody :=
          isClosedExact_instantiateList_eq_self hpb2.inv'.arenaInv (hCodBodyD'.mono hpb2.arenaExt) hClCod (Arg :: envVals1) 0
        have hRec := ih.hInferSpine isIO w2 codBody argBase argCount (k + (1 : UInt32)) envBase 0
          CodBody (.app CurHead Arg) args [] hpb2.inv' (hCodBodyD'.mono hpb2.arenaExt)
          ⟨rfl, by rw [hpb2.envKept.1, heSp1, hce0]; simp, fun _ hi => by simp at hi⟩
          (by rw [hpb2.envKept.1, heSp1, hce0]; simp)
          hArgs2 (by rw [hpb2.argSpEq, haSp1, hArgSp]) (by omega)
          ⟨((hfv1.trans hpb2.fvarSame).activeExpr_iff CurHead).mpr hActHead, (hpb2.activeExpr_iff Arg).mpr hActArg⟩
          ((hpb2.activeExpr_iff CodBody).mpr hActPi.2) (fun _ h => nomatch h)
          (fun a ha => ((hfv1.trans hpb2.fvarSame).activeExpr_iff a).mpr (hActArgs a (by rw [hDropCons]; exact List.Mem.tail _ (by rwa [← hkAdd]))))
          hSubCod (fun _ h => nomatch h)
          (fun lim caps hlim hcomp hcs => by
            rw [instantiateList_nil_fs, ← hCodClosed]
            exact hInfApp lim caps hlim hcomp hcs)
        exact hLiftRec (ArenaExt.refl _) (FVarSameActive.refl _) rfl rfl rfl (Nat.le_refl _)
          rfl (fun _ _ => rfl) rfl rfl (fun _ _ => ⟨rfl, rfl, rfl⟩) rfl (fun _ _ => rfl) hRec
      -- Branch B: `pushEnv arg`
      · rw [withPushEnv_eq_fs2]
        have hpE := WmArea.pushEnv_spec hpb2.inv'.wmWF arg
        rcases hrPE : w2.wm.pushEnv arg with ⟨wmPush, okP⟩
        rw [hrPE] at hpE
        delta inferSpineWalkKhm.match_3
        simp (config := { zeta := false, zetaDelta := false, iota := false, proj := false, decide := false }) only [prod_casesOn_mk_fs]
        obtain ⟨hwmP, haSP, haSpP, haCP, heCP, hpStP, hpFdP, hpMkP, hpSpP, hpCP, _, _, _, hPushFail, hPushOk⟩ := hpE
        refine ite_elim_fs (P := InferSpinePost envAt isIO w argBase envBase Target)
          (fun _ => hFailW2 wmPush hwmP haCP (fun _ _ => by unfold WmArea.argAt; rw [haSP])
            hpSpP hpCP (fun _ _ => by rw [hpStP, hpFdP, hpMkP]; exact ⟨rfl, rfl, rfl⟩) heCP
            (fun idx hidx => by
              cases okP with
              | false => rw [hPushFail rfl]
              | true => exact (hPushOk rfl).2.2 idx (by rw [hpb2.envKept.1]; omega)))
          (fun hokPF => ?_)
        have hokPT : okP = true := by cases okP with | true => rfl | false => exact Bool.noConfusion hokPF
        obtain ⟨heSpPush, hAtTop, hAtOld⟩ := hPushOk hokPT
        have heSp2 : w2.wm.envSp.toNat = envBase.toNat + curEnvLen.toNat := by
          rw [hpb2.envKept.1, heSp1]
        have hceAdd : (curEnvLen + (1 : UInt32)).toNat = curEnvLen.toNat + 1 :=
          u32_add_toNat_fs (by have := wmPush.envSp.toNat_lt; show curEnvLen.toNat + 1 < 2 ^ 32; omega)
        have hEnvPush : WmEnvSliceDenotes w2.arena wmPush envBase (curEnvLen + (1 : UInt32)) (Arg :: envVals1) := by
          refine ⟨by rw [List.length_cons, hEnv1.1, hceAdd], by rw [heSpPush, heSp2, hceAdd]; omega, fun idx hidx => ?_⟩
          have h1n : (1 : UInt32).toNat = 1 := rfl
          have hlt32 := wmPush.envSp.toNat_lt
          have htopEq : envBase + (curEnvLen + (1 : UInt32)) - (1 : UInt32) = w2.wm.envSp := by
            apply u32_eq_of_toNat_eq_fs
            rw [u32_sub_toNat_fs (by rw [u32_add_toNat_fs (by rw [hceAdd]; omega), hceAdd]; omega),
                u32_add_toNat_fs (by rw [hceAdd]; omega), hceAdd, heSp2]; omega
          cases idx with
          | zero =>
            simp only [List.getElem_cons_zero, htopEq]
            have hsub0 : w2.wm.envSp - UInt32.ofNat 0 = w2.wm.envSp := u32_eq_of_toNat_eq_fs (by rw [u32_sub_toNat_fs (by simp)]; simp)
            rw [hsub0, hAtTop]
            exact ⟨hArgD.mono hpb2.arenaExt, hArgBv0⟩
          | succ j =>
            simp only [List.getElem_cons_succ]
            have hjLt : j < envVals1.length := by simp at hidx; omega
            have hidxEq : envBase + (curEnvLen + (1 : UInt32)) - (1 : UInt32) - UInt32.ofNat (j + 1) =
                envBase + curEnvLen - (1 : UInt32) - UInt32.ofNat j := by
              have hjEnv : j < curEnvLen.toNat := by rw [← hEnv1.1]; exact hjLt
              apply u32_eq_of_toNat_eq_fs
              rw [htopEq, u32_sub_toNat_fs (by rw [u32_ofNat_toNat_fs (by omega), heSp2]; omega),
                  u32_ofNat_toNat_fs (by omega), heSp2]
              have hs1 : (envBase + curEnvLen - (1 : UInt32)).toNat = envBase.toNat + curEnvLen.toNat - 1 := by
                rw [u32_sub_toNat_fs (by rw [u32_add_toNat_fs (by omega)]; omega), u32_add_toNat_fs (by omega)]; omega
              rw [u32_sub_toNat_fs (by rw [hs1, u32_ofNat_toNat_fs (by omega)]; omega), hs1, u32_ofNat_toNat_fs (by omega)]
              omega
            rw [hidxEq]
            have hSlotLt : (envBase + curEnvLen - (1 : UInt32) - UInt32.ofNat j).toNat < w2.wm.envSp.toNat := by
              have hjEnv : j < curEnvLen.toNat := by rw [← hEnv1.1]; exact hjLt
              have hs1 : (envBase + curEnvLen - (1 : UInt32)).toNat = envBase.toNat + curEnvLen.toNat - 1 := by
                rw [u32_sub_toNat_fs (by rw [u32_add_toNat_fs (by omega)]; omega), u32_add_toNat_fs (by omega)]; omega
              rw [u32_sub_toNat_fs (by rw [hs1, u32_ofNat_toNat_fs (by omega)]; omega), hs1, u32_ofNat_toNat_fs (by omega),
                  heSp2]; omega
            rw [hAtOld _ hSlotLt, hpb2.envKept.2.2 _ (by rw [← hpb2.envKept.1]; exact hSlotLt)]
            exact ⟨(hEnv1.2.2 j hjLt).1.mono hpb2.arenaExt, (hEnv1.2.2 j hjLt).2⟩
        let wPush := { w2 with wm := wmPush }
        have hArgsP : ArgStackDenotes w2.arena wmPush argBase wmPush.argSp args := by
          rw [haSpP]
          exact hArgs2.agree (by rw [haSpP]; exact Nat.le_refl _) (fun _ _ => by unfold WmArea.argAt; rw [haSP])
        have hRec := ih.hInferSpine isIO wPush codBody argBase argCount (k + (1 : UInt32)) envBase (curEnvLen + (1 : UInt32))
          CodBody (.app CurHead Arg) args (Arg :: envVals1) (hpb2.inv'.withWm hwmP)
          (hCodBodyD'.mono hpb2.arenaExt) hEnvPush
          (by rw [heSpPush, heSp2, hceAdd]; omega)
          hArgsP (by rw [haSpP, hpb2.argSpEq, haSp1, hArgSp]) (by omega)
          ⟨((hfv1.trans hpb2.fvarSame).activeExpr_iff CurHead).mpr hActHead, (hpb2.activeExpr_iff Arg).mpr hActArg⟩
          ((hpb2.activeExpr_iff CodBody).mpr hActPi.2)
          (fun v hv => by
            rcases List.mem_cons.mp hv with rfl | h
            · exact (hpb2.activeExpr_iff Arg).mpr hActArg
            · exact (hpb2.activeExpr_iff v).mpr (hActEnv1 v h))
          (fun a ha => ((hfv1.trans hpb2.fvarSame).activeExpr_iff a).mpr (hActArgs a (by rw [hDropCons]; exact List.Mem.tail _ (by rwa [← hkAdd]))))
          hSubCod
          (fun v hv => by
            rcases List.mem_cons.mp hv with rfl | h
            · exact fun u hu => Or.inr hu
            · exact fun u hu => Or.inl (hSubEnv1 v h u hu))
          hInfApp
        exact hLiftRec (wNext := wPush) (ArenaExt.refl _) (FVarSameActive.refl _) rfl rfl rfl (Nat.le_refl _)
          haCP (fun _ _ => by unfold WmArea.argAt; change wmPush.argStack.getD _ _ ||| 0 = _; rw [haSP])
          hpSpP hpCP (fun _ _ => by change wmPush.projStruct.getD _ _ = _ ∧ _ ∧ _; rw [hpStP, hpFdP, hpMkP]; exact ⟨rfl, rfl, rfl⟩)
          heCP (fun idx hidx => hAtOld idx (by rw [heSp2]; omega)) hRec

private theorem inferCoreKhm_forallE {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel)
    {isIO : Bool} {w : ConIxWorker} {e a0 a1 pw : ExprId} {Dom Body : Expr .anon}
    (hw : WorkerInv envAt w)
    (hDomD : ExprDenotes w.arena a0 Dom) (hBodyD : ExprDenotes w.arena a1 Body)
    (hpwEq : pw = w.arena.exprPwCode e)
    (hAct : ActiveExpr w.fvars (.forallE Dom Body { pw := decodePwCode8 (w.arena.exprPwCode e) })) :
    InferKhmPost envAt isIO w (.forallE Dom Body { pw := decodePwCode8 (w.arena.exprPwCode e) })
      (if (!pwCodeValid pw) = true then (w, fallbackSentinel32)
       else
        whnfKhm.match_1 (fun _ => ConIxWorker × ExprId) (inferKhm fuel isIO w a0) fun w1 st =>
          if isSentinel32 st = true then (w1, fallbackSentinel32)
          else
            inferCoreKhm.match_1 (fun _ => ConIxWorker × ExprId) (ensureSortKhm fuel w1 st) fun w2 uLvl =>
              if isSentinel32 uLvl = true then (w2, fallbackSentinel32)
              else
                let domIsProp := isTypeSortPropArena w2.arena a0
                inferCoreKhm.match_3 (fun _ => ConIxWorker × ExprId)
                  (w2.withOpenBinderInst1 1024 a0 a1 domIsProp) fun w2o _ bodyOpen =>
                  if isSentinel32 bodyOpen = true then (w2o, fallbackSentinel32)
                  else
                    whnfKhm.match_1 (fun _ => ConIxWorker × ExprId)
                      (inferKhm fuel isIO w2o bodyOpen) fun w3 sb =>
                      if isSentinel32 sb = true then
                        ({ w3 with fvars := w3.fvars.closeBinder }, fallbackSentinel32)
                      else
                        inferCoreKhm.match_1 (fun _ => ConIxWorker × ExprId) (ensureSortKhm fuel w3 sb) fun w4 vLvl =>
                          let w5 := { w4 with fvars := w4.fvars.closeBinder }
                          if isSentinel32 vLvl = true then (w5, fallbackSentinel32)
                          else
                            let expectedPw := w5.arena.lvlZeronessPwCode vLvl
                            if (pw != expectedPw) = true then (w5, fallbackSentinel32)
                            else w5.withMkLvlIMaxSort uLvl vLvl) := by
  let E := Expr.forallE Dom Body { pw := decodePwCode8 (w.arena.exprPwCode e) }
  refine ite_elim_fs (P := InferKhmPost envAt isIO w E)
    (fun _ => ⟨WorkerPostBase.refl hw, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩)
    (fun hpwNF => ?_)
  have hpwVal : pwCodeValid pw = true := by cases h : pwCodeValid pw <;> simp [h] at hpwNF ⊢
  have hID := ih.hInfer isIO w a0 Dom hw hDomD hAct.1
  rcases hrID : inferKhm fuel isIO w a0 with ⟨w1, st⟩
  rw [hrID] at hID
  delta whnfKhm.match_1; rw [prod_casesOn_mk_fs]
  obtain ⟨hpb1, hIDOk⟩ := hID
  refine ite_elim_fs (P := InferKhmPost envAt isIO w E)
    (fun _ => ⟨hpb1, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩) (fun hns1 => ?_)
  obtain ⟨St, hStD, _, _, hActSt, hInfDom⟩ := hIDOk hns1
  have hES := ih.hEnsureSort w1 st St hpb1.inv' hStD hActSt
  rcases hrES : ensureSortKhm fuel w1 st with ⟨w2, uLvl⟩
  rw [hrES] at hES
  delta inferCoreKhm.match_1; rw [prod_casesOn_mk_fs]
  obtain ⟨hpb2, hESOk⟩ := hES
  have hpb12 := hpb1.trans hpb2
  refine ite_elim_fs (P := InferKhmPost envAt isIO w E)
    (fun _ => ⟨hpb12, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩) (fun hns2 => ?_)
  obtain ⟨ULvl, hULvlD, hRedU⟩ := hESOk hns2
  extract_lets domIsProp
  rw [withOpenBinderInst1_eq_fs2]
  have hDomD2 : ExprDenotes w2.arena a0 Dom := hDomD.mono hpb12.arenaExt
  have hOpen := openBinder_spec (isPrf := domIsProp) hpb2.inv'.arenaInv hpb2.inv'.fvarValid
    hpb2.inv'.fvarChain hpb2.inv'.fvarEntries hDomD2
    (fun h => isTypeSortPropArena_denotes_spec hDomD2 h)
  rcases hrOp : w2.fvars.openBinder w2.arena a0 w2.curEpoch domIsProp with ⟨fv1, openRes⟩
  rw [hrOp] at hOpen
  rw [prod_casesOn_mk_fs]
  obtain ⟨hextOp, hiOp, hfvExtOp, hsvOp, hacOp, hentOp, hFailOp, hOkOp⟩ := hOpen
  cases hSensOp : isSentinel32 openRes.fvarExpr with
  | true =>
    rw [ite_true_fs]; delta inferCoreKhm.match_3
    simp (config := { zeta := false, zetaDelta := false, iota := false, proj := false, decide := false }) only [prod_casesOn_mk_fs, isSentinel32_fallback_fs]
    have hfvEq := hFailOp hSensOp
    have hpbOp : WorkerPostBase envAt w2 { w2 with arena := openRes.arena, fvars := fv1 } :=
      ⟨hextOp, (hpb2.inv'.withArena hextOp hiOp).withFVars hfvExtOp hsvOp hacOp hentOp,
       hfvEq ▸ FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
       rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, WmEnvKept.refl _⟩
    exact ⟨hpb12.trans hpbOp, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
  | false =>
    rw [ite_false_fs]
    obtain ⟨hadOp, hstkOldOp, hstkTopOp, _, _, hltOp, hcdOp, hfvExprD, hsaClose⟩ := hOkOp hSensOp
    have hiB := wmInst1_sound 1024 openRes.arena w2.wm a1 openRes.fvarExpr w2.curEpoch
      hiOp hpb2.inv'.wmWF ((hBodyD.mono hpb12.arenaExt).mono hextOp) hfvExprD (by decide)
    rcases hriB : wmInst1 1024 openRes.arena w2.wm a1 openRes.fvarExpr w2.curEpoch with ⟨ar2, wm2, bodyOpen⟩
    rw [hriB] at hiB
    simp (config := { zeta := false, zetaDelta := false, iota := false, proj := false, decide := false }) only [prod_casesOn_mk_fs]
    obtain ⟨hextB, hiA2, hwm2, haS2, haSp2, haC2, heSp2, heC2, heK2, hpSt2, hpFd2, hpMk2, hpSp2, hpC2, _, _, _, hBOk⟩ := hiB
    have hext2Op : ArenaExt w2.arena ar2 := hextOp.trans hextB
    have ⟨hsvCl, hacCl, hentCl, hfvCl⟩ := closeBinder_spec hsvOp hacOp (hentOp.mono hextB)
    cases hnsB : isSentinel32 bodyOpen with
    | true =>
      rw [ite_true_fs]; delta inferCoreKhm.match_3
      simp (config := { zeta := false, zetaDelta := false, iota := false, proj := false, decide := false }) only [prod_casesOn_mk_fs, isSentinel32_fallback_fs]
      have hwFail : WorkerInv envAt { w2 with arena := ar2, wm := wm2, fvars := fv1.closeBinder } :=
        (hpb2.inv'.withArenaWm hext2Op hiA2 hwm2).withFVars (hfvExtOp.trans hfvCl) hsvCl hacCl hentCl
      exact ⟨hpb12.trans ⟨hext2Op, hwFail, hsaClose, rfl, rfl, rfl, Nat.le_refl _,
               haSp2, haC2, fun _ _ => by unfold WmArea.argAt; rw [haS2],
               hpSp2, hpC2, fun _ _ => by rw [hpSt2, hpFd2, hpMk2]; exact ⟨rfl, rfl, rfl⟩,
               ⟨heSp2, heC2, heK2⟩⟩,
             fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
    | false =>
      rw [ite_false_fs]; delta inferCoreKhm.match_3
      simp (config := { zeta := false, zetaDelta := false, iota := false, proj := false, decide := false }) only [prod_casesOn_mk_fs, hnsB, ite_false_fs]
      have hBodyOpD := hBOk hnsB
      have hZetaB : zeta (Body.instantiate1 (.fvar openRes.fvarId.toNat Dom) 0) =
          (zeta Body).instantiate1 (.fvar openRes.fvarId.toNat (zeta Dom)) 0 :=
        wmInst1_zeta_eq hiOp ((hBodyD.mono hpb12.arenaExt).mono hextOp) hfvExprD (by rw [hriB]; exact hnsB)
      have ⟨hActBOp, hRCBOp⟩ := renCanon_open_binder hpb2.inv'.fvarValid hsvOp hpb2.inv'.fvarChain hacOp
        hfvExtOp hadOp hstkOldOp hstkTopOp hltOp hcdOp
        ((hpb12.activeExpr_iff Dom).mpr hAct.1) ((hpb12.activeExpr_iff Body).mpr hAct.2)
      let wOp := { w2 with arena := ar2, wm := wm2, fvars := fv1 }
      have hwOp : WorkerInv envAt wOp :=
        (hpb2.inv'.withArenaWm hext2Op hiA2 hwm2).withFVars hfvExtOp hsvOp hacOp (hentOp.mono hextB)
      have hIB := ih.hInfer isIO wOp bodyOpen (Body.instantiate1 (.fvar openRes.fvarId.toNat Dom) 0) hwOp hBodyOpD hActBOp
      rcases hrIB : inferKhm fuel isIO wOp bodyOpen with ⟨w3, sb⟩
      rw [hrIB] at hIB
      rw [prod_casesOn_mk_fs]
      obtain ⟨hpb3, hIBOk⟩ := hIB
      have hClosePost : ∀ (wX : ConIxWorker), WorkerPostBase envAt wOp wX →
          WorkerPostBase envAt w2 { wX with fvars := wX.fvars.closeBinder } := by
        intro wX hpbX
        have ⟨hsvCX, hacCX, hentCX, hfvCX⟩ := closeBinder_spec hpbX.inv'.fvarValid hpbX.inv'.fvarChain hpbX.inv'.fvarEntries
        have hsaCX : FVarSameActive w2.fvars wX.fvars.closeBinder := by
          have h1 : FVarSameActive fv1.closeBinder wX.fvars.closeBinder := by
            obtain ⟨hextF, hadF, hstkF⟩ := hpbX.fvarSame
            unfold ScopedFVarTable.closeBinder
            have hne1 : (fv1.activeDepth == (0 : UInt32)) = false := by
              cases hb : (fv1.activeDepth == (0 : UInt32)) with
              | false => rfl
              | true =>
                have h0 : (0 : UInt32).toNat = 0 := rfl
                have := congrArg UInt32.toNat ((beqU32_eq_true _ _).mp hb); omega
            have hneX : (wX.fvars.activeDepth == (0 : UInt32)) = false := by rw [hadF]; exact hne1
            rw [hne1, hneX, ite_false_fs, ite_false_fs]
            refine ⟨⟨hextF.maxFVars_eq, hextF.activeCap_eq, hextF.nextFVar_le, hextF.parent_agree⟩,
                    by dsimp only; rw [hadF], fun m hm => ?_⟩
            have h1n : (1 : UInt32).toNat = 1 := rfl
            have hsub : (fv1.activeDepth - (1 : UInt32)).toNat = w2.fvars.activeDepth.toNat := by
              rw [u32_sub_toNat_fs (by show 1 ≤ fv1.activeDepth.toNat; omega), hadOp]; omega
            have hm' : m < wOp.fvars.activeDepth.toNat := by
              change m < (fv1.activeDepth - (1 : UInt32)).toNat at hm
              change m < fv1.activeDepth.toNat; omega
            exact hstkF m hm'
          exact hsaClose.trans h1
        exact ⟨hext2Op.trans hpbX.arenaExt, hpbX.inv'.withFVars hfvCX hsvCX hacCX hentCX, hsaCX,
               hpbX.epEq, hpbX.tlEq, hpbX.tcEq, hpbX.mrLe,
               hpbX.argSpEq.trans haSp2, hpbX.argCapEq.trans haC2,
               fun idx hidx => (hpbX.argKept idx (by change idx.toNat < wm2.argSp.toNat; rw [haSp2]; exact hidx)).trans
                 (by unfold WmArea.argAt; rw [haS2]),
               hpbX.projSpEq.trans hpSp2, hpbX.projCapEq.trans hpC2,
               fun idx hidx => by
                 have ⟨p1, p2, p3⟩ := hpbX.projKept idx (by change idx < wm2.projSp.toNat; rw [hpSp2]; exact hidx)
                 rw [p1, p2, p3]; change wm2.projStruct.getD idx 0 = _ ∧ _ ∧ _
                 rw [hpSt2, hpFd2, hpMk2]; exact ⟨rfl, rfl, rfl⟩,
               WmEnvKept.trans ⟨heSp2, heC2, heK2⟩ hpbX.envKept⟩
      refine ite_elim_fs (P := InferKhmPost envAt isIO w E)
        (fun _ => ⟨hpb12.trans (hClosePost w3 hpb3), fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩)
        (fun hns3 => ?_)
      obtain ⟨Sb, hSbD, _, _, hActSb, hInfBod⟩ := hIBOk hns3
      have hESB := ih.hEnsureSort w3 sb Sb hpb3.inv' hSbD hActSb
      rcases hrESB : ensureSortKhm fuel w3 sb with ⟨w4, vLvl⟩
      rw [hrESB] at hESB
      rw [prod_casesOn_mk_fs]
      obtain ⟨hpb4, hESBOk⟩ := hESB
      have hpb34 := hpb3.trans hpb4
      let w5 := { w4 with fvars := w4.fvars.closeBinder }
      have hpb25 : WorkerPostBase envAt w2 w5 := hClosePost w4 hpb34
      have hpb15 := hpb12.trans hpb25
      refine ite_elim_fs (P := InferKhmPost envAt isIO w E)
        (fun _ => ⟨hpb15, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩)
        (fun hns4 => ?_)
      obtain ⟨VLvl, hVLvlD, hRedV⟩ := hESBOk hns4
      refine ite_elim_fs (P := InferKhmPost envAt isIO w E)
        (fun _ => ⟨hpb15, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩)
        (fun hpwNe => ?_)
      have hpwMatch : pw = w5.arena.lvlZeronessPwCode vLvl := by
        cases hb : (pw == w5.arena.lvlZeronessPwCode vLvl) with
        | true => exact (beqU32_eq_true _ _).mp hb
        | false =>
          have : (pw != w5.arena.lvlZeronessPwCode vLvl) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
          rw [this] at hpwNe; exact Bool.noConfusion hpwNe
      rw [withMkLvlIMaxSort_eq_fs2]
      have hULvlD5 : LvlDenotes w5.arena uLvl ULvl := hULvlD.mono hpb25.arenaExt
      have hIMExt := mkLvlIMax_ext w5.arena uLvl vLvl w5.curEpoch hpb25.inv'.arenaInv.lvlInv hULvlD5 hVLvlD
      have hIMSp := mkLvlIMax_spec w5.arena uLvl vLvl w5.curEpoch hpb25.inv'.arenaInv.lvlInv hULvlD5 hVLvlD
      rcases hrIM : w5.arena.mkLvlIMax uLvl vLvl w5.curEpoch with ⟨ar3, im⟩
      rw [hrIM] at hIMExt hIMSp
      rw [prod_casesOn_mk_fs]
      obtain ⟨hextIM, hexprIM, hiLvl3⟩ := hIMExt
      have hiA3 : ArenaInv ar3 := arenaInv_of_lvl_only hpb25.inv'.arenaInv hextIM hexprIM hiLvl3
      have hpb53 : WorkerPostBase envAt w5 { w5 with arena := ar3 } :=
        ⟨hextIM, hpb25.inv'.withArena hextIM hiA3, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
         rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, WmEnvKept.refl _⟩
      refine ite_elim_fs (P := InferKhmPost envAt isIO w E)
        (fun _ => ⟨hpb15.trans hpb53, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩)
        (fun hnsIM => ?_)
      obtain ⟨_, _, _, Lr, hLrD, hLrEq⟩ := hIMSp hnsIM
      have hMkS := mkSort_spec ar3 im w5.curEpoch hiA3 hLrD
      rcases hrMkS : ar3.mkSort im w5.curEpoch with ⟨ar4, res⟩
      rw [hrMkS] at hMkS
      rw [prod_casesOn_mk_fs]
      obtain ⟨hextS, hiA4, hSortOk⟩ := hMkS
      have hpb54 : WorkerPostBase envAt w5 { w5 with arena := ar4 } :=
        ⟨hextIM.trans hextS, hpb25.inv'.withArena (hextIM.trans hextS) hiA4, FVarSameActive.refl _,
         rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, WmEnvKept.refl _⟩
      refine ⟨hpb15.trans hpb54, fun hnsRes => ?_⟩
      refine ⟨.sort Lr, hSortOk hnsRes, (fun _ h => nomatch h), trivial, trivial, fun lim caps hlim hcomp hcs => ?_⟩
      have hlim4 : w4.maxReadLim.toNat ≤ lim.toNat := hlim
      have hlim3 : w3.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb4.mrLe hlim4
      have hlim2 : w2.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb3.mrLe hlim3
      have hlim1 : w1.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb2.mrLe hlim2
      obtain ⟨S0, hInfS0, hS0LE⟩ := hInfDom lim caps hlim1 hcomp hcs
      have hRedU0 := hRedU lim caps hlim2 (hpb1.tcEq ▸ hcomp) (hpb1.arenaExt.env_eq_get ▸ hcs)
      obtain ⟨U1, hRedU1, hU1Eq⟩ := khmRedLE_C_sort_inv hRedU0
      rw [hpb2.renCanon_eq hpb1.inv' hActSt] at hRedU1
      obtain ⟨S1, hS1LE, hRedS1⟩ := khmRed_levelEquiv (hw.envSim.storeNoLetE lim) hRedU1 hS0LE.symm
      cases hS1LE with
      | @sort _ U2 hU1Eq2 =>
        have hUEqAll : LevelEquiv U2 ULvl := fun φ => (hU1Eq2 φ).symm.trans (hU1Eq φ)
        obtain ⟨Bs0, hInfBs0, hBs0LE⟩ := hInfBod lim caps hlim3 (hpb12.tcEq ▸ hcomp) ((hpb12.arenaExt.trans hext2Op).env_eq_get ▸ hcs)
        have hRedV0 := hRedV lim caps hlim4 ((hpb12.tcEq ▸ hpb3.tcEq) ▸ hcomp) (((hpb12.arenaExt.trans hext2Op).trans hpb3.arenaExt).env_eq_get ▸ hcs)
        obtain ⟨V1, hRedV1, hV1Eq⟩ := khmRedLE_C_sort_inv hRedV0
        rw [hpb4.renCanon_eq hpb3.inv' hActSb] at hRedV1
        obtain ⟨Bs1, hBs1LE, hRedBs1⟩ := khmRed_levelEquiv (hw.envSim.storeNoLetE lim) hRedV1 hBs0LE.symm
        cases hBs1LE with
        | @sort _ V2 hV1Eq2 =>
          have hVEqAll : LevelEquiv V2 VLvl := fun φ => (hV1Eq2 φ).symm.trans (hV1Eq φ)
          have hpwSound : decodePwCode8 (w.arena.exprPwCode e) = Level.zeronessOf VLvl := by
            rw [← hpwEq, hpwMatch]
            exact lvlZeronessPwCode_sound w5.arena hpb25.inv'.arenaInv.lvlInv vLvl hVLvlD (hpwMatch ▸ hpwVal)
          have hpwV : Level.zeronessOf V2 = decodePwCode8 (w.arena.exprPwCode e) := by
            rw [hpwSound]; exact levelEquiv_zeronessOf hVEqAll
          have hd5 : w5.fvars.activeDepth = w2.fvars.activeDepth := hpb25.activeDepth_eq
          have hd3 : w3.fvars.activeDepth.toNat = w2.fvars.activeDepth.toNat + 1 := by rw [hpb3.activeDepth_eq]; exact hadOp
          have hrcE : renCanon w5.fvars E = .forallE (renCanon w2.fvars Dom) (renCanon w2.fvars Body) { pw := decodePwCode8 (w.arena.exprPwCode e) } :=
            hpb25.renCanon_eq hpb2.inv' ((hpb12.activeExpr_iff E).mpr hAct)
          have hInfDom2 : KhmInfer (envAt lim) (if isIO then .io else .full) w2.fvars.activeDepth.toNat (renCanon w2.fvars Dom) S0 := by
            rw [hpb2.activeDepth_eq, hpb2.renCanon_eq hpb1.inv' ((hpb1.activeExpr_iff Dom).mpr hAct.1)]; exact hInfS0
          have hInfBod2 : KhmInfer (envAt lim) (if isIO then .io else .full) (w2.fvars.activeDepth.toNat + 1)
              ((renCanon w2.fvars Body).instantiate1 (.fvar w2.fvars.activeDepth.toNat (renCanon w2.fvars Dom)) 0) Bs0 := by
            rw [← hd3, ← hRCBOp hZetaB, ← hpb3.renCanon_eq hwOp hActBOp]; exact hInfBs0
          have hRedBs2 : KhmRed (envAt lim) (w2.fvars.activeDepth.toNat + 1) Bs0 (.sort V2) := by
            rw [← hd3, ← hpb4.activeDepth_eq]; exact hRedBs1
          change KhmInferLE_C (envAt lim) (if isIO then .io else .full) w5.fvars.activeDepth.toNat (renCanon w5.fvars E) (.sort Lr)
          rw [hd5, hrcE]
          refine ⟨.sort (.imax U2 V2), .forallE hInfDom2 hRedS1 hInfBod2 hRedBs2 hpwV, .sort (fun φ => ?_)⟩
          rw [hLrEq φ]; simp only [Level.eval, hUEqAll φ, hVEqAll φ]

set_option maxRecDepth 2000 in
private theorem inferCoreKhm_const {envAt : UInt32 → Env .anon}
    {isIO : Bool} {w : ConIxWorker} {e a0 m0 rawTy : ExprId} {nLvls : Nat}
    {cs : ConstSoA} {w1c : ConIxWorker} {E : Expr .anon}
    (hw : WorkerInv envAt w) (hE : ExprDenotes w.arena e E)
    (hC : isConstTag (w.arena.exprTag e) = true)
    (ha0 : a0 = w.arena.exprArg0 e)
    (hcs : cs = w.arena.env.consts)
    (hm0 : m0 = cs.meta0At a0)
    (hnLvls : nLvls = w.arena.exprConstLvlCount e)
    (hrawTy : rawTy = cs.typeIdAt a0)
    (hw1c : w1c = w.noteReadLim (cs.declLimitAt a0 + (1 : UInt32))) :
    InferKhmPost envAt isIO w E
      (if (!cs.isVisibleAt a0 w.taskLimit) = true then (w, fallbackSentinel32)
       else if ((rawTy == nullHandle) || !Nat.beq nLvls (cmetaNumLvls m0).toNat) = true then (w, fallbackSentinel32)
       else if (Nat.beq nLvls 0 || !w1c.arena.exprHasLP rawTy) = true then (w1c, rawTy)
       else
         inferSpineWalkKhm.match_1 (fun _ => ConIxWorker × ExprId)
           (w1c.runWmInstLevelsCached e rawTy nLvls 1024) fun w2 instTy => (w2, instTy)) := by
  subst ha0 hcs hm0 hnLvls hrawTy
  obtain ⟨us, hEeq, hUsLen, hUsD⟩ := hE.const_inv hC
  refine ite_elim_fs (P := InferKhmPost envAt isIO w E)
    (fun _ => ⟨WorkerPostBase.refl hw, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩) (fun hvisNF => ?_)
  have hvis : w.arena.env.consts.isVisibleAt (w.arena.exprArg0 e) w.taskLimit = true := by
    cases h : w.arena.env.consts.isVisibleAt (w.arena.exprArg0 e) w.taskLimit <;> simp [h] at hvisNF ⊢
  refine ite_elim_fs (P := InferKhmPost envAt isIO w E)
    (fun _ => ⟨WorkerPostBase.refl hw, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩) (fun hchkC => ?_)
  have ⟨hrawNF, hlenNF⟩ := Bool.or_eq_false_iff.mp hchkC
  have hrawNe : w.arena.env.consts.typeIdAt (w.arena.exprArg0 e) ≠ nullHandle := fun h => by
    have : (w.arena.env.consts.typeIdAt (w.arena.exprArg0 e) == nullHandle) = true := (beqU32_eq_true _ _).mpr h
    rw [this] at hrawNF; exact Bool.noConfusion hrawNF
  have hlenEq : w.arena.exprConstLvlCount e = (cmetaNumLvls (w.arena.env.consts.meta0At (w.arena.exprArg0 e))).toNat := by
    cases hb : (w.arena.exprConstLvlCount e).beq (cmetaNumLvls (w.arena.env.consts.meta0At (w.arena.exprArg0 e))).toNat with
    | true => exact Nat.eq_of_beq_eq_true hb
    | false => rw [hb] at hlenNF; exact Bool.noConfusion hlenNF
  have hLimLe := (declLimit_succ_le_of_visible hvis).2
  have hNRL : WorkerPostBase envAt w w1c ∧ w1c.arena = w.arena ∧ w1c.wm = w.wm ∧
      w1c.fvars = w.fvars ∧ (w.arena.env.consts.declLimitAt (w.arena.exprArg0 e) + (1 : UInt32)).toNat ≤ w1c.maxReadLim.toNat := by
    rw [hw1c]; exact noteReadLim_workerInv hw hLimLe
  obtain ⟨hpbN, haN, hwmN, hfvN, hLimRec⟩ := hNRL
  have hConstAt : ∀ lim : UInt32, (w.arena.env.consts.declLimitAt (w.arena.exprArg0 e) + (1 : UInt32)).toNat ≤ lim.toNat →
      ∃ (ci : ConstantInfo .anon) (TyRaw : Expr .anon),
        (envAt lim).find? (w.arena.env.keyOfCid (w.arena.exprArg0 e)) = some ci ∧
        ci.isTowerEntry = false ∧
        us.length = ci.toConstantVal.levelParams.length ∧
        NoLetE TyRaw ∧
        ExprDenotes w.arena (w.arena.env.consts.typeIdAt (w.arena.exprArg0 e)) TyRaw ∧
        TyRaw.hasFvar = false ∧
        TyRaw.instantiateLevelParams (List.range us.length) us =
          ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us := by
    intro lim hlim
    have hvisL : w.arena.env.consts.isVisibleAt (w.arena.exprArg0 e) lim = true := isVisibleAt_of_declLimit_succ_le hvis hlim
    obtain ⟨ci, TyRaw, hfind, hnt, hplen, hnl, hden, hinst⟩ := hw.envSim.constInfo hvisL hrawNe
    have hUsP : us.length = ci.toConstantVal.levelParams.length := by rw [hplen, ← hlenEq]; exact hUsLen
    have hTyClosed : TyRaw.hasFvar = false := by
      have h1 := hasFvar_instantiateLevelParams_fs (List.range us.length) us TyRaw
      have h2 := hasFvar_instantiateLevelParams_fs ci.toConstantVal.levelParams us ci.toConstantVal.type
      rw [← h1, hinst us hUsP, h2, (hw.envSim.storeClosed lim).type hfind]
    exact ⟨ci, TyRaw, hfind, hnt, hUsP, hnl, hden w.arena rfl hw.arenaInv, hTyClosed, hinst us hUsP⟩
  obtain ⟨ciT, TyRaw, _, _, _, hTyNL, hTyRawD, hTyClosed, _⟩ := hConstAt w.taskLimit hLimLe
  refine ite_elim_fs (P := InferKhmPost envAt isIO w E) (fun hSkip => ?_) (fun _ => ?_)
  · refine ⟨hpbN, fun _ => ?_⟩
    rw [haN, hfvN]
    have hTyZ : zeta TyRaw = TyRaw := zeta_of_noLetE hTyNL
    have hTyRC : ∀ t', renCanon t' TyRaw = TyRaw := fun t' => by
      unfold renCanon; rw [hTyZ, renFVarExpr_eq_renFV, noFVar_renFV_eq_self_fs _ hTyClosed]
    refine ⟨TyRaw, hTyRawD, (fVarsSub_of_fVarsOrdered_in (noFVar_ordered_fs hTyClosed)).1,
            (fVarsOrdered_iff_in_and_self.mp (noFVar_ordered_fs (S := fun _ => True) hTyClosed)).2,
            noFVar_ordered_fs hTyClosed, fun lim caps hlim _ _ => ?_⟩
    obtain ⟨ci, TyRaw', hfind, hnt, hUsP, hnl', hden', _, hinst'⟩ := hConstAt lim (Nat.le_trans hLimRec hlim)
    obtain rfl := hTyRawD.det hden'
    rw [hEeq, hTyRC]; show KhmInferLE_C (envAt lim) _ _ (.const _ us) TyRaw
    refine ⟨ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us, .const hfind hnt hUsP, ?_⟩
    rw [← hinst']
    rcases (Bool.or_eq_true _ _).mp hSkip with hn0 | hnlp
    · have hUs0 : us = [] := List.eq_nil_of_length_eq_zero (by rw [hUsLen]; exact Nat.eq_of_beq_eq_true hn0)
      subst hUs0
      have h0eq : TyRaw.instantiateLevelParams (List.range 0) [] = TyRaw := by
        have hsub0 : ∀ u : Level, Level.subst [] [] u = u := by
          intro u; induction u with
          | zero => rfl | succ _ ih => simp [Level.subst, ih]
          | max _ _ ih1 ih2 | imax _ _ ih1 ih2 => simp [Level.subst, ih1, ih2] | param _ => rfl
        have hmap0 : ∀ ls : List Level, ls.map (Level.subst [] []) = ls := by
          intro ls; induction ls with | nil => rfl | cons l ls ih => simp [hsub0 l, ih]
        have aux : ∀ x : Expr .anon, NoLetE x → x.instantiateLevelParams [] [] = x := by
          intro x; induction x with
          | bvar _ | lit _ => intro _; rfl
          | fvar _ _ ih => intro h; simp [Expr.instantiateLevelParams, ih h]
          | sort u => intro _; simp [Expr.instantiateLevelParams, hsub0 u]
          | const _ ls => intro _; simp [Expr.instantiateLevelParams, hmap0 ls]
          | app _ _ ih1 ih2 => intro ⟨h1, h2⟩; simp [Expr.instantiateLevelParams, ih1 h1, ih2 h2]
          | lam _ _ mb ih1 ih2 | forallE _ _ mb ih1 ih2 =>
            intro ⟨h1, h2⟩
            have hpw : Level.substPW [] [] mb.pw = mb.pw := by
              rw [PropWhen.eq_iff_holds]; intro φ; rw [Level.holds_substPW]; rfl
            simp [Expr.instantiateLevelParams, ih1 h1, ih2 h2, hpw]
          | letE _ _ _ _ => intro h; exact False.elim h
          | proj _ _ _ ih => intro h; simp [Expr.instantiateLevelParams, ih h]
        exact aux TyRaw hTyNL
      rw [List.length_nil, h0eq]; exact noLetE_levelEquiv_refl hTyNL
    · have hlpF : w.arena.exprHasLP (w.arena.env.consts.typeIdAt (w.arena.exprArg0 e)) = false := by
        rw [haN] at hnlp; cases h : w.arena.exprHasLP (w.arena.env.consts.typeIdAt (w.arena.exprArg0 e)) <;> simp [h] at hnlp ⊢
      exact exprNoLP_inst_levelEquiv hTyNL ((hw.arenaInv.metaOk hTyRawD).noLP hlpF) us
  · have hInst := wmInstLevelsCached_sound (envAt := envAt) (instFuel := 1024)
      hpbN.inv'.toWmState_inv (by dsimp only [ConIxWorker.toWmState]; rw [haN]; exact hEeq ▸ hE) hUsLen
      (by dsimp only [ConIxWorker.toWmState]; rw [haN]; exact hTyRawD) hTyNL
    have hInstEnv := wmInstLevelsCached_envKept w1c.toWmState e (w.arena.env.consts.typeIdAt (w.arena.exprArg0 e)) (w.arena.exprConstLvlCount e) 1024
    rcases hrInstW : w1c.runWmInstLevelsCached e (w.arena.env.consts.typeIdAt (w.arena.exprArg0 e)) (w.arena.exprConstLvlCount e) 1024 with ⟨w2', instTy⟩
    obtain ⟨st2, hrInst, rfl⟩ := runWmInstLevelsCached_inv hrInstW
    rw [hrInst] at hInst hInstEnv; dsimp only at hInst hInstEnv
    dsimp (config := { proj := false, zeta := false, zetaDelta := false, etaStruct := .none }) only [inferSpineWalkKhm.match_1]
    have hextI := hInst.1; have hst2 := hInst.2.1; have hepI := hInst.2.2.1
    have htlI := hInst.2.2.2.1; have htcI := hInst.2.2.2.2.1; have hmrI := hInst.2.2.2.2.2.1
    have haSI := hInst.2.2.2.2.2.2.1; have haSpI := hInst.2.2.2.2.2.2.2.1; have haCI := hInst.2.2.2.2.2.2.2.2.1
    have hpStI := hInst.2.2.2.2.2.2.2.2.2.1; have hpFdI := hInst.2.2.2.2.2.2.2.2.2.2.1
    have hpMkI := hInst.2.2.2.2.2.2.2.2.2.2.2.1; have hpSpI := hInst.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hpCI := hInst.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hInstOk := hInst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    let w2 := w1c.ofWmState st2
    have hpb2 : WorkerPostBase envAt w w2 :=
      hpbN.trans ⟨hextI, hpbN.inv'.ofWmState_inv hextI hst2 hepI htlI htcI, FVarSameActive.refl _,
        rfl, rfl, rfl, by change w1c.maxReadLim.toNat ≤ st2.maxReadLim.toNat; rw [hmrI]; exact Nat.le_refl _,
        haSpI, haCI, fun _ _ => by unfold WmArea.argAt; dsimp only [w2, ConIxWorker.ofWmState, ConIxWorker.toWmState]; rw [haSI]; rfl,
        hpSpI, hpCI, fun _ _ => by dsimp only [w2, ConIxWorker.ofWmState, ConIxWorker.toWmState]; rw [hpStI, hpFdI, hpMkI]; exact ⟨rfl, rfl, rfl⟩,
        hInstEnv⟩
    refine ⟨hpb2, fun hnsI => ?_⟩
    obtain ⟨E', hE'D, hE'LE⟩ := hInstOk hnsI
    have hE'NL : NoLetE E' := levelEquivExpr_noLetE_right_fs hE'LE
    have hE'Z : zeta E' = E' := zeta_of_noLetE hE'NL
    have hE'Closed : E'.hasFvar = false := by
      rw [← levelEquivExpr_hasFvar_fs hE'LE, hasFvar_instantiateLevelParams_fs, hTyClosed]
    have hE'RC : ∀ t', renCanon t' E' = E' := fun t' => by
      unfold renCanon; rw [hE'Z, renFVarExpr_eq_renFV, noFVar_renFV_eq_self_fs _ hE'Closed]
    refine ⟨E', hE'D, (fVarsSub_of_fVarsOrdered_in (noFVar_ordered_fs hE'Closed)).1,
            (fVarsOrdered_iff_in_and_self.mp (noFVar_ordered_fs (S := fun _ => True) hE'Closed)).2,
            noFVar_ordered_fs hE'Closed, fun lim caps hlim _ _ => ?_⟩
    have hlim1 : w1c.maxReadLim.toNat ≤ lim.toNat := by change st2.maxReadLim.toNat ≤ lim.toNat at hlim; rw [hmrI] at hlim; exact hlim
    obtain ⟨ci, TyRaw', hfind, hnt, hUsP, _, hden', _, hinst'⟩ := hConstAt lim (Nat.le_trans hLimRec hlim1)
    obtain rfl := hTyRawD.det hden'
    rw [hEeq, hE'RC]; show KhmInferLE_C (envAt lim) _ _ (.const _ us) E'
    refine ⟨ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us, .const hfind hnt hUsP, ?_⟩
    rw [← hinst']; exact hE'LE

set_option maxRecDepth 2000 in
private theorem inferCoreKhm_lam {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel)
    {instB : BEq UInt32} (hinstB : instB = ⟨beqU32⟩)
    {isIO : Bool} {w : ConIxWorker} {e a0 a1 pwF : ExprId} {Dom Body : Expr .anon}
    (hw : WorkerInv envAt w)
    (hDomD' : ExprDenotes w.arena a0 Dom) (hBodyD' : ExprDenotes w.arena a1 Body)
    (hpwEq : pwF = w.arena.exprPwCode e)
    (hAct : ActiveExpr w.fvars (.lam Dom Body { pw := decodePwCode8 (w.arena.exprPwCode e) })) :
    InferKhmPost envAt isIO w (.lam Dom Body { pw := decodePwCode8 (w.arena.exprPwCode e) })
      (if (!pwCodeValid pwF) = true then (w, fallbackSentinel32)
       else
        inferCoreKhm.match_5 (fun _ => ConIxWorker × ExprId)
          (if isIO = true then (w, true, false)
           else
            whnfKhm.match_1 (fun _ => ConIxWorker × Bool × Bool) (inferKhm fuel false w a0) fun wD st =>
              if isSentinel32 st = true then (wD, false, false)
              else
                inferCoreKhm.match_1 (fun _ => ConIxWorker × Bool × Bool) (ensureSortKhm fuel wD st) fun wS uLvl =>
                  if isSentinel32 uLvl = true then (wS, false, false)
                  else (wS, true, isTypeSortPropArena wS.arena a0))
          fun w1 domOk domIsProp =>
          if (!domOk) = true then (w1, fallbackSentinel32)
          else
            inferCoreKhm.match_3 (fun _ => ConIxWorker × ExprId)
              (w1.withOpenBinderInst1 1024 a0 a1 domIsProp) fun w1o fvId bodyOpen =>
              if isSentinel32 bodyOpen = true then (w1o, fallbackSentinel32)
              else
                whnfKhm.match_1 (fun _ => ConIxWorker × ExprId)
                  (inferKhm fuel isIO w1o bodyOpen) fun w2 bt =>
                  if isSentinel32 bt = true then
                    ({ w2 with fvars := w2.fvars.closeBinder }, fallbackSentinel32)
                  else
                    inferSpineWalkKhm.match_3 (fun _ => ConIxWorker × ExprId)
                      (if (@BEq.beq UInt32 instB (w2.arena.exprTag bodyOpen) etagLam) = true then
                        (w2, @BEq.beq UInt32 instB pwF (w2.arena.exprPwCode bodyOpen))
                      else
                        whnfKhm.match_1 (fun _ => ConIxWorker × Bool)
                          (inferKhm fuel true w2 bt) fun wT btt =>
                          if isSentinel32 btt = true then (wT, false)
                          else
                            inferCoreKhm.match_1 (fun _ => ConIxWorker × Bool)
                              (ensureSortKhm fuel wT btt) fun wV vLvl =>
                              if isSentinel32 vLvl = true then (wV, false)
                              else (wV, @BEq.beq UInt32 instB pwF (wV.arena.lvlZeronessPwCode vLvl)))
                      fun w3 pwOk =>
                      let w4 := { w3 with fvars := w3.fvars.closeBinder }
                      if (!pwOk) = true then (w4, fallbackSentinel32)
                      else w4.withAbstractForallE fvId 1024 a0 bt pwF) := by
  subst hinstB
  let ELam := Expr.lam Dom Body { pw := decodePwCode8 (w.arena.exprPwCode e) }
  refine ite_elim_fs (P := InferKhmPost envAt isIO w ELam)
    (fun _ => ⟨WorkerPostBase.refl hw, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩)
    (fun hpwNF => ?_)
  have hpwVal : pwCodeValid pwF = true := by cases h : pwCodeValid pwF <;> simp [h] at hpwNF ⊢
  have hpwLt : pwF.toNat < 256 := by
    unfold pwCodeValid at hpwVal
    have hlt := (u32Lt_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hpwVal).2
    have h251 : (251 : UInt32).toNat = 251 := by decide
    omega
  have hPairDom : ∃ w1 domOk domIsProp,
      (if isIO = true then (w, true, false)
       else
        whnfKhm.match_1 (fun _ => ConIxWorker × Bool × Bool) (inferKhm fuel false w a0) fun wD st =>
          if isSentinel32 st = true then (wD, false, false)
          else
            inferCoreKhm.match_1 (fun _ => ConIxWorker × Bool × Bool) (ensureSortKhm fuel wD st) fun wS uLvl =>
              if isSentinel32 uLvl = true then (wS, false, false)
              else (wS, true, isTypeSortPropArena wS.arena a0)) = (w1, domOk, domIsProp) ∧
      WorkerPostBase envAt w w1 ∧
      (domOk = true → domIsProp = true → TypeSortPropSpec w1.arena.env Dom) ∧
      (domOk = true → isIO = false →
        ∀ (lim caps : UInt32), w1.maxReadLim.toNat ≤ lim.toNat →
          capsCompatible w.taskCaps caps = true → CapsSound w.arena.env envAt lim caps →
          ∃ (S : Expr .anon) (U : Level),
            KhmInfer (envAt lim) .full w1.fvars.activeDepth.toNat (renCanon w1.fvars Dom) S ∧
            KhmRed (envAt lim) w1.fvars.activeDepth.toNat S (.sort U)) := by
    cases isIO with
    | true =>
      rw [ite_true_fs]
      exact ⟨w, true, false, rfl, WorkerPostBase.refl hw, fun _ h => Bool.noConfusion h, fun _ h => Bool.noConfusion h⟩
    | false =>
      rw [ite_false_fs]
      have hID := ih.hInfer false w a0 Dom hw hDomD' hAct.1
      rcases hrID : inferKhm fuel false w a0 with ⟨wD, st⟩
      rw [hrID] at hID
      dsimp (config := { zeta := false, zetaDelta := false, proj := false, etaStruct := .none }) only [whnfKhm.match_1]
      obtain ⟨hpbD, hIDOk⟩ := hID
      cases hst : isSentinel32 st with
      | true =>
        rw [ite_true_fs]
        exact ⟨wD, false, false, rfl, hpbD, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
      | false =>
        rw [ite_false_fs]
        obtain ⟨St, hStD, _, _, hActSt, hInfD⟩ := hIDOk hst
        have hES := ih.hEnsureSort wD st St hpbD.inv' hStD hActSt
        rcases hrES : ensureSortKhm fuel wD st with ⟨wS, uLvl⟩
        rw [hrES] at hES
        dsimp (config := { zeta := false, zetaDelta := false, proj := false, etaStruct := .none }) only [inferCoreKhm.match_1]
        obtain ⟨hpbS, hESOk⟩ := hES
        have hpbDS := hpbD.trans hpbS
        cases hu : isSentinel32 uLvl with
        | true =>
          rw [ite_true_fs]
          exact ⟨wS, false, false, rfl, hpbDS, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
        | false =>
          rw [ite_false_fs]
          obtain ⟨ULvl, _, hRedU⟩ := hESOk hu
          refine ⟨wS, true, isTypeSortPropArena wS.arena a0, rfl, hpbDS,
                  fun _ hp => isTypeSortPropArena_denotes_spec (hDomD'.mono hpbDS.arenaExt) hp,
                  fun _ _ lim caps hlim hcomp hcs => ?_⟩
          obtain ⟨S0, hInfS0, hS0LE⟩ := hInfD lim caps (Nat.le_trans hpbS.mrLe hlim) hcomp hcs
          have hRedU0 := hRedU lim caps hlim (hpbD.tcEq ▸ hcomp) (hpbD.arenaExt.env_eq_get ▸ hcs)
          obtain ⟨U1, hRedU1, _⟩ := khmRedLE_C_sort_inv hRedU0
          rw [hpbS.renCanon_eq hpbD.inv' hActSt] at hRedU1
          obtain ⟨S1, hS1LE, hRedS1⟩ := khmRed_levelEquiv (hw.envSim.storeNoLetE lim) hRedU1 hS0LE.symm
          cases hS1LE with
          | sort _ =>
            refine ⟨S0, _, ?_, hRedS1⟩
            rw [hpbS.activeDepth_eq, hpbS.renCanon_eq hpbD.inv' ((hpbD.activeExpr_iff Dom).mpr hAct.1)]
            exact hInfS0
  obtain ⟨w1, domOk, domIsProp, hrDom, hpb1, hPrfSpec, hDomInf⟩ := hPairDom
  rw [hrDom]; dsimp (config := { zeta := false, zetaDelta := false, proj := false, etaStruct := .none }) only [inferCoreKhm.match_5]
  refine ite_elim_fs (P := InferKhmPost envAt isIO w ELam)
    (fun _ => ⟨hpb1, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩) (fun hdomNF => ?_)
  have hdomOkT : domOk = true := by cases domOk with | true => rfl | false => exact Bool.noConfusion hdomNF
  have hDomD1 : ExprDenotes w1.arena a0 Dom := hDomD'.mono hpb1.arenaExt
  rw [withOpenBinderInst1_eq_fs2]
  have hOpen := openBinder_spec (isPrf := domIsProp) hpb1.inv'.arenaInv hpb1.inv'.fvarValid
    hpb1.inv'.fvarChain hpb1.inv'.fvarEntries hDomD1 (hPrfSpec hdomOkT)
  rcases hrOp : w1.fvars.openBinder w1.arena a0 w1.curEpoch domIsProp with ⟨fv1, openRes⟩
  rw [hrOp] at hOpen; dsimp only at hOpen
  rw [prod_casesOn_mk_fs]
  have hextOp := hOpen.1; have hiOp := hOpen.2.1; have hfvExtOp := hOpen.2.2.1
  have hsvOp := hOpen.2.2.2.1; have hacOp := hOpen.2.2.2.2.1; have hentOp := hOpen.2.2.2.2.2.1
  have hFailOp := hOpen.2.2.2.2.2.2.1; have hOkOp := hOpen.2.2.2.2.2.2.2
  cases hSensOp : isSentinel32 openRes.fvarExpr with
  | true =>
    rw [ite_true_fs]; delta inferCoreKhm.match_3
    simp (config := { zeta := false, zetaDelta := false, iota := false, proj := false, decide := false }) only [prod_casesOn_mk_fs, isSentinel32_fallback_fs]
    have hfvEq := hFailOp hSensOp
    have hpbOp : WorkerPostBase envAt w1 { w1 with arena := openRes.arena, fvars := fv1 } :=
      ⟨hextOp, (hpb1.inv'.withArena hextOp hiOp).withFVars hfvExtOp hsvOp hacOp hentOp,
       hfvEq ▸ FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
       rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, WmEnvKept.refl _⟩
    exact ⟨hpb1.trans hpbOp, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
  | false =>
    rw [ite_false_fs]
    have hOkOp' := hOkOp hSensOp
    have hadOp := hOkOp'.1; have hstkOldOp := hOkOp'.2.1; have hstkTopOp := hOkOp'.2.2.1
    have hltOp := hOkOp'.2.2.2.2.2.1; have hcdOp := hOkOp'.2.2.2.2.2.2.1
    have hfvExprD := hOkOp'.2.2.2.2.2.2.2.1; have hsaClose := hOkOp'.2.2.2.2.2.2.2.2
    have hiB := wmInst1_sound 1024 openRes.arena w1.wm a1 openRes.fvarExpr w1.curEpoch
      hiOp hpb1.inv'.wmWF ((hBodyD'.mono hpb1.arenaExt).mono hextOp) hfvExprD (by decide)
    rcases hriB : wmInst1 1024 openRes.arena w1.wm a1 openRes.fvarExpr w1.curEpoch with ⟨ar2, wm2, bodyOpen⟩
    rw [hriB] at hiB; dsimp only at hiB
    simp (config := { zeta := false, zetaDelta := false, iota := false, proj := false, decide := false }) only [prod_casesOn_mk_fs]
    have hextB := hiB.1; have hiA2 := hiB.2.1; have hwm2 := hiB.2.2.1
    have haS2 := hiB.2.2.2.1; have haSp2 := hiB.2.2.2.2.1; have haC2 := hiB.2.2.2.2.2.1
    have heSp2 := hiB.2.2.2.2.2.2.1; have heC2 := hiB.2.2.2.2.2.2.2.1; have heK2 := hiB.2.2.2.2.2.2.2.2.1
    have hpSt2 := hiB.2.2.2.2.2.2.2.2.2.1; have hpFd2 := hiB.2.2.2.2.2.2.2.2.2.2.1
    have hpMk2 := hiB.2.2.2.2.2.2.2.2.2.2.2.1; have hpSp2 := hiB.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hpC2 := hiB.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hBOk := hiB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hext1Op : ArenaExt w1.arena ar2 := hextOp.trans hextB
    have ⟨hsvCl, hacCl, hentCl, hfvCl⟩ := closeBinder_spec hsvOp hacOp (hentOp.mono hextB)
    cases hnsB : isSentinel32 bodyOpen with
    | true =>
      rw [ite_true_fs]; delta inferCoreKhm.match_3
      simp (config := { zeta := false, zetaDelta := false, iota := false, proj := false, decide := false }) only [prod_casesOn_mk_fs, isSentinel32_fallback_fs]
      have hwFail : WorkerInv envAt { w1 with arena := ar2, wm := wm2, fvars := fv1.closeBinder } :=
        (hpb1.inv'.withArenaWm hext1Op hiA2 hwm2).withFVars (hfvExtOp.trans hfvCl) hsvCl hacCl hentCl
      exact ⟨hpb1.trans ⟨hext1Op, hwFail, hsaClose, rfl, rfl, rfl, Nat.le_refl _,
               haSp2, haC2, fun _ _ => by unfold WmArea.argAt; rw [haS2],
               hpSp2, hpC2, fun _ _ => by rw [hpSt2, hpFd2, hpMk2]; exact ⟨rfl, rfl, rfl⟩,
               ⟨heSp2, heC2, heK2⟩⟩,
             fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
    | false =>
      rw [ite_false_fs]; delta inferCoreKhm.match_3
      simp (config := { zeta := false, zetaDelta := false, iota := false, proj := false, decide := false }) only [prod_casesOn_mk_fs, hnsB, ite_false_fs]
      have hBodyOpD := hBOk hnsB
      have hZetaB : zeta (Body.instantiate1 (.fvar openRes.fvarId.toNat Dom) 0) =
          (zeta Body).instantiate1 (.fvar openRes.fvarId.toNat (zeta Dom)) 0 :=
        wmInst1_zeta_eq hiOp ((hBodyD'.mono hpb1.arenaExt).mono hextOp) hfvExprD (by rw [hriB]; exact hnsB)
      have ⟨hActBOp, hRCBOp⟩ := renCanon_open_binder hpb1.inv'.fvarValid hsvOp hpb1.inv'.fvarChain hacOp
        hfvExtOp hadOp hstkOldOp hstkTopOp hltOp hcdOp
        ((hpb1.activeExpr_iff Dom).mpr hAct.1) ((hpb1.activeExpr_iff Body).mpr hAct.2)
      let wOp := { w1 with arena := ar2, wm := wm2, fvars := fv1 }
      have hwOp : WorkerInv envAt wOp :=
        (hpb1.inv'.withArenaWm hext1Op hiA2 hwm2).withFVars hfvExtOp hsvOp hacOp (hentOp.mono hextB)
      have hIB := ih.hInfer isIO { w1 with arena := ar2, wm := wm2, fvars := fv1 } bodyOpen
        (Body.instantiate1 (.fvar openRes.fvarId.toNat Dom) 0) hwOp hBodyOpD hActBOp
      rcases hrIB : inferKhm fuel isIO { w1 with arena := ar2, wm := wm2, fvars := fv1 } bodyOpen with ⟨w2, bt⟩
      rw [hrIB] at hIB
      dsimp (config := { zeta := false, zetaDelta := false, proj := false, etaStruct := .none }) only [whnfKhm.match_1]
      obtain ⟨hpb2, hIBOk⟩ := hIB
      have hClosePost : ∀ (wX : ConIxWorker), WorkerPostBase envAt wOp wX →
          WorkerPostBase envAt w1 { wX with fvars := wX.fvars.closeBinder } ∧
          FVarTableExt fv1 wX.fvars.closeBinder := by
        intro wX hpbX
        have ⟨hsvCX, hacCX, hentCX, hfvCX⟩ := closeBinder_spec hpbX.inv'.fvarValid hpbX.inv'.fvarChain hpbX.inv'.fvarEntries
        have hsaCX : FVarSameActive w1.fvars wX.fvars.closeBinder := by
          have h1 : FVarSameActive fv1.closeBinder wX.fvars.closeBinder := by
            obtain ⟨hextF, hadF, hstkF⟩ := hpbX.fvarSame
            unfold ScopedFVarTable.closeBinder
            have hne1 : (fv1.activeDepth == (0 : UInt32)) = false := by
              cases hb : (fv1.activeDepth == (0 : UInt32)) with
              | false => rfl
              | true =>
                have h0 : (0 : UInt32).toNat = 0 := rfl
                have := congrArg UInt32.toNat ((beqU32_eq_true _ _).mp hb); omega
            have hneX : (wX.fvars.activeDepth == (0 : UInt32)) = false := by rw [hadF]; exact hne1
            rw [hne1, hneX, ite_false_fs, ite_false_fs]
            refine ⟨⟨hextF.maxFVars_eq, hextF.activeCap_eq, hextF.nextFVar_le, hextF.parent_agree⟩,
                    by dsimp only; rw [hadF], fun m hm => ?_⟩
            have h1n : (1 : UInt32).toNat = 1 := rfl
            have hsub : (fv1.activeDepth - (1 : UInt32)).toNat = w1.fvars.activeDepth.toNat := by
              rw [u32_sub_toNat_fs (by show 1 ≤ fv1.activeDepth.toNat; omega), hadOp]; omega
            have hm' : m < wOp.fvars.activeDepth.toNat := by
              change m < (fv1.activeDepth - (1 : UInt32)).toNat at hm
              change m < fv1.activeDepth.toNat; omega
            exact hstkF m hm'
          exact hsaClose.trans h1
        exact ⟨⟨hext1Op.trans hpbX.arenaExt, hpbX.inv'.withFVars hfvCX hsvCX hacCX hentCX, hsaCX,
                hpbX.epEq, hpbX.tlEq, hpbX.tcEq, hpbX.mrLe,
                hpbX.argSpEq.trans haSp2, hpbX.argCapEq.trans haC2,
                fun idx hidx => (hpbX.argKept idx (by change idx.toNat < wm2.argSp.toNat; rw [haSp2]; exact hidx)).trans
                  (by unfold WmArea.argAt; rw [haS2]),
                hpbX.projSpEq.trans hpSp2, hpbX.projCapEq.trans hpC2,
                fun idx hidx => by
                  have ⟨p1, p2, p3⟩ := hpbX.projKept idx (by change idx < wm2.projSp.toNat; rw [hpSp2]; exact hidx)
                  rw [p1, p2, p3]; change wm2.projStruct.getD idx 0 = _ ∧ _ ∧ _
                  rw [hpSt2, hpFd2, hpMk2]; exact ⟨rfl, rfl, rfl⟩,
                WmEnvKept.trans ⟨heSp2, heC2, heK2⟩ hpbX.envKept⟩,
               hpbX.fvarSame.1.trans hfvCX⟩
      refine ite_elim_fs (P := InferKhmPost envAt isIO w ELam)
        (fun _ => ⟨hpb1.trans (hClosePost w2 hpb2).1, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩)
        (fun hns2 => ?_)
      obtain ⟨Bt, hBtD, hSubBt, hSelfBt, hActBt, hInfBod⟩ := hIBOk hns2
      have hLamFinish : ∀ (w3 : ConIxWorker) (ar3 ar4 : ConIxArena) (btAbs piRes : ExprId),
          WorkerPostBase envAt w2 w3 →
          ArenaExt w3.arena ar3 → ArenaInv ar3 →
          ArenaExt ar3 ar4 → ArenaInv ar4 →
          (isSentinel32 piRes = false →
            ExprDenotes ar4 piRes (.forallE Dom (Bt.abstract1 openRes.fvarId.toNat 0) { pw := decodePwCode8 pwF })) →
          ((∃ pwI, (renCanon w1.fvars Body).lamPw = some pwI ∧ decodePwCode8 (w.arena.exprPwCode e) = pwI) ∨
           ∀ (lim caps : UInt32), w3.maxReadLim.toNat ≤ lim.toNat →
             capsCompatible w2.taskCaps caps = true → CapsSound w2.arena.env envAt lim caps →
             ∃ (Btt : Expr .anon) (VLvl : Level),
               KhmInferLE_C (envAt lim) .io w3.fvars.activeDepth.toNat (renCanon w3.fvars Bt) Btt ∧
               KhmRedLE_C (envAt lim) w3.fvars.activeDepth.toNat Btt (.sort VLvl) ∧
               Level.zeronessOf VLvl = decodePwCode8 (w.arena.exprPwCode e)) →
          InferKhmPost envAt isIO w ELam ({ { w3 with fvars := w3.fvars.closeBinder } with arena := ar4 }, piRes) := by
        intro w3 ar3 ar4 btAbs piRes hpb3 hextA3 _ hextA4 hiA4 hPiResOk hPwCase
        let w4 : ConIxWorker := { w3 with fvars := w3.fvars.closeBinder }
        have ⟨hpb14, hfvExtOp4⟩ := hClosePost w3 (hpb2.trans hpb3)
        have hpbAll4 := hpb1.trans hpb14
        have hpb44 : WorkerPostBase envAt w4 { w4 with arena := ar4 } :=
          ⟨hextA3.trans hextA4, hpb14.inv'.withArena (hextA3.trans hextA4) hiA4, FVarSameActive.refl _,
           rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, WmEnvKept.refl _⟩
        refine ⟨hpbAll4.trans hpb44, fun hnsPi => ?_⟩
        have hPiD4 : ExprDenotes ar4 piRes (.forallE Dom (Bt.abstract1 openRes.fvarId.toNat 0) { pw := decodePwCode8 (w.arena.exprPwCode e) }) := by
          rw [← hpwEq]; exact hPiResOk hnsPi
        have hActBtOp : ActiveExpr fv1 Bt := (hpb2.activeExpr_iff Bt).mp hActBt
        have ⟨hActAbs, hRCAbs⟩ := renCanon_abstract_top hpb1.inv'.fvarValid hsvOp (hpb14.epEq ▸ hpb14.inv'.fvarValid)
          hpb1.inv'.fvarChain hacOp hfvExtOp hpb14.fvarSame hfvExtOp4 hadOp hstkOldOp hstkTopOp hltOp hcdOp hActBtOp
        have hSubAbs : FVarsSub (Bt.abstract1 openRes.fvarId.toNat 0) (.lam Dom Body { pw := decodePwCode8 (w.arena.exprPwCode e) }) := by
          intro v hv
          have hBtOrdOcc : FVarsOrdered (fun u => OccFVarExpr (.lam Dom Body { pw := decodePwCode8 (w.arena.exprPwCode e) }) u ∨ u = openRes.fvarId.toNat) Bt := by
            refine fVarsOrdered_iff_in_and_self.mpr ⟨fun u hu => ?_, (fVarsOrdered_iff_in_and_self.mp hActBtOp).2⟩
            rcases occFVarExpr_instantiate1_mp (hSubBt u hu) with hB | hFv
            · exact Or.inl (Or.inr hB)
            · rcases hFv with rfl | hD
              · exact Or.inr rfl
              · exact Or.inl (Or.inl hD)
          have hLtOcc : ∀ u, OccFVarExpr (.lam Dom Body { pw := decodePwCode8 (w.arena.exprPwCode e) }) u → u < openRes.fvarId.toNat :=
            fun u hu => hltOp u (fVarsOrdered_to_fVarsIn ((hpb1.activeExpr_iff ELam).mpr hAct) u hu)
          exact fVarsOrdered_to_fVarsIn (fVarsOrdered_abstract1_top hLtOcc 0 hBtOrdOcc) v hv
        have hSubRes : FVarsSub (.forallE Dom (Bt.abstract1 openRes.fvarId.toNat 0) { pw := decodePwCode8 (w.arena.exprPwCode e) }) ELam := by
          intro v hv; rcases hv with h1 | h2
          · exact Or.inl h1
          · exact hSubAbs v h2
        have hActRes : ActiveExpr w4.fvars (.forallE Dom (Bt.abstract1 openRes.fvarId.toNat 0) { pw := decodePwCode8 (w.arena.exprPwCode e) }) :=
          ⟨(hpbAll4.activeExpr_iff Dom).mpr hAct.1, hActAbs⟩
        refine ⟨_, hPiD4, hSubRes, (fVarsOrdered_iff_in_and_self.mp hActRes).2, hActRes, fun lim caps hlim hcomp hcs => ?_⟩
        have hlim3 : w3.maxReadLim.toNat ≤ lim.toNat := hlim
        have hlim2 : w2.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb3.mrLe hlim3
        have hlim1 : w1.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb2.mrLe hlim2
        have hd4 : w4.fvars.activeDepth = w1.fvars.activeDepth := hpb14.activeDepth_eq
        have hd2 : w2.fvars.activeDepth.toNat = w1.fvars.activeDepth.toNat + 1 := by rw [hpb2.activeDepth_eq]; exact hadOp
        have hrcE4 : renCanon w4.fvars ELam = .lam (renCanon w1.fvars Dom) (renCanon w1.fvars Body) { pw := decodePwCode8 (w.arena.exprPwCode e) } :=
          hpb14.renCanon_eq hpb1.inv' ((hpb1.activeExpr_iff ELam).mpr hAct)
        have hrcRes4 : renCanon w4.fvars (.forallE Dom (Bt.abstract1 openRes.fvarId.toNat 0) { pw := decodePwCode8 (w.arena.exprPwCode e) }) =
            .forallE (renCanon w1.fvars Dom) ((renCanon w2.fvars Bt).abstract1 w1.fvars.activeDepth.toNat 0) { pw := decodePwCode8 (w.arena.exprPwCode e) } := by
          show Expr.forallE (renCanon w4.fvars Dom) (renCanon w4.fvars (Bt.abstract1 openRes.fvarId.toNat 0)) _ = _
          rw [hpb14.renCanon_eq hpb1.inv' ((hpb1.activeExpr_iff Dom).mpr hAct.1), hRCAbs, hpb2.renCanon_eq hwOp hActBtOp]
        obtain ⟨BtK, hInfBtK, hBtKLE⟩ := hInfBod lim caps hlim2 (hpb1.tcEq ▸ hcomp) ((hpb1.arenaExt.trans hext1Op).env_eq_get ▸ hcs)
        have hInfBtK1 : KhmInfer (envAt lim) (if isIO then .io else .full) (w1.fvars.activeDepth.toNat + 1)
            ((renCanon w1.fvars Body).instantiate1 (.fvar w1.fvars.activeDepth.toNat (renCanon w1.fvars Dom)) 0) BtK := by
          rw [← hd2, ← hRCBOp hZetaB, ← hpb2.renCanon_eq hwOp hActBOp]; exact hInfBtK
        have hDomFull : (if isIO then Grade.io else .full) = .full →
            ∃ (S : Expr .anon) (U : Level),
              KhmInfer (envAt lim) .full w1.fvars.activeDepth.toNat (renCanon w1.fvars Dom) S ∧
              KhmRed (envAt lim) w1.fvars.activeDepth.toNat S (.sort U) := by
          intro hgf
          have hioF : isIO = false := by cases isIO with | false => rfl | true => exact Grade.noConfusion hgf
          exact hDomInf hdomOkT hioF lim caps hlim1 hcomp hcs
        have hDomChosen : ∃ (S : Expr .anon) (U : Level),
            ((if isIO then Grade.io else .full) = .full → KhmInfer (envAt lim) .full w1.fvars.activeDepth.toNat (renCanon w1.fvars Dom) S) ∧
            ((if isIO then Grade.io else .full) = .full → KhmRed (envAt lim) w1.fvars.activeDepth.toNat S (.sort U)) := by
          cases isIO with
          | true => exact ⟨.sort .zero, .zero, fun h => Grade.noConfusion h, fun h => Grade.noConfusion h⟩
          | false =>
            obtain ⟨S, U, h1, h2⟩ := hDomFull rfl
            exact ⟨S, U, fun _ => h1, fun _ => h2⟩
        obtain ⟨SDom, UDom, hSDom, hUDom⟩ := hDomChosen
        change KhmInferLE_C (envAt lim) (if isIO then .io else .full) w4.fvars.activeDepth.toNat (renCanon w4.fvars ELam) (renCanon w4.fvars _)
        rw [hd4, hrcE4, hrcRes4]
        have hAbsLE : LevelEquivExpr (BtK.abstract1 w1.fvars.activeDepth.toNat 0)
            ((renCanon w2.fvars Bt).abstract1 w1.fvars.activeDepth.toNat 0) :=
          LevelEquivExpr.abstract1 w1.fvars.activeDepth.toNat hBtKLE 0
        refine ⟨.forallE (renCanon w1.fvars Dom) (BtK.abstract1 w1.fvars.activeDepth.toNat 0) { pw := decodePwCode8 (w.arena.exprPwCode e) },
                ?_, .forallE (noLetE_levelEquiv_refl (renCanon_noLetE _ _)) hAbsLE⟩
        rcases hPwCase with ⟨pwI, hlpw, hpwEqI⟩ | hSortCheck
        · refine .lam (btt := .sort .zero) (v := .zero) hSDom hUDom hInfBtK1
            (fun pw' h' => by rw [hlpw, Option.some.injEq] at h'; rw [← h', hpwEqI])
            (fun h => by rw [hlpw] at h; exact absurd h (by simp))
            (fun h => by rw [hlpw] at h; exact absurd h (by simp))
            (fun h => by rw [hlpw] at h; exact absurd h (by simp))
        · obtain ⟨Btt, VLvl, hInfBtt, hRedV, hZeroV⟩ := hSortCheck lim caps hlim3
            ((hpb1.tcEq ▸ hpb2.tcEq) ▸ hcomp) (((hpb1.arenaExt.trans hext1Op).trans hpb2.arenaExt).env_eq_get ▸ hcs)
          obtain ⟨BttK, hInfBttK, hBttKLE⟩ := hInfBtt
          obtain ⟨VK, hRedVK, hVKLE⟩ := khmRedLE_C_sort_inv hRedV
          obtain ⟨Btt1, hBtt1LE, hRedBtt1⟩ := khmRed_levelEquiv (hw.envSim.storeNoLetE lim) hRedVK hBttKLE.symm
          cases hBtt1LE with
          | @sort _ V2 hVKLE2 =>
            have hVEqAll : LevelEquiv V2 VLvl := fun φ => (hVKLE2 φ).symm.trans (hVKLE φ)
            have hInfBttK' : KhmInfer (envAt lim) .io (w1.fvars.activeDepth.toNat + 1) (renCanon w2.fvars Bt) BttK := by
              rw [← hd2, ← hpb3.activeDepth_eq, ← hpb3.renCanon_eq hpb2.inv' hActBt]; exact hInfBttK
            obtain ⟨BttK', hBttK'LE, hInfBtKBtt⟩ := khmInfer_levelEquiv (hw.envSim.storeNoLetE lim) hInfBttK' hBtKLE.symm
            have hRedBtt1' : KhmRed (envAt lim) (w1.fvars.activeDepth.toNat + 1) BttK (.sort V2) := by
              rw [← hd2, ← hpb3.activeDepth_eq]; exact hRedBtt1
            obtain ⟨Btt2, hBtt2LE, hRedBtt2⟩ := khmRed_levelEquiv (hw.envSim.storeNoLetE lim) hRedBtt1' hBttK'LE
            cases hBtt2LE with
            | @sort _ V3 hVKLE3 =>
              have hVEqFin : LevelEquiv V3 VLvl := fun φ => ((hVKLE3 φ).symm.trans (hVKLE2 φ).symm).trans (hVKLE φ)
              have hZeroFin : Level.zeronessOf V3 = decodePwCode8 (w.arena.exprPwCode e) := by
                rw [← hZeroV]; exact levelEquiv_zeronessOf hVEqFin
              refine .lam hSDom hUDom hInfBtK1 (fun pwI hlpw => ?_) (fun _ => hInfBtKBtt) (fun _ => hRedBtt2) (fun _ => hZeroFin)
              have hRedV' : KhmRedLE_C (envAt lim) (w1.fvars.activeDepth.toNat + 1) Btt (.sort VLvl) := by
                rw [← hd2, ← hpb3.activeDepth_eq]; exact hRedV
              have hpwI := khmInfer_lam_pw_of_sort
                ⟨BtK, hInfBtK1, hBtKLE⟩
                ⟨BttK, hInfBttK', hBttKLE⟩
                hRedV' hlpw
              rw [← hZeroV, hpwI]
      split
      rename_i w3 pwOk heq
      split at heq
      · rename_i htagL
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        extract_lets w4
        have ⟨hpb14, _⟩ := hClosePost w2 hpb2
        have hpbAll4 := hpb1.trans hpb14
        refine ite_elim_fs (P := InferKhmPost envAt isIO w ELam)
          (fun _ => ⟨hpbAll4, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩)
          (fun hpwOkNF => ?_)
        change (!beqU32 pwF (w2.arena.exprPwCode bodyOpen)) = false at hpwOkNF
        have hpwOkT : beqU32 pwF (w2.arena.exprPwCode bodyOpen) = true := by
          cases h : beqU32 pwF (w2.arena.exprPwCode bodyOpen) <;> simp [h] at hpwOkNF ⊢
        change beqU32 (w2.arena.exprTag bodyOpen) etagLam = true at htagL
        have htL : w2.arena.exprTag bodyOpen = etagLam := (beqU32_eq_true _ _).mp htagL
        have hpwB : pwF = w2.arena.exprPwCode bodyOpen := (beqU32_eq_true _ _).mp hpwOkT
        have hPwChain : ∃ pwI, (renCanon w1.fvars Body).lamPw = some pwI ∧ decodePwCode8 (w.arena.exprPwCode e) = pwI := by
          have hBodyOpD2 := hBodyOpD.mono hpb2.arenaExt
          generalize hBOEq : Body.instantiate1 (.fvar openRes.fvarId.toNat Dom) 0 = BO at hBodyOpD2
          cases hBodyOpD2 with
          | @lam _ _ _ _ _ _ _ _ _ _ _ =>
            have hLamBody : ∃ tyB bB, Body = .lam tyB bB { pw := decodePwCode8 (w2.arena.exprPwCode bodyOpen) } := by
              cases Body with
              | lam tyB bB mbB =>
                simp only [Expr.instantiate1, Expr.lam.injEq] at hBOEq
                exact ⟨tyB, bB, by rw [hBOEq.2.2]⟩
              | bvar idx =>
                unfold Expr.instantiate1 at hBOEq
                split at hBOEq
                · simp at hBOEq
                · split at hBOEq <;> simp at hBOEq
              | fvar _ _ | sort _ | const _ _ | app _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
                simp [Expr.instantiate1] at hBOEq
            obtain ⟨tyB, bB, hBEq⟩ := hLamBody
            refine ⟨decodePwCode8 (w2.arena.exprPwCode bodyOpen), ?_, by rw [← hpwEq, hpwB]⟩
            rw [hBEq]; rfl
          | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
          | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
          | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _
          | strLit _ ht' _ _ _ | proj _ ht' _ _ _ _ _ _ => rw [htL] at ht'; exact absurd ht' (by decide)
        rw [withAbstractForallE_eq_fs2]
        have hAbs := wmAbstract1_sound openRes.fvarId w4.curEpoch 1024 w4.arena 0 bt
          hpb14.inv'.arenaInv hBtD (by decide)
        rcases hrAbs : wmAbstract1 openRes.fvarId w4.curEpoch 1024 w4.arena 0 bt with ⟨ar3, btAbs⟩
        rw [hrAbs] at hAbs
        rw [prod_casesOn_mk_fs]
        obtain ⟨hextA3, hiA3, hAbsOk⟩ := hAbs
        have hpb43 : WorkerPostBase envAt w4 { w4 with arena := ar3 } :=
          ⟨hextA3, hpb14.inv'.withArena hextA3 hiA3, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
           rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, WmEnvKept.refl _⟩
        refine ite_elim_fs (P := InferKhmPost envAt isIO w ELam)
          (fun _ => ⟨hpbAll4.trans hpb43, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩)
          (fun hnsAbs => ?_)
        have hBtAbsD := hAbsOk hnsAbs
        have hMkF := mkForallE_spec ar3 a0 btAbs pwF w4.curEpoch hiA3
          ((hDomD1.mono hpb14.arenaExt).mono hextA3) hBtAbsD hpwLt
        rcases hrMkF : ar3.mkForallE a0 btAbs pwF w4.curEpoch with ⟨ar4, piRes⟩
        rw [hrMkF] at hMkF
        rw [prod_casesOn_mk_fs]
        obtain ⟨hextA4, hiA4, hPiResOk⟩ := hMkF
        exact hLamFinish w2 ar3 ar4 btAbs piRes (WorkerPostBase.refl hpb2.inv') hextA3 hiA3 hextA4 hiA4 hPiResOk (Or.inl hPwChain)
      · rename_i _
        have hIT := ih.hInfer true w2 bt Bt hpb2.inv' hBtD hActBt
        rcases hrIT : inferKhm fuel true w2 bt with ⟨wT, btt⟩
        rw [hrIT] at hIT heq
        dsimp (config := { zeta := false, zetaDelta := false, proj := false, etaStruct := .none }) only [whnfKhm.match_1] at heq
        obtain ⟨hpbT, hITOk⟩ := hIT
        split at heq
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          rw [show (!false) = true from rfl, ite_true_fs]
          exact ⟨hpb1.trans (hClosePost wT (hpb2.trans hpbT)).1, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
        · rename_i hsbttNF
          have hsbtt : isSentinel32 btt = false := by cases h : isSentinel32 btt <;> simp [h] at hsbttNF ⊢
          obtain ⟨Btt, hBttD, _, _, hActBtt, hInfBt⟩ := hITOk hsbtt
          have hESV := ih.hEnsureSort wT btt Btt hpbT.inv' hBttD hActBtt
          rcases hrESV : ensureSortKhm fuel wT btt with ⟨wV, vLvl⟩
          rw [hrESV] at hESV heq
          dsimp (config := { zeta := false, zetaDelta := false, proj := false, etaStruct := .none }) only [inferCoreKhm.match_1] at heq
          obtain ⟨hpbV, hESVOk⟩ := hESV
          have hpbTV := hpbT.trans hpbV
          split at heq
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            rw [show (!false) = true from rfl, ite_true_fs]
            exact ⟨hpb1.trans (hClosePost wV (hpb2.trans hpbTV)).1, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
          · rename_i hsvNF
            have hsv : isSentinel32 vLvl = false := by cases h : isSentinel32 vLvl <;> simp [h] at hsvNF ⊢
            obtain ⟨VLvl, hVLvlD, hRedV⟩ := hESVOk hsv
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            extract_lets w4
            have ⟨hpb14, _⟩ := hClosePost wV (hpb2.trans hpbTV)
            have hpbAll4 := hpb1.trans hpb14
            refine ite_elim_fs (P := InferKhmPost envAt isIO w ELam)
              (fun _ => ⟨hpbAll4, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩)
              (fun hpwOkNF => ?_)
            change (!beqU32 pwF (wV.arena.lvlZeronessPwCode vLvl)) = false at hpwOkNF
            have hpwOkT : beqU32 pwF (wV.arena.lvlZeronessPwCode vLvl) = true := by
              cases h : beqU32 pwF (wV.arena.lvlZeronessPwCode vLvl) <;> simp [h] at hpwOkNF ⊢
            have hpwMatch : pwF = wV.arena.lvlZeronessPwCode vLvl := (beqU32_eq_true _ _).mp hpwOkT
            rw [withAbstractForallE_eq_fs2]
            have hAbs := wmAbstract1_sound openRes.fvarId w4.curEpoch 1024 w4.arena 0 bt
              hpb14.inv'.arenaInv (hBtD.mono hpbTV.arenaExt) (by decide)
            rcases hrAbs : wmAbstract1 openRes.fvarId w4.curEpoch 1024 w4.arena 0 bt with ⟨ar3, btAbs⟩
            rw [hrAbs] at hAbs
            rw [prod_casesOn_mk_fs]
            obtain ⟨hextA3, hiA3, hAbsOk⟩ := hAbs
            have hpb43 : WorkerPostBase envAt w4 { w4 with arena := ar3 } :=
              ⟨hextA3, hpb14.inv'.withArena hextA3 hiA3, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
               rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, WmEnvKept.refl _⟩
            refine ite_elim_fs (P := InferKhmPost envAt isIO w ELam)
              (fun _ => ⟨hpbAll4.trans hpb43, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩)
              (fun hnsAbs => ?_)
            have hBtAbsD := hAbsOk hnsAbs
            have hMkF := mkForallE_spec ar3 a0 btAbs pwF w4.curEpoch hiA3
              ((hDomD1.mono hpb14.arenaExt).mono hextA3) hBtAbsD hpwLt
            rcases hrMkF : ar3.mkForallE a0 btAbs pwF w4.curEpoch with ⟨ar4, piRes⟩
            rw [hrMkF] at hMkF
            rw [prod_casesOn_mk_fs]
            obtain ⟨hextA4, hiA4, hPiResOk⟩ := hMkF
            refine hLamFinish wV ar3 ar4 btAbs piRes hpbTV hextA3 hiA3 hextA4 hiA4 hPiResOk (Or.inr fun lim caps hlim hcomp hcs => ?_)
            refine ⟨renCanon wV.fvars Btt, VLvl, ?_, hRedV lim caps hlim (hpbT.tcEq ▸ hcomp) (hpbT.arenaExt.env_eq_get ▸ hcs), ?_⟩
            · rw [hpbV.activeDepth_eq, hpbV.renCanon_eq hpbT.inv' ((hpbT.activeExpr_iff Bt).mpr hActBt),
                  hpbV.renCanon_eq hpbT.inv' hActBtt]
              exact hInfBt lim caps (Nat.le_trans hpbV.mrLe hlim) hcomp hcs
            · rw [← hpwEq, hpwMatch]
              exact (lvlZeronessPwCode_sound wV.arena hpbV.inv'.arenaInv.lvlInv vLvl hVLvlD (hpwMatch ▸ hpwVal)).symm

set_option maxRecDepth 2000 in
private theorem inferCoreKhm_step {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel) :
    ∀ (isIO : Bool) (w : ConIxWorker) (e : ExprId) (E : Expr .anon),
      WorkerInv envAt w → ExprDenotes w.arena e E → ActiveExpr w.fvars E →
      InferKhmPost envAt isIO w E (inferCoreKhm (fuel + 1) isIO w e) := by
  intro isIO w e E hw hE hAct
  obtain ⟨rest, _, _, _, _, _, _, _, _, hEq, _, _, _, _, _, _, _, _⟩ := fastBrec_all_eqs fuel
  rw [congrFun (congrFun (congrFun hEq isIO) w) e]
  refine unfold_brec_step_fs (M := FastBrecM) (P := InferKhmPost envAt isIO w E)
    (fun m bm => inferCoreKhm._f m bm isIO w e) (fun m bm hm hbm => ?_)
  delta inferCoreKhm._f
  refine whnfKhm_match3_elim_fs (M := FastBrecM) (P := InferKhmPost envAt isIO w E)
    m (fun n b' hm' hb' => ?_) (hm ▸ Nat.succ_ne_zero fuel)
  cases hm; cases hm'; cases hbm; cases hb'
  simp (config := { iota := false, zeta := false, zetaDelta := false, decide := false }) only
  extract_lets t a0 a1 cs m0 nLvls rawTy w1c w1n w1s pwF val body argBase structCid tblIdx pt ti numFields w0p
  -- 1. Sort
  refine ite_elim_fs (P := InferKhmPost envAt isIO w E) (fun hS => ?_) (fun _ => ?_)
  · have ht : w.arena.exprTag e = etagSort := (beqU32_eq_true _ _).mp hS
    cases hE with
    | @sort _ _ U _ _ ha0 hu =>
      rw [withMkLvlSuccSort_eq_fs2]
      have hu' : LvlDenotes w.arena a0 U := by dsimp only [a0]; rw [ha0]; exact hu
      have hExt := mkLvlSucc_ext w.arena a0 w.curEpoch hw.arenaInv.lvlInv hu'
      have hSp := mkLvlSucc_spec w.arena a0 w.curEpoch hw.arenaInv.lvlInv hu'
      rcases hrSu : w.arena.mkLvlSucc a0 w.curEpoch with ⟨ar1, su⟩
      rw [hrSu] at hExt hSp
      rw [prod_casesOn_mk_fs]
      obtain ⟨hext1, hexpr1, hiLvl1⟩ := hExt
      have hiA1 : ArenaInv ar1 := arenaInv_of_lvl_only hw.arenaInv hext1 hexpr1 hiLvl1
      have hpb1 : WorkerPostBase envAt w { w with arena := ar1 } :=
        ⟨hext1, hw.withArena hext1 hiA1, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
         rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, WmEnvKept.refl _⟩
      refine ite_elim_fs (P := InferKhmPost envAt isIO w _)
        (fun _ => ⟨hpb1, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩) (fun hnsSu => ?_)
      obtain ⟨_, _, _, hSuD⟩ := hSp hnsSu
      have hMkS := mkSort_spec ar1 su w.curEpoch hiA1 hSuD
      rcases hrS : ar1.mkSort su w.curEpoch with ⟨ar2, res⟩
      rw [hrS] at hMkS
      rw [prod_casesOn_mk_fs]
      obtain ⟨hext2, hiA2, hSortOk⟩ := hMkS
      have hpb2 : WorkerPostBase envAt w { w with arena := ar2 } :=
        ⟨hext1.trans hext2, hw.withArena (hext1.trans hext2) hiA2, FVarSameActive.refl _,
         rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, WmEnvKept.refl _⟩
      refine ⟨hpb2, fun hnsRes => ⟨.sort (.succ U), hSortOk hnsRes, (fun _ h => nomatch h), trivial, trivial,
        fun lim _ _ _ _ => ⟨.sort (.succ U), .sort, noLetE_levelEquiv_refl trivial⟩⟩⟩
    | bvar _ ht' _ | fvar _ ht' _ _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
    | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _
    | forallE _ ht' _ _ _ _ | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _
    | strLit _ ht' _ _ _ | proj _ ht' _ _ _ _ _ _ => rw [ht] at ht'; exact absurd ht' (by decide)
  -- 2. FVar
  refine ite_elim_fs (P := InferKhmPost envAt isIO w E) (fun hF => ?_) (fun _ => ?_)
  · have ht : w.arena.exprTag e = etagFVar := (beqU32_eq_true _ _).mp hF
    cases hE with
    | @fvar _ fid domId Dom _ _ ha0 ha1 hDomD =>
      refine ite_elim_fs (P := InferKhmPost envAt isIO w (.fvar fid.toNat Dom)) (fun hActF => ?_)
        (fun _ => ⟨WorkerPostBase.refl hw, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩)
      have ⟨hIsAct, _⟩ := (Bool.and_eq_true _ _).mp hActF
      have hDepthLt : w.fvars.activeDepth.toNat < 2 ^ 16 :=
        Nat.lt_of_le_of_lt hw.fvarValid.2.2.2.2.2.2.2.2.2.2.2.1 hw.fvarEntries.activeCapLt
      have ⟨m, hmLt, hmEq⟩ := (isActive_iff hw.fvarValid hDepthLt a0).mp hIsAct
      have hActFid : ActiveSet w.fvars fid.toNat := ⟨m, hmLt, by dsimp only [a0] at hmEq; rw [ha0] at hmEq; exact congrArg UInt32.toNat hmEq⟩
      have hCdLt := canonDepth_lt_activeDepth hw.fvarValid hw.fvarChain hActFid
      have hActDom : ActiveExpr w.fvars Dom := fVarsOrdered_mono (fun _ h => h.1) hAct.2
      refine ⟨WorkerPostBase.refl hw, fun _ => ⟨Dom, by dsimp only [a1]; rw [ha1]; exact hDomD,
        fun _ h => Or.inr h, (fVarsOrdered_iff_in_and_self.mp hActDom).2, hActDom,
        fun lim _ _ _ _ => ⟨renCanon w.fvars Dom, .fvar hCdLt, noLetE_levelEquiv_refl (renCanon_noLetE _ _)⟩⟩⟩
    | bvar _ ht' _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
    | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _
    | forallE _ ht' _ _ _ _ | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _
    | strLit _ ht' _ _ _ | proj _ ht' _ _ _ _ _ _ => rw [ht] at ht'; exact absurd ht' (by decide)
  -- 3. Const
  refine ite_elim_fs (P := InferKhmPost envAt isIO w E) (fun hC => ?_) (fun _ => ?_)
  · exact @inferCoreKhm_const envAt isIO w e a0 m0 rawTy nLvls cs w1c E hw hE hC rfl rfl rfl rfl rfl rfl
  -- 4. NatLit
  refine ite_elim_fs (P := InferKhmPost envAt isIO w E) (fun hN => ?_) (fun _ => ?_)
  · have hEeq := hE.nat_inv hN
    refine ite_elim_fs (P := InferKhmPost envAt isIO w E)
      (fun _ => ⟨WorkerPostBase.refl hw, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩) (fun hchkN => ?_)
    have ⟨hcNF, hvNF⟩ := Bool.or_eq_false_iff.mp hchkN
    have hcNat : capsHasNat w.taskCaps = true := by cases h : capsHasNat w.taskCaps <;> simp [h] at hcNF ⊢
    have hvNat : w.arena.env.consts.isVisibleAt cidNat w.taskLimit = true := by
      cases h : w.arena.env.consts.isVisibleAt cidNat w.taskLimit <;> simp [h] at hvNF ⊢
    obtain ⟨hpbN, haN, _, _, _⟩ := noteReadLim_workerInv hw (declLimit_succ_le_of_visible hvNat).2
    rw [withMkConst0_eq_fs2]
    have hmk := mkConst0_spec w1n.arena cidNat w1n.curEpoch hpbN.inv'.arenaInv
    rcases hrmk : w1n.arena.mkConst0 cidNat w1n.curEpoch with ⟨ar1, natTy⟩
    rw [hrmk] at hmk
    rw [prod_casesOn_mk_fs]
    obtain ⟨hext1, hi1, hNatOk⟩ := hmk
    refine ⟨hpbN.trans ⟨hext1, hpbN.inv'.withArena hext1 hi1, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
              rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, WmEnvKept.refl _⟩, fun hnsN => ?_⟩
    have hNatD : ExprDenotes ar1 natTy (.const natName []) := by
      have h := hNatOk hnsN
      rw [haN, hw.envSim.pinnedRoles cidNat .nat rfl] at h; exact h
    refine ⟨.const natName [], hNatD, (fun _ h => nomatch h), trivial, trivial, fun lim caps _ hcomp hcs => ?_⟩
    rw [hEeq]
    exact ⟨.const natName [], .natLit (hcs.natLit (capsCompatible_hasNat hcomp hcNat)).1, noLetE_levelEquiv_refl trivial⟩
  -- 5. StrLit
  refine ite_elim_fs (P := InferKhmPost envAt isIO w E) (fun hStr => ?_) (fun _ => ?_)
  · have ht : w.arena.exprTag e = etagStrLit := (beqU32_eq_true _ _).mp hStr
    cases hE with
    | strLit _ _ _ _ _ =>
      refine ite_elim_fs (P := InferKhmPost envAt isIO w _)
        (fun _ => ⟨WorkerPostBase.refl hw, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩) (fun hchkS => ?_)
      have ⟨hcSF, hvSF⟩ := Bool.or_eq_false_iff.mp hchkS
      have hcStr : capsHasStr w.taskCaps = true := by cases h : capsHasStr w.taskCaps <;> simp [h] at hcSF ⊢
      have hvStr : w.arena.env.consts.isVisibleAt cidString w.taskLimit = true := by
        cases h : w.arena.env.consts.isVisibleAt cidString w.taskLimit <;> simp [h] at hvSF ⊢
      obtain ⟨hpbN, haN, _, _, _⟩ := noteReadLim_workerInv hw (declLimit_succ_le_of_visible hvStr).2
      rw [withMkConst0_eq_fs2]
      have hmk := mkConst0_spec w1s.arena cidString w1s.curEpoch hpbN.inv'.arenaInv
      rcases hrmk : w1s.arena.mkConst0 cidString w1s.curEpoch with ⟨ar1, strTy⟩
      rw [hrmk] at hmk
      rw [prod_casesOn_mk_fs]
      obtain ⟨hext1, hi1, hStrOk⟩ := hmk
      refine ⟨hpbN.trans ⟨hext1, hpbN.inv'.withArena hext1 hi1, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
                rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, WmEnvKept.refl _⟩, fun hnsS => ?_⟩
      have hStrD : ExprDenotes ar1 strTy (.const stringName []) := by
        have h := hStrOk hnsS
        rw [haN, hw.envSim.pinnedRoles cidString .string rfl] at h; exact h
      exact ⟨.const stringName [], hStrD, (fun _ h => nomatch h), trivial, trivial, fun lim caps _ hcomp hcs =>
        ⟨.const stringName [], .strLit (hcs.strLit (capsCompatible_hasStr hcomp hcStr)), noLetE_levelEquiv_refl trivial⟩⟩
    | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
    | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _
    | forallE _ ht' _ _ _ _ | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _
    | proj _ ht' _ _ _ _ _ _ => rw [ht] at ht'; exact absurd ht' (by decide)
  -- 6. ForallE
  refine ite_elim_fs (P := InferKhmPost envAt isIO w E) (fun hForall => ?_) (fun _ => ?_)
  · have ht : w.arena.exprTag e = etagForallE := (beqU32_eq_true _ _).mp hForall
    cases hE with
    | @forallE _ _ _ Dom Body _ _ ha0 ha1 hDomD hBodyD =>
      exact @inferCoreKhm_forallE envAt fuel ih isIO w e a0 a1 pwF Dom Body hw
        (by dsimp only [a0]; rw [ha0]; exact hDomD)
        (by dsimp only [a1]; rw [ha1]; exact hBodyD) rfl hAct
    | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
    | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _
    | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _
    | strLit _ ht' _ _ _ | proj _ ht' _ _ _ _ _ _ => rw [ht] at ht'; exact absurd ht' (by decide)
  -- 7. Lam
  refine ite_elim_fs (P := InferKhmPost envAt isIO w E) (fun hLam => ?_) (fun _ => ?_)
  · have ht : w.arena.exprTag e = etagLam := (beqU32_eq_true _ _).mp hLam
    cases hE with
    | @lam _ _ _ Dom Body _ _ ha0 ha1 hDomD hBodyD =>
      refine @inferCoreKhm_lam envAt fuel ih _ ?_ isIO w e a0 a1 pwF Dom Body hw
        (by dsimp only [a0]; rw [ha0]; exact hDomD)
        (by dsimp only [a1]; rw [ha1]; exact hBodyD) rfl hAct
      rfl
    | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
    | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
    | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _
    | strLit _ ht' _ _ _ | proj _ ht' _ _ _ _ _ _ => rw [ht] at ht'; exact absurd ht' (by decide)
  -- 8. LetE
  refine ite_elim_fs (P := InferKhmPost envAt isIO w E) (fun hLet => ?_) (fun _ => ?_)
  · have ht : w.arena.exprTag e = etagLetE := (beqU32_eq_true _ _).mp hLet
    cases hE with
    | @letE _ _ _ _ _ Ty Val Body _ _ ha0 ha1 _ hex0 hex1 hTyD hValD hBodyD =>
      refine ite_elim_fs (P := InferKhmPost envAt isIO w _)
        (fun hioT => by
          subst hioT
          have hValD' : ExprDenotes w.arena val Val := by dsimp only [val, a1]; rw [ha1, hex0]; exact hValD
          have hBodyD' : ExprDenotes w.arena body Body := by dsimp only [body, a1]; rw [ha1, hex1]; exact hBodyD
          rw [withWmInst1_eq_fs2]
          have hi1 := wmInst1_sound 1024 w.arena w.wm body val w.curEpoch hw.arenaInv hw.wmWF hBodyD' hValD' (by decide)
          rcases hri1 : wmInst1 1024 w.arena w.wm body val w.curEpoch with ⟨ar1, wm1, bodySub⟩
          rw [hri1] at hi1; dsimp only at hi1
          delta whnfKhm.match_1
          simp (config := { zeta := false, zetaDelta := false, iota := false, proj := false, decide := false }) only [prod_casesOn_mk_fs]
          have hextI := hi1.1; have hiA1 := hi1.2.1; have hwm1 := hi1.2.2.1
          have haS1 := hi1.2.2.2.1; have haSp1 := hi1.2.2.2.2.1; have haC1 := hi1.2.2.2.2.2.1
          have heSp1 := hi1.2.2.2.2.2.2.1; have heC1 := hi1.2.2.2.2.2.2.2.1; have heK1 := hi1.2.2.2.2.2.2.2.2.1
          have hpSt1 := hi1.2.2.2.2.2.2.2.2.2.1; have hpFd1 := hi1.2.2.2.2.2.2.2.2.2.2.1
          have hpMk1 := hi1.2.2.2.2.2.2.2.2.2.2.2.1; have hpSp1 := hi1.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hpC1 := hi1.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hSubOk := hi1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          let wSub := { w with arena := ar1, wm := wm1 }
          have hpbSub : WorkerPostBase envAt w wSub :=
            ⟨hextI, hw.withArenaWm hextI hiA1 hwm1, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
             haSp1, haC1, fun _ _ => by unfold WmArea.argAt; rw [haS1], hpSp1, hpC1,
             fun _ _ => by rw [hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩, ⟨heSp1, heC1, heK1⟩⟩
          refine ite_elim_fs (P := InferKhmPost envAt true w _)
            (fun _ => ⟨hpbSub, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩) (fun hnsSub => ?_)
          have hBodySubD := hSubOk hnsSub
          have hZetaSub : zeta (Body.instantiate1 Val 0) = (zeta Body).instantiate1Lift (zeta Val) 0 :=
            wmInst1_zeta_let_eq hw.arenaInv hBodyD' hValD' (by rw [hri1]; exact hnsSub)
          have hActBodySub : ActiveExpr wSub.fvars (Body.instantiate1 Val 0) :=
            fVarsOrdered_instantiate1 hAct.2.1 0 hAct.2.2
          have hIBod := ih.hInfer true wSub bodySub (Body.instantiate1 Val 0) hpbSub.inv' hBodySubD hActBodySub
          rcases hrIBod : inferKhm fuel true wSub bodySub with ⟨w5, resTy⟩
          rw [hrIBod] at hIBod
          obtain ⟨hpb5, hIBodOk⟩ := hIBod
          refine ⟨hpbSub.trans hpb5, fun hns5 => ?_⟩
          obtain ⟨T, hTD, hSubT, hSelfT, hActT, hInfT⟩ := hIBodOk hns5
          have hSubLet : FVarsSub T (.letE Ty Val Body { nonDep := false }) := fun v hv => by
            rcases occFVarExpr_instantiate1_mp (hSubT v hv) with hB | hV
            · exact Or.inr (Or.inr hB)
            · exact Or.inr (Or.inl hV)
          refine ⟨T, hTD, hSubLet, hSelfT, hActT, fun lim caps hlim hcomp hcs => ?_⟩
          have hrcEq : renCanon w5.fvars (.letE Ty Val Body { nonDep := false }) =
              renCanon w5.fvars (Body.instantiate1 Val 0) := by
            unfold renCanon
            rw [show zeta (.letE Ty Val Body { nonDep := false }) = (zeta Body).instantiate1Lift (zeta Val) 0 from rfl, hZetaSub]
          rw [hrcEq]
          exact hInfT lim caps hlim (hpbSub.tcEq ▸ hcomp) (hpbSub.arenaExt.env_eq_get ▸ hcs)) (fun hioF => ?_)
      subst hioF
      have hTyD' : ExprDenotes w.arena a0 Ty := by dsimp only [a0]; rw [ha0]; exact hTyD
      have hValD' : ExprDenotes w.arena val Val := by dsimp only [val, a1]; rw [ha1, hex0]; exact hValD
      have hBodyD' : ExprDenotes w.arena body Body := by dsimp only [body, a1]; rw [ha1, hex1]; exact hBodyD
      have hITy := ih.hInfer false w a0 Ty hw hTyD' hAct.1
      rcases hrITy : inferKhm fuel false w a0 with ⟨w1, st⟩
      rw [hrITy] at hITy
      dsimp (config := { zeta := false, zetaDelta := false, proj := false, etaStruct := .none }) only [whnfKhm.match_1]
      obtain ⟨hpb1, hITyOk⟩ := hITy
      refine ite_elim_fs (P := InferKhmPost envAt false w _)
        (fun _ => ⟨hpb1, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩) (fun hns1 => ?_)
      obtain ⟨St, hStD, _, _, hActSt, _⟩ := hITyOk hns1
      have hES := ih.hEnsureSort w1 st St hpb1.inv' hStD hActSt
      rcases hrES : ensureSortKhm fuel w1 st with ⟨w2, uLvl⟩
      rw [hrES] at hES
      dsimp (config := { zeta := false, zetaDelta := false, proj := false, etaStruct := .none }) only [inferCoreKhm.match_1]
      obtain ⟨hpb2, _⟩ := hES
      have hpb12 := hpb1.trans hpb2
      refine ite_elim_fs (P := InferKhmPost envAt false w _)
        (fun _ => ⟨hpb12, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩) (fun _ => ?_)
      have hIVal := ih.hInfer false w2 val Val hpb2.inv' (hValD'.mono hpb12.arenaExt) ((hpb12.activeExpr_iff Val).mpr hAct.2.1)
      rcases hrIVal : inferKhm fuel false w2 val with ⟨w3, tv⟩
      rw [hrIVal] at hIVal
      dsimp (config := { zeta := false, zetaDelta := false, proj := false, etaStruct := .none }) only [whnfKhm.match_1]
      obtain ⟨hpb3, hIValOk⟩ := hIVal
      have hpb13 := hpb12.trans hpb3
      refine ite_elim_fs (P := InferKhmPost envAt false w _)
        (fun _ => ⟨hpb13, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩) (fun hns3 => ?_)
      obtain ⟨Tv, hTvD, _, _, hActTv, _⟩ := hIValOk hns3
      have hDE := ih.hDefEq w3 tv a0 Tv Ty hpb3.inv' hTvD (hTyD'.mono hpb13.arenaExt) hActTv
        ((hpb13.activeExpr_iff Ty).mpr hAct.1)
      rcases hrDE : defEqKhm fuel w3 tv a0 with ⟨w4, okVal⟩
      rw [hrDE] at hDE
      dsimp (config := { zeta := false, zetaDelta := false, proj := false, etaStruct := .none }) only [whnfKhm.match_1, whnfResumeLoop.match_6, inferCoreKhm.match_1]
      obtain ⟨hpb4, _⟩ := hDE
      have hpb14 := hpb13.trans hpb4
      refine ite_elim_fs (P := InferKhmPost envAt false w _)
        (fun _ => ⟨hpb14, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩) (fun _ => ?_)
      rw [withWmInst1_eq_fs2]
      have hi1 := wmInst1_sound 1024 w4.arena w4.wm body val w4.curEpoch hpb4.inv'.arenaInv hpb4.inv'.wmWF
        (hBodyD'.mono hpb14.arenaExt) (hValD'.mono hpb14.arenaExt) (by decide)
      rcases hri1 : wmInst1 1024 w4.arena w4.wm body val w4.curEpoch with ⟨ar1, wm1, bodySub⟩
      rw [hri1] at hi1; dsimp only at hi1
      delta whnfKhm.match_1
      simp (config := { zeta := false, zetaDelta := false, iota := false, proj := false, decide := false }) only [prod_casesOn_mk_fs]
      have hextI := hi1.1; have hiA1 := hi1.2.1; have hwm1 := hi1.2.2.1
      have haS1 := hi1.2.2.2.1; have haSp1 := hi1.2.2.2.2.1; have haC1 := hi1.2.2.2.2.2.1
      have heSp1 := hi1.2.2.2.2.2.2.1; have heC1 := hi1.2.2.2.2.2.2.2.1; have heK1 := hi1.2.2.2.2.2.2.2.2.1
      have hpSt1 := hi1.2.2.2.2.2.2.2.2.2.1; have hpFd1 := hi1.2.2.2.2.2.2.2.2.2.2.1
      have hpMk1 := hi1.2.2.2.2.2.2.2.2.2.2.2.1; have hpSp1 := hi1.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hpC1 := hi1.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hSubOk := hi1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      let wSub := { w4 with arena := ar1, wm := wm1 }
      have hpb4Sub : WorkerPostBase envAt w4 wSub :=
        ⟨hextI, hpb4.inv'.withArenaWm hextI hiA1 hwm1, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
         haSp1, haC1, fun _ _ => by unfold WmArea.argAt; rw [haS1], hpSp1, hpC1,
         fun _ _ => by rw [hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩, ⟨heSp1, heC1, heK1⟩⟩
      have hpb1Sub := hpb14.trans hpb4Sub
      refine ite_elim_fs (P := InferKhmPost envAt false w _)
        (fun _ => ⟨hpb1Sub, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩) (fun hnsSub => ?_)
      have hBodySubD := hSubOk hnsSub
      have hZetaSub : zeta (Body.instantiate1 Val 0) = (zeta Body).instantiate1Lift (zeta Val) 0 :=
        wmInst1_zeta_let_eq hpb4.inv'.arenaInv (hBodyD'.mono hpb14.arenaExt) (hValD'.mono hpb14.arenaExt)
          (by rw [hri1]; exact hnsSub)
      have hActBodySub : ActiveExpr wSub.fvars (Body.instantiate1 Val 0) :=
        fVarsOrdered_instantiate1 ((hpb14.activeExpr_iff Val).mpr hAct.2.1) 0 ((hpb14.activeExpr_iff Body).mpr hAct.2.2)
      have hIBod := ih.hInfer false { w4 with arena := ar1, wm := wm1 } bodySub (Body.instantiate1 Val 0) hpb4Sub.inv' hBodySubD hActBodySub
      rcases hrIBod : inferKhm fuel false { w4 with arena := ar1, wm := wm1 } bodySub with ⟨w5, resTy⟩
      rw [hrIBod] at hIBod
      obtain ⟨hpb5, hIBodOk⟩ := hIBod
      refine ⟨hpb1Sub.trans hpb5, fun hns5 => ?_⟩
      obtain ⟨T, hTD, hSubT, hSelfT, hActT, hInfT⟩ := hIBodOk hns5
      have hSubLet : FVarsSub T (.letE Ty Val Body { nonDep := false }) := fun v hv => by
        rcases occFVarExpr_instantiate1_mp (hSubT v hv) with hB | hV
        · exact Or.inr (Or.inr hB)
        · exact Or.inr (Or.inl hV)
      refine ⟨T, hTD, hSubLet, hSelfT, hActT, fun lim caps hlim hcomp hcs => ?_⟩
      have hrcEq : renCanon w5.fvars (.letE Ty Val Body { nonDep := false }) =
          renCanon w5.fvars (Body.instantiate1 Val 0) := by
        unfold renCanon
        rw [show zeta (.letE Ty Val Body { nonDep := false }) = (zeta Body).instantiate1Lift (zeta Val) 0 from rfl, hZetaSub]
      rw [hrcEq]
      exact hInfT lim caps hlim (hpb1Sub.tcEq ▸ hcomp) (hpb1Sub.arenaExt.env_eq_get ▸ hcs)
    | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
    | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
    | natImm _ ht' _ _ | natBig _ ht' _ _ | strLit _ ht' _ _ _
    | proj _ ht' _ _ _ _ _ _ => rw [ht] at ht'; exact absurd ht' (by decide)
  -- 9. App
  refine ite_elim_fs (P := InferKhmPost envAt isIO w E) (fun hApp => ?_) (fun _ => ?_)
  · rw [withUnwindApp_eq_fs2]
    have hu := unwindAppToStackLoop_spec w.arena 1024 w.wm e hw.wmWF hE
    rcases hru : unwindAppToStackLoop w.arena 1024 w.wm e with ⟨wm1, head, okUnw⟩
    rw [hru] at hu
    delta whnfResumeLoop.match_8
    simp (config := { zeta := false, zetaDelta := false, iota := false, proj := false, decide := false }) only [prod_casesOn_mk_fs]
    dsimp only at hu
    have hwm1 := hu.1; have haC1 := hu.2.1; have heE1 := hu.2.2.1; have heS1 := hu.2.2.2.1
    have heC1 := hu.2.2.2.2.1; have hpSt1 := hu.2.2.2.2.2.1; have hpFd1 := hu.2.2.2.2.2.2.1
    have hpMk1 := hu.2.2.2.2.2.2.2.1; have hpSp1 := hu.2.2.2.2.2.2.2.2.1; have hpC1 := hu.2.2.2.2.2.2.2.2.2.1
    have haLe1 := hu.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have haK1 := hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hok1 := hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hwmR1 : (wm1.setArgSp argBase).WellFormed := WmArea.setArgSp_wf hwm1 (by rw [haC1]; exact hw.wmWF.1)
    have hFail1 : InferKhmPost envAt isIO w E ({ w with wm := wm1.setArgSp argBase }, fallbackSentinel32) :=
      ⟨⟨ArenaExt.refl _, hw.withWm hwmR1, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
        rfl, haC1, haK1, hpSp1, hpC1,
        fun _ _ => by dsimp only [WmArea.setArgSp]; rw [hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩,
        ⟨heS1, heC1, fun _ _ => by unfold WmArea.envAt; dsimp only [WmArea.setArgSp]; rw [heE1]⟩⟩,
       fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
    refine ite_elim_fs (P := InferKhmPost envAt isIO w E) (fun _ => hFail1) (fun hokNF => ?_)
    have hokT : okUnw = true := by cases okUnw with | true => rfl | false => exact Bool.noConfusion hokNF
    obtain ⟨hHeadD, hArgsD⟩ := hok1 hokT
    have hEUnw : E = Expr.mkAppN E.getAppFn E.getAppArgs := (mkAppN_getAppFn_getAppArgs E).symm
    have hActUnw : ActiveExpr w.fvars E.getAppFn ∧ ∀ a ∈ E.getAppArgs, ActiveExpr w.fvars a := by
      have h := hAct; rw [hEUnw] at h
      exact (fVarsOrdered_mkAppN_iff_fs _ _).mp h
    have hArgSp1 : wm1.argSp.toNat = argBase.toNat + (wm1.argSp - argBase).toNat := by
      have haLe1' : argBase.toNat ≤ wm1.argSp.toNat := haLe1
      rw [u32_sub_toNat_fs haLe1']; omega
    let wWm1 := { w with wm := wm1 }
    have hIH := ih.hInfer isIO { w with wm := wm1 } head E.getAppFn (hw.withWm hwm1) hHeadD hActUnw.1
    rcases hrIH : inferKhm fuel isIO { w with wm := wm1 } head with ⟨w1, headTy⟩
    rw [hrIH] at hIH
    dsimp (config := { zeta := false, zetaDelta := false, proj := false, etaStruct := .none }) only [whnfKhm.match_1]
    obtain ⟨hpb1, hIHOk⟩ := hIH
    refine ite_elim_fs (P := InferKhmPost envAt isIO w E) (fun _ => ?_) (fun hns1 => ?_)
    · have hwmR2 : (w1.wm.setArgSp argBase).WellFormed :=
        WmArea.setArgSp_wf hpb1.inv'.wmWF (by rw [hpb1.argCapEq, haC1]; exact hw.wmWF.1)
      exact ⟨⟨hpb1.arenaExt, hpb1.inv'.withWm hwmR2, hpb1.fvarSame, hpb1.epEq, hpb1.tlEq, hpb1.tcEq, hpb1.mrLe,
              rfl, hpb1.argCapEq.trans haC1,
              fun idx hidx => (hpb1.argKept idx (Nat.lt_of_lt_of_le hidx haLe1)).trans (haK1 idx hidx),
              hpb1.projSpEq.trans hpSp1, hpb1.projCapEq.trans hpC1,
              fun idx hidx => by
                have ⟨p1, p2, p3⟩ := hpb1.projKept idx (by change idx < wm1.projSp.toNat; rw [hpSp1]; exact hidx)
                dsimp only [WmArea.setArgSp]; rw [p1, p2, p3]; change _ ∧ _ ∧ _
                rw [hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩,
              ⟨hpb1.envKept.1.trans heS1, hpb1.envKept.2.1.trans heC1,
               fun idx hidx => (hpb1.envKept.2.2 idx (by change idx.toNat < wm1.envSp.toNat; rw [heS1]; exact hidx)).trans
                 (by unfold WmArea.envAt; rw [heE1])⟩⟩,
             fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
    · obtain ⟨HeadTy, hHeadTyD, hSubHT, _, hActHT, hInfHead⟩ := hIHOk hns1
      have hArgs1 : ArgStackDenotes w1.arena w1.wm argBase w1.wm.argSp E.getAppArgs := by
        rw [hpb1.argSpEq]
        exact (hArgsD.mono hpb1.arenaExt).agree (by rw [hpb1.argSpEq]; exact Nat.le_refl _) hpb1.argKept
      have hSp := ih.hInferSpine isIO w1 headTy argBase (wm1.argSp - argBase) 0 w1.wm.envSp 0
        HeadTy E.getAppFn E.getAppArgs [] hpb1.inv' hHeadTyD
        ⟨rfl, by simp, fun _ hi => by simp at hi⟩ (by simp)
        hArgs1 (by rw [hpb1.argSpEq]; exact hArgSp1) (Nat.zero_le _)
        ((hpb1.activeExpr_iff _).mpr hActUnw.1) hActHT (fun _ h => nomatch h)
        (fun a ha => (hpb1.activeExpr_iff a).mpr (hActUnw.2 a (by simpa only [show (0 : UInt32).toNat = 0 from rfl, List.drop_zero] using ha)))
        hSubHT (fun _ h => nomatch h)
        (fun lim caps hlim hcomp hcs => by
          rw [instantiateList_nil_fs]
          exact hInfHead lim caps hlim (hpb1.tcEq ▸ hcomp) (hpb1.arenaExt.env_eq_get ▸ hcs))
      rcases hrSp : inferSpineWalkKhm fuel isIO w1 headTy argBase (wm1.argSp - argBase) 0 w1.wm.envSp 0 with ⟨w2, resTy⟩
      rw [hrSp] at hSp
      have hext2 := hSp.1; have hw2 := hSp.2.1; have hfv2 := hSp.2.2.1
      have hep2 := hSp.2.2.2.1; have htl2 := hSp.2.2.2.2.1; have htc2 := hSp.2.2.2.2.2.1
      have hmr2 := hSp.2.2.2.2.2.2.1; have haSp2 := hSp.2.2.2.2.2.2.2.1; have haC2 := hSp.2.2.2.2.2.2.2.2.1
      have haK2 := hSp.2.2.2.2.2.2.2.2.2.1; have hpSp2 := hSp.2.2.2.2.2.2.2.2.2.2.1
      have hpC2 := hSp.2.2.2.2.2.2.2.2.2.2.2.1; have hpK2 := hSp.2.2.2.2.2.2.2.2.2.2.2.2.1
      have heSp2 := hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have heC2 := hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have heK2 := hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hOk2 := hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      refine ⟨⟨hpb1.arenaExt.trans hext2, hw2, hpb1.fvarSame.trans hfv2, hep2.trans hpb1.epEq,
               htl2.trans hpb1.tlEq, htc2.trans hpb1.tcEq, Nat.le_trans hpb1.mrLe hmr2,
               haSp2, haC2.trans (hpb1.argCapEq.trans haC1),
               fun idx hidx => (haK2 idx hidx).trans ((hpb1.argKept idx (Nat.lt_of_lt_of_le hidx haLe1)).trans (haK1 idx hidx)),
               hpSp2.trans (hpb1.projSpEq.trans hpSp1), hpC2.trans (hpb1.projCapEq.trans hpC1),
               fun idx hidx => by
                 have ⟨r1, r2, r3⟩ := hpK2 idx (by rw [hpb1.projSpEq, hpSp1]; exact hidx)
                 have ⟨p1, p2, p3⟩ := hpb1.projKept idx (by rw [hpSp1]; exact hidx)
                 exact ⟨r1.trans (p1.trans (by rw [hpSt1])), r2.trans (p2.trans (by rw [hpFd1])), r3.trans (p3.trans (by rw [hpMk1]))⟩,
               ⟨heSp2.trans (hpb1.envKept.1.trans heS1), heC2.trans (hpb1.envKept.2.1.trans heC1),
                fun idx hidx => (heK2 idx (by rw [hpb1.envKept.1, heS1]; exact hidx)).trans
                  ((hpb1.envKept.2.2 idx (by rw [heS1]; exact hidx)).trans (by unfold WmArea.envAt; rw [heE1]))⟩⟩,
              fun hns2 => ?_⟩
      obtain ⟨T, hTD, hSubT, hSelfT, hActT, hInfT⟩ := hOk2 hns2
      rw [show (0 : UInt32).toNat = 0 from rfl, List.drop_zero, ← hEUnw] at hSubT hInfT
      exact ⟨T, hTD, hSubT, hSelfT, hActT, fun lim caps hlim hcomp hcs =>
        hInfT lim caps hlim (hpb1.tcEq ▸ hcomp) (hpb1.arenaExt.env_eq_get ▸ hcs)⟩
  -- 10. Proj
  refine ite_elim_fs (P := InferKhmPost envAt isIO w E) (fun hProj => ?_)
    (fun _ => ⟨WorkerPostBase.refl hw, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩)
  · have ht : w.arena.exprTag e = etagProj := (beqU32_eq_true _ _).mp hProj
    cases hE with
    | @proj _ scid _ fidx _ Sub _ _ ha0 ha1 _ hex0 hex1 hSubD =>
      refine ite_elim_fs (P := InferKhmPost envAt isIO w _)
        (fun _ => ⟨WorkerPostBase.refl hw, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩) (fun hvisNF => ?_)
      have hvis : cs.isVisibleAt structCid w.taskLimit = true := by cases h : cs.isVisibleAt structCid w.taskLimit <;> simp [h] at hvisNF ⊢
      refine ite_elim_fs (P := InferKhmPost envAt isIO w _)
        (fun _ => ⟨WorkerPostBase.refl hw, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩) (fun htblChk => ?_)
      have ⟨htblNe0F, htblLtF⟩ := Bool.or_eq_false_iff.mp htblChk
      have htblNe0 : tblIdx ≠ (0 : UInt32) := fun h => by
        have h' : beqU32 tblIdx 0 = false := htblNe0F
        rw [(beqU32_eq_true _ _).mpr h] at h'; exact Bool.noConfusion h'
      have htblLt : tblIdx.toNat < w.arena.env.projTbls.structCid.size := by
        cases h : tblIdx.toNat.blt w.arena.env.projTbls.structCid.size with
        | true => exact (nat_blt_eq_true _ _).mp h
        | false => rw [h] at htblLtF; exact Bool.noConfusion htblLtF
      refine ite_elim_fs (P := InferKhmPost envAt isIO w _)
        (fun _ => ⟨WorkerPostBase.refl hw, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩) (fun hfLtF => ?_)
      have hfLt : val.toNat < numFields.toNat := by
        cases h : u32Lt val numFields with
        | true => exact (u32Lt_eq_true _ _).mp h
        | false => rw [h] at hfLtF; exact Bool.noConfusion hfLtF
      obtain ⟨hpb0, ha0N, _, hfv0N, hLimRec0⟩ := noteReadLim_workerInv hw (declLimit_succ_le_of_visible hvis).2
      have hSubD0 : ExprDenotes w0p.arena body Sub := by rw [ha0N]; dsimp only [body, a1]; rw [ha1, hex1]; exact hSubD
      have hIS := ih.hInfer isIO w0p body Sub hpb0.inv' hSubD0 (hfv0N ▸ hAct)
      rcases hrIS : inferKhm fuel isIO w0p body with ⟨w1, tSub⟩
      rw [hrIS] at hIS
      dsimp (config := { zeta := false, zetaDelta := false, proj := false, etaStruct := .none }) only [whnfKhm.match_1]
      obtain ⟨hpb1, hISOk⟩ := hIS
      refine ite_elim_fs (P := InferKhmPost envAt isIO w _)
        (fun _ => ⟨hpb0.trans hpb1, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩) (fun hns1 => ?_)
      obtain ⟨TSub, hTSubD, hSubTSub, _, hActTSub, hInfSub⟩ := hISOk hns1
      have hWT := ih.hWhnf true w1 tSub TSub hpb1.inv' hTSubD hActTSub
      rcases hrWT : whnfKhm fuel true w1 tSub with ⟨w2, te⟩
      rw [hrWT] at hWT
      dsimp (config := { zeta := false, zetaDelta := false, proj := false, etaStruct := .none }) only [whnfKhm.match_1]
      obtain ⟨hpb2, hWTOk⟩ := hWT
      have hpb02 := (hpb0.trans hpb1).trans hpb2
      refine ite_elim_fs (P := InferKhmPost envAt isIO w _)
        (fun _ => ⟨hpb02, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩) (fun hns2 => ?_)
      obtain ⟨Te, hTeD, hSubTe, _, hActTe, hRedTe⟩ := hWTOk hns2
      have hFin := inferProjFinish_sound (ti := ti) (fUnw := 1024) (fLvl := 64) (fBody := 512) (fInst := 1024)
        hpb2.inv' (hSubD0.mono (hpb1.arenaExt.trans hpb2.arenaExt)) hTeD
        ((hpb02.activeExpr_iff Sub).mpr hAct) hActTe
        (by rw [hpb02.arenaExt.env_eq_get, hpb02.tlEq]; exact hvis)
        (by rw [hpb02.arenaExt.env_eq_get]; exact Nat.le_trans hLimRec0 (Nat.le_trans hpb1.mrLe hpb2.mrLe))
        (by rw [hpb02.arenaExt.env_eq_get])
        (by rw [hpb02.arenaExt.env_eq_get]; exact htblNe0)
        (by rw [hpb02.arenaExt.env_eq_get]; exact htblLt)
        (by rw [hpb02.arenaExt.env_eq_get]; exact hfLt)
        (by decide)
      rcases hrFin : inferProjFinish w2 structCid val body te ti 1024 64 512 1024 with ⟨w3, resTy⟩
      rw [hrFin] at hFin
      obtain ⟨hpb3, hFinOk⟩ := hFin
      refine ⟨hpb02.trans hpb3, fun hns3 => ?_⟩
      obtain ⟨ResTy, hResD, hSubRes, hSelfRes, hActRes, hProjSpec⟩ := hFinOk hns3
      have hSubRes' : FVarsSub ResTy Sub := fun v hv => by
        rcases hSubRes v hv with h1 | h2
        · exact hSubTSub v (hSubTe v h1)
        · exact h2
      refine ⟨ResTy, hResD, hSubRes', hSelfRes, hActRes, fun lim caps hlim hcomp hcs => ?_⟩
      obtain ⟨us, entry, hFnEq, hFindP, hArgsLen, hUsLen, hFire, hTypeLE⟩ := hProjSpec lim hlim
      have hlim2 : w2.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb3.mrLe hlim
      have hlim1 : w1.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb2.mrLe hlim2
      obtain ⟨Ts0, hInfTs0, hTs0LE⟩ := hInfSub lim caps hlim1 (hpb0.tcEq ▸ hcomp) (ha0N ▸ hcs)
      obtain ⟨Te0, hRedTe0, hTe0LE⟩ := hRedTe lim caps hlim2 ((hpb0.trans hpb1).tcEq ▸ hcomp) ((hpb0.arenaExt.trans hpb1.arenaExt).env_eq_get ▸ hcs)
      rw [hpb2.renCanon_eq hpb1.inv' hActTSub] at hRedTe0
      obtain ⟨Te1, hTe1LE2, hRedTe1⟩ := khmRed_levelEquiv (hw.envSim.storeNoLetE lim) hRedTe0 hTs0LE.symm
      have hTe1LE : LevelEquivExpr Te1 (renCanon w3.fvars Te) := by
        rw [hpb3.renCanon_eq hpb2.inv' hActTe]; exact hTe1LE2.symm.trans hTe0LE
      have hFn1 : ∃ us1, Te1.getAppFn = .const (w2.arena.env.keyOfCid structCid) us1 ∧ LevelEquivList us1 us := by
        have hgf := LevelEquivExpr.getAppFn hTe1LE
        rw [hFnEq] at hgf
        generalize hfeq : Te1.getAppFn = fn1 at hgf
        cases hgf with
        | const hEqL => exact ⟨_, rfl, hEqL⟩
      obtain ⟨us1, hFnEq1, hUs1LE⟩ := hFn1
      have hArgs1LE := LevelEquivExpr.getAppArgs hTe1LE
      have hArgs1Len : Te1.getAppArgs.length = entry.numParams := by
        rw [← hArgsLen]; exact levelEquivExprList_length hArgs1LE
      have hUs1Len : us1.length = entry.levelParams.length := by
        rw [← hUsLen]; exact levelEquivList_length hUs1LE
      have hFire1 : FireSem entry us1 := fireSem_levelEquiv (levelEquivList_symm hUs1LE) hFire
      have hTypeLE1 : LevelEquivExpr (entry.typeAt us1 Te1.getAppArgs (renCanon w3.fvars Sub)) (renCanon w3.fvars ResTy) :=
        (projTypeAt_levelEquiv entry ((hw.envSim.storeNoLetE lim).proj hFindP) hUs1LE hArgs1LE (noLetE_levelEquiv_refl (renCanon_noLetE _ _))).trans hTypeLE
      have hscEq : w2.arena.env.keyOfCid structCid = w.arena.env.keyOfCid scid := by
        rw [hpb02.arenaExt.env_eq_get]; dsimp only [structCid, a0]; rw [ha0]
      have hfiEq : val.toNat = fidx.toNat := by dsimp only [val, a1]; rw [ha1, hex0]
      rw [hscEq] at hFnEq1 hFindP
      rw [hfiEq] at hFindP
      have hInfTs3 : KhmInfer (envAt lim) (if isIO then .io else .full) w3.fvars.activeDepth.toNat (renCanon w3.fvars Sub) Ts0 := by
        rw [(hpb2.trans hpb3).activeDepth_eq, (hpb2.trans hpb3).renCanon_eq hpb1.inv' ((hpb1.activeExpr_iff Sub).mpr (hfv0N ▸ hAct))]
        exact hInfTs0
      have hRedTe3 : KhmRed (envAt lim) w3.fvars.activeDepth.toNat Ts0 Te1 := by
        rw [hpb3.activeDepth_eq]; exact hRedTe1
      exact ⟨entry.typeAt us1 Te1.getAppArgs (renCanon w3.fvars Sub),
             .proj hInfTs3 hRedTe3 hFnEq1 hFindP hArgs1Len hUs1Len hFire1, hTypeLE1⟩
    | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
    | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
    | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _
    | strLit _ ht' _ _ _ => rw [ht] at ht'; exact absurd ht' (by decide)

/-- **Master 17-Way Mutual Soundness Theorem for `ConIx-KHM` (`FastMutualIH`):**
Every fast-path recursion fuel `fuel` satisfies all 17 soundness postconditions simultaneously. -/
private theorem fastMutual_sound (envAt : UInt32 → Env .anon) :
    ∀ fuel : Nat, FastMutualIH envAt fuel
  | 0 => fastMutual_zero envAt
  | fuel + 1 =>
    let ih := fastMutual_sound envAt fuel
    { hWhnf        := whnfKhm_step ih
      hWhnfRes     := whnfResumeLoop_step ih
      hSlices      := checkArgSlicesDefEq_step ih
      hDefEq       := defEqKhm_step ih
      hDefEqCore   := defEqCoreKhm_step ih
      hDefEqStuck  := defEqStuckKhm_step ih
      hFunEta      := tryFunEtaKhm_step ih
      hInfer       := inferKhm_step ih
      hInferCore   := inferCoreKhm_step ih
      hInferSpine  := inferSpineWalkKhm_step ih
      hEnsureSort  := ensureSortKhm_step ih
      hProofOrUnit := tryProofIrrelOrUnitKhm_step ih
      hIsProofSlow := isProofSlowKhm_step ih
      hSameConst   := trySameConstSpineKhm_step ih
      hMaskedLoop  := defEqConstSpineMaskedLoop_step ih
      hLazyDelta   := defEqLazyDeltaKhm_step ih
      hCerts       := checkTelescopeCertsKhm_step ih }

/-! ## 6. Public Fast-Path Soundness Exports (`whnfKhm_sound`, `inferKhm_sound`,
`ensureSortKhm_sound`, `defEqKhm_sound`, `checkTypeFast_accept_sound`, `conIxFast_accept_sound`) -/

private theorem renFVarExpr_of_fVarsOrdered_false (σ : Nat → Nat) {e : Expr .anon}
    (h : FVarsOrdered (fun _ => False) e) : renFVarExpr σ e = e := by
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => rfl
  | fvar _ _ => exact False.elim h.1
  | app _ _ ih1 ih2 =>
    simp only [renFVarExpr, ih1 h.1, ih2 h.2]
  | lam _ _ _ ih1 ih2 =>
    simp only [renFVarExpr, ih1 h.1, ih2 h.2]
  | forallE _ _ _ ih1 ih2 =>
    simp only [renFVarExpr, ih1 h.1, ih2 h.2]
  | letE _ _ _ _ ih1 ih2 ih3 =>
    simp only [renFVarExpr, ih1 h.1, ih2 h.2.1, ih3 h.2.2]
  | proj _ _ _ ih =>
    simp only [renFVarExpr, ih h]

private theorem renCanon_of_not_hasFvar (t : ScopedFVarTable) {e : Expr .anon}
    (h : e.hasFvar = false) : renCanon t e = zeta e :=
  renFVarExpr_of_fVarsOrdered_false (canonDepth t)
    (fVarsOrdered_zeta (fVarsOrdered_of_not_hasFvar _ h))

private theorem wscoped0_of_not_hasFvar {e : Expr .anon} (h : e.hasFvar = false) :
    Expr.WScoped 0 e := by
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => simp only [Expr.WScoped]
  | fvar _ _ => simp [Expr.hasFvar] at h
  | app _ _ ih1 ih2 | lam _ _ _ ih1 ih2 | forallE _ _ _ ih1 ih2 =>
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [Expr.WScoped]
    exact ⟨ih1 h.1, ih2 h.2⟩
  | letE _ _ _ _ ih1 ih2 ih3 =>
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [Expr.WScoped]
    exact ⟨ih1 h.1.1, ih2 h.1.2, ih3 h.2⟩
  | proj _ _ _ ih =>
    simp only [Expr.WScoped]
    exact ih h

/-- Public soundness of `whnfKhm`: preserves `WorkerInv`, active depth, and `maxReadLim ≤ taskLimit`,
and on non-sentinel output yields `KhmRedLE_C` (hence `Ix.Kernel.Rules.Red` up to level equivalence). -/
theorem whnfKhm_sound {envAt : UInt32 → Env .anon} {fuel : Nat} {doDelta : Bool}
    {w : ConIxWorker} {e : ExprId} {E : Expr .anon}
    (hw : WorkerInv envAt w) (hE : ExprDenotes w.arena e E) (hAct : ActiveExpr w.fvars E) :
    let (w', r) := whnfKhm fuel doDelta w e
    WorkerInv envAt w' ∧
    w'.fvars.activeDepth = w.fvars.activeDepth ∧
    w'.maxReadLim.toNat ≤ w.taskLimit.toNat ∧
    (isSentinel32 r = false →
      ∃ Out, ExprDenotes w'.arena r Out ∧ ActiveExpr w'.fvars Out ∧
        ∀ (lim caps : UInt32),
          w'.maxReadLim.toNat ≤ lim.toNat →
          capsCompatible w.taskCaps caps = true →
          CapsSound w.arena.env envAt lim caps →
          KhmRedLE_C (envAt lim) w'.fvars.activeDepth.toNat
            (renCanon w'.fvars E) (renCanon w'.fvars Out)) := by
  have h := (fastMutual_sound envAt fuel).hWhnf doDelta w e E hw hE hAct
  rcases hr : whnfKhm fuel doDelta w e with ⟨w', r⟩
  rw [hr] at h
  obtain ⟨hpb, hOk⟩ := h
  refine ⟨hpb.inv', hpb.activeDepth_eq, hpb.tlEq ▸ hpb.inv'.readLimLe, fun hns => ?_⟩
  obtain ⟨Out, hOutD, _, _, hActOut, hRed⟩ := hOk hns
  exact ⟨Out, hOutD, hActOut, hRed⟩

/-- Public soundness of `inferKhm`: preserves `WorkerInv`, active depth, and `maxReadLim ≤ taskLimit`,
and on non-sentinel output yields `KhmInferLE_C` (hence `Ix.Kernel.Rules.Infer` up to level equivalence). -/
theorem inferKhm_sound {envAt : UInt32 → Env .anon} {fuel : Nat} {isIO : Bool}
    {w : ConIxWorker} {e : ExprId} {E : Expr .anon}
    (hw : WorkerInv envAt w) (hE : ExprDenotes w.arena e E) (hAct : ActiveExpr w.fvars E) :
    let (w', t) := inferKhm fuel isIO w e
    WorkerInv envAt w' ∧
    w'.fvars.activeDepth = w.fvars.activeDepth ∧
    w'.maxReadLim.toNat ≤ w.taskLimit.toNat ∧
    (isSentinel32 t = false →
      ∃ T, ExprDenotes w'.arena t T ∧ ActiveExpr w'.fvars T ∧
        ∀ (lim caps : UInt32),
          w'.maxReadLim.toNat ≤ lim.toNat →
          capsCompatible w.taskCaps caps = true →
          CapsSound w.arena.env envAt lim caps →
          KhmInferLE_C (envAt lim) (if isIO then .io else .full) w'.fvars.activeDepth.toNat
            (renCanon w'.fvars E) (renCanon w'.fvars T)) := by
  have h := (fastMutual_sound envAt fuel).hInfer isIO w e E hw hE hAct
  rcases hr : inferKhm fuel isIO w e with ⟨w', t⟩
  rw [hr] at h
  obtain ⟨hpb, hOk⟩ := h
  refine ⟨hpb.inv', hpb.activeDepth_eq, hpb.tlEq ▸ hpb.inv'.readLimLe, fun hns => ?_⟩
  obtain ⟨T, hTD, _, _, hActT, hInf⟩ := hOk hns
  exact ⟨T, hTD, hActT, hInf⟩

/-- Public soundness of `ensureSortKhm`: preserves `WorkerInv`, active depth, and
`maxReadLim ≤ taskLimit`, and on non-sentinel output yields `KhmRedLE_C ... (.sort U)`. -/
theorem ensureSortKhm_sound {envAt : UInt32 → Env .anon} {fuel : Nat}
    {w : ConIxWorker} {ty : ExprId} {Ty : Expr .anon}
    (hw : WorkerInv envAt w) (hTy : ExprDenotes w.arena ty Ty) (hAct : ActiveExpr w.fvars Ty) :
    let (w', uLvl) := ensureSortKhm fuel w ty
    WorkerInv envAt w' ∧
    w'.fvars.activeDepth = w.fvars.activeDepth ∧
    w'.maxReadLim.toNat ≤ w.taskLimit.toNat ∧
    (isSentinel32 uLvl = false →
      ∃ U, LvlDenotes w'.arena uLvl U ∧
        ∀ (lim caps : UInt32),
          w'.maxReadLim.toNat ≤ lim.toNat →
          capsCompatible w.taskCaps caps = true →
          CapsSound w.arena.env envAt lim caps →
          KhmRedLE_C (envAt lim) w'.fvars.activeDepth.toNat
            (renCanon w'.fvars Ty) (.sort U)) := by
  have h := (fastMutual_sound envAt fuel).hEnsureSort w ty Ty hw hTy hAct
  rcases hr : ensureSortKhm fuel w ty with ⟨w', uLvl⟩
  rw [hr] at h
  obtain ⟨hpb, hOk⟩ := h
  exact ⟨hpb.inv', hpb.activeDepth_eq, hpb.tlEq ▸ hpb.inv'.readLimLe, hOk⟩

/-- Public soundness of `defEqKhm`: preserves `WorkerInv`, active depth, and
`maxReadLim ≤ taskLimit`, and on `ACCEPT` (`1`) yields `KhmDefEq` (hence `Ix.Kernel.Rules.DefEq`). -/
theorem defEqKhm_sound {envAt : UInt32 → Env .anon} {fuel : Nat}
    {w : ConIxWorker} {a b : ExprId} {A B : Expr .anon}
    (hw : WorkerInv envAt w) (hA : ExprDenotes w.arena a A) (hB : ExprDenotes w.arena b B)
    (hActA : ActiveExpr w.fvars A) (hActB : ActiveExpr w.fvars B) :
    let (w', ok) := defEqKhm fuel w a b
    WorkerInv envAt w' ∧
    w'.fvars.activeDepth = w.fvars.activeDepth ∧
    w'.maxReadLim.toNat ≤ w.taskLimit.toNat ∧
    (FastAcceptOutcome ok →
      ∀ (lim caps : UInt32),
        w'.maxReadLim.toNat ≤ lim.toNat →
        capsCompatible w.taskCaps caps = true →
        CapsSound w.arena.env envAt lim caps →
        KhmDefEq (envAt lim) w'.fvars.activeDepth.toNat
          (renCanon w'.fvars A) (renCanon w'.fvars B)) := by
  have h := (fastMutual_sound envAt fuel).hDefEq w a b A B hw hA hB hActA hActB
  rcases hr : defEqKhm fuel w a b with ⟨w', ok⟩
  rw [hr] at h
  obtain ⟨hpb, hOk⟩ := h
  exact ⟨hpb.inv', hpb.activeDepth_eq, hpb.tlEq ▸ hpb.inv'.readLimLe, hOk⟩

/-- **Accept-Only Soundness of `checkTypeFast`:**
Whenever `checkTypeFast w declLimit capsSnap tyId fuel` returns `1` (`acceptVerdict32`)
on a well-formed `ConIxWorker`, the decoded type `Ty` is closed and `fvar`-free,
satisfies `Ix.Kernel.Rules.Annot 0 Ty (zeta Ty)`, and there exist `stype` and `u` such that
`Ix.Kernel.Rules.Infer (envAt declLimit) .full 0 (zeta Ty) stype` and
`Ix.Kernel.Rules.Red (envAt declLimit) 0 stype (.sort u)`! -/
theorem checkTypeFast_accept_sound {envAt : UInt32 → Env .anon}
    {w : ConIxWorker} {declLimit capsSnap : UInt32} {tyId : ExprId} {fuel : Nat}
    {Ty : Expr .anon}
    (hw : WorkerInv envAt w)
    (hcs : CapsSound w.arena.env envAt declLimit capsSnap)
    (hTy : ExprDenotes w.arena tyId Ty)
    (hLive : isScratchHandle tyId = false ∨ (w.arena.needsReset = false ∧ w.fvars.needsReset = false))
    (hAcc : FastAcceptOutcome (checkTypeFast w declLimit capsSnap tyId fuel).2) :
    WorkerInv envAt (checkTypeFast w declLimit capsSnap tyId fuel).1 ∧
    Ty.looseBVarsBounded 0 = true ∧
    Ty.hasFvar = false ∧
    Annot 0 Ty (zeta Ty) ∧
    ∃ (stype : Expr .anon) (u : Level),
      Infer (envAt declLimit) .full 0 (zeta Ty) stype ∧
      Red (envAt declLimit) 0 stype (.sort u) := by
  have hbt := beginTask_workerInv hw hcs
  obtain ⟨hw0, henv0, had0, htl0, htc0, _, hden0⟩ := hbt
  have hTy0 : ExprDenotes (w.beginTask declLimit capsSnap).arena tyId Ty := hden0 tyId Ty hLive hTy
  unfold checkTypeFast at hAcc ⊢
  dsimp only at hAcc ⊢
  generalize hw0Eq : w.beginTask declLimit capsSnap = w0 at hw0 henv0 had0 htl0 htc0 hTy0 hAcc ⊢
  cases hguard : (!isValidHandle32 tyId || !w0.arena.isClosedExact tyId || w0.arena.exprHasFVar tyId) with
  | true =>
    simp only [hguard, ↓reduceIte] at hAcc
    exact absurd hAcc acceptVerdict_ne_fallback_fs
  | false =>
    simp only [hguard, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
    have ⟨hguard1, hfvF⟩ := Bool.or_eq_false_iff.mp hguard
    have ⟨_, hclNeg⟩ := Bool.or_eq_false_iff.mp hguard1
    have hcl : w0.arena.isClosedExact tyId = true := by
      cases h : w0.arena.isClosedExact tyId <;> simp [h] at hclNeg ⊢
    have hTyBnd : Ty.looseBVarsBounded 0 = true :=
      isClosedExact_looseBVarsBounded hw0.arenaInv hTy0 hcl
    have hTyNoFV : Ty.hasFvar = false := (hw0.arenaInv.metaOk hTy0).noFVar hfvF
    have hAnnTy : Annot 0 Ty (zeta Ty) := annot_zeta_closed (wscoped0_of_not_hasFvar hTyNoFV) hTyBnd
    have hActTy : ActiveExpr w0.fvars Ty := fVarsOrdered_of_not_hasFvar _ hTyNoFV
    have hInf := (fastMutual_sound envAt fuel).hInfer false w0 tyId Ty hw0 hTy0 hActTy
    rcases hrI : inferKhm fuel false w0 tyId with ⟨w1, st⟩
    rw [hrI] at hInf hAcc
    dsimp only at hAcc ⊢
    obtain ⟨hpb1, hInfOk⟩ := hInf
    cases hns1 : isSentinel32 st with
    | true =>
      simp only [hns1, ↓reduceIte] at hAcc
      exact absurd hAcc acceptVerdict_ne_fallback_fs
    | false =>
      simp only [hns1, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
      obtain ⟨St, hStD, _, _, hActSt, hInfSt⟩ := hInfOk hns1
      have hES := (fastMutual_sound envAt fuel).hEnsureSort w1 st St hpb1.inv' hStD hActSt
      rcases hrES : ensureSortKhm fuel w1 st with ⟨w2, uLvl⟩
      rw [hrES] at hES hAcc
      dsimp only at hAcc ⊢
      obtain ⟨hpb2, hESOk⟩ := hES
      cases hns2 : isSentinel32 uLvl with
      | true =>
        simp only [hns2, ↓reduceIte] at hAcc
        exact absurd hAcc acceptVerdict_ne_fallback_fs
      | false =>
        simp only [hns2, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
        obtain ⟨U, _, hRedU⟩ := hESOk hns2
        have hlim2 : w2.maxReadLim.toNat ≤ declLimit.toNat := by
          have h := hpb2.inv'.readLimLe
          rw [hpb2.tlEq, hpb1.tlEq, htl0] at h; exact h
        have hlim1 : w1.maxReadLim.toNat ≤ declLimit.toNat := Nat.le_trans hpb2.mrLe hlim2
        have hcomp0 : capsCompatible w0.taskCaps capsSnap = true := by
          rw [htc0]; exact capsCompatible_refl capsSnap
        have hcs0 : CapsSound w0.arena.env envAt declLimit capsSnap := by
          rw [henv0]; exact hcs
        obtain ⟨St0, hInfSt0, hSt0LE⟩ := hInfSt declLimit capsSnap hlim1 hcomp0 hcs0
        have hd1 : w1.fvars.activeDepth.toNat = 0 := by rw [hpb1.activeDepth_eq, had0]; rfl
        have hd2 : w2.fvars.activeDepth.toNat = 0 := by rw [hpb2.activeDepth_eq, hd1]
        rw [hd1, renCanon_of_not_hasFvar _ hTyNoFV] at hInfSt0
        have hRedU' := hRedU declLimit capsSnap hlim2
          (hpb1.tcEq ▸ hcomp0) (hpb1.arenaExt.env_eq_get ▸ hcs0)
        obtain ⟨U0, hRedU0, _⟩ := khmRedLE_C_sort_inv hRedU'
        rw [hd2, hpb2.renCanon_eq hpb1.inv' hActSt] at hRedU0
        obtain ⟨S1, hS1LE, hRedS1⟩ := khmRed_levelEquiv (hw.envSim.storeNoLetE declLimit) hRedU0 hSt0LE.symm
        cases hS1LE with
        | @sort _ U1 _ =>
          exact ⟨hpb2.inv', hTyBnd, hTyNoFV, hAnnTy, St0, U1, hInfSt0.toRules, hRedS1.toRules⟩

/-- **Master Accept-Only Soundness Theorem for `ConIx-KHM` (`conIxFast_accept_sound`):**
Whenever `checkValTaskFast w declLimit capsSnap isThm tyId valId fuel` returns `1`
(`acceptVerdict32`) on a well-formed `ConIxWorker`, BOTH `Ty` and `Val` are closed, `fvar`-free,
annotated to `zeta Ty` / `zeta Val`, `zeta Ty` infers a type reducing to `Sort u`
(with `∀ φ, Level.eval φ u = 0` whenever `isThm = true`!), and `zeta Val` infers a type
`vtype` satisfying `Ix.Kernel.Rules.DefEq (envAt declLimit) 0 vtype (zeta Ty)`! -/
theorem conIxFast_accept_sound {envAt : UInt32 → Env .anon}
    {w : ConIxWorker} {declLimit capsSnap : UInt32} {isThm : Bool}
    {tyId valId : ExprId} {fuel : Nat}
    {Ty Val : Expr .anon}
    (hw : WorkerInv envAt w)
    (hcs : CapsSound w.arena.env envAt declLimit capsSnap)
    (hTy : ExprDenotes w.arena tyId Ty)
    (hVal : ExprDenotes w.arena valId Val)
    (hLiveTy : isScratchHandle tyId = false ∨ (w.arena.needsReset = false ∧ w.fvars.needsReset = false))
    (hLiveVal : isScratchHandle valId = false ∨ (w.arena.needsReset = false ∧ w.fvars.needsReset = false))
    (hAcc : FastAcceptOutcome (checkValTaskFast w declLimit capsSnap isThm tyId valId fuel).2) :
    WorkerInv envAt (checkValTaskFast w declLimit capsSnap isThm tyId valId fuel).1 ∧
    Ty.looseBVarsBounded 0 = true ∧
    Ty.hasFvar = false ∧
    Val.looseBVarsBounded 0 = true ∧
    Val.hasFvar = false ∧
    Annot 0 Ty (zeta Ty) ∧
    Annot 0 Val (zeta Val) ∧
    (∃ (stype : Expr .anon) (u : Level),
      Infer (envAt declLimit) .full 0 (zeta Ty) stype ∧
      Red (envAt declLimit) 0 stype (.sort u) ∧
      (isThm = true → ∀ φ : LevelParam → Nat, Level.eval φ u = 0)) ∧
    (∃ (vtype : Expr .anon),
      Infer (envAt declLimit) .full 0 (zeta Val) vtype ∧
      DefEq (envAt declLimit) 0 vtype (zeta Ty)) := by
  have hbt := beginTask_workerInv hw hcs
  obtain ⟨hw0, henv0, had0, htl0, htc0, _, hden0⟩ := hbt
  have hTy0 : ExprDenotes (w.beginTask declLimit capsSnap).arena tyId Ty := hden0 tyId Ty hLiveTy hTy
  have hVal0 : ExprDenotes (w.beginTask declLimit capsSnap).arena valId Val := hden0 valId Val hLiveVal hVal
  unfold checkValTaskFast at hAcc ⊢
  dsimp only at hAcc ⊢
  generalize hw0Eq : w.beginTask declLimit capsSnap = w0 at hw0 henv0 had0 htl0 htc0 hTy0 hVal0 hAcc ⊢
  cases hguard : (!isValidHandle32 tyId || !isValidHandle32 valId ||
      !w0.arena.isClosedExact tyId || w0.arena.exprHasFVar tyId ||
      !w0.arena.isClosedExact valId || w0.arena.exprHasFVar valId) with
  | true =>
    simp only [hguard, ↓reduceIte] at hAcc
    exact absurd hAcc acceptVerdict_ne_fallback_fs
  | false =>
    simp only [hguard, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
    have ⟨hg5, hfvValF⟩ := Bool.or_eq_false_iff.mp hguard
    have ⟨hg4, hclValNeg⟩ := Bool.or_eq_false_iff.mp hg5
    have ⟨hg3, hfvTyF⟩ := Bool.or_eq_false_iff.mp hg4
    have ⟨_, hclTyNeg⟩ := Bool.or_eq_false_iff.mp hg3
    have hclTy : w0.arena.isClosedExact tyId = true := by
      cases h : w0.arena.isClosedExact tyId <;> simp [h] at hclTyNeg ⊢
    have hclVal : w0.arena.isClosedExact valId = true := by
      cases h : w0.arena.isClosedExact valId <;> simp [h] at hclValNeg ⊢
    have hTyBnd : Ty.looseBVarsBounded 0 = true :=
      isClosedExact_looseBVarsBounded hw0.arenaInv hTy0 hclTy
    have hValBnd : Val.looseBVarsBounded 0 = true :=
      isClosedExact_looseBVarsBounded hw0.arenaInv hVal0 hclVal
    have hTyNoFV : Ty.hasFvar = false := (hw0.arenaInv.metaOk hTy0).noFVar hfvTyF
    have hValNoFV : Val.hasFvar = false := (hw0.arenaInv.metaOk hVal0).noFVar hfvValF
    have hAnnTy : Annot 0 Ty (zeta Ty) := annot_zeta_closed (wscoped0_of_not_hasFvar hTyNoFV) hTyBnd
    have hAnnVal : Annot 0 Val (zeta Val) := annot_zeta_closed (wscoped0_of_not_hasFvar hValNoFV) hValBnd
    have hActTy0 : ActiveExpr w0.fvars Ty := fVarsOrdered_of_not_hasFvar _ hTyNoFV
    have hInfTy := (fastMutual_sound envAt fuel).hInfer false w0 tyId Ty hw0 hTy0 hActTy0
    rcases hrITy : inferKhm fuel false w0 tyId with ⟨w1, st⟩
    rw [hrITy] at hInfTy hAcc
    dsimp only at hAcc ⊢
    obtain ⟨hpb1, hInfTyOk⟩ := hInfTy
    cases hns1 : isSentinel32 st with
    | true =>
      simp only [hns1, ↓reduceIte] at hAcc
      exact absurd hAcc acceptVerdict_ne_fallback_fs
    | false =>
      simp only [hns1, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
      obtain ⟨St, hStD, _, _, hActSt, hInfSt⟩ := hInfTyOk hns1
      have hES := (fastMutual_sound envAt fuel).hEnsureSort w1 st St hpb1.inv' hStD hActSt
      rcases hrES : ensureSortKhm fuel w1 st with ⟨w2, uLvl⟩
      rw [hrES] at hES hAcc
      dsimp only at hAcc ⊢
      obtain ⟨hpb2, hESOk⟩ := hES
      cases hns2 : isSentinel32 uLvl with
      | true =>
        simp only [hns2, ↓reduceIte] at hAcc
        exact absurd hAcc acceptVerdict_ne_fallback_fs
      | false =>
        simp only [hns2, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
        obtain ⟨U, hUD, hRedU⟩ := hESOk hns2
        cases hthm : (isThm && !w2.arena.lvlIsAlwaysZero uLvl) with
        | true =>
          simp only [hthm, ↓reduceIte] at hAcc
          exact absurd hAcc acceptVerdict_ne_fallback_fs
        | false =>
          simp only [hthm, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
          have hThmZero : isThm = true → ∀ φ : LevelParam → Nat, Level.eval φ U = 0 := by
            intro ht
            have haz : w2.arena.lvlIsAlwaysZero uLvl = true := by
              rw [ht, Bool.true_and] at hthm
              cases h : w2.arena.lvlIsAlwaysZero uLvl <;> simp [h] at hthm ⊢
            exact (hpb2.inv'.arenaInv.lvlInv.flagsSound hUD).1 haz
          have hpb12 := hpb1.trans hpb2
          have hVal2 : ExprDenotes w2.arena valId Val := hVal0.mono hpb12.arenaExt
          have hActVal2 : ActiveExpr w2.fvars Val := fVarsOrdered_of_not_hasFvar _ hValNoFV
          have hInfVal := (fastMutual_sound envAt fuel).hInfer false w2 valId Val hpb2.inv' hVal2 hActVal2
          rcases hrIVal : inferKhm fuel false w2 valId with ⟨w3, tv⟩
          rw [hrIVal] at hInfVal hAcc
          dsimp only at hAcc ⊢
          obtain ⟨hpb3, hInfValOk⟩ := hInfVal
          cases hns3 : isSentinel32 tv with
          | true =>
            simp only [hns3, ↓reduceIte] at hAcc
            exact absurd hAcc acceptVerdict_ne_fallback_fs
          | false =>
            simp only [hns3, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
            obtain ⟨Tv, hTvD, _, _, hActTv, hInfTv⟩ := hInfValOk hns3
            have hpb13 := hpb12.trans hpb3
            have hTy3 : ExprDenotes w3.arena tyId Ty := hTy0.mono hpb13.arenaExt
            have hActTy3 : ActiveExpr w3.fvars Ty := fVarsOrdered_of_not_hasFvar _ hTyNoFV
            have hDE := (fastMutual_sound envAt fuel).hDefEq w3 tv tyId Tv Ty hpb3.inv' hTvD hTy3 hActTv hActTy3
            rcases hrDE : defEqKhm fuel w3 tv tyId with ⟨w4, ok⟩
            rw [hrDE] at hDE hAcc
            dsimp only at hAcc ⊢
            obtain ⟨hpb4, hDEOk⟩ := hDE
            have hpb14 := hpb13.trans hpb4
            have hlim4 : w4.maxReadLim.toNat ≤ declLimit.toNat := by
              have h := hpb4.inv'.readLimLe
              rw [hpb14.tlEq, htl0] at h; exact h
            have hlim3 : w3.maxReadLim.toNat ≤ declLimit.toNat := Nat.le_trans hpb4.mrLe hlim4
            have hlim2 : w2.maxReadLim.toNat ≤ declLimit.toNat := Nat.le_trans hpb3.mrLe hlim3
            have hlim1 : w1.maxReadLim.toNat ≤ declLimit.toNat := Nat.le_trans hpb2.mrLe hlim2
            have hcomp0 : capsCompatible w0.taskCaps capsSnap = true := by
              rw [htc0]; exact capsCompatible_refl capsSnap
            have hcs0 : CapsSound w0.arena.env envAt declLimit capsSnap := by
              rw [henv0]; exact hcs
            have hd1 : w1.fvars.activeDepth.toNat = 0 := by rw [hpb1.activeDepth_eq, had0]; rfl
            have hd2 : w2.fvars.activeDepth.toNat = 0 := by rw [hpb2.activeDepth_eq, hd1]
            have hd3 : w3.fvars.activeDepth.toNat = 0 := by rw [hpb3.activeDepth_eq, hd2]
            have hd4 : w4.fvars.activeDepth.toNat = 0 := by rw [hpb4.activeDepth_eq, hd3]
            -- Type inference + sort reduction + Prop check when `isThm = true`
            obtain ⟨St0, hInfSt0, hSt0LE⟩ := hInfSt declLimit capsSnap hlim1 hcomp0 hcs0
            rw [hd1, renCanon_of_not_hasFvar _ hTyNoFV] at hInfSt0
            have hRedU' := hRedU declLimit capsSnap hlim2
              (hpb1.tcEq ▸ hcomp0) (hpb1.arenaExt.env_eq_get ▸ hcs0)
            obtain ⟨U0, hRedU0, hU0LE⟩ := khmRedLE_C_sort_inv hRedU'
            rw [hd2, hpb2.renCanon_eq hpb1.inv' hActSt] at hRedU0
            obtain ⟨S1, hS1LE, hRedS1⟩ := khmRed_levelEquiv (hw.envSim.storeNoLetE declLimit) hRedU0 hSt0LE.symm
            -- Value inference + definitional equality `vtype ≡ zeta Ty`
            obtain ⟨Tv0, hInfTv0, hTv0LE⟩ := hInfTv declLimit capsSnap hlim3
              (hpb12.tcEq ▸ hcomp0) (hpb12.arenaExt.env_eq_get ▸ hcs0)
            rw [hd3, renCanon_of_not_hasFvar _ hValNoFV] at hInfTv0
            have hDE4 := hDEOk hAcc declLimit capsSnap hlim4
              (hpb13.tcEq ▸ hcomp0) (hpb13.arenaExt.env_eq_get ▸ hcs0)
            rw [hd4, renCanon_of_not_hasFvar _ hTyNoFV, hpb4.renCanon_eq hpb3.inv' hActTv] at hDE4
            have hDEFin := khmDefEq_levelEquiv (hw.envSim.storeNoLetE declLimit) hDE4 hTv0LE.symm
              (noLetE_levelEquiv_refl (noLetE_zeta Ty))
            cases hS1LE with
            | @sort _ U1 hU01 =>
              refine ⟨hpb4.inv', hTyBnd, hTyNoFV, hValBnd, hValNoFV, hAnnTy, hAnnVal,
                      ⟨St0, U1, hInfSt0.toRules, hRedS1.toRules, fun ht φ => ?_⟩,
                      ⟨Tv0, hInfTv0.toRules, hDEFin.toRules⟩⟩
              rw [← hU01 φ, hU0LE φ, hThmZero ht φ]


end Ix.ConIx.Verify
