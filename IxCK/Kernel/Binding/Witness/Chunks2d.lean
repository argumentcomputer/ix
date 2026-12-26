import IxCK.Kernel.Binding.Witness.Defs

namespace Ix.Kernel.Binding

open Ix.Kernel (Env Expr BinderMeta CheckMode SilentM coreKnotSilent inferBody
  fueledOpsSilent checkDeclSilentPre checkDeclSilentWith checkDefnValSilent
  checkConstantValSilent checkDivModEvidenceSilent checkDivModCerts
  divModCertGuard divModCertApplied divModCertStmts exprEqFO
  natXorName natOpNames natDivModNames evidenceProofs evidenceLocalTrie
  divModEnvGuard divModCertsGuard Level PropWhen)

/-! Linear proof-cut helpers: split `decide +kernel` across the nested
`ap (bLmP ...)` lambda boundaries of `bitRecCert` (`bleRefl`, `bleTrans`,
`bleSuccSelf`, `divTwoLe`, `bitRecBody`) so Lean's kernel reducer clears its
reduction cache between sub-proofs instead of peaking at ~7.8 GiB. -/

private theorem whnfLoopFuel_succ : ∃ k, Ix.Kernel.whnfLoopFuel = k + 1 :=
  ⟨4611686018427387903, by unfold Ix.Kernel.whnfLoopFuel; rfl⟩

private theorem silent_whnf_forallE {env : Env .anon} {F depth : Nat}
    {ty body : Expr .anon} {mb : BinderMeta} :
    (coreKnotSilent .verified env false (F + 2)).whnf depth (.forallE ty body mb) =
      .ok (.forallE ty body mb) := by
  obtain ⟨k, hk⟩ := whnfLoopFuel_succ
  change Ix.Kernel.whnfBody (coreKnotSilent .verified env false (F + 1)) env depth
    (.forallE ty body mb) = .ok (.forallE ty body mb)
  unfold Ix.Kernel.whnfBody
  rw [hk]
  unfold Ix.Kernel.whnfLoop Ix.Kernel.whnfStep
  change SilentM.bind
    (Ix.Kernel.whnfCoreBody .verified (coreKnotSilent .verified env false F) env false depth
      (.forallE ty body mb)) _ = _
  unfold Ix.Kernel.whnfCoreBody
  dsimp only
  rw [SilentM.pure_eq]
  change (match Ix.Kernel.reduceNat (coreKnotSilent .verified env false (F + 1)) env depth
      (.forallE ty body mb) with
    | SilentM.ok (some e₂) => Ix.Kernel.whnfLoop (coreKnotSilent .verified env false (F + 1)) env depth k e₂
    | SilentM.ok none =>
      match Ix.Kernel.unfoldDefinition env (.forallE ty body mb) with
      | some e₂ => Ix.Kernel.whnfLoop (coreKnotSilent .verified env false (F + 1)) env depth k e₂
      | none => pure (.forallE ty body mb)
    | SilentM.error e => SilentM.error e) = _
  unfold Ix.Kernel.reduceNat
  simp only [Ix.Kernel.unfoldDefinition, Expr.getAppFn, pure]
  rfl

private theorem silent_whnf_sort {env : Env .anon} {F depth : Nat} {u : Level} :
    (coreKnotSilent .verified env false (F + 2)).whnf depth (.sort u) =
      .ok (.sort u) := by
  obtain ⟨k, hk⟩ := whnfLoopFuel_succ
  change Ix.Kernel.whnfBody (coreKnotSilent .verified env false (F + 1)) env depth
    (.sort u) = .ok (.sort u)
  unfold Ix.Kernel.whnfBody
  rw [hk]
  unfold Ix.Kernel.whnfLoop Ix.Kernel.whnfStep
  change SilentM.bind
    (Ix.Kernel.whnfCoreBody .verified (coreKnotSilent .verified env false F) env false depth
      (.sort u)) _ = _
  unfold Ix.Kernel.whnfCoreBody
  dsimp only
  rw [SilentM.pure_eq]
  change (match Ix.Kernel.reduceNat (coreKnotSilent .verified env false (F + 1)) env depth
      (.sort u) with
    | SilentM.ok (some e₂) => Ix.Kernel.whnfLoop (coreKnotSilent .verified env false (F + 1)) env depth k e₂
    | SilentM.ok none =>
      match Ix.Kernel.unfoldDefinition env (.sort u) with
      | some e₂ => Ix.Kernel.whnfLoop (coreKnotSilent .verified env false (F + 1)) env depth k e₂
      | none => pure (.sort u)
    | SilentM.error e => SilentM.error e) = _
  unfold Ix.Kernel.reduceNat
  simp only [Ix.Kernel.unfoldDefinition, Expr.getAppFn, pure]
  rfl

private def inferDefEq (env : Env .anon) (F depth : Nat) (e expected : Expr .anon) : Bool :=
  match (coreKnotSilent .verified env false F).infer depth e with
  | .ok ta =>
    match (coreKnotSilent .verified env false F).defeq depth ta expected with
    | .ok true => true
    | _ => false
  | _ => false

private def isOkExpr (r : SilentM .anon (Expr .anon)) (e : Expr .anon) : Bool :=
  match r with
  | .ok x => exprEqFO x e
  | .error _ => false

private theorem eq_ok_expr_of_isOkExpr {r : SilentM .anon (Expr .anon)} {e : Expr .anon}
    (h : isOkExpr r e = true) : r = .ok e := by
  cases r with
  | error _ => cases h
  | ok x =>
    have hx : exprEqFO x e = true := h
    rw [Ix.Kernel.exprEqFO_eq] at hx
    exact congrArg SilentM.ok (eq_of_beq hx)

private theorem silent_infer_app_de {env : Env .anon} {F depth : Nat}
    {f a ty body : Expr .anon} {mt : BinderMeta}
    (hf : (coreKnotSilent .verified env false (F + 2)).infer depth f = .ok (.forallE ty body mt))
    (ha : inferDefEq env (F + 2) depth a ty = true) :
    (coreKnotSilent .verified env false (F + 3)).infer depth (.app f a) =
      .ok (body.instantiate1 a) := by
  unfold inferDefEq at ha
  cases hta : (coreKnotSilent .verified env false (F + 2)).infer depth a with
  | error _ => simp [hta] at ha
  | ok ta =>
    simp only [hta] at ha
    cases hde : (coreKnotSilent .verified env false (F + 2)).defeq depth ta ty with
    | error _ => simp [hde] at ha
    | ok b =>
      cases b with
      | false => simp [hde] at ha
      | true =>
        change inferBody .verified (coreKnotSilent .verified env false (F + 2)) env depth
          (.app f a) = _
        unfold inferBody
        dsimp only
        rw [hf, SilentM.ok_bind, silent_whnf_forallE, SilentM.ok_bind]
        dsimp only
        rw [hta, SilentM.ok_bind, hde, SilentM.ok_bind]
        simp [pure]

private theorem silent_infer_lam_chain {env : Env .anon} {F depth : Nat}
    {ty body bt : Expr .anon} {mb : BinderMeta} {u : Level} {pwI : PropWhen}
    (ht : (coreKnotSilent .verified env false (F + 2)).infer depth ty = .ok (.sort u))
    (hb : (coreKnotSilent .verified env false (F + 2)).infer (depth + 1)
      (body.instantiate1 (.fvar depth ty)) = .ok bt)
    (hlp : body.lamPw = some pwI)
    (hpw : mb.pw = pwI) :
    (coreKnotSilent .verified env false (F + 3)).infer depth (.lam ty body mb) =
      .ok (.forallE ty (bt.abstract1 depth) mb) := by
  change inferBody .verified (coreKnotSilent .verified env false (F + 2)) env depth
    (.lam ty body mb) = _
  unfold inferBody
  dsimp only
  rw [ht, SilentM.ok_bind, silent_whnf_sort, SilentM.ok_bind]
  dsimp only
  rw [hb, SilentM.ok_bind]
  simp [CheckMode.verifiedChecks, hlp, hpw, pure]

private theorem silent_infer_app_whnf_de {env : Env .anon} {F depth : Nat}
    {f a tf ty body : Expr .anon} {mt : BinderMeta}
    (hf : (coreKnotSilent .verified env false (F + 2)).infer depth f = .ok tf)
    (hw : (coreKnotSilent .verified env false (F + 2)).whnf depth tf = .ok (.forallE ty body mt))
    (ha : inferDefEq env (F + 2) depth a ty = true) :
    (coreKnotSilent .verified env false (F + 3)).infer depth (.app f a) =
      .ok (body.instantiate1 a) := by
  unfold inferDefEq at ha
  cases hta : (coreKnotSilent .verified env false (F + 2)).infer depth a with
  | error _ => simp [hta] at ha
  | ok ta =>
    simp only [hta] at ha
    cases hde : (coreKnotSilent .verified env false (F + 2)).defeq depth ta ty with
    | error _ => simp [hde] at ha
    | ok b =>
      cases b with
      | false => simp [hde] at ha
      | true =>
        change inferBody .verified (coreKnotSilent .verified env false (F + 2)) env depth
          (.app f a) = _
        unfold inferBody
        dsimp only
        rw [hf, SilentM.ok_bind, hw, SilentM.ok_bind]
        dsimp only
        rw [hta, SilentM.ok_bind, hde, SilentM.ok_bind]
        simp [pure]

private theorem silent_infer_lam_leaf_sort {env : Env .anon} {F depth : Nat}
    {ty body bt : Expr .anon} {mb : BinderMeta} {u v : Level}
    (ht : (coreKnotSilent .verified env false (F + 2)).infer depth ty = .ok (.sort u))
    (hb : (coreKnotSilent .verified env false (F + 2)).infer (depth + 1)
      (body.instantiate1 (.fvar depth ty)) = .ok bt)
    (hlp : body.lamPw = none)
    (hio : (coreKnotSilent .verified env false (F + 2)).inferIO (depth + 1) bt = .ok (.sort v))
    (hpw : Level.zeronessOf v = mb.pw) :
    (coreKnotSilent .verified env false (F + 3)).infer depth (.lam ty body mb) =
      .ok (.forallE ty (bt.abstract1 depth) mb) := by
  change inferBody .verified (coreKnotSilent .verified env false (F + 2)) env depth
    (.lam ty body mb) = _
  unfold inferBody
  dsimp only
  rw [ht, SilentM.ok_bind, silent_whnf_sort, SilentM.ok_bind]
  dsimp only
  rw [hb, SilentM.ok_bind]
  simp only [CheckMode.verifiedChecks, ↓reduceIte, hlp, Ix.Kernel.ensureSort]
  rw [hio, SilentM.ok_bind, silent_whnf_sort, SilentM.ok_bind]
  simp [hpw, pure]

private abbrev xorVal : KExpr :=
  bLmT 0 kNat fun x d => bLmT d kNat fun y d => kBitFuel xorBaseFn xorCombFn (x d) (x d) (y d)

private abbrev xorSt0 : List (Expr .anon) × Expr .anon := (divModCertStmts natXorName)[0]!
private abbrev xorSt1 : List (Expr .anon) × Expr .anon := (divModCertStmts natXorName)[1]!

private abbrev xorProof0S : Expr .anon :=
  Expr.substConstAll natXorName xorVal (bitRecCert xorBaseFn xorCombFn)

private abbrev xorBt : Expr .anon :=
  bPiP 0 kNat fun x d => bPiP d kNat fun y d =>
    ap (bLmT d kNat fun x d =>
      bPiP d (kEq1 kBool (kBle kOne (x d)) kTrue) fun _ d =>
        kEq1 kNat (kBitFuel xorBaseFn xorCombFn (x d) (x d) (y d))
          (kAdd (kMul kTwo (kBitFuel xorBaseFn xorCombFn (kDiv (x d) kTwo) (kDiv (x d) kTwo) (kDiv (y d) kTwo)))
            (ap2 xorCombFn (kMod (x d) kTwo) (kMod (y d) kTwo)))) (x d)

private abbrev xorBt1 : Expr .anon :=
  match xorBt with | .forallE _ b _ => b.instantiate1 (.fvar 0 kNat) | e => e

private abbrev xorBt2 : Expr .anon :=
  match xorBt1 with | .forallE _ b _ => b.instantiate1 (.fvar 1 kNat) | e => e

private abbrev xorBt2Red : Expr .anon :=
  bPiP 0 (kEq1 kBool (kBle kOne (.fvar 0 kNat)) kTrue) fun _ _ =>
    kEq1 kNat (kBitFuel xorBaseFn xorCombFn (.fvar 0 kNat) (.fvar 0 kNat) (.fvar 1 kNat))
      (kAdd (kMul kTwo (kBitFuel xorBaseFn xorCombFn (kDiv (.fvar 0 kNat) kTwo) (kDiv (.fvar 0 kNat) kTwo) (kDiv (.fvar 1 kNat) kTwo)))
        (ap2 xorCombFn (kMod (.fvar 0 kNat) kTwo) (kMod (.fvar 1 kNat) kTwo)))

private abbrev xorSortBt : Level :=
  .imax (.succ .zero) (.imax (.succ .zero) (.imax .zero .zero))

private abbrev xorSortTy1 : Level :=
  .imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero) (.imax .zero (.imax .zero .zero))))

private abbrev xorApplied0 : Expr .anon :=
  divModCertApplied xorProof0S (xorSt0.1.map (Expr.substConst0 natXorName xorVal))

private abbrev xorLam0 : Expr .anon := match xorProof0S with | .app f _ => f | e => e
private abbrev xorBody0 : Expr .anon :=
  match xorLam0 with | .lam ty b _ => b.instantiate1 (.fvar 4 ty) | e => e
private abbrev xorLam1 : Expr .anon := match xorBody0 with | .app f _ => f | e => e
private abbrev xorBody1 : Expr .anon :=
  match xorLam1 with | .lam ty b _ => b.instantiate1 (.fvar 5 ty) | e => e
private abbrev xorLam2 : Expr .anon := match xorBody1 with | .app f _ => f | e => e
private abbrev xorBody2 : Expr .anon :=
  match xorLam2 with | .lam ty b _ => b.instantiate1 (.fvar 6 ty) | e => e
private abbrev xorLam3 : Expr .anon := match xorBody2 with | .app f _ => f | e => e
private abbrev xorBody3 : Expr .anon :=
  match xorLam3 with | .lam ty b _ => b.instantiate1 (.fvar 7 ty) | e => e
private abbrev xorArg3 : Expr .anon :=
  divTwoLeProof (fun _ => .fvar 5 bleTransTy) (fun _ => .fvar 6 bleSuccSelfTy) 7

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 200000 in
private theorem xor_cv_ok :
    checkConstantValSilent (fueledOpsSilent .verified synthFuel true) env5b ⟨natXorName, [], natBinTy⟩ =
      .ok ⟨natXorName, [], natBinTy⟩ := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 200000 in
private theorem xor_val_ok :
    checkDefnValSilent (fueledOpsSilent .verified synthFuel true) env5b ⟨natXorName, [], natBinTy⟩
      xorVal .abbrev = .ok env5c :=
  eq_ok_env_of_isOkEnv (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 200000 in
private theorem xor_bleRefl_ok :
    inferDefEq env5b 252 4 bleReflProof bleReflTy = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 200000 in
private theorem xor_bleTrans_ok :
    inferDefEq env5b 250 5 bleTransProof bleTransTy = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 200000 in
private theorem xor_bleSuccSelf_ok :
    inferDefEq env5b 248 6 bleSuccSelfProof bleSuccSelfTy = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 200000 in
private theorem xor_divTwoLe_ok :
    inferDefEq env5b 246 7 xorArg3 divTwoLeTy = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 200000 in
private theorem xor_body3_ok :
    isOkExpr ((coreKnotSilent .verified env5b false 245).infer 8 xorBody3) xorBt = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 200000 in
private theorem xor_tys_ok :
    isOkExpr ((coreKnotSilent .verified env5b false 251).infer 4 bleReflTy) (.sort (.imax (.succ .zero) .zero)) = true ∧
    isOkExpr ((coreKnotSilent .verified env5b false 249).infer 5 bleTransTy) (.sort xorSortTy1) = true ∧
    isOkExpr ((coreKnotSilent .verified env5b false 247).infer 6 bleSuccSelfTy) (.sort (.imax (.succ .zero) .zero)) = true ∧
    isOkExpr ((coreKnotSilent .verified env5b false 245).infer 7 divTwoLeTy) (.sort (.imax (.succ .zero) .zero)) = true ∧
    isOkExpr ((coreKnotSilent .verified env5b false 247).inferIO 7 xorBt) (.sort xorSortBt) = true ∧
    isOkExpr ((coreKnotSilent .verified env5b false 249).inferIO 6 xorBt) (.sort xorSortBt) = true ∧
    isOkExpr ((coreKnotSilent .verified env5b false 251).inferIO 5 xorBt) (.sort xorSortBt) = true := by
  decide +kernel

private theorem xor_proof0S_infer :
    (coreKnotSilent .verified env5b false 253).infer 4 xorProof0S = .ok xorBt := by
  obtain ⟨ht0, ht1, ht2, ht3, hio7, hio6, hio5⟩ := xor_tys_ok
  have hbt := eq_ok_expr_of_isOkExpr xor_body3_ok
  have hL3 : (coreKnotSilent .verified env5b false 247).infer 7 xorBody2 = .ok xorBt := by
    have hlam : (coreKnotSilent .verified env5b false 246).infer 7 xorLam3 =
        .ok (.forallE divTwoLeTy (xorBt.abstract1 7) { pw := .ifAllZero [] }) :=
      silent_infer_lam_chain (F := 243) (depth := 7)
        (eq_ok_expr_of_isOkExpr ht3) hbt (pwI := .ifAllZero []) (by decide) (by decide)
    exact silent_infer_app_de (F := 244) hlam xor_divTwoLe_ok
  have hL2 : (coreKnotSilent .verified env5b false 249).infer 6 xorBody1 = .ok xorBt := by
    have hlam : (coreKnotSilent .verified env5b false 248).infer 6 xorLam2 =
        .ok (.forallE bleSuccSelfTy (xorBt.abstract1 6) { pw := .ifAllZero [] }) :=
      silent_infer_lam_leaf_sort (F := 245) (depth := 6)
        (eq_ok_expr_of_isOkExpr ht2) hL3 (by decide) (eq_ok_expr_of_isOkExpr hio7) (by decide)
    exact silent_infer_app_de (F := 246) hlam xor_bleSuccSelf_ok
  have hL1 : (coreKnotSilent .verified env5b false 251).infer 5 xorBody0 = .ok xorBt := by
    have hlam : (coreKnotSilent .verified env5b false 250).infer 5 xorLam1 =
        .ok (.forallE bleTransTy (xorBt.abstract1 5) { pw := .ifAllZero [] }) :=
      silent_infer_lam_leaf_sort (F := 247) (depth := 5)
        (eq_ok_expr_of_isOkExpr ht1) hL2 (by decide) (eq_ok_expr_of_isOkExpr hio6) (by decide)
    exact silent_infer_app_de (F := 248) hlam xor_bleTrans_ok
  have hlam0 : (coreKnotSilent .verified env5b false 252).infer 4 xorLam0 =
      .ok (.forallE bleReflTy (xorBt.abstract1 4) { pw := .ifAllZero [] }) :=
    silent_infer_lam_leaf_sort (F := 249) (depth := 4)
      (eq_ok_expr_of_isOkExpr ht0) hL1 (by decide) (eq_ok_expr_of_isOkExpr hio5) (by decide)
  exact silent_infer_app_de (F := 250) hlam0 xor_bleRefl_ok

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 200000 in
private theorem xor_cert0_guard :
    divModCertGuard env5b natXorName xorVal xorSt0.1 xorSt0.2 (bitRecCert xorBaseFn xorCombFn) = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 200000 in
private theorem xor_cert0_annot :
    (fueledOpsSilent .verified synthFuel true).annotate env5b 4 xorApplied0 = .ok xorApplied0 :=
  eq_ok_expr_of_isOkExpr (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 200000 in
private theorem xor_cert1_ok :
    checkDivModCerts (fueledOpsSilent .verified synthFuel true) env5b natXorName xorVal
      [xorSt1] [bitBaseCert xorBaseFn xorCombFn] = .ok true := by decide +kernel

private theorem xor_applied0_infer :
    ∃ tp, (coreKnotSilent .verified env5b false 256).infer 4 xorApplied0 = .ok tp ∧
      (fueledOpsSilent .verified synthFuel true).isDefEq env5b 4 tp
        (Expr.substConst0 natXorName xorVal xorSt0.2) = .ok true := by
  have hx0 : inferDefEq env5b 253 4 (.fvar 0 kNat) kNat = true := by decide +kernel
  have hx : (coreKnotSilent .verified env5b false 254).infer 4 (.app xorProof0S (.fvar 0 kNat)) =
      .ok xorBt1 := silent_infer_app_de (F := 251) (depth := 4) xor_proof0S_infer hx0
  have hy0 : inferDefEq env5b 254 4 (.fvar 1 kNat) kNat = true := by decide +kernel
  have hy : (coreKnotSilent .verified env5b false 255).infer 4
      (.app (.app xorProof0S (.fvar 0 kNat)) (.fvar 1 kNat)) = .ok xorBt2 :=
    silent_infer_app_de (F := 252) (depth := 4) hx hy0
  have hw2 : (coreKnotSilent .verified env5b false 255).whnf 4 xorBt2 = .ok xorBt2Red := by
    decide +kernel
  have hh1 : inferDefEq env5b 255 4
      (.fvar 2 (Expr.substConst0 natXorName xorVal xorSt0.1[0]!))
      (kEq1 kBool (kBle kOne (.fvar 0 kNat)) kTrue) = true := by decide +kernel
  have hres := silent_infer_app_whnf_de (F := 253) (depth := 4) hy hw2 hh1
  exact ⟨_, hres, by decide +kernel⟩

private theorem checkDivModCerts_cons_cut {F : Nat} {env : Env .anon} {c : Ix.Kernel.Key .anon}
    {annVal appliedA tp : Expr .anon} {hyps : List (Expr .anon)} {eqE proof : Expr .anon}
    {srest : List (List (Expr .anon) × Expr .anon)} {prest : List (Expr .anon)}
    (hguard : divModCertGuard env c annVal hyps eqE proof = true)
    (hannot : (fueledOpsSilent .verified F true).annotate env 4
      (divModCertApplied (Expr.substConstAll c annVal proof)
        (hyps.map (Expr.substConst0 c annVal))) = .ok appliedA)
    (hinfer : (coreKnotSilent .verified env false F).infer 4 appliedA = .ok tp)
    (hde : (fueledOpsSilent .verified F true).isDefEq env 4 tp
      (Expr.substConst0 c annVal eqE) = .ok true)
    (hrest : checkDivModCerts (fueledOpsSilent .verified F true) env c annVal srest prest = .ok true) :
    checkDivModCerts (fueledOpsSilent .verified F true) env c annVal
      ((hyps, eqE) :: srest) (proof :: prest) = .ok true := by
  unfold checkDivModCerts
  rw [hguard]
  simp only [↓reduceIte]
  rw [hannot]
  dsimp only [Bind.bind, Except.bind, SilentM.bind]
  have hinfer' : (fueledOpsSilent .verified F true).inferType env 4 appliedA = .ok tp := by
    change (coreKnotSilent .verified env true F).infer 4 appliedA = .ok tp
    rw [Ix.Kernel.coreKnotSilent_infer_indep]
    exact hinfer
  rw [hinfer']
  dsimp only
  rw [hde]
  dsimp only
  exact hrest

private theorem xor_certs_ok :
    checkDivModCerts (fueledOpsSilent .verified synthFuel true) env5b natXorName xorVal
      (divModCertStmts natXorName)
      [bitRecCert xorBaseFn xorCombFn, bitBaseCert xorBaseFn xorCombFn] = .ok true := by
  obtain ⟨tp, htp, hde⟩ := xor_applied0_infer
  exact checkDivModCerts_cons_cut xor_cert0_guard xor_cert0_annot htp hde xor_cert1_ok

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 200000 in
private theorem xor_guards_ok :
    (Ix.Kernel.natOpNames (md := .anon).contains natXorName = false) ∧
    (Ix.Kernel.natDivModNames (md := .anon).contains natXorName = true) ∧
    (divModEnvGuard env5c natXorName = true) ∧
    (evidenceProofs synthEvidences natXorName =
      some [bitRecCert xorBaseFn xorCombFn, bitBaseCert xorBaseFn xorCombFn]) ∧
    (divModCertsGuard [bitRecCert xorBaseFn xorCombFn, bitBaseCert xorBaseFn xorCombFn]
      env5b natXorName xorVal = true) ∧
    (evidenceLocalTrie env5b.find? natXorName xorVal
      [bitRecCert xorBaseFn xorCombFn, bitBaseCert xorBaseFn xorCombFn] = true) := by
  decide +kernel

private theorem checkDeclSilentPre_defn_dm_cut {F : Nat} {ev : Ix.Kernel.Evidences .anon}
    {env env' : Env .anon} {cv : Ix.Kernel.ConstantVal .anon} {val : Expr .anon}
    {hint : Ix.Kernel.ReducibilityHint} {proofs : List (Expr .anon)}
    (hct : cv.name.isCompilerTrust = false)
    (hcv : checkConstantValSilent (fueledOpsSilent .verified F true) env cv = .ok cv)
    (hval : checkDefnValSilent (fueledOpsSilent .verified F true) env cv val hint = .ok env')
    (hnotOp : Ix.Kernel.natOpNames.contains cv.name = false)
    (hisDM : Ix.Kernel.natDivModNames.contains cv.name = true)
    (hdmEnv : divModEnvGuard env' cv.name = true)
    (hfind : env'.find? cv.name = some (.defnInfo cv val hint))
    (hev : evidenceProofs ev cv.name = some proofs)
    (hcg : divModCertsGuard proofs env cv.name val = true)
    (hloc : evidenceLocalTrie env.find? cv.name val proofs = true)
    (hcerts : checkDivModCerts (fueledOpsSilent .verified F true) env cv.name val
      (divModCertStmts cv.name) proofs = .ok true) :
    checkDeclSilentPre .verified F ev env (.defnDecl cv val hint, true) = .ok env' := by
  unfold checkDeclSilentPre checkDeclSilentWith
  dsimp only
  simp only [hct, Bool.false_eq_true, ↓reduceIte]
  rw [hcv, SilentM.ok_bind, hval, SilentM.ok_bind, hnotOp]
  simp only [Bool.false_eq_true, ↓reduceIte, hisDM]
  unfold checkDivModEvidenceSilent
  rw [hdmEnv]
  simp only [↓reduceIte]
  rw [hfind, hev]
  dsimp only
  rw [hcg, hloc]
  simp only [Bool.and_self, ↓reduceIte]
  rw [hcerts]
  rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 200000 in
private theorem xor_find_ok :
    env5c.find? natXorName = some (.defnInfo ⟨natXorName, [], natBinTy⟩ xorVal .abbrev) := by
  decide +kernel

theorem chunk5c_ok :
    Ix.Kernel.checkDeclsSilentPreFrom .verified synthFuel synthEvidences env5b (chunk5c.map (·, true)) = .ok env5c := by
  obtain ⟨hnotOp, hisDM, hdmEnv, hev, hcg, hloc⟩ := xor_guards_ok
  have hct : Ix.Kernel.Key.isCompilerTrust (md := .anon) natXorName = false := by decide
  have hstep := checkDeclSilentPre_defn_dm_cut hct xor_cv_ok xor_val_ok
    hnotOp hisDM hdmEnv xor_find_ok hev hcg hloc xor_certs_ok
  simp only [Ix.Kernel.checkDeclsSilentPreFrom, chunk5c, List.map_cons, List.map_nil,
    List.foldlM_cons, List.foldlM_nil]
  change SilentM.bind (checkDeclSilentPre .verified synthFuel synthEvidences env5b
    (.defnDecl ⟨natXorName, [], natBinTy⟩ xorVal .abbrev, true)) _ = _
  rw [hstep]
  rfl

end Ix.Kernel.Binding
