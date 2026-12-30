module

public import IxCK.Kernel.Verify.Cached.KnotCongr

public section

/-!
# Overlay invariance of `checkBlockS`

Any two `FEnv`s satisfying `FEnv.OverlayEquiv fe₁ fe₂` — in particular, a flat
base environment `fe` (`fe.overlay = none`) and its zero-copy overlay twin
`fe.withEmptyOverlay cap` — agree identically on every lookup (`find?`) and
preserve `OverlayEquiv` unconditionally through every `FEnv.push`,
`FEnv.pushAll`, `consBlockIndsF`, `consBlockCtorsF`, and `consBlockRecsBareF`.

Combined with `KnotCongr` (`sharedOpsC_congr`, `coreKnotI_congr`), this proves
unconditionally that running `checkBlockS` on `fe.withEmptyOverlay cap` produces
the exact same error, or the exact same `newConstsC`, `CState`, and
overlay-equivalent post-block `FEnv` as running `checkBlockS` on `fe`
(`checkBlockS_overlay`, `checkBlockS_withOverlay`, `checkBlockS_of_withOverlay`,
`checkBlockS_withOverlay_eq_newConsts`).
-/

namespace Ix.Kernel.Cached

open Ix.Kernel

/-! ## `blockOpsC`, resolution, and `constWFC` congruence -/

/-- `blockOpsC` reads `fe` only through `find?`. -/
theorem blockOpsC_congr {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (hfe : fe₁.find? = fe₂.find?) :
    blockOpsC mode fe₁ = blockOpsC mode fe₂ := by
  unfold blockOpsC opE opB opS
  rw [sharedOpsC_congr hfe, coreKnotI_congr hfe]

/-- `Expr.constsResolveF` reads `fe` only through `find?`. -/
theorem constsResolveF_congr {fe₁ fe₂ : FEnv md} (hfe : fe₁.find? = fe₂.find?) :
    ∀ e : Expr md, Expr.constsResolveF fe₁ e = Expr.constsResolveF fe₂ e
  | .bvar _ | .sort _ => rfl
  | .lit (.natVal _) => by simp [Expr.constsResolveF, hfe]
  | .lit (.strVal _) => by simp [Expr.constsResolveF, hfe]
  | .const _ _ => by simp [Expr.constsResolveF, hfe]
  | .fvar _ ty => constsResolveF_congr hfe ty
  | .app f a => by
    simp only [Expr.constsResolveF, constsResolveF_congr hfe f, constsResolveF_congr hfe a]
  | .lam ty b _ => by
    simp only [Expr.constsResolveF, constsResolveF_congr hfe ty, constsResolveF_congr hfe b]
  | .forallE ty b _ => by
    simp only [Expr.constsResolveF, constsResolveF_congr hfe ty, constsResolveF_congr hfe b]
  | .letE ty v b _ => by
    simp only [Expr.constsResolveF, constsResolveF_congr hfe ty, constsResolveF_congr hfe v,
      constsResolveF_congr hfe b]
  | .proj _ _ sub => by
    simp only [Expr.constsResolveF, hfe, constsResolveF_congr hfe sub]

/-- `exprWFC` reads `fe` only through `find?`. -/
theorem exprWFC_congr {fe₁ fe₂ : FEnv md} (hfe : fe₁.find? = fe₂.find?) :
    exprWFC fe₁ = exprWFC fe₂ := by
  funext lps k e
  unfold exprWFC
  rw [constsResolveFC_congr hfe]

/-- `nestedFireWFC` reads `fe` only through `find?`. -/
theorem nestedFireWFC_congr {fe₁ fe₂ : FEnv md} (hfe : fe₁.find? = fe₂.find?) :
    nestedFireWFC fe₁ = nestedFireWFC fe₂ := by
  funext cv mI rP lvls pins
  unfold nestedFireWFC
  rw [exprWFC_congr hfe]

/-- `constWFC` reads `fe` only through `find?`. -/
theorem constWFC_congr {fe₁ fe₂ : FEnv md} (hfe : fe₁.find? = fe₂.find?) :
    constWFC fe₁ = constWFC fe₂ := by
  funext c
  unfold constWFC
  rw [exprWFC_congr hfe, nestedFireWFC_congr hfe]

/-! ## `OverlayEquiv` preservation across block-install pushes -/

theorem OverlayEquiv.pushAll {fe₁ fe₂ : FEnv md} :
    ∀ (L : List (ConstantInfo md)),
      FEnv.OverlayEquiv fe₁ fe₂ →
      FEnv.OverlayEquiv (FEnv.pushAll L fe₁) (FEnv.pushAll L fe₂)
  | [], h => h
  | ci :: rest, h => OverlayEquiv.pushAll rest (h.push ci)

theorem OverlayEquiv.consBlockIndsF (p₁ : BlockShape md) (isRec : Bool) :
    ∀ (cvTas : List (ConstantVal md)) (i : Nat) {fe₁ fe₂ : FEnv md},
      FEnv.OverlayEquiv fe₁ fe₂ →
      FEnv.OverlayEquiv (consBlockIndsF p₁ isRec cvTas i fe₁)
        (consBlockIndsF p₁ isRec cvTas i fe₂)
  | [], _, _, _, h => h
  | _ :: rest, i, _, _, h =>
    OverlayEquiv.consBlockIndsF p₁ isRec rest (i + 1) (h.push _)

theorem OverlayEquiv.consSumCtorsF (nP : Nat) :
    ∀ (cs : List (ConstantVal md × Nat)) {fe₁ fe₂ : FEnv md},
      FEnv.OverlayEquiv fe₁ fe₂ →
      FEnv.OverlayEquiv (consSumCtorsF nP cs fe₁) (consSumCtorsF nP cs fe₂)
  | [], _, _, h => h
  | _ :: cs, _, _, h =>
    OverlayEquiv.consSumCtorsF nP cs (h.push _)

theorem OverlayEquiv.consBlockCtorsF (nP : Nat) :
    ∀ (css : List (List (ConstantVal md × Nat))) {fe₁ fe₂ : FEnv md},
      FEnv.OverlayEquiv fe₁ fe₂ →
      FEnv.OverlayEquiv (consBlockCtorsF nP css fe₁) (consBlockCtorsF nP css fe₂)
  | [], _, _, h => h
  | cs :: rest, _, _, h =>
    OverlayEquiv.consBlockCtorsF nP rest (OverlayEquiv.consSumCtorsF nP cs h)

theorem OverlayEquiv.consBlockRecsBareF (p : BlockShape md) :
    ∀ (m : Nat) (xs : List (ConstantVal md × Nat)) {fe₁ fe₂ : FEnv md},
      FEnv.OverlayEquiv fe₁ fe₂ →
      FEnv.OverlayEquiv (consBlockRecsBareF p m xs fe₁) (consBlockRecsBareF p m xs fe₂)
  | _, [], _, _, h => h
  | m, (_, _) :: rest, _, _, h =>
    OverlayEquiv.consBlockRecsBareF p (m + 1) rest (h.push _)

theorem newConstsC_overlay {fe₁ fe₂ fe₁' fe₂' : FEnv md}
    (h₀ : FEnv.OverlayEquiv fe₁ fe₂) (h₁ : FEnv.OverlayEquiv fe₁' fe₂') :
    newConstsC fe₁ fe₁' = newConstsC fe₂ fe₂' := by
  unfold newConstsC
  rw [h₁.1, h₁.2.1, h₀.2.1]

theorem newConstsWFC_overlay {fe₁ fe₂ fe₁' fe₂' : FEnv md}
    (h₀ : FEnv.OverlayEquiv fe₁ fe₂) (h₁ : FEnv.OverlayEquiv fe₁' fe₂') :
    newConstsWFC fe₁ fe₁' = newConstsWFC fe₂ fe₂' := by
  unfold newConstsWFC
  rw [newConstsC_overlay h₀ h₁, constWFC_congr h₁.find?]

theorem newNamesFreshC_overlay {fe₁ fe₂ fe₁' fe₂' : FEnv md}
    (h₀ : FEnv.OverlayEquiv fe₁ fe₂) (h₁ : FEnv.OverlayEquiv fe₁' fe₂') :
    newNamesFreshC fe₁ fe₁' = newNamesFreshC fe₂ fe₂' := by
  unfold newNamesFreshC
  rw [newConstsC_overlay h₀ h₁, h₀.find?]

/-! ## Stage-by-stage congruence under `find?` + `env` agreement -/

private theorem checkConstantValF_congr {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]
    (ops : (CheckerOps md) m) {fe₁ fe₂ : FEnv md}
    (hfind : fe₁.find? = fe₂.find?) (henv : fe₁.env = fe₂.env) (cv : ConstantVal md) :
    checkConstantValF ops fe₁ cv = checkConstantValF ops fe₂ cv := by
  unfold checkConstantValF
  have hcr : ∀ e : Expr md, Expr.constsResolveF fe₁ e = Expr.constsResolveF fe₂ e :=
    constsResolveF_congr hfind
  simp only [hfind, henv, hcr]

private theorem checkSumTeleF_congr {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]
    (ops : (CheckerOps md) m) {fe₁ fe₂ : FEnv md}
    (hfind : fe₁.find? = fe₂.find?) (henv : fe₁.env = fe₂.env)
    (cv : ConstantVal md) (n : Nat) (cvTa₀ : ConstantVal md) :
    checkSumTeleF ops fe₁ cv n cvTa₀ = checkSumTeleF ops fe₂ cv n cvTa₀ := by
  unfold checkSumTeleF
  simp only [henv, checkConstantValF_congr ops hfind henv]

private theorem checkBlockTeleF_congr {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]
    (ops : (CheckerOps md) m) {fe₁ fe₂ : FEnv md}
    (hfind : fe₁.find? = fe₂.find?) (henv : fe₁.env = fe₂.env)
    (nP : Nat) (ms : MemberShape md) :
    checkBlockTeleF ops fe₁ nP ms = checkBlockTeleF ops fe₂ nP ms := by
  unfold checkBlockTeleF
  simp only [checkConstantValF_congr ops hfind henv, checkSumTeleF_congr ops hfind henv]

private theorem checkBlockTelesF_congr {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]
    (ops : (CheckerOps md) m) {fe₁ fe₂ : FEnv md}
    (hfind : fe₁.find? = fe₂.find?) (henv : fe₁.env = fe₂.env) (nP : Nat) :
    ∀ mss, checkBlockTelesF ops fe₁ nP mss = checkBlockTelesF ops fe₂ nP mss
  | [] => rfl
  | ms :: rest => by
    unfold checkBlockTelesF
    rw [checkBlockTeleF_congr ops hfind henv, checkBlockTelesF_congr ops hfind henv]

private theorem checkBlockDomsAtF_congr {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]
    (ops : (CheckerOps md) m) {fe₁ fe₂ : FEnv md} (henv : fe₁.env = fe₂.env)
    (off : Nat) (fvs doms : List (Expr md)) :
    ∀ n, checkBlockDomsAtF ops fe₁ off fvs doms n = checkBlockDomsAtF ops fe₂ off fvs doms n
  | 0 => rfl
  | j + 1 => by
    unfold checkBlockDomsAtF
    simp only [henv, checkBlockDomsAtF_congr ops henv]

private theorem checkBlockAgreeF_congr {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]
    (ops : (CheckerOps md) m) {fe₁ fe₂ : FEnv md} (henv : fe₁.env = fe₂.env)
    (nP : Nat) (cvTa0 : ConstantVal md) (s0 : Level) :
    ∀ cvs, checkBlockAgreeF ops fe₁ nP cvTa0 s0 cvs = checkBlockAgreeF ops fe₂ nP cvTa0 s0 cvs
  | [] => rfl
  | (_, _) :: rest => by
    unfold checkBlockAgreeF
    simp only [checkBlockDomsAtF_congr ops henv, checkBlockAgreeF_congr ops henv]

private theorem checkStructDomsAtF_congr {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]
    (ops : (CheckerOps md) m) {fe₁ fe₂ : FEnv md} (henv : fe₁.env = fe₂.env)
    (off : Nat) (fvs doms : List (Expr md)) :
    ∀ n, checkStructDomsAtF ops fe₁ off fvs doms n = checkStructDomsAtF ops fe₂ off fvs doms n
  | 0 => rfl
  | j + 1 => by
    unfold checkStructDomsAtF
    simp only [henv, checkStructDomsAtF_congr ops henv]

private theorem checkBlockFieldSortsF_congr {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]
    (ops : (CheckerOps md) m) {fe₁ fe₂ : FEnv md} (henv : fe₁.env = fe₂.env)
    (isProp : Bool) (s : Level) (nP : Nat) (fvs idxArgs : List (Expr md)) :
    ∀ n, checkBlockFieldSortsF ops fe₁ isProp s nP fvs idxArgs n =
      checkBlockFieldSortsF ops fe₂ isProp s nP fvs idxArgs n
  | 0 => rfl
  | j + 1 => by
    unfold checkBlockFieldSortsF
    simp only [henv, checkBlockFieldSortsF_congr ops henv]

private theorem checkBlockCtorF_congr {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]
    (ops : (CheckerOps md) m) {fe₀a fe₀b fe₁a fe₁b : FEnv md}
    (h0 : fe₀a.find? = fe₀b.find?) (h1f : fe₁a.find? = fe₁b.find?) (h1e : fe₁a.env = fe₁b.env)
    (p : BlockShape md) (ms : MemberShape md) (cvTa cvC : ConstantVal md) (nF : Nat) :
    checkBlockCtorF ops structWalkersC fe₀a fe₁a p ms cvTa cvC nF =
    checkBlockCtorF ops structWalkersC fe₀b fe₁b p ms cvTa cvC nF := by
  unfold checkBlockCtorF structWalkersC
  simp only [checkConstantValF_congr ops h1f h1e, checkStructDomsAtF_congr ops h1e,
    checkBlockFieldSortsF_congr ops h1e, constsResolveFC_congr h0, constsResolveFC_congr h1f]

private theorem checkBlockMemberCtorsF_congr {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]
    (ops : (CheckerOps md) m) {fe₀a fe₀b fe₁a fe₁b : FEnv md}
    (h0 : fe₀a.find? = fe₀b.find?) (h1f : fe₁a.find? = fe₁b.find?) (h1e : fe₁a.env = fe₁b.env)
    (p : BlockShape md) (ms : MemberShape md) (cvTa : ConstantVal md) :
    ∀ cs,
      checkBlockMemberCtorsF ops structWalkersC fe₀a fe₁a p ms cvTa cs =
      checkBlockMemberCtorsF ops structWalkersC fe₀b fe₁b p ms cvTa cs
  | [] => rfl
  | c :: cs => by
    unfold checkBlockMemberCtorsF
    rw [checkBlockCtorF_congr ops h0 h1f h1e, checkBlockMemberCtorsF_congr ops h0 h1f h1e]

private theorem checkBlockCtorsF_congr {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]
    (ops : (CheckerOps md) m) {fe₀a fe₀b fe₁a fe₁b : FEnv md}
    (h0 : fe₀a.find? = fe₀b.find?) (h1f : fe₁a.find? = fe₁b.find?) (h1e : fe₁a.env = fe₁b.env)
    (p : BlockShape md) :
    ∀ xs,
      checkBlockCtorsF ops structWalkersC fe₀a fe₁a p xs =
      checkBlockCtorsF ops structWalkersC fe₀b fe₁b p xs
  | [] => rfl
  | (ms, cvTa) :: rest => by
    unfold checkBlockCtorsF
    rw [checkBlockMemberCtorsF_congr ops h0 h1f h1e, checkBlockCtorsF_congr ops h0 h1f h1e]

private theorem classNPcOf_congr {fe₁ fe₂ : FEnv md} (hfind : fe₁.find? = fe₂.find?)
    (p : BlockShape md) : classNPcOf p fe₁ = classNPcOf p fe₂ := by
  funext I; unfold classNPcOf; simp only [hfind]

private theorem targetCtorsOf_congr {fe₁ fe₂ : FEnv md} (hfind : fe₁.find? = fe₂.find?)
    (I : Key md) : targetCtorsOf fe₁ I = targetCtorsOf fe₂ I := by
  unfold targetCtorsOf; simp only [hfind]

private theorem targetOutsideInst_congr {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]
    {fe₁ fe₂ : FEnv md} (hfind : fe₁.find? = fe₂.find?)
    (I : Key md) (us : List Level) (ds : List (Expr md)) :
    (targetOutsideInst fe₁ I us ds : m (Nat × Level)) = targetOutsideInst fe₂ I us ds := by
  unfold targetOutsideInst; simp only [hfind]

private theorem targetMajorOf_congr {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]
    {fe₁ fe₂ : FEnv md} (hfind : fe₁.find? = fe₂.find?)
    (p : BlockShape md) (ctorsAs : List (List (ConstantVal md × Nat)))
    (pfvs fvs : List (Expr md)) (mty : Expr md) :
    (targetMajorOf fe₁ p ctorsAs pfvs fvs mty : m (TargetMajor md)) =
    targetMajorOf fe₂ p ctorsAs pfvs fvs mty := by
  unfold targetMajorOf
  simp only [targetCtorsOf_congr hfind, targetOutsideInst_congr hfind]

private theorem classMajors_congr {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]
    (ops : (CheckerOps md) m) {fe₁ fe₂ : FEnv md}
    (hfind : fe₁.find? = fe₂.find?) (henv : fe₁.env = fe₂.env)
    (p : BlockShape md) (ctorsAs : List (List (ConstantVal md × Nat))) (pfvs : List (Expr md)) :
    ∀ keys, classMajors ops fe₁ p ctorsAs pfvs keys = classMajors ops fe₂ p ctorsAs pfvs keys
  | [] => rfl
  | key :: keys => by
    unfold classMajors
    simp only [targetMajorOf_congr hfind, henv, classMajors_congr ops hfind henv]

private theorem checkBlockClasses_congr {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]
    (ops : (CheckerOps md) m) {fe₁ fe₂ : FEnv md}
    (hfind : fe₁.find? = fe₂.find?) (henv : fe₁.env = fe₂.env)
    (p : BlockShape md) (params : List (Expr md))
    (ctorsAs : List (List (ConstantVal md × Nat))) :
    checkBlockClasses ops fe₁ fe₁.env p params ctorsAs =
    checkBlockClasses ops fe₂ fe₂.env p params ctorsAs := by
  unfold checkBlockClasses
  simp only [classNPcOf_congr hfind, henv, classMajors_congr ops hfind henv, hfind]

private theorem checkStructFieldSortsIF_congr {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]
    (ops : (CheckerOps md) m) {fe₁ fe₂ : FEnv md} (henv : fe₁.env = fe₂.env)
    (isProp large : Bool) (s : Level) (nP : Nat) (fvs idxArgs : List (Expr md)) :
    ∀ n, checkStructFieldSortsIF ops fe₁ isProp large s nP fvs idxArgs n =
      checkStructFieldSortsIF ops fe₂ isProp large s nP fvs idxArgs n
  | 0 => rfl
  | j + 1 => by
    unfold checkStructFieldSortsIF
    simp only [henv, checkStructFieldSortsIF_congr ops henv]

private theorem checkBlockIdxSortsF_congr {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]
    (ops : (CheckerOps md) m) {fe₁ fe₂ : FEnv md} (henv : fe₁.env = fe₂.env)
    (p : BlockShape md) :
    ∀ xs, checkBlockIdxSortsF ops fe₁ p xs = checkBlockIdxSortsF ops fe₂ p xs
  | [] => rfl
  | (_, _) :: rest => by
    unfold checkBlockIdxSortsF
    simp only [checkStructFieldSortsIF_congr ops henv, checkBlockIdxSortsF_congr ops henv]

private theorem classStreamRecs_congr {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]
    (ops : (CheckerOps md) m) {fe₁ fe₂ : FEnv md}
    (hfind : fe₁.find? = fe₂.find?) (henv : fe₁.env = fe₂.env) :
    ∀ rcs, classStreamRecs ops fe₁ rcs = classStreamRecs ops fe₂ rcs
  | [] => rfl
  | _ :: rcs => by
    unfold classStreamRecs
    rw [checkConstantValF_congr ops hfind henv, classStreamRecs_congr ops hfind henv]

private theorem classFormerTy_congr {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]
    {fe₁ fe₂ : FEnv md} (hfind : fe₁.find? = fe₂.find?)
    (cvTas : List (ConstantVal md)) :
    (classFormerTy fe₁ cvTas : TargetMajor md → m (Expr md)) = classFormerTy fe₂ cvTas := by
  funext M; unfold classFormerTy; simp only [hfind]

private theorem classRecTyOk_congr {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]
    (ops : (CheckerOps md) m) {fe₁ fe₂ : FEnv md}
    (hfind : fe₁.find? = fe₂.find?) (henv : fe₁.env = fe₂.env)
    (g : ClassGen md) (k : Nat) (rc : RecShape md) (cvRi : ConstantVal md) (c : Nat) :
    classRecTyOk ops fe₁ g k rc cvRi c = classRecTyOk ops fe₂ g k rc cvRi c := by
  unfold classRecTyOk
  simp only [checkConstantValF_congr ops hfind henv, henv]

private theorem classRecTysOk_congr {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]
    (ops : (CheckerOps md) m) {fe₁ fe₂ : FEnv md}
    (hfind : fe₁.find? = fe₂.find?) (henv : fe₁.env = fe₂.env)
    (g : ClassGen md) (k : Nat) :
    ∀ rcs cvs cs,
      classRecTysOk ops fe₁ g k rcs cvs cs = classRecTysOk ops fe₂ g k rcs cvs cs
  | rc :: rcs, cvRi :: cvs, c :: cs => by
    unfold classRecTysOk
    rw [classRecTyOk_congr ops hfind henv, classRecTysOk_congr ops hfind henv]
  | [], [], [] => rfl
  | [], [], _ :: _ | [], _ :: _, _ | _ :: _, [], _ | _ :: _, _ :: _, [] => rfl

private theorem classRuleOk_congr {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]
    (ops : (CheckerOps md) m) {feTa feTb feRa feRb : FEnv md}
    (hTf : feTa.find? = feTb.find?) (hRf : feRa.find? = feRb.find?) (hRe : feRa.env = feRb.env)
    (cvR : ConstantVal md) (pw : PropWhen) (n : Nat) (gen : Expr md) :
    classRuleOk ops structWalkersC feTa feRa cvR pw n gen =
    classRuleOk ops structWalkersC feTb feRb cvR pw n gen := by
  unfold classRuleOk structWalkersC
  simp only [hRe, constsResolveFC_congr hTf, constsResolveFC_congr hRf]

private theorem classRulesOk_congr {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]
    (ops : (CheckerOps md) m) {feTa feTb feRa feRb : FEnv md}
    (hTf : feTa.find? = feTb.find?) (hRf : feRa.find? = feRb.find?) (hRe : feRa.env = feRb.env)
    (g : ClassGen md) (recOf : Nat → Option (Key md)) (cvR : ConstantVal md)
    (pw : PropWhen) (c : Nat) :
    ∀ xs,
      classRulesOk ops structWalkersC feTa feRa g recOf cvR pw c xs =
      classRulesOk ops structWalkersC feTb feRb g recOf cvR pw c xs
  | [] => rfl
  | x :: xs => by
    unfold classRulesOk
    simp only [classRuleOk_congr ops hTf hRf hRe, classRulesOk_congr ops hTf hRf hRe]

private theorem classRecsRulesOk_congr {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]
    (ops : (CheckerOps md) m) {feTa feTb feRa feRb : FEnv md}
    (hTf : feTa.find? = feTb.find?) (hRf : feRa.find? = feRb.find?) (hRe : feRa.env = feRb.env)
    (g : ClassGen md) (recOf : Nat → Option (Key md)) (pw : PropWhen) :
    ∀ cvs cs,
      classRecsRulesOk ops structWalkersC feTa feRa g recOf pw cvs cs =
      classRecsRulesOk ops structWalkersC feTb feRb g recOf pw cvs cs
  | cvG :: cvs, c :: cs => by
    unfold classRecsRulesOk
    rw [classRulesOk_congr ops hTf hRf hRe, classRecsRulesOk_congr ops hTf hRf hRe]
  | [], _ | _ :: _, [] => rfl

private theorem streamRuleAgree_congr {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]
    (ops : (CheckerOps md) m) {fe₁ fe₂ : FEnv md}
    (hfind : fe₁.find? = fe₂.find?) (henv : fe₁.env = fe₂.env)
    (recName ctorName : Key md) (lps : List LevelParam) (s g : Expr md) :
    streamRuleAgree ops fe₁ recName ctorName lps s g =
    streamRuleAgree ops fe₂ recName ctorName lps s g := by
  unfold streamRuleAgree
  have hcr : ∀ e : Expr md, Expr.constsResolveF fe₁ e = Expr.constsResolveF fe₂ e :=
    constsResolveF_congr hfind
  simp only [henv, hcr]

private theorem streamRulesCheck_congr {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]
    (ops : (CheckerOps md) m) {fe₁ fe₂ : FEnv md}
    (hfind : fe₁.find? = fe₂.find?) (henv : fe₁.env = fe₂.env)
    (recName : Key md) (lps : List LevelParam) (rP : Nat) :
    ∀ rs gs,
      streamRulesCheck ops fe₁ recName lps rP rs gs =
      streamRulesCheck ops fe₂ recName lps rP rs gs
  | r :: rs, g :: gs => by
    unfold streamRulesCheck
    rw [streamRuleAgree_congr ops hfind henv, streamRulesCheck_congr ops hfind henv]
  | [], [] => rfl
  | [], _ :: _ | _ :: _, [] => rfl

private theorem streamRecCheck_congr {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]
    (ops : (CheckerOps md) m) {fe₁ fe₂ : FEnv md}
    (hfind : fe₁.find? = fe₂.find?) (henv : fe₁.env = fe₂.env)
    (p : BlockShape md) (auxCount : Nat) (rc : RecShape md)
    (g : ConstantVal md × TargetMajor md × List (Expr md)) :
    streamRecCheck ops fe₁ p auxCount rc g = streamRecCheck ops fe₂ p auxCount rc g := by
  unfold streamRecCheck
  rw [streamRulesCheck_congr ops hfind henv]

private theorem streamRecsCheck_congr {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]
    (ops : (CheckerOps md) m) {fe₁ fe₂ : FEnv md}
    (hfind : fe₁.find? = fe₂.find?) (henv : fe₁.env = fe₂.env)
    (p : BlockShape md) (auxCount : Nat) :
    ∀ rcs gs,
      streamRecsCheck ops fe₁ p auxCount rcs gs =
      streamRecsCheck ops fe₂ p auxCount rcs gs
  | rc :: rcs, g :: gs => by
    unfold streamRecsCheck
    rw [streamRecCheck_congr ops hfind henv, streamRecsCheck_congr ops hfind henv]
  | [], [] => rfl
  | [], _ :: _ | _ :: _, [] => rfl

/-! ## Monad-combinator helpers for overlay-preserving `CheckCM` steps -/

private theorem bind_rel {α β : Type} {x₁ x₂ : CheckCM md α}
    {f₁ f₂ : α → CheckCM md β} {s : CState md} {R : β → β → Prop}
    (hx : x₁ s = x₂ s)
    (hf : ∀ a s₁, x₁ s = .ok (a, s₁) →
      (∀ err, f₁ a s₁ = .error err → f₂ a s₁ = .error err) ∧
      (∀ b₁ s', f₁ a s₁ = .ok (b₁, s') →
        ∃ b₂, f₂ a s₁ = .ok (b₂, s') ∧ R b₁ b₂)) :
    (∀ err, (x₁ >>= f₁) s = .error err → (x₂ >>= f₂) s = .error err) ∧
    (∀ b₁ s', (x₁ >>= f₁) s = .ok (b₁, s') →
      ∃ b₂, (x₂ >>= f₂) s = .ok (b₂, s') ∧ R b₁ b₂) := by
  simp only [bind, StateT.bind, Except.bind, ← hx]
  cases h : x₁ s with
  | error e =>
    exact ⟨fun _ he => he, fun _ _ hok => nomatch hok⟩
  | ok p =>
    exact hf p.1 p.2 h

private theorem bind_rel_hetero {α β : Type} {x₁ x₂ : CheckCM md α}
    {f₁ f₂ : α → CheckCM md β} {s : CState md} {Q : α → α → Prop} {R : β → β → Prop}
    (hx : (∀ err, x₁ s = .error err → x₂ s = .error err) ∧
          (∀ a₁ s₁, x₁ s = .ok (a₁, s₁) →
            ∃ a₂, x₂ s = .ok (a₂, s₁) ∧ Q a₁ a₂))
    (hf : ∀ a₁ a₂ s₁, Q a₁ a₂ →
      (∀ err, f₁ a₁ s₁ = .error err → f₂ a₂ s₁ = .error err) ∧
      (∀ b₁ s', f₁ a₁ s₁ = .ok (b₁, s') →
        ∃ b₂, f₂ a₂ s₁ = .ok (b₂, s') ∧ R b₁ b₂)) :
    (∀ err, (x₁ >>= f₁) s = .error err → (x₂ >>= f₂) s = .error err) ∧
    (∀ b₁ s', (x₁ >>= f₁) s = .ok (b₁, s') →
      ∃ b₂, (x₂ >>= f₂) s = .ok (b₂, s') ∧ R b₁ b₂) := by
  simp only [bind, StateT.bind, Except.bind]
  cases h : x₁ s with
  | error e =>
    have h2 := hx.1 e h
    rw [h2]
    exact ⟨fun _ he => he, fun _ _ hok => nomatch hok⟩
  | ok p =>
    obtain ⟨a₂, h2, hq⟩ := hx.2 p.1 p.2 h
    rw [h2]
    exact hf p.1 a₂ p.2 hq

private theorem if_rel {α : Type} {c₁ c₂ : Prop} [Decidable c₁] [Decidable c₂]
    {t₁ t₂ e₁ e₂ : CheckCM md α} {s : CState md} {R : α → α → Prop}
    (hc : c₁ ↔ c₂)
    (ht : c₁ → (∀ err, t₁ s = .error err → t₂ s = .error err) ∧
      (∀ a₁ s', t₁ s = .ok (a₁, s') → ∃ a₂, t₂ s = .ok (a₂, s') ∧ R a₁ a₂))
    (he : ¬c₁ → (∀ err, e₁ s = .error err → e₂ s = .error err) ∧
      (∀ a₁ s', e₁ s = .ok (a₁, s') → ∃ a₂, e₂ s = .ok (a₂, s') ∧ R a₁ a₂)) :
    (∀ err, (if c₁ then t₁ else e₁) s = .error err → (if c₂ then t₂ else e₂) s = .error err) ∧
    (∀ a₁ s', (if c₁ then t₁ else e₁) s = .ok (a₁, s') →
      ∃ a₂, (if c₂ then t₂ else e₂) s = .ok (a₂, s') ∧ R a₁ a₂) := by
  by_cases h : c₁
  · have h2 := hc.mp h; simp only [h, h2, ↓reduceIte]; exact ht h
  · have h2 : ¬c₂ := fun x => h (hc.mpr x); simp only [h, h2, ↓reduceIte]; exact he h

private theorem throw_bind_rel {α β : Type} (e : CheckError md)
    (f₁ f₂ : α → CheckCM md β) (s : CState md) (R : β → β → Prop) :
    (∀ err, (throw e >>= f₁) s = .error err → (throw e >>= f₂) s = .error err) ∧
    (∀ b₁ s', (throw e >>= f₁) s = .ok (b₁, s') →
      ∃ b₂, (throw e >>= f₂) s = .ok (b₂, s') ∧ R b₁ b₂) := by
  simp only [throw, throwThe, bind, StateT.bind, Except.bind]
  exact ⟨fun _ h => h, fun _ _ h => nomatch h⟩

private theorem pure_rel {α : Type} {a₁ a₂ : α} {s : CState md} {R : α → α → Prop}
    (hr : R a₁ a₂) :
    (∀ err, (pure a₁ : CheckCM md α) s = .error err → (pure a₂ : CheckCM md α) s = .error err) ∧
    (∀ b₁ s', (pure a₁ : CheckCM md α) s = .ok (b₁, s') →
      ∃ b₂, (pure a₂ : CheckCM md α) s = .ok (b₂, s') ∧ R b₁ b₂) := by
  refine ⟨(fun _ he => nomatch he), fun b₁ s' hok => ?_⟩
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hok
  obtain ⟨rfl, rfl⟩ := hok
  exact ⟨a₂, rfl, hr⟩

/-! ## Overlay-preserving block stages -/

private theorem checkBlockIndsF_overlay {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (h : FEnv.OverlayEquiv fe₁ fe₂) (p : BlockParts md) (isRec : Bool) (s : CState md) :
    (∀ err, checkBlockIndsF (blockOpsC mode fe₁) fe₁ p isRec s = .error err →
      checkBlockIndsF (blockOpsC mode fe₂) fe₂ p isRec s = .error err) ∧
    (∀ r₁ s', checkBlockIndsF (blockOpsC mode fe₁) fe₁ p isRec s = .ok (r₁, s') →
      ∃ r₂, checkBlockIndsF (blockOpsC mode fe₂) fe₂ p isRec s = .ok (r₂, s') ∧
        FEnv.OverlayEquiv r₁.1 r₂.1 ∧ r₁.2.1 = r₂.2.1 ∧ r₁.2.2 = r₂.2.2) := by
  unfold checkBlockIndsF
  have hops : blockOpsC mode fe₁ = blockOpsC mode fe₂ := blockOpsC_congr h.find?
  cases p.members with
  | nil => exact ⟨fun _ he => he, fun _ _ hok => nomatch hok⟩
  | cons ms0 rest =>
    rw [← hops]
    refine bind_rel (by rw [checkBlockTeleF_congr (blockOpsC mode fe₁) h.find? h.1])
      fun ⟨cvTa0, s0⟩ s₁ _ => ?_
    refine bind_rel (by rw [checkBlockTelesF_congr (blockOpsC mode fe₁) h.find? h.1])
      fun cvs s₂ _ => ?_
    refine bind_rel (by rw [checkBlockAgreeF_congr (blockOpsC mode fe₁) h.1])
      fun _ s₃ _ => ?_
    exact pure_rel ⟨OverlayEquiv.consBlockIndsF _ isRec _ 0 h, rfl, rfl⟩

private theorem genRecCheck_overlay {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (h : FEnv.OverlayEquiv fe₁ fe₂) (p : BlockShape md)
    (nestedBit singleCtorSub : Bool) (params : List (Expr md)) (tbl : List (NestCtorNf md))
    (rd : ClassRead md) (Ms : List (TargetMajor md)) (auxList : List (AuxClassEntry md))
    (cvTas : List (ConstantVal md)) (block : List (ConstantInfo md)) (s : CState md) :
    (∀ err, genRecCheck (blockShadowC mode) fe₁ p nestedBit singleCtorSub params tbl
        rd Ms auxList cvTas block s = .error err →
      genRecCheck (blockShadowC mode) fe₂ p nestedBit singleCtorSub params tbl
        rd Ms auxList cvTas block s = .error err) ∧
    (∀ r₁ s', genRecCheck (blockShadowC mode) fe₁ p nestedBit singleCtorSub params tbl
        rd Ms auxList cvTas block s = .ok (r₁, s') →
      ∃ r₂, genRecCheck (blockShadowC mode) fe₂ p nestedBit singleCtorSub params tbl
        rd Ms auxList cvTas block s = .ok (r₂, s') ∧
        r₁.1 = r₂.1 ∧ FEnv.OverlayEquiv r₁.2.1 r₂.2.1 ∧ r₁.2.2 = r₂.2.2) := by
  unfold genRecCheck
  dsimp only [blockShadowC]
  have hops : blockOpsC mode fe₁ = blockOpsC mode fe₂ := blockOpsC_congr h.find?
  rw [← hops]
  refine bind_rel rfl fun _ s₁ _ => ?_
  refine bind_rel (by rw [classStreamRecs_congr (blockOpsC mode fe₁) h.find? h.1]) fun cvRis s₂ _ => ?_
  refine if_rel Iff.rfl (fun _ => ?_) (fun _ => throw_bind_rel _ _ _ _ _)
  refine if_rel Iff.rfl (fun _ => ?_) (fun _ => by
    by_cases hl : p.large = true
    · simp only [hl]; exact throw_bind_rel _ _ _ _ _
    · simp only [hl]; exact throw_bind_rel _ _ _ _ _)
  rw [← h.1]
  refine bind_rel rfl fun Ms' s₃ _ => ?_
  refine bind_rel rfl fun ctors s₄ _ => ?_
  refine if_rel Iff.rfl (fun _ => ?_) (fun _ => throw_bind_rel _ _ _ _ _)
  refine bind_rel (by rw [classFormerTy_congr h.find?]) fun formerTysC s₅ _ => ?_
  refine bind_rel rfl fun pre s₆ _ => ?_
  refine bind_rel (by rw [classRecTysOk_congr (blockOpsC mode fe₁) h.find? h.1]) fun cvGs s₇ _ => ?_
  have hFeR : FEnv.OverlayEquiv (classFeR p Ms' cvGs rd.recCls fe₁)
      (classFeR p Ms' cvGs rd.recCls fe₂) :=
    OverlayEquiv.consBlockRecsBareF p 0 _ h
  have hopsR : blockOpsC mode (classFeR p Ms' cvGs rd.recCls fe₁) =
      blockOpsC mode (classFeR p Ms' cvGs rd.recCls fe₂) :=
    blockOpsC_congr hFeR.find?
  refine bind_rel rfl fun _ s₈ _ => ?_
  refine bind_rel (by
      rw [← hopsR, classRecsRulesOk_congr (blockOpsC mode (classFeR p Ms' cvGs rd.recCls fe₁))
        h.find? hFeR.find? hFeR.1]) fun out s₉ _ => ?_
  refine bind_rel rfl fun _ s₁₀ _ => ?_
  exact pure_rel ⟨rfl, hFeR, rfl⟩

private theorem checkStructProjTableF_overlay {fe₁ fe₂ : FEnv md}
    (h : FEnv.OverlayEquiv fe₁ fe₂) (T C : Key md) (lps : List LevelParam)
    (nP nF : Nat) (resSort : Level) (guards : List Level) (off : Nat)
    (cvCa : ConstantVal md) (s : CState md) :
    (∀ err, checkStructProjTableF (m := CheckCM md) structWalkersC T C lps nP nF resSort guards off cvCa fe₁ s =
        .error err →
      checkStructProjTableF (m := CheckCM md) structWalkersC T C lps nP nF resSort guards off cvCa fe₂ s =
        .error err) ∧
    (∀ fe₁' s', checkStructProjTableF (m := CheckCM md) structWalkersC T C lps nP nF resSort guards off cvCa fe₁ s =
        .ok (fe₁', s') →
      ∃ fe₂', checkStructProjTableF (m := CheckCM md) structWalkersC T C lps nP nF resSort guards off cvCa fe₂ s =
        .ok (fe₂', s') ∧ FEnv.OverlayEquiv fe₁' fe₂') := by
  unfold checkStructProjTableF structWalkersC
  refine bind_rel rfl fun bodies s₁ _ => ?_
  dsimp only
  refine if_rel (by rw [constsResolveFC_congr h.find?]) (fun _ => ?_)
    (fun _ => throw_bind_rel _ _ _ _ _)
  refine if_rel (by rw [h.find?]) (fun _ => ?_) (fun _ => throw_bind_rel _ _ _ _ _)
  refine if_rel (by rw [h.find?]) (fun _ => ?_) (fun _ => throw_bind_rel _ _ _ _ _)
  exact pure_rel (h.push _)

private theorem checkBlockTablesF_overlay (p : BlockShape md) :
    ∀ (xs : List (MemberShape md × List (ConstantVal md × Nat) × List (List Level)))
      {fe₁ fe₂ : FEnv md} (s : CState md),
      FEnv.OverlayEquiv fe₁ fe₂ →
      (∀ err, checkBlockTablesF (m := CheckCM md) structWalkersC p xs fe₁ s = .error err →
        checkBlockTablesF (m := CheckCM md) structWalkersC p xs fe₂ s = .error err) ∧
      (∀ fe₁' s', checkBlockTablesF (m := CheckCM md) structWalkersC p xs fe₁ s = .ok (fe₁', s') →
        ∃ fe₂', checkBlockTablesF (m := CheckCM md) structWalkersC p xs fe₂ s = .ok (fe₂', s') ∧
          FEnv.OverlayEquiv fe₁' fe₂')
  | [], _, _, _, h => pure_rel h
  | (ms, ctorsA, sortss) :: rest, fe₁, fe₂, s, h => by
    unfold checkBlockTablesF
    refine bind_rel_hetero (Q := FEnv.OverlayEquiv) ?_ (fun fe₁' fe₂' s₁ h' =>
      checkBlockTablesF_overlay p rest s₁ h')
    cases ctorsA with
    | cons cA tailC =>
      cases tailC with
      | nil =>
        cases sortss with
        | cons sorts tailS =>
          cases tailS with
          | nil =>
            by_cases hIdx : (ms.nIdx == 0) = true
            · simp only [hIdx]
              exact checkStructProjTableF_overlay h ms.cvT.name cA.1.name p.lps p.nP cA.2
                p.resSort (structProjGuards cA.1.type p.nP cA.2 sorts) 1 cA.1 s
            · simp only [hIdx]; exact pure_rel h
          | cons _ _ => exact pure_rel h
        | nil => exact pure_rel h
      | cons _ _ => exact pure_rel h
    | nil => exact pure_rel h

/-! ## `checkBlockPassS`, `checkBlockTailC`, and `checkBlockS` overlay invariance -/

/-- Equivalence of `BlockPass` results modulo `OverlayEquiv` on the formers' `FEnv`. -/
def BlockPassOverlayEquiv (q₁ q₂ : BlockPass md (FEnv md)) : Prop :=
  FEnv.OverlayEquiv q₁.env₁ q₂.env₁ ∧
  q₁.cvTas = q₂.cvTas ∧ q₁.p = q₂.p ∧ q₁.ctorsAs = q₂.ctorsAs ∧
  q₁.sortsss = q₂.sortsss ∧ q₁.singleCtorSub = q₂.singleCtorSub ∧
  q₁.kinds = q₂.kinds ∧ q₁.nfs = q₂.nfs ∧ q₁.params = q₂.params ∧
  q₁.rd = q₂.rd ∧ q₁.cls = q₂.cls ∧ q₁.auxList = q₂.auxList ∧ q₁.tbl = q₂.tbl

/-- `checkBlockPassS` agrees identically on overlay-equivalent `FEnv`s. -/
theorem checkBlockPassS_overlay {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (h : FEnv.OverlayEquiv fe₁ fe₂) (p₀ : BlockParts md) (isRec : Bool) (s : CState md) :
    (∀ err, checkBlockPassS mode fe₁ p₀ isRec s = .error err →
      checkBlockPassS mode fe₂ p₀ isRec s = .error err) ∧
    (∀ q₁ s', checkBlockPassS mode fe₁ p₀ isRec s = .ok (q₁, s') →
      ∃ q₂, checkBlockPassS mode fe₂ p₀ isRec s = .ok (q₂, s') ∧
        BlockPassOverlayEquiv q₁ q₂) := by
  unfold checkBlockPassS
  refine bind_rel_hetero
    (Q := fun r₁ r₂ => FEnv.OverlayEquiv r₁.1 r₂.1 ∧ r₁.2.1 = r₂.2.1 ∧ r₁.2.2 = r₂.2.2)
    (checkBlockIndsF_overlay (mode := mode) h p₀ isRec s) ?_
  intro ⟨fe₁a, cvTas₁, p₁a⟩ ⟨fe₁b, cvTas₂, p₁b⟩ s₁ ⟨h1, hcv, hp1⟩
  subst hcv; subst hp1
  dsimp only
  refine if_rel (by rw [newConstsWFC_overlay h h1]) (fun _ => ?_)
    (fun _ => throw_bind_rel _ _ _ _ _)
  refine bind_rel rfl fun _ s₂ _ => ?_
  have hops₁ : blockOpsC mode fe₁a = blockOpsC mode fe₁b := blockOpsC_congr h1.find?
  rw [← hops₁]
  refine bind_rel (by
      rw [checkBlockCtorsF_congr (blockOpsC mode fe₁a) h.find? h1.find? h1.1])
    fun ⟨ctorsAs, sortsss, singleCtorSub⟩ s₃ _ => ?_
  refine bind_rel (by rw [h1.find?]) fun ⟨ctx, holes⟩ s₄ _ => ?_
  refine bind_rel (by rw [checkBlockClasses_congr (blockOpsC mode fe₁a) h1.find? h1.1])
    fun ⟨rd, Ms, auxList⟩ s₅ _ => ?_
  refine bind_rel (by rw [h1.1, h1.find?]) fun ⟨kinds, nfs, pos⟩ s₆ _ => ?_
  refine bind_rel (by rw [h1.1]) fun st s₇ _ => ?_
  exact pure_rel ⟨h1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `checkBlockTailC` agrees identically on overlay-equivalent `FEnv`s and `BlockPass`es. -/
theorem checkBlockTailC_overlay {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    {q₁ q₂ : BlockPass md (FEnv md)}
    (h : FEnv.OverlayEquiv fe₁ fe₂) (hq : BlockPassOverlayEquiv q₁ q₂)
    (block : List (ConstantInfo md)) (s : CState md) :
    (∀ err, checkBlockTailC mode block fe₁ q₁ s = .error err →
      checkBlockTailC mode block fe₂ q₂ s = .error err) ∧
    (∀ fe₁' s', checkBlockTailC mode block fe₁ q₁ s = .ok (fe₁', s') →
      ∃ fe₂', checkBlockTailC mode block fe₂ q₂ s = .ok (fe₂', s') ∧
        FEnv.OverlayEquiv fe₁' fe₂') := by
  rcases q₁ with ⟨env₁a, cvTas, p, ctorsAs, sortsss, singleCtorSub, kinds, nfs, params, rd, cls, auxList, tbl⟩
  rcases q₂ with ⟨env₁b, cvTas', p', ctorsAs', sortsss', singleCtorSub', kinds', nfs', params', rd', cls', auxList', tbl'⟩
  rcases hq with ⟨h1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold checkBlockTailC
  dsimp only
  have hops₁ : blockOpsC mode env₁a = blockOpsC mode env₁b := blockOpsC_congr h1.find?
  rw [← hops₁]
  refine bind_rel (by rw [checkBlockIdxSortsF_congr (blockOpsC mode env₁a) h1.1]) fun _ s₁ _ => ?_
  have h2 : FEnv.OverlayEquiv (consBlockCtorsF p.nP ctorsAs env₁a)
      (consBlockCtorsF p.nP ctorsAs env₁b) :=
    OverlayEquiv.consBlockCtorsF p.nP ctorsAs h1
  refine if_rel (by rw [newConstsWFC_overlay h1 h2]) (fun _ => ?_)
    (fun _ => throw_bind_rel _ _ _ _ _)
  refine bind_rel rfl fun _ s₂ _ => ?_
  refine bind_rel_hetero
    (Q := fun r₁ r₂ => r₁.1 = r₂.1 ∧ FEnv.OverlayEquiv r₁.2.1 r₂.2.1 ∧ r₁.2.2 = r₂.2.2)
    (genRecCheck_overlay (mode := mode) h2 p.toBlockShape
      (blockNestedBit p.toBlockShape kinds) singleCtorSub params tbl.toList
      rd cls auxList cvTas block s₂) ?_
  intro ⟨out, feRa, cvRis⟩ ⟨out', feRb, cvRis'⟩ s₃ ⟨hout, hFeR, hcv⟩
  subst hout; subst hcv
  have hopsR : blockOpsC mode feRa = blockOpsC mode feRb := blockOpsC_congr hFeR.find?
  rw [← hopsR]
  refine bind_rel (by rw [streamRecsCheck_congr (blockOpsC mode feRa) hFeR.find? hFeR.1])
    fun _ s₄ _ => ?_
  refine bind_rel rfl fun _ s₅ _ => ?_
  have hRecInfos :
      blockRecInfosT (consBlockCtorsF p.nP ctorsAs env₁a).find?
        (structWalkersC.resolve (consBlockCtorsF p.nP ctorsAs env₁a)) p.toBlockShape 0 out =
      blockRecInfosT (consBlockCtorsF p.nP ctorsAs env₁b).find?
        (structWalkersC.resolve (consBlockCtorsF p.nP ctorsAs env₁b)) p.toBlockShape 0 out := by
    have hRes : structWalkersC.resolve (consBlockCtorsF p.nP ctorsAs env₁a) =
        structWalkersC.resolve (consBlockCtorsF p.nP ctorsAs env₁b) :=
      constsResolveFC_congr h2.find?
    rw [h2.find?, hRes]
  rw [hRecInfos]
  let recInfos := blockRecInfosT (consBlockCtorsF p.nP ctorsAs env₁b).find?
    (structWalkersC.resolve (consBlockCtorsF p.nP ctorsAs env₁b)) p.toBlockShape 0 out
  have h3 : FEnv.OverlayEquiv (FEnv.pushAll recInfos (consBlockCtorsF p.nP ctorsAs env₁a))
      (FEnv.pushAll recInfos (consBlockCtorsF p.nP ctorsAs env₁b)) :=
    OverlayEquiv.pushAll recInfos h2
  refine if_rel (by rw [newNamesFreshC_overlay h h3]) (fun _ => ?_)
    (fun _ => throw_bind_rel _ _ _ _ _)
  refine bind_rel_hetero (Q := FEnv.OverlayEquiv)
    (checkBlockTablesF_overlay p.toBlockShape (p.members.zip (ctorsAs.zip sortsss)) s₅ h3)
    fun fe₁' fe₂' s₆ h' => ?_
  refine if_rel (by rw [newConstsWFC_overlay h2 h']) (fun _ => ?_)
    (fun _ => throw_bind_rel _ _ _ _ _)
  exact pure_rel h'

/-- **`checkBlockS` overlay invariance**: running `checkBlockS` on any two
`OverlayEquiv` environments yields the exact same error, or the exact same
`CState`, `newConstsC`, and overlay-equivalent resulting `FEnv`s. -/
theorem checkBlockS_overlay {mode : CheckMode} {fe₁ fe₂ : FEnv md}
    (h : FEnv.OverlayEquiv fe₁ fe₂)
    (block : List (ConstantInfo md)) (p₀ : BlockParts md) (s : CState md) :
    (∀ err, checkBlockS mode fe₁ block p₀ s = .error err →
      checkBlockS mode fe₂ block p₀ s = .error err) ∧
    (∀ fe₁' s', checkBlockS mode fe₁ block p₀ s = .ok (fe₁', s') →
      ∃ fe₂', checkBlockS mode fe₂ block p₀ s = .ok (fe₂', s') ∧
        FEnv.OverlayEquiv fe₁' fe₂' ∧
        newConstsC fe₁ fe₁' = newConstsC fe₂ fe₂') := by
  unfold checkBlockS
  dsimp only
  refine if_rel Iff.rfl (fun _ => ?_) (fun _ => throw_bind_rel _ _ _ _ _)
  refine if_rel Iff.rfl (fun _ => ?_) (fun _ => throw_bind_rel _ _ _ _ _)
  refine bind_rel rfl fun _ s₁ _ => ?_
  refine bind_rel_hetero (Q := BlockPassOverlayEquiv)
    (checkBlockPassS_overlay h p₀ (blockRawRec p₀) s₁) fun q₁ q₂ s₂ hq => ?_
  have ht := checkBlockTailC_overlay (mode := mode) h hq block s₂
  refine ⟨ht.1, fun fe₁' s' hok => ?_⟩
  obtain ⟨fe₂', h2, h'⟩ := ht.2 fe₁' s' hok
  exact ⟨fe₂', h2, h', newConstsC_overlay h h'⟩

/-- Running `checkBlockS` on `fe.withEmptyOverlay cap` (zero-copy overlay mode)
agrees identically with running `checkBlockS` on `fe` (whenever `fe.overlay = none`). -/
theorem checkBlockS_withOverlay {mode : CheckMode} {fe : FEnv md}
    (hov : fe.overlay = none)
    (block : List (ConstantInfo md)) (p₀ : BlockParts md) (s : CState md)
    (cap : Nat := 32) :
    (∀ err, checkBlockS mode fe block p₀ s = .error err →
      checkBlockS mode (fe.withEmptyOverlay cap) block p₀ s = .error err) ∧
    (∀ fe' s', checkBlockS mode fe block p₀ s = .ok (fe', s') →
      ∃ feOv', checkBlockS mode (fe.withEmptyOverlay cap) block p₀ s = .ok (feOv', s') ∧
        FEnv.OverlayEquiv fe' feOv' ∧
        newConstsC fe fe' = newConstsC (fe.withEmptyOverlay cap) feOv') :=
  checkBlockS_overlay (FEnv.OverlayEquiv.withEmptyOverlay hov cap) block p₀ s

/-- Converse direction of `checkBlockS_withOverlay`: an outcome from running
`checkBlockS` on `fe.withEmptyOverlay cap` produces the exact same error, or
the exact same `newConstsC` and `CState` on `fe`. -/
theorem checkBlockS_of_withOverlay {mode : CheckMode} {fe : FEnv md}
    (hov : fe.overlay = none)
    (block : List (ConstantInfo md)) (p₀ : BlockParts md) (s : CState md)
    (cap : Nat := 32) :
    (∀ err, checkBlockS mode (fe.withEmptyOverlay cap) block p₀ s = .error err →
      checkBlockS mode fe block p₀ s = .error err) ∧
    (∀ feOv' s', checkBlockS mode (fe.withEmptyOverlay cap) block p₀ s = .ok (feOv', s') →
      ∃ fe', checkBlockS mode fe block p₀ s = .ok (fe', s') ∧
        FEnv.OverlayEquiv fe' feOv' ∧
        newConstsC fe fe' = newConstsC (fe.withEmptyOverlay cap) feOv') := by
  have h := checkBlockS_overlay (mode := mode)
    (FEnv.OverlayEquiv.withEmptyOverlay hov cap).symm block p₀ s
  refine ⟨h.1, fun feOv' s' hok => ?_⟩
  obtain ⟨fe', hfe', hEq, hNew⟩ := h.2 feOv' s' hok
  exact ⟨fe', hfe', hEq.symm, hNew.symm⟩

/-- Exact `Except` equality on `(newConstsC, CState)` between running
`checkBlockS` on `fe.withEmptyOverlay cap` and running `checkBlockS` on `fe`. -/
theorem checkBlockS_withOverlay_eq_newConsts {mode : CheckMode} {fe : FEnv md}
    (hov : fe.overlay = none)
    (block : List (ConstantInfo md)) (p₀ : BlockParts md) (s : CState md)
    (cap : Nat := 32) :
    (checkBlockS mode (fe.withEmptyOverlay cap) block p₀ s).map
      (fun p => (newConstsC (fe.withEmptyOverlay cap) p.1, p.2)) =
    (checkBlockS mode fe block p₀ s).map
      (fun p => (newConstsC fe p.1, p.2)) := by
  have h := checkBlockS_withOverlay (mode := mode) hov block p₀ s cap
  cases hrun : checkBlockS mode fe block p₀ s with
  | error err =>
    rw [h.1 err hrun]; rfl
  | ok p =>
    obtain ⟨feOv', h2, _, hNew⟩ := h.2 p.1 p.2 hrun
    rw [h2]
    simp only [Except.map, hNew]

end Ix.Kernel.Cached
