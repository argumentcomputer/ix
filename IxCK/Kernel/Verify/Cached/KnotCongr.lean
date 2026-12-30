module

public import IxCK.Kernel.Cached.ParsedC

public section

/-!
# The knot reads the index only through `find?`

`FEnv` carries three fields, but the cached core only ever asks it
questions through `FEnv.find?`: every guard, every stored-constant
read and every rule lookup below goes through that one function.  This
file proves it, one congruence lemma per `fe`-taking function of
`IxCK/Kernel/FEnv.lean` and `IxCK/Kernel/Cached/*` reachable from the
knot's bodies, bottom-up, landing on `coreKnotI_congr`.

The consumer is the re-check at a task-#108 prefix view:
`feFinal.restrictTo k` and `mkFEnv env` for the environment `env` of
the first `k` constants have the same `find?`, so `coreKnotI_congr`
says they run the *same* core — and the simulation stated at
`mkFEnv env` therefore covers a run at the prefix view.
`sharedOpsC_congr` and `opSIxC_congr` carry that to the two operation
records the drivers hand out.
-/

namespace Ix.Kernel.Cached

variable {mode : CheckMode} {fe₁ fe₂ : FEnv md}

/-! ## The environment-index guards (`IxCK/Kernel/FEnv.lean`) -/

/-- `FEnv.findProj?` reads `fe` only through `find?`. -/
theorem findProj?_congr (hfe : fe₁.find? = fe₂.find?) :
    fe₁.findProj? = fe₂.findProj? := by
  funext T i; unfold FEnv.findProj?; simp only [hfe]

/-- `FEnv.towerSlotsAllF` reads `fe` only through `find?`. -/
theorem towerSlotsAllF_congr (hfe : fe₁.find? = fe₂.find?) :
    fe₁.towerSlotsAllF = fe₂.towerSlotsAllF := by
  funext T nF; unfold FEnv.towerSlotsAllF; simp only [findProj?_congr hfe]

/-- `FEnv.andRescueSlotsF` reads `fe` only through `find?`. -/
theorem andRescueSlotsF_congr (hfe : fe₁.find? = fe₂.find?) :
    fe₁.andRescueSlotsF = fe₂.andRescueSlotsF := by
  funext ctor nP ust; unfold FEnv.andRescueSlotsF
  simp only [findProj?_congr hfe]

/-- `FEnv.recSlotsAllF` reads `fe` only through `find?`. -/
theorem recSlotsAllF_congr (hfe : fe₁.find? = fe₂.find?) :
    fe₁.recSlotsAllF = fe₂.recSlotsAllF := by
  funext T nF; unfold FEnv.recSlotsAllF; simp only [hfe]

/-- `natLitSupportedF` reads `fe` only through `find?`. -/
theorem natLitSupportedF_congr (hfe : fe₁.find? = fe₂.find?) :
    natLitSupportedF fe₁ = natLitSupportedF fe₂ := by
  unfold natLitSupportedF; simp only [hfe]

/-- `strLitSupportedF` reads `fe` only through `find?`. -/
theorem strLitSupportedF_congr (hfe : fe₁.find? = fe₂.find?) :
    strLitSupportedF fe₁ = strLitSupportedF fe₂ := by
  unfold strLitSupportedF; simp only [hfe, natLitSupportedF_congr hfe]

/-- `natOpGuardF` reads `fe` only through `find?`. -/
theorem natOpGuardF_congr (hfe : fe₁.find? = fe₂.find?) :
    natOpGuardF fe₁ = natOpGuardF fe₂ := by
  funext c; unfold natOpGuardF; simp only [hfe, natLitSupportedF_congr hfe]

/-- `natOpStoredF` reads `fe` only through `find?`. -/
theorem natOpStoredF_congr (hfe : fe₁.find? = fe₂.find?) :
    natOpStoredF fe₁ = natOpStoredF fe₂ := by
  funext c; unfold natOpStoredF; simp only [hfe]

/-! ## The cached guards and stored-constant reads
(`IxCK/Kernel/Cached/StateC.lean`) -/

/-- `isUnitLikeTyC` reads `fe` only through `find?`. -/
theorem isUnitLikeTyC_congr (hfe : fe₁.find? = fe₂.find?) :
    isUnitLikeTyC fe₁ = isUnitLikeTyC fe₂ := by
  funext e; unfold isUnitLikeTyC; simp only [hfe]

/-- `isCtorAppC` reads `fe` only through `find?`. -/
theorem isCtorAppC_congr (hfe : fe₁.find? = fe₂.find?) :
    isCtorAppC fe₁ = isCtorAppC fe₂ := by
  funext e; unfold isCtorAppC; simp only [hfe]

/-- `headHintC` reads `fe` only through `find?`. -/
theorem headHintC_congr (hfe : fe₁.find? = fe₂.find?) :
    headHintC fe₁ = headHintC fe₂ := by
  funext e; unfold headHintC; simp only [hfe]

/-- `unfoldableHeadC` reads `fe` only through `find?`. -/
theorem unfoldableHeadC_congr (hfe : fe₁.find? = fe₂.find?) :
    unfoldableHeadC fe₁ = unfoldableHeadC fe₂ := by
  funext e; unfold unfoldableHeadC; simp only [hfe]

/-- `etaCtorShapeC` reads `fe` only through `find?`. -/
theorem etaCtorShapeC_congr (hfe : fe₁.find? = fe₂.find?) :
    etaCtorShapeC fe₁ = etaCtorShapeC fe₂ := by
  funext e; unfold etaCtorShapeC; simp only [hfe]

/-- `constTyAtM` reads `fe` only through `find?`. -/
theorem constTyAtM_congr (hfe : fe₁.find? = fe₂.find?) :
    constTyAtM fe₁ = constTyAtM fe₂ := by
  funext nI n us; unfold constTyAtM; simp only [hfe]

/-- `constValAtM` reads `fe` only through `find?`. -/
theorem constValAtM_congr (hfe : fe₁.find? = fe₂.find?) :
    constValAtM fe₁ = constValAtM fe₂ := by
  funext nI n us; unfold constValAtM; simp only [hfe]

/-- `ruleRhsAtM` reads `fe` only through `find?`. -/
theorem ruleRhsAtM_congr (hfe : fe₁.find? = fe₂.find?) :
    ruleRhsAtM fe₁ = ruleRhsAtM fe₂ := by
  funext cI jI c j us; unfold ruleRhsAtM; simp only [hfe]

/-- The walk's plain descent reads `fe` only through `find?`. -/
theorem constsResolveFP_congr (hfe : fe₁.find? = fe₂.find?) : ∀ e : Expr md,
    constsResolveFP fe₁ e = constsResolveFP fe₂ e := by
  intro e
  induction e with
  | bvar i => rw [constsResolveFP, constsResolveFP]
  | sort u => rw [constsResolveFP, constsResolveFP]
  | lit l => cases l <;> simp only [constsResolveFP, hfe]
  | const n us => simp only [constsResolveFP, hfe]
  | fvar idx ty iht => simp only [constsResolveFP, iht]
  | app f a ihf iha => simp only [constsResolveFP, ihf, iha]
  | lam ty body m iht ihb => simp only [constsResolveFP, iht, ihb]
  | forallE ty body m iht ihb => simp only [constsResolveFP, iht, ihb]
  | letE ty val body _ iht ihv ihb => simp only [constsResolveFP, iht, ihv, ihb]
  | proj sn i sub ih => simp only [constsResolveFP, hfe, ih]

/-- `constsResolveFC` reads `fe` only through `find?`. -/
theorem constsResolveFC_congr (hfe : fe₁.find? = fe₂.find?) :
    constsResolveFC fe₁ = constsResolveFC fe₂ := by
  funext e
  unfold constsResolveFC
  rw [Expr.resBool_eq, Expr.resBool_eq]
  exact constsResolveFP_congr hfe e

/-! ## The core's readers (`IxCK/Kernel/Cached/CoreC.lean`)

Each lemma equates the two partial applications at everything up to
and including `fe`, so `simp only [f_congr hfe]` rewrites a call site
inside a larger body.  A few of these functions only *thread* `fe`;
their hypothesis is still taken, because it is what pins the two
indices when the lemma is used as a rewrite rule.
-/

/-- `unfoldInfoC` reads `fe` only through `find?`. -/
theorem unfoldInfoC_congr (hfe : fe₁.find? = fe₂.find?) :
    unfoldInfoC fe₁ = unfoldInfoC fe₂ := by
  funext e; unfold unfoldInfoC; simp only [hfe]

/-- `unfoldDefinitionI` reads `fe` only through `find?`. -/
theorem unfoldDefinitionI_congr (hfe : fe₁.find? = fe₂.find?) :
    unfoldDefinitionI fe₁ = unfoldDefinitionI fe₂ := by
  funext e; unfold unfoldDefinitionI; simp only [unfoldInfoC_congr hfe]

/-- `litToCtorIfNatI` reads `fe` only through `find?`. -/
theorem litToCtorIfNatI_congr (hfe : fe₁.find? = fe₂.find?) :
    litToCtorIfNatI fe₁ = litToCtorIfNatI fe₂ := by
  funext e; unfold litToCtorIfNatI; simp only [natLitSupportedF_congr hfe]

/-- `reduceNatI` reads `fe` only through `find?`. -/
theorem reduceNatI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    reduceNatI r fe₁ = reduceNatI r fe₂ := by
  funext depth e; unfold reduceNatI
  simp only [natLitSupportedF_congr hfe, natOpStoredF_congr hfe]

/-- `iotaCertsIAux` only threads `fe`. -/
theorem iotaCertsIAux_congr (_hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    iotaCertsIAux r fe₁ = iotaCertsIAux r fe₂ := by
  funext depth lic ty acc args
  induction ty, acc, args using iotaCertsIAux.induct (lic := lic) with
  | case1 ty acc => rw [iotaCertsIAux.eq_def, iotaCertsIAux.eq_def]
  | case2 acc arg rest dom body mb h ih =>
    rw [iotaCertsIAux.eq_def, iotaCertsIAux.eq_def]; simp only [h, ih]
  | case3 acc arg rest dom body mb h ih =>
    rw [iotaCertsIAux.eq_def, iotaCertsIAux.eq_def]; simp only [h, ih]
  | case4 arg rest i => rw [iotaCertsIAux.eq_def, iotaCertsIAux.eq_def]
  | case5 arg rest i head tail ih =>
    rw [iotaCertsIAux.eq_def, iotaCertsIAux.eq_def]; simp only [ih]
  | case6 ty acc arg rest h₁ h₂ =>
    rw [iotaCertsIAux.eq_def, iotaCertsIAux.eq_def]
    cases ty with
    | forallE d b m => exact (h₁ _ _ _ rfl).elim
    | bvar i => exact (h₂ _ rfl).elim
    | _ => rfl

/-- `iotaCertsI` only threads `fe`. -/
theorem iotaCertsI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    iotaCertsI r fe₁ = iotaCertsI r fe₂ := by
  funext depth lic ty args; unfold iotaCertsI
  simp only [iotaCertsIAux_congr hfe]

/-- `defEqListI` only threads `fe`. -/
theorem defEqListI_congr (_hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    defEqListI r fe₁ = defEqListI r fe₂ := by
  funext depth as bs
  induction as generalizing bs with
  | nil => cases bs <;> rfl
  | cons a as ih =>
    cases bs with
    | nil => rfl
    | cons b bs => simp only [defEqListI, ih]

/-- `iotaIndexOkI` only threads `fe`. -/
theorem iotaIndexOkI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    iotaIndexOkI r fe₁ = iotaIndexOkI r fe₂ := by
  funext depth mI rP cnP tyCtor margs idx; unfold iotaIndexOkI
  simp only [defEqListI_congr hfe]

/-- `defeqSpineI` does not read `fe`. -/
theorem defeqSpineI_congr (_hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    defeqSpineI r fe₁ = defeqSpineI r fe₂ := rfl

/-- `proofIrrelI` reads `fe` only through `find?`. -/
theorem proofIrrelI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    proofIrrelI r fe₁ = proofIrrelI r fe₂ := by
  funext depth a b; unfold proofIrrelI; simp only [isUnitLikeTyC_congr hfe]

/-- `propIrrelI` reads `fe` only through `find?`. -/
theorem propIrrelI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    propIrrelI r fe₁ = propIrrelI r fe₂ := by
  funext depth a b; unfold propIrrelI; simp only [hfe]

/-- `projAppsI` reads `fe` only through `find?`. -/
theorem projAppsI_congr (hfe : fe₁.find? = fe₂.find?) :
    projAppsI fe₁ = projAppsI fe₂ := by
  funext Tn T us' targs b nF; unfold projAppsI
  simp only [towerSlotsAllF_congr hfe]

/-- `structEtaProjCertsI` reads `fe` only through `find?`. -/
theorem structEtaProjCertsI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    structEtaProjCertsI r fe₁ = structEtaProjCertsI r fe₂ := by
  funext depth TI T us' targs b lpsT is
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [structEtaProjCertsI, hfe, constTyAtM_congr hfe,
      iotaCertsI_congr hfe, ih]

/-- `structEtaCertWithI` reads `fe` only through `find?`. -/
theorem structEtaCertWithI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    structEtaCertWithI mode r fe₁ = structEtaCertWithI mode r fe₂ := by
  funext depth a b wtb; unfold structEtaCertWithI
  simp only [hfe, towerSlotsAllF_congr hfe, recSlotsAllF_congr hfe,
    constTyAtM_congr hfe, iotaCertsI_congr hfe, structEtaProjCertsI_congr hfe,
    defEqListI_congr hfe, projAppsI_congr hfe]

/-- `structEtaCertI` reads `fe` only through `find?`. -/
theorem structEtaCertI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    structEtaCertI mode r fe₁ = structEtaCertI mode r fe₂ := by
  funext depth a b; unfold structEtaCertI
  simp only [etaCtorShapeC_congr hfe, structEtaCertWithI_congr hfe]

/-- `structUnitCertI` reads `fe` only through `find?`. -/
theorem structUnitCertI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    structUnitCertI mode r fe₁ = structUnitCertI mode r fe₂ := by
  funext depth a b; unfold structUnitCertI
  simp only [hfe, constTyAtM_congr hfe, iotaCertsI_congr hfe]

/-- `etaCertI` does not read `fe` at all. -/
theorem etaCertI_congr (_hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    etaCertI mode r fe₁ = etaCertI mode r fe₂ := rfl

/-- `stuckIrrelI` reads `fe` only through `find?`. -/
theorem stuckIrrelI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    stuckIrrelI mode r fe₁ = stuckIrrelI mode r fe₂ := by
  funext depth a b; unfold stuckIrrelI
  simp only [structEtaCertI_congr hfe, structUnitCertI_congr hfe,
    proofIrrelI_congr hfe]

/-- `majorToCtorI` reads `fe` only through `find?`. -/
theorem majorToCtorI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    majorToCtorI mode r fe₁ = majorToCtorI mode r fe₂ := by
  funext depth recName rules major; unfold majorToCtorI
  simp only [isCtorAppC_congr hfe, hfe, constTyAtM_congr hfe,
    iotaCertsI_congr hfe, proofIrrelI_congr hfe, projAppsI_congr hfe,
    structEtaCertWithI_congr hfe, andRescueSlotsF_congr hfe]

/-- `litMajorToCtorI` reads `fe` only through `find?`. -/
theorem litMajorToCtorI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    litMajorToCtorI r fe₁ = litMajorToCtorI r fe₂ := by
  funext depth e; unfold litMajorToCtorI
  simp only [strLitSupportedF_congr hfe, litToCtorIfNatI_congr hfe]

/-- `projLitToCtorI` reads `fe` only through `find?`. -/
theorem projLitToCtorI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    projLitToCtorI r fe₁ = projLitToCtorI r fe₂ := by
  funext depth e; unfold projLitToCtorI; simp only [strLitSupportedF_congr hfe]

/-- `prepareMajorI` reads `fe` only through `find?`. -/
theorem prepareMajorI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    prepareMajorI mode r fe₁ = prepareMajorI mode r fe₂ := by
  funext depth recName rules major; unfold prepareMajorI
  simp only [majorToCtorI_congr hfe, litMajorToCtorI_congr hfe]

/-- `iotaArityOk` reads `fe` only through `find?`. -/
theorem iotaArityOk_congr (hfe : fe₁.find? = fe₂.find?) :
    iotaArityOk fe₁ = iotaArityOk fe₂ := by
  funext e; unfold iotaArityOk; simp only [hfe]

/-- `iotaCheckArrI` reads `fe` only through `find?`. -/
theorem iotaCheckArrI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    iotaCheckArrI mode r fe₁ = iotaCheckArrI mode r fe₂ := by
  funext depth c us cv mI rP rules args hmI; unfold iotaCheckArrI
  simp only [prepareMajorI_congr hfe, hfe, defEqListI_congr hfe]

/-- `iotaRecArrI` reads `fe` only through `find?`. -/
theorem iotaRecArrI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    iotaRecArrI mode r fe₁ = iotaRecArrI mode r fe₂ := by
  funext depth c us cv mI rP rules args hmI; unfold iotaRecArrI
  simp only [iotaCheckArrI_congr hfe]

/-- `iotaRecStepArrI` reads `fe` only through `find?`. -/
theorem iotaRecStepArrI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    iotaRecStepArrI mode r fe₁ = iotaRecStepArrI mode r fe₂ := by
  funext depth c us cv mI rP rules e args hmI; unfold iotaRecStepArrI
  simp only [iotaCheckArrI_congr hfe]

/-- `iotaRecI` reads `fe` only through `find?`. -/
theorem iotaRecI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    iotaRecI mode r fe₁ = iotaRecI mode r fe₂ := by
  funext depth e; unfold iotaRecI
  simp only [hfe, iotaRecArrI_congr hfe]

/-- `projCertI` reads `fe` only through `find?`. -/
theorem projCertI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    projCertI r fe₁ = projCertI r fe₂ := by
  funext depth lic c us args; unfold projCertI
  simp only [hfe, constTyAtM_congr hfe, iotaCertsI_congr hfe]

/-- `projCertAtI` reads `fe` only through `find?`. -/
theorem projCertAtI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    projCertAtI r fe₁ = projCertAtI r fe₂ := by
  funext depth verified lic c us args; unfold projCertAtI
  simp only [projCertI_congr hfe]

mutual

/-- `whnfAppI` reads `fe` only through `find?`. -/
theorem whnfAppI_congr_aux (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md)
    (depth : Nat) (k : Expr md → (CheckCM md) (Expr md))
    (v : Expr md) (args : Array (Expr md)) (i : Nat) :
    whnfAppI mode r fe₁ depth k v args i = whnfAppI mode r fe₂ depth k v args i := by
  rw [whnfAppI, whnfAppI]
  by_cases hi : i < args.size
  · rw [dif_pos hi, dif_pos hi]
    dsimp only
    cases v
    case lam ty body mb =>
      simp only [betaPeelI_congr_aux hfe r depth k body i args (i + 1)]
    all_goals
      simp only [iotaArityOk_congr hfe, iotaRecI_congr hfe]
      refine congrArg _ (funext fun o => ?_)
      cases o with
      | some e'' =>
        dsimp only
        exact congrArg _ (funext fun v' => whnfAppI_congr_aux hfe r depth k v' args (i + 1))
      | none => exact whnfAppI_congr_aux hfe r depth k _ args (i + 1)
  · rw [dif_neg hi, dif_neg hi]
termination_by (args.size - i, 0)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; simp)

/-- `betaPeelI` reads `fe` only through `find?`. -/
theorem betaPeelI_congr_aux (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md)
    (depth : Nat) (k : Expr md → (CheckCM md) (Expr md))
    (t : Expr md) (s : Nat) (args : Array (Expr md)) (i : Nat) :
    betaPeelI mode r fe₁ depth k t s args i = betaPeelI mode r fe₂ depth k t s args i := by
  rw [betaPeelI, betaPeelI]
  by_cases hi : i < args.size
  · rw [dif_pos hi, dif_pos hi]
    dsimp only
    cases t
    case lam ty body mb =>
      simp only [betaPeelI_congr_aux hfe r depth k body s args (i + 1)]
    all_goals
      dsimp only
      exact congrArg _ (funext fun v => whnfAppI_congr_aux hfe r depth k v args i)
  · rw [dif_neg hi, dif_neg hi]
termination_by (args.size - i, 1)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; simp)

end

/-- `whnfAppI` reads `fe` only through `find?`. -/
theorem whnfAppI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md)
    (depth : Nat) (k : Expr md → (CheckCM md) (Expr md)) :
    whnfAppI mode r fe₁ depth k = whnfAppI mode r fe₂ depth k := by
  funext v args i; exact whnfAppI_congr_aux hfe r depth k v args i

/-- `betaPeelI` reads `fe` only through `find?`. -/
theorem betaPeelI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md)
    (depth : Nat) (k : Expr md → (CheckCM md) (Expr md)) :
    betaPeelI mode r fe₁ depth k = betaPeelI mode r fe₂ depth k := by
  funext t s args i; exact betaPeelI_congr_aux hfe r depth k t s args i

/-- `whnfStuckI` reads `fe` only through `find?`. -/
theorem whnfStuckI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    whnfStuckI mode r fe₁ = whnfStuckI mode r fe₂ := by
  funext depth k h e; unfold whnfStuckI
  simp only [hfe, iotaRecStepArrI_congr hfe, whnfAppI_congr hfe]

/-- `reduceProjCoreI` reads `fe` only through `find?`. -/
theorem reduceProjCoreI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    reduceProjCoreI mode r fe₁ = reduceProjCoreI mode r fe₂ := by
  funext depth sn i c; unfold reduceProjCoreI
  simp only [projLitToCtorI_congr hfe, findProj?_congr hfe, projCertAtI_congr hfe]

/-- `whnfCoreStepI` reads `fe` only through `find?`. -/
theorem whnfCoreStepI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    whnfCoreStepI mode r fe₁ = whnfCoreStepI mode r fe₂ := by
  funext cheap depth k e; unfold whnfCoreStepI
  simp only [whnfStuckI_congr hfe, whnfAppI_congr hfe, reduceProjCoreI_congr hfe]

/-- `whnfCoreLoopI` reads `fe` only through `find?`. -/
theorem whnfCoreLoopI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    whnfCoreLoopI mode r fe₁ = whnfCoreLoopI mode r fe₂ := by
  funext cheap depth n
  induction n with
  | zero => rfl
  | succ n ih =>
    funext e; unfold whnfCoreLoopI; rw [ih, whnfCoreStepI_congr hfe]

/-- `whnfCoreBodyI` reads `fe` only through `find?`. -/
theorem whnfCoreBodyI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    whnfCoreBodyI mode r fe₁ = whnfCoreBodyI mode r fe₂ := by
  funext cheap depth e; unfold whnfCoreBodyI; rw [whnfCoreLoopI_congr hfe]

private theorem inferSpineI_congr_aux (_hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md)
    (depth : Nat) (ty : Expr md) (args : Array (Expr md)) (s i : Nat) :
    inferSpineI r fe₁ depth ty args s i = inferSpineI r fe₂ depth ty args s i := by
  rw [inferSpineI, inferSpineI]
  by_cases hi : i < args.size
  · rw [dif_pos hi, dif_pos hi]
    dsimp only
    cases ty
    case forallE dom body mt =>
      simp only [inferSpineI_congr_aux _hfe r depth body args s (i + 1)]
    all_goals
      dsimp only
      refine congrArg _ (funext fun w => ?_)
      cases w
      case forallE dom body mt =>
        simp only [inferSpineI_congr_aux _hfe r depth body args i (i + 1)]
      all_goals rfl
  · rw [dif_neg hi, dif_neg hi]
termination_by args.size - i

/-- `inferSpineI` only threads `fe`. -/
theorem inferSpineI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    inferSpineI r fe₁ = inferSpineI r fe₂ := by
  funext depth ty args s i; exact inferSpineI_congr_aux hfe r depth ty args s i

private theorem inferSpineIOI_congr_aux (_hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md)
    (depth : Nat) (ty : Expr md) (args : Array (Expr md)) (s i : Nat) :
    inferSpineIOI mode r fe₁ depth ty args s i = inferSpineIOI mode r fe₂ depth ty args s i := by
  rw [inferSpineIOI, inferSpineIOI]
  by_cases hi : i < args.size
  · rw [dif_pos hi, dif_pos hi]
    dsimp only
    cases ty
    case forallE dom body mt =>
      simp only [inferSpineIOI_congr_aux _hfe r depth body args s (i + 1)]
    all_goals
      dsimp only
      refine congrArg _ (funext fun w => ?_)
      cases w
      case forallE dom body mt =>
        simp only [inferSpineIOI_congr_aux _hfe r depth body args i (i + 1)]
      all_goals rfl
  · rw [dif_neg hi, dif_neg hi]
termination_by args.size - i

/-- `inferSpineIOI` only threads `fe`. -/
theorem inferSpineIOI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    inferSpineIOI mode r fe₁ = inferSpineIOI mode r fe₂ := by
  funext depth ty args s i; exact inferSpineIOI_congr_aux hfe r depth ty args s i

/-- `whnfStepI` reads `fe` only through `find?`. -/
theorem whnfStepI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    whnfStepI r fe₁ = whnfStepI r fe₂ := by
  funext depth litDone k e; unfold whnfStepI
  simp only [reduceNatI_congr hfe, unfoldDefinitionI_congr hfe]

/-- `whnfLoopI` reads `fe` only through `find?`. -/
theorem whnfLoopI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    whnfLoopI r fe₁ = whnfLoopI r fe₂ := by
  funext depth n
  induction n with
  | zero => rfl
  | succ n ih => funext e; unfold whnfLoopI; rw [ih, whnfStepI_congr hfe]

/-- `whnfBodyI` reads `fe` only through `find?`. -/
theorem whnfBodyI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    whnfBodyI r fe₁ = whnfBodyI r fe₂ := by
  funext depth e; unfold whnfBodyI; rw [whnfLoopI_congr hfe]

/-- `inferBodyI` reads `fe` only through `find?`. -/
theorem inferBodyI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    inferBodyI mode r fe₁ = inferBodyI mode r fe₂ := by
  funext depth e; unfold inferBodyI
  simp only [hfe, natLitSupportedF_congr hfe, strLitSupportedF_congr hfe,
    inferSpineI_congr hfe, findProj?_congr hfe]

/-- `inferBodyIOI` reads `fe` only through `find?`. -/
theorem inferBodyIOI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    inferBodyIOI mode r fe₁ = inferBodyIOI mode r fe₂ := by
  funext depth e; unfold inferBodyIOI
  simp only [inferSpineIOI_congr hfe, inferBodyI_congr hfe]

/-- `lazyDeltaStepI` reads `fe` only through `find?`. -/
theorem lazyDeltaStepI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    lazyDeltaStepI mode r fe₁ = lazyDeltaStepI mode r fe₂ := by
  funext depth a b; unfold lazyDeltaStepI
  simp only [unfoldInfoC_congr hfe]

/-- `lazyDeltaReductionI` reads `fe` only through `find?`. -/
theorem lazyDeltaReductionI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    lazyDeltaReductionI mode r fe₁ = lazyDeltaReductionI mode r fe₂ := by
  funext depth n
  induction n with
  | zero => rfl
  | succ n ih =>
    funext a b; unfold lazyDeltaReductionI
    simp only [ih, reduceNatI_congr hfe, lazyDeltaStepI_congr hfe]

/-- `lazyDeltaProjReductionI` reads `fe` only through `find?`. -/
theorem lazyDeltaProjReductionI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    lazyDeltaProjReductionI mode r fe₁ = lazyDeltaProjReductionI mode r fe₂ := by
  funext depth sn i n
  induction n with
  | zero => rfl
  | succ n ih =>
    funext a b; unfold lazyDeltaProjReductionI
    simp only [ih, lazyDeltaStepI_congr hfe, reduceProjCoreI_congr hfe]

/-- `defeqProjPairI` reads `fe` only through `find?`. -/
theorem defeqProjPairI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    defeqProjPairI mode r fe₁ = defeqProjPairI mode r fe₂ := by
  funext depth a b; unfold defeqProjPairI
  simp only [lazyDeltaProjReductionI_congr hfe]

/-- `defeqStuckI` reads `fe` only through `find?`. -/
theorem defeqStuckI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    defeqStuckI mode r fe₁ = defeqStuckI mode r fe₂ := by
  funext depth a b; unfold defeqStuckI
  simp only [stuckIrrelI_congr hfe, strLitSupportedF_congr hfe,
    etaCertI_congr hfe]

/-- `defeqBodyI` reads `fe` only through `find?`. -/
theorem defeqBodyI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    defeqBodyI mode r fe₁ = defeqBodyI mode r fe₂ := by
  funext depth a b; unfold defeqBodyI
  simp only [propIrrelI_congr hfe, lazyDeltaReductionI_congr hfe,
    defeqProjPairI_congr hfe, defeqStuckI_congr hfe]

/-- `annotPwPiI` reads `fe` only through `find?`. -/
theorem annotPwPiI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    annotPwPiI r fe₁ = annotPwPiI r fe₂ := by
  funext depth body'; unfold annotPwPiI; simp only [hfe]

/-- `annotatePisPwI` reads `fe` only through `find?`. -/
theorem annotatePisPwI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    annotatePisPwI r fe₁ = annotatePisPwI r fe₂ := by
  funext d k leaf'; unfold annotatePisPwI; simp only [annotPwPiI_congr hfe]

/-- `annotatePisLeafI` reads `fe` only through `find?`. -/
theorem annotatePisLeafI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    annotatePisLeafI r fe₁ = annotatePisLeafI r fe₂ := by
  funext d t k fvs stk; unfold annotatePisLeafI
  simp only [annotatePisPwI_congr hfe]

/-- `annotatePisI` reads `fe` only through `find?`. -/
theorem annotatePisI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    annotatePisI r fe₁ = annotatePisI r fe₂ := by
  funext d fuel
  induction fuel with
  | zero =>
    funext t k fvs stk
    simp only [annotatePisI, annotatePisLeafI_congr hfe]
  | succ fuel ih =>
    funext t k fvs stk
    simp only [annotatePisI, ih, annotatePisLeafI_congr hfe]

/-- `annotPwLamI` reads `fe` only through `find?`. -/
theorem annotPwLamI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    annotPwLamI r fe₁ = annotPwLamI r fe₂ := by
  funext depth body'; unfold annotPwLamI; simp only [hfe]

/-- `annotateLamsPwI` reads `fe` only through `find?`. -/
theorem annotateLamsPwI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    annotateLamsPwI r fe₁ = annotateLamsPwI r fe₂ := by
  funext d k leaf'; unfold annotateLamsPwI; simp only [annotPwLamI_congr hfe]

/-- `annotateLamsLeafI` reads `fe` only through `find?`. -/
theorem annotateLamsLeafI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    annotateLamsLeafI r fe₁ = annotateLamsLeafI r fe₂ := by
  funext d t k fvs stk; unfold annotateLamsLeafI
  simp only [annotateLamsPwI_congr hfe]

/-- `annotateLamsI` reads `fe` only through `find?`. -/
theorem annotateLamsI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    annotateLamsI r fe₁ = annotateLamsI r fe₂ := by
  funext d fuel
  induction fuel with
  | zero =>
    funext t k fvs stk
    simp only [annotateLamsI, annotateLamsLeafI_congr hfe]
  | succ fuel ih =>
    funext t k fvs stk
    simp only [annotateLamsI, ih, annotateLamsLeafI_congr hfe]

/-- `annotateBodyI` reads `fe` only through `find?`. -/
theorem annotateBodyI_congr (hfe : fe₁.find? = fe₂.find?) (r : CoreFnsI md) :
    annotateBodyI r fe₁ = annotateBodyI r fe₂ := by
  funext depth e; unfold annotateBodyI
  simp only [natLitSupportedF_congr hfe, strLitSupportedF_congr hfe,
    annotatePisI_congr hfe, annotateLamsI_congr hfe, annotPwLamI_congr hfe,
    findProj?_congr hfe]

/-! ## The knot, and the operation records built on it -/

/-- `isWhnfCoreStuck` reads `fe` only through `find?`. -/
theorem isWhnfCoreStuck_congr (hfe : fe₁.find? = fe₂.find?) :
    isWhnfCoreStuck fe₁ = isWhnfCoreStuck fe₂ := by
  funext e; unfold isWhnfCoreStuck; simp only [hfe]

/-- `isWhnfStuck` reads `fe` only through `find?`. -/
theorem isWhnfStuck_congr (hfe : fe₁.find? = fe₂.find?) :
    isWhnfStuck fe₁ = isWhnfStuck fe₂ := by
  funext e; unfold isWhnfStuck; simp only [hfe]

/-- **The knot reads the index only through `find?`.**  `ensureSortI`
needs no lemma of its own: it takes the tied record, not the index. -/
theorem coreKnotI_congr (hfe : fe₁.find? = fe₂.find?) :
    ∀ F, coreKnotI mode fe₁ F = coreKnotI mode fe₂ F := by
  intro F
  induction F with
  | zero => rfl
  | succ F ih =>
    unfold coreKnotI
    have hw : ∀ fn, memoWhnfI fe₁ fn = memoWhnfI fe₂ fn := by
      intro fn; funext d e; unfold memoWhnfI
      simp only [isWhnfStuck_congr hfe]
    have hannot : memoAnnotI fe₁ (fun d e => annotateBodyI (coreKnotI mode fe₂ F) fe₂ d e) =
        memoAnnotI fe₂ (fun d e => annotateBodyI (coreKnotI mode fe₂ F) fe₂ d e) := by
      funext d e; unfold memoAnnotI
      simp only [natLitSupportedF_congr hfe, strLitSupportedF_congr hfe]
    simp only [ih, whnfCoreBodyI_congr hfe, whnfBodyI_congr hfe,
      inferBodyI_congr hfe, defeqBodyI_congr hfe, annotateBodyI_congr hfe,
      inferBodyIOI_congr hfe, hw, hannot]

/-- `sharedOpsC` reads `fe` only through `find?`. -/
theorem sharedOpsC_congr (hfe : fe₁.find? = fe₂.find?) :
    sharedOpsC mode fe₁ = sharedOpsC mode fe₂ := by
  unfold sharedOpsC opE opB opS; rw [coreKnotI_congr hfe]

/-- `opSIxC` reads `fe` only through `find?`. -/
theorem opSIxC_congr (hfe : fe₁.find? = fe₂.find?) :
    opSIxC mode fe₁ = opSIxC mode fe₂ := by
  funext d i; unfold opSIxC; rw [coreKnotI_congr hfe]

end Ix.Kernel.Cached
