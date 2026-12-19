module

public import IxCK.Kernel.Checker.Indexed
public import IxCK.Kernel.Verify.InductivesFast
public import IxCK.Kernel.Verify.NativeFast

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3200000

public section

/-!
# Soundness of the indexed single-`FinalTrie` declaration checker (`3.2`, `3.6`)

Proves that every accepting step of `checkDeclIndexed` (at any `fuel : Nat` and
any `preAnnotated : Bool`) preserves `EnvAgree final limit env` AND produces
either an inert no-op (`env' = env`) or a `Semantics.DeclRunJ J` step for any
`RulesPack J` (discharging `.indDecl` via `checkDecl .verified (fueledOps .verified fuel)`).

Also proves policy-collapse lemmas (`checkDeclIndexedUnder_strict`,
`checkDeclIndexedUnder_of_userAxiom?_none`) and compositional list-append
theorems (`checkDeclsFrom_append`, `checkDeclsIndexedLoop_append`).
-/

namespace Ix.Kernel

open Ix.Kernel.Semantics

/-! ## Helper inversions for indexed declaration checks -/

private theorem installBasisListIndexed_sound {final : FinalTrie md} (hinv : FinalTrieInv final) :
    ∀ {cis : List (ConstantInfo md)} {limit limit' : Nat} {env env' : Env md},
      EnvAgree final limit env →
      installBasisListIndexed final (limit, env) cis = .ok (limit', env') →
      EnvAgree final limit' env' ∧ BasisInstallRun env cis env'
  | [], limit, limit', env, env', hag, h => by
    simp only [installBasisListIndexed, SilentM.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hag, rfl⟩
  | ci :: rest, limit, limit', env, env', hag, h => by
    simp only [installBasisListIndexed] at h
    cases h1 : installBasisDeclIndexed final (limit, env) ci with
    | error _ => simp only [h1] at h; exact nomatch h
    | ok st1 =>
      obtain ⟨limit1, env1⟩ := st1
      simp only [h1] at h
      unfold installBasisDeclIndexed at h1
      dsimp only at h1
      rw [hag ci.name] at h1
      by_cases hnone : (env.find? ci.name).isNone = true
      · rw [if_pos hnone] at h1
        cases hsl : slotAdvance? final limit ci with
        | none => simp only [hsl] at h1; exact nomatch h1
        | some lim1 =>
          simp only [hsl] at h1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h1)
          obtain ⟨_, hag1⟩ := hag.step_slot hinv hsl
          obtain ⟨hag', hchain⟩ := installBasisListIndexed_sound hinv hag1 h
          exact ⟨hag', hnone, hchain⟩
      · rw [if_neg hnone] at h1; exact nomatch h1

theorem checkBasisDeclIndexed_sound {final : FinalTrie md} (hinv : FinalTrieInv final)
    {limit limit' : Nat} {env env' : Env md} {kind : BasisKind}
    (hag : EnvAgree final limit env)
    (h : checkBasisDeclIndexed final (limit, env) kind = .ok (limit', env')) :
    EnvAgree final limit' env' ∧ DeclBasisRun env kind env' := by
  unfold checkBasisDeclIndexed at h
  dsimp only at h
  simp only [basisKindIsQuotFO_eq, optIsEqAFO_eq] at h
  by_cases hq : (kind == .quotK) = true
  · rw [if_pos hq] at h
    obtain rfl := eq_of_beq hq
    rw [hag eqName] at h
    by_cases he : (env.find? eqName == some eqA) = true
    · rw [if_pos he] at h
      obtain ⟨hag', hch⟩ := installBasisListIndexed_sound hinv hag h
      exact ⟨hag', fun _ => eq_of_beq he, hch⟩
    · rw [if_neg he] at h; exact nomatch h
  · rw [if_neg hq] at h
    obtain ⟨hag', hch⟩ := installBasisListIndexed_sound hinv hag h
    have hne : kind ≠ .quotK := fun hk => hq (beq_iff_eq.mpr hk)
    exact ⟨hag', fun hk => absurd hk hne, hch⟩

theorem checkConstantValIndexed_rulesJ {J : Judgements md} (hJ : RulesPack J)
    {final : FinalTrie md} {limit : Nat} {env : Env md}
    (hag : EnvAgree final limit env) (hSC : StoreClosed env)
    {fuel : Nat} {pre : Bool} {cv cv' : ConstantVal md}
    (h : checkConstantValIndexed fuel pre final limit cv = .ok cv') :
    ∃ type', cv' = { cv with type := type' } ∧ ConstantValRunJ J env cv type' := by
  unfold checkConstantValIndexed at h
  simp only [keyListContainsFO_eq, keyIsProjFnShapeFO_eq, natListNodupFO_eq,
    looseBVarsBoundedFO_eq, hasFvarFO_eq, exprAllLevelParamsDefinedFO_eq] at h
  rw [hag cv.name] at h
  by_cases hdup : (env.find? cv.name).isSome = true
  · rw [if_pos hdup] at h; exact nomatch h
  rw [if_neg hdup] at h
  have hnone : (env.find? cv.name).isNone = true := by
    cases hf : env.find? cv.name with
    | none => rfl
    | some _ => rw [hf] at hdup; exact absurd rfl hdup
  by_cases hres : reservedBasisNames.contains cv.name = true
  · rw [if_pos hres] at h; exact nomatch h
  rw [if_neg hres] at h
  have hresF : reservedBasisNames.contains cv.name = false := by
    cases hr : reservedBasisNames.contains cv.name with
    | false => rfl
    | true => exact absurd hr hres
  by_cases hpsh : cv.name.isProjFnShape = true
  · rw [if_pos hpsh] at h; exact nomatch h
  rw [if_neg hpsh] at h
  have hpshF : cv.name.isProjFnShape = false := by
    cases hp : cv.name.isProjFnShape with
    | false => rfl
    | true => exact absurd hp hpsh
  by_cases hnd : LevelParam.nodup cv.levelParams = true
  case neg => simp [hnd] at h
  simp only [hnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hlb : cv.type.looseBVarsBounded 0 = true
  case neg => simp [hlb] at h
  simp only [hlb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hfv : cv.type.hasFvar = true
  · rw [if_pos hfv] at h; exact nomatch h
  rw [if_neg hfv] at h
  have hfvF : cv.type.hasFvar = false := by
    cases hf : cv.type.hasFvar with
    | false => rfl
    | true => exact absurd hf hfv
  cases hann : annotateFast fuel final limit pre 0 cv.type with
  | error _ => simp only [hann] at h; exact nomatch h
  | ok type' =>
    simp only [hann] at h
    by_cases hlp : (cv.type.allLevelParamsDefined cv.levelParams &&
        type'.allLevelParamsDefined cv.levelParams) = true
    case neg => simp [hlp] at h
    simp only [hlp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, hlp2⟩ := Bool.and_eq_true _ _ |>.mp hlp
    rw [constsResolveIdx_eq hag] at h
    by_cases hcr : type'.constsResolve env = true
    case neg => simp [hcr] at h
    simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hinf : inferFast fuel final limit 0 type' with
    | error _ => simp only [hinf] at h; exact nomatch h
    | ok stype =>
      simp only [hinf] at h
      cases hsort : ensureSortFast fuel final limit 0 stype with
      | error _ => simp only [hsort] at h; exact nomatch h
      | ok u =>
        simp only [hsort] at h
        obtain rfl := SilentM.ok.inj h
        exact ⟨type', rfl, hnone, hresF, hpshF, hnd, hlb, hfvF,
          hJ.annot env 0 cv.type type' (annotateFast_sound hag hSC hann),
          hlp2, hcr, stype, u,
          hJ.infer env 0 type' stype (inferFast_sound hag hSC hinf),
          hJ.sort env 0 stype u (ensureSortFast_sound hag hSC hsort)⟩

theorem certifyNatEqsIndexed_rulesJ {J : Judgements md} (hJ : RulesPack J)
    {final : FinalTrie md} {limit : Nat} {env : Env md}
    (hag : EnvAgree final limit env) (hSC : StoreClosed env) {fuel : Nat} :
    ∀ {eqs : List (Expr md × Expr md)},
      certifyNatEqsIndexed fuel final limit eqs = .ok true →
      NatEqsRunJ J env eqs
  | [], _ => fun _ h => nomatch h
  | eq :: rest, h => by
    unfold certifyNatEqsIndexed at h
    cases hde : isDefEqFast fuel final limit 2 eq.1 eq.2 with
    | error _ => simp only [hde] at h; exact nomatch h
    | ok b =>
      simp only [hde] at h
      cases b with
      | false => exact nomatch h
      | true =>
        intro e he
        rcases List.mem_cons.mp he with heq | he'
        · rw [heq]
          exact hJ.defeq env 2 eq.1 eq.2 (isDefEqFast_sound hag hSC hde)
        · exact certifyNatEqsIndexed_rulesJ hJ hag hSC h e he'

theorem checkDivModCertsIndexed_rulesJ {J : Judgements md} (hJ : RulesPack J)
    {final : FinalTrie md} {limit : Nat} {env : Env md}
    (hag : EnvAgree final limit env) (hSC : StoreClosed env)
    {fuel : Nat} {pre : Bool} {c : Key md} {annVal : Expr md} :
    ∀ {stmts : List (List (Expr md) × Expr md)} {proofs : List (Expr md)},
      checkDivModCertsIndexed fuel pre final limit c annVal stmts proofs = .ok true →
      DivModCertsJ J env c annVal stmts proofs
  | [], [], _ => .nil
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | (hyps, eqE) :: srest, proof :: prest, h => by
    unfold checkDivModCertsIndexed at h
    simp only [exprSubstConstAllFO_eq, exprSubstConst0FO_eq] at h
    rw [divModCertGuardIdx_eq hag, substConst0List_eq] at h
    by_cases hg : divModCertGuard env c annVal hyps eqE proof = true
    case neg => simp [hg] at h
    rw [if_pos hg] at h
    cases hann : annotateFast fuel final limit pre 4
        (divModCertApplied (Expr.substConstAll c annVal proof)
          (hyps.map (Expr.substConst0 c annVal))) with
    | error _ => simp only [hann] at h; exact nomatch h
    | ok appliedA =>
      simp only [hann] at h
      cases hinf : inferFast fuel final limit 4 appliedA with
      | error _ => simp only [hinf] at h; exact nomatch h
      | ok tp =>
        simp only [hinf] at h
        cases hde : isDefEqFast fuel final limit 4 tp (Expr.substConst0 c annVal eqE) with
        | error _ => simp only [hde] at h; exact nomatch h
        | ok b =>
          simp only [hde] at h
          cases b with
          | false => exact nomatch h
          | true =>
            exact .cons hg
              (hJ.annot env 4 _ appliedA (annotateFast_sound hag hSC hann))
              (hJ.infer env 4 appliedA tp (inferFast_sound hag hSC hinf))
              (hJ.defeq env 4 tp _ (isDefEqFast_sound hag hSC hde))
              (checkDivModCertsIndexed_rulesJ hJ hag hSC h)

/-! ## Per-declaration step soundness for `checkDeclIndexed` -/

/-- **Per-declaration step soundness for `checkDeclIndexed`**:
every accepted declaration against `(final, limit, env)` (with `FinalTrieInv final`,
`EnvAgree final limit env`, and `StoreClosed env`) preserves `EnvAgree final limit' env'`
and either is an inert no-op (`env' = env`) or yields a `Semantics.DeclRunJ J` step. -/
theorem checkDeclIndexed_step {J : Judgements md} (hJ : RulesPack J)
    {final : FinalTrie md} (hinv : FinalTrieInv final)
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {limit limit' : Nat} {env env' : Env md} {d : Declaration md}
    (hag : EnvAgree final limit env) (hSC : StoreClosed env)
    (h : checkDeclIndexed fuel pre ev final (limit, env) d = .ok (limit', env')) :
    EnvAgree final limit' env' ∧
    (env' = env ∨
     DeclRunJ J
       (fun b nP e₂ =>
         (∃ p₀, nativeParts? nP b = some p₀ ∧ DeclNativeRunJ J env p₀ e₂) ∨
         DeclIndRunJ J env b e₂)
       env d env') := by
  unfold checkDeclIndexed at h
  by_cases hanc : declAnchorOkFO d = true
  case neg => simp [hanc] at h
  simp only [hanc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  simp only [keyListContainsFO_eq, evidenceDefeqOkFO_eq, natOpDepsFO_eq, natOpEquationsFO_eq,
    anchorMismatch?FO_eq, exprAllLevelParamsDefinedFO_eq, keyEqFO_eq, quotSoundAxiomCanonEqFO_eq,
    natListNodupFO_eq, basisPinHitFO_eq, indParamsOkFO_eq, constantInfoListEqFO_eq,
    quotPinHitFO_eq, keyIsCompilerTrustFO_eq, keyIsCompilerTrustAxiomFO_eq,
    keyIsCompilerTrustOpaqueFO_eq, keyIsTrustCompilerFO_eq,
    looseBVarsBoundedFO_eq, hasFvarFO_eq] at h
  cases d with
  | defnDecl cv value hint =>
    dsimp only at h
    by_cases hct : cv.name.isCompilerTrust = true
    · rw [if_pos hct] at h; exact nomatch h
    rw [if_neg hct] at h
    cases hccv : checkConstantValIndexed fuel pre final limit cv with
    | error _ => simp only [hccv] at h; exact nomatch h
    | ok cv' =>
      simp only [hccv] at h
      obtain ⟨type', rfl, hcvJ⟩ := checkConstantValIndexed_rulesJ hJ hag hSC hccv
      cases hdef : checkDefnValIndexed fuel pre final limit env
          { cv with type := type' } value hint with
      | error _ => simp only [hdef] at h; exact nomatch h
      | ok res =>
        obtain ⟨limit2, env2, value'⟩ := res
        simp only [hdef] at h
        unfold checkDefnValIndexed at hdef
        simp only [looseBVarsBoundedFO_eq, hasFvarFO_eq, exprAllLevelParamsDefinedFO_eq] at hdef
        by_cases hlbv : value.looseBVarsBounded 0 = true
        case neg => simp [hlbv] at hdef
        simp only [hlbv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdef
        by_cases hfvv : value.hasFvar = true
        · rw [if_pos hfvv] at hdef; exact nomatch hdef
        rw [if_neg hfvv] at hdef
        have hfvvF : value.hasFvar = false := by
          cases hf : value.hasFvar with
          | false => rfl
          | true => exact absurd hf hfvv
        cases hannv : annotateFast fuel final limit pre 0 value with
        | error _ => simp only [hannv] at hdef; exact nomatch hdef
        | ok jv =>
          simp only [hannv] at hdef
          by_cases hlpv : (value.allLevelParamsDefined cv.levelParams &&
              jv.allLevelParamsDefined cv.levelParams) = true
          case neg => simp [hlpv] at hdef
          simp only [hlpv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdef
          obtain ⟨_, hlpv2⟩ := Bool.and_eq_true _ _ |>.mp hlpv
          rw [constsResolveIdx_eq hag] at hdef
          by_cases hcrv : jv.constsResolve env = true
          case neg => simp [hcrv] at hdef
          simp only [hcrv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdef
          cases hinfv : inferFast fuel final limit 0 jv with
          | error _ => simp only [hinfv] at hdef; exact nomatch hdef
          | ok vtype =>
            simp only [hinfv] at hdef
            cases hdev : isDefEqFast fuel final limit 0 vtype type' with
            | error _ => simp only [hdev] at hdef; exact nomatch hdef
            | ok bde =>
              simp only [hdev] at hdef
              cases bde with
              | false => exact nomatch hdef
              | true =>
                cases hsl : slotAdvance? final limit
                    (.defnInfo { cv with type := type' } jv hint) with
                | none => simp only [hsl] at hdef; exact nomatch hdef
                | some lim2 =>
                  simp only [hsl] at hdef
                  have htri := SilentM.ok.inj hdef
                  have hlim : lim2 = limit2 := congrArg Prod.fst htri
                  have henv : (⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩ : Env md) = env2 :=
                    congrArg (fun p => p.2.1) htri
                  have hval : jv = value' := congrArg (fun p => p.2.2) htri
                  subst lim2; subst env2; subst value'
                  obtain ⟨_, hag2⟩ := hag.step_slot hinv hsl
                  have hvfJ : ValueFrontRunJ J env cv value type' jv :=
                    ⟨hlbv, hfvvF,
                      hJ.annot env 0 value jv (annotateFast_sound hag hSC hannv),
                      hlpv2, hcrv, vtype,
                      hJ.infer env 0 jv vtype (inferFast_sound hag hSC hinfv),
                      hJ.defeq env 0 vtype type' (isDefEqFast_sound hag hSC hdev)⟩
                  have hnat :
                      (natOpNames.contains cv.name = true →
                        natOpGuard ⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩ cv.name = true ∧
                        (natOpDeps cv.name).all
                          (natOpStoredOk ⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩) = true ∧
                        NatEqsRunJ J env
                          ((natOpEquations 0 cv.name).map fun eq =>
                            (Expr.substConst0 cv.name jv eq.1,
                             Expr.substConst0 cv.name jv eq.2))) ∧
                      ((if natDivModNames.contains cv.name then
                        match checkDivModEvidenceIndexed fuel pre ev final limit limit2
                            cv.name jv with
                        | .ok _ => .ok (limit2, ⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩)
                        | .error _ => .error ()
                      else .ok (limit2, ⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩)) :
                        SilentM md (Nat × Env md)) =
                        .ok (limit', env') := by
                    by_cases hno : natOpNames.contains cv.name = true
                    · rw [if_pos hno] at h
                      by_cases hev : evidenceDefeqOk ev cv.name = true
                      case neg => simp [hev] at h
                      simp only [hev, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                      rw [natOpGuardIdx_eq hag2, allNatOpStoredOkIdx_eq hag2, substNatOpEqs_eq] at h
                      by_cases hg : (natOpGuard ⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩ cv.name &&
                          (natOpDeps cv.name).all
                            (natOpStoredOk ⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩)) = true
                      case neg => simp [hg] at h
                      simp only [hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                      obtain ⟨hg1, hg2⟩ := Bool.and_eq_true _ _ |>.mp hg
                      cases hcert : certifyNatEqsIndexed fuel final limit
                          ((natOpEquations 0 cv.name).map fun eq =>
                            (Expr.substConst0 cv.name jv eq.1,
                             Expr.substConst0 cv.name jv eq.2)) with
                      | error _ => simp only [hcert] at h; exact nomatch h
                      | ok okB =>
                        simp only [hcert] at h
                        cases okB with
                        | false => exact nomatch h
                        | true =>
                          exact ⟨fun _ => ⟨hg1, hg2, certifyNatEqsIndexed_rulesJ hJ hag hSC hcert⟩, h⟩
                    · rw [if_neg hno] at h
                      exact ⟨fun hc => absurd hc hno, h⟩
                  obtain ⟨hnatJ, hdiv⟩ := hnat
                  by_cases hdm : natDivModNames.contains cv.name = true
                  · rw [if_pos hdm] at hdiv
                    cases hde2 : checkDivModEvidenceIndexed fuel pre ev final limit limit2
                        cv.name jv with
                    | error _ => simp only [hde2] at hdiv; exact nomatch hdiv
                    | ok u =>
                      cases u; simp only [hde2] at hdiv
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj hdiv)
                      refine ⟨hag2, Or.inr ⟨type', jv, hcvJ, hvfJ, rfl, hnatJ, fun _ => ?_⟩⟩
                      unfold checkDivModEvidenceIndexed at hde2
                      simp only [checkDivModRetryIndexed, evidenceProofsFO_eq,
                        divModCertStmtsFO_eq] at hde2
                      rw [divModEnvGuardIdx_eq hag2] at hde2
                      by_cases hdg : divModEnvGuard
                          ⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩ cv.name = true
                      case neg => simp [hdg] at hde2
                      rw [if_pos hdg] at hde2
                      cases hp : evidenceProofs ev cv.name with
                      | none => simp only [hp] at hde2; exact nomatch hde2
                      | some proofs =>
                        simp only [hp, divModCertsGuardIdx_eq hag, evidenceLocalIdx_eq] at hde2
                        by_cases hloc : (divModCertsGuard proofs env cv.name jv &&
                            evidenceLocalTrie (indexedFind? final limit) cv.name jv proofs) = true
                        case neg => simp [hloc] at hde2
                        rw [if_pos hloc] at hde2
                        obtain ⟨hcg, _⟩ := Bool.and_eq_true _ _ |>.mp hloc
                        have hfb :
                            ((if pre = true then
                                match checkDivModCertsIndexed fuel false final limit cv.name jv
                                    (divModCertStmts cv.name) proofs with
                                | .error _ => .error ()
                                | .ok ok =>
                                  match ok with
                                  | true => .ok ()
                                  | false => .error ()
                              else .error ()) : SilentM md Unit) = .ok () →
                            DivModCertsJ J env cv.name jv (divModCertStmts cv.name) proofs := by
                          intro hfb1
                          by_cases hpre : pre = true
                          · rw [if_pos hpre] at hfb1
                            cases hcs2 : checkDivModCertsIndexed fuel false final limit cv.name jv
                                (divModCertStmts cv.name) proofs with
                            | error _ => simp only [hcs2] at hfb1; exact nomatch hfb1
                            | ok okc2 =>
                              simp only [hcs2] at hfb1
                              cases okc2 with
                              | false => exact nomatch hfb1
                              | true => exact checkDivModCertsIndexed_rulesJ hJ hag hSC hcs2
                          · rw [if_neg hpre] at hfb1; exact nomatch hfb1
                        cases hcs : checkDivModCertsIndexed fuel pre final limit cv.name jv
                            (divModCertStmts cv.name) proofs with
                        | error _ =>
                          simp only [hcs] at hde2
                          exact ⟨hdg, proofs, hcg, hfb hde2⟩
                        | ok okc =>
                          simp only [hcs] at hde2
                          cases okc with
                          | false => exact ⟨hdg, proofs, hcg, hfb hde2⟩
                          | true =>
                            exact ⟨hdg, proofs, hcg,
                              checkDivModCertsIndexed_rulesJ hJ hag hSC hcs⟩
                  · rw [if_neg hdm] at hdiv
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj hdiv)
                    exact ⟨hag2, Or.inr ⟨type', jv, hcvJ, hvfJ, rfl, hnatJ,
                      fun hc => absurd hc hdm⟩⟩
  | thmDecl cv value =>
    dsimp only at h
    by_cases hct : cv.name.isCompilerTrust = true
    · rw [if_pos hct] at h; exact nomatch h
    rw [if_neg hct] at h
    cases hccv : checkConstantValIndexed fuel pre final limit cv with
    | error _ => simp only [hccv] at h; exact nomatch h
    | ok cv' =>
      simp only [hccv] at h
      obtain ⟨type', rfl, hcvJ⟩ := checkConstantValIndexed_rulesJ hJ hag hSC hccv
      unfold checkThmValIndexed at h
      simp only [looseBVarsBoundedFO_eq, hasFvarFO_eq, exprAllLevelParamsDefinedFO_eq] at h
      cases hst : inferFast fuel final limit 0 type' with
      | error _ => simp only [hst] at h; exact nomatch h
      | ok stype =>
        simp only [hst] at h
        cases hsort : ensureSortFast fuel final limit 0 stype with
        | error _ => simp only [hsort] at h; exact nomatch h
        | ok u =>
          simp only [hsort] at h
          cases heq0 : Level.isEquivPure fuel u .zero with
          | none => simp only [heq0] at h; exact nomatch h
          | some b0 =>
            simp only [heq0] at h
            cases b0 with
            | false => exact nomatch h
            | true =>
              by_cases hlbv : value.looseBVarsBounded 0 = true
              case neg => simp [hlbv] at h
              simp only [hlbv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              by_cases hfvv : value.hasFvar = true
              · rw [if_pos hfvv] at h; exact nomatch h
              rw [if_neg hfvv] at h
              have hfvvF : value.hasFvar = false := by
                cases hf : value.hasFvar with
                | false => rfl
                | true => exact absurd hf hfvv
              cases hannv : annotateFast fuel final limit pre 0 value with
              | error _ => simp only [hannv] at h; exact nomatch h
              | ok jv =>
                simp only [hannv] at h
                by_cases hlpv : (value.allLevelParamsDefined cv.levelParams &&
                    jv.allLevelParamsDefined cv.levelParams) = true
                case neg => simp [hlpv] at h
                simp only [hlpv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                obtain ⟨_, hlpv2⟩ := Bool.and_eq_true _ _ |>.mp hlpv
                rw [constsResolveIdx_eq hag] at h
                by_cases hcrv : jv.constsResolve env = true
                case neg => simp [hcrv] at h
                simp only [hcrv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                cases hinfv : inferFast fuel final limit 0 jv with
                | error _ => simp only [hinfv] at h; exact nomatch h
                | ok vtype =>
                  simp only [hinfv] at h
                  cases hdev : isDefEqFast fuel final limit 0 vtype type' with
                  | error _ => simp only [hdev] at h; exact nomatch h
                  | ok bde =>
                    simp only [hdev] at h
                    cases bde with
                    | false => exact nomatch h
                    | true =>
                      cases hsl : slotAdvance? final limit
                          (.thmInfo { cv with type := type' } jv) with
                      | none => simp only [hsl] at h; exact nomatch h
                      | some lim' =>
                        simp only [hsl] at h
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
                        obtain ⟨_, hag'⟩ := hag.step_slot hinv hsl
                        refine ⟨hag', Or.inr ⟨type', jv, hcvJ,
                          ⟨stype, u,
                            hJ.infer env 0 type' stype (inferFast_sound hag hSC hst),
                            hJ.sort env 0 stype u (ensureSortFast_sound hag hSC hsort),
                            hJ.isZero u (Level.isEquivPure_zero_sound heq0)⟩,
                          ⟨hlbv, hfvvF,
                            hJ.annot env 0 value jv (annotateFast_sound hag hSC hannv),
                            hlpv2, hcrv, vtype,
                            hJ.infer env 0 jv vtype (inferFast_sound hag hSC hinfv),
                            hJ.defeq env 0 vtype type' (isDefEqFast_sound hag hSC hdev)⟩,
                          by rw [hJ.thmValue value jv]⟩⟩
  | opaqueDecl cv value =>
    dsimp only at h
    by_cases hct : cv.name.isCompilerTrustOpaque = true
    · rw [if_pos hct] at h
      by_cases hpin : (anchorMismatch? cv).isNone = true
      case neg => rw [if_neg hpin] at h; exact nomatch h
      rw [if_pos hpin, hag cv.name] at h
      by_cases hdup : (env.find? cv.name).isSome = true
      · rw [if_pos hdup] at h; exact nomatch h
      rw [if_neg hdup] at h
      by_cases hlb : value.looseBVarsBounded 0 = true
      case neg => simp [hlb] at h
      simp only [hlb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hfv : value.hasFvar = true
      · rw [if_pos hfv] at h; exact nomatch h
      rw [if_neg hfv] at h
      by_cases hlp : value.allLevelParamsDefined cv.levelParams = true
      case neg => simp [hlp] at h
      simp only [hlp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hccv : checkConstantValIndexed fuel pre final limit cv with
      | error _ => simp only [hccv] at h; exact nomatch h
      | ok _ =>
        simp only [hccv] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
        exact ⟨hag, Or.inl rfl⟩
    · rw [if_neg hct] at h
      by_cases hcta : cv.name.isCompilerTrustAxiom = true
      · rw [if_pos hcta] at h; exact nomatch h
      rw [if_neg hcta] at h
      cases hccv : checkConstantValIndexed fuel pre final limit cv with
      | error _ => simp only [hccv] at h; exact nomatch h
      | ok cv' =>
        simp only [hccv] at h
        obtain ⟨type', rfl, hcvJ⟩ := checkConstantValIndexed_rulesJ hJ hag hSC hccv
        unfold checkOpaqueValIndexed at h
        simp only [looseBVarsBoundedFO_eq, hasFvarFO_eq, exprAllLevelParamsDefinedFO_eq] at h
        by_cases hlbv : value.looseBVarsBounded 0 = true
        case neg => simp [hlbv] at h
        simp only [hlbv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hfvv : value.hasFvar = true
        · rw [if_pos hfvv] at h; exact nomatch h
        rw [if_neg hfvv] at h
        have hfvvF : value.hasFvar = false := by
          cases hf : value.hasFvar with
          | false => rfl
          | true => exact absurd hf hfvv
        cases hannv : annotateFast fuel final limit pre 0 value with
        | error _ => simp only [hannv] at h; exact nomatch h
        | ok jv =>
          simp only [hannv] at h
          by_cases hlpv : (value.allLevelParamsDefined cv.levelParams &&
              jv.allLevelParamsDefined cv.levelParams) = true
          case neg => simp [hlpv] at h
          simp only [hlpv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨_, hlpv2⟩ := Bool.and_eq_true _ _ |>.mp hlpv
          rw [constsResolveIdx_eq hag] at h
          by_cases hcrv : jv.constsResolve env = true
          case neg => simp [hcrv] at h
          simp only [hcrv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases hinfv : inferFast fuel final limit 0 jv with
          | error _ => simp only [hinfv] at h; exact nomatch h
          | ok vtype =>
            simp only [hinfv] at h
            cases hdev : isDefEqFast fuel final limit 0 vtype type' with
            | error _ => simp only [hdev] at h; exact nomatch h
            | ok bde =>
              simp only [hdev] at h
              cases bde with
              | false => exact nomatch h
              | true =>
                cases hsl : slotAdvance? final limit (.axiomInfo { cv with type := type' }) with
                | none => simp only [hsl] at h; exact nomatch h
                | some lim' =>
                  simp only [hsl] at h
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
                  obtain ⟨_, hag'⟩ := hag.step_slot hinv hsl
                  exact ⟨hag', Or.inr ⟨type', jv, hcvJ,
                    ⟨hlbv, hfvvF,
                      hJ.annot env 0 value jv (annotateFast_sound hag hSC hannv),
                      hlpv2, hcrv, vtype,
                      hJ.infer env 0 jv vtype (inferFast_sound hag hSC hinfv),
                      hJ.defeq env 0 vtype type' (isDefEqFast_sound hag hSC hdev)⟩,
                    rfl⟩⟩
  | axiomDecl cv =>
    dsimp only at h
    by_cases hqs : (cv.name == quotSoundName) = true
    · rw [if_pos hqs] at h
      by_cases hpin : ConstantInfo.canonEq (.axiomInfo cv)
          (quotBasis.getD 4 (.axiomInfo default)) = true
      · rw [if_pos hpin] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
        exact ⟨hag, Or.inl rfl⟩
      · rw [if_neg hpin] at h; exact nomatch h
    rw [if_neg hqs] at h
    by_cases hct : cv.name.isCompilerTrustAxiom = true
    · rw [if_pos hct] at h
      by_cases hpin : (anchorMismatch? cv).isNone = true
      case neg => rw [if_neg hpin] at h; exact nomatch h
      rw [if_pos hpin, hag cv.name] at h
      by_cases hdup : (env.find? cv.name).isSome = true
      · rw [if_pos hdup] at h; exact nomatch h
      rw [if_neg hdup] at h
      by_cases htc : cv.name.isTrustCompiler = true
      · rw [if_pos htc] at h
        cases hccv : checkConstantValIndexed fuel pre final limit cv with
        | error _ => simp only [hccv] at h; exact nomatch h
        | ok _ =>
          simp only [hccv] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
          exact ⟨hag, Or.inl rfl⟩
      · rw [if_neg htc] at h
        by_cases hnd : LevelParam.nodup cv.levelParams = true
        case neg => simp [hnd] at h
        simp only [hnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hlb : cv.type.looseBVarsBounded 0 = true
        case neg => simp [hlb] at h
        simp only [hlb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hfv : cv.type.hasFvar = true
        · rw [if_pos hfv] at h; exact nomatch h
        rw [if_neg hfv] at h
        by_cases hlp : cv.type.allLevelParamsDefined cv.levelParams = true
        case neg => simp [hlp] at h
        simp only [hlp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
        exact ⟨hag, Or.inl rfl⟩
    rw [if_neg hct] at h
    by_cases hcto : cv.name.isCompilerTrustOpaque = true
    · rw [if_pos hcto] at h; exact nomatch h
    rw [if_neg hcto] at h
    cases hccv : checkConstantValIndexed fuel pre final limit cv with
    | error _ => simp only [hccv] at h; exact nomatch h
    | ok cvA =>
      simp only [hccv] at h
      obtain ⟨type', rfl, hcvJ⟩ := checkConstantValIndexed_rulesJ hJ hag hSC hccv
      rw [stdAxiomOkIdx_eq hag] at h
      by_cases hstd : stdAxiomOk env { cv with type := type' } = true
      · rw [if_pos hstd] at h
        cases hsl : slotAdvance? final limit (.axiomInfo { cv with type := type' }) with
        | none => simp only [hsl] at h; exact nomatch h
        | some lim' =>
          simp only [hsl] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
          obtain ⟨_, hag'⟩ := hag.step_slot hinv hsl
          exact ⟨hag', Or.inr (Or.inr ⟨type', hcvJ, Or.inl ⟨hstd, rfl⟩⟩)⟩
      · rw [if_neg hstd] at h
        by_cases hpc : (cv.name == propextName || cv.name == choiceName) = true
        · rw [if_pos hpc] at h; exact nomatch h
        rw [if_neg hpc] at h
        by_cases htol : (cv.name == sorryAxName) = true
        · rw [if_pos htol] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
          exact ⟨hag, Or.inl rfl⟩
        · rw [if_neg htol] at h; exact nomatch h
  | basisDecl kind =>
    dsimp only at h
    obtain ⟨hag', hbr⟩ := checkBasisDeclIndexed_sound hinv hag h
    exact ⟨hag', Or.inr hbr⟩
  | indDecl block nP =>
    dsimp only at h
    rw [indShapeOkIdx_eq hag] at h
    by_cases hsh : indShapeOk env.find? block = true
    case neg => simp [hsh] at h
    simp only [hsh, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hpin : basisPinHit block with
    | some kind =>
      simp only [hpin] at h
      obtain ⟨hag', hbr⟩ := checkBasisDeclIndexed_sound hinv hag h
      refine ⟨hag', Or.inr ?_⟩
      show (match basisPinHit block with
        | some kind => DeclBasisRun env kind env'
        | none => _)
      rw [hpin]
      exact hbr
    | none =>
      simp only [hpin] at h
      by_cases hnp : indParamsOk nP block = true
      case neg => rw [if_neg hnp] at h; exact nomatch h
      rw [if_pos hnp] at h
      have hfinish : ∀ e2,
          ((∃ p₀, nativeParts? nP block = some p₀ ∧ DeclNativeRunJ J env p₀ e2) ∨
            DeclIndRunJ J env block e2) →
          ((let k := e2.consts.length - env.consts.length
           let added := e2.consts.take k
           if e2.consts.drop k == env.consts then
             match slotAdvanceRev? final limit added with
             | some limit' => .ok (limit', e2)
             | none => .error ()
           else .error ()) : SilentM md (Nat × Env md)) = .ok (limit', env') →
          EnvAgree final limit' env' ∧
          (env' = env ∨
           DeclRunJ J
             (fun b nP e₂ =>
               (∃ p₀, nativeParts? nP b = some p₀ ∧ DeclNativeRunJ J env p₀ e₂) ∨
               DeclIndRunJ J env b e₂)
             env (.indDecl block nP) env') := by
        intro e2 hind hfin
        dsimp only at hfin
        generalize e2.consts.length - env.consts.length = k at hfin
        by_cases hdrop : (e2.consts.drop k == env.consts) = true
        · rw [if_pos hdrop] at hfin
          cases hsl : slotAdvanceRev? final limit (e2.consts.take k) with
          | none => simp only [hsl] at hfin; exact nomatch hfin
          | some lim' =>
            simp only [hsl] at hfin
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj hfin)
            have hsplit : e2 = ⟨e2.consts.take k ++ env.consts⟩ := by
              cases e2; simp only [Env.mk.injEq]
              rw [← eq_of_beq hdrop, List.take_append_drop]
            have hag' : EnvAgree final lim' e2 := by
              rw [hsplit]
              exact hag.step_slots_rev hinv hsl
            refine ⟨hag', Or.inr ?_⟩
            show (match basisPinHit block with
              | some kind => DeclBasisRun env kind e2
              | none =>
                (∃ p₀, nativeParts? nP block = some p₀ ∧ DeclNativeRunJ J env p₀ e2) ∨
                DeclIndRunJ J env block e2)
            rw [hpin]
            exact hind
        · rw [if_neg hdrop] at hfin; exact nomatch hfin
      rw [nativeParts?FO_eq] at h
      cases hnat : nativeParts? nP block with
      | some p =>
        simp only [hnat] at h
        by_cases hmod : (indexedFind? final limit (auxKey p.cvT.name .model)).isSome = true
        · rw [if_pos hmod] at h
          cases hres : checkModeledFO env block with
          | error _ => simp only [hres] at h; exact nomatch h
          | ok e2 =>
            simp only [hres] at h
            rw [checkModeledFO_eq] at hres
            exact hfinish e2
              (Or.inr (checkModeledFast_rulesJ (fastOpsPack_of_rulesPack hJ fastCheckFuel false) hSC hres)) h
        · rw [if_neg hmod] at h
          cases hres : checkNativeFast env p with
          | error _ => simp only [hres] at h; exact nomatch h
          | ok e2 =>
            simp only [hres] at h
            rw [checkNativeFast_eq] at hres
            exact hfinish e2
              (Or.inl ⟨p, hnat, checkNative_fast_rulesJ (fastOpsPack_of_rulesPack hJ fastCheckFuel false) hSC hres⟩) h
      | none =>
        simp only [hnat] at h
        cases hres : checkModeledFO env block with
        | error _ => simp only [hres] at h; exact nomatch h
        | ok e2 =>
          simp only [hres] at h
          rw [checkModeledFO_eq] at hres
          exact hfinish e2
            (Or.inr (checkModeledFast_rulesJ (fastOpsPack_of_rulesPack hJ fastCheckFuel false) hSC hres)) h
  | quotDecl k cv =>
    dsimp only at h
    by_cases hqp : quotPinHit k cv = true
    case neg => rw [if_neg hqp] at h; exact nomatch h
    rw [if_pos hqp] at h
    cases k with
    | type =>
      dsimp only at h
      obtain ⟨hag', hbr⟩ := checkBasisDeclIndexed_sound hinv hag h
      exact ⟨hag', Or.inr hbr⟩
    | ctor | lift | ind | sound =>
      dsimp only at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
      exact ⟨hag, Or.inl rfl⟩

/-! ## Policy collapse and compositional append theorems (`3.6`) -/

theorem checkDeclIndexedUnder_strict (fuel : Nat) (pre : Bool) (ev : Evidences md)
    (final : FinalTrie md) (st : Nat × Env md) (d : Declaration md) :
    checkDeclIndexedUnder .strict fuel pre ev final st d =
      checkDeclIndexed fuel pre ev final st d := by
  cases d <;> rfl

theorem checkDeclIndexedUnder_of_userAxiom?_none (policy : Cached.AxiomPolicy)
    (fuel : Nat) (pre : Bool) (ev : Evidences md) (final : FinalTrie md)
    (st : Nat × Env md) {d : Declaration md} (h : d.userAxiom? = none) :
    checkDeclIndexedUnder policy fuel pre ev final st d =
      checkDeclIndexed fuel pre ev final st d := by
  cases d with
  | axiomDecl cv =>
    have he : cv.name.isCustomAxiomEligible = false := by
      cases hk : cv.name.isCustomAxiomEligible with
      | false => rfl
      | true => simp [Declaration.userAxiom?, hk] at h
    have ha : policy.admits cv.name = false :=
      Cached.AxiomPolicy.admits_of_not_eligible policy he
    simp [checkDeclIndexedUnder, ha]
  | _ => rfl

theorem checkDeclsIndexedUnderLoop_of_nil (policy : Cached.AxiomPolicy)
    (fuel : Nat) (pre : Bool) (ev : Evidences md) (final : FinalTrie md) :
    ∀ (st : Nat × Env md) {ds : List (Declaration md)},
      userAxiomsOfDecls ds = [] →
      checkDeclsIndexedUnderLoop policy fuel pre ev final st ds =
        checkDeclsIndexedLoop fuel pre ev final st ds
  | _, [], _ => rfl
  | st, d :: ds, hnil => by
    unfold userAxiomsOfDecls at hnil
    simp only [List.filterMap_cons] at hnil
    cases hd : d.userAxiom? with
    | some _ => simp only [hd] at hnil; exact nomatch hnil
    | none =>
      simp only [hd] at hnil
      simp only [checkDeclsIndexedUnderLoop, checkDeclsIndexedLoop,
        checkDeclIndexedUnder_of_userAxiom?_none policy fuel pre ev final st hd]
      cases checkDeclIndexed fuel pre ev final st d with
      | error _ => rfl
      | ok st' => exact checkDeclsIndexedUnderLoop_of_nil policy fuel pre ev final st' hnil

/-- Compositional list-append theorem for `checkDeclsIndexedLoop` (enabling sharded proofs
over ONE shared immutable `final` trie). -/
theorem checkDeclsIndexedLoop_append (fuel : Nat) (pre : Bool) (ev : Evidences md)
    (final : FinalTrie md) :
    ∀ (ds₁ ds₂ : List (Declaration md)) (st₀ st₂ : Nat × Env md),
      checkDeclsIndexedLoop fuel pre ev final st₀ (ds₁ ++ ds₂) = .ok st₂ ↔
        ∃ st₁, checkDeclsIndexedLoop fuel pre ev final st₀ ds₁ = .ok st₁ ∧
          checkDeclsIndexedLoop fuel pre ev final st₁ ds₂ = .ok st₂
  | [], ds₂, st₀, st₂ => by
    simp only [List.nil_append, checkDeclsIndexedLoop, SilentM.ok.injEq]
    exact ⟨fun h => ⟨st₀, rfl, h⟩, fun ⟨_, h1, h2⟩ => h1 ▸ h2⟩
  | d :: ds₁, ds₂, st₀, st₂ => by
    simp only [List.cons_append, checkDeclsIndexedLoop]
    cases checkDeclIndexed fuel pre ev final st₀ d with
    | error _ => exact ⟨(fun h => nomatch h), (fun ⟨_, h1, _⟩ => nomatch h1)⟩
    | ok st' => exact checkDeclsIndexedLoop_append fuel pre ev final ds₁ ds₂ st' st₂

/-- Compositional list-append theorem for `checkDeclsFrom` (`3.6`). -/
theorem checkDeclsFrom_append (mode : CheckMode) (F : Nat) (ev : Evidences md) :
    ∀ (ds₁ ds₂ : List (Declaration md)) (env₀ env₂ : Env md),
      checkDeclsFrom mode F ev env₀ (ds₁ ++ ds₂) = .ok env₂ ↔
        ∃ env₁, checkDeclsFrom mode F ev env₀ ds₁ = .ok env₁ ∧
          checkDeclsFrom mode F ev env₁ ds₂ = .ok env₂
  | [], ds₂, env₀, env₂ => by
    simp only [List.nil_append, checkDeclsFrom, List.foldlM, pure, Except.pure, Except.ok.injEq]
    exact ⟨fun h => ⟨env₀, rfl, h⟩, fun ⟨_, h1, h2⟩ => h1 ▸ h2⟩
  | d :: ds₁, ds₂, env₀, env₂ => by
    simp only [List.cons_append, checkDeclsFrom, List.foldlM, Bind.bind, Except.bind]
    cases checkDecl mode (fueledOps mode F) ev env₀ d with
    | error _ => exact ⟨(fun h => nomatch h), (fun ⟨_, h1, _⟩ => nomatch h1)⟩
    | ok env' => exact checkDeclsFrom_append mode F ev ds₁ ds₂ env' env₂

/-! ## Soundness of `declAnchorOkFO` against `Declaration.anchorMismatch?` -/

@[simp] theorem constantInfoToConstantValFO_eq (ci : ConstantInfo md) :
    constantInfoToConstantValFO ci = ci.toConstantVal := by
  cases ci <;> rfl

theorem indBlockAnchorsOkFO_implies_none :
    ∀ {block : List (ConstantInfo md)},
      indBlockAnchorsOkFO block = true →
      (block.findSome? fun ci =>
        let cv := ci.toConstantVal
        if cv.name.isCompilerTrust then some cv.name else Ix.Kernel.anchorMismatch? cv) = none
  | [], _ => rfl
  | ci :: rest, h => by
    unfold indBlockAnchorsOkFO at h
    simp only [constantInfoToConstantValFO_eq, keyIsCompilerTrustFO_eq, keyEqFO_eq,
      anchorMismatch?FO_eq] at h
    by_cases hct : (ci.toConstantVal.name.isCompilerTrust ||
        (ci.toConstantVal.name == sorryAxName)) = true
    · rw [if_pos hct] at h; exact nomatch h
    · rw [if_neg hct] at h
      have hctF : ci.toConstantVal.name.isCompilerTrust = false := by
        cases hc : ci.toConstantVal.name.isCompilerTrust with
        | false => rfl
        | true => exact absurd (by simp [hc]) hct
      cases ham : Ix.Kernel.anchorMismatch? ci.toConstantVal with
      | some _ => rw [ham] at h; exact nomatch h
      | none =>
        rw [ham] at h
        simp only [List.findSome?_cons, hctF, Bool.false_eq_true, ↓reduceIte, ham]
        exact indBlockAnchorsOkFO_implies_none h

/-- `declAnchorOkFO d = true` strictly implies `d.anchorMismatch? = none` across all
declaration constructors. -/
theorem declAnchorOkFO_implies_anchorMismatch?_none {d : Declaration md}
    (h : declAnchorOkFO d = true) : d.anchorMismatch? = none := by
  cases d with
  | axiomDecl cv =>
    unfold declAnchorOkFO at h
    simp only [keyIsCompilerTrustOpaqueFO_eq, anchorMismatch?FO_eq] at h
    simp only [Declaration.anchorMismatch?]
    by_cases hco : cv.name.isCompilerTrustOpaque = true
    · rw [if_pos hco] at h; exact nomatch h
    · rw [if_neg hco] at h ⊢
      cases ham : Ix.Kernel.anchorMismatch? cv with
      | none => rfl
      | some _ => rw [ham] at h; exact nomatch h
  | opaqueDecl cv _ =>
    unfold declAnchorOkFO at h
    simp only [keyIsCompilerTrustAxiomFO_eq, keyEqFO_eq, anchorMismatch?FO_eq] at h
    simp only [Declaration.anchorMismatch?]
    by_cases hca : (cv.name.isCompilerTrustAxiom || (cv.name == sorryAxName)) = true
    · rw [if_pos hca] at h; exact nomatch h
    · rw [if_neg hca] at h
      have hcaF : cv.name.isCompilerTrustAxiom = false := by
        cases hc : cv.name.isCompilerTrustAxiom with
        | false => rfl
        | true => exact absurd (by simp [hc]) hca
      simp only [hcaF, Bool.false_eq_true, ↓reduceIte]
      cases ham : Ix.Kernel.anchorMismatch? cv with
      | none => rfl
      | some _ => rw [ham] at h; exact nomatch h
  | defnDecl cv _ _ =>
    unfold declAnchorOkFO at h
    simp only [keyIsCompilerTrustFO_eq, keyEqFO_eq, anchorMismatch?FO_eq] at h
    simp only [Declaration.anchorMismatch?]
    by_cases hct : (cv.name.isCompilerTrust || (cv.name == sorryAxName)) = true
    · rw [if_pos hct] at h; exact nomatch h
    · rw [if_neg hct] at h
      have hctF : cv.name.isCompilerTrust = false := by
        cases hc : cv.name.isCompilerTrust with
        | false => rfl
        | true => exact absurd (by simp [hc]) hct
      simp only [hctF, Bool.false_eq_true, ↓reduceIte]
      cases ham : Ix.Kernel.anchorMismatch? cv with
      | none => rfl
      | some _ => rw [ham] at h; exact nomatch h
  | thmDecl cv _ =>
    unfold declAnchorOkFO at h
    simp only [keyIsCompilerTrustFO_eq, keyEqFO_eq, anchorMismatch?FO_eq] at h
    simp only [Declaration.anchorMismatch?]
    by_cases hct : (cv.name.isCompilerTrust || (cv.name == sorryAxName)) = true
    · rw [if_pos hct] at h; exact nomatch h
    · rw [if_neg hct] at h
      have hctF : cv.name.isCompilerTrust = false := by
        cases hc : cv.name.isCompilerTrust with
        | false => rfl
        | true => exact absurd (by simp [hc]) hct
      simp only [hctF, Bool.false_eq_true, ↓reduceIte]
      cases ham : Ix.Kernel.anchorMismatch? cv with
      | none => rfl
      | some _ => rw [ham] at h; exact nomatch h
  | indDecl block _ =>
    unfold declAnchorOkFO at h
    exact indBlockAnchorsOkFO_implies_none h
  | quotDecl _ cv =>
    unfold declAnchorOkFO at h
    simp only [keyIsCompilerTrustFO_eq, keyEqFO_eq, anchorMismatch?FO_eq] at h
    simp only [Declaration.anchorMismatch?]
    by_cases hct : (cv.name.isCompilerTrust || (cv.name == sorryAxName)) = true
    · rw [if_pos hct] at h; exact nomatch h
    · rw [if_neg hct] at h
      have hctF : cv.name.isCompilerTrust = false := by
        cases hc : cv.name.isCompilerTrust with
        | false => rfl
        | true => exact absurd (by simp [hc]) hct
      simp only [hctF, Bool.false_eq_true, ↓reduceIte]
      cases ham : Ix.Kernel.anchorMismatch? cv with
      | none => rfl
      | some _ => rw [ham] at h; exact nomatch h
  | basisDecl _ => rfl

/-- Every declaration accepted by `checkDeclIndexed` passes `declAnchorOkFO` and
`Declaration.anchorMismatch? = none`. -/
theorem checkDeclIndexed_declAnchorOk {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {final : FinalTrie md} {st st' : Nat × Env md} {d : Declaration md}
    (h : checkDeclIndexed fuel pre ev final st d = .ok st') :
    declAnchorOkFO d = true ∧ d.anchorMismatch? = none := by
  unfold checkDeclIndexed at h
  cases hanc : declAnchorOkFO d with
  | false => simp [hanc] at h
  | true => exact ⟨rfl, declAnchorOkFO_implies_anchorMismatch?_none hanc⟩

end Ix.Kernel
