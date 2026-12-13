module

public import IxCK.Kernel.Checker.TrieCheck
public import IxCK.Kernel.Verify.Indexed

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3200000

public section

/-!
# Soundness of the zero-oracle growing-trie checker (`IxCK/Kernel/Checker/TrieCheck.lean`)

Proves:
* `mkTrieOfEnv_agree`: `EnvAgree (mkTrieOfEnv env₀) 0 env₀` holds unconditionally
  for ANY `env₀`.
* `checkDeclTrie_step`: every accepting step preserves `EnvAgree trie 0 env`
  (zero `FinalTrieInv` required!) and produces either an inert no-op or a
  `Semantics.DeclRunJ J` step for any `RulesPack J`.
* Policy-collapse (`checkDeclTrieUnder_strict`, `checkDeclTrieUnder_of_userAxiom?_none`,
  `checkDeclsTrieUnderLoop_of_nil`) and list-append composition (`checkDeclsTrieLoop_append`).
-/

namespace Ix.Kernel

open Ix.Kernel.Semantics

private theorem installBasisListTrie_sound :
    ∀ {cis : List (ConstantInfo md)} {trie trie' : FinalTrie md} {env env' : Env md},
      trie.WF → EnvAgree trie 0 env →
      installBasisListTrie (trie, env) cis = .ok (trie', env') →
      trie'.WF ∧ EnvAgree trie' 0 env' ∧ BasisInstallRun env cis env'
  | [], _, _, _, _, hwf, hag, h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
    exact ⟨hwf, hag, rfl⟩
  | ci :: rest, trie, trie', env, env', hwf, hag, h => by
    simp only [installBasisListTrie] at h
    cases h1 : installBasisDeclTrie (trie, env) ci with
    | error _ => simp only [h1] at h; exact nomatch h
    | ok st1 =>
      obtain ⟨trie1, env1⟩ := st1
      simp only [h1] at h
      unfold installBasisDeclTrie at h1
      dsimp only at h1
      rw [hag ci.name] at h1
      by_cases hnone : (env.find? ci.name).isNone = true
      · rw [if_pos hnone] at h1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h1)
        obtain ⟨hwf', hag', hchain⟩ := installBasisListTrie_sound
          (FinalTrie.WF_overlay hwf ci) (hag.overlay hwf ci) h
        exact ⟨hwf', hag', hnone, hchain⟩
      · rw [if_neg hnone] at h1; exact nomatch h1

theorem checkBasisDeclTrie_sound {trie trie' : FinalTrie md} {env env' : Env md}
    {kind : BasisKind} (hwf : trie.WF) (hag : EnvAgree trie 0 env)
    (h : checkBasisDeclTrie (trie, env) kind = .ok (trie', env')) :
    trie'.WF ∧ EnvAgree trie' 0 env' ∧ DeclBasisRun env kind env' := by
  unfold checkBasisDeclTrie at h
  dsimp only at h
  simp only [basisKindIsQuotFO_eq, optIsEqAFO_eq] at h
  by_cases hq : (kind == .quotK) = true
  · rw [if_pos hq] at h
    obtain rfl := eq_of_beq hq
    rw [hag eqName] at h
    by_cases he : (env.find? eqName == some eqA) = true
    · rw [if_pos he] at h
      obtain ⟨hwf', hag', hch⟩ := installBasisListTrie_sound hwf hag h
      exact ⟨hwf', hag', fun _ => eq_of_beq he, hch⟩
    · rw [if_neg he] at h; exact nomatch h
  · rw [if_neg hq] at h
    obtain ⟨hwf', hag', hch⟩ := installBasisListTrie_sound hwf hag h
    have hne : kind ≠ .quotK := fun hk => hq (beq_iff_eq.mpr hk)
    exact ⟨hwf', hag', fun hk => absurd hk hne, hch⟩

/-- **Per-declaration step soundness for `checkDeclTrie`**:
every accepted declaration against `(trie, env)` (with `trie.WF`,
`EnvAgree trie 0 env`, and `StoreClosed env`) preserves `trie'.WF ∧ EnvAgree trie' 0 env'`
and either is an inert no-op (`env' = env`) or yields a `Semantics.DeclRunJ J` step. -/
theorem checkDeclTrie_step {J : Judgements md} (hJ : RulesPack J)
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {trie trie' : FinalTrie md} {env env' : Env md} {d : Declaration md}
    (hwf : trie.WF) (hag : EnvAgree trie 0 env) (hSC : StoreClosed env)
    (h : checkDeclTrie fuel pre ev (trie, env) d = .ok (trie', env')) :
    trie'.WF ∧ EnvAgree trie' 0 env' ∧
    (env' = env ∨
     DeclRunJ J
       (fun b nP e₂ =>
         (∃ p₀, nativeParts? nP b = some p₀ ∧ DeclNativeRunJ J env p₀ e₂) ∨
         DeclIndRunJ J env b e₂)
       env d env') := by
  unfold checkDeclTrie at h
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
    cases hccv : checkConstantValIndexed fuel pre trie 0 cv with
    | error _ => simp only [hccv] at h; exact nomatch h
    | ok cv' =>
      simp only [hccv] at h
      obtain ⟨type', rfl, hcvJ⟩ := checkConstantValIndexed_rulesJ hJ hag hSC hccv
      cases hdef : checkDefnValTrie fuel pre trie env { cv with type := type' } value hint with
      | error _ => simp only [hdef] at h; exact nomatch h
      | ok res =>
        obtain ⟨trie2, env2, value'⟩ := res
        simp only [hdef] at h
        unfold checkDefnValTrie at hdef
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
        cases hannv : annotateFast fuel trie 0 pre 0 value with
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
          cases hinfv : inferFast fuel trie 0 0 jv with
          | error _ => simp only [hinfv] at hdef; exact nomatch hdef
          | ok vtype =>
            simp only [hinfv] at hdef
            cases hdev : isDefEqFast fuel trie 0 0 vtype type' with
            | error _ => simp only [hdev] at hdef; exact nomatch hdef
            | ok bde =>
              simp only [hdev] at hdef
              cases bde with
              | false => exact nomatch hdef
              | true =>
                have htri := SilentM.ok.inj hdef
                have htrie : trie.overlay (.defnInfo { cv with type := type' } jv hint) = trie2 :=
                  congrArg Prod.fst htri
                have henv : (⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩ : Env md) = env2 :=
                  congrArg (fun p => p.2.1) htri
                have hval : jv = value' := congrArg (fun p => p.2.2) htri
                subst trie2; subst env2; subst value'
                have hwf2 : (trie.overlay (.defnInfo { cv with type := type' } jv hint)).WF :=
                  FinalTrie.WF_overlay hwf _
                have hag2 : EnvAgree (trie.overlay (.defnInfo { cv with type := type' } jv hint)) 0
                    ⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩ :=
                  hag.overlay hwf _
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
                      match checkDivModEvidenceTrie fuel pre ev trie
                          (trie.overlay (.defnInfo { cv with type := type' } jv hint))
                          cv.name jv with
                      | .ok _ => .ok (trie.overlay (.defnInfo { cv with type := type' } jv hint),
                          ⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩)
                      | .error _ => .error ()
                    else .ok (trie.overlay (.defnInfo { cv with type := type' } jv hint),
                        ⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩)) :
                      SilentM md (FinalTrie md × Env md)) =
                      .ok (trie', env') := by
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
                    cases hcert : certifyNatEqsIndexed fuel trie 0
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
                  cases hde2 : checkDivModEvidenceTrie fuel pre ev trie
                      (trie.overlay (.defnInfo { cv with type := type' } jv hint))
                      cv.name jv with
                  | error _ => simp only [hde2] at hdiv; exact nomatch hdiv
                  | ok u =>
                    cases u; simp only [hde2] at hdiv
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj hdiv)
                    refine ⟨hwf2, hag2, Or.inr ⟨type', jv, hcvJ, hvfJ, rfl, hnatJ, fun _ => ?_⟩⟩
                    unfold checkDivModEvidenceTrie at hde2
                    simp only [checkDivModRetryIndexed, evidenceProofsFO_eq,
                      divModCertStmtsFO_eq] at hde2
                    rw [divModEnvGuardIdx_eq hag2] at hde2
                    by_cases hdg : divModEnvGuard
                        ⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩ cv.name = true
                    case neg => simp [hdg] at hde2
                    simp only [hdg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hde2
                    cases hp : evidenceProofs ev cv.name with
                    | none => simp only [hp] at hde2; exact nomatch hde2
                    | some proofs =>
                      simp only [hp, divModCertsGuardIdx_eq hag, evidenceLocalIdx_eq] at hde2
                      by_cases hloc : (divModCertsGuard proofs env cv.name jv &&
                          evidenceLocalTrie (indexedFind? trie 0) cv.name jv proofs) = true
                      case neg => simp [hloc] at hde2
                      simp only [hloc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hde2
                      obtain ⟨hcg, _⟩ := Bool.and_eq_true _ _ |>.mp hloc
                      have hfb :
                          ((if pre = true then
                              match checkDivModCertsIndexed fuel false trie 0 cv.name jv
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
                          cases hcs2 : checkDivModCertsIndexed fuel false trie 0 cv.name jv
                              (divModCertStmts cv.name) proofs with
                          | error _ => simp only [hcs2] at hfb1; exact nomatch hfb1
                          | ok okc2 =>
                            simp only [hcs2] at hfb1
                            cases okc2 with
                            | false => exact nomatch hfb1
                            | true => exact checkDivModCertsIndexed_rulesJ hJ hag hSC hcs2
                        · rw [if_neg hpre] at hfb1; exact nomatch hfb1
                      cases hcs : checkDivModCertsIndexed fuel pre trie 0 cv.name jv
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
                  exact ⟨hwf2, hag2, Or.inr ⟨type', jv, hcvJ, hvfJ, rfl, hnatJ,
                    fun hc => absurd hc hdm⟩⟩
  | thmDecl cv value =>
    dsimp only at h
    by_cases hct : cv.name.isCompilerTrust = true
    · rw [if_pos hct] at h; exact nomatch h
    rw [if_neg hct] at h
    cases hccv : checkConstantValIndexed fuel pre trie 0 cv with
    | error _ => simp only [hccv] at h; exact nomatch h
    | ok cv' =>
      simp only [hccv] at h
      obtain ⟨type', rfl, hcvJ⟩ := checkConstantValIndexed_rulesJ hJ hag hSC hccv
      unfold checkThmValTrie at h
      simp only [looseBVarsBoundedFO_eq, hasFvarFO_eq, exprAllLevelParamsDefinedFO_eq] at h
      cases hst : inferFast fuel trie 0 0 type' with
      | error _ => simp only [hst] at h; exact nomatch h
      | ok stype =>
        simp only [hst] at h
        cases hsort : ensureSortFast fuel trie 0 0 stype with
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
              cases hannv : annotateFast fuel trie 0 pre 0 value with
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
                cases hinfv : inferFast fuel trie 0 0 jv with
                | error _ => simp only [hinfv] at h; exact nomatch h
                | ok vtype =>
                  simp only [hinfv] at h
                  cases hdev : isDefEqFast fuel trie 0 0 vtype type' with
                  | error _ => simp only [hdev] at h; exact nomatch h
                  | ok bde =>
                    simp only [hdev] at h
                    cases bde with
                    | false => exact nomatch h
                    | true =>
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
                      refine ⟨FinalTrie.WF_overlay hwf _, hag.overlay hwf _, Or.inr ⟨type', jv, hcvJ,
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
      cases hccv : checkConstantValIndexed fuel pre trie 0 cv with
      | error _ => simp only [hccv] at h; exact nomatch h
      | ok _ =>
        simp only [hccv] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
        exact ⟨hwf, hag, Or.inl rfl⟩
    · rw [if_neg hct] at h
      by_cases hcta : cv.name.isCompilerTrustAxiom = true
      · rw [if_pos hcta] at h; exact nomatch h
      rw [if_neg hcta] at h
      cases hccv : checkConstantValIndexed fuel pre trie 0 cv with
      | error _ => simp only [hccv] at h; exact nomatch h
      | ok cv' =>
        simp only [hccv] at h
        obtain ⟨type', rfl, hcvJ⟩ := checkConstantValIndexed_rulesJ hJ hag hSC hccv
        unfold checkOpaqueValTrie at h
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
        cases hannv : annotateFast fuel trie 0 pre 0 value with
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
          cases hinfv : inferFast fuel trie 0 0 jv with
          | error _ => simp only [hinfv] at h; exact nomatch h
          | ok vtype =>
            simp only [hinfv] at h
            cases hdev : isDefEqFast fuel trie 0 0 vtype type' with
            | error _ => simp only [hdev] at h; exact nomatch h
            | ok bde =>
              simp only [hdev] at h
              cases bde with
              | false => exact nomatch h
              | true =>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
                exact ⟨FinalTrie.WF_overlay hwf _, hag.overlay hwf _, Or.inr ⟨type', jv, hcvJ,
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
        exact ⟨hwf, hag, Or.inl rfl⟩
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
        cases hccv : checkConstantValIndexed fuel pre trie 0 cv with
        | error _ => simp only [hccv] at h; exact nomatch h
        | ok _ =>
          simp only [hccv] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
          exact ⟨hwf, hag, Or.inl rfl⟩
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
        exact ⟨hwf, hag, Or.inl rfl⟩
    rw [if_neg hct] at h
    by_cases hcto : cv.name.isCompilerTrustOpaque = true
    · rw [if_pos hcto] at h; exact nomatch h
    rw [if_neg hcto] at h
    cases hccv : checkConstantValIndexed fuel pre trie 0 cv with
    | error _ => simp only [hccv] at h; exact nomatch h
    | ok cvA =>
      simp only [hccv] at h
      obtain ⟨type', rfl, hcvJ⟩ := checkConstantValIndexed_rulesJ hJ hag hSC hccv
      rw [stdAxiomOkIdx_eq hag] at h
      by_cases hstd : stdAxiomOk env { cv with type := type' } = true
      · rw [if_pos hstd] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
        exact ⟨FinalTrie.WF_overlay hwf _, hag.overlay hwf _, Or.inr (Or.inr ⟨type', hcvJ, Or.inl ⟨hstd, rfl⟩⟩)⟩
      · rw [if_neg hstd] at h
        by_cases hpc : (cv.name == propextName || cv.name == choiceName) = true
        · rw [if_pos hpc] at h; exact nomatch h
        rw [if_neg hpc] at h
        by_cases htol : (cv.name == sorryAxName) = true
        · rw [if_pos htol] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
          exact ⟨hwf, hag, Or.inl rfl⟩
        · rw [if_neg htol] at h; exact nomatch h
  | basisDecl kind =>
    dsimp only at h
    obtain ⟨hwf', hag', hbr⟩ := checkBasisDeclTrie_sound hwf hag h
    exact ⟨hwf', hag', Or.inr hbr⟩
  | indDecl block nP =>
    dsimp only at h
    rw [indShapeOkIdx_eq hag] at h
    by_cases hsh : indShapeOk env.find? block = true
    case neg => simp [hsh] at h
    simp only [hsh, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hpin : basisPinHit block with
    | some kind =>
      simp only [hpin] at h
      obtain ⟨hwf', hag', hbr⟩ := checkBasisDeclTrie_sound hwf hag h
      refine ⟨hwf', hag', Or.inr ?_⟩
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
             .ok (trie.overlayList added, e2)
           else .error ()) : SilentM md (FinalTrie md × Env md)) = .ok (trie', env') →
          trie'.WF ∧ EnvAgree trie' 0 env' ∧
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
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj hfin)
          have hsplit : e2 = ⟨e2.consts.take k ++ env.consts⟩ := by
            cases e2; simp only [Env.mk.injEq]
            rw [← eq_of_beq hdrop, List.take_append_drop]
          have hwf' : (trie.overlayList (e2.consts.take k)).WF :=
            FinalTrie.WF_overlayList hwf (e2.consts.take k)
          have hag' : EnvAgree (trie.overlayList (e2.consts.take k)) 0 e2 := by
            have h0 := EnvAgree.overlayList hwf (e2.consts.take k) hag
            rwa [← hsplit] at h0
          refine ⟨hwf', hag', Or.inr ?_⟩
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
        by_cases hmod : (indexedFind? trie 0 (auxKey p.cvT.name .model)).isSome = true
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
      obtain ⟨hwf', hag', hbr⟩ := checkBasisDeclTrie_sound hwf hag h
      exact ⟨hwf', hag', Or.inr hbr⟩
    | ctor | lift | ind | sound =>
      dsimp only at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
      exact ⟨hwf, hag, Or.inl rfl⟩

/-! ## Policy collapse and list-append composition -/

theorem checkDeclTrieUnder_strict (fuel : Nat) (pre : Bool) (ev : Evidences md)
    (st : FinalTrie md × Env md) (d : Declaration md) :
    checkDeclTrieUnder .strict fuel pre ev st d = checkDeclTrie fuel pre ev st d := by
  cases d <;> rfl

theorem checkDeclTrieUnder_of_userAxiom?_none (policy : Cached.AxiomPolicy)
    (fuel : Nat) (pre : Bool) (ev : Evidences md)
    (st : FinalTrie md × Env md) {d : Declaration md} (h : d.userAxiom? = none) :
    checkDeclTrieUnder policy fuel pre ev st d = checkDeclTrie fuel pre ev st d := by
  cases d with
  | axiomDecl cv =>
    have he : cv.name.isCustomAxiomEligible = false := by
      cases hk : cv.name.isCustomAxiomEligible with
      | false => rfl
      | true => simp [Declaration.userAxiom?, hk] at h
    have ha : policy.admits cv.name = false :=
      Cached.AxiomPolicy.admits_of_not_eligible policy he
    simp [checkDeclTrieUnder, ha]
  | _ => rfl

theorem checkDeclsTrieUnderLoop_of_nil (policy : Cached.AxiomPolicy)
    (fuel : Nat) (pre : Bool) (ev : Evidences md) :
    ∀ (st : FinalTrie md × Env md) {ds : List (Declaration md)},
      userAxiomsOfDecls ds = [] →
      checkDeclsTrieUnderLoop policy fuel pre ev st ds =
        checkDeclsTrieLoop fuel pre ev st ds
  | _, [], _ => rfl
  | st, d :: ds, hnil => by
    unfold userAxiomsOfDecls at hnil
    simp only [List.filterMap_cons] at hnil
    cases hd : d.userAxiom? with
    | some _ => simp only [hd] at hnil; exact nomatch hnil
    | none =>
      simp only [hd] at hnil
      simp only [checkDeclsTrieUnderLoop, checkDeclsTrieLoop,
        checkDeclTrieUnder_of_userAxiom?_none policy fuel pre ev st hd]
      cases checkDeclTrie fuel pre ev st d with
      | error _ => rfl
      | ok st' => exact checkDeclsTrieUnderLoop_of_nil policy fuel pre ev st' hnil

theorem checkDeclsTrieLoop_append (fuel : Nat) (pre : Bool) (ev : Evidences md) :
    ∀ (ds₁ ds₂ : List (Declaration md)) (st₀ st₂ : FinalTrie md × Env md),
      checkDeclsTrieLoop fuel pre ev st₀ (ds₁ ++ ds₂) = .ok st₂ ↔
        ∃ st₁, checkDeclsTrieLoop fuel pre ev st₀ ds₁ = .ok st₁ ∧
          checkDeclsTrieLoop fuel pre ev st₁ ds₂ = .ok st₂
  | [], ds₂, st₀, st₂ => by
    simp only [List.nil_append, checkDeclsTrieLoop, SilentM.ok.injEq]
    exact ⟨fun h => ⟨st₀, rfl, h⟩, fun ⟨_, h1, h2⟩ => h1 ▸ h2⟩
  | d :: ds₁, ds₂, st₀, st₂ => by
    simp only [List.cons_append, checkDeclsTrieLoop]
    cases checkDeclTrie fuel pre ev st₀ d with
    | error _ => exact ⟨(fun h => nomatch h), (fun ⟨_, h1, _⟩ => nomatch h1)⟩
    | ok st' => exact checkDeclsTrieLoop_append fuel pre ev ds₁ ds₂ st' st₂

/-- Every declaration accepted by `checkDeclTrie` passes `declAnchorOkFO` and
`Declaration.anchorMismatch? = none`. -/
theorem checkDeclTrie_declAnchorOk {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {st st' : FinalTrie md × Env md} {d : Declaration md}
    (h : checkDeclTrie fuel pre ev st d = .ok st') :
    declAnchorOkFO d = true ∧ d.anchorMismatch? = none := by
  unfold checkDeclTrie at h
  cases hanc : declAnchorOkFO d with
  | false => simp [hanc] at h
  | true => exact ⟨rfl, declAnchorOkFO_implies_anchorMismatch?_none hanc⟩

-- Finding 43 kernel-checked negative controls for `checkDeclTrie`
theorem negControl_f43_trieCheck_rejects_indTrust :
    checkDeclTrie (md := .anon) 1000 false [] (KeyTrie.empty, Env.empty)
      (.indDecl [.indInfo ⟨.role .trustCompiler, [], .sort (.succ .zero)⟩ {}] 0) = .error () := rfl

theorem negControl_f43_trieCheck_rejects_defnSorry :
    checkDeclTrie (md := .anon) 1000 false [] (KeyTrie.empty, Env.empty)
      (.defnDecl ⟨.role .sorryAx, [], .sort (.succ .zero)⟩ (.sort .zero) .abbrev) = .error () := rfl

theorem negControl_f43_trieCheck_rejects_axiomEvilSorry :
    checkDeclTrie (md := .anon) 1000 false [] (KeyTrie.empty, Env.empty)
      (.axiomDecl ⟨.role .sorryAx, [], .const falseName []⟩) = .error () := rfl

end Ix.Kernel
