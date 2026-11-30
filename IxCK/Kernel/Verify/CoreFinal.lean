module

public import IxCK.Kernel.Checker.CoreFinal
public import IxCK.Kernel.Verify.FinalEnv
public import IxCK.Kernel.Verify.CoreFast
public import IxCK.Kernel.Verify.Rules.StoreClosed

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000

public section

/-!
# Soundness and counter-0 equivalence of limit-free `CoreFinal`

Establishes two main theorems:
1. **`CoreFinalAt0`**: for any counter-`0` trie `t` (`AllZeroSlots t`), every
   function in `CoreFinal` at `mkFinalEnvAt0 t` is bit-for-bit equal to its
   `CoreFast` counterpart at `(t, 0)`. This allows `NativeFast` and `TrieCheck`
   to share the single `CoreFinal` engine with zero proof duplication.
2. **`CoreFinalSim`**: for any prefix environment `env` satisfying `EnvWF env`,
   `RecCtorsResolved env`, and `NatOpGuardInv env`, and any shard-wide
   `ctx : FinalEnv md` satisfying `FinalEnvAgree env ctx`, every function in
   `CoreFinal` on `constsResolve env` inputs is bit-for-bit equal to its
   `CoreFast` counterpart on `(mkTrieOfEnv env, 0)` AND preserves
   `constsResolve env = true` on all `.ok` outputs.
3. Direct soundness corollaries (`whnfCoreFinal_sound`, `whnfFinal_sound`,
   `inferIOFinal_sound`, `inferFinal_sound`, `defeqCoreFinal_sound`,
   `defeqFinal_sound`, `isDefEqFinal_sound`, `ensureSortFinal_sound`,
   `annotateFinal_sound`) into `Ix.Kernel.Rules` via `Verify/CoreFast.lean`.
-/

namespace Ix.Kernel

/-! ## Helper lemmas for head/plan functions (`at0` and `FinalEnvAgree`) -/

private theorem unfoldConstHeadFinal_at0 {t : FinalTrie md} (hz : AllZeroSlots t) (e : Expr md) :
    unfoldConstHeadFinal (mkFinalEnvAt0 t) e = unfoldConstHeadIdx t 0 e := by
  cases e with
  | const n us =>
    unfold unfoldConstHeadFinal unfoldConstHeadIdx
    simp only [mkFinalEnvAt0, mkFinalEnv, hz.finalFind?_eq]
    cases indexedFind? t 0 n with
    | none => rfl
    | some ci => cases ci <;> rfl
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => rfl

private theorem recArityFinal_at0 {t : FinalTrie md} (hz : AllZeroSlots t)
    (n : Key md) (us : List Level) (nArgs : Nat) :
    recArityFinal (mkFinalEnvAt0 t) n us nArgs = recArityIdx t 0 n us nArgs := by
  unfold recArityFinal recArityIdx
  simp only [mkFinalEnvAt0, mkFinalEnv, hz.finalFind?_eq]
  cases indexedFind? t 0 n with
  | none => rfl
  | some ci => cases ci <;> rfl

local macro "close_at0" : tactic =>
  `(tactic| (
    (try dsimp only)
    repeat (any_goals (first
      | rfl
      | funext _
      | (split <;> (try (rename_i h_sp; try simp only [h_sp, ↓reduceIte])) <;> (try dsimp only))))))

private theorem andRescueSlotsFinal_at0 {t : FinalTrie md} (hz : AllZeroSlots t)
    (fuel : Nat) (ctor : Key md) (nP : Nat) (ust : List Level) :
    andRescueSlotsFinal fuel (mkFinalEnvAt0 t) ctor nP ust =
      andRescueSlotsPure fuel t 0 ctor nP ust := by
  unfold andRescueSlotsFinal andRescueSlotsPure andRescueSlotOkFinal andRescueSlotOkPure
  simp only [mkFinalEnvAt0, mkFinalEnv, hz.finalFindProj?_eq]
  close_at0

private theorem andRescueSlotsFinal_eq {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hand : (env.find? andName).isSome = true)
    (fuel : Nat) (ctor : Key md) (nP : Nat) (ust : List Level) :
    andRescueSlotsFinal fuel ctx ctor nP ust =
      andRescueSlotsPure fuel (mkTrieOfEnv env) 0 ctor nP ust := by
  unfold andRescueSlotsFinal andRescueSlotsPure andRescueSlotOkFinal andRescueSlotOkPure
  rw [hfa.findProj hand, hfa.findProj hand,
    EnvAgree.findProj?_eq (mkTrieOfEnv_agree env), EnvAgree.findProj?_eq (mkTrieOfEnv_agree env)]
  close_at0

private theorem rescuePlanFinal_at0 {t : FinalTrie md} (hz : AllZeroSlots t)
    (rules : List (RecRule md)) (major : Expr md) :
    rescuePlanFinal (mkFinalEnvAt0 t) rules major = rescuePlanIdx t 0 rules major := by
  unfold rescuePlanFinal rescuePlanIdx
  rw [isCtorAppFinal_at0 hz major]
  simp only [mkFinalEnvAt0, mkFinalEnv, hz.finalFind?_eq]
  close_at0

private theorem iotaRecHeadFinal_at0 {t : FinalTrie md} (hz : AllZeroSlots t) (e : Expr md) :
    iotaRecHeadFinal (mkFinalEnvAt0 t) e = iotaRecHeadIdx t 0 e := by
  unfold iotaRecHeadFinal iotaRecHeadIdx
  simp only [mkFinalEnvAt0, mkFinalEnv, hz.finalFind?_eq]
  close_at0

private theorem iotaMajorRuleFinal_at0 {t : FinalTrie md} (hz : AllZeroSlots t)
    (rules : List (RecRule md)) (major : Expr md) :
    iotaMajorRuleFinal (mkFinalEnvAt0 t) rules major = iotaMajorRuleIdx t 0 rules major := by
  unfold iotaMajorRuleFinal iotaMajorRuleIdx
  simp only [mkFinalEnvAt0, mkFinalEnv, hz.finalFind?_eq]
  close_at0

private theorem structEtaHeadFinal_at0 {t : FinalTrie md} (hz : AllZeroSlots t)
    (a wtb : Expr md) :
    structEtaHeadFinal (mkFinalEnvAt0 t) a wtb = structEtaHeadIdx t 0 a wtb := by
  unfold structEtaHeadFinal structEtaHeadIdx
  have h1 : ∀ k, finalFind? (mkFinalEnvAt0 t).trie k = indexedFind? t 0 k := hz.finalFind?_eq
  simp only [h1, towerSlotsAllFinal_at0 hz, recSlotsAllFinal_at0 hz]
  close_at0

private theorem structUnitHeadFinal_at0 {t : FinalTrie md} (hz : AllZeroSlots t)
    (wta : Expr md) :
    structUnitHeadFinal (mkFinalEnvAt0 t) wta = structUnitHeadIdx t 0 wta := by
  unfold structUnitHeadFinal structUnitHeadIdx
  simp only [mkFinalEnvAt0, mkFinalEnv, hz.finalFind?_eq]
  close_at0

private theorem unfoldConstHeadFinal_eq {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) {e : Expr md} (he : e.constsResolve env = true) :
    unfoldConstHeadFinal ctx e = unfoldConstHeadIdx (mkTrieOfEnv env) 0 e := by
  cases e with
  | const n us =>
    unfold unfoldConstHeadFinal unfoldConstHeadIdx
    dsimp only
    rw [hfa.find_of_isSome he, mkTrieOfEnv_agree env n]
    cases env.find? n with
    | none => rfl
    | some ci => cases ci <;> rfl
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => rfl

private theorem recArityFinal_eq {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) {n : Key md} (hn : (env.find? n).isSome = true)
    (us : List Level) (nArgs : Nat) :
    recArityFinal ctx n us nArgs = recArityIdx (mkTrieOfEnv env) 0 n us nArgs := by
  unfold recArityFinal recArityIdx
  rw [hfa.find_of_isSome hn, mkTrieOfEnv_agree env n]
  cases env.find? n with
  | none => rfl
  | some ci => cases ci <;> rfl

private theorem rescuePlanFinal_eq {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env) {rules : List (RecRule md)}
    (hrc : ∀ rl ∈ rules, (env.find? rl.ctor).isSome = true)
    {major : Expr md} (hm : major.constsResolve env = true) :
    rescuePlanFinal ctx rules major = rescuePlanIdx (mkTrieOfEnv env) 0 rules major := by
  unfold rescuePlanFinal rescuePlanIdx
  rw [isCtorAppFinal_eq hfa hm, isCtorAppIdx_eq (mkTrieOfEnv_agree env) major]
  by_cases hca : isCtorApp env major = true
  · (rw [if_pos hca] <;> try rw [if_pos hca])
  · (rw [if_neg hca] <;> try rw [if_neg hca])
    cases rules with
    | nil => rfl
    | cons rl rest =>
      cases rest with
      | cons _ _ => rfl
      | nil =>
        try dsimp only
        have hrl : (env.find? rl.ctor).isSome = true := hrc rl List.mem_cons_self
        rw [hfa.find_of_isSome hrl, mkTrieOfEnv_agree env rl.ctor]
        cases hf : env.find? rl.ctor with
        | none => rfl
        | some cic =>
          cases cic with
          | ctorInfo cvC nP nF =>
            dsimp only [ciAsCtorInfo?]
            have htyRes : cvC.type.constsResolve env = true :=
              (hwf _ (List.mem_of_find?_eq_some hf)).2.2.1
            have hfnRes : (cvC.type.piResult).getAppFn.constsResolve env = true :=
              constsResolve_getAppFn (constsResolve_piResult _ htyRes)
            cases hhd : (cvC.type.piResult).getAppFn with
            | const T usT =>
              rw [hhd] at hfnRes
              dsimp only [exprAsConst?]
              rw [hfa.find_of_isSome hfnRes, mkTrieOfEnv_agree env T]
              close_at0
            | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
            | lit _ | proj _ _ _ => rfl
          | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | recInfo _ _ _ _
          | projInfo _ => rfl

private theorem iotaRecHeadFinal_eq {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) {e : Expr md} (he : e.constsResolve env = true) :
    iotaRecHeadFinal ctx e = iotaRecHeadIdx (mkTrieOfEnv env) 0 e := by
  unfold iotaRecHeadFinal iotaRecHeadIdx
  dsimp only
  have hsp := collectAppSpineAcc_eq e []
  have hfnRes := constsResolve_getAppFn he
  rw [← hsp.1] at hfnRes
  cases hfn : (collectAppSpineAcc e []).fn with
  | const n us =>
    rw [hfn] at hfnRes
    dsimp only [exprAsConst?]
    rw [hfa.find_of_isSome hfnRes, mkTrieOfEnv_agree env n]
    close_at0
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => rfl

private theorem iotaMajorRuleFinal_eq {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (rules : List (RecRule md))
    {major : Expr md} (hm : major.constsResolve env = true) :
    iotaMajorRuleFinal ctx rules major = iotaMajorRuleIdx (mkTrieOfEnv env) 0 rules major := by
  unfold iotaMajorRuleFinal iotaMajorRuleIdx
  dsimp only
  have hsp := collectAppSpineAcc_eq major []
  have hfnRes := constsResolve_getAppFn hm
  rw [← hsp.1] at hfnRes
  cases hfn : (collectAppSpineAcc major []).fn with
  | const n us =>
    rw [hfn] at hfnRes
    dsimp only [exprAsConst?]
    rw [hfa.find_of_isSome hfnRes, mkTrieOfEnv_agree env n]
    close_at0
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => rfl

private theorem structEtaHeadFinal_eq {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) {a wtb : Expr md}
    (ha : a.constsResolve env = true) (hw : wtb.constsResolve env = true) :
    structEtaHeadFinal ctx a wtb = structEtaHeadIdx (mkTrieOfEnv env) 0 a wtb := by
  unfold structEtaHeadFinal structEtaHeadIdx
  dsimp only
  have hspA := collectAppSpineAcc_eq a []
  have hfnA := constsResolve_getAppFn ha
  rw [← hspA.1] at hfnA
  cases hfA : (collectAppSpineAcc a []).fn with
  | const nA usA =>
    rw [hfA] at hfnA
    dsimp only [exprAsConst?]
    rw [hfa.find_of_isSome hfnA, mkTrieOfEnv_agree env nA]
    cases env.find? nA with
    | none => rfl
    | some cic =>
      dsimp only
      cases ciAsCtorInfo? cic with
      | none => rfl
      | some cp =>
        dsimp only
        by_cases hlen : Nat.beq (collectAppSpineAcc a []).args.length (cp.nParams + cp.nFields) = true
        · (rw [if_pos hlen] <;> try rw [if_pos hlen])
          have hspW := collectAppSpineAcc_eq wtb []
          have hfnW := constsResolve_getAppFn hw
          rw [← hspW.1] at hfnW
          cases hfW : (collectAppSpineAcc wtb []).fn with
          | const nW usW =>
            rw [hfW] at hfnW
            dsimp only [exprAsConst?]
            rw [hfa.find_of_isSome hfnW, mkTrieOfEnv_agree env nW]
            cases env.find? nW with
            | none => rfl
            | some ciT =>
              dsimp only
              cases ciAsIndInfo? ciT with
              | none => rfl
              | some ip =>
                dsimp only
                rw [towerSlotsAllFinal_eq hfa hfnW, towerSlotsAllIdx_eq (mkTrieOfEnv_agree env),
                  recSlotsAllFinal_eq hfa hfnW, recSlotsAllIdx_eq (mkTrieOfEnv_agree env)]
          | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
          | lit _ | proj _ _ _ => rfl
        · (rw [if_neg hlen] <;> try rw [if_neg hlen])
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => rfl

private theorem structUnitHeadFinal_eq {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) {wta : Expr md} (hw : wta.constsResolve env = true) :
    structUnitHeadFinal ctx wta = structUnitHeadIdx (mkTrieOfEnv env) 0 wta := by
  unfold structUnitHeadFinal structUnitHeadIdx
  dsimp only
  have hsp := collectAppSpineAcc_eq wta []
  have hfn := constsResolve_getAppFn hw
  rw [← hsp.1] at hfn
  cases hf : (collectAppSpineAcc wta []).fn with
  | const n us =>
    rw [hf] at hfn
    dsimp only [exprAsConst?]
    rw [hfa.find_of_isSome hfn, mkTrieOfEnv_agree env n]
    close_at0
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => rfl

/-! ## Part 1: Exact counter-`0` equivalence (`AllZeroSlots`) -/

private structure CoreFinalAt0 (t : FinalTrie md) (fuel : Nat) : Prop where
  reduceNat : ∀ d e, reduceNatFinal fuel (mkFinalEnvAt0 t) d e = reduceNatFast fuel t 0 d e
  iotaRec : ∀ d e, iotaRecFinal fuel (mkFinalEnvAt0 t) d e = iotaRecFast fuel t 0 d e
  majorToCtor : ∀ d rules major,
    majorToCtorFinal fuel (mkFinalEnvAt0 t) d rules major = majorToCtorFast fuel t 0 d rules major
  structEtaCertWith : ∀ d a b wtb,
    structEtaCertWithFinal fuel (mkFinalEnvAt0 t) d a b wtb = structEtaCertWithFast fuel t 0 d a b wtb
  defeqCore : ∀ d r a b,
    defeqCoreFinal fuel (mkFinalEnvAt0 t) d r a b = defeqCoreFast fuel t 0 d r a b
  whnfCore : ∀ d e, whnfCoreFinal fuel (mkFinalEnvAt0 t) d e = whnfCoreFast fuel t 0 d e
  inferIO : ∀ d e, inferIOFinal fuel (mkFinalEnvAt0 t) d e = inferIOFast fuel t 0 d e
  structUnitCert : ∀ d a b,
    structUnitCertFinal fuel (mkFinalEnvAt0 t) d a b = structUnitCertFast fuel t 0 d a b
  proofIrrel : ∀ d a b,
    proofIrrelFinal fuel (mkFinalEnvAt0 t) d a b = proofIrrelFast fuel t 0 d a b
  propIrrel : ∀ d a b,
    propIrrelFinal fuel (mkFinalEnvAt0 t) d a b = propIrrelFast fuel t 0 d a b
  stuckIrrel : ∀ d a b,
    stuckIrrelFinal fuel (mkFinalEnvAt0 t) d a b = stuckIrrelFast fuel t 0 d a b
  defeqStuck : ∀ d a b,
    defeqStuckFinal fuel (mkFinalEnvAt0 t) d a b = defeqStuckFast fuel t 0 d a b
  whnf : ∀ d e, whnfFinal fuel (mkFinalEnvAt0 t) d e = whnfFast fuel t 0 d e
  iotaCertsSpine : ∀ d lic ty subsRev args,
    iotaCertsSpineFinal fuel (mkFinalEnvAt0 t) d lic ty subsRev args =
      iotaCertsSpineFast fuel t 0 d lic ty subsRev args
  structEtaProjCerts : ∀ d T us' targs b lpsT idxs,
    structEtaProjCertsFinal fuel (mkFinalEnvAt0 t) d T us' targs b lpsT idxs =
      structEtaProjCertsFast fuel t 0 d T us' targs b lpsT idxs
  etaCert : ∀ d ty₁ body₁ m₁ b,
    etaCertFinal fuel (mkFinalEnvAt0 t) d ty₁ body₁ m₁ b =
      etaCertFast fuel t 0 d ty₁ body₁ m₁ b
  defEqList : ∀ d as bs,
    defEqListFinal fuel (mkFinalEnvAt0 t) d as bs = defEqListFast fuel t 0 d as bs
  defeq : ∀ d r a b,
    defeqFinal fuel (mkFinalEnvAt0 t) d r a b = defeqFast fuel t 0 d r a b
  whnfBetaSpine : ∀ d fn subsRev args,
    whnfBetaSpineFinal fuel (mkFinalEnvAt0 t) d fn subsRev args =
      whnfBetaSpineFast fuel t 0 d fn subsRev args
  inferIOAppSpine : ∀ d fnTy subsRev args,
    inferIOAppSpineFinal fuel (mkFinalEnvAt0 t) d fnTy subsRev args =
      inferIOAppSpineFast fuel t 0 d fnTy subsRev args
  inferIOForallTele : ∀ d e fvsRev,
    inferIOForallTeleFinal fuel (mkFinalEnvAt0 t) d e fvsRev =
      inferIOForallTeleFast fuel t 0 d e fvsRev
  inferIOLamTele : ∀ baseDepth k e fvsRev,
    inferIOLamTeleFinal fuel (mkFinalEnvAt0 t) baseDepth k e fvsRev =
      inferIOLamTeleFast fuel t 0 baseDepth k e fvsRev
  defeqTele : ∀ d isForall a b fvsRev,
    defeqTeleFinal fuel (mkFinalEnvAt0 t) d isForall a b fvsRev =
      defeqTeleFast fuel t 0 d isForall a b fvsRev

private theorem coreFinal_at0 {t : FinalTrie md} (hz : AllZeroSlots t) :
    ∀ fuel : Nat, CoreFinalAt0 t fuel
  | 0 =>
    { reduceNat := fun _ _ => by simp only [reduceNatFinal, reduceNatFast, reduceNatFastP]
      iotaRec := fun _ _ => by simp only [iotaRecFinal, iotaRecFast, iotaRecFastP]
      majorToCtor := fun _ _ _ => by simp only [majorToCtorFinal, majorToCtorFast, majorToCtorFastP]
      structEtaCertWith := fun _ _ _ _ => by simp only [structEtaCertWithFinal, structEtaCertWithFast, structEtaCertWithFastP]
      defeqCore := fun _ _ _ _ => by simp only [defeqCoreFinal, defeqCoreFast, defeqCoreFastP]
      whnfCore := fun _ _ => by simp only [whnfCoreFinal, whnfCoreFast, whnfCoreFastP]
      inferIO := fun _ _ => by simp only [inferIOFinal, inferIOFast, inferIOFastP]
      structUnitCert := fun _ _ _ => by simp only [structUnitCertFinal, structUnitCertFast, structUnitCertFastP]
      proofIrrel := fun _ _ _ => by simp only [proofIrrelFinal, proofIrrelFast, proofIrrelFastP]
      propIrrel := fun _ _ _ => by simp only [propIrrelFinal, propIrrelFast, propIrrelFastP]
      stuckIrrel := fun _ _ _ => by simp only [stuckIrrelFinal, stuckIrrelFast, stuckIrrelFastP]
      defeqStuck := fun _ _ _ => by simp only [defeqStuckFinal, defeqStuckFast, defeqStuckFastP]
      whnf := fun _ _ => by simp only [whnfFinal, whnfFast, whnfFastP]
      iotaCertsSpine := fun _ _ _ _ _ => by simp only [iotaCertsSpineFinal, iotaCertsSpineFast, iotaCertsSpineFastP]
      structEtaProjCerts := fun _ _ _ _ _ _ _ => by simp only [structEtaProjCertsFinal, structEtaProjCertsFast, structEtaProjCertsFastP]
      etaCert := fun _ _ _ _ _ => by simp only [etaCertFinal, etaCertFast, etaCertFastP]
      defEqList := fun _ _ _ => by simp only [defEqListFinal, defEqListFast, defEqListFastP]
      defeq := fun _ _ _ _ => by simp only [defeqFinal, defeqFast, defeqFastP]
      whnfBetaSpine := fun _ _ _ _ => by simp only [whnfBetaSpineFinal, whnfBetaSpineFast, whnfBetaSpineFastP]
      inferIOAppSpine := fun _ _ _ _ => by simp only [inferIOAppSpineFinal, inferIOAppSpineFast, inferIOAppSpineFastP]
      inferIOForallTele := fun _ _ _ => by simp only [inferIOForallTeleFinal, inferIOForallTeleFast, inferIOForallTeleFastP]
      inferIOLamTele := fun _ _ _ _ => by simp only [inferIOLamTeleFinal, inferIOLamTeleFast, inferIOLamTeleFastP]
      defeqTele := fun _ _ _ _ _ => by simp only [defeqTeleFinal, defeqTeleFast, defeqTeleFastP] }
  | fuel + 1 =>
    let ih := coreFinal_at0 hz fuel
    have hff : ∀ k, finalFind? (mkFinalEnvAt0 t).trie k = indexedFind? t 0 k := hz.finalFind?_eq
    have hfp : ∀ sn i, finalFindProj? (mkFinalEnvAt0 t).trie sn i = indexedFindProj? t 0 sn i :=
      hz.finalFindProj?_eq
    have hnat : (mkFinalEnvAt0 t).hasNat = natLitSupportedIdx t 0 := rfl
    have hstr : (mkFinalEnvAt0 t).hasStr = strLitSupportedIdx t 0 := rfl
    have hprim0 : (mkFinalEnvAt0 t).prim = PrimEnable.none := rfl
    have hprimAny : PrimEnable.none.any = false := rfl
    { reduceNat := fun d e => by
        unfold reduceNatFinal reduceNatFast reduceNatFastP
        simp only [hnat, natOpStoredFinal_at0 hz, ih.whnf]
        close_at0
      iotaRec := fun d e => by
        unfold iotaRecFinal iotaRecFast iotaRecFastP
        simp only [iotaRecHeadFinal_at0 hz, hstr, litToCtorIfNatFinal_at0,
          iotaMajorRuleFinal_at0 hz, ih.whnf, ih.majorToCtor, ih.iotaCertsSpine, ih.defEqList]
        close_at0
      majorToCtor := fun d rules major => by
        unfold majorToCtorFinal majorToCtorFast majorToCtorFastP
        simp only [rescuePlanFinal_at0 hz, towerSlotsAllFinal_at0 hz, recSlotsAllFinal_at0 hz,
          etaFabArgsEFinal_at0 hz, andRescueSlotsFinal_at0 hz, ih.inferIO, ih.whnf,
          ih.iotaCertsSpine, ih.defeq, ih.proofIrrel, ih.structEtaCertWith]
        close_at0
      structEtaCertWith := fun d a b wtb => by
        unfold structEtaCertWithFinal structEtaCertWithFast structEtaCertWithFastP
        simp only [structEtaHeadFinal_at0 hz, towerSlotsAllFinal_at0 hz, etaProjsFinal_at0 hz,
          ih.iotaCertsSpine, ih.structEtaProjCerts, ih.defEqList]
        close_at0
      defeqCore := fun d r a b => by
        unfold defeqCoreFinal defeqCoreFast defeqCoreFastP
        simp only [hprim0, hprimAny, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          unfoldInfoFinal_at0 hz, ih.reduceNat, ih.whnfCore, ih.defeqCore, ih.defeq,
          ih.defEqList, ih.propIrrel, ih.stuckIrrel, ih.defeqStuck, ih.defeqTele]
        close_at0
      whnfCore := fun d e => by
        unfold whnfCoreFinal whnfCoreFast whnfCoreFastP
        cases e <;> simp only [recArityFinal_at0 hz, hstr, hfp, hff, ih.whnfCore, ih.whnfBetaSpine,
          ih.iotaRec, ih.whnf, ih.iotaCertsSpine] <;> close_at0
      inferIO := fun d e => by
        unfold inferIOFinal inferIOFast inferIOFastP
        cases e <;> simp only [hff, hnat, hstr, hfp, hasFvarFO, bvarBoundFO, fvarBoundFO,
          Bool.not_not, ih.inferIO, ih.whnf, ih.inferIOAppSpine,
          ih.inferIOForallTele, ih.inferIOLamTele] <;> close_at0
      structUnitCert := fun d a b => by
        unfold structUnitCertFinal structUnitCertFast structUnitCertFastP
        simp only [structUnitHeadFinal_at0 hz, ih.inferIO, ih.whnf, ih.defeq, ih.iotaCertsSpine]
        close_at0
      proofIrrel := fun d a b => by
        unfold proofIrrelFinal proofIrrelFast proofIrrelFastP
        simp only [isUnitLikeTyFinal_at0, ih.inferIO, ih.whnf, ih.defeq, ih.structUnitCert]
        close_at0
      propIrrel := fun d a b => by
        unfold propIrrelFinal propIrrelFast propIrrelFastP
        simp only [notProofFinal_at0 hz, isProofFinal_at0 hz, ih.proofIrrel, ih.inferIO, ih.whnf,
          ih.defeq]
        close_at0
      stuckIrrel := fun d a b => by
        unfold stuckIrrelFinal stuckIrrelFast stuckIrrelFastP
        simp only [etaCtorShapeFinal_at0 hz, ih.inferIO, ih.whnf, ih.structEtaCertWith,
          ih.structUnitCert, ih.proofIrrel]
        close_at0
      defeqStuck := fun d a b => by
        unfold defeqStuckFinal defeqStuckFast defeqStuckFastP
        simp only [hstr, ih.defeq, ih.etaCert, ih.defEqList, ih.stuckIrrel, ih.defeqTele]
        close_at0
      whnf := fun d e => by
        unfold whnfFinal whnfFast whnfFastP
        simp only [hprim0, hprimAny, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          unfoldConstHeadFinal_at0 hz, unfoldDefinitionFinal_at0 hz, ih.whnf,
          ih.whnfCore, ih.reduceNat]
        close_at0
      iotaCertsSpine := fun d lic ty subsRev args => by
        unfold iotaCertsSpineFinal iotaCertsSpineFast iotaCertsSpineFastP
        simp only [ih.whnf, ih.inferIO, ih.defeq, ih.iotaCertsSpine]
        close_at0
      structEtaProjCerts := fun d T us' targs b lpsT idxs => by
        unfold structEtaProjCertsFinal structEtaProjCertsFast structEtaProjCertsFastP
        simp only [hff, ih.iotaCertsSpine, ih.structEtaProjCerts]
        close_at0
      etaCert := fun d ty₁ body₁ m₁ b => by
        unfold etaCertFinal etaCertFast etaCertFastP
        simp only [ih.inferIO, ih.whnf, ih.defeq]
        close_at0
      defEqList := fun d as bs => by
        unfold defEqListFinal defEqListFast defEqListFastP
        simp only [ih.defeq, ih.defEqList]
        close_at0
      defeq := fun d r a b => by
        unfold defeqFinal defeqFast defeqFastP
        simp only [ih.whnf, ih.whnfCore, ih.defeq, ih.defeqCore]
        close_at0
      whnfBetaSpine := fun d fn subsRev args => by
        unfold whnfBetaSpineFinal whnfBetaSpineFast whnfBetaSpineFastP
        simp only [ih.inferIO, ih.defeq, ih.whnfCore, ih.whnfBetaSpine]
        close_at0
      inferIOAppSpine := fun d fnTy subsRev args => by
        unfold inferIOAppSpineFinal inferIOAppSpineFast inferIOAppSpineFastP
        simp only [ih.inferIO, ih.defeq, ih.whnf, ih.inferIOAppSpine]
        close_at0
      inferIOForallTele := fun d e fvsRev => by
        unfold inferIOForallTeleFinal inferIOForallTeleFast inferIOForallTeleFastP
        simp only [ih.inferIO, ih.whnf, ih.inferIOForallTele]
        close_at0
      inferIOLamTele := fun baseDepth k e fvsRev => by
        unfold inferIOLamTeleFinal inferIOLamTeleFast inferIOLamTeleFastP
        simp only [ih.inferIOLamTele, ih.inferIO, ih.whnf]
        close_at0
      defeqTele := fun d isForall a b fvsRev => by
        unfold defeqTeleFinal defeqTeleFast defeqTeleFastP
        simp only [ih.defeq, ih.defeqTele]
        close_at0 }

private structure InferFinalAt0 (t : FinalTrie md) (fuel : Nat) : Prop where
  infer : ∀ d e, inferFinal fuel (mkFinalEnvAt0 t) d e = inferFast fuel t 0 d e
  inferAppSpine : ∀ d fnTy subsRev args,
    inferAppSpineFinal fuel (mkFinalEnvAt0 t) d fnTy subsRev args =
      inferAppSpineFast fuel t 0 d fnTy subsRev args
  inferForallTele : ∀ d e fvsRev,
    inferForallTeleFinal fuel (mkFinalEnvAt0 t) d e fvsRev =
      inferForallTeleFast fuel t 0 d e fvsRev
  inferLamTele : ∀ baseDepth k e fvsRev,
    inferLamTeleFinal fuel (mkFinalEnvAt0 t) baseDepth k e fvsRev =
      inferLamTeleFast fuel t 0 baseDepth k e fvsRev

private theorem inferFinal_at0 {t : FinalTrie md} (hz : AllZeroSlots t) :
    ∀ fuel : Nat, InferFinalAt0 t fuel
  | 0 =>
    { infer := fun _ _ => by simp only [inferFinal, inferFast, inferFastP]
      inferAppSpine := fun _ _ _ _ => by simp only [inferAppSpineFinal, inferAppSpineFast, inferAppSpineFastP]
      inferForallTele := fun _ _ _ => by simp only [inferForallTeleFinal, inferForallTeleFast, inferForallTeleFastP]
      inferLamTele := fun _ _ _ _ => by simp only [inferLamTeleFinal, inferLamTeleFast, inferLamTeleFastP] }
  | fuel + 1 =>
    let ih := inferFinal_at0 hz fuel
    let hc := coreFinal_at0 hz fuel
    have hff : ∀ k, finalFind? (mkFinalEnvAt0 t).trie k = indexedFind? t 0 k := hz.finalFind?_eq
    have hfp : ∀ sn i, finalFindProj? (mkFinalEnvAt0 t).trie sn i = indexedFindProj? t 0 sn i :=
      hz.finalFindProj?_eq
    have hnat : (mkFinalEnvAt0 t).hasNat = natLitSupportedIdx t 0 := rfl
    have hstr : (mkFinalEnvAt0 t).hasStr = strLitSupportedIdx t 0 := rfl
    { infer := fun d e => by
        unfold inferFinal inferFast inferFastP
        cases e <;> simp only [hff, hnat, hstr, hfp, hasFvarFO, bvarBoundFO, fvarBoundFO,
          Bool.not_not, ih.infer, ih.inferAppSpine,
          ih.inferForallTele, ih.inferLamTele, hc.whnf, hc.defeq, hc.inferIO] <;> close_at0
      inferAppSpine := fun d fnTy subsRev args => by
        unfold inferAppSpineFinal inferAppSpineFast inferAppSpineFastP
        simp only [hc.whnf, ih.infer, hc.defeq, ih.inferAppSpine]
        close_at0
      inferForallTele := fun d e fvsRev => by
        unfold inferForallTeleFinal inferForallTeleFast inferForallTeleFastP
        simp only [ih.infer, hc.whnf, ih.inferForallTele]
        close_at0
      inferLamTele := fun baseDepth k e fvsRev => by
        unfold inferLamTeleFinal inferLamTeleFast inferLamTeleFastP
        simp only [ih.infer, hc.whnf, ih.inferLamTele, hc.inferIO]
        close_at0 }

theorem whnfFinal_at0 {t : FinalTrie md} (hz : AllZeroSlots t) (fuel d : Nat) (e : Expr md) :
    whnfFinal fuel (mkFinalEnvAt0 t) d e = whnfFast fuel t 0 d e :=
  (coreFinal_at0 hz fuel).whnf d e

theorem inferIOFinal_at0 {t : FinalTrie md} (hz : AllZeroSlots t) (fuel d : Nat) (e : Expr md) :
    inferIOFinal fuel (mkFinalEnvAt0 t) d e = inferIOFast fuel t 0 d e :=
  (coreFinal_at0 hz fuel).inferIO d e

theorem inferFinal_eq_at0 {t : FinalTrie md} (hz : AllZeroSlots t) (fuel d : Nat) (e : Expr md) :
    inferFinal fuel (mkFinalEnvAt0 t) d e = inferFast fuel t 0 d e :=
  (inferFinal_at0 hz fuel).infer d e

theorem isDefEqFinal_at0 {t : FinalTrie md} (hz : AllZeroSlots t) (fuel d : Nat) (a b : Expr md) :
    isDefEqFinal fuel (mkFinalEnvAt0 t) d a b = isDefEqFast fuel t 0 d a b :=
  (coreFinal_at0 hz fuel).defeq d true a b

theorem ensureSortFinal_at0 {t : FinalTrie md} (hz : AllZeroSlots t) (fuel d : Nat) (e : Expr md) :
    ensureSortFinal fuel (mkFinalEnvAt0 t) d e = ensureSortFast fuel t 0 d e := by
  unfold ensureSortFinal ensureSortFast ensureSortFastP
  rw [whnfFinal_at0 hz]
  close_at0

theorem annotateFinal_at0 {t : FinalTrie md} (hz : AllZeroSlots t) :
    ∀ (fuel : Nat) (pre : Bool) (d : Nat) (e : Expr md),
      annotateFinal fuel (mkFinalEnvAt0 t) pre d e = annotateFast fuel t 0 pre d e
  | 0, _, _, _ => rfl
  | fuel + 1, pre, d, e => by
    unfold annotateFinal annotateFast annotateFastP
    have hnat : (mkFinalEnvAt0 t).hasNat = natLitSupportedIdx t 0 := rfl
    have hstr : (mkFinalEnvAt0 t).hasStr = strLitSupportedIdx t 0 := rfl
    have hfp : ∀ sn i, finalFindProj? (mkFinalEnvAt0 t).trie sn i = indexedFindProj? t 0 sn i :=
      hz.finalFindProj?_eq
    cases e <;> simp only [hnat, hstr, hfp, hasFvarFO, bvarBoundFO, fvarBoundFO, hasLetProjFO,
      Bool.not_not, typeSortPWFinal_at0 hz, proofPWFinal_at0 hz,
      annotateFinal_at0 hz fuel, inferIOFinal_at0 hz fuel, whnfFinal_at0 hz fuel,
      inferFinal_eq_at0 hz fuel, (coreFinal_at0 hz fuel).defeq] <;> close_at0

/-! ## Part 2: Simulation & `constsResolve` closure on prefix `env` (`FinalEnvAgree`) -/

private structure CoreFinalSim (env : Env md) (ctx : FinalEnv md) (fuel : Nat) : Prop where
  reduceNat : ∀ d e, e.constsResolve env = true →
    reduceNatFinal fuel ctx d e = reduceNatFastP ctx.prim fuel (mkTrieOfEnv env) 0 d e ∧
    ∀ r, reduceNatFinal fuel ctx d e = .ok (some r) → r.constsResolve env = true
  extractNat : ∀ d e, e.constsResolve env = true →
    extractNatFinal fuel ctx d e = extractNatFastP ctx.prim fuel (mkTrieOfEnv env) 0 d e
  extractInt : ∀ d e, e.constsResolve env = true →
    extractIntFinal fuel ctx d e = extractIntFastP ctx.prim fuel (mkTrieOfEnv env) 0 d e
  extractBvOfNat : ∀ d w e, e.constsResolve env = true →
    extractBvOfNatFinal fuel ctx d w e = extractBvOfNatFastP ctx.prim fuel (mkTrieOfEnv env) 0 d w e
  extractChar : ∀ d e, e.constsResolve env = true →
    extractCharFinal fuel ctx d e = extractCharFastP ctx.prim fuel (mkTrieOfEnv env) 0 d e
  foldCharList : ∀ d e, e.constsResolve env = true →
    foldCharListFinal fuel ctx d e = foldCharListFastP ctx.prim fuel (mkTrieOfEnv env) 0 d e
  reducePrimUn1 : ∀ d r a, isPrimArity1Role ctx.prim r = true → a.constsResolve env = true →
    reducePrimUn1Final fuel ctx d r a = reducePrimUn1FastP ctx.prim fuel (mkTrieOfEnv env) 0 d r a ∧
    ∀ out, reducePrimUn1Final fuel ctx d r a = .ok (some out) → out.constsResolve env = true
  reducePrimBin2 : ∀ d r a b, isPrimArity2Role ctx.prim r = true →
    a.constsResolve env = true → b.constsResolve env = true →
    reducePrimBin2Final fuel ctx d r a b = reducePrimBin2FastP ctx.prim fuel (mkTrieOfEnv env) 0 d r a b ∧
    ∀ out, reducePrimBin2Final fuel ctx d r a b = .ok (some out) → out.constsResolve env = true
  reducePrimTri3 : ∀ d r a b c, isPrimArity3Role ctx.prim r = true →
    a.constsResolve env = true → b.constsResolve env = true → c.constsResolve env = true →
    reducePrimTri3Final fuel ctx d r a b c = reducePrimTri3FastP ctx.prim fuel (mkTrieOfEnv env) 0 d r a b c ∧
    ∀ out, reducePrimTri3Final fuel ctx d r a b c = .ok (some out) → out.constsResolve env = true
  reducePrim : ∀ d e, e.constsResolve env = true →
    reducePrimFinal fuel ctx d e = reducePrimFastP ctx.prim fuel (mkTrieOfEnv env) 0 d e ∧
    ∀ out, reducePrimFinal fuel ctx d e = .ok (some out) → out.constsResolve env = true
  iotaRec : ∀ d e, e.constsResolve env = true →
    iotaRecFinal fuel ctx d e = iotaRecFastP ctx.prim fuel (mkTrieOfEnv env) 0 d e ∧
    ∀ r, iotaRecFinal fuel ctx d e = .ok (some r) → r.constsResolve env = true
  majorToCtor : ∀ d rules major,
    (∀ rl ∈ rules, (env.find? rl.ctor).isSome = true) →
    major.constsResolve env = true →
    majorToCtorFinal fuel ctx d rules major = majorToCtorFastP ctx.prim fuel (mkTrieOfEnv env) 0 d rules major ∧
    ∀ out, majorToCtorFinal fuel ctx d rules major = .ok out → out.constsResolve env = true
  structEtaCertWith : ∀ d a b wtb,
    a.constsResolve env = true → b.constsResolve env = true → wtb.constsResolve env = true →
    structEtaCertWithFinal fuel ctx d a b wtb = structEtaCertWithFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a b wtb
  defeqCore : ∀ d r a b,
    a.constsResolve env = true → b.constsResolve env = true →
    defeqCoreFinal fuel ctx d r a b = defeqCoreFastP ctx.prim fuel (mkTrieOfEnv env) 0 d r a b
  whnfCore : ∀ d e, e.constsResolve env = true →
    whnfCoreFinal fuel ctx d e = whnfCoreFastP ctx.prim fuel (mkTrieOfEnv env) 0 d e ∧
    ∀ out, whnfCoreFinal fuel ctx d e = .ok out → out.constsResolve env = true
  inferIO : ∀ d e, e.constsResolve env = true →
    inferIOFinal fuel ctx d e = inferIOFastP ctx.prim fuel (mkTrieOfEnv env) 0 d e ∧
    ∀ ty, inferIOFinal fuel ctx d e = .ok ty → ty.constsResolve env = true
  structUnitCert : ∀ d a b,
    a.constsResolve env = true → b.constsResolve env = true →
    structUnitCertFinal fuel ctx d a b = structUnitCertFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a b
  proofIrrel : ∀ d a b,
    a.constsResolve env = true → b.constsResolve env = true →
    proofIrrelFinal fuel ctx d a b = proofIrrelFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a b
  propIrrel : ∀ d a b,
    a.constsResolve env = true → b.constsResolve env = true →
    propIrrelFinal fuel ctx d a b = propIrrelFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a b
  stuckIrrel : ∀ d a b,
    a.constsResolve env = true → b.constsResolve env = true →
    stuckIrrelFinal fuel ctx d a b = stuckIrrelFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a b
  defeqStuck : ∀ d a b,
    a.constsResolve env = true → b.constsResolve env = true →
    defeqStuckFinal fuel ctx d a b = defeqStuckFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a b
  whnf : ∀ d e, e.constsResolve env = true →
    whnfFinal fuel ctx d e = whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d e ∧
    ∀ out, whnfFinal fuel ctx d e = .ok out → out.constsResolve env = true
  iotaCertsSpine : ∀ d lic ty subsRev args,
    ty.constsResolve env = true →
    allBVarClosedFO subsRev = true →
    (∀ s ∈ subsRev, s.constsResolve env = true) →
    (∀ a ∈ args, a.constsResolve env = true) →
    iotaCertsSpineFinal fuel ctx d lic ty subsRev args =
      iotaCertsSpineFastP ctx.prim fuel (mkTrieOfEnv env) 0 d lic ty subsRev args
  structEtaProjCerts : ∀ d T us' targs b lpsT idxs,
    (env.find? T).isSome = true →
    (∀ a ∈ targs, a.constsResolve env = true) →
    b.constsResolve env = true →
    structEtaProjCertsFinal fuel ctx d T us' targs b lpsT idxs =
      structEtaProjCertsFastP ctx.prim fuel (mkTrieOfEnv env) 0 d T us' targs b lpsT idxs
  etaCert : ∀ d ty₁ body₁ m₁ b,
    ty₁.constsResolve env = true → body₁.constsResolve env = true → b.constsResolve env = true →
    etaCertFinal fuel ctx d ty₁ body₁ m₁ b =
      etaCertFastP ctx.prim fuel (mkTrieOfEnv env) 0 d ty₁ body₁ m₁ b
  defEqList : ∀ d as bs,
    (∀ a ∈ as, a.constsResolve env = true) → (∀ b ∈ bs, b.constsResolve env = true) →
    defEqListFinal fuel ctx d as bs = defEqListFastP ctx.prim fuel (mkTrieOfEnv env) 0 d as bs
  defeq : ∀ d r a b,
    a.constsResolve env = true → b.constsResolve env = true →
    defeqFinal fuel ctx d r a b = defeqFastP ctx.prim fuel (mkTrieOfEnv env) 0 d r a b
  whnfBetaSpine : ∀ d fn subsRev args,
    fn.constsResolve env = true →
    allBVarClosedFO subsRev = true →
    (∀ s ∈ subsRev, s.constsResolve env = true) →
    (∀ a ∈ args, a.constsResolve env = true) →
    whnfBetaSpineFinal fuel ctx d fn subsRev args =
      whnfBetaSpineFastP ctx.prim fuel (mkTrieOfEnv env) 0 d fn subsRev args ∧
    ∀ out, whnfBetaSpineFinal fuel ctx d fn subsRev args = .ok out → out.constsResolve env = true
  inferIOAppSpine : ∀ d fnTy subsRev args,
    fnTy.constsResolve env = true →
    allBVarClosedFO subsRev = true →
    (∀ s ∈ subsRev, s.constsResolve env = true) →
    (∀ a ∈ args, a.constsResolve env = true) →
    inferIOAppSpineFinal fuel ctx d fnTy subsRev args =
      inferIOAppSpineFastP ctx.prim fuel (mkTrieOfEnv env) 0 d fnTy subsRev args ∧
    ∀ out, inferIOAppSpineFinal fuel ctx d fnTy subsRev args = .ok out → out.constsResolve env = true
  inferIOForallTele : ∀ d e fvsRev,
    e.constsResolve env = true →
    allBVarClosedFO fvsRev = true →
    (∀ s ∈ fvsRev, s.constsResolve env = true) →
    inferIOForallTeleFinal fuel ctx d e fvsRev =
      inferIOForallTeleFastP ctx.prim fuel (mkTrieOfEnv env) 0 d e fvsRev
  inferIOLamTele : ∀ baseDepth k e fvsRev,
    e.constsResolve env = true →
    allBVarClosedFO fvsRev = true →
    (∀ s ∈ fvsRev, s.constsResolve env = true) →
    inferIOLamTeleFinal fuel ctx baseDepth k e fvsRev =
      inferIOLamTeleFastP ctx.prim fuel (mkTrieOfEnv env) 0 baseDepth k e fvsRev ∧
    ∀ out, inferIOLamTeleFinal fuel ctx baseDepth k e fvsRev = .ok out → out.constsResolve env = true
  defeqTele : ∀ d isForall a b fvsRev,
    a.constsResolve env = true → b.constsResolve env = true →
    allBVarClosedFO fvsRev = true →
    (∀ s ∈ fvsRev, s.constsResolve env = true) →
    defeqTeleFinal fuel ctx d isForall a b fvsRev =
      defeqTeleFastP ctx.prim fuel (mkTrieOfEnv env) 0 d isForall a b fvsRev

private theorem getD_constsResolve {env : Env md} {xs : List (Expr md)} (i : Nat)
    (hxs : ∀ x ∈ xs, x.constsResolve env = true) :
    (xs.getD i (.bvar 0)).constsResolve env = true := by
  rw [List.getD_eq_getElem?_getD]
  cases h : xs[i]? with
  | none => rfl
  | some x => exact hxs x (List.mem_of_getElem? h)

private theorem take_constsResolve {env : Env md} {xs : List (Expr md)} (n : Nat)
    (hxs : ∀ x ∈ xs, x.constsResolve env = true) :
    ∀ x ∈ xs.take n, x.constsResolve env = true :=
  fun x hx => hxs x (List.mem_of_mem_take hx)

private theorem drop_constsResolve {env : Env md} {xs : List (Expr md)} (n : Nat)
    (hxs : ∀ x ∈ xs, x.constsResolve env = true) :
    ∀ x ∈ xs.drop n, x.constsResolve env = true :=
  fun x hx => hxs x (List.mem_of_mem_drop hx)

private theorem instantiateListClosedFO_constsResolve {env : Env md} {e : Expr md}
    {vs : List (Expr md)} (hvsC : allBVarClosedFO vs = true) (d : Nat)
    (he : e.constsResolve env = true) (hvs : ∀ v ∈ vs, v.constsResolve env = true) :
    (instantiateListClosedFO e vs d).constsResolve env = true := by
  rw [instantiateListClosedFO_eq e vs hvsC d]
  exact constsResolve_instantiateList vs e d he hvs

private theorem classifyNatRedFO_succ_res {env : Env md} {e b : Expr md}
    (he : e.constsResolve env = true) (h : classifyNatRedFO e = .succ b) :
    b.constsResolve env = true := by
  cases e with
  | app f arg =>
    simp only [Expr.constsResolve, Bool.and_eq_true] at he
    cases f with
    | const c us =>
      cases us with
      | nil =>
        unfold classifyNatRedFO at h; dsimp only at h
        split at h
        · obtain rfl := NatRedShape.succ.inj h; exact he.2
        · exact nomatch h
      | cons _ _ => exact nomatch h
    | app f₁ a =>
      unfold classifyNatRedFO at h; dsimp only at h
      cases hhd : exprAsConst? f₁ with
      | none => (try simp only [hhd] at h); exact nomatch h
      | some hd =>
        try simp only [hhd] at h
        cases hlv : hd.levels with
        | nil => (try simp only [hlv] at h); exact nomatch h
        | cons _ _ => (try simp only [hlv] at h); exact nomatch h
    | bvar _ | fvar _ _ | sort _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      exact nomatch h
  | bvar _ | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
    exact nomatch h

private theorem classifyNatRedFO_bin_res {env : Env md} {e a b : Expr md} {c : Key md}
    (he : e.constsResolve env = true) (h : classifyNatRedFO e = .bin c a b) :
    (env.find? c).isSome = true ∧ a.constsResolve env = true ∧ b.constsResolve env = true := by
  cases e with
  | app f arg =>
    simp only [Expr.constsResolve, Bool.and_eq_true] at he
    cases f with
    | const c' us =>
      cases us with
      | nil =>
        unfold classifyNatRedFO at h; dsimp only at h
        split at h <;> exact nomatch h
      | cons _ _ => exact nomatch h
    | app f₁ a₁ =>
      simp only [Expr.constsResolve, Bool.and_eq_true] at he
      unfold classifyNatRedFO at h; dsimp only at h
      cases hhd : exprAsConst? f₁ with
      | none => rw [hhd] at h; exact nomatch h
      | some hd =>
        rw [hhd] at h
        cases f₁ with
        | const n us =>
          obtain rfl := Option.some.inj hhd
          cases us with
          | nil =>
            obtain ⟨rfl, rfl, rfl⟩ := NatRedShape.bin.inj h
            exact ⟨he.1.1, he.1.2, he.2⟩
          | cons _ _ => exact nomatch h
        | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
        | lit _ | proj _ _ _ => exact nomatch hhd
    | bvar _ | fvar _ _ | sort _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      exact nomatch h
  | bvar _ | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
    exact nomatch h

private theorem classifyProjHeadFO_res {env : Env md} {fn' : Expr md} {args : List (Expr md)}
    (hfn : fn'.constsResolve env = true) (hargs : ∀ a ∈ args, a.constsResolve env = true) :
    match classifyProjHeadFO fn' args with
    | .beta lamFn bArgs =>
      lamFn.constsResolve env = true ∧ ∀ a ∈ bArgs, a.constsResolve env = true
    | .constSpine n _ cArgs =>
      (env.find? n).isSome = true ∧ ∀ a ∈ cArgs, a.constsResolve env = true
    | .stuck => True := by
  cases fn' with
  | lam ty body mb => exact ⟨hfn, hargs⟩
  | const n us => exact ⟨hfn, hargs⟩
  | app f a =>
    unfold classifyProjHeadFO; dsimp only
    have hsp := collectAppSpineAcc_eq (.app f a) args
    have hfnR : (collectAppSpineAcc (.app f a) args).fn.constsResolve env = true := by
      rw [hsp.1]; exact constsResolve_getAppFn hfn
    have hargsR : ∀ x ∈ (collectAppSpineAcc (.app f a) args).args, x.constsResolve env = true := by
      rw [hsp.2]
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact constsResolve_getAppArgs hfn x h1
      · exact hargs x h2
    cases hhd : (collectAppSpineAcc (.app f a) args).fn with
    | const n us =>
      rw [hhd] at hfnR
      exact ⟨hfnR, hargsR⟩
    | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => trivial
  | bvar _ | fvar _ _ | sort _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ => trivial

private theorem sameHeadMatchFO_res {env : Env md} {a' b' : Expr md}
    (ha : a'.constsResolve env = true) (hb : b'.constsResolve env = true) :
    match sameHeadMatchFO a' b' with
    | .constEq _ _ as bs =>
      (∀ x ∈ as, x.constsResolve env = true) ∧ (∀ y ∈ bs, y.constsResolve env = true)
    | .fvarEq as bs =>
      (∀ x ∈ as, x.constsResolve env = true) ∧ (∀ y ∈ bs, y.constsResolve env = true)
    | .none => True := by
  unfold sameHeadMatchFO
  by_cases hsh : sameAppHeadFast a' b' = true
  · rw [if_pos hsh]; dsimp only
    have hspA := collectAppSpineAcc_eq a' []
    have hspB := collectAppSpineAcc_eq b' []
    have hargsA : ∀ x ∈ (collectAppSpineAcc a' []).args, x.constsResolve env = true := by
      rw [hspA.2, List.append_nil]; exact constsResolve_getAppArgs ha
    have hargsB : ∀ y ∈ (collectAppSpineAcc b' []).args, y.constsResolve env = true := by
      rw [hspB.2, List.append_nil]; exact constsResolve_getAppArgs hb
    cases (collectAppSpineAcc a' []).fn with
    | const n us =>
      try dsimp only
      cases exprAsConst? (collectAppSpineAcc b' []).fn with
      | none => trivial
      | some hd =>
        try dsimp only
        by_cases hc : (keyEqFO n hd.name &&
            Nat.beq (collectAppSpineAcc a' []).args.length (collectAppSpineAcc b' []).args.length) = true
        · rw [if_pos hc]; exact ⟨hargsA, hargsB⟩
        · rw [if_neg hc]; trivial
    | fvar i _ =>
      try dsimp only
      cases exprAsFvarIdx? (collectAppSpineAcc b' []).fn with
      | none => trivial
      | some j =>
        try dsimp only
        by_cases hc : (Nat.beq i j &&
            Nat.beq (collectAppSpineAcc a' []).args.length (collectAppSpineAcc b' []).args.length) = true
        · rw [if_pos hc]; exact ⟨hargsA, hargsB⟩
        · rw [if_neg hc]; trivial
    | bvar _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      trivial
  · rw [if_neg hsh]; trivial

private theorem classifyStuckFO_res {env : Env md} {a' b' : Expr md}
    (ha : a'.constsResolve env = true) (hb : b'.constsResolve env = true) :
    match classifyStuckFO a' b' with
    | .okTrue | .okFalse | .eqLevel _ _ | .eqConst _ _ | .strLitL _ | .strLitR _ | .irrel => True
    | .defeqPair x y => x.constsResolve env = true ∧ y.constsResolve env = true
    | .binders _ ty₁ body₁ _ ty₂ body₂ _ =>
      ty₁.constsResolve env = true ∧ body₁.constsResolve env = true ∧
      ty₂.constsResolve env = true ∧ body₂.constsResolve env = true
    | .appApp fn₁ fn₂ as₁ as₂ =>
      fn₁.constsResolve env = true ∧ fn₂.constsResolve env = true ∧
      (∀ x ∈ as₁, x.constsResolve env = true) ∧ (∀ y ∈ as₂, y.constsResolve env = true)
    | .projSub e₁ e₂ => e₁.constsResolve env = true ∧ e₂.constsResolve env = true
    | .etaL ty₁ body₁ _ => ty₁.constsResolve env = true ∧ body₁.constsResolve env = true
    | .etaR ty₂ body₂ _ => ty₂.constsResolve env = true ∧ body₂.constsResolve env = true := by
  have hR : match stuckEtaROrIrrel b' with
      | .okTrue | .okFalse | .eqLevel _ _ | .eqConst _ _ | .strLitL _ | .strLitR _ | .irrel => True
      | .defeqPair x y => x.constsResolve env = true ∧ y.constsResolve env = true
      | .binders _ ty₁ body₁ _ ty₂ body₂ _ =>
        ty₁.constsResolve env = true ∧ body₁.constsResolve env = true ∧
        ty₂.constsResolve env = true ∧ body₂.constsResolve env = true
      | .appApp fn₁ fn₂ as₁ as₂ =>
        fn₁.constsResolve env = true ∧ fn₂.constsResolve env = true ∧
        (∀ x ∈ as₁, x.constsResolve env = true) ∧ (∀ y ∈ as₂, y.constsResolve env = true)
      | .projSub e₁ e₂ => e₁.constsResolve env = true ∧ e₂.constsResolve env = true
      | .etaL ty₁ body₁ _ => ty₁.constsResolve env = true ∧ body₁.constsResolve env = true
      | .etaR ty₂ body₂ _ => ty₂.constsResolve env = true ∧ body₂.constsResolve env = true := by
    cases b' with
    | lam ty body _ => simp only [Expr.constsResolve, Bool.and_eq_true] at hb; exact hb
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => trivial
  cases a' with
  | sort _ =>
    unfold classifyStuckFO; try dsimp only
    cases b' with
    | sort _ => trivial
    | lam ty₂ body₂ _ => simp only [Expr.constsResolve, Bool.and_eq_true] at hb; exact hb
    | bvar _ | fvar _ _ | const _ _ | app _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      trivial
  | lit l₁ =>
    unfold classifyStuckFO; try dsimp only
    cases b' with
    | lit l₂ =>
      try dsimp only
      by_cases hc : litEqFO l₁ l₂ = true
      · rw [if_pos hc]; trivial
      · rw [if_neg hc]; trivial
    | const c us =>
      try dsimp only
      cases l₁ with
      | strVal _ => trivial
      | natVal n =>
        try dsimp only
        cases us with
        | cons _ _ => trivial
        | nil =>
          try dsimp only
          by_cases hc1 : keyEqFO c natZeroName = true
          · rw [if_pos hc1]
            by_cases hc2 : Nat.beq n 0 = true
            · rw [if_pos hc2]; trivial
            · rw [if_neg hc2]; trivial
          · rw [if_neg hc1]; trivial
    | app f x =>
      try dsimp only
      simp only [Expr.constsResolve, Bool.and_eq_true] at hb
      cases exprAsConst? f with
      | none => trivial
      | some hd =>
        try dsimp only
        cases hd.levels with
        | cons _ _ => trivial
        | nil =>
          try dsimp only
          cases l₁ with
          | natVal n =>
            try dsimp only
            cases n with
            | zero => trivial
            | succ k =>
              try dsimp only
              by_cases hc : keyEqFO hd.name natSuccName = true
              · rw [if_pos hc]; exact ⟨ha, hb.2⟩
              · rw [if_neg hc]; trivial
          | strVal st =>
            try dsimp only
            by_cases hc : keyEqFO hd.name stringOfListName = true
            · rw [if_pos hc]; trivial
            · rw [if_neg hc]; trivial
    | lam ty₂ body₂ _ => simp only [Expr.constsResolve, Bool.and_eq_true] at hb; exact hb
    | bvar _ | fvar _ _ | sort _ | forallE _ _ _ | letE _ _ _ _ | proj _ _ _ => trivial
  | const n us =>
    unfold classifyStuckFO; try dsimp only
    cases b' with
    | lit l₂ =>
      try dsimp only
      cases l₂ with
      | strVal _ => trivial
      | natVal k =>
        try dsimp only
        cases us with
        | cons _ _ => trivial
        | nil =>
          try dsimp only
          by_cases hc1 : keyEqFO n natZeroName = true
          · rw [if_pos hc1]
            by_cases hc2 : Nat.beq k 0 = true
            · rw [if_pos hc2]; trivial
            · rw [if_neg hc2]; trivial
          · rw [if_neg hc1]; trivial
    | const n' us' =>
      try dsimp only
      by_cases hc : keyEqFO n n' = true
      · rw [if_pos hc]; trivial
      · rw [if_neg hc]; trivial
    | lam ty₂ body₂ _ => simp only [Expr.constsResolve, Bool.and_eq_true] at hb; exact hb
    | bvar _ | fvar _ _ | sort _ | app _ _ | forallE _ _ _ | letE _ _ _ _ | proj _ _ _ => trivial
  | fvar i _ =>
    unfold classifyStuckFO; try dsimp only
    cases b' with
    | fvar j _ =>
      try dsimp only [exprAsFvarIdx?]
      by_cases hc : Nat.beq i j = true
      · rw [if_pos hc]; trivial
      · rw [if_neg hc]; trivial
    | lam ty₂ body₂ _ => simp only [Expr.constsResolve, Bool.and_eq_true] at hb; exact hb
    | bvar _ | sort _ | const _ _ | app _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      trivial
  | forallE ty₁ body₁ _ =>
    simp only [Expr.constsResolve, Bool.and_eq_true] at ha
    unfold classifyStuckFO; try dsimp only
    cases b' with
    | forallE ty₂ body₂ _ =>
      simp only [Expr.constsResolve, Bool.and_eq_true] at hb
      exact ⟨ha.1, ha.2, hb.1, hb.2⟩
    | lam ty₂ body₂ _ => simp only [Expr.constsResolve, Bool.and_eq_true] at hb; exact hb
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      trivial
  | lam ty₁ body₁ _ =>
    simp only [Expr.constsResolve, Bool.and_eq_true] at ha
    unfold classifyStuckFO; try dsimp only
    cases b' with
    | lam ty₂ body₂ _ =>
      simp only [Expr.constsResolve, Bool.and_eq_true] at hb
      exact ⟨ha.1, ha.2, hb.1, hb.2⟩
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | forallE _ _ _ | letE _ _ _ _ | lit _
    | proj _ _ _ => exact ha
  | app f₁ a₁ =>
    unfold classifyStuckFO; try dsimp only
    cases b' with
    | lit l₂ =>
      try dsimp only
      simp only [Expr.constsResolve, Bool.and_eq_true] at ha
      cases exprAsConst? f₁ with
      | none => trivial
      | some hd =>
        try dsimp only
        cases hd.levels with
        | cons _ _ => trivial
        | nil =>
          try dsimp only
          cases l₂ with
          | natVal n =>
            try dsimp only
            cases n with
            | zero => trivial
            | succ k =>
              try dsimp only
              by_cases hc : keyEqFO hd.name natSuccName = true
              · rw [if_pos hc]; exact ⟨ha.2, hb⟩
              · rw [if_neg hc]; trivial
          | strVal st =>
            try dsimp only
            by_cases hc : keyEqFO hd.name stringOfListName = true
            · rw [if_pos hc]; trivial
            · rw [if_neg hc]; trivial
    | app f₂ a₂ =>
      try dsimp only
      by_cases hsh : sameAppHeadFast (.app f₁ a₁) (.app f₂ a₂) = true
      · rw [if_pos hsh]; trivial
      · rw [if_neg hsh]; try dsimp only
        by_cases hlen : Nat.beq (collectAppSpineAcc f₁ [a₁]).args.length
            (collectAppSpineAcc f₂ [a₂]).args.length = true
        · rw [if_pos hlen]
          have hsp1 := collectAppSpineAcc_app_singleton f₁ a₁
          have hsp2 := collectAppSpineAcc_app_singleton f₂ a₂
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hsp1.1]; exact constsResolve_getAppFn ha
          · rw [hsp2.1]; exact constsResolve_getAppFn hb
          · rw [hsp1.2]; exact constsResolve_getAppArgs ha
          · rw [hsp2.2]; exact constsResolve_getAppArgs hb
        · rw [if_neg hlen]; trivial
    | lam ty₂ body₂ _ => simp only [Expr.constsResolve, Bool.and_eq_true] at hb; exact hb
    | bvar _ | fvar _ _ | sort _ | const _ _ | forallE _ _ _ | letE _ _ _ _ | proj _ _ _ => trivial
  | proj s₁ i₁ e₁ =>
    try dsimp only
    simp only [Expr.constsResolve, Bool.and_eq_true] at ha
    unfold classifyStuckFO; try dsimp only
    cases b' with
    | proj s₂ i₂ e₂ =>
      try dsimp only
      simp only [Expr.constsResolve, Bool.and_eq_true] at hb
      try dsimp only [exprAsProj?]
      by_cases hc : (keyEqFO s₁ s₂ && Nat.beq i₁ i₂) = true
      · rw [if_pos hc]; exact ⟨ha.2, hb.2⟩
      · rw [if_neg hc]; trivial
    | lam ty₂ body₂ _ => simp only [Expr.constsResolve, Bool.and_eq_true] at hb; exact hb
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ =>
      trivial
  | bvar _ | letE _ _ _ _ => exact hR

private theorem recFireComparandsFO_constsResolve {env : Env md} (hwf : EnvWF env)
    {k : Key md} {cv : ConstantVal md} {mI rP : Nat} {rules : List (RecRule md)}
    (hf : env.find? k = some (.recInfo cv mI rP rules))
    {rl : RecRule md} (hrl : rl ∈ rules) (us : List Level) (cvjLps : List LevelParam)
    {args : List (Expr md)} (hargs : ∀ a ∈ args, a.constsResolve env = true) :
    ∀ x ∈ (recFireComparandsFO rl cv.levelParams us cvjLps args rP).2,
      x.constsResolve env = true := by
  rw [recFireComparandsFO_eq]
  unfold recFireComparands
  cases hfire : rl.fire with
  | nested lvls pins =>
    intro x hx
    obtain ⟨pin, hpin, rfl⟩ := List.mem_map.mp hx
    have hpinRes := ((hwf _ (List.mem_of_find?_eq_some hf)).2.2.2.2.2.1 cv mI rP rules rfl rl hrl).2.2.2.2
      lvls pins hfire |>.2.2.1 pin hpin |>.2.2.1
    exact instSpine_constsResolve (rP - 1)
      ((Expr.constsResolve_instantiateLevelParams _ _).trans hpinRes)
      (take_constsResolve rP hargs)
  | plain | inert =>
    exact take_constsResolve rl.ctorParams hargs

private theorem step_sim_reduceNat {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hnop : NatOpGuardInv env) {fuel : Nat}
    (ih : CoreFinalSim env ctx fuel) :
    ∀ d e, e.constsResolve env = true →
      reduceNatFinal (fuel + 1) ctx d e = reduceNatFastP ctx.prim (fuel + 1) (mkTrieOfEnv env) 0 d e ∧
      ∀ r, reduceNatFinal (fuel + 1) ctx d e = .ok (some r) → r.constsResolve env = true := by
  intro d e he
  have hag := mkTrieOfEnv_agree env
  have hnatE : ctx.hasNat = natLitSupportedIdx (mkTrieOfEnv env) 0 :=
    hfa.hasNat.trans (natLitSupportedIdx_eq hag).symm
  unfold reduceNatFinal reduceNatFastP
  cases hcl : classifyNatRedFO e with
  | none => exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩
  | succ b =>
    try dsimp only
    have hb := classifyNatRedFO_succ_res he hcl
    rw [hnatE]
    by_cases hnat : natLitSupportedIdx (mkTrieOfEnv env) 0 = true
    · (rw [if_pos hnat] <;> try rw [if_pos hnat])
      obtain ⟨hwEq, hwRes⟩ := ih.whnf d b hb
      rw [hwEq]
      refine ⟨by close_at0, fun r hr => ?_⟩
      cases hw : whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d b with
      | error _ => (try simp only [hw] at hr); exact nomatch hr
      | ok wb =>
        try dsimp only
        try simp only [hw] at hr
        cases hraw : rawNatLit?FO wb with
        | none => (try simp only [hraw] at hr); exact nomatch (SilentM.ok.inj hr)
        | some n =>
          try dsimp only
          try simp only [hraw] at hr
          obtain rfl := Option.some.inj (SilentM.ok.inj hr)
          have hns : natLitSupported env = true := (natLitSupportedIdx_eq hag).symm.trans hnat
          obtain ⟨hn, hnz, hnsu⟩ := constsResolve_natLit_of_supported hns
          simp only [Expr.constsResolve, Bool.and_eq_true]; exact ⟨⟨hn, hnz⟩, hnsu⟩
    · (rw [if_neg hnat] <;> try rw [if_neg hnat])
      exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩
  | bin c a b =>
    try dsimp only
    obtain ⟨hc, ha, hb⟩ := classifyNatRedFO_bin_res he hcl
    have hns : natOpStoredFinal ctx c = natOpStoredIdx (mkTrieOfEnv env) 0 c :=
      (natOpStoredFinal_eq hfa hc).trans (natOpStoredIdx_eq hag c).symm
    rw [hns, hnatE]
    by_cases hbin : (isNatBinOp c && natOpStoredIdx (mkTrieOfEnv env) 0 c) = true
    · (rw [if_pos hbin] <;> try rw [if_pos hbin])
      obtain ⟨hwaEq, _⟩ := ih.whnf d a ha
      obtain ⟨hwbEq, _⟩ := ih.whnf d b hb
      rw [hwaEq, hwbEq]
      refine ⟨by close_at0, fun r hr => ?_⟩
      cases hwa : whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a with
      | error _ => (try simp only [hwa] at hr); exact nomatch hr
      | ok wa =>
        try dsimp only
        try simp only [hwa] at hr
        cases hna : rawNatLit?FO wa with
        | none => (try simp only [hna] at hr); exact nomatch (SilentM.ok.inj hr)
        | some n₁ =>
          try dsimp only
          try simp only [hna] at hr
          cases hwb : whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d b with
          | error _ => (try simp only [hwb] at hr); exact nomatch hr
          | ok wb =>
            try dsimp only
            try simp only [hwb] at hr
            cases hnb : rawNatLit?FO wb with
            | none => (try simp only [hnb] at hr); exact nomatch (SilentM.ok.inj hr)
            | some n₂ =>
              try dsimp only
              try simp only [hnb] at hr
              have hres : natOpResult c n₁ n₂ = some r := by
                rw [← natOpResultFO_eq]; exact SilentM.ok.inj hr
              have hstored : natOpStored env c = true := by
                rw [← natOpStoredIdx_eq hag c]
                exact (Bool.and_eq_true _ _ |>.mp hbin).2
              have hmemOp : c ∈ natOpNames ∨ c ∈ natDivModNames := by
                have his : isNatBinOp c = true := (Bool.and_eq_true _ _ |>.mp hbin).1
                cases c with
                | id _ | aux _ _ => simp [isNatBinOp] at his
                | role r =>
                  cases r <;> solve
                    | left; simp [natOpNames, natPredName, natAddName, natSubName,
                        natMulName, natPowName, natBeqName, natBleName, roleKey]
                    | right; simp [natDivModNames, natDivName, natModName, natGcdName,
                        natLandName, natLorName, natXorName, natShiftLeftName, natShiftRightName,
                        roleKey]
                    | exact Bool.noConfusion his
              exact constsResolve_natOpResult (hnop c hmemOp hstored) hres
    · (rw [if_neg hbin] <;> try rw [if_neg hbin])
      by_cases hwfop : (keyListContainsFO natOpWfNames c && natLitSupportedIdx (mkTrieOfEnv env) 0) = true
      · (rw [if_pos hwfop] <;> try rw [if_pos hwfop])
        obtain ⟨hwaEq, _⟩ := ih.whnf d a ha
        obtain ⟨hwbEq, _⟩ := ih.whnf d b hb
        rw [hwaEq, hwbEq]
        refine ⟨by close_at0, fun r hr => ?_⟩
        cases hwa : whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a with
        | error _ => (try simp only [hwa] at hr); exact nomatch hr
        | ok wa =>
          try dsimp only
          try simp only [hwa] at hr
          cases hna : rawNatLit?FO wa with
          | none => (try simp only [hna] at hr); exact nomatch (SilentM.ok.inj hr)
          | some n₁ =>
            try dsimp only
            try simp only [hna] at hr
            cases hwb : whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d b with
            | error _ => (try simp only [hwb] at hr); exact nomatch hr
            | ok wb =>
              try dsimp only
              try simp only [hwb] at hr
              cases hnb : rawNatLit?FO wb with
              | none => (try simp only [hnb] at hr); exact nomatch (SilentM.ok.inj hr)
              | some _ => (try simp only [hnb] at hr); exact nomatch hr
      · (rw [if_neg hwfop] <;> try rw [if_neg hwfop])
        exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩

private theorem step_sim_extractNat {env : Env md} {ctx : FinalEnv md} {fuel : Nat}
    (ih : CoreFinalSim env ctx fuel) :
    ∀ d e, e.constsResolve env = true →
      extractNatFinal (fuel + 1) ctx d e = extractNatFastP ctx.prim (fuel + 1) (mkTrieOfEnv env) 0 d e := by
  intro d e he
  unfold extractNatFinal extractNatFastP
  cases rawNatLit?FO e with
  | some _ => rfl
  | none =>
    try dsimp only
    rw [(ih.whnf d e he).1]
    cases whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d e <;> rfl

private theorem step_sim_extractInt {env : Env md} {ctx : FinalEnv md} {fuel : Nat}
    (ih : CoreFinalSim env ctx fuel) :
    ∀ d e, e.constsResolve env = true →
      extractIntFinal (fuel + 1) ctx d e = extractIntFastP ctx.prim (fuel + 1) (mkTrieOfEnv env) 0 d e := by
  intro d e he
  unfold extractIntFinal extractIntFastP
  cases hm : matchIntCtorFO e with
  | ofNat a =>
    try dsimp only
    have h1 := matchIntCtorFO_ofNat hm
    rw [h1] at he
    have ha : a.constsResolve env = true := (Bool.and_eq_true _ _ |>.mp he).2
    rw [ih.extractNat d a ha]
    cases extractNatFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a with
    | error _ => rfl
    | ok optN => cases optN <;> rfl
  | negSucc a =>
    try dsimp only
    have h1 := matchIntCtorFO_negSucc hm
    rw [h1] at he
    have ha : a.constsResolve env = true := (Bool.and_eq_true _ _ |>.mp he).2
    rw [ih.extractNat d a ha]
    cases extractNatFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a with
    | error _ => rfl
    | ok optN => cases optN <;> rfl
  | none =>
    try dsimp only
    obtain ⟨hwEq, hwRes⟩ := ih.whnf d e he
    rw [hwEq]
    cases hw : whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d e with
    | error _ => rfl
    | ok w =>
      try dsimp only
      have hwR := hwRes w (hwEq.trans hw)
      cases hmw : matchIntCtorFO w with
      | ofNat a =>
        try dsimp only
        rw [matchIntCtorFO_ofNat hmw] at hwR
        rw [ih.extractNat d a (Bool.and_eq_true _ _ |>.mp hwR).2]
        cases extractNatFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a with
        | error _ => rfl
        | ok optN => cases optN <;> rfl
      | negSucc a =>
        try dsimp only
        rw [matchIntCtorFO_negSucc hmw] at hwR
        rw [ih.extractNat d a (Bool.and_eq_true _ _ |>.mp hwR).2]
        cases extractNatFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a with
        | error _ => rfl
        | ok optN => cases optN <;> rfl
      | none => rfl

private theorem step_sim_extractBvOfNat {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env) {fuel : Nat}
    (ih : CoreFinalSim env ctx fuel) :
    ∀ d w e, e.constsResolve env = true →
      extractBvOfNatFinal (fuel + 1) ctx d w e =
        extractBvOfNatFastP ctx.prim (fuel + 1) (mkTrieOfEnv env) 0 d w e := by
  intro d w e he
  have hag := mkTrieOfEnv_agree env
  unfold extractBvOfNatFinal extractBvOfNatFastP
  cases hm : matchBvOfNatFO e with
  | some p =>
    try dsimp only
    rw [matchBvOfNatFO_some hm] at he
    simp only [Expr.constsResolve, Bool.and_eq_true] at he
    rw [ih.extractNat d p.width he.1.2, ih.extractNat d p.val he.2]
    cases extractNatFastP ctx.prim fuel (mkTrieOfEnv env) 0 d p.width with
    | error _ => rfl
    | ok optW => cases optW <;> rfl
  | none =>
    try dsimp only
    obtain ⟨hwcEq, hwcRes⟩ := ih.whnfCore d e he
    rw [hwcEq]
    cases hwc : whnfCoreFastP ctx.prim fuel (mkTrieOfEnv env) 0 d e with
    | error _ => rfl
    | ok w1 =>
      try dsimp only
      have hw1R := hwcRes w1 (hwcEq.trans hwc)
      cases hmw : matchBvOfNatFO w1 with
      | some p =>
        try dsimp only
        rw [matchBvOfNatFO_some hmw] at hw1R
        simp only [Expr.constsResolve, Bool.and_eq_true] at hw1R
        rw [ih.extractNat d p.width hw1R.1.2, ih.extractNat d p.val hw1R.2]
        cases extractNatFastP ctx.prim fuel (mkTrieOfEnv env) 0 d p.width with
        | error _ => rfl
        | ok optW => cases optW <;> rfl
      | none =>
        try dsimp only
        rw [unfoldDefinitionFinal_eq hfa hw1R, unfoldDefinitionIdx_eq hag]
        cases hu : unfoldDefinition env w1 with
        | none => rfl
        | some w2 => exact ih.extractBvOfNat d w w2 (constsResolve_unfoldDefinition hwf hw1R hu)

private theorem step_sim_extractChar {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env) {fuel : Nat}
    (ih : CoreFinalSim env ctx fuel) :
    ∀ d e, e.constsResolve env = true →
      extractCharFinal (fuel + 1) ctx d e =
        extractCharFastP ctx.prim (fuel + 1) (mkTrieOfEnv env) 0 d e := by
  intro d e he
  have hag := mkTrieOfEnv_agree env
  unfold extractCharFinal extractCharFastP
  cases hm : matchCharOfNatFO e with
  | some a =>
    try dsimp only
    rw [matchCharOfNatFO_some hm] at he
    rw [ih.extractNat d a (Bool.and_eq_true _ _ |>.mp he).2]
    cases extractNatFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a with
    | error _ => rfl
    | ok optCp => cases optCp <;> rfl
  | none =>
    try dsimp only
    obtain ⟨hwcEq, hwcRes⟩ := ih.whnfCore d e he
    rw [hwcEq]
    cases hwc : whnfCoreFastP ctx.prim fuel (mkTrieOfEnv env) 0 d e with
    | error _ => rfl
    | ok w1 =>
      try dsimp only
      have hw1R := hwcRes w1 (hwcEq.trans hwc)
      cases hmw : matchCharOfNatFO w1 with
      | some a =>
        try dsimp only
        rw [matchCharOfNatFO_some hmw] at hw1R
        rw [ih.extractNat d a (Bool.and_eq_true _ _ |>.mp hw1R).2]
        cases extractNatFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a with
        | error _ => rfl
        | ok optCp => cases optCp <;> rfl
      | none =>
        try dsimp only
        have hUnf : (match unfoldDefinitionFinal ctx w1 with
            | some w2 => extractCharFinal fuel ctx d w2
            | none => .ok none) =
            (match unfoldDefinitionIdx (mkTrieOfEnv env) 0 w1 with
            | some w2 => extractCharFastP ctx.prim fuel (mkTrieOfEnv env) 0 d w2
            | none => .ok none) := by
          rw [unfoldDefinitionFinal_eq hfa hw1R, unfoldDefinitionIdx_eq hag]
          cases hu : unfoldDefinition env w1 with
          | none => rfl
          | some w2 => exact ih.extractChar d w2 (constsResolve_unfoldDefinition hwf hw1R hu)
        by_cases hpc : (ctx.prim.any && isPrimRedCandidate ctx.prim w1) = true
        · (rw [if_pos hpc] <;> try rw [if_pos hpc])
          obtain ⟨hrEq, hrRes⟩ := ih.reducePrim d w1 hw1R
          rw [hrEq]
          cases hr : reducePrimFastP ctx.prim fuel (mkTrieOfEnv env) 0 d w1 with
          | error _ => rfl
          | ok optR =>
            try dsimp only
            cases optR with
            | some w2 => exact ih.extractChar d w2 (hrRes w2 (hrEq.trans hr))
            | none => exact hUnf
        · (rw [if_neg hpc] <;> try rw [if_neg hpc])
          exact hUnf

private theorem step_sim_foldCharList {env : Env md} {ctx : FinalEnv md} {fuel : Nat}
    (ih : CoreFinalSim env ctx fuel) :
    ∀ d e, e.constsResolve env = true →
      foldCharListFinal (fuel + 1) ctx d e =
        foldCharListFastP ctx.prim (fuel + 1) (mkTrieOfEnv env) 0 d e := by
  intro d e he
  have hTyEq : ∀ tyE : Expr md, tyE.constsResolve env = true →
      (if isCharConstFO tyE then .ok true
       else match whnfFinal fuel ctx d tyE with
         | .error _ => .error () | .ok wTy => .ok (isCharConstFO wTy) : SilentM md Bool) =
      (if isCharConstFO tyE then .ok true
       else match whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d tyE with
         | .error _ => .error () | .ok wTy => .ok (isCharConstFO wTy)) := by
    intro tyE hty
    by_cases hc : isCharConstFO tyE = true
    · (rw [if_pos hc] <;> try rw [if_pos hc])
    · (rw [if_neg hc] <;> try rw [if_neg hc])
      rw [(ih.whnf d tyE hty).1]
  have hStepBody : ∀ st : CharListStep md,
      (match st with
       | .none => True
       | .nil tyE => tyE.constsResolve env = true
       | .cons tyE chE tlE =>
         tyE.constsResolve env = true ∧ chE.constsResolve env = true ∧ tlE.constsResolve env = true) →
      (match st with
       | .none => .ok none
       | .nil tyE =>
         let tyOk : SilentM md Bool :=
           if isCharConstFO tyE then .ok true
           else match whnfFinal fuel ctx d tyE with
             | .error _ => .error () | .ok wTy => .ok (isCharConstFO wTy)
         match tyOk with
         | .error _ => .error ()
         | .ok ok => match ok with | true => .ok (some Utf8Buf.empty) | false => .ok none
       | .cons tyE chE tlE =>
         let tyOk : SilentM md Bool :=
           if isCharConstFO tyE then .ok true
           else match whnfFinal fuel ctx d tyE with
             | .error _ => .error () | .ok wTy => .ok (isCharConstFO wTy)
         match tyOk with
         | .error _ => .error ()
         | .ok ok =>
           match ok with
           | false => .ok none
           | true =>
             match extractCharFinal fuel ctx d chE with
             | .error _ => .error ()
             | .ok optCp =>
               match optCp with
               | none => .ok none
               | some cp =>
                 match hcp : isValidCharScalarFO cp with
                 | false => .ok none
                 | true =>
                   match foldCharListFinal fuel ctx d tlE with
                   | .error _ => .error ()
                   | .ok optTl =>
                     match optTl with
                     | none => .ok none
                     | some tlBuf => .ok (some (Utf8Buf.prependChar cp hcp tlBuf)) :
        SilentM md (Option Utf8Buf)) =
      (match st with
       | .none => .ok none
       | .nil tyE =>
         let tyOk : SilentM md Bool :=
           if isCharConstFO tyE then .ok true
           else match whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d tyE with
             | .error _ => .error () | .ok wTy => .ok (isCharConstFO wTy)
         match tyOk with
         | .error _ => .error ()
         | .ok ok => match ok with | true => .ok (some Utf8Buf.empty) | false => .ok none
       | .cons tyE chE tlE =>
         let tyOk : SilentM md Bool :=
           if isCharConstFO tyE then .ok true
           else match whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d tyE with
             | .error _ => .error () | .ok wTy => .ok (isCharConstFO wTy)
         match tyOk with
         | .error _ => .error ()
         | .ok ok =>
           match ok with
           | false => .ok none
           | true =>
             match extractCharFastP ctx.prim fuel (mkTrieOfEnv env) 0 d chE with
             | .error _ => .error ()
             | .ok optCp =>
               match optCp with
               | none => .ok none
               | some cp =>
                 match hcp : isValidCharScalarFO cp with
                 | false => .ok none
                 | true =>
                   match foldCharListFastP ctx.prim fuel (mkTrieOfEnv env) 0 d tlE with
                   | .error _ => .error ()
                   | .ok optTl =>
                     match optTl with
                     | none => .ok none
                     | some tlBuf => .ok (some (Utf8Buf.prependChar cp hcp tlBuf))) := by
    intro st hst
    cases st with
    | none => rfl
    | nil tyE => dsimp only; rw [hTyEq tyE hst]
    | cons tyE chE tlE =>
      dsimp only
      rw [hTyEq tyE hst.1, ih.extractChar d chE hst.2.1, ih.foldCharList d tlE hst.2.2]
  unfold foldCharListFinal foldCharListFastP
  cases hm : matchCharListHeadFO e with
  | nil tyE =>
    try dsimp only
    rw [matchCharListHeadFO_nil hm] at he
    exact hStepBody (.nil tyE) (Bool.and_eq_true _ _ |>.mp he).2
  | cons tyE chE tlE =>
    try dsimp only
    rw [matchCharListHeadFO_cons hm] at he
    simp only [Expr.constsResolve, Bool.and_eq_true] at he
    exact hStepBody (.cons tyE chE tlE) ⟨he.1.1.2, he.1.2, he.2⟩
  | none =>
    try dsimp only
    obtain ⟨hwEq, hwRes⟩ := ih.whnf d e he
    rw [hwEq]
    cases hw : whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d e with
    | error _ => rfl
    | ok w =>
      try dsimp only
      have hwR := hwRes w (hwEq.trans hw)
      cases hmw : matchCharListHeadFO w with
      | none => rfl
      | nil tyE =>
        try dsimp only
        rw [matchCharListHeadFO_nil hmw] at hwR
        exact hStepBody (.nil tyE) (Bool.and_eq_true _ _ |>.mp hwR).2
      | cons tyE chE tlE =>
        try dsimp only
        rw [matchCharListHeadFO_cons hmw] at hwR
        simp only [Expr.constsResolve, Bool.and_eq_true] at hwR
        exact hStepBody (.cons tyE chE tlE) ⟨hwR.1.1.2, hwR.1.2, hwR.2⟩

private theorem step_sim_reducePrimUn1 {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) {fuel : Nat} (ih : CoreFinalSim env ctx fuel) :
    ∀ d r a, isPrimArity1Role ctx.prim r = true → a.constsResolve env = true →
      reducePrimUn1Final (fuel + 1) ctx d r a =
        reducePrimUn1FastP ctx.prim (fuel + 1) (mkTrieOfEnv env) 0 d r a ∧
      ∀ out, reducePrimUn1Final (fuel + 1) ctx d r a = .ok (some out) →
        out.constsResolve env = true := by
  intro d r a hrole ha
  have hag := mkTrieOfEnv_agree env
  have hnatE : ctx.hasNat = natLitSupportedIdx (mkTrieOfEnv env) 0 :=
    hfa.hasNat.trans (natLitSupportedIdx_eq hag).symm
  have hstrE : ctx.hasStr = strLitSupportedIdx (mkTrieOfEnv env) 0 :=
    hfa.hasStr.trans (strLitSupportedIdx_eq hag).symm
  unfold reducePrimUn1Final reducePrimUn1FastP
  by_cases h1 : roleEqFO r .stringOfList = true
  · (rw [if_pos h1] <;> try rw [if_pos h1])
    rw [hstrE]
    by_cases hs : strLitSupportedIdx (mkTrieOfEnv env) 0 = true
    · (rw [if_pos hs] <;> try rw [if_pos hs])
      rw [ih.foldCharList d a ha]
      refine ⟨rfl, fun out hout => ?_⟩
      cases hf : foldCharListFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a with
      | error _ => simp only [hf] at hout; exact nomatch hout
      | ok optBuf =>
        simp only [hf] at hout
        cases optBuf with
        | none => exact nomatch (SilentM.ok.inj hout)
        | some buf =>
          obtain rfl := Option.some.inj (SilentM.ok.inj hout)
          exact constsResolve_strLit_expr ((strLitSupportedIdx_eq hag).symm.trans hs) buf.toString
    · (rw [if_neg hs] <;> try rw [if_neg hs])
      exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩
  (rw [if_neg h1] <;> try rw [if_neg h1])
  by_cases h2 : roleEqFO r .intNeg = true
  · (rw [if_pos h2] <;> try rw [if_pos h2])
    obtain rfl : r = .intNeg := by rw [roleEqFO_eq, beq_iff_eq] at h2; exact h2
    have hIntE : ctx.hasIntCtors = intCtorsSupportedIdx (mkTrieOfEnv env) 0 :=
      (hfa.hasIntCtors hrole).trans (intCtorsSupportedIdx_eq hag).symm
    rw [hIntE]
    by_cases hs : intCtorsSupportedIdx (mkTrieOfEnv env) 0 = true
    · (rw [if_pos hs] <;> try rw [if_pos hs])
      rw [ih.extractInt d a ha]
      refine ⟨rfl, fun out hout => ?_⟩
      cases hf : extractIntFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a with
      | error _ => simp only [hf] at hout; exact nomatch hout
      | ok optA =>
        simp only [hf] at hout
        cases optA with
        | none => exact nomatch (SilentM.ok.inj hout)
        | some sa =>
          obtain rfl := Option.some.inj (SilentM.ok.inj hout)
          exact constsResolve_mkIntExpr ((intCtorsSupportedIdx_eq hag).symm.trans hs) (primIntNeg sa)
    · (rw [if_neg hs] <;> try rw [if_neg hs])
      exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩
  (rw [if_neg h2] <;> try rw [if_neg h2])
  by_cases h3 : roleEqFO r .intNatAbs = true
  · (rw [if_pos h3] <;> try rw [if_pos h3])
    rw [hnatE]
    by_cases hs : natLitSupportedIdx (mkTrieOfEnv env) 0 = true
    · (rw [if_pos hs] <;> try rw [if_pos hs])
      rw [ih.extractInt d a ha]
      refine ⟨rfl, fun out hout => ?_⟩
      cases hf : extractIntFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a with
      | error _ => simp only [hf] at hout; exact nomatch hout
      | ok optA =>
        simp only [hf] at hout
        cases optA with
        | none => exact nomatch (SilentM.ok.inj hout)
        | some sa =>
          obtain rfl := Option.some.inj (SilentM.ok.inj hout)
          exact constsResolve_natLit_expr ((natLitSupportedIdx_eq hag).symm.trans hs) (primIntNatAbs sa)
    · (rw [if_neg hs] <;> try rw [if_neg hs])
      exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩
  (rw [if_neg h3] <;> try rw [if_neg h3])
  by_cases h4 : roleEqFO r .charUtf8Size = true
  · (rw [if_pos h4] <;> try rw [if_pos h4])
    rw [hnatE]
    by_cases hs : natLitSupportedIdx (mkTrieOfEnv env) 0 = true
    · (rw [if_pos hs] <;> try rw [if_pos hs])
      rw [ih.extractChar d a ha]
      refine ⟨rfl, fun out hout => ?_⟩
      cases hf : extractCharFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a with
      | error _ => simp only [hf] at hout; exact nomatch hout
      | ok optCp =>
        simp only [hf] at hout
        cases optCp with
        | none => exact nomatch (SilentM.ok.inj hout)
        | some cp =>
          obtain rfl := Option.some.inj (SilentM.ok.inj hout)
          exact constsResolve_natLit_expr ((natLitSupportedIdx_eq hag).symm.trans hs) (primCharUtf8Size cp)
    · (rw [if_neg hs] <;> try rw [if_neg hs])
      exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩
  (rw [if_neg h4] <;> try rw [if_neg h4])
  by_cases h5 : roleEqFO r .stringUtf8ByteSize = true
  · (rw [if_pos h5] <;> try rw [if_pos h5])
    rw [hnatE]
    by_cases hs : natLitSupportedIdx (mkTrieOfEnv env) 0 = true
    · (rw [if_pos hs] <;> try rw [if_pos hs])
      rw [(ih.whnf d a ha).1]
      refine ⟨rfl, fun out hout => ?_⟩
      cases hw : whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a with
      | error _ => simp only [hw] at hout; exact nomatch hout
      | ok wa =>
        simp only [hw] at hout
        cases hsl : exprAsStrLit? wa with
        | none => simp only [hsl] at hout; exact nomatch (SilentM.ok.inj hout)
        | some s =>
          simp only [hsl] at hout
          obtain rfl := Option.some.inj (SilentM.ok.inj hout)
          exact constsResolve_natLit_expr ((natLitSupportedIdx_eq hag).symm.trans hs) _
    · (rw [if_neg hs] <;> try rw [if_neg hs])
      exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩
  (rw [if_neg h5] <;> try rw [if_neg h5])
  by_cases h6 : roleEqFO r .stringBack = true
  · (rw [if_pos h6] <;> try rw [if_pos h6])
    rw [hstrE]
    by_cases hs : strLitSupportedIdx (mkTrieOfEnv env) 0 = true
    · (rw [if_pos hs] <;> try rw [if_pos hs])
      rw [(ih.whnf d a ha).1]
      refine ⟨rfl, fun out hout => ?_⟩
      cases hw : whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a with
      | error _ => simp only [hw] at hout; exact nomatch hout
      | ok wa =>
        simp only [hw] at hout
        cases hsl : exprAsStrLit? wa with
        | none => simp only [hsl] at hout; exact nomatch (SilentM.ok.inj hout)
        | some s =>
          simp only [hsl] at hout
          obtain rfl := Option.some.inj (SilentM.ok.inj hout)
          exact constsResolve_charOfNatLit ((strLitSupportedIdx_eq hag).symm.trans hs) _
    · (rw [if_neg hs] <;> try rw [if_neg hs])
      exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩
  (rw [if_neg h6] <;> try rw [if_neg h6])
  by_cases h7 : roleEqFO r .stringToByteArray = true
  · (rw [if_pos h7] <;> try rw [if_pos h7])
    obtain rfl : r = .stringToByteArray := by rw [roleEqFO_eq, beq_iff_eq] at h7; exact h7
    have hToBAE : ctx.hasStrToBA = strToBASupportedIdx (mkTrieOfEnv env) 0 :=
      (hfa.hasStrToBA hrole).trans (strToBASupportedIdx_eq hag).symm
    rw [hToBAE]
    by_cases hs : strToBASupportedIdx (mkTrieOfEnv env) 0 = true
    · (rw [if_pos hs] <;> try rw [if_pos hs])
      rw [(ih.whnf d a ha).1]
      refine ⟨rfl, fun out hout => ?_⟩
      cases hw : whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a with
      | error _ => simp only [hw] at hout; exact nomatch hout
      | ok wa =>
        simp only [hw] at hout
        cases hsl : exprAsStrLit? wa with
        | none => simp only [hsl] at hout; exact nomatch (SilentM.ok.inj hout)
        | some s =>
          simp only [hsl] at hout
          by_cases hemp : primBytesIsEmpty s.toByteArray.data.toList = true
          · rw [if_pos hemp] at hout
            obtain rfl := Option.some.inj (SilentM.ok.inj hout)
            exact constsResolve_byteArrayEmpty ((strToBASupportedIdx_eq hag).symm.trans hs)
          · rw [if_neg hemp] at hout; exact nomatch (SilentM.ok.inj hout)
    · (rw [if_neg hs] <;> try rw [if_neg hs])
      exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩
  (rw [if_neg h7] <;> try rw [if_neg h7])
  exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩

private theorem step_sim_reducePrimBin2 {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) {fuel : Nat} (ih : CoreFinalSim env ctx fuel) :
    ∀ d r a b, isPrimArity2Role ctx.prim r = true →
      a.constsResolve env = true → b.constsResolve env = true →
      reducePrimBin2Final (fuel + 1) ctx d r a b =
        reducePrimBin2FastP ctx.prim (fuel + 1) (mkTrieOfEnv env) 0 d r a b ∧
      ∀ out, reducePrimBin2Final (fuel + 1) ctx d r a b = .ok (some out) →
        out.constsResolve env = true := by
  intro d r a b hrole ha hb
  have hag := mkTrieOfEnv_agree env
  have hnatE : ctx.hasNat = natLitSupportedIdx (mkTrieOfEnv env) 0 :=
    hfa.hasNat.trans (natLitSupportedIdx_eq hag).symm
  have hstrE : ctx.hasStr = strLitSupportedIdx (mkTrieOfEnv env) 0 :=
    hfa.hasStr.trans (strLitSupportedIdx_eq hag).symm
  unfold reducePrimBin2Final reducePrimBin2FastP
  by_cases hg1 : (roleEqFO r .intAdd || roleEqFO r .intSub || roleEqFO r .intMul ||
      roleEqFO r .intEdiv || roleEqFO r .intEmod) = true
  · (rw [if_pos hg1] <;> try rw [if_pos hg1])
    have hpInt : ctx.prim.int = true := by
      simp only [roleEqFO_eq, Bool.or_eq_true, beq_iff_eq] at hg1
      rcases hg1 with (((rfl | rfl) | rfl) | rfl) | rfl <;> exact hrole
    have hIntE : ctx.hasIntCtors = intCtorsSupportedIdx (mkTrieOfEnv env) 0 :=
      (hfa.hasIntCtors hpInt).trans (intCtorsSupportedIdx_eq hag).symm
    rw [hIntE]
    by_cases hs : intCtorsSupportedIdx (mkTrieOfEnv env) 0 = true
    · (rw [if_pos hs] <;> try rw [if_pos hs])
      rw [ih.extractInt d a ha, ih.extractInt d b hb]
      refine ⟨rfl, fun out hout => ?_⟩
      have hIs : intCtorsSupported env = true := (intCtorsSupportedIdx_eq hag).symm.trans hs
      cases hfa' : extractIntFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a with
      | error _ => simp only [hfa'] at hout; exact nomatch hout
      | ok optA =>
        simp only [hfa'] at hout
        cases optA with
        | none => exact nomatch (SilentM.ok.inj hout)
        | some sa =>
          cases hfb' : extractIntFastP ctx.prim fuel (mkTrieOfEnv env) 0 d b with
          | error _ => simp only [hfb'] at hout; exact nomatch hout
          | ok optB =>
            simp only [hfb'] at hout
            cases optB with
            | none => exact nomatch (SilentM.ok.inj hout)
            | some sb =>
              dsimp only at hout
              split at hout
              · obtain rfl := Option.some.inj (SilentM.ok.inj hout); exact constsResolve_mkIntExpr hIs _
              · split at hout
                · obtain rfl := Option.some.inj (SilentM.ok.inj hout); exact constsResolve_mkIntExpr hIs _
                · split at hout
                  · obtain rfl := Option.some.inj (SilentM.ok.inj hout); exact constsResolve_mkIntExpr hIs _
                  · split at hout
                    · obtain rfl := Option.some.inj (SilentM.ok.inj hout); exact constsResolve_mkIntExpr hIs _
                    · obtain rfl := Option.some.inj (SilentM.ok.inj hout); exact constsResolve_mkIntExpr hIs _
    · (rw [if_neg hs] <;> try rw [if_neg hs])
      exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩
  (rw [if_neg hg1] <;> try rw [if_neg hg1])
  by_cases hg2 : (roleEqFO r .intPow || roleEqFO r .intBmod || roleEqFO r .intBdiv) = true
  · (rw [if_pos hg2] <;> try rw [if_pos hg2])
    have hpInt : ctx.prim.int = true := by
      simp only [roleEqFO_eq, Bool.or_eq_true, beq_iff_eq] at hg2
      rcases hg2 with (rfl | rfl) | rfl <;> exact hrole
    have hIntE : ctx.hasIntCtors = intCtorsSupportedIdx (mkTrieOfEnv env) 0 :=
      (hfa.hasIntCtors hpInt).trans (intCtorsSupportedIdx_eq hag).symm
    rw [hIntE]
    by_cases hs : intCtorsSupportedIdx (mkTrieOfEnv env) 0 = true
    · (rw [if_pos hs] <;> try rw [if_pos hs])
      rw [ih.extractInt d a ha, ih.extractNat d b hb]
      refine ⟨rfl, fun out hout => ?_⟩
      have hIs : intCtorsSupported env = true := (intCtorsSupportedIdx_eq hag).symm.trans hs
      cases hfa' : extractIntFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a with
      | error _ => simp only [hfa'] at hout; exact nomatch hout
      | ok optA =>
        simp only [hfa'] at hout
        cases optA with
        | none => exact nomatch (SilentM.ok.inj hout)
        | some sa =>
          cases hfb' : extractNatFastP ctx.prim fuel (mkTrieOfEnv env) 0 d b with
          | error _ => simp only [hfb'] at hout; exact nomatch hout
          | ok optN =>
            simp only [hfb'] at hout
            cases optN with
            | none => exact nomatch (SilentM.ok.inj hout)
            | some n =>
              dsimp only at hout
              split at hout
              · split at hout
                · obtain rfl := Option.some.inj (SilentM.ok.inj hout); exact constsResolve_mkIntExpr hIs _
                · exact nomatch (SilentM.ok.inj hout)
              · split at hout
                · obtain rfl := Option.some.inj (SilentM.ok.inj hout); exact constsResolve_mkIntExpr hIs _
                · obtain rfl := Option.some.inj (SilentM.ok.inj hout); exact constsResolve_mkIntExpr hIs _
    · (rw [if_neg hs] <;> try rw [if_neg hs])
      exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩
  (rw [if_neg hg2] <;> try rw [if_neg hg2])
  by_cases hg3 : roleEqFO r .bitVecToNat = true
  · (rw [if_pos hg3] <;> try rw [if_pos hg3])
    rw [hnatE]
    by_cases hs : natLitSupportedIdx (mkTrieOfEnv env) 0 = true
    · (rw [if_pos hs] <;> try rw [if_pos hs])
      rw [ih.extractNat d a ha]
      have hBvE : ∀ w, extractBvOfNatFinal fuel ctx d w b =
          extractBvOfNatFastP ctx.prim fuel (mkTrieOfEnv env) 0 d w b :=
        fun w => ih.extractBvOfNat d w b hb
      simp only [hBvE]
      refine ⟨rfl, fun out hout => ?_⟩
      cases hw : extractNatFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a with
      | error _ => simp only [hw] at hout; exact nomatch hout
      | ok optW =>
        simp only [hw] at hout
        cases optW with
        | none => exact nomatch (SilentM.ok.inj hout)
        | some w =>
          dsimp only at hout
          by_cases hcap : Nat.ble w primCapMax = true
          · rw [if_pos hcap] at hout
            cases hn : extractBvOfNatFastP ctx.prim fuel (mkTrieOfEnv env) 0 d w b with
            | error _ => simp only [hn] at hout; exact nomatch hout
            | ok optN =>
              simp only [hn] at hout
              cases optN with
              | none => exact nomatch (SilentM.ok.inj hout)
              | some n =>
                obtain rfl := Option.some.inj (SilentM.ok.inj hout)
                exact constsResolve_natLit_expr ((natLitSupportedIdx_eq hag).symm.trans hs) _
          · rw [if_neg hcap] at hout; exact nomatch (SilentM.ok.inj hout)
    · (rw [if_neg hs] <;> try rw [if_neg hs])
      exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩
  (rw [if_neg hg3] <;> try rw [if_neg hg3])
  by_cases hg4 : roleEqFO r .stringDecEq = true
  · (rw [if_pos hg4] <;> try rw [if_pos hg4])
    obtain rfl : r = .stringDecEq := by rw [roleEqFO_eq, beq_iff_eq] at hg4; exact hg4
    have hDecE : ctx.hasStrDecEq = strDecEqSupportedIdx (mkTrieOfEnv env) 0 :=
      (hfa.hasStrDecEq hrole).trans (strDecEqSupportedIdx_eq hag).symm
    rw [hDecE]
    by_cases hs : strDecEqSupportedIdx (mkTrieOfEnv env) 0 = true
    · (rw [if_pos hs] <;> try rw [if_pos hs])
      rw [(ih.whnf d a ha).1, (ih.whnf d b hb).1]
      refine ⟨rfl, fun out hout => ?_⟩
      cases hwa : whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a with
      | error _ => simp only [hwa] at hout; exact nomatch hout
      | ok wa =>
        simp only [hwa] at hout
        cases hs1 : exprAsStrLit? wa with
        | none => simp only [hs1] at hout; exact nomatch (SilentM.ok.inj hout)
        | some s₁ =>
          simp only [hs1] at hout
          cases hwb : whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d b with
          | error _ => simp only [hwb] at hout; exact nomatch hout
          | ok wb =>
            simp only [hwb] at hout
            cases hs2 : exprAsStrLit? wb with
            | none => simp only [hs2] at hout; exact nomatch (SilentM.ok.inj hout)
            | some s₂ =>
              simp only [hs2] at hout
              by_cases heq : primBytesEq s₁.toByteArray.data.toList s₂.toByteArray.data.toList = true
              · rw [if_pos heq] at hout
                obtain rfl := Option.some.inj (SilentM.ok.inj hout)
                exact constsResolve_mkStrDecEqReflExpr ((strDecEqSupportedIdx_eq hag).symm.trans hs) s₁
              · rw [if_neg heq] at hout; exact nomatch (SilentM.ok.inj hout)
    · (rw [if_neg hs] <;> try rw [if_neg hs])
      exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩
  (rw [if_neg hg4] <;> try rw [if_neg hg4])
  by_cases hg5 : roleEqFO r .stringAppend = true
  · (rw [if_pos hg5] <;> try rw [if_pos hg5])
    rw [hstrE]
    by_cases hs : strLitSupportedIdx (mkTrieOfEnv env) 0 = true
    · (rw [if_pos hs] <;> try rw [if_pos hs])
      rw [(ih.whnf d a ha).1, (ih.whnf d b hb).1]
      refine ⟨rfl, fun out hout => ?_⟩
      cases hwa : whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a with
      | error _ => simp only [hwa] at hout; exact nomatch hout
      | ok wa =>
        simp only [hwa] at hout
        cases hs1 : exprAsStrLit? wa with
        | none => simp only [hs1] at hout; exact nomatch (SilentM.ok.inj hout)
        | some s₁ =>
          simp only [hs1] at hout
          cases hwb : whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d b with
          | error _ => simp only [hwb] at hout; exact nomatch hout
          | ok wb =>
            simp only [hwb] at hout
            cases hs2 : exprAsStrLit? wb with
            | none => simp only [hs2] at hout; exact nomatch (SilentM.ok.inj hout)
            | some s₂ =>
              simp only [hs2] at hout
              obtain rfl := Option.some.inj (SilentM.ok.inj hout)
              exact constsResolve_strLit_expr ((strLitSupportedIdx_eq hag).symm.trans hs) _
    · (rw [if_neg hs] <;> try rw [if_neg hs])
      exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩
  (rw [if_neg hg5] <;> try rw [if_neg hg5])
  exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩

private theorem step_sim_reducePrimTri3 {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) {fuel : Nat} (ih : CoreFinalSim env ctx fuel) :
    ∀ d r a b c, isPrimArity3Role ctx.prim r = true →
      a.constsResolve env = true → b.constsResolve env = true → c.constsResolve env = true →
      reducePrimTri3Final (fuel + 1) ctx d r a b c =
        reducePrimTri3FastP ctx.prim (fuel + 1) (mkTrieOfEnv env) 0 d r a b c ∧
      ∀ out, reducePrimTri3Final (fuel + 1) ctx d r a b c = .ok (some out) →
        out.constsResolve env = true := by
  intro d r a b c hrole ha hb hc
  have hag := mkTrieOfEnv_agree env
  have hnatE : ctx.hasNat = natLitSupportedIdx (mkTrieOfEnv env) 0 :=
    hfa.hasNat.trans (natLitSupportedIdx_eq hag).symm
  unfold reducePrimTri3Final reducePrimTri3FastP
  by_cases hg : roleEqFO r .bitVecUlt = true
  · (rw [if_pos hg] <;> try rw [if_pos hg])
    obtain rfl : r = .bitVecUlt := by rw [roleEqFO_eq, beq_iff_eq] at hg; exact hg
    have hBoolE : ctx.hasBoolCtors = boolCtorsSupportedIdx (mkTrieOfEnv env) 0 :=
      (hfa.hasBoolCtors hrole).trans (boolCtorsSupportedIdx_eq hag).symm
    rw [hnatE, hBoolE]
    by_cases hs : (natLitSupportedIdx (mkTrieOfEnv env) 0 &&
        boolCtorsSupportedIdx (mkTrieOfEnv env) 0) = true
    · (rw [if_pos hs] <;> try rw [if_pos hs])
      have hBoolSup : boolCtorsSupported env = true := by
        rw [← boolCtorsSupportedIdx_eq hag]; exact (Bool.and_eq_true _ _ |>.mp hs).2
      rw [ih.extractNat d a ha]
      have hBvB : ∀ w, extractBvOfNatFinal fuel ctx d w b =
          extractBvOfNatFastP ctx.prim fuel (mkTrieOfEnv env) 0 d w b :=
        fun w => ih.extractBvOfNat d w b hb
      have hBvC : ∀ w, extractBvOfNatFinal fuel ctx d w c =
          extractBvOfNatFastP ctx.prim fuel (mkTrieOfEnv env) 0 d w c :=
        fun w => ih.extractBvOfNat d w c hc
      simp only [hBvB, hBvC]
      refine ⟨rfl, fun out hout => ?_⟩
      cases hw : extractNatFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a with
      | error _ => simp only [hw] at hout; exact nomatch hout
      | ok optW =>
        simp only [hw] at hout
        cases optW with
        | none => exact nomatch (SilentM.ok.inj hout)
        | some w =>
          dsimp only at hout
          by_cases hcap : Nat.ble w primCapMax = true
          · rw [if_pos hcap] at hout
            cases hl : extractBvOfNatFastP ctx.prim fuel (mkTrieOfEnv env) 0 d w b with
            | error _ => simp only [hl] at hout; exact nomatch hout
            | ok optL =>
              simp only [hl] at hout
              cases optL with
              | none => exact nomatch (SilentM.ok.inj hout)
              | some l =>
                cases hr : extractBvOfNatFastP ctx.prim fuel (mkTrieOfEnv env) 0 d w c with
                | error _ => simp only [hr] at hout; exact nomatch hout
                | ok optR =>
                  simp only [hr] at hout
                  cases optR with
                  | none => exact nomatch (SilentM.ok.inj hout)
                  | some rVal =>
                    obtain rfl := Option.some.inj (SilentM.ok.inj hout)
                    exact constsResolve_boolCtor hBoolSup _
          · rw [if_neg hcap] at hout; exact nomatch (SilentM.ok.inj hout)
    · (rw [if_neg hs] <;> try rw [if_neg hs])
      exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩
  (rw [if_neg hg] <;> try rw [if_neg hg])
  exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩

private theorem step_sim_reducePrim {env : Env md} {ctx : FinalEnv md} {fuel : Nat}
    (ih : CoreFinalSim env ctx fuel) :
    ∀ d e, e.constsResolve env = true →
      reducePrimFinal (fuel + 1) ctx d e =
        reducePrimFastP ctx.prim (fuel + 1) (mkTrieOfEnv env) 0 d e ∧
      ∀ out, reducePrimFinal (fuel + 1) ctx d e = .ok (some out) →
        out.constsResolve env = true := by
  intro d e he
  have hag := mkTrieOfEnv_agree env
  unfold reducePrimFinal reducePrimFastP
  cases hcl : classifyPrimRedFO ctx.prim e with
  | none => exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩
  | un1 r a =>
    try dsimp only
    obtain ⟨heq, hrole⟩ := classifyPrimRedFO_un1 hcl
    rw [heq] at he
    simp only [Expr.constsResolve, Bool.and_eq_true] at he
    have hidx : (indexedFind? (mkTrieOfEnv env) 0 (.role r)).isSome = true := by
      rw [hag (.role r)]; exact he.1
    rw [if_pos hidx]
    exact ih.reducePrimUn1 d r a hrole he.2
  | bin2 r a b =>
    try dsimp only
    obtain ⟨heq, hrole⟩ := classifyPrimRedFO_bin2 hcl
    rw [heq] at he
    simp only [Expr.constsResolve, Bool.and_eq_true] at he
    have hidx : (indexedFind? (mkTrieOfEnv env) 0 (.role r)).isSome = true := by
      rw [hag (.role r)]; exact he.1.1
    rw [if_pos hidx]
    exact ih.reducePrimBin2 d r a b hrole he.1.2 he.2
  | tri3 r a b c =>
    try dsimp only
    obtain ⟨heq, hrole⟩ := classifyPrimRedFO_tri3 hcl
    rw [heq] at he
    simp only [Expr.constsResolve, Bool.and_eq_true] at he
    have hidx : (indexedFind? (mkTrieOfEnv env) 0 (.role r)).isSome = true := by
      rw [hag (.role r)]; exact he.1.1.1
    rw [if_pos hidx]
    exact ih.reducePrimTri3 d r a b c hrole he.1.1.2 he.1.2 he.2

private theorem step_sim_iotaRec {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env) (hrc : RecCtorsResolved env) {fuel : Nat}
    (ih : CoreFinalSim env ctx fuel) :
    ∀ d e, e.constsResolve env = true →
      iotaRecFinal (fuel + 1) ctx d e = iotaRecFastP ctx.prim (fuel + 1) (mkTrieOfEnv env) 0 d e ∧
      ∀ r, iotaRecFinal (fuel + 1) ctx d e = .ok (some r) → r.constsResolve env = true := by
  intro d e he
  have hag := mkTrieOfEnv_agree env
  have hstrE : ctx.hasStr = strLitSupportedIdx (mkTrieOfEnv env) 0 :=
    hfa.hasStr.trans (strLitSupportedIdx_eq hag).symm
  unfold iotaRecFinal iotaRecFastP
  rw [iotaRecHeadFinal_eq hfa he]
  cases hhd : iotaRecHeadIdx (mkTrieOfEnv env) 0 e with
  | none => exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩
  | some h =>
    try dsimp only
    have hsp := collectAppSpineAcc_eq e []
    have hargsRes : ∀ a ∈ h.args, a.constsResolve env = true := by
      unfold iotaRecHeadIdx at hhd; dsimp only at hhd
      cases hfne : exprAsConst? (collectAppSpineAcc e []).fn with
      | none => simp only [hfne] at hhd; exact nomatch hhd
      | some hd =>
        try dsimp only
        simp only [hfne] at hhd
        cases hfi : indexedFind? (mkTrieOfEnv env) 0 hd.name with
        | none => simp only [hfi] at hhd; exact nomatch hhd
        | some ci =>
          try dsimp only
          simp only [hfi] at hhd
          cases hcr : ciAsRecInfo? ci with
          | none => simp only [hcr] at hhd; exact nomatch hhd
          | some rp =>
            try dsimp only
            simp only [hcr] at hhd
            try dsimp only at hhd
            split at hhd
            · obtain rfl := Option.some.inj hhd
              have := constsResolve_getAppArgs he
              rwa [← List.append_nil e.getAppArgs, ← hsp.2] at this
            · exact nomatch hhd
    have hrecFind : env.find? h.recName = some (.recInfo h.cv h.majorIdx h.ruleParams h.rules) := by
      unfold iotaRecHeadIdx at hhd; dsimp only at hhd
      cases hfne : exprAsConst? (collectAppSpineAcc e []).fn with
      | none => simp only [hfne] at hhd; exact nomatch hhd
      | some hd =>
        try dsimp only
        simp only [hfne] at hhd
        cases hfi : indexedFind? (mkTrieOfEnv env) 0 hd.name with
        | none => simp only [hfi] at hhd; exact nomatch hhd
        | some ci =>
          try dsimp only
          simp only [hfi] at hhd
          cases ci with
          | recInfo cv mI rP rules =>
            dsimp only [ciAsRecInfo?] at hhd
            split at hhd
            · obtain rfl := Option.some.inj hhd
              rw [hag] at hfi; exact hfi
            · exact nomatch hhd
          | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _
          | projInfo _ => exact nomatch hhd
    have hrawRes : (h.args.getD h.majorIdx (.bvar 0)).constsResolve env = true :=
      getD_constsResolve h.majorIdx hargsRes
    let postF (major : Expr md) : SilentM md (Option (Expr md)) :=
      match iotaMajorRuleFinal ctx h.rules major with
      | none => .ok none
      | some mr =>
        if recRuleFireIsInertFO mr.rule.fire then .error ()
        else
          let comps := recFireComparandsFO mr.rule h.cv.levelParams h.us
            mr.cvj.levelParams h.args h.ruleParams
          match liftOptSilent (md := md) (Level.isEquivListPure fuel mr.usj comps.1) with
          | .error _ => .error ()
          | .ok oklev =>
            match oklev with
            | false => .ok none
            | true =>
              let paramOk : SilentM md Bool :=
                if mr.rule.compareParams then
                  defEqListFinal fuel ctx d
                    (mr.margs.take mr.rule.ctorParams) comps.2
                else .ok true
              match paramOk with
              | .error _ => .error ()
              | .ok okp =>
                match okp with
                | false => .ok none
                | true =>
                  match iotaCertsSpineFinal fuel ctx d true
                      (exprInstLevelParamsFO h.cv.levelParams h.us h.cv.type) []
                      (h.args.take h.majorIdx ++ [major]) with
                  | .error _ => .error ()
                  | .ok ok1 =>
                    match ok1 with
                    | false => .ok none
                    | true =>
                      match iotaCertsSpineFinal fuel ctx d true
                          (exprInstLevelParamsFO mr.cvj.levelParams mr.usj mr.cvj.type) []
                          mr.margs with
                      | .error _ => .error ()
                      | .ok ok2 =>
                        match ok2 with
                        | false => .ok none
                        | true =>
                          let idxOk : SilentM md Bool :=
                            if Nat.beq h.majorIdx h.ruleParams then .ok true
                            else
                              match piResidualFO
                                  (exprInstLevelParamsFO mr.cvj.levelParams mr.usj mr.cvj.type)
                                  mr.margs with
                              | some residual =>
                                defEqListFinal fuel ctx d
                                  (residual.getAppArgsFast.drop mr.rule.ctorParams)
                                  ((h.args.take h.majorIdx).drop h.ruleParams)
                              | none => .ok false
                          match idxOk with
                          | .error _ => .error ()
                          | .ok oki =>
                            match oki with
                            | false => .ok none
                            | true =>
                              .ok (some (Expr.mkAppN
                                (exprInstLevelParamsFO h.cv.levelParams h.us mr.rule.rhs)
                                (h.args.take h.ruleParams ++ mr.margs.drop mr.rule.ctorParams)))
    let postS (major : Expr md) : SilentM md (Option (Expr md)) :=
      match iotaMajorRuleIdx (mkTrieOfEnv env) 0 h.rules major with
      | none => .ok none
      | some mr =>
        if recRuleFireIsInertFO mr.rule.fire then .error ()
        else
          let comps := recFireComparandsFO mr.rule h.cv.levelParams h.us
            mr.cvj.levelParams h.args h.ruleParams
          match liftOptSilent (md := md) (Level.isEquivListPure fuel mr.usj comps.1) with
          | .error _ => .error ()
          | .ok oklev =>
            match oklev with
            | false => .ok none
            | true =>
              let paramOk : SilentM md Bool :=
                if mr.rule.compareParams then
                  defEqListFastP ctx.prim fuel (mkTrieOfEnv env) 0 d
                    (mr.margs.take mr.rule.ctorParams) comps.2
                else .ok true
              match paramOk with
              | .error _ => .error ()
              | .ok okp =>
                match okp with
                | false => .ok none
                | true =>
                  match iotaCertsSpineFastP ctx.prim fuel (mkTrieOfEnv env) 0 d true
                      (exprInstLevelParamsFO h.cv.levelParams h.us h.cv.type) []
                      (h.args.take h.majorIdx ++ [major]) with
                  | .error _ => .error ()
                  | .ok ok1 =>
                    match ok1 with
                    | false => .ok none
                    | true =>
                      match iotaCertsSpineFastP ctx.prim fuel (mkTrieOfEnv env) 0 d true
                          (exprInstLevelParamsFO mr.cvj.levelParams mr.usj mr.cvj.type) []
                          mr.margs with
                      | .error _ => .error ()
                      | .ok ok2 =>
                        match ok2 with
                        | false => .ok none
                        | true =>
                          let idxOk : SilentM md Bool :=
                            if Nat.beq h.majorIdx h.ruleParams then .ok true
                            else
                              match piResidualFO
                                  (exprInstLevelParamsFO mr.cvj.levelParams mr.usj mr.cvj.type)
                                  mr.margs with
                              | some residual =>
                                defEqListFastP ctx.prim fuel (mkTrieOfEnv env) 0 d
                                  (residual.getAppArgsFast.drop mr.rule.ctorParams)
                                  ((h.args.take h.majorIdx).drop h.ruleParams)
                              | none => .ok false
                          match idxOk with
                          | .error _ => .error ()
                          | .ok oki =>
                            match oki with
                            | false => .ok none
                            | true =>
                              .ok (some (Expr.mkAppN
                                (exprInstLevelParamsFO h.cv.levelParams h.us mr.rule.rhs)
                                (h.args.take h.ruleParams ++ mr.margs.drop mr.rule.ctorParams)))
    have hmajorCont : ∀ (major : Expr md), major.constsResolve env = true →
        postF major = postS major ∧
        ∀ r, postF major = .ok (some r) → r.constsResolve env = true := by
      intro major hmRes
      dsimp only [postF, postS]
      rw [iotaMajorRuleFinal_eq hfa h.rules hmRes]
      cases himr : iotaMajorRuleIdx (mkTrieOfEnv env) 0 h.rules major with
      | none => exact ⟨rfl, fun _ h' => nomatch (SilentM.ok.inj h')⟩
      | some mr =>
        try dsimp only
        have hmrl : ∃ nP nF, mr.rule ∈ h.rules ∧
            env.find? mr.ctorName = some (.ctorInfo mr.cvj nP nF) ∧
            ∀ a ∈ mr.margs, a.constsResolve env = true := by
          unfold iotaMajorRuleIdx at himr; dsimp only at himr
          cases hfne : exprAsConst? (collectAppSpineAcc major []).fn with
          | none => simp only [hfne] at himr; exact nomatch himr
          | some hd =>
            try dsimp only
            simp only [hfne] at himr
            cases hfi : indexedFind? (mkTrieOfEnv env) 0 hd.name with
            | none => simp only [hfi] at himr; exact nomatch himr
            | some cicj =>
              try dsimp only
              simp only [hfi] at himr
              cases cicj with
              | ctorInfo cvj nP nF =>
                dsimp only [ciAsCtorInfo?] at himr
                cases hfr : findRecRuleByCtor hd.name h.rules with
                | none => simp only [hfr] at himr; exact nomatch himr
                | some rl =>
                  try dsimp only
                  simp only [hfr] at himr
                  try dsimp only at himr
                  split at himr
                  · obtain rfl := Option.some.inj himr
                    have hmemR : rl ∈ h.rules := by
                      have : ∀ ls, findRecRuleByCtor hd.name ls = some rl → rl ∈ ls := by
                        intro ls; induction ls with
                        | nil => intro hx; exact nomatch hx
                        | cons x xs ihx =>
                          try dsimp only
                          intro hx; unfold findRecRuleByCtor at hx
                          split at hx
                          · obtain rfl := Option.some.inj hx; exact List.mem_cons_self
                          · exact List.mem_cons_of_mem x (ihx hx)
                      exact this h.rules hfr
                    rw [hag] at hfi
                    have hspM := collectAppSpineAcc_eq major []
                    have hmA := constsResolve_getAppArgs hmRes
                    rw [← List.append_nil major.getAppArgs, ← hspM.2] at hmA
                    exact ⟨nP, nF, hmemR, hfi, hmA⟩
                  · exact nomatch himr
              | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | recInfo _ _ _ _
              | projInfo _ => exact nomatch himr
        obtain ⟨_, _, hrlMem, hcvjFind, hmargsRes⟩ := hmrl
        try dsimp only
        by_cases hiner : recRuleFireIsInertFO mr.rule.fire = true
        · (rw [if_pos hiner] <;> try rw [if_pos hiner])
          exact ⟨rfl, fun _ h' => nomatch h'⟩
        · (rw [if_neg hiner] <;> try rw [if_neg hiner])
          cases hlvl : liftOptSilent (md := md)
              (Level.isEquivListPure fuel mr.usj
                (recFireComparandsFO mr.rule h.cv.levelParams h.us mr.cvj.levelParams
                  h.args h.ruleParams).1) with
          | error _ => exact ⟨rfl, fun _ h' => nomatch h'⟩
          | ok lvlOk =>
            try dsimp only
            cases lvlOk with
            | false => exact ⟨rfl, fun _ h' => nomatch (SilentM.ok.inj h')⟩
            | true =>
              try dsimp only
              have hcompRes := recFireComparandsFO_constsResolve hwf hrecFind hrlMem h.us mr.cvj.levelParams hargsRes
              have hparamEq : (if mr.rule.compareParams then
                  defEqListFinal fuel ctx d (mr.margs.take mr.rule.ctorParams)
                    (recFireComparandsFO mr.rule h.cv.levelParams h.us mr.cvj.levelParams
                      h.args h.ruleParams).2
                else .ok true) =
                (if mr.rule.compareParams then
                  defEqListFastP ctx.prim fuel (mkTrieOfEnv env) 0 d (mr.margs.take mr.rule.ctorParams)
                    (recFireComparandsFO mr.rule h.cv.levelParams h.us mr.cvj.levelParams
                      h.args h.ruleParams).2
                else .ok true) := by
                cases mr.rule.compareParams with
                | false => rfl
                | true =>
                  try dsimp only
                  exact ih.defEqList d _ _ (take_constsResolve _ hmargsRes) hcompRes
              try dsimp only
              rw [hparamEq]
              cases (if mr.rule.compareParams then
                  defEqListFastP ctx.prim fuel (mkTrieOfEnv env) 0 d (mr.margs.take mr.rule.ctorParams)
                    (recFireComparandsFO mr.rule h.cv.levelParams h.us mr.cvj.levelParams
                      h.args h.ruleParams).2
                else .ok true) with
              | error _ => exact ⟨rfl, fun _ h' => nomatch h'⟩
              | ok okp =>
                try dsimp only
                cases okp with
                | false => exact ⟨rfl, fun _ h' => nomatch (SilentM.ok.inj h')⟩
                | true =>
                  try dsimp only
                  have htyRecRes : (exprInstLevelParamsFO h.cv.levelParams h.us h.cv.type).constsResolve env = true := by
                    rw [exprInstLevelParamsFO_eq]
                    exact constsResolve_const_type hwf hrecFind h.us
                  have hmajArgsRes : ∀ a ∈ h.args.take h.majorIdx ++ [major], a.constsResolve env = true := by
                    intro a ha
                    rcases List.mem_append.mp ha with h1 | h2
                    · exact take_constsResolve _ hargsRes a h1
                    · rw [List.mem_singleton.mp h2]; exact hmRes
                  rw [ih.iotaCertsSpine d true _ [] _ htyRecRes rfl (fun _ hx => nomatch hx) hmajArgsRes]
                  cases iotaCertsSpineFastP ctx.prim fuel (mkTrieOfEnv env) 0 d true _ [] _ with
                  | error _ => exact ⟨rfl, fun _ h' => nomatch h'⟩
                  | ok ok1 =>
                    try dsimp only
                    cases ok1 with
                    | false => exact ⟨rfl, fun _ h' => nomatch (SilentM.ok.inj h')⟩
                    | true =>
                      try dsimp only
                      have htyCRes : (exprInstLevelParamsFO mr.cvj.levelParams mr.usj mr.cvj.type).constsResolve env = true := by
                        rw [exprInstLevelParamsFO_eq]
                        exact constsResolve_const_type hwf hcvjFind mr.usj
                      rw [ih.iotaCertsSpine d true _ [] _ htyCRes rfl (fun _ hx => nomatch hx) hmargsRes]
                      cases iotaCertsSpineFastP ctx.prim fuel (mkTrieOfEnv env) 0 d true _ [] _ with
                      | error _ => exact ⟨rfl, fun _ h' => nomatch h'⟩
                      | ok ok2 =>
                        try dsimp only
                        cases ok2 with
                        | false => exact ⟨rfl, fun _ h' => nomatch (SilentM.ok.inj h')⟩
                        | true =>
                          try dsimp only
                          have hrhsOut : (Expr.mkAppN
                              (exprInstLevelParamsFO h.cv.levelParams h.us mr.rule.rhs)
                              (h.args.take h.ruleParams ++ mr.margs.drop mr.rule.ctorParams)).constsResolve env = true := by
                            have hrhsRes : (exprInstLevelParamsFO h.cv.levelParams h.us mr.rule.rhs).constsResolve env = true := by
                              rw [exprInstLevelParamsFO_eq]
                              exact (Expr.constsResolve_instantiateLevelParams _ _).trans
                                ((hwf _ (List.mem_of_find?_eq_some hrecFind)).2.2.2.2.2.1
                                  h.cv h.majorIdx h.ruleParams h.rules rfl mr.rule hrlMem).2.2.1
                            refine constsResolve_mkAppN _ _ hrhsRes ?_
                            intro a ha
                            rcases List.mem_append.mp ha with h1 | h2
                            · exact take_constsResolve _ hargsRes a h1
                            · exact drop_constsResolve _ hmargsRes a h2
                          by_cases hmeq : Nat.beq h.majorIdx h.ruleParams = true
                          · (rw [if_pos hmeq] <;> try rw [if_pos hmeq])
                            exact ⟨rfl, fun r hr => by obtain rfl := Option.some.inj (SilentM.ok.inj hr); exact hrhsOut⟩
                          · (rw [if_neg hmeq] <;> try rw [if_neg hmeq])
                            cases hpr : piResidualFO
                                (exprInstLevelParamsFO mr.cvj.levelParams mr.usj mr.cvj.type)
                                mr.margs with
                            | none => exact ⟨rfl, fun _ hr => nomatch (SilentM.ok.inj hr)⟩
                            | some residual =>
                              try dsimp only
                              rw [piResidualFO_eq] at hpr
                              have hresR := constsResolve_piResidual _ _ _ htyCRes hmargsRes hpr
                              have hdropR : ∀ x ∈ residual.getAppArgsFast.drop mr.rule.ctorParams, x.constsResolve env = true := by
                                rw [Expr.getAppArgsFast_eq]
                                exact drop_constsResolve _ (constsResolve_getAppArgs hresR)
                              rw [ih.defEqList d _ _ hdropR (drop_constsResolve _ (take_constsResolve _ hargsRes))]
                              cases defEqListFastP ctx.prim fuel (mkTrieOfEnv env) 0 d _ _ with
                              | error _ => exact ⟨rfl, fun _ hr => nomatch hr⟩
                              | ok oki =>
                                try dsimp only
                                cases oki with
                                | false => exact ⟨rfl, fun _ hr => nomatch (SilentM.ok.inj hr)⟩
                                | true => exact ⟨rfl, fun r hr => by obtain rfl := Option.some.inj (SilentM.ok.inj hr); exact hrhsOut⟩
    try dsimp only
    by_cases hk : recRuleKFO h.rules = true
    · (rw [if_pos hk] <;> try rw [if_pos hk])
      obtain ⟨hmtcEq, hmtcRes⟩ := ih.majorToCtor d h.rules _ (hrc.of_find hrecFind) hrawRes
      rw [hmtcEq]
      cases hmtc : majorToCtorFastP ctx.prim fuel (mkTrieOfEnv env) 0 d h.rules _ with
      | error _ => (try dsimp only); exact ⟨rfl, fun _ h' => nomatch h'⟩
      | ok majorK =>
        try dsimp only
        have hmKRes := hmtcRes majorK (hmtcEq.trans hmtc)
        obtain ⟨hwEq, hwRes⟩ := ih.whnf d majorK hmKRes
        rw [hwEq]
        cases hw : whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d majorK with
        | error _ => (try dsimp only); exact ⟨rfl, fun _ h' => nomatch h'⟩
        | ok major0 =>
          try dsimp only
          have hm0Res := hwRes major0 (hwEq.trans hw)
          cases hcl : classifyLitFO major0 with
          | keep => exact hmajorCont major0 hm0Res
          | natCtor n =>
            try dsimp only
            have hln : litToCtorIfNatFinal ctx (.lit (.natVal n)) =
                litToCtorIfNatIdx (mkTrieOfEnv env) 0 (.lit (.natVal n)) :=
              (litToCtorIfNatFinal_eq hfa _).trans (litToCtorIfNatIdx_eq hag _).symm
            rw [hln]
            have hmLit : (Expr.lit (.natVal n) : Expr md).constsResolve env = true := by
              cases major0 with
              | lit l => cases l with | natVal k => obtain rfl := LitAction.natCtor.inj hcl; exact hm0Res | strVal _ => exact nomatch hcl
              | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | proj _ _ _ => exact nomatch hcl
            have hm1Res : (litToCtorIfNatIdx (mkTrieOfEnv env) 0 (.lit (.natVal n))).constsResolve env = true := by
              rw [litToCtorIfNatIdx_eq hag]; exact constsResolve_litToCtorIfNat hmLit
            exact hmajorCont _ hm1Res
          | strExpand s =>
            try dsimp only
            rw [hstrE]
            by_cases hs : strLitSupportedIdx (mkTrieOfEnv env) 0 = true
            · (rw [if_pos hs] <;> try rw [if_pos hs])
              have hsc : (strLitToConstructorFO (md := md) s).constsResolve env = true := by
                rw [strLitToConstructorFO_eq]
                exact constsResolve_strLitToConstructor ((strLitSupportedIdx_eq hag).symm.trans hs) s
              obtain ⟨hwsEq, hwsRes⟩ := ih.whnf d _ hsc
              rw [hwsEq]
              cases hws : whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d (strLitToConstructorFO s) with
              | error _ => (try dsimp only); exact ⟨rfl, fun _ h' => nomatch h'⟩
              | ok major1 => (try dsimp only); exact hmajorCont major1 (hwsRes major1 (hwsEq.trans hws))
            · (rw [if_neg hs] <;> try rw [if_neg hs])
              exact hmajorCont major0 hm0Res
    · (rw [if_neg hk] <;> try rw [if_neg hk])
      obtain ⟨hwEq, hwRes⟩ := ih.whnf d _ hrawRes
      rw [hwEq]
      cases hw : whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d _ with
      | error _ => (try dsimp only); exact ⟨rfl, fun _ h' => nomatch h'⟩
      | ok major0 =>
        try dsimp only
        have hm0Res := hwRes major0 (hwEq.trans hw)
        have hstepMtc : ∀ (m1 : Expr md), m1.constsResolve env = true →
            (match majorToCtorFinal fuel ctx d h.rules m1 with
              | .error _ => SilentM.error ()
              | .ok major => postF major) =
            (match majorToCtorFastP ctx.prim fuel (mkTrieOfEnv env) 0 d h.rules m1 with
              | .error _ => SilentM.error ()
              | .ok major => postS major) ∧
            ∀ r, (match majorToCtorFinal fuel ctx d h.rules m1 with
              | .error _ => SilentM.error ()
              | .ok major => postF major) = SilentM.ok (some r) →
              r.constsResolve env = true := by
          intro m1 hm1
          obtain ⟨hmtcEq, hmtcRes⟩ := ih.majorToCtor d h.rules m1 (hrc.of_find hrecFind) hm1
          rw [hmtcEq]
          cases hmtc : majorToCtorFastP ctx.prim fuel (mkTrieOfEnv env) 0 d h.rules m1 with
          | error _ => (try dsimp only); exact ⟨rfl, fun _ h' => nomatch h'⟩
          | ok major => (try dsimp only); exact hmajorCont major (hmtcRes major (hmtcEq.trans hmtc))
        cases hcl : classifyLitFO major0 with
        | keep => exact hstepMtc major0 hm0Res
        | natCtor n =>
          try dsimp only
          have hln : litToCtorIfNatFinal ctx (.lit (.natVal n)) =
              litToCtorIfNatIdx (mkTrieOfEnv env) 0 (.lit (.natVal n)) :=
            (litToCtorIfNatFinal_eq hfa _).trans (litToCtorIfNatIdx_eq hag _).symm
          rw [hln]
          have hmLit : (Expr.lit (.natVal n) : Expr md).constsResolve env = true := by
            cases major0 with
            | lit l => cases l with | natVal k => obtain rfl := LitAction.natCtor.inj hcl; exact hm0Res | strVal _ => exact nomatch hcl
            | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | proj _ _ _ => exact nomatch hcl
          have hm1Res : (litToCtorIfNatIdx (mkTrieOfEnv env) 0 (.lit (.natVal n))).constsResolve env = true := by
            rw [litToCtorIfNatIdx_eq hag]; exact constsResolve_litToCtorIfNat hmLit
          exact hstepMtc _ hm1Res
        | strExpand s =>
          try dsimp only
          rw [hstrE]
          by_cases hs : strLitSupportedIdx (mkTrieOfEnv env) 0 = true
          · (rw [if_pos hs] <;> try rw [if_pos hs])
            have hsc : (strLitToConstructorFO (md := md) s).constsResolve env = true := by
              rw [strLitToConstructorFO_eq]
              exact constsResolve_strLitToConstructor ((strLitSupportedIdx_eq hag).symm.trans hs) s
            obtain ⟨hwsEq, hwsRes⟩ := ih.whnf d _ hsc
            rw [hwsEq]
            cases hws : whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d (strLitToConstructorFO s) with
            | error _ => (try dsimp only); exact ⟨rfl, fun _ h' => nomatch h'⟩
            | ok major1 => (try dsimp only); exact hstepMtc major1 (hwsRes major1 (hwsEq.trans hws))
          · (rw [if_neg hs] <;> try rw [if_neg hs])
            exact hstepMtc major0 hm0Res

private theorem step_sim_majorToCtor {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env) {fuel : Nat}
    (ih : CoreFinalSim env ctx fuel) :
    ∀ d rules major,
      (∀ rl ∈ rules, (env.find? rl.ctor).isSome = true) →
      major.constsResolve env = true →
      majorToCtorFinal (fuel + 1) ctx d rules major =
        majorToCtorFastP ctx.prim (fuel + 1) (mkTrieOfEnv env) 0 d rules major ∧
      ∀ out, majorToCtorFinal (fuel + 1) ctx d rules major = .ok out →
        out.constsResolve env = true := by
  intro d rules major hrc hm
  have hag := mkTrieOfEnv_agree env
  unfold majorToCtorFinal majorToCtorFastP
  rw [rescuePlanFinal_eq hfa hwf hrc hm]
  cases hrp : rescuePlanIdx (mkTrieOfEnv env) 0 rules major with
  | none => exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hm⟩
  | k rl cvj cnP T =>
    try dsimp only
    have hmeta : (env.find? rl.ctor).isSome = true ∧ cvj.type.constsResolve env = true := by
      unfold rescuePlanIdx at hrp
      split at hrp
      · exact nomatch hrp
      · cases rules with
        | nil => exact nomatch hrp
        | cons rl' rest =>
          try dsimp only
          cases rest with
          | cons _ _ => exact nomatch hrp
          | nil =>
            have hrl0 := hrc rl' List.mem_cons_self
            cases hfc : indexedFind? (mkTrieOfEnv env) 0 rl'.ctor with
            | none => simp only [hfc] at hrp; exact nomatch hrp
            | some cic =>
              try dsimp only
              simp only [hfc] at hrp
              cases cic with
              | ctorInfo cvC nP nF =>
                dsimp only [ciAsCtorInfo?] at hrp
                cases hhd : exprAsConst? (cvC.type.piResult).getAppFn with
                | none => simp only [hhd] at hrp; exact nomatch hrp
                | some hd =>
                  try dsimp only
                  simp only [hhd] at hrp
                  cases hft : indexedFind? (mkTrieOfEnv env) 0 hd.name with
                  | none => simp only [hft] at hrp; exact nomatch hrp
                  | some ciT =>
                    try dsimp only
                    simp only [hft] at hrp
                    cases hip : ciAsIndInfo? ciT with
                    | none => rw [hip] at hrp; exact nomatch hrp
                    | some ip =>
                      try dsimp only
                      simp only [hip] at hrp
                      split at hrp
                      · obtain ⟨rfl, rfl, _, _⟩ := RescuePlan.k.inj hrp
                        rw [hag] at hfc
                        exact ⟨hrl0, (hwf _ (List.mem_of_find?_eq_some hfc)).2.2.1⟩
                      · split at hrp
                        · exact nomatch hrp
                        · split at hrp <;> exact nomatch hrp
              | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | recInfo _ _ _ _
              | projInfo _ => exact nomatch hrp
    obtain ⟨hctorIn, hcvjRes⟩ := hmeta
    obtain ⟨hiEq, hiRes⟩ := ih.inferIO d major hm
    rw [hiEq]
    cases hi : inferIOFastP ctx.prim fuel (mkTrieOfEnv env) 0 d major with
    | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
    | ok tm =>
      try dsimp only
      obtain ⟨hwEq, hwRes⟩ := ih.whnf d tm (hiRes tm (hiEq.trans hi))
      rw [hwEq]
      cases hw : whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d tm with
      | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
      | ok tmaj =>
        try dsimp only
        have htmajRes := hwRes tmaj (hwEq.trans hw)
        have hsp := collectAppSpineAcc_eq tmaj []
        have hwtArgs : ∀ a ∈ (collectAppSpineAcc tmaj []).args, a.constsResolve env = true := by
          rw [hsp.2, List.append_nil]; exact constsResolve_getAppArgs htmajRes
        try dsimp only
        cases hhd : exprAsConst? (collectAppSpineAcc tmaj []).fn with
        | none => exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hm⟩
        | some hd =>
          try dsimp only
          by_cases hcond : (keyEqFO hd.name T && Nat.beq cvj.levelParams.length hd.levels.length &&
              Nat.ble cnP (collectAppSpineAcc tmaj []).args.length) = true
          · (rw [if_pos hcond] <;> try rw [if_pos hcond])
            have hfabArgs : ∀ a ∈ (collectAppSpineAcc tmaj []).args.take cnP, a.constsResolve env = true :=
              take_constsResolve cnP hwtArgs
            have hfabRes : (Expr.mkAppN (.const rl.ctor hd.levels)
                ((collectAppSpineAcc tmaj []).args.take cnP)).constsResolve env = true :=
              constsResolve_mkAppN _ _ hctorIn hfabArgs
            by_cases hsc : (exprListWscopedFO d ((collectAppSpineAcc tmaj []).args.take cnP) &&
                looseBVarsBoundedFO 0 (Expr.mkAppN (.const rl.ctor hd.levels)
                  ((collectAppSpineAcc tmaj []).args.take cnP)) &&
                exprListFvarLeavesSubFO major ((collectAppSpineAcc tmaj []).args.take cnP)) = true
            · (rw [if_pos hsc] <;> try rw [if_pos hsc])
              have hctRes : (exprInstLevelParamsFO cvj.levelParams hd.levels cvj.type).constsResolve env = true := by
                rw [exprInstLevelParamsFO_eq]
                exact (Expr.constsResolve_instantiateLevelParams _ _).trans hcvjRes
              rw [ih.iotaCertsSpine d false _ [] _ hctRes rfl (fun _ hx => nomatch hx) hfabArgs]
              cases iotaCertsSpineFastP ctx.prim fuel (mkTrieOfEnv env) 0 d false _ [] _ with
              | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
              | ok okic =>
                try dsimp only
                cases okic with
                | false => exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hm⟩
                | true =>
                  try dsimp only
                  obtain ⟨hifEq, hifRes⟩ := ih.inferIO d _ hfabRes
                  rw [hifEq]
                  cases hif : inferIOFastP ctx.prim fuel (mkTrieOfEnv env) 0 d _ with
                  | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                  | ok tf =>
                    try dsimp only
                    rw [ih.defeq d true tmaj tf htmajRes (hifRes tf (hifEq.trans hif))]
                    cases defeqFastP ctx.prim fuel (mkTrieOfEnv env) 0 d true tmaj tf with
                    | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                    | ok okde =>
                      try dsimp only
                      cases okde with
                      | false => exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hm⟩
                      | true =>
                        try dsimp only
                        rw [ih.proofIrrel d _ major hfabRes hm]
                        cases proofIrrelFastP ctx.prim fuel (mkTrieOfEnv env) 0 d _ major with
                        | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                        | ok okpi =>
                          try dsimp only
                          cases okpi with
                          | true => exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hfabRes⟩
                          | false => exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hm⟩
            · (rw [if_neg hsc] <;> try rw [if_neg hsc])
              exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hm⟩
          · (rw [if_neg hcond] <;> try rw [if_neg hcond])
            exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hm⟩
  | eta rl cvj T cvT caps =>
    try dsimp only
    have hmeta : (env.find? rl.ctor).isSome = true ∧ cvj.type.constsResolve env = true ∧
        (env.find? T).isSome = true := by
      unfold rescuePlanIdx at hrp
      split at hrp
      · exact nomatch hrp
      · cases rules with
        | nil => exact nomatch hrp
        | cons rl' rest =>
          try dsimp only
          cases rest with
          | cons _ _ => exact nomatch hrp
          | nil =>
            have hrl0 := hrc rl' List.mem_cons_self
            cases hfc : indexedFind? (mkTrieOfEnv env) 0 rl'.ctor with
            | none => simp only [hfc] at hrp; exact nomatch hrp
            | some cic =>
              try dsimp only
              simp only [hfc] at hrp
              cases cic with
              | ctorInfo cvC nP nF =>
                dsimp only [ciAsCtorInfo?] at hrp
                cases hhd : exprAsConst? (cvC.type.piResult).getAppFn with
                | none => simp only [hhd] at hrp; exact nomatch hrp
                | some hd =>
                  try dsimp only
                  simp only [hhd] at hrp
                  cases hft : indexedFind? (mkTrieOfEnv env) 0 hd.name with
                  | none => simp only [hft] at hrp; exact nomatch hrp
                  | some ciT =>
                    try dsimp only
                    simp only [hft] at hrp
                    cases ciT with
                    | indInfo cvTi capsI =>
                      dsimp only [ciAsIndInfo?] at hrp
                      split at hrp
                      · exact nomatch hrp
                      · split at hrp
                        · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := RescuePlan.eta.inj hrp
                          rw [hag] at hfc hft
                          exact ⟨hrl0, (hwf _ (List.mem_of_find?_eq_some hfc)).2.2.1,
                            by rw [hft]; rfl⟩
                        · split at hrp <;> exact nomatch hrp
                    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _
                    | recInfo _ _ _ _ | projInfo _ => exact nomatch hrp
              | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | recInfo _ _ _ _
              | projInfo _ => exact nomatch hrp
    obtain ⟨hctorIn, hcvjRes, hTin⟩ := hmeta
    obtain ⟨hiEq, hiRes⟩ := ih.inferIO d major hm
    rw [hiEq]
    cases hi : inferIOFastP ctx.prim fuel (mkTrieOfEnv env) 0 d major with
    | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
    | ok tm =>
      try dsimp only
      obtain ⟨hwEq, hwRes⟩ := ih.whnf d tm (hiRes tm (hiEq.trans hi))
      rw [hwEq]
      cases hw : whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d tm with
      | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
      | ok tmaj =>
        try dsimp only
        have htmajRes := hwRes tmaj (hwEq.trans hw)
        have hsp := collectAppSpineAcc_eq tmaj []
        have hwtArgs : ∀ a ∈ (collectAppSpineAcc tmaj []).args, a.constsResolve env = true := by
          rw [hsp.2, List.append_nil]; exact constsResolve_getAppArgs htmajRes
        try dsimp only
        cases hhd : exprAsConst? (collectAppSpineAcc tmaj []).fn with
        | none => exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hm⟩
        | some hd =>
          try dsimp only
          rw [towerSlotsAllFinal_eq hfa hTin, towerSlotsAllIdx_eq hag,
            recSlotsAllFinal_eq hfa hTin, recSlotsAllIdx_eq hag]
          by_cases hcond : (keyEqFO hd.name T &&
              Nat.beq (collectAppSpineAcc tmaj []).args.length caps.etaParams &&
              Nat.beq hd.levels.length cvT.levelParams.length &&
              capsNeverZeroFO cvT.levelParams hd.levels caps &&
              (towerSlotsAll env T caps.etaFields || recSlotsAll env T caps.etaFields)) = true
          · (rw [if_pos hcond] <;> try rw [if_pos hcond])
            rw [etaFabArgsEFinal_eq hfa hTin, etaFabArgsEIdx_eq hag]
            have hslots : towerSlotsAll env T caps.etaFields = true ∨ recSlotsAll env T caps.etaFields = true :=
              Bool.or_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hcond).2
            have hfabArgs : ∀ a ∈ etaFabArgsE env T hd.levels (collectAppSpineAcc tmaj []).args major caps.etaFields,
                a.constsResolve env = true := by
              intro a ha
              unfold etaFabArgsE at ha
              rcases List.mem_append.mp ha with h1 | h2
              · exact hwtArgs a h1
              · exact constsResolve_etaProjs hTin hd.levels _ major caps.etaFields hwtArgs hm hslots a h2
            have hfabRes : (Expr.mkAppN (.const rl.ctor hd.levels)
                (etaFabArgsE env T hd.levels (collectAppSpineAcc tmaj []).args major caps.etaFields)).constsResolve env = true :=
              constsResolve_mkAppN _ _ hctorIn hfabArgs
            by_cases hsc : ((Nat.beq caps.etaFields 0 || wscopedFO d major) &&
                exprListWscopedFO d (collectAppSpineAcc tmaj []).args &&
                looseBVarsBoundedFO 0 (Expr.mkAppN (.const rl.ctor hd.levels)
                  (etaFabArgsE env T hd.levels (collectAppSpineAcc tmaj []).args major caps.etaFields)) &&
                exprListFvarLeavesSubFO major (collectAppSpineAcc tmaj []).args) = true
            · (rw [if_pos hsc] <;> try rw [if_pos hsc])
              have hctRes : (exprInstLevelParamsFO cvj.levelParams hd.levels cvj.type).constsResolve env = true := by
                rw [exprInstLevelParamsFO_eq]
                exact (Expr.constsResolve_instantiateLevelParams _ _).trans hcvjRes
              rw [ih.iotaCertsSpine d false _ [] _ hctRes rfl (fun _ hx => nomatch hx) hfabArgs]
              cases iotaCertsSpineFastP ctx.prim fuel (mkTrieOfEnv env) 0 d false _ [] _ with
              | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
              | ok okic =>
                try dsimp only
                cases okic with
                | false => exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hm⟩
                | true =>
                  try dsimp only
                  rw [ih.structEtaCertWith d _ major tmaj hfabRes hm htmajRes]
                  cases structEtaCertWithFastP ctx.prim fuel (mkTrieOfEnv env) 0 d _ major tmaj with
                  | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                  | ok okse =>
                    try dsimp only
                    cases okse with
                    | true => exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hfabRes⟩
                    | false =>
                      try dsimp only
                      by_cases h0 : Nat.beq caps.etaFields 0 = true
                      · (rw [if_pos h0] <;> try rw [if_pos h0])
                        rw [ih.proofIrrel d _ major hfabRes hm]
                        cases proofIrrelFastP ctx.prim fuel (mkTrieOfEnv env) 0 d _ major with
                        | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                        | ok okpi =>
                          try dsimp only
                          cases okpi with
                          | true => exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hfabRes⟩
                          | false => exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hm⟩
                      · (rw [if_neg h0] <;> try rw [if_neg h0])
                        exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hm⟩
            · (rw [if_neg hsc] <;> try rw [if_neg hsc])
              exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hm⟩
          · (rw [if_neg hcond] <;> try rw [if_neg hcond])
            exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hm⟩
  | andR rl cvj cnP =>
    try dsimp only
    have hmeta : (env.find? rl.ctor).isSome = true ∧ cvj.type.constsResolve env = true ∧
        (env.find? andName).isSome = true := by
      unfold rescuePlanIdx at hrp
      split at hrp
      · exact nomatch hrp
      · cases rules with
        | nil => exact nomatch hrp
        | cons rl' rest =>
          try dsimp only
          cases rest with
          | cons _ _ => exact nomatch hrp
          | nil =>
            have hrl0 := hrc rl' List.mem_cons_self
            cases hfc : indexedFind? (mkTrieOfEnv env) 0 rl'.ctor with
            | none => simp only [hfc] at hrp; exact nomatch hrp
            | some cic =>
              try dsimp only
              simp only [hfc] at hrp
              cases cic with
              | ctorInfo cvC nP nF =>
                dsimp only [ciAsCtorInfo?] at hrp
                cases hhd : exprAsConst? (cvC.type.piResult).getAppFn with
                | none => simp only [hhd] at hrp; exact nomatch hrp
                | some hd =>
                  try dsimp only
                  simp only [hhd] at hrp
                  cases hft : indexedFind? (mkTrieOfEnv env) 0 hd.name with
                  | none => simp only [hft] at hrp; exact nomatch hrp
                  | some ciT =>
                    try dsimp only
                    simp only [hft] at hrp
                    cases hip : ciAsIndInfo? ciT with
                    | none => rw [hip] at hrp; exact nomatch hrp
                    | some ip =>
                      try dsimp only
                      simp only [hip] at hrp
                      split at hrp
                      · exact nomatch hrp
                      · split at hrp
                        · exact nomatch hrp
                        · by_cases ha : keyEqFO hd.name andName = true
                          · rw [if_pos ha] at hrp
                            obtain ⟨rfl, rfl, _⟩ := RescuePlan.andR.inj hrp
                            rw [keyEqFO_eq, beq_iff_eq] at ha
                            rw [ha, hag] at hft
                            rw [hag] at hfc
                            exact ⟨hrl0, (hwf _ (List.mem_of_find?_eq_some hfc)).2.2.1,
                              by rw [hft]; rfl⟩
                          · rw [if_neg ha] at hrp; exact nomatch hrp
              | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | recInfo _ _ _ _
              | projInfo _ => exact nomatch hrp
    obtain ⟨hctorIn, hcvjRes, handIn⟩ := hmeta
    obtain ⟨hiEq, hiRes⟩ := ih.inferIO d major hm
    rw [hiEq]
    cases hi : inferIOFastP ctx.prim fuel (mkTrieOfEnv env) 0 d major with
    | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
    | ok tm =>
      try dsimp only
      obtain ⟨hwEq, hwRes⟩ := ih.whnf d tm (hiRes tm (hiEq.trans hi))
      rw [hwEq]
      cases hw : whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d tm with
      | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
      | ok tmaj =>
        try dsimp only
        have htmajRes := hwRes tmaj (hwEq.trans hw)
        have hsp := collectAppSpineAcc_eq tmaj []
        have hwtArgs : ∀ a ∈ (collectAppSpineAcc tmaj []).args, a.constsResolve env = true := by
          rw [hsp.2, List.append_nil]; exact constsResolve_getAppArgs htmajRes
        try dsimp only
        cases hhd : exprAsConst? (collectAppSpineAcc tmaj []).fn with
        | none => exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hm⟩
        | some hd =>
          try dsimp only
          rw [andRescueSlotsFinal_eq hfa handIn]
          by_cases hcond : (keyEqFO hd.name andName &&
              Nat.beq (collectAppSpineAcc tmaj []).args.length cnP &&
              Nat.beq cvj.levelParams.length hd.levels.length &&
              andRescueSlotsPure fuel (mkTrieOfEnv env) 0 rl.ctor cnP hd.levels) = true
          · (rw [if_pos hcond] <;> try rw [if_pos hcond])
            have hfabArgs : ∀ a ∈ (collectAppSpineAcc tmaj []).args ++
                [.proj andName 0 major, .proj andName 1 major], a.constsResolve env = true := by
              intro a ha
              rcases List.mem_append.mp ha with h1 | h2
              · exact hwtArgs a h1
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
                rcases h2 with rfl | rfl <;>
                  (simp only [Expr.constsResolve, Bool.and_eq_true]; exact ⟨handIn, hm⟩)
            have hfabRes : (Expr.mkAppN (.const rl.ctor hd.levels)
                ((collectAppSpineAcc tmaj []).args ++
                  [.proj andName 0 major, .proj andName 1 major])).constsResolve env = true :=
              constsResolve_mkAppN _ _ hctorIn hfabArgs
            by_cases hsc : (wscopedFO d major &&
                exprListWscopedFO d (collectAppSpineAcc tmaj []).args &&
                looseBVarsBoundedFO 0 (Expr.mkAppN (.const rl.ctor hd.levels)
                  ((collectAppSpineAcc tmaj []).args ++
                    [.proj andName 0 major, .proj andName 1 major])) &&
                exprListFvarLeavesSubFO major (collectAppSpineAcc tmaj []).args) = true
            · (rw [if_pos hsc] <;> try rw [if_pos hsc])
              have hctRes : (exprInstLevelParamsFO cvj.levelParams hd.levels cvj.type).constsResolve env = true := by
                rw [exprInstLevelParamsFO_eq]
                exact (Expr.constsResolve_instantiateLevelParams _ _).trans hcvjRes
              rw [ih.iotaCertsSpine d false _ [] _ hctRes rfl (fun _ hx => nomatch hx) hfabArgs]
              cases iotaCertsSpineFastP ctx.prim fuel (mkTrieOfEnv env) 0 d false _ [] _ with
              | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
              | ok okic =>
                try dsimp only
                cases okic with
                | false => exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hm⟩
                | true =>
                  try dsimp only
                  obtain ⟨hifEq, hifRes⟩ := ih.inferIO d _ hfabRes
                  rw [hifEq]
                  cases hif : inferIOFastP ctx.prim fuel (mkTrieOfEnv env) 0 d _ with
                  | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                  | ok tf =>
                    try dsimp only
                    rw [ih.defeq d true tmaj tf htmajRes (hifRes tf (hifEq.trans hif))]
                    cases defeqFastP ctx.prim fuel (mkTrieOfEnv env) 0 d true tmaj tf with
                    | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                    | ok okde =>
                      try dsimp only
                      cases okde with
                      | false => exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hm⟩
                      | true =>
                        try dsimp only
                        rw [ih.proofIrrel d _ major hfabRes hm]
                        cases proofIrrelFastP ctx.prim fuel (mkTrieOfEnv env) 0 d _ major with
                        | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                        | ok okpi =>
                          try dsimp only
                          cases okpi with
                          | true => exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hfabRes⟩
                          | false => exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hm⟩
            · (rw [if_neg hsc] <;> try rw [if_neg hsc])
              exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hm⟩
          · (rw [if_neg hcond] <;> try rw [if_neg hcond])
            exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hm⟩

private theorem step_sim_structEtaCertWith {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env) {fuel : Nat}
    (ih : CoreFinalSim env ctx fuel) :
    ∀ d a b wtb,
      a.constsResolve env = true → b.constsResolve env = true → wtb.constsResolve env = true →
      structEtaCertWithFinal (fuel + 1) ctx d a b wtb =
        structEtaCertWithFastP ctx.prim (fuel + 1) (mkTrieOfEnv env) 0 d a b wtb := by
  intro d a b wtb ha hb hw
  have hag := mkTrieOfEnv_agree env
  unfold structEtaCertWithFinal structEtaCertWithFastP
  rw [structEtaHeadFinal_eq hfa ha hw]
  cases hhd : structEtaHeadIdx (mkTrieOfEnv env) 0 a wtb with
  | none => rfl
  | some h =>
    try dsimp only
    have hmeta : (env.find? h.T).isSome = true ∧ h.cvT.type.constsResolve env = true ∧
        (∀ x ∈ h.aArgs, x.constsResolve env = true) ∧
        (∀ x ∈ h.wArgs, x.constsResolve env = true) ∧
        (towerSlotsAll env h.T h.caps.etaFields = true ∨
          recSlotsAll env h.T h.caps.etaFields = true) := by
      unfold structEtaHeadIdx at hhd; dsimp only at hhd
      cases hfA : exprAsConst? (collectAppSpineAcc a []).fn with
      | none => simp only [hfA] at hhd; exact nomatch hhd
      | some hda =>
        try dsimp only
        simp only [hfA] at hhd
        cases hfc : indexedFind? (mkTrieOfEnv env) 0 hda.name with
        | none => simp only [hfc] at hhd; exact nomatch hhd
        | some cic =>
          try dsimp only
          simp only [hfc] at hhd
          cases hcp : ciAsCtorInfo? cic with
          | none => rw [hcp] at hhd; exact nomatch hhd
          | some cp =>
            try dsimp only
            simp only [hcp] at hhd
            split at hhd
            · cases hfW : exprAsConst? (collectAppSpineAcc wtb []).fn with
              | none => simp only [hfW] at hhd; exact nomatch hhd
              | some hdw =>
                try dsimp only
                simp only [hfW] at hhd
                cases hft : indexedFind? (mkTrieOfEnv env) 0 hdw.name with
                | none => simp only [hft] at hhd; exact nomatch hhd
                | some ciT =>
                  try dsimp only
                  simp only [hft] at hhd
                  cases ciT with
                  | indInfo cvTi capsI =>
                    dsimp only [ciAsIndInfo?] at hhd
                    by_cases hcond : (capsI.eta && optKeyEqFO capsI.etaCtor (some hda.name) &&
                        !keyListContainsFO reservedBasisNames hdw.name &&
                        !keyListContainsFO reservedBasisNames hda.name &&
                        Nat.beq (collectAppSpineAcc wtb []).args.length capsI.etaParams &&
                        Nat.beq hdw.levels.length cvTi.levelParams.length &&
                        natListEqFO cp.cv.levelParams cvTi.levelParams &&
                        (towerSlotsAllIdx (mkTrieOfEnv env) 0 hdw.name capsI.etaFields ||
                          recSlotsAllIdx (mkTrieOfEnv env) 0 hdw.name capsI.etaFields)) = true
                    · rw [if_pos hcond] at hhd
                      obtain rfl := Option.some.inj hhd
                      rw [hag] at hft
                      have hspA := collectAppSpineAcc_eq a []
                      have hspW := collectAppSpineAcc_eq wtb []
                      have haA := constsResolve_getAppArgs ha
                      have hwA := constsResolve_getAppArgs hw
                      rw [← List.append_nil a.getAppArgs, ← hspA.2] at haA
                      rw [← List.append_nil wtb.getAppArgs, ← hspW.2] at hwA
                      have hsl := Bool.or_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hcond).2
                      rw [towerSlotsAllIdx_eq hag, recSlotsAllIdx_eq hag] at hsl
                      exact ⟨by rw [hft]; rfl, (hwf _ (List.mem_of_find?_eq_some hft)).2.2.1,
                        haA, hwA, hsl⟩
                    · rw [if_neg hcond] at hhd; exact nomatch hhd
                  | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _
                  | recInfo _ _ _ _ | projInfo _ => exact nomatch hhd
            · exact nomatch hhd
    obtain ⟨hTin, hcvTRes, haArgs, hwArgs, hslots⟩ := hmeta
    try dsimp only
    cases liftOptSilent (md := md) (Level.isEquivListPure fuel h.us h.us') with
    | error _ => rfl
    | ok lvlOk =>
      try dsimp only
      cases lvlOk with
      | false => rfl
      | true =>
        try dsimp only
        have hTtyRes : (exprInstLevelParamsFO h.cvT.levelParams h.us' h.cvT.type).constsResolve env = true := by
          rw [exprInstLevelParamsFO_eq]
          exact (Expr.constsResolve_instantiateLevelParams _ _).trans hcvTRes
        rw [ih.iotaCertsSpine d false _ [] h.wArgs hTtyRes rfl (fun _ hx => nomatch hx) hwArgs]
        cases iotaCertsSpineFastP ctx.prim fuel (mkTrieOfEnv env) 0 d false _ [] h.wArgs with
        | error _ => rfl
        | ok ok1 =>
          try dsimp only
          cases ok1 with
          | false => rfl
          | true =>
            try dsimp only
            rw [towerSlotsAllFinal_eq hfa hTin, towerSlotsAllIdx_eq hag]
            have hprojEq : (if towerSlotsAll env h.T h.caps.etaFields then .ok true
                else structEtaProjCertsFinal fuel ctx d h.T h.us' h.wArgs b h.cvT.levelParams
                  (List.range h.caps.etaFields)) =
                (if towerSlotsAll env h.T h.caps.etaFields then .ok true
                else structEtaProjCertsFastP ctx.prim fuel (mkTrieOfEnv env) 0 d h.T h.us' h.wArgs b
                  h.cvT.levelParams (List.range h.caps.etaFields)) := by
              by_cases ht : towerSlotsAll env h.T h.caps.etaFields = true
              · (rw [if_pos ht] <;> try rw [if_pos ht])
              · (rw [if_neg ht] <;> try rw [if_neg ht])
                exact ih.structEtaProjCerts d h.T h.us' h.wArgs b h.cvT.levelParams
                  (List.range h.caps.etaFields) hTin hwArgs hb
            try dsimp only
            rw [hprojEq]
            cases (if towerSlotsAll env h.T h.caps.etaFields then .ok true
                else structEtaProjCertsFastP ctx.prim fuel (mkTrieOfEnv env) 0 d h.T h.us' h.wArgs b
                  h.cvT.levelParams (List.range h.caps.etaFields)) with
            | error _ => rfl
            | ok okP =>
              try dsimp only
              cases okP with
              | false => rfl
              | true =>
                try dsimp only
                rw [ih.defEqList d (h.aArgs.take h.caps.etaParams) h.wArgs
                  (take_constsResolve _ haArgs) hwArgs]
                cases defEqListFastP ctx.prim fuel (mkTrieOfEnv env) 0 d _ _ with
                | error _ => rfl
                | ok okParams =>
                  try dsimp only
                  cases okParams with
                  | false => rfl
                  | true =>
                    try dsimp only
                    rw [etaProjsFinal_eq hfa hTin, etaProjsIdx_eq hag]
                    exact ih.defEqList d (h.aArgs.drop h.caps.etaParams) _
                      (drop_constsResolve _ haArgs)
                      (constsResolve_etaProjs hTin h.us' h.wArgs b h.caps.etaFields hwArgs hb hslots)

private theorem coreFinal_sim {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env) :
    ∀ fuel : Nat, CoreFinalSim env ctx fuel
  | 0 =>
    { reduceNat := fun _ _ _ => ⟨by simp only [reduceNatFinal, reduceNatFastP], fun _ h => by (try simp only [reduceNatFinal] at h); exact nomatch h⟩
      extractNat := fun _ _ _ => by simp only [extractNatFinal, extractNatFastP]
      extractInt := fun _ _ _ => by simp only [extractIntFinal, extractIntFastP]
      extractBvOfNat := fun _ _ _ _ => by simp only [extractBvOfNatFinal, extractBvOfNatFastP]
      extractChar := fun _ _ _ => by simp only [extractCharFinal, extractCharFastP]
      foldCharList := fun _ _ _ => by simp only [foldCharListFinal, foldCharListFastP]
      reducePrimUn1 := fun _ _ _ _ _ => ⟨by simp only [reducePrimUn1Final, reducePrimUn1FastP], fun _ h => by (try simp only [reducePrimUn1Final] at h); exact nomatch h⟩
      reducePrimBin2 := fun _ _ _ _ _ _ _ => ⟨by simp only [reducePrimBin2Final, reducePrimBin2FastP], fun _ h => by (try simp only [reducePrimBin2Final] at h); exact nomatch h⟩
      reducePrimTri3 := fun _ _ _ _ _ _ _ _ _ => ⟨by simp only [reducePrimTri3Final, reducePrimTri3FastP], fun _ h => by (try simp only [reducePrimTri3Final] at h); exact nomatch h⟩
      reducePrim := fun _ _ _ => ⟨by simp only [reducePrimFinal, reducePrimFastP], fun _ h => by (try simp only [reducePrimFinal] at h); exact nomatch h⟩
      iotaRec := fun _ _ _ => ⟨by simp only [iotaRecFinal, iotaRecFastP], fun _ h => by (try simp only [iotaRecFinal] at h); exact nomatch h⟩
      majorToCtor := fun _ _ _ _ _ => ⟨by simp only [majorToCtorFinal, majorToCtorFastP], fun _ h => by (try simp only [majorToCtorFinal] at h); exact nomatch h⟩
      structEtaCertWith := fun _ _ _ _ _ _ _ => by simp only [structEtaCertWithFinal, structEtaCertWithFastP]
      defeqCore := fun _ _ _ _ _ _ => by simp only [defeqCoreFinal, defeqCoreFastP]
      whnfCore := fun _ _ _ => ⟨by simp only [whnfCoreFinal, whnfCoreFastP], fun _ h => by (try simp only [whnfCoreFinal] at h); exact nomatch h⟩
      inferIO := fun _ _ _ => ⟨by simp only [inferIOFinal, inferIOFastP], fun _ h => by (try simp only [inferIOFinal] at h); exact nomatch h⟩
      structUnitCert := fun _ _ _ _ _ => by simp only [structUnitCertFinal, structUnitCertFastP]
      proofIrrel := fun _ _ _ _ _ => by simp only [proofIrrelFinal, proofIrrelFastP]
      propIrrel := fun _ _ _ _ _ => by simp only [propIrrelFinal, propIrrelFastP]
      stuckIrrel := fun _ _ _ _ _ => by simp only [stuckIrrelFinal, stuckIrrelFastP]
      defeqStuck := fun _ _ _ _ _ => by simp only [defeqStuckFinal, defeqStuckFastP]
      whnf := fun _ _ _ => ⟨by simp only [whnfFinal, whnfFastP], fun _ h => by (try simp only [whnfFinal] at h); exact nomatch h⟩
      iotaCertsSpine := fun _ _ _ _ _ _ _ _ _ => by simp only [iotaCertsSpineFinal, iotaCertsSpineFastP]
      structEtaProjCerts := fun _ _ _ _ _ _ _ _ _ _ => by simp only [structEtaProjCertsFinal, structEtaProjCertsFastP]
      etaCert := fun _ _ _ _ _ _ _ _ => by simp only [etaCertFinal, etaCertFastP]
      defEqList := fun _ _ _ _ _ => by simp only [defEqListFinal, defEqListFastP]
      defeq := fun _ _ _ _ _ _ => by simp only [defeqFinal, defeqFastP]
      whnfBetaSpine := fun _ _ _ _ _ _ _ _ => ⟨by simp only [whnfBetaSpineFinal, whnfBetaSpineFastP], fun _ h => by (try simp only [whnfBetaSpineFinal] at h); exact nomatch h⟩
      inferIOAppSpine := fun _ _ _ _ _ _ _ _ => ⟨by simp only [inferIOAppSpineFinal, inferIOAppSpineFastP], fun _ h => by (try simp only [inferIOAppSpineFinal] at h); exact nomatch h⟩
      inferIOForallTele := fun _ _ _ _ _ _ => by simp only [inferIOForallTeleFinal, inferIOForallTeleFastP]
      inferIOLamTele := fun _ _ _ _ _ _ _ => ⟨by simp only [inferIOLamTeleFinal, inferIOLamTeleFastP], fun _ h => by (try simp only [inferIOLamTeleFinal] at h); exact nomatch h⟩
      defeqTele := fun _ _ _ _ _ _ _ _ _ => by simp only [defeqTeleFinal, defeqTeleFastP] }
  | fuel + 1 =>
    let ih := coreFinal_sim hfa hwf hrc hnop fuel
    have hag := mkTrieOfEnv_agree env
    have hnatE : ctx.hasNat = natLitSupportedIdx (mkTrieOfEnv env) 0 :=
      hfa.hasNat.trans (natLitSupportedIdx_eq hag).symm
    have hstrE : ctx.hasStr = strLitSupportedIdx (mkTrieOfEnv env) 0 :=
      hfa.hasStr.trans (strLitSupportedIdx_eq hag).symm
    { reduceNat := step_sim_reduceNat hfa hnop ih
      extractNat := step_sim_extractNat ih
      extractInt := step_sim_extractInt ih
      extractBvOfNat := step_sim_extractBvOfNat hfa hwf ih
      extractChar := step_sim_extractChar hfa hwf ih
      foldCharList := step_sim_foldCharList ih
      reducePrimUn1 := step_sim_reducePrimUn1 hfa ih
      reducePrimBin2 := step_sim_reducePrimBin2 hfa ih
      reducePrimTri3 := step_sim_reducePrimTri3 hfa ih
      reducePrim := step_sim_reducePrim ih
      iotaRec := step_sim_iotaRec hfa hwf hrc ih
      majorToCtor := step_sim_majorToCtor hfa hwf ih
      structEtaCertWith := step_sim_structEtaCertWith hfa hwf ih
      defeqCore := fun d r a' b' ha' hb' => by
        unfold defeqCoreFinal defeqCoreFastP
        by_cases heq : exprEqFO a' b' = true
        · (rw [if_pos heq] <;> try rw [if_pos heq])
        · (rw [if_neg heq] <;> try rw [if_neg heq])
          try dsimp only
          by_cases hreb : Nat.blt (clampDepthPairFO d a' b') d = true
          · simp only [hreb, ↓reduceIte]
            exact ih.defeqCore (clampDepthPairFO d a' b') r a' b' ha' hb'
          · simp only [hreb, Bool.false_eq_true, ↓reduceIte]
            have hsh := sameHeadMatchFO_res ha' hb'
            have hafterSH :
                (let propStep : SilentM md Bool :=
                  if r && !exprQuickPairFO a' b' then propIrrelFinal fuel ctx d a' b' else SilentM.ok false
                match propStep with
                | .error _ => SilentM.error ()
                | .ok bpr =>
                  match bpr with
                  | true => SilentM.ok true
                  | false =>
                    let redL : SilentM md (Option (Expr md)) :=
                      if Nat.beq d 0 then
                        if ctx.prim.any && isPrimRedCandidate ctx.prim a' then reducePrimFinal fuel ctx d a'
                        else if isNatRedCandidate a' then reduceNatFinal fuel ctx d a'
                        else SilentM.ok none
                      else SilentM.ok none
                    match redL with
                    | .error _ => SilentM.error ()
                    | .ok resL =>
                      match resL with
                      | some a₂ =>
                        match whnfCoreFinal fuel ctx d a₂ with
                        | .error _ => SilentM.error ()
                        | .ok a₂' => defeqCoreFinal fuel ctx d true a₂' b'
                      | none =>
                        let redR : SilentM md (Option (Expr md)) :=
                          if Nat.beq d 0 then
                            if ctx.prim.any && isPrimRedCandidate ctx.prim b' then reducePrimFinal fuel ctx d b'
                            else if isNatRedCandidate b' then reduceNatFinal fuel ctx d b'
                            else SilentM.ok none
                          else SilentM.ok none
                        match redR with
                        | .error _ => SilentM.error ()
                        | .ok resR =>
                          match resR with
                          | some b₂ =>
                            match whnfCoreFinal fuel ctx d b₂ with
                            | .error _ => SilentM.error ()
                            | .ok b₂' => defeqCoreFinal fuel ctx d true a' b₂'
                          | none =>
                            match unfoldInfoFinal ctx a' with
                            | some infoA =>
                              match unfoldInfoFinal ctx b' with
                              | some infoB =>
                                if reducibilityHintLtFO infoB.hint infoA.hint then
                                  match whnfCoreFinal fuel ctx d (applyUnfoldInfo infoA a') with
                                  | .error _ => SilentM.error ()
                                  | .ok a₂' => defeqCoreFinal fuel ctx d false a₂' b'
                                else if reducibilityHintLtFO infoA.hint infoB.hint then
                                  match whnfCoreFinal fuel ctx d (applyUnfoldInfo infoB b') with
                                  | .error _ => SilentM.error ()
                                  | .ok b₂' => defeqCoreFinal fuel ctx d false a' b₂'
                                else
                                  defeqFinal fuel ctx d false (applyUnfoldInfo infoA a') (applyUnfoldInfo infoB b')
                              | none =>
                                match whnfCoreFinal fuel ctx d (applyUnfoldInfo infoA a') with
                                | .error _ => SilentM.error ()
                                | .ok a₂' => defeqCoreFinal fuel ctx d false a₂' b'
                            | none =>
                              match unfoldInfoFinal ctx b' with
                              | some infoB =>
                                match whnfCoreFinal fuel ctx d (applyUnfoldInfo infoB b') with
                                | .error _ => SilentM.error ()
                                | .ok b₂' => defeqCoreFinal fuel ctx d false a' b₂'
                              | none => defeqStuckFinal fuel ctx d a' b') =
                (let propStep : SilentM md Bool :=
                  if r && !exprQuickPairFO a' b' then propIrrelFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a' b' else SilentM.ok false
                match propStep with
                | .error _ => SilentM.error ()
                | .ok bpr =>
                  match bpr with
                  | true => SilentM.ok true
                  | false =>
                    let redL : SilentM md (Option (Expr md)) :=
                      if Nat.beq d 0 then
                        if ctx.prim.any && isPrimRedCandidate ctx.prim a' then reducePrimFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a'
                        else if isNatRedCandidate a' then reduceNatFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a'
                        else SilentM.ok none
                      else SilentM.ok none
                    match redL with
                    | .error _ => SilentM.error ()
                    | .ok resL =>
                      match resL with
                      | some a₂ =>
                        match whnfCoreFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a₂ with
                        | .error _ => SilentM.error ()
                        | .ok a₂' => defeqCoreFastP ctx.prim fuel (mkTrieOfEnv env) 0 d true a₂' b'
                      | none =>
                        let redR : SilentM md (Option (Expr md)) :=
                          if Nat.beq d 0 then
                            if ctx.prim.any && isPrimRedCandidate ctx.prim b' then reducePrimFastP ctx.prim fuel (mkTrieOfEnv env) 0 d b'
                            else if isNatRedCandidate b' then reduceNatFastP ctx.prim fuel (mkTrieOfEnv env) 0 d b'
                            else SilentM.ok none
                          else SilentM.ok none
                        match redR with
                        | .error _ => SilentM.error ()
                        | .ok resR =>
                          match resR with
                          | some b₂ =>
                            match whnfCoreFastP ctx.prim fuel (mkTrieOfEnv env) 0 d b₂ with
                            | .error _ => SilentM.error ()
                            | .ok b₂' => defeqCoreFastP ctx.prim fuel (mkTrieOfEnv env) 0 d true a' b₂'
                          | none =>
                            match unfoldInfoIdx (mkTrieOfEnv env) 0 a' with
                            | some infoA =>
                              match unfoldInfoIdx (mkTrieOfEnv env) 0 b' with
                              | some infoB =>
                                if reducibilityHintLtFO infoB.hint infoA.hint then
                                  match whnfCoreFastP ctx.prim fuel (mkTrieOfEnv env) 0 d (applyUnfoldInfo infoA a') with
                                  | .error _ => SilentM.error ()
                                  | .ok a₂' => defeqCoreFastP ctx.prim fuel (mkTrieOfEnv env) 0 d false a₂' b'
                                else if reducibilityHintLtFO infoA.hint infoB.hint then
                                  match whnfCoreFastP ctx.prim fuel (mkTrieOfEnv env) 0 d (applyUnfoldInfo infoB b') with
                                  | .error _ => SilentM.error ()
                                  | .ok b₂' => defeqCoreFastP ctx.prim fuel (mkTrieOfEnv env) 0 d false a' b₂'
                                else
                                  defeqFastP ctx.prim fuel (mkTrieOfEnv env) 0 d false (applyUnfoldInfo infoA a') (applyUnfoldInfo infoB b')
                              | none =>
                                match whnfCoreFastP ctx.prim fuel (mkTrieOfEnv env) 0 d (applyUnfoldInfo infoA a') with
                                | .error _ => SilentM.error ()
                                | .ok a₂' => defeqCoreFastP ctx.prim fuel (mkTrieOfEnv env) 0 d false a₂' b'
                            | none =>
                              match unfoldInfoIdx (mkTrieOfEnv env) 0 b' with
                              | some infoB =>
                                match whnfCoreFastP ctx.prim fuel (mkTrieOfEnv env) 0 d (applyUnfoldInfo infoB b') with
                                | .error _ => SilentM.error ()
                                | .ok b₂' => defeqCoreFastP ctx.prim fuel (mkTrieOfEnv env) 0 d false a' b₂'
                              | none => defeqStuckFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a' b') := by
                have hpi : (if r && !exprQuickPairFO a' b' then propIrrelFinal fuel ctx d a' b'
                    else .ok false) =
                    (if r && !exprQuickPairFO a' b' then propIrrelFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a' b'
                    else .ok false) := by
                  by_cases hp : (r && !exprQuickPairFO a' b') = true
                  · (rw [if_pos hp] <;> try rw [if_pos hp]); exact ih.propIrrel d a' b' ha' hb'
                  · (rw [if_neg hp] <;> try rw [if_neg hp])
                try dsimp only
                rw [hpi]
                cases (if r && !exprQuickPairFO a' b' then propIrrelFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a' b'
                    else .ok false) with
                | error _ => rfl
                | ok bpr =>
                  try dsimp only
                  cases bpr with
                  | true => rfl
                  | false =>
                    try dsimp only
                    have hredL : (if Nat.beq d 0 then
                          if ctx.prim.any && isPrimRedCandidate ctx.prim a' then reducePrimFinal fuel ctx d a'
                          else if isNatRedCandidate a' then reduceNatFinal fuel ctx d a'
                          else .ok none
                        else .ok none) =
                        (if Nat.beq d 0 then
                          if ctx.prim.any && isPrimRedCandidate ctx.prim a' then
                            reducePrimFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a'
                          else if isNatRedCandidate a' then
                            reduceNatFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a'
                          else .ok none
                        else .ok none) ∧
                        ∀ a₂, (if Nat.beq d 0 then
                            if ctx.prim.any && isPrimRedCandidate ctx.prim a' then reducePrimFinal fuel ctx d a'
                            else if isNatRedCandidate a' then reduceNatFinal fuel ctx d a'
                            else .ok none
                          else .ok none) = .ok (some a₂) → a₂.constsResolve env = true := by
                      by_cases hd0 : Nat.beq d 0 = true
                      · (rw [if_pos hd0] <;> try rw [if_pos hd0])
                        by_cases hp : (ctx.prim.any && isPrimRedCandidate ctx.prim a') = true
                        · (rw [if_pos hp] <;> try rw [if_pos hp]); exact ih.reducePrim d a' ha'
                        · (rw [if_neg hp] <;> try rw [if_neg hp])
                          by_cases hc : isNatRedCandidate a' = true
                          · (rw [if_pos hc] <;> try rw [if_pos hc]); exact ih.reduceNat d a' ha'
                          · (rw [if_neg hc] <;> try rw [if_neg hc]); exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩
                      · (rw [if_neg hd0] <;> try rw [if_neg hd0]); exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩
                    try dsimp only
                    rw [hredL.1]
                    cases hrl : (if Nat.beq d 0 then
                        if ctx.prim.any && isPrimRedCandidate ctx.prim a' then
                          reducePrimFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a'
                        else if isNatRedCandidate a' then
                          reduceNatFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a'
                        else .ok none
                      else .ok none) with
                    | error _ => rfl
                    | ok resL =>
                      try dsimp only
                      cases resL with
                      | some a₂ =>
                        try dsimp only
                        have ha₂ := hredL.2 a₂ (hredL.1.trans hrl)
                        obtain ⟨hwEq, hwRes⟩ := ih.whnfCore d a₂ ha₂
                        rw [hwEq]
                        cases hw : whnfCoreFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a₂ with
                        | error _ => rfl
                        | ok a₂' => exact ih.defeqCore d true a₂' b' (hwRes a₂' (hwEq.trans hw)) hb'
                      | none =>
                        try dsimp only
                        have hredR : (if Nat.beq d 0 then
                              if ctx.prim.any && isPrimRedCandidate ctx.prim b' then reducePrimFinal fuel ctx d b'
                              else if isNatRedCandidate b' then reduceNatFinal fuel ctx d b'
                              else .ok none
                            else .ok none) =
                            (if Nat.beq d 0 then
                              if ctx.prim.any && isPrimRedCandidate ctx.prim b' then
                                reducePrimFastP ctx.prim fuel (mkTrieOfEnv env) 0 d b'
                              else if isNatRedCandidate b' then
                                reduceNatFastP ctx.prim fuel (mkTrieOfEnv env) 0 d b'
                              else .ok none
                            else .ok none) ∧
                            ∀ b₂, (if Nat.beq d 0 then
                                if ctx.prim.any && isPrimRedCandidate ctx.prim b' then reducePrimFinal fuel ctx d b'
                                else if isNatRedCandidate b' then reduceNatFinal fuel ctx d b'
                                else .ok none
                              else .ok none) = .ok (some b₂) → b₂.constsResolve env = true := by
                          by_cases hd0 : Nat.beq d 0 = true
                          · (rw [if_pos hd0] <;> try rw [if_pos hd0])
                            by_cases hp : (ctx.prim.any && isPrimRedCandidate ctx.prim b') = true
                            · (rw [if_pos hp] <;> try rw [if_pos hp]); exact ih.reducePrim d b' hb'
                            · (rw [if_neg hp] <;> try rw [if_neg hp])
                              by_cases hc : isNatRedCandidate b' = true
                              · (rw [if_pos hc] <;> try rw [if_pos hc]); exact ih.reduceNat d b' hb'
                              · (rw [if_neg hc] <;> try rw [if_neg hc]); exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩
                          · (rw [if_neg hd0] <;> try rw [if_neg hd0]); exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩
                        try dsimp only
                        rw [hredR.1]
                        cases hrr : (if Nat.beq d 0 then
                            if ctx.prim.any && isPrimRedCandidate ctx.prim b' then
                              reducePrimFastP ctx.prim fuel (mkTrieOfEnv env) 0 d b'
                            else if isNatRedCandidate b' then
                              reduceNatFastP ctx.prim fuel (mkTrieOfEnv env) 0 d b'
                            else .ok none
                          else .ok none) with
                        | error _ => rfl
                        | ok resR =>
                          try dsimp only
                          cases resR with
                          | some b₂ =>
                            try dsimp only
                            have hb₂ := hredR.2 b₂ (hredR.1.trans hrr)
                            obtain ⟨hwEq, hwRes⟩ := ih.whnfCore d b₂ hb₂
                            rw [hwEq]
                            cases hw : whnfCoreFastP ctx.prim fuel (mkTrieOfEnv env) 0 d b₂ with
                            | error _ => rfl
                            | ok b₂' => exact ih.defeqCore d true a' b₂' ha' (hwRes b₂' (hwEq.trans hw))
                          | none =>
                            try dsimp only
                            have hua : unfoldInfoFinal ctx a' = unfoldInfoIdx (mkTrieOfEnv env) 0 a' := by
                              unfold unfoldInfoFinal unfoldInfoIdx
                              have hfnA := constsResolve_getAppFn ha'
                              cases hf : a'.getAppFn with
                              | const n us => dsimp only; rw [hf] at hfnA; rw [hfa.find_of_isSome hfnA, hag n]; close_at0
                              | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _
                              | letE _ _ _ _ | lit _ | proj _ _ _ => rfl
                            have hub : unfoldInfoFinal ctx b' = unfoldInfoIdx (mkTrieOfEnv env) 0 b' := by
                              unfold unfoldInfoFinal unfoldInfoIdx
                              have hfnB := constsResolve_getAppFn hb'
                              cases hf : b'.getAppFn with
                              | const n us => dsimp only; rw [hf] at hfnB; rw [hfa.find_of_isSome hfnB, hag n]; close_at0
                              | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _
                              | letE _ _ _ _ | lit _ | proj _ _ _ => rfl
                            rw [hua, hub]
                            cases huA : unfoldInfoIdx (mkTrieOfEnv env) 0 a' with
                            | none =>
                              try dsimp only
                              cases huB : unfoldInfoIdx (mkTrieOfEnv env) 0 b' with
                              | none => exact ih.defeqStuck d a' b' ha' hb'
                              | some infoB =>
                                try dsimp only
                                have hb₂ := constsResolve_unfoldDefinition hwf hb' (unfoldInfoIdx_unfold_eq hag huB)
                                obtain ⟨hwEq, hwRes⟩ := ih.whnfCore d (applyUnfoldInfo infoB b') hb₂
                                rw [hwEq]
                                cases hw : whnfCoreFastP ctx.prim fuel (mkTrieOfEnv env) 0 d (applyUnfoldInfo infoB b') with
                                | error _ => rfl
                                | ok b₂' => exact ih.defeqCore d false a' b₂' ha' (hwRes b₂' (hwEq.trans hw))
                            | some infoA =>
                              try dsimp only
                              have ha₂ := constsResolve_unfoldDefinition hwf ha' (unfoldInfoIdx_unfold_eq hag huA)
                              cases huB : unfoldInfoIdx (mkTrieOfEnv env) 0 b' with
                              | none =>
                                try dsimp only
                                obtain ⟨hwEq, hwRes⟩ := ih.whnfCore d (applyUnfoldInfo infoA a') ha₂
                                rw [hwEq]
                                cases hw : whnfCoreFastP ctx.prim fuel (mkTrieOfEnv env) 0 d (applyUnfoldInfo infoA a') with
                                | error _ => rfl
                                | ok a₂' => exact ih.defeqCore d false a₂' b' (hwRes a₂' (hwEq.trans hw)) hb'
                              | some infoB =>
                                try dsimp only
                                have hb₂ := constsResolve_unfoldDefinition hwf hb' (unfoldInfoIdx_unfold_eq hag huB)
                                by_cases hgt : reducibilityHintLtFO infoB.hint infoA.hint = true
                                · (rw [if_pos hgt] <;> try rw [if_pos hgt])
                                  obtain ⟨hwEq, hwRes⟩ := ih.whnfCore d (applyUnfoldInfo infoA a') ha₂
                                  rw [hwEq]
                                  cases hw : whnfCoreFastP ctx.prim fuel (mkTrieOfEnv env) 0 d (applyUnfoldInfo infoA a') with
                                  | error _ => rfl
                                  | ok a₂' => exact ih.defeqCore d false a₂' b' (hwRes a₂' (hwEq.trans hw)) hb'
                                · (rw [if_neg hgt] <;> try rw [if_neg hgt])
                                  by_cases hgt2 : reducibilityHintLtFO infoA.hint infoB.hint = true
                                  · (rw [if_pos hgt2] <;> try rw [if_pos hgt2])
                                    obtain ⟨hwEq, hwRes⟩ := ih.whnfCore d (applyUnfoldInfo infoB b') hb₂
                                    rw [hwEq]
                                    cases hw : whnfCoreFastP ctx.prim fuel (mkTrieOfEnv env) 0 d (applyUnfoldInfo infoB b') with
                                    | error _ => rfl
                                    | ok b₂' => exact ih.defeqCore d false a' b₂' ha' (hwRes b₂' (hwEq.trans hw))
                                  · (rw [if_neg hgt2] <;> try rw [if_neg hgt2])
                                    exact ih.defeq d false (applyUnfoldInfo infoA a') (applyUnfoldInfo infoB b') ha₂ hb₂
            try dsimp only
            cases hsm : sameHeadMatchFO a' b' with
            | none => exact hafterSH
            | fvarEq as bs =>
              try dsimp only
              rw [hsm] at hsh
              rw [ih.defEqList d as bs hsh.1 hsh.2]
              cases defEqListFastP ctx.prim fuel (mkTrieOfEnv env) 0 d as bs with
              | error _ => rfl
              | ok bsh =>
                try dsimp only
                cases bsh with
                | true => rfl
                | false => exact hafterSH
            | constEq us us' as bs =>
              try dsimp only
              rw [hsm] at hsh
              cases Level.isEquivListPure fuel us us' with
              | none => exact hafterSH
              | some blv =>
                try dsimp only
                cases blv with
                | false => exact hafterSH
                | true =>
                  try dsimp only
                  rw [ih.defEqList d as bs hsh.1 hsh.2]
                  cases defEqListFastP ctx.prim fuel (mkTrieOfEnv env) 0 d as bs with
                  | error _ => rfl
                  | ok bsh =>
                    try dsimp only
                    cases bsh with
                    | true => rfl
                    | false => exact hafterSH
      whnfCore := fun d e he => by
        unfold whnfCoreFinal whnfCoreFastP
        cases e with
        | sort _ | fvar _ _ | forallE _ _ _ | lam _ _ _ | const _ _ | lit _ =>
          exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact he⟩
        | letE _ _ _ _ | bvar _ =>
          exact ⟨rfl, fun _ h => nomatch h⟩
        | app f a =>
          try dsimp only
          by_cases hreb : Nat.blt (clampDepthFO d (.app f a)) d = true
          · simp only [hreb, ↓reduceIte]
            obtain ⟨hwEq, hwRes⟩ := ih.whnfCore (clampDepthFO d (.app f a)) (.app f a) he
            rw [hwEq]
            refine ⟨by close_at0, fun out hout => ?_⟩
            cases hw : whnfCoreFastP ctx.prim fuel (mkTrieOfEnv env) 0 (clampDepthFO d (.app f a)) (.app f a) with
            | error _ => (try simp only [hw] at hout); exact nomatch hout
            | ok o =>
              try dsimp only
              try simp only [hw] at hout
              split at hout
              · obtain rfl := SilentM.ok.inj hout; exact hwRes o (hwEq.trans hw)
              · exact nomatch hout
          · simp only [hreb, Bool.false_eq_true, ↓reduceIte]; try dsimp only
            have hsp := collectAppSpineAcc_app_singleton f a
            have hfnRes : (collectAppSpineAcc f [a]).fn.constsResolve env = true := by
              rw [hsp.1]; exact constsResolve_getAppFn he
            have hargsRes : ∀ x ∈ (collectAppSpineAcc f [a]).args, x.constsResolve env = true := by
              rw [hsp.2]; exact constsResolve_getAppArgs he
            cases hfn : (collectAppSpineAcc f [a]).fn with
            | lam ty body mb =>
              try dsimp only
              rw [hfn] at hfnRes
              exact ih.whnfBetaSpine d (.lam ty body mb) [] _ hfnRes rfl (fun _ hx => nomatch hx) hargsRes
            | const n us =>
              try dsimp only
              rw [hfn] at hfnRes
              rw [recArityFinal_eq hfa hfnRes]
              cases hra : recArityIdx (mkTrieOfEnv env) 0 n us (collectAppSpineAcc f [a]).args.length with
              | none => exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact he⟩
              | some need =>
                try dsimp only
                have hrecRes : (if Nat.beq (collectAppSpineAcc f [a]).args.length need then
                    Expr.app f a
                  else Expr.mkAppN (.const n us) ((collectAppSpineAcc f [a]).args.take need)).constsResolve env = true := by
                  split
                  · exact he
                  · exact constsResolve_mkAppN _ _ hfnRes (take_constsResolve need hargsRes)
                obtain ⟨hiEq, hiRes⟩ := ih.iotaRec d _ hrecRes
                try dsimp only
                rw [hiEq]
                cases hi : iotaRecFastP ctx.prim fuel (mkTrieOfEnv env) 0 d _ with
                | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                | ok opt =>
                  try dsimp only
                  cases opt with
                  | none => exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact he⟩
                  | some r =>
                    try dsimp only
                    have hrRes := hiRes r (hiEq.trans hi)
                    by_cases hlen : Nat.beq (collectAppSpineAcc f [a]).args.length need = true
                    · (rw [if_pos hlen] <;> try rw [if_pos hlen])
                      exact ih.whnfCore d r hrRes
                    · (rw [if_neg hlen] <;> try rw [if_neg hlen])
                      exact ih.whnfCore d _ (constsResolve_mkAppN _ _ hrRes (drop_constsResolve need hargsRes))
            | proj sn i pe =>
              try dsimp only
              rw [hfn] at hfnRes
              obtain ⟨hwEq, hwRes⟩ := ih.whnfCore d (.proj sn i pe) hfnRes
              rw [hwEq]
              cases hw : whnfCoreFastP ctx.prim fuel (mkTrieOfEnv env) 0 d (.proj sn i pe) with
              | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
              | ok fn' =>
                try dsimp only
                have hfn'Res := hwRes fn' (hwEq.trans hw)
                have hclRes := classifyProjHeadFO_res hfn'Res hargsRes
                cases hcl : classifyProjHeadFO fn' (collectAppSpineAcc f [a]).args with
                | stuck =>
                  try dsimp only
                  exact ⟨rfl, fun out h => by
                    obtain rfl := SilentM.ok.inj h
                    exact constsResolve_mkAppN _ _ hfn'Res hargsRes⟩
                | beta lamFn bArgs =>
                  try dsimp only
                  rw [hcl] at hclRes
                  exact ih.whnfBetaSpine d lamFn [] bArgs hclRes.1 rfl (fun _ hx => nomatch hx) hclRes.2
                | constSpine n us cArgs =>
                  try dsimp only
                  rw [hcl] at hclRes
                  rw [recArityFinal_eq hfa hclRes.1]
                  cases hra : recArityIdx (mkTrieOfEnv env) 0 n us cArgs.length with
                  | none =>
                    try dsimp only
                    exact ⟨rfl, fun out h => by
                      obtain rfl := SilentM.ok.inj h
                      exact constsResolve_mkAppN _ _ hfn'Res hargsRes⟩
                  | some need =>
                    try dsimp only
                    have hrecRes := constsResolve_mkAppN (cArgs.take need) (.const n us)
                      hclRes.1 (take_constsResolve need hclRes.2)
                    obtain ⟨hiEq, hiRes⟩ := ih.iotaRec d _ hrecRes
                    rw [hiEq]
                    cases hi : iotaRecFastP ctx.prim fuel (mkTrieOfEnv env) 0 d _ with
                    | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                    | ok opt =>
                      try dsimp only
                      cases opt with
                      | none =>
                        try dsimp only
                        exact ⟨rfl, fun out h => by
                          obtain rfl := SilentM.ok.inj h
                          exact constsResolve_mkAppN _ _ hfn'Res hargsRes⟩
                      | some r =>
                        try dsimp only
                        have hrRes := hiRes r (hiEq.trans hi)
                        exact ih.whnfCore d _ (constsResolve_mkAppN _ _ hrRes (drop_constsResolve need hclRes.2))
            | fvar _ _ | sort _ | forallE _ _ _ | lit _ | app _ _ =>
              try dsimp only
              exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact he⟩
            | letE _ _ _ _ | bvar _ =>
              exact ⟨rfl, fun _ h => nomatch h⟩
        | proj sn i pe =>
          try dsimp only
          simp only [Expr.constsResolve, Bool.and_eq_true] at he
          by_cases hreb : Nat.blt (clampDepthFO d (.proj sn i pe)) d = true
          · simp only [hreb, ↓reduceIte]
            have he' : (Expr.proj sn i pe).constsResolve env = true := by
              simp only [Expr.constsResolve, Bool.and_eq_true]; exact he
            obtain ⟨hwEq, hwRes⟩ := ih.whnfCore (clampDepthFO d (.proj sn i pe)) (.proj sn i pe) he'
            rw [hwEq]
            refine ⟨by close_at0, fun out hout => ?_⟩
            cases hw : whnfCoreFastP ctx.prim fuel (mkTrieOfEnv env) 0 (clampDepthFO d (.proj sn i pe)) (.proj sn i pe) with
            | error _ => (try simp only [hw] at hout); exact nomatch hout
            | ok o =>
              try dsimp only
              try simp only [hw] at hout
              split at hout
              · obtain rfl := SilentM.ok.inj hout; exact hwRes o (hwEq.trans hw)
              · exact nomatch hout
          · simp only [hreb, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨hwEq, hwRes⟩ := ih.whnf d pe he.2
            rw [hwEq]
            cases hw : whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d pe with
            | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
            | ok e₀ =>
              try dsimp only
              have he₀ := hwRes e₀ (hwEq.trans hw)
              let projF (e₁ : Expr md) : SilentM md (Expr md) :=
                match finalFindProj? ctx.trie sn i with
                | none => .ok (.proj sn i e₀)
                | some entry =>
                  let sp := collectAppSpineAcc e₁ []
                  match exprAsConst? sp.fn with
                  | none => .ok (.proj sn i e₀)
                  | some hd =>
                    if keyEqFO hd.name entry.ctor && i < entry.numFields &&
                        Nat.beq sp.args.length (entry.numParams + entry.numFields) &&
                        Nat.beq hd.levels.length entry.levelParams.length &&
                        entry.fireOkPure fuel hd.levels then
                      match finalFind? ctx.trie hd.name with
                      | none => .ok (.proj sn i e₀)
                      | some ci =>
                        match ciAsCtorInfo? ci with
                        | none => .ok (.proj sn i e₀)
                        | some cp =>
                          match iotaCertsSpineFinal fuel ctx d true
                              (exprInstLevelParamsFO cp.cv.levelParams hd.levels cp.cv.type) []
                              sp.args with
                          | .error _ => .error ()
                          | .ok okic =>
                            match okic with
                            | true =>
                              whnfCoreFinal fuel ctx d
                                (sp.args.getD (entry.numParams + i) (.bvar 0))
                            | false => .ok (.proj sn i e₀)
                    else .ok (.proj sn i e₀)
              let projS (e₁ : Expr md) : SilentM md (Expr md) :=
                match indexedFindProj? (mkTrieOfEnv env) 0 sn i with
                | none => .ok (.proj sn i e₀)
                | some entry =>
                  let sp := collectAppSpineAcc e₁ []
                  match exprAsConst? sp.fn with
                  | none => .ok (.proj sn i e₀)
                  | some hd =>
                    if keyEqFO hd.name entry.ctor && i < entry.numFields &&
                        Nat.beq sp.args.length (entry.numParams + entry.numFields) &&
                        Nat.beq hd.levels.length entry.levelParams.length &&
                        entry.fireOkPure fuel hd.levels then
                      match indexedFind? (mkTrieOfEnv env) 0 hd.name with
                      | none => .ok (.proj sn i e₀)
                      | some ci =>
                        match ciAsCtorInfo? ci with
                        | none => .ok (.proj sn i e₀)
                        | some cp =>
                          match iotaCertsSpineFastP ctx.prim fuel (mkTrieOfEnv env) 0 d true
                              (exprInstLevelParamsFO cp.cv.levelParams hd.levels cp.cv.type) []
                              sp.args with
                          | .error _ => .error ()
                          | .ok okic =>
                            match okic with
                            | true =>
                              whnfCoreFastP ctx.prim fuel (mkTrieOfEnv env) 0 d
                                (sp.args.getD (entry.numParams + i) (.bvar 0))
                            | false => .ok (.proj sn i e₀)
                    else .ok (.proj sn i e₀)
              have hprojCont : ∀ (e₁ : Expr md), e₁.constsResolve env = true →
                  projF e₁ = projS e₁ ∧
                  ∀ out, projF e₁ = .ok out → out.constsResolve env = true := by
                intro e₁ he₁
                dsimp only [projF, projS]
                rw [hfa.findProj he.1, EnvAgree.findProj?_eq hag]
                cases env.findProj? sn i with
                | none =>
                  try dsimp only
                  exact ⟨rfl, fun out h => by
                    obtain rfl := SilentM.ok.inj h
                    simp only [Expr.constsResolve, Bool.and_eq_true]; exact ⟨he.1, he₀⟩⟩
                | some entry =>
                  try dsimp only
                  have hsp := collectAppSpineAcc_eq e₁ []
                  have hfnRes : (collectAppSpineAcc e₁ []).fn.constsResolve env = true := by
                    rw [hsp.1]; exact constsResolve_getAppFn he₁
                  have hargsRes : ∀ x ∈ (collectAppSpineAcc e₁ []).args, x.constsResolve env = true := by
                    rw [hsp.2, List.append_nil]; exact constsResolve_getAppArgs he₁
                  cases hfn : (collectAppSpineAcc e₁ []).fn with
                  | const cn cus =>
                    try dsimp only
                    rw [hfn] at hfnRes
                    dsimp only [exprAsConst?]
                    by_cases hcond : (keyEqFO cn entry.ctor && i < entry.numFields &&
                        Nat.beq (collectAppSpineAcc e₁ []).args.length (entry.numParams + entry.numFields) &&
                        Nat.beq cus.length entry.levelParams.length &&
                        entry.fireOkPure fuel cus) = true
                    · (rw [if_pos hcond] <;> try rw [if_pos hcond])
                      rw [hfa.find_of_isSome hfnRes, hag cn]
                      cases hf : env.find? cn with
                      | none =>
                        try dsimp only
                        exact ⟨rfl, fun out h => by
                          obtain rfl := SilentM.ok.inj h
                          simp only [Expr.constsResolve, Bool.and_eq_true]; exact ⟨he.1, he₀⟩⟩
                      | some cic =>
                        try dsimp only
                        cases cic with
                        | ctorInfo cvC nP nF =>
                          dsimp only [ciAsCtorInfo?]
                          have hctRes : (exprInstLevelParamsFO cvC.levelParams cus cvC.type).constsResolve env = true := by
                            rw [exprInstLevelParamsFO_eq]
                            exact constsResolve_const_type hwf hf cus
                          rw [ih.iotaCertsSpine d true _ [] _ hctRes rfl (fun _ hx => nomatch hx) hargsRes]
                          cases iotaCertsSpineFastP ctx.prim fuel (mkTrieOfEnv env) 0 d true _ [] _ with
                          | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                          | ok okic =>
                            try dsimp only
                            cases okic with
                            | true => exact ih.whnfCore d _ (getD_constsResolve (entry.numParams + i) hargsRes)
                            | false =>
                              try dsimp only
                              exact ⟨rfl, fun out h => by
                                obtain rfl := SilentM.ok.inj h
                                simp only [Expr.constsResolve, Bool.and_eq_true]; exact ⟨he.1, he₀⟩⟩
                        | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | recInfo _ _ _ _
                        | projInfo _ =>
                          dsimp only [ciAsCtorInfo?]
                          exact ⟨rfl, fun out h => by
                            obtain rfl := SilentM.ok.inj h
                            simp only [Expr.constsResolve, Bool.and_eq_true]; exact ⟨he.1, he₀⟩⟩
                    · (rw [if_neg hcond] <;> try rw [if_neg hcond])
                      exact ⟨rfl, fun out h => by
                        obtain rfl := SilentM.ok.inj h
                        simp only [Expr.constsResolve, Bool.and_eq_true]; exact ⟨he.1, he₀⟩⟩
                  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
                  | lit _ | proj _ _ _ =>
                    dsimp only [exprAsConst?]
                    exact ⟨rfl, fun out h => by
                      obtain rfl := SilentM.ok.inj h
                      simp only [Expr.constsResolve, Bool.and_eq_true]; exact ⟨he.1, he₀⟩⟩
              cases exprAsStrLit? e₀ with
              | none => exact hprojCont e₀ he₀
              | some s =>
                try dsimp only
                rw [hstrE]
                by_cases hs : strLitSupportedIdx (mkTrieOfEnv env) 0 = true
                · (rw [if_pos hs] <;> try rw [if_pos hs])
                  have hsc : (strLitToConstructorFO (md := md) s).constsResolve env = true := by
                    rw [strLitToConstructorFO_eq]
                    exact constsResolve_strLitToConstructor ((strLitSupportedIdx_eq hag).symm.trans hs) s
                  obtain ⟨hw1Eq, hw1Res⟩ := ih.whnf d _ hsc
                  rw [hw1Eq]
                  cases hw1 : whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d (strLitToConstructorFO s) with
                  | error _ => (try dsimp only); exact ⟨rfl, fun _ h => nomatch h⟩
                  | ok e₁ => (try dsimp only); exact hprojCont e₁ (hw1Res e₁ (hw1Eq.trans hw1))
                · (rw [if_neg hs] <;> try rw [if_neg hs])
                  exact hprojCont e₀ he₀
      inferIO := fun d e he => by
        unfold inferIOFinal inferIOFastP
        cases e with
        | bvar _ | letE _ _ _ _ => exact ⟨rfl, fun _ h => nomatch h⟩
        | fvar idx ty =>
          try dsimp only
          by_cases hlt : idx < d
          · (rw [if_pos hlt] <;> try rw [if_pos hlt])
            exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact he⟩
          · (rw [if_neg hlt] <;> try rw [if_neg hlt])
            exact ⟨rfl, fun _ h => nomatch h⟩
        | sort u =>
          exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; rfl⟩
        | const n us =>
          try dsimp only
          rw [hfa.find_of_isSome he, hag n]
          cases hf : env.find? n with
          | none => exact ⟨rfl, fun _ h => nomatch h⟩
          | some ci =>
            try dsimp only
            by_cases ht : ci.isTowerEntry = true
            · (rw [if_pos ht] <;> try rw [if_pos ht]); exact ⟨rfl, fun _ h => nomatch h⟩
            · (rw [if_neg ht] <;> try rw [if_neg ht])
              by_cases hlen : Nat.beq us.length ci.toConstantVal.levelParams.length = true
              · (rw [if_pos hlen] <;> try rw [if_pos hlen])
                refine ⟨by close_at0, fun out h => ?_⟩
                obtain rfl := SilentM.ok.inj h
                rw [exprInstLevelParamsFO_eq]
                exact constsResolve_const_type hwf hf us
              · (rw [if_neg hlen] <;> try rw [if_neg hlen]); exact ⟨rfl, fun _ h => nomatch h⟩
        | lit l =>
          try dsimp only
          cases l with
          | natVal _ =>
            try dsimp only
            rw [hnatE]
            by_cases hn : natLitSupportedIdx (mkTrieOfEnv env) 0 = true
            · (rw [if_pos hn] <;> try rw [if_pos hn])
              refine ⟨by close_at0, fun out h => ?_⟩
              obtain rfl := SilentM.ok.inj h
              exact (constsResolve_natLit_of_supported ((natLitSupportedIdx_eq hag).symm.trans hn)).1
            · (rw [if_neg hn] <;> try rw [if_neg hn]); exact ⟨rfl, fun _ h => nomatch h⟩
          | strVal _ =>
            try dsimp only
            rw [hstrE]
            by_cases hs : strLitSupportedIdx (mkTrieOfEnv env) 0 = true
            · (rw [if_pos hs] <;> try rw [if_pos hs])
              refine ⟨by close_at0, fun out h => ?_⟩
              obtain rfl := SilentM.ok.inj h
              exact (constsResolve_strLit_of_supported ((strLitSupportedIdx_eq hag).symm.trans hs)).2.1
            · (rw [if_neg hs] <;> try rw [if_neg hs]); exact ⟨rfl, fun _ h => nomatch h⟩
        | app f a =>
          try dsimp only
          by_cases hreb : Nat.blt (clampDepthFO d (.app f a)) d = true
          · simp only [hreb, ↓reduceIte]
            obtain ⟨hiEq, hiRes⟩ := ih.inferIO (clampDepthFO d (.app f a)) (.app f a) he
            rw [hiEq]
            refine ⟨by close_at0, fun out hout => ?_⟩
            cases hi : inferIOFastP ctx.prim fuel (mkTrieOfEnv env) 0 (clampDepthFO d (.app f a)) (.app f a) with
            | error _ => (try simp only [hi] at hout); exact nomatch hout
            | ok o =>
              try dsimp only
              try simp only [hi] at hout
              split at hout
              · obtain rfl := SilentM.ok.inj hout; exact hiRes o (hiEq.trans hi)
              · exact nomatch hout
          · simp only [hreb, Bool.false_eq_true, ↓reduceIte]; try dsimp only
            have hsp := collectAppSpineAcc_app_singleton f a
            have hfnRes : (collectAppSpineAcc f [a]).fn.constsResolve env = true := by
              rw [hsp.1]; exact constsResolve_getAppFn he
            have hargsRes : ∀ x ∈ (collectAppSpineAcc f [a]).args, x.constsResolve env = true := by
              rw [hsp.2]; exact constsResolve_getAppArgs he
            obtain ⟨hiEq, hiRes⟩ := ih.inferIO d _ hfnRes
            rw [hiEq]
            cases hi : inferIOFastP ctx.prim fuel (mkTrieOfEnv env) 0 d _ with
            | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
            | ok fnTy =>
              try dsimp only
              exact ih.inferIOAppSpine d fnTy [] _ (hiRes fnTy (hiEq.trans hi)) rfl
                (fun _ hx => nomatch hx) hargsRes
        | forallE ty body mb =>
          try dsimp only
          by_cases hreb : Nat.blt (clampDepthFO d (.forallE ty body mb)) d = true
          · simp only [hreb, ↓reduceIte]
            obtain ⟨hiEq, hiRes⟩ := ih.inferIO (clampDepthFO d (.forallE ty body mb)) (.forallE ty body mb) he
            rw [hiEq]
            refine ⟨by close_at0, fun out hout => ?_⟩
            cases hi : inferIOFastP ctx.prim fuel (mkTrieOfEnv env) 0 (clampDepthFO d (.forallE ty body mb)) (.forallE ty body mb) with
            | error _ => (try simp only [hi] at hout); exact nomatch hout
            | ok o =>
              try dsimp only
              try simp only [hi] at hout
              split at hout
              · obtain rfl := SilentM.ok.inj hout; exact hiRes o (hiEq.trans hi)
              · exact nomatch hout
          · simp only [hreb, Bool.false_eq_true, ↓reduceIte]
            simp only [Expr.constsResolve, Bool.and_eq_true] at he
            obtain ⟨htEq, htRes⟩ := ih.inferIO d ty he.1
            rw [htEq]
            cases ht : inferIOFastP ctx.prim fuel (mkTrieOfEnv env) 0 d ty with
            | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
            | ok sty =>
              try dsimp only
              obtain ⟨hwtEq, _⟩ := ih.whnf d sty (htRes sty (htEq.trans ht))
              rw [hwtEq]
              cases hwt : whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d sty with
              | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
              | ok wty =>
                try dsimp only
                cases exprAsSort? wty with
                | none => exact ⟨rfl, fun _ h => nomatch h⟩
                | some u =>
                  try dsimp only
                  have hsc' : allBVarClosedFO [Expr.fvar d ty] = true := by
                    simp [allBVarClosedFO, bvarBoundFO, exprMetaFO]
                  have hs' : ∀ x ∈ [Expr.fvar d ty], x.constsResolve env = true := by
                    intro x hx; rw [List.mem_singleton.mp hx]; exact he.1
                  rw [ih.inferIOForallTele (d + 1) body [Expr.fvar d ty] he.2 hsc' hs']
                  refine ⟨by close_at0, fun out hout => ?_⟩
                  cases hft : inferIOForallTeleFastP ctx.prim fuel (mkTrieOfEnv env) 0 (d + 1) body [Expr.fvar d ty] with
                  | error _ => (try simp only [hft] at hout); exact nomatch hout
                  | ok v =>
                    try dsimp only
                    try simp only [hft] at hout
                    split at hout
                    · obtain rfl := SilentM.ok.inj hout; rfl
                    · exact nomatch hout
        | lam ty body mb =>
          try dsimp only
          by_cases hreb : Nat.blt (clampDepthWithFO d (exprMetaFO (.lam ty body mb)).fvarBound (.lam ty body mb)) d = true
          · simp only [hreb, ↓reduceIte]
            obtain ⟨hiEq, hiRes⟩ := ih.inferIO (clampDepthWithFO d (exprMetaFO (.lam ty body mb)).fvarBound (.lam ty body mb)) (.lam ty body mb) he
            rw [hiEq]
            refine ⟨by close_at0, fun out hout => ?_⟩
            cases hi : inferIOFastP ctx.prim fuel (mkTrieOfEnv env) 0 (clampDepthWithFO d (exprMetaFO (.lam ty body mb)).fvarBound (.lam ty body mb)) (.lam ty body mb) with
            | error _ => (try simp only [hi] at hout); exact nomatch hout
            | ok o =>
              try dsimp only
              try simp only [hi] at hout
              split at hout
              · obtain rfl := SilentM.ok.inj hout; exact hiRes o (hiEq.trans hi)
              · exact nomatch hout
          · simp only [hreb, Bool.false_eq_true, ↓reduceIte]
            by_cases htele : (Nat.beq (exprMetaFO (.lam ty body mb)).bvarBound 0 &&
                Nat.ble (exprMetaFO (.lam ty body mb)).fvarBound d) = true
            · simp only [htele, ↓reduceIte]
              exact ih.inferIOLamTele d 0 (.lam ty body mb) [] he rfl (fun _ hx => nomatch hx)
            · simp only [htele, Bool.false_eq_true, ↓reduceIte]
              simp only [Expr.constsResolve, Bool.and_eq_true] at he
              have hbodyRes : (instantiate1FO body (.fvar d ty) 0).constsResolve env = true := by
                rw [instantiate1FO_eq]
                exact Expr.constsResolve_instantiate1_gen (v := .fvar d ty) he.1 0 he.2
              obtain ⟨hbEq, hbRes⟩ := ih.inferIO (d + 1) _ hbodyRes
              rw [hbEq]
              cases hb : inferIOFastP ctx.prim fuel (mkTrieOfEnv env) 0 (d + 1) _ with
              | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
              | ok bt =>
                try dsimp only
                have hbtRes := hbRes bt (hbEq.trans hb)
                have hresF : (Expr.forallE ty (abstract1FO bt d 0) mb).constsResolve env = true := by
                  simp only [Expr.constsResolve, Bool.and_eq_true, abstract1FO_eq]
                  exact ⟨he.1, constsResolve_abstract1 d bt 0 hbtRes⟩
                cases body.lamPw with
                | some pwI =>
                  try dsimp only
                  by_cases hpw : pwEqFO mb.pw pwI = true
                  · (rw [if_pos hpw] <;> try rw [if_pos hpw])
                    exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hresF⟩
                  · (rw [if_neg hpw] <;> try rw [if_neg hpw]); exact ⟨rfl, fun _ h => nomatch h⟩
                | none =>
                  try dsimp only
                  obtain ⟨hbttEq, hbttRes⟩ := ih.inferIO (d + 1) bt hbtRes
                  rw [hbttEq]
                  cases hbtt : inferIOFastP ctx.prim fuel (mkTrieOfEnv env) 0 (d + 1) bt with
                  | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                  | ok btt =>
                    try dsimp only
                    obtain ⟨hwbEq, _⟩ := ih.whnf (d + 1) btt (hbttRes btt (hbttEq.trans hbtt))
                    rw [hwbEq]
                    cases hwb : whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 (d + 1) btt with
                    | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                    | ok wb =>
                      try dsimp only
                      cases exprAsSort? wb with
                      | none => exact ⟨rfl, fun _ h => nomatch h⟩
                      | some vb =>
                        try dsimp only
                        by_cases hpw : pwEqFO (Level.zeronessOf vb) mb.pw = true
                        · (rw [if_pos hpw] <;> try rw [if_pos hpw])
                          exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hresF⟩
                        · (rw [if_neg hpw] <;> try rw [if_neg hpw]); exact ⟨rfl, fun _ h => nomatch h⟩
        | proj sn i sub =>
          try dsimp only
          by_cases hreb : Nat.blt (clampDepthFO d (.proj sn i sub)) d = true
          · simp only [hreb, ↓reduceIte]
            obtain ⟨hiEq, hiRes⟩ := ih.inferIO (clampDepthFO d (.proj sn i sub)) (.proj sn i sub) he
            rw [hiEq]
            refine ⟨by close_at0, fun out hout => ?_⟩
            cases hi : inferIOFastP ctx.prim fuel (mkTrieOfEnv env) 0 (clampDepthFO d (.proj sn i sub)) (.proj sn i sub) with
            | error _ => (try simp only [hi] at hout); exact nomatch hout
            | ok o =>
              try dsimp only
              try simp only [hi] at hout
              split at hout
              · obtain rfl := SilentM.ok.inj hout; exact hiRes o (hiEq.trans hi)
              · exact nomatch hout
          · simp only [hreb, Bool.false_eq_true, ↓reduceIte]
            simp only [Expr.constsResolve, Bool.and_eq_true] at he
            obtain ⟨hiEq, hiRes⟩ := ih.inferIO d sub he.2
            rw [hiEq]
            cases hi : inferIOFastP ctx.prim fuel (mkTrieOfEnv env) 0 d sub with
            | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
            | ok ty =>
              try dsimp only
              obtain ⟨hwEq, hwRes⟩ := ih.whnf d ty (hiRes ty (hiEq.trans hi))
              rw [hwEq]
              cases hw : whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d ty with
              | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
              | ok wt =>
                try dsimp only
                have hwtRes := hwRes wt (hwEq.trans hw)
                have hsp := collectAppSpineAcc_eq wt []
                have hfnRes : (collectAppSpineAcc wt []).fn.constsResolve env = true := by
                  rw [hsp.1]; exact constsResolve_getAppFn hwtRes
                have hargsRes : ∀ x ∈ (collectAppSpineAcc wt []).args, x.constsResolve env = true := by
                  rw [hsp.2, List.append_nil]; exact constsResolve_getAppArgs hwtRes
                try dsimp only
                cases hfn : (collectAppSpineAcc wt []).fn with
                | const T us =>
                  try dsimp only
                  rw [hfn] at hfnRes
                  dsimp only [exprAsConst?]
                  rw [hfa.findProj hfnRes, EnvAgree.findProj?_eq hag]
                  cases hfp : env.findProj? T i with
                  | none => exact ⟨rfl, fun _ h => nomatch h⟩
                  | some entry =>
                    try dsimp only
                    by_cases hcond : (keyEqFO T sn &&
                        Nat.beq (collectAppSpineAcc wt []).args.length entry.numParams &&
                        Nat.beq us.length entry.levelParams.length &&
                        entry.fireOkPure fuel us) = true
                    · (rw [if_pos hcond] <;> try rw [if_pos hcond])
                      refine ⟨by close_at0, fun out hout => ?_⟩
                      cases hpe : projEntryTypeAtClosedFO? entry us (collectAppSpineAcc wt []).args sub with
                      | none => (try simp only [hpe] at hout); exact nomatch hout
                      | some r =>
                        try dsimp only
                        try simp only [hpe] at hout
                        obtain rfl := SilentM.ok.inj hout
                        rw [projEntryTypeAtClosedFO?_eq_some hpe]
                        exact constsResolve_projEntry_typeAt hwf hfp us _ sub hargsRes he.2
                    · (rw [if_neg hcond] <;> try rw [if_neg hcond]); exact ⟨rfl, fun _ h => nomatch h⟩
                | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
                | lit _ | proj _ _ _ => dsimp only [exprAsConst?]; exact ⟨rfl, fun _ h => nomatch h⟩
      structUnitCert := fun d a b ha hb => by
        unfold structUnitCertFinal structUnitCertFastP
        obtain ⟨hiaEq, hiaRes⟩ := ih.inferIO d a ha
        rw [hiaEq]
        cases hia : inferIOFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a with
        | error _ => rfl
        | ok ta =>
          try dsimp only
          obtain ⟨hwaEq, hwaRes⟩ := ih.whnf d ta (hiaRes ta (hiaEq.trans hia))
          rw [hwaEq]
          cases hwa : whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d ta with
          | error _ => rfl
          | ok wta =>
            try dsimp only
            have hwtaRes := hwaRes wta (hwaEq.trans hwa)
            rw [structUnitHeadFinal_eq hfa hwtaRes]
            cases hhd : structUnitHeadIdx (mkTrieOfEnv env) 0 wta with
            | none => rfl
            | some h =>
              try dsimp only
              have hmeta : h.cvT.type.constsResolve env = true ∧
                  ∀ x ∈ h.wArgs, x.constsResolve env = true := by
                unfold structUnitHeadIdx at hhd; dsimp only at hhd
                cases hfn : exprAsConst? (collectAppSpineAcc wta []).fn with
                | none => simp only [hfn] at hhd; exact nomatch hhd
                | some hd =>
                  try dsimp only
                  simp only [hfn] at hhd
                  cases hft : indexedFind? (mkTrieOfEnv env) 0 hd.name with
                  | none => simp only [hft] at hhd; exact nomatch hhd
                  | some ciT =>
                    try dsimp only
                    simp only [hft] at hhd
                    cases ciT with
                    | indInfo cvTi capsI =>
                      dsimp only [ciAsIndInfo?] at hhd
                      split at hhd
                      · obtain rfl := Option.some.inj hhd
                        rw [hag] at hft
                        have hsp := collectAppSpineAcc_eq wta []
                        have hwA := constsResolve_getAppArgs hwtaRes
                        rw [← List.append_nil wta.getAppArgs, ← hsp.2] at hwA
                        exact ⟨(hwf _ (List.mem_of_find?_eq_some hft)).2.2.1, hwA⟩
                      · exact nomatch hhd
                    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _
                    | recInfo _ _ _ _ | projInfo _ => exact nomatch hhd
              obtain ⟨hibEq, hibRes⟩ := ih.inferIO d b hb
              rw [hibEq]
              cases hib : inferIOFastP ctx.prim fuel (mkTrieOfEnv env) 0 d b with
              | error _ => rfl
              | ok tb =>
                try dsimp only
                obtain ⟨hwbEq, hwbRes⟩ := ih.whnf d tb (hibRes tb (hibEq.trans hib))
                rw [hwbEq]
                cases hwb : whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d tb with
                | error _ => rfl
                | ok wtb =>
                  try dsimp only
                  rw [ih.defeq d true wta wtb hwtaRes (hwbRes wtb (hwbEq.trans hwb))]
                  cases defeqFastP ctx.prim fuel (mkTrieOfEnv env) 0 d true wta wtb with
                  | error _ => rfl
                  | ok okd =>
                    try dsimp only
                    cases okd with
                    | false => rfl
                    | true =>
                      try dsimp only
                      have hTtyRes : (exprInstLevelParamsFO h.cvT.levelParams h.us' h.cvT.type).constsResolve env = true := by
                        rw [exprInstLevelParamsFO_eq]
                        exact (Expr.constsResolve_instantiateLevelParams _ _).trans hmeta.1
                      exact ih.iotaCertsSpine d false _ [] h.wArgs hTtyRes rfl
                        (fun _ hx => nomatch hx) hmeta.2
      proofIrrel := fun d a b ha hb => by
        unfold proofIrrelFinal proofIrrelFastP
        obtain ⟨hiaEq, hiaRes⟩ := ih.inferIO d a ha
        rw [hiaEq]
        cases hia : inferIOFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a with
        | error _ => rfl
        | ok ta =>
          try dsimp only
          have htaRes := hiaRes ta (hiaEq.trans hia)
          obtain ⟨hwaEq, _⟩ := ih.whnf d ta htaRes
          rw [hwaEq]
          cases hwa : whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d ta with
          | error _ => rfl
          | ok wta =>
            try dsimp only
            rw [isUnitLikeTyFinal_eq hfa wta, isUnitLikeTyIdx_eq hag wta]
            by_cases hu : isUnitLikeTy env wta = true
            · (rw [if_pos hu] <;> try rw [if_pos hu])
              obtain ⟨hibEq, hibRes⟩ := ih.inferIO d b hb
              rw [hibEq]
              cases hib : inferIOFastP ctx.prim fuel (mkTrieOfEnv env) 0 d b with
              | error _ => rfl
              | ok tb =>
                try dsimp only
                obtain ⟨hwbEq, _⟩ := ih.whnf d tb (hibRes tb (hibEq.trans hib))
                rw [hwbEq]
                cases whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d tb with
                | error _ => rfl
                | ok wtb => (try dsimp only); rw [isUnitLikeTyFinal_eq hfa wtb, isUnitLikeTyIdx_eq hag wtb]
            · (rw [if_neg hu] <;> try rw [if_neg hu])
              obtain ⟨hsEq, hsRes⟩ := ih.inferIO d ta htaRes
              rw [hsEq]
              cases hs : inferIOFastP ctx.prim fuel (mkTrieOfEnv env) 0 d ta with
              | error _ => rfl
              | ok tta =>
                try dsimp only
                obtain ⟨hwsEq, _⟩ := ih.whnf d tta (hsRes tta (hsEq.trans hs))
                rw [hwsEq]
                cases whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d tta with
                | error _ => rfl
                | ok wa =>
                  try dsimp only
                  cases exprAsSort? wa with
                  | none => rfl
                  | some uT =>
                    try dsimp only
                    cases liftOptSilent (md := md) (Level.isEquivPure fuel uT .zero) with
                    | error _ => rfl
                    | ok okA =>
                      try dsimp only
                      cases okA with
                      | false => rfl
                      | true =>
                        try dsimp only
                        obtain ⟨hibEq, hibRes⟩ := ih.inferIO d b hb
                        rw [hibEq]
                        cases hib : inferIOFastP ctx.prim fuel (mkTrieOfEnv env) 0 d b with
                        | error _ => rfl
                        | ok tb =>
                          try dsimp only
                          obtain ⟨httbEq, httbRes⟩ := ih.inferIO d tb (hibRes tb (hibEq.trans hib))
                          rw [httbEq]
                          cases httb : inferIOFastP ctx.prim fuel (mkTrieOfEnv env) 0 d tb with
                          | error _ => rfl
                          | ok ttb =>
                            try dsimp only
                            obtain ⟨hwbEq, _⟩ := ih.whnf d ttb (httbRes ttb (httbEq.trans httb))
                            rw [hwbEq]; close_at0
      propIrrel := fun d a b ha hb => by
        unfold propIrrelFinal propIrrelFastP
        rw [notProofFinal_eq hfa hwf ha, notProofIdx_eq hag,
          notProofFinal_eq hfa hwf hb, notProofIdx_eq hag,
          isProofFinal_eq hfa hwf ha, isProofIdx_eq hag,
          isProofFinal_eq hfa hwf hb, isProofIdx_eq hag]
        by_cases hnp : (notProofFast env.find? a || notProofFast env.find? b) = true
        · (rw [if_pos hnp] <;> try rw [if_pos hnp])
        · (rw [if_neg hnp] <;> try rw [if_neg hnp])
          by_cases hip : (isProofFast env.find? a && isProofFast env.find? b) = true
          · (rw [if_pos hip] <;> try rw [if_pos hip])
          · (rw [if_neg hip] <;> try rw [if_neg hip])
            obtain ⟨hiaEq, hiaRes⟩ := ih.inferIO d a ha
            rw [hiaEq]
            cases hia : inferIOFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a with
            | error _ => rfl
            | ok ta =>
              try dsimp only
              have htaRes := hiaRes ta (hiaEq.trans hia)
              obtain ⟨hsEq, hsRes⟩ := ih.inferIO d ta htaRes
              rw [hsEq]
              cases hs : inferIOFastP ctx.prim fuel (mkTrieOfEnv env) 0 d ta with
              | error _ => rfl
              | ok tta =>
                try dsimp only
                obtain ⟨hwsEq, _⟩ := ih.whnf d tta (hsRes tta (hsEq.trans hs))
                rw [hwsEq]
                cases whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d tta with
                | error _ => rfl
                | ok wa =>
                  try dsimp only
                  cases exprAsSort? wa with
                  | none => rfl
                  | some uT =>
                    try dsimp only
                    cases liftOptSilent (md := md) (Level.isEquivPure fuel uT .zero) with
                    | error _ => rfl
                    | ok okA =>
                      try dsimp only
                      cases okA with
                      | false => rfl
                      | true =>
                        try dsimp only
                        obtain ⟨hibEq, hibRes⟩ := ih.inferIO d b hb
                        rw [hibEq]
                        cases hib : inferIOFastP ctx.prim fuel (mkTrieOfEnv env) 0 d b with
                        | error _ => rfl
                        | ok tb =>
                          try dsimp only
                          obtain ⟨httbEq, httbRes⟩ := ih.inferIO d tb (hibRes tb (hibEq.trans hib))
                          rw [httbEq]
                          cases httb : inferIOFastP ctx.prim fuel (mkTrieOfEnv env) 0 d tb with
                          | error _ => rfl
                          | ok ttb =>
                            try dsimp only
                            obtain ⟨hwbEq, _⟩ := ih.whnf d ttb (httbRes ttb (httbEq.trans httb))
                            rw [hwbEq]; close_at0
      stuckIrrel := fun d a b ha hb => by
        unfold stuckIrrelFinal stuckIrrelFastP
        rw [etaCtorShapeFinal_eq hfa ha, etaCtorShapeIdx_eq hag,
          etaCtorShapeFinal_eq hfa hb, etaCtorShapeIdx_eq hag]
        have htail :
            (match structUnitCertFinal fuel ctx d a b with
            | .error _ => SilentM.error ()
            | .ok okU =>
              match okU with
              | true => SilentM.ok true
              | false => proofIrrelFinal fuel ctx d a b) =
            (match structUnitCertFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a b with
            | .error _ => SilentM.error ()
            | .ok okU =>
              match okU with
              | true => SilentM.ok true
              | false => proofIrrelFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a b) := by
          rw [ih.structUnitCert d a b ha hb, ih.proofIrrel d a b ha hb]
          close_at0
        have htryR :
            (let tryEtaR : SilentM md Bool :=
              if etaCtorShape env b then
                match inferIOFinal fuel ctx d a with
                | .error _ => SilentM.error ()
                | .ok ta =>
                  match whnfFinal fuel ctx d ta with
                  | .error _ => SilentM.error ()
                  | .ok wta => structEtaCertWithFinal fuel ctx d b a wta
              else SilentM.ok false
            match tryEtaR with
            | .error _ => SilentM.error ()
            | .ok okR =>
              match okR with
              | true => SilentM.ok true
              | false =>
                match structUnitCertFinal fuel ctx d a b with
                | .error _ => SilentM.error ()
                | .ok okU =>
                  match okU with
                  | true => SilentM.ok true
                  | false => proofIrrelFinal fuel ctx d a b) =
            (let tryEtaR : SilentM md Bool :=
              if etaCtorShape env b then
                match inferIOFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a with
                | .error _ => SilentM.error ()
                | .ok ta =>
                  match whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d ta with
                  | .error _ => SilentM.error ()
                  | .ok wta => structEtaCertWithFastP ctx.prim fuel (mkTrieOfEnv env) 0 d b a wta
              else SilentM.ok false
            match tryEtaR with
            | .error _ => SilentM.error ()
            | .ok okR =>
              match okR with
              | true => SilentM.ok true
              | false =>
                match structUnitCertFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a b with
                | .error _ => SilentM.error ()
                | .ok okU =>
                  match okU with
                  | true => SilentM.ok true
                  | false => proofIrrelFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a b) := by
          try dsimp only
          by_cases hcb : etaCtorShape env b = true
          · (rw [if_pos hcb] <;> try rw [if_pos hcb])
            obtain ⟨hiaEq, hiaRes⟩ := ih.inferIO d a ha
            rw [hiaEq]
            cases hia : inferIOFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a with
            | error _ => rfl
            | ok ta =>
              try dsimp only
              obtain ⟨hwaEq, hwaRes⟩ := ih.whnf d ta (hiaRes ta (hiaEq.trans hia))
              rw [hwaEq]
              cases hwa : whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d ta with
              | error _ => rfl
              | ok wta =>
                try dsimp only
                rw [ih.structEtaCertWith d b a wta hb ha (hwaRes wta (hwaEq.trans hwa))]
                cases structEtaCertWithFastP ctx.prim fuel (mkTrieOfEnv env) 0 d b a wta with
                | error _ => rfl
                | ok okR =>
                  try dsimp only
                  cases okR with
                  | true => rfl
                  | false => exact htail
          · (rw [if_neg hcb] <;> try rw [if_neg hcb])
            exact htail
        try dsimp only
        by_cases hca : etaCtorShape env a = true
        · (rw [if_pos hca] <;> try rw [if_pos hca])
          obtain ⟨hibEq, hibRes⟩ := ih.inferIO d b hb
          rw [hibEq]
          cases hib : inferIOFastP ctx.prim fuel (mkTrieOfEnv env) 0 d b with
          | error _ => rfl
          | ok tb =>
            try dsimp only
            obtain ⟨hwbEq, hwbRes⟩ := ih.whnf d tb (hibRes tb (hibEq.trans hib))
            rw [hwbEq]
            cases hwb : whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d tb with
            | error _ => rfl
            | ok wtb =>
              try dsimp only
              rw [ih.structEtaCertWith d a b wtb ha hb (hwbRes wtb (hwbEq.trans hwb))]
              cases structEtaCertWithFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a b wtb with
              | error _ => rfl
              | ok okL =>
                try dsimp only
                cases okL with
                | true => rfl
                | false => exact htryR
        · (rw [if_neg hca] <;> try rw [if_neg hca])
          exact htryR
      defeqStuck := fun d a b ha hb => by
        unfold defeqStuckFinal defeqStuckFastP
        have hcs := classifyStuckFO_res ha hb
        cases hcl : classifyStuckFO a b with
        | okTrue | okFalse | eqLevel _ _ => rfl
        | eqConst us us' =>
          rw [ih.stuckIrrel d a b ha hb]; close_at0
        | defeqPair x y =>
          try dsimp only
          rw [hcl] at hcs
          exact ih.defeq d true x y hcs.1 hcs.2
        | strLitL s =>
          try dsimp only
          rw [hstrE]
          by_cases hs : strLitSupportedIdx (mkTrieOfEnv env) 0 = true
          · (rw [if_pos hs] <;> try rw [if_pos hs])
            have hsc : (strLitToConstructorFO (md := md) s).constsResolve env = true := by
              rw [strLitToConstructorFO_eq]
              exact constsResolve_strLitToConstructor ((strLitSupportedIdx_eq hag).symm.trans hs) s
            exact ih.defeq d true _ b hsc hb
          · (rw [if_neg hs] <;> try rw [if_neg hs])
            exact ih.stuckIrrel d a b ha hb
        | strLitR s =>
          try dsimp only
          rw [hstrE]
          by_cases hs : strLitSupportedIdx (mkTrieOfEnv env) 0 = true
          · (rw [if_pos hs] <;> try rw [if_pos hs])
            have hsc : (strLitToConstructorFO (md := md) s).constsResolve env = true := by
              rw [strLitToConstructorFO_eq]
              exact constsResolve_strLitToConstructor ((strLitSupportedIdx_eq hag).symm.trans hs) s
            exact ih.defeq d true a _ ha hsc
          · (rw [if_neg hs] <;> try rw [if_neg hs])
            exact ih.stuckIrrel d a b ha hb
        | binders isForall ty₁ body₁ m₁ ty₂ body₂ m₂ =>
          try dsimp only
          rw [hcl] at hcs
          have hsc' : allBVarClosedFO [Expr.fvar d ty₂] = true := by
            simp [allBVarClosedFO, bvarBoundFO, exprMetaFO]
          have hs' : ∀ x ∈ [Expr.fvar d ty₂], x.constsResolve env = true := by
            intro x hx; rw [List.mem_singleton.mp hx]; exact hcs.2.2.1
          rw [ih.defeq d true ty₁ ty₂ hcs.1 hcs.2.2.1,
            ih.defeqTele (d + 1) isForall body₁ body₂ [Expr.fvar d ty₂] hcs.2.1 hcs.2.2.2 hsc' hs']
          close_at0
        | appApp fn₁ fn₂ as₁ as₂ =>
          try dsimp only
          rw [hcl] at hcs
          rw [ih.defeq d true fn₁ fn₂ hcs.1 hcs.2.1,
            ih.defEqList d as₁ as₂ hcs.2.2.1 hcs.2.2.2,
            ih.stuckIrrel d a b ha hb]
          close_at0
        | projSub e₁ e₂ =>
          try dsimp only
          rw [hcl] at hcs
          rw [ih.defeq d true e₁ e₂ hcs.1 hcs.2, ih.stuckIrrel d a b ha hb]
          close_at0
        | etaL ty₁ body₁ m₁ =>
          try dsimp only
          rw [hcl] at hcs
          rw [ih.etaCert d ty₁ body₁ m₁ b hcs.1 hcs.2 hb, ih.stuckIrrel d a b ha hb]
          close_at0
        | etaR ty₂ body₂ m₂ =>
          try dsimp only
          rw [hcl] at hcs
          rw [ih.etaCert d ty₂ body₂ m₂ a hcs.1 hcs.2 ha, ih.stuckIrrel d a b ha hb]
          close_at0
        | irrel => exact ih.stuckIrrel d a b ha hb
      whnf := fun d e he => by
        unfold whnfFinal whnfFastP
        cases classifyWhnfKind e with
        | val => exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact he⟩
        | err => exact ⟨rfl, fun _ h => nomatch h⟩
        | constHead =>
          try dsimp only
          by_cases hreb : (!Nat.beq d 0) = true
          · (rw [if_pos hreb] <;> try rw [if_pos hreb])
            obtain ⟨hwEq, hwRes⟩ := ih.whnf 0 e he
            rw [hwEq]
            refine ⟨by close_at0, fun out hout => ?_⟩
            cases hw : whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 0 e with
            | error _ => (try simp only [hw] at hout); exact nomatch hout
            | ok o =>
              try dsimp only
              try simp only [hw] at hout
              split at hout
              · obtain rfl := SilentM.ok.inj hout; exact hwRes o (hwEq.trans hw)
              · exact nomatch hout
          · (rw [if_neg hreb] <;> try rw [if_neg hreb])
            rw [unfoldConstHeadFinal_eq hfa he]
            cases hu : unfoldConstHeadIdx (mkTrieOfEnv env) 0 e with
            | none => exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact he⟩
            | some e₂ =>
              try dsimp only
              have he₂ : e₂.constsResolve env = true := by
                have hud : unfoldDefinition env e = some e₂ := by
                  cases e with
                  | const n us =>
                    try dsimp only
                    unfold unfoldConstHeadIdx at hu; dsimp only at hu; unfold unfoldDefinition
                    dsimp only [Expr.getAppFn, Expr.getAppArgs, Expr.mkAppN]
                    rw [hag n] at hu
                    cases hf : env.find? n with
                    | none => rw [hf] at hu; exact nomatch hu
                    | some ci =>
                      try dsimp only
                      rw [hf] at hu
                      cases ci with
                      | defnInfo cv value _ =>
                        dsimp only at hu
                        by_cases hlen : Nat.beq us.length cv.levelParams.length = true
                        · rw [if_pos hlen] at hu; obtain rfl := Option.some.inj hu
                          have hle := Nat.eq_of_beq_eq_true hlen
                          simp only [hf, hle, ↓reduceIte, exprInstLevelParamsFO_eq]
                        · rw [if_neg hlen] at hu; exact nomatch hu
                      | axiomInfo _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _
                      | projInfo _ => exact nomatch hu
                  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
                  | lit _ | proj _ _ _ => exact nomatch hu
                exact constsResolve_unfoldDefinition hwf he hud
              exact ih.whnf 0 e₂ he₂
        | redex =>
          try dsimp only
          by_cases hreb : Nat.blt (clampDepthFO d e) d = true
          · simp only [hreb, ↓reduceIte]
            obtain ⟨hwEq, hwRes⟩ := ih.whnf (clampDepthFO d e) e he
            rw [hwEq]
            refine ⟨by close_at0, fun out hout => ?_⟩
            cases hw : whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 (clampDepthFO d e) e with
            | error _ => (try simp only [hw] at hout); exact nomatch hout
            | ok o =>
              try dsimp only
              try simp only [hw] at hout
              split at hout
              · obtain rfl := SilentM.ok.inj hout; exact hwRes o (hwEq.trans hw)
              · exact nomatch hout
          · simp only [hreb, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨hwcEq, hwcRes⟩ := ih.whnfCore d e he
            rw [hwcEq]
            cases hwc : whnfCoreFastP ctx.prim fuel (mkTrieOfEnv env) 0 d e with
            | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
            | ok e₁ =>
              try dsimp only
              have he₁ := hwcRes e₁ (hwcEq.trans hwc)
              have hnatStep : (if ctx.prim.any && isPrimRedCandidate ctx.prim e₁ then reducePrimFinal fuel ctx d e₁
                  else if isNatRedCandidate e₁ then reduceNatFinal fuel ctx d e₁ else .ok none) =
                  (if ctx.prim.any && isPrimRedCandidate ctx.prim e₁ then
                    reducePrimFastP ctx.prim fuel (mkTrieOfEnv env) 0 d e₁
                  else if isNatRedCandidate e₁ then
                    reduceNatFastP ctx.prim fuel (mkTrieOfEnv env) 0 d e₁
                  else .ok none) ∧
                  ∀ r, (if ctx.prim.any && isPrimRedCandidate ctx.prim e₁ then reducePrimFinal fuel ctx d e₁
                    else if isNatRedCandidate e₁ then reduceNatFinal fuel ctx d e₁ else .ok none) =
                    .ok (some r) → r.constsResolve env = true := by
                by_cases hp : (ctx.prim.any && isPrimRedCandidate ctx.prim e₁) = true
                · (rw [if_pos hp] <;> try rw [if_pos hp]); exact ih.reducePrim d e₁ he₁
                · (rw [if_neg hp] <;> try rw [if_neg hp])
                  by_cases hcand : isNatRedCandidate e₁ = true
                  · (rw [if_pos hcand] <;> try rw [if_pos hcand]); exact ih.reduceNat d e₁ he₁
                  · (rw [if_neg hcand] <;> try rw [if_neg hcand]); exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩
              try dsimp only
              rw [hnatStep.1]
              cases hnr : (if ctx.prim.any && isPrimRedCandidate ctx.prim e₁ then
                  reducePrimFastP ctx.prim fuel (mkTrieOfEnv env) 0 d e₁
                else if isNatRedCandidate e₁ then
                  reduceNatFastP ctx.prim fuel (mkTrieOfEnv env) 0 d e₁
                else .ok none) with
              | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
              | ok rn =>
                try dsimp only
                cases rn with
                | some e₂ =>
                  try dsimp only
                  exact ih.whnf d e₂ (hnatStep.2 e₂ (hnatStep.1.trans hnr))
                | none =>
                  try dsimp only
                  rw [unfoldDefinitionFinal_eq hfa he₁, unfoldDefinitionIdx_eq hag]
                  cases hu : unfoldDefinition env e₁ with
                  | none => exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact he₁⟩
                  | some e₂ => exact ih.whnf d e₂ (constsResolve_unfoldDefinition hwf he₁ hu)
      iotaCertsSpine := fun d lic ty subsRev args hty hsubsC hsubs hargs => by
        unfold iotaCertsSpineFinal iotaCertsSpineFastP
        cases args with
        | nil => rfl
        | cons arg rest =>
          try dsimp only
          have harg := hargs arg List.mem_cons_self
          have hrest : ∀ a ∈ rest, a.constsResolve env = true :=
            fun a ha => hargs a (List.mem_cons_of_mem arg ha)
          cases ty with
          | forallE dom body mb =>
            try dsimp only
            simp only [Expr.constsResolve, Bool.and_eq_true] at hty
            dsimp only [exprAsForall?]
            by_cases hargC : Nat.beq (bvarBoundFO arg) 0 = true
            · (rw [if_pos hargC] <;> try rw [if_pos hargC])
              have hsc' : allBVarClosedFO (arg :: subsRev) = true := by
                simp only [allBVarClosedFO, Bool.and_eq_true]; exact ⟨hargC, hsubsC⟩
              have hs' : ∀ s ∈ arg :: subsRev, s.constsResolve env = true := by
                intro s hs; rcases List.mem_cons.mp hs with rfl | h1
                · exact harg
                · exact hsubs s h1
              by_cases hskip : (lic && mb.pw.isNever) = true
              · (rw [if_pos hskip] <;> try rw [if_pos hskip])
                exact ih.iotaCertsSpine d lic body (arg :: subsRev) rest hty.2 hsc' hs' hrest
              · (rw [if_neg hskip] <;> try rw [if_neg hskip])
                obtain ⟨hiEq, hiRes⟩ := ih.inferIO d arg harg
                rw [hiEq]
                cases hi : inferIOFastP ctx.prim fuel (mkTrieOfEnv env) 0 d arg with
                | error _ => rfl
                | ok ta =>
                  try dsimp only
                  have hdomR := instantiateListClosedFO_constsResolve hsubsC 0 hty.1 hsubs
                  rw [ih.defeq d true ta _ (hiRes ta (hiEq.trans hi)) hdomR]
                  cases defeqFastP ctx.prim fuel (mkTrieOfEnv env) 0 d true ta _ with
                  | error _ => rfl
                  | ok ok1 =>
                    try dsimp only
                    cases ok1 with
                    | true => exact ih.iotaCertsSpine d lic body (arg :: subsRev) rest hty.2 hsc' hs' hrest
                    | false => rfl
            · (rw [if_neg hargC] <;> try rw [if_neg hargC])
          | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
          | lit _ | proj _ _ _ => rfl
      structEtaProjCerts := fun d T us' targs b lpsT idxs hTin htargs hb => by
        unfold structEtaProjCertsFinal structEtaProjCertsFastP
        cases idxs with
        | nil => rfl
        | cons i rest =>
          try dsimp only
          have hpf := hfa.projFn (j := i) hTin
          rw [← hag (projFnName T i)] at hpf
          unfold recInfoOnly at hpf
          cases hf1 : finalFind? ctx.trie (projFnName T i) with
          | none =>
            try dsimp only
            rw [hf1] at hpf
            cases hf2 : indexedFind? (mkTrieOfEnv env) 0 (projFnName T i) with
            | none => rfl
            | some ci₂ =>
              try dsimp only
              rw [hf2] at hpf
              cases ci₂ with
              | recInfo _ _ _ _ => dsimp only at hpf; exact nomatch hpf
              | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _
              | projInfo _ => rfl
          | some ci₁ =>
            try dsimp only
            rw [hf1] at hpf
            cases ci₁ with
            | recInfo cv1 m1 r1 rs1 =>
              try dsimp only
              cases hf2 : indexedFind? (mkTrieOfEnv env) 0 (projFnName T i) with
              | none => rw [hf2] at hpf; dsimp only at hpf; exact nomatch hpf
              | some ci₂ =>
                try dsimp only
                rw [hf2] at hpf
                cases ci₂ with
                | recInfo cv2 m2 r2 rs2 =>
                  dsimp only at hpf
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := ConstantInfo.recInfo.inj (Option.some.inj hpf)
                  dsimp only [ciAsRecInfo?]
                  have hrpRes : cv1.type.constsResolve env = true := by
                    rw [hag] at hf2
                    exact (hwf _ (List.mem_of_find?_eq_some hf2)).2.2.1
                  have htyR : (exprInstLevelParamsFO cv1.levelParams us' cv1.type).constsResolve env = true := by
                    rw [exprInstLevelParamsFO_eq]
                    exact (Expr.constsResolve_instantiateLevelParams _ _).trans hrpRes
                  have htb : ∀ x ∈ targs ++ [b], x.constsResolve env = true := by
                    intro x hx; rcases List.mem_append.mp hx with h1 | h2
                    · exact htargs x h1
                    · rw [List.mem_singleton.mp h2]; exact hb
                  rw [ih.iotaCertsSpine d false _ [] (targs ++ [b]) htyR rfl (fun _ hx => nomatch hx) htb,
                    ih.structEtaProjCerts d T us' targs b lpsT rest hTin htargs hb]
                  close_at0
                | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _
                | projInfo _ => dsimp only at hpf; exact nomatch hpf
            | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _
            | projInfo _ =>
              dsimp only [ciAsRecInfo?]
              cases hf2 : indexedFind? (mkTrieOfEnv env) 0 (projFnName T i) with
              | none => rfl
              | some ci₂ =>
                try dsimp only
                rw [hf2] at hpf
                cases ci₂ with
                | recInfo _ _ _ _ => dsimp only at hpf; exact nomatch hpf
                | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _
                | projInfo _ => rfl
      etaCert := fun d ty₁ body₁ m₁ b hty₁ hbody₁ hb => by
        unfold etaCertFinal etaCertFastP
        obtain ⟨hiEq, hiRes⟩ := ih.inferIO d b hb
        rw [hiEq]
        cases hi : inferIOFastP ctx.prim fuel (mkTrieOfEnv env) 0 d b with
        | error _ => rfl
        | ok tb =>
          try dsimp only
          obtain ⟨hwEq, hwRes⟩ := ih.whnf d tb (hiRes tb (hiEq.trans hi))
          rw [hwEq]
          cases hw : whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d tb with
          | error _ => rfl
          | ok wtb =>
            try dsimp only
            have hwtbRes := hwRes wtb (hwEq.trans hw)
            cases hfor : exprAsForall? wtb with
            | none => rfl
            | some p =>
              try dsimp only
              have hpTy : p.ty.constsResolve env = true := by
                cases wtb with
                | forallE t0 b0 _ =>
                  try dsimp only
                  obtain rfl := Option.some.inj hfor
                  exact (Bool.and_eq_true _ _ |>.mp hwtbRes).1
                | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
                | lit _ | proj _ _ _ => exact nomatch hfor
              have hbi : (instantiate1FO body₁ (.fvar d ty₁) 0).constsResolve env = true := by
                rw [instantiate1FO_eq]; exact Expr.constsResolve_instantiate1_gen (v := .fvar d ty₁) hty₁ 0 hbody₁
              have happ : (Expr.app b (.fvar d ty₁)).constsResolve env = true := by
                simp only [Expr.constsResolve, Bool.and_eq_true]; exact ⟨hb, hty₁⟩
              rw [ih.defeq d true p.ty ty₁ hpTy hty₁,
                ih.defeq (d + 1) true _ _ hbi happ]
              close_at0
      defEqList := fun d as bs has hbs => by
        unfold defEqListFinal defEqListFastP
        cases as with
        | nil => cases bs <;> rfl
        | cons a as' =>
          try dsimp only
          cases bs with
          | nil => rfl
          | cons b bs' =>
            try dsimp only
            rw [ih.defeq d true a b (has a List.mem_cons_self) (hbs b List.mem_cons_self),
              ih.defEqList d as' bs' (fun x hx => has x (List.mem_cons_of_mem a hx))
                (fun y hy => hbs y (List.mem_cons_of_mem b hy))]
            close_at0
      defeq := fun d r a b ha hb => by
        unfold defeqFinal defeqFastP
        by_cases heq : exprEqFO a b = true
        · (rw [if_pos heq] <;> try rw [if_pos heq])
        · (rw [if_neg heq] <;> try rw [if_neg heq])
          try dsimp only
          by_cases hreb : Nat.blt (clampDepthPairFO d a b) d = true
          · simp only [hreb, ↓reduceIte]
            exact ih.defeq (clampDepthPairFO d a b) r a b ha hb
          · simp only [hreb, Bool.false_eq_true, ↓reduceIte]
            by_cases hbt : (r && exprIsBoolTrueFO b && Nat.beq d 0) = true
            · (rw [if_pos hbt] <;> try rw [if_pos hbt])
              obtain ⟨hwEq, hwRes⟩ := ih.whnf d a ha
              rw [hwEq]
              cases hw : whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a with
              | error _ => rfl
              | ok w =>
                try dsimp only
                by_cases hwt : exprIsBoolTrueFO w = true
                · (rw [if_pos hwt] <;> try rw [if_pos hwt])
                · (rw [if_neg hwt] <;> try rw [if_neg hwt])
                  exact ih.defeqCore d r w b (hwRes w (hwEq.trans hw)) hb
            · (rw [if_neg hbt] <;> try rw [if_neg hbt])
              obtain ⟨hwaEq, hwaRes⟩ := ih.whnfCore d a ha
              rw [hwaEq]
              cases hwa : whnfCoreFastP ctx.prim fuel (mkTrieOfEnv env) 0 d a with
              | error _ => rfl
              | ok a' =>
                try dsimp only
                obtain ⟨hwbEq, hwbRes⟩ := ih.whnfCore d b hb
                rw [hwbEq]
                cases hwb : whnfCoreFastP ctx.prim fuel (mkTrieOfEnv env) 0 d b with
                | error _ => rfl
                | ok b' =>
                  try dsimp only
                  exact ih.defeqCore d r a' b' (hwaRes a' (hwaEq.trans hwa))
                    (hwbRes b' (hwbEq.trans hwb))
      whnfBetaSpine := fun d fn subsRev args hfn hsubsC hsubs hargs => by
        unfold whnfBetaSpineFinal whnfBetaSpineFastP
        cases args with
        | nil =>
          have he' := instantiateListClosedFO_constsResolve hsubsC 0 hfn hsubs
          try dsimp only
          cases exprAsLam? (instantiateListClosedFO fn subsRev 0) with
          | some _ => exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact he'⟩
          | none => exact ih.whnfCore d _ he'
        | cons arg rest =>
          try dsimp only
          have harg := hargs arg List.mem_cons_self
          have hrest : ∀ x ∈ rest, x.constsResolve env = true :=
            fun x hx => hargs x (List.mem_cons_of_mem arg hx)
          have hfnSub := instantiateListClosedFO_constsResolve hsubsC 0 hfn hsubs
          have hmkRes : (Expr.mkAppN (instantiateListClosedFO fn subsRev 0) (arg :: rest)).constsResolve env = true :=
            constsResolve_mkAppN (arg :: rest) _ hfnSub hargs
          cases fn with
          | lam ty body mb =>
            try dsimp only
            simp only [exprAsLam?, Expr.constsResolve, Bool.and_eq_true] at hfn ⊢
            by_cases haC : Nat.beq (bvarBoundFO arg) 0 = true
            · (rw [if_pos haC] <;> try rw [if_pos haC])
              have hsc' : allBVarClosedFO (arg :: subsRev) = true := by
                simp only [allBVarClosedFO, Bool.and_eq_true]; exact ⟨haC, hsubsC⟩
              have hs' : ∀ x ∈ arg :: subsRev, x.constsResolve env = true := by
                intro x hx; rcases List.mem_cons.mp hx with rfl | h1
                · exact harg
                · exact hsubs x h1
              by_cases hnev : mb.pw.isNever = true
              · (rw [if_pos hnev] <;> try rw [if_pos hnev])
                exact ih.whnfBetaSpine d body (arg :: subsRev) rest hfn.2 hsc' hs' hrest
              · (rw [if_neg hnev] <;> try rw [if_neg hnev])
                obtain ⟨hiEq, hiRes⟩ := ih.inferIO d arg harg
                rw [hiEq]
                cases hi : inferIOFastP ctx.prim fuel (mkTrieOfEnv env) 0 d arg with
                | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                | ok ta =>
                  try dsimp only
                  have htySub := instantiateListClosedFO_constsResolve hsubsC 0 hfn.1 hsubs
                  rw [ih.defeq d true ta _ (hiRes ta (hiEq.trans hi)) htySub]
                  cases defeqFastP ctx.prim fuel (mkTrieOfEnv env) 0 d true ta _ with
                  | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                  | ok okd =>
                    try dsimp only
                    cases okd with
                    | true => exact ih.whnfBetaSpine d body (arg :: subsRev) rest hfn.2 hsc' hs' hrest
                    | false => exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hmkRes⟩
            · (rw [if_neg haC] <;> try rw [if_neg haC])
              exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hmkRes⟩
          | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | forallE _ _ _ | letE _ _ _ _
          | lit _ | proj _ _ _ =>
            dsimp only [exprAsLam?]
            exact ih.whnfCore d _ hmkRes
      inferIOAppSpine := fun d fnTy subsRev args hfnTy hsubsC hsubs hargs => by
        unfold inferIOAppSpineFinal inferIOAppSpineFastP
        cases args with
        | nil =>
          have hr := instantiateListClosedFO_constsResolve hsubsC 0 hfnTy hsubs
          exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hr⟩
        | cons arg rest =>
          try dsimp only
          have harg := hargs arg List.mem_cons_self
          have hrest : ∀ x ∈ rest, x.constsResolve env = true :=
            fun x hx => hargs x (List.mem_cons_of_mem arg hx)
          by_cases hargC : Nat.beq (bvarBoundFO arg) 0 = true
          · (rw [if_pos hargC] <;> try rw [if_pos hargC])
            have hsc1 : allBVarClosedFO [arg] = true := by
              simp only [allBVarClosedFO, hargC, Bool.and_true]
            have hs1 : ∀ x ∈ [arg], x.constsResolve env = true := by
              intro x hx; rw [List.mem_singleton.mp hx]; exact harg
            cases fnTy with
            | forallE dom body mb =>
              try dsimp only
              simp only [exprAsForall?, Expr.constsResolve, Bool.and_eq_true] at hfnTy ⊢
              have hsc' : allBVarClosedFO (arg :: subsRev) = true := by
                simp only [allBVarClosedFO, Bool.and_eq_true]; exact ⟨hargC, hsubsC⟩
              have hs' : ∀ x ∈ arg :: subsRev, x.constsResolve env = true := by
                intro x hx; rcases List.mem_cons.mp hx with rfl | h1
                · exact harg
                · exact hsubs x h1
              by_cases hnev : mb.pw.isNever = true
              · (rw [if_pos hnev] <;> try rw [if_pos hnev])
                exact ih.inferIOAppSpine d body (arg :: subsRev) rest hfnTy.2 hsc' hs' hrest
              · (rw [if_neg hnev] <;> try rw [if_neg hnev])
                obtain ⟨hiEq, hiRes⟩ := ih.inferIO d arg harg
                rw [hiEq]
                cases hi : inferIOFastP ctx.prim fuel (mkTrieOfEnv env) 0 d arg with
                | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                | ok ta =>
                  try dsimp only
                  have hdomSub := instantiateListClosedFO_constsResolve hsubsC 0 hfnTy.1 hsubs
                  rw [ih.defeq d true ta _ (hiRes ta (hiEq.trans hi)) hdomSub]
                  cases defeqFastP ctx.prim fuel (mkTrieOfEnv env) 0 d true ta _ with
                  | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                  | ok okd =>
                    try dsimp only
                    cases okd with
                    | true => exact ih.inferIOAppSpine d body (arg :: subsRev) rest hfnTy.2 hsc' hs' hrest
                    | false => exact ⟨rfl, fun _ h => nomatch h⟩
            | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
            | lit _ | proj _ _ _ =>
              dsimp only [exprAsForall?]
              have hcur := instantiateListClosedFO_constsResolve hsubsC 0 hfnTy hsubs
              obtain ⟨hwEq, hwRes⟩ := ih.whnf d _ hcur
              rw [hwEq]
              cases hw : whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d _ with
              | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
              | ok wty =>
                try dsimp only
                have hwty := hwRes wty (hwEq.trans hw)
                cases wty with
                | forallE dom body mb =>
                  try dsimp only
                  simp only [exprAsForall?, Expr.constsResolve, Bool.and_eq_true] at hwty ⊢
                  by_cases hnev : mb.pw.isNever = true
                  · (rw [if_pos hnev] <;> try rw [if_pos hnev])
                    exact ih.inferIOAppSpine d body [arg] rest hwty.2 hsc1 hs1 hrest
                  · (rw [if_neg hnev] <;> try rw [if_neg hnev])
                    obtain ⟨hiEq, hiRes⟩ := ih.inferIO d arg harg
                    rw [hiEq]
                    cases hi : inferIOFastP ctx.prim fuel (mkTrieOfEnv env) 0 d arg with
                    | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                    | ok ta =>
                      try dsimp only
                      rw [ih.defeq d true ta dom (hiRes ta (hiEq.trans hi)) hwty.1]
                      cases defeqFastP ctx.prim fuel (mkTrieOfEnv env) 0 d true ta dom with
                      | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                      | ok okd =>
                        try dsimp only
                        cases okd with
                        | true => exact ih.inferIOAppSpine d body [arg] rest hwty.2 hsc1 hs1 hrest
                        | false => exact ⟨rfl, fun _ h => nomatch h⟩
                | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
                | lit _ | proj _ _ _ => dsimp only [exprAsForall?]; exact ⟨rfl, fun _ h => nomatch h⟩
          · (rw [if_neg hargC] <;> try rw [if_neg hargC])
            exact ⟨rfl, fun _ h => nomatch h⟩
      inferIOForallTele := fun d e fvsRev he hsubsC hsubs => by
        unfold inferIOForallTeleFinal inferIOForallTeleFastP
        cases e with
        | forallE ty body mb =>
          try dsimp only
          simp only [exprAsForall?, Expr.constsResolve, Bool.and_eq_true] at he ⊢
          have hty' := instantiateListClosedFO_constsResolve hsubsC 0 he.1 hsubs
          obtain ⟨htEq, htRes⟩ := ih.inferIO d _ hty'
          rw [htEq]
          cases ht : inferIOFastP ctx.prim fuel (mkTrieOfEnv env) 0 d _ with
          | error _ => rfl
          | ok sty =>
            try dsimp only
            obtain ⟨hwtEq, _⟩ := ih.whnf d sty (htRes sty (htEq.trans ht))
            rw [hwtEq]
            cases whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d sty with
            | error _ => rfl
            | ok wty =>
              try dsimp only
              cases exprAsSort? wty with
              | none => rfl
              | some u =>
                try dsimp only
                have hsc' : allBVarClosedFO (Expr.fvar d (instantiateListClosedFO ty fvsRev 0) :: fvsRev) = true := by
                  simp [allBVarClosedFO, bvarBoundFO, exprMetaFO, hsubsC]
                have hs' : ∀ x ∈ Expr.fvar d (instantiateListClosedFO ty fvsRev 0) :: fvsRev,
                    x.constsResolve env = true := by
                  intro x hx; rcases List.mem_cons.mp hx with rfl | h1
                  · exact hty'
                  · exact hsubs x h1
                rw [ih.inferIOForallTele (d + 1) body _ he.2 hsc' hs']; close_at0
        | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
        | lit _ | proj _ _ _ =>
          dsimp only [exprAsForall?]
          have he' := instantiateListClosedFO_constsResolve hsubsC 0 he hsubs
          obtain ⟨hbEq, hbRes⟩ := ih.inferIO d _ he'
          rw [hbEq]
          cases hb : inferIOFastP ctx.prim fuel (mkTrieOfEnv env) 0 d _ with
          | error _ => rfl
          | ok sb =>
            try dsimp only
            obtain ⟨hwbEq, _⟩ := ih.whnf d sb (hbRes sb (hbEq.trans hb))
            rw [hwbEq]; close_at0
      inferIOLamTele := fun baseDepth k e fvsRev he hsubsC hsubs => by
        unfold inferIOLamTeleFinal inferIOLamTeleFastP
        cases e with
        | lam ty body mb =>
          dsimp only [exprAsLam?]
          simp only [Expr.constsResolve, Bool.and_eq_true] at he
          have hty' := instantiateListClosedFO_constsResolve hsubsC 0 he.1 hsubs
          have hsc' : allBVarClosedFO (Expr.fvar (baseDepth + k) (instantiateListClosedFO ty fvsRev 0) :: fvsRev) = true := by
            simp [allBVarClosedFO, bvarBoundFO, exprMetaFO, hsubsC]
          have hs' : ∀ x ∈ Expr.fvar (baseDepth + k) (instantiateListClosedFO ty fvsRev 0) :: fvsRev,
              x.constsResolve env = true := by
            intro x hx; rcases List.mem_cons.mp hx with rfl | h1
            · exact hty'
            · exact hsubs x h1
          cases body.lamPw with
          | some pwI =>
            try dsimp only
            by_cases hpw : pwEqFO mb.pw pwI = true
            · (rw [if_pos hpw] <;> try rw [if_pos hpw])
              obtain ⟨hrEq, hrRes⟩ := ih.inferIOLamTele baseDepth (k + 1) body _ he.2 hsc' hs'
              rw [hrEq]
              cases hr : inferIOLamTeleFastP ctx.prim fuel (mkTrieOfEnv env) 0 baseDepth (k + 1) body
                  (Expr.fvar (baseDepth + k) (instantiateListClosedFO ty fvsRev 0) :: fvsRev) with
              | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
              | ok resBody =>
                try dsimp only
                exact ⟨rfl, fun out hout => by
                  obtain rfl := SilentM.ok.inj hout
                  simp only [Expr.constsResolve, Bool.and_eq_true]
                  exact ⟨he.1, hrRes resBody (hrEq.trans hr)⟩⟩
            · (rw [if_neg hpw] <;> try rw [if_neg hpw]); exact ⟨rfl, fun _ h => nomatch h⟩
          | none =>
            try dsimp only
            have hb' := instantiateListClosedFO_constsResolve hsc' 0 he.2 hs'
            obtain ⟨hbtEq, hbtRes⟩ := ih.inferIO (baseDepth + k + 1) _ hb'
            rw [hbtEq]
            cases hbt : inferIOFastP ctx.prim fuel (mkTrieOfEnv env) 0 (baseDepth + k + 1) _ with
            | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
            | ok bt =>
              try dsimp only
              have hbtR := hbtRes bt (hbtEq.trans hbt)
              obtain ⟨hbttEq, hbttRes⟩ := ih.inferIO (baseDepth + k + 1) bt hbtR
              rw [hbttEq]
              cases hbtt : inferIOFastP ctx.prim fuel (mkTrieOfEnv env) 0 (baseDepth + k + 1) bt with
              | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
              | ok btt =>
                try dsimp only
                obtain ⟨hwbEq, _⟩ := ih.whnf (baseDepth + k + 1) btt (hbttRes btt (hbttEq.trans hbtt))
                rw [hwbEq]
                cases whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 (baseDepth + k + 1) btt with
                | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                | ok wb =>
                  try dsimp only
                  cases exprAsSort? wb with
                  | none => exact ⟨rfl, fun _ h => nomatch h⟩
                  | some vb =>
                    try dsimp only
                    by_cases hpw : pwEqFO (Level.zeronessOf vb) mb.pw = true
                    · (rw [if_pos hpw] <;> try rw [if_pos hpw])
                      refine ⟨by close_at0, fun out hout => ?_⟩
                      obtain rfl := SilentM.ok.inj hout
                      simp only [Expr.constsResolve, Bool.and_eq_true, abstractRangeFO_eq]
                      exact ⟨he.1, constsResolve_abstractRange baseDepth (k + 1) bt 0 hbtR⟩
                    · (rw [if_neg hpw] <;> try rw [if_neg hpw]); exact ⟨rfl, fun _ h => nomatch h⟩
        | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | forallE _ _ _ | letE _ _ _ _
        | lit _ | proj _ _ _ => dsimp only [exprAsLam?]; exact ⟨rfl, fun _ h => nomatch h⟩
      defeqTele := fun d isForall a b fvsRev ha hb hsubsC hsubs => by
        unfold defeqTeleFinal defeqTeleFastP
        by_cases heq : exprEqFO a b = true
        · (rw [if_pos heq] <;> try rw [if_pos heq])
        · (rw [if_neg heq] <;> try rw [if_neg heq])
          cases hbp : extractBinderPair isForall a b with
          | none =>
            try dsimp only
            exact ih.defeq d true _ _
              (instantiateListClosedFO_constsResolve hsubsC 0 ha hsubs)
              (instantiateListClosedFO_constsResolve hsubsC 0 hb hsubs)
          | some bp =>
            try dsimp only
            have hbpRes : bp.ty₁.constsResolve env = true ∧ bp.body₁.constsResolve env = true ∧
                bp.ty₂.constsResolve env = true ∧ bp.body₂.constsResolve env = true := by
              cases isForall with
              | true =>
                try dsimp only
                cases a with
                | forallE t1 b1 _ =>
                  try dsimp only
                  cases b with
                  | forallE t2 b2 _ =>
                    try dsimp only
                    simp only [extractBinderPair, ↓reduceIte, exprAsForall?] at hbp
                    obtain rfl := Option.some.inj hbp
                    simp only [Expr.constsResolve, Bool.and_eq_true] at ha hb
                    exact ⟨ha.1, ha.2, hb.1, hb.2⟩
                  | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
                  | lit _ | proj _ _ _ => simp [extractBinderPair, exprAsForall?] at hbp
                | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
                | lit _ | proj _ _ _ => simp [extractBinderPair, exprAsForall?] at hbp
              | false =>
                try dsimp only
                cases a with
                | lam t1 b1 _ =>
                  try dsimp only
                  cases b with
                  | lam t2 b2 _ =>
                    try dsimp only
                    simp only [extractBinderPair, Bool.false_eq_true, ↓reduceIte, exprAsLam?] at hbp
                    obtain rfl := Option.some.inj hbp
                    simp only [Expr.constsResolve, Bool.and_eq_true] at ha hb
                    exact ⟨ha.1, ha.2, hb.1, hb.2⟩
                  | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | forallE _ _ _ | letE _ _ _ _
                  | lit _ | proj _ _ _ => simp [extractBinderPair, exprAsLam?] at hbp
                | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | forallE _ _ _ | letE _ _ _ _
                | lit _ | proj _ _ _ => simp [extractBinderPair, exprAsLam?] at hbp
            have hty₁' := instantiateListClosedFO_constsResolve hsubsC 0 hbpRes.1 hsubs
            have hty₂' := instantiateListClosedFO_constsResolve hsubsC 0 hbpRes.2.2.1 hsubs
            rw [ih.defeq d true _ _ hty₁' hty₂']
            cases defeqFastP ctx.prim fuel (mkTrieOfEnv env) 0 d true _ _ with
            | error _ => rfl
            | ok okd =>
              try dsimp only
              cases okd with
              | false => rfl
              | true =>
                try dsimp only
                have hsc' : allBVarClosedFO (Expr.fvar d (instantiateListClosedFO bp.ty₂ fvsRev 0) :: fvsRev) = true := by
                  simp [allBVarClosedFO, bvarBoundFO, exprMetaFO, hsubsC]
                have hs' : ∀ x ∈ Expr.fvar d (instantiateListClosedFO bp.ty₂ fvsRev 0) :: fvsRev,
                    x.constsResolve env = true := by
                  intro x hx; rcases List.mem_cons.mp hx with rfl | h1
                  · exact hty₂'
                  · exact hsubs x h1
                rw [ih.defeqTele (d + 1) isForall bp.body₁ bp.body₂ _ hbpRes.2.1 hbpRes.2.2.2 hsc' hs']
                close_at0 }

private structure InferFinalSim (env : Env md) (ctx : FinalEnv md) (fuel : Nat) : Prop where
  infer : ∀ d e, e.constsResolve env = true →
    inferFinal fuel ctx d e = inferFastP ctx.prim fuel (mkTrieOfEnv env) 0 d e ∧
    ∀ ty, inferFinal fuel ctx d e = .ok ty → ty.constsResolve env = true
  inferAppSpine : ∀ d fnTy subsRev args,
    fnTy.constsResolve env = true →
    allBVarClosedFO subsRev = true →
    (∀ s ∈ subsRev, s.constsResolve env = true) →
    (∀ a ∈ args, a.constsResolve env = true) →
    inferAppSpineFinal fuel ctx d fnTy subsRev args =
      inferAppSpineFastP ctx.prim fuel (mkTrieOfEnv env) 0 d fnTy subsRev args ∧
    ∀ out, inferAppSpineFinal fuel ctx d fnTy subsRev args = .ok out → out.constsResolve env = true
  inferForallTele : ∀ d e fvsRev,
    e.constsResolve env = true →
    allBVarClosedFO fvsRev = true →
    (∀ s ∈ fvsRev, s.constsResolve env = true) →
    inferForallTeleFinal fuel ctx d e fvsRev =
      inferForallTeleFastP ctx.prim fuel (mkTrieOfEnv env) 0 d e fvsRev
  inferLamTele : ∀ baseDepth k e fvsRev,
    e.constsResolve env = true →
    allBVarClosedFO fvsRev = true →
    (∀ s ∈ fvsRev, s.constsResolve env = true) →
    inferLamTeleFinal fuel ctx baseDepth k e fvsRev =
      inferLamTeleFastP ctx.prim fuel (mkTrieOfEnv env) 0 baseDepth k e fvsRev ∧
    ∀ out, inferLamTeleFinal fuel ctx baseDepth k e fvsRev = .ok out → out.constsResolve env = true

private theorem inferFinal_sim {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env) :
    ∀ fuel : Nat, InferFinalSim env ctx fuel
  | 0 =>
    { infer := fun _ _ _ => ⟨by simp only [inferFinal, inferFastP], fun _ h => by (try simp only [inferFinal] at h); exact nomatch h⟩
      inferAppSpine := fun _ _ _ _ _ _ _ _ => ⟨by simp only [inferAppSpineFinal, inferAppSpineFastP], fun _ h => by (try simp only [inferAppSpineFinal] at h); exact nomatch h⟩
      inferForallTele := fun _ _ _ _ _ _ => by simp only [inferForallTeleFinal, inferForallTeleFastP]
      inferLamTele := fun _ _ _ _ _ _ _ => ⟨by simp only [inferLamTeleFinal, inferLamTeleFastP], fun _ h => by (try simp only [inferLamTeleFinal] at h); exact nomatch h⟩ }
  | fuel + 1 =>
    let ih := inferFinal_sim hfa hwf hrc hnop fuel
    let hc := coreFinal_sim hfa hwf hrc hnop fuel
    have hag := mkTrieOfEnv_agree env
    have hnatE : ctx.hasNat = natLitSupportedIdx (mkTrieOfEnv env) 0 :=
      hfa.hasNat.trans (natLitSupportedIdx_eq hag).symm
    have hstrE : ctx.hasStr = strLitSupportedIdx (mkTrieOfEnv env) 0 :=
      hfa.hasStr.trans (strLitSupportedIdx_eq hag).symm
    { infer := fun d e he => by
        unfold inferFinal inferFastP
        cases e with
        | bvar _ | letE _ _ _ _ => exact ⟨rfl, fun _ h => nomatch h⟩
        | fvar idx ty =>
          try dsimp only
          by_cases hlt : idx < d
          · (rw [if_pos hlt] <;> try rw [if_pos hlt])
            exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact he⟩
          · (rw [if_neg hlt] <;> try rw [if_neg hlt]); exact ⟨rfl, fun _ h => nomatch h⟩
        | sort u => exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; rfl⟩
        | const n us =>
          try dsimp only
          rw [hfa.find_of_isSome he, hag n]
          cases hf : env.find? n with
          | none => exact ⟨rfl, fun _ h => nomatch h⟩
          | some ci =>
            try dsimp only
            by_cases ht : ci.isTowerEntry = true
            · (rw [if_pos ht] <;> try rw [if_pos ht]); exact ⟨rfl, fun _ h => nomatch h⟩
            · (rw [if_neg ht] <;> try rw [if_neg ht])
              by_cases hlen : Nat.beq us.length ci.toConstantVal.levelParams.length = true
              · (rw [if_pos hlen] <;> try rw [if_pos hlen])
                refine ⟨by close_at0, fun out h => ?_⟩
                obtain rfl := SilentM.ok.inj h
                rw [exprInstLevelParamsFO_eq]
                exact constsResolve_const_type hwf hf us
              · (rw [if_neg hlen] <;> try rw [if_neg hlen]); exact ⟨rfl, fun _ h => nomatch h⟩
        | lit l =>
          try dsimp only
          cases l with
          | natVal _ =>
            try dsimp only
            rw [hnatE]
            by_cases hn : natLitSupportedIdx (mkTrieOfEnv env) 0 = true
            · (rw [if_pos hn] <;> try rw [if_pos hn])
              refine ⟨by close_at0, fun out h => ?_⟩
              obtain rfl := SilentM.ok.inj h
              exact (constsResolve_natLit_of_supported ((natLitSupportedIdx_eq hag).symm.trans hn)).1
            · (rw [if_neg hn] <;> try rw [if_neg hn]); exact ⟨rfl, fun _ h => nomatch h⟩
          | strVal _ =>
            try dsimp only
            rw [hstrE]
            by_cases hs : strLitSupportedIdx (mkTrieOfEnv env) 0 = true
            · (rw [if_pos hs] <;> try rw [if_pos hs])
              refine ⟨by close_at0, fun out h => ?_⟩
              obtain rfl := SilentM.ok.inj h
              exact (constsResolve_strLit_of_supported ((strLitSupportedIdx_eq hag).symm.trans hs)).2.1
            · (rw [if_neg hs] <;> try rw [if_neg hs]); exact ⟨rfl, fun _ h => nomatch h⟩
        | app f a =>
          try dsimp only
          by_cases hreb : Nat.blt (clampDepthFO d (.app f a)) d = true
          · simp only [hreb, ↓reduceIte]
            obtain ⟨hiEq, hiRes⟩ := ih.infer (clampDepthFO d (.app f a)) (.app f a) he
            rw [hiEq]
            refine ⟨by close_at0, fun out hout => ?_⟩
            cases hi : inferFastP ctx.prim fuel (mkTrieOfEnv env) 0 (clampDepthFO d (.app f a)) (.app f a) with
            | error _ => (try simp only [hi] at hout); exact nomatch hout
            | ok o =>
              try dsimp only
              try simp only [hi] at hout
              split at hout
              · obtain rfl := SilentM.ok.inj hout; exact hiRes o (hiEq.trans hi)
              · exact nomatch hout
          · simp only [hreb, Bool.false_eq_true, ↓reduceIte]; try dsimp only
            have hsp := collectAppSpineAcc_app_singleton f a
            have hfnRes : (collectAppSpineAcc f [a]).fn.constsResolve env = true := by
              rw [hsp.1]; exact constsResolve_getAppFn he
            have hargsRes : ∀ x ∈ (collectAppSpineAcc f [a]).args, x.constsResolve env = true := by
              rw [hsp.2]; exact constsResolve_getAppArgs he
            obtain ⟨hiEq, hiRes⟩ := ih.infer d _ hfnRes
            rw [hiEq]
            cases hi : inferFastP ctx.prim fuel (mkTrieOfEnv env) 0 d _ with
            | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
            | ok fnTy =>
              try dsimp only
              exact ih.inferAppSpine d fnTy [] _ (hiRes fnTy (hiEq.trans hi)) rfl
                (fun _ hx => nomatch hx) hargsRes
        | forallE ty body mb =>
          try dsimp only
          by_cases hreb : Nat.blt (clampDepthFO d (.forallE ty body mb)) d = true
          · simp only [hreb, ↓reduceIte]
            obtain ⟨hiEq, hiRes⟩ := ih.infer (clampDepthFO d (.forallE ty body mb)) (.forallE ty body mb) he
            rw [hiEq]
            refine ⟨by close_at0, fun out hout => ?_⟩
            cases hi : inferFastP ctx.prim fuel (mkTrieOfEnv env) 0 (clampDepthFO d (.forallE ty body mb)) (.forallE ty body mb) with
            | error _ => (try simp only [hi] at hout); exact nomatch hout
            | ok o =>
              try dsimp only
              try simp only [hi] at hout
              split at hout
              · obtain rfl := SilentM.ok.inj hout; exact hiRes o (hiEq.trans hi)
              · exact nomatch hout
          · simp only [hreb, Bool.false_eq_true, ↓reduceIte]
            simp only [Expr.constsResolve, Bool.and_eq_true] at he
            obtain ⟨htEq, htRes⟩ := ih.infer d ty he.1
            rw [htEq]
            cases ht : inferFastP ctx.prim fuel (mkTrieOfEnv env) 0 d ty with
            | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
            | ok sty =>
              try dsimp only
              obtain ⟨hwtEq, _⟩ := hc.whnf d sty (htRes sty (htEq.trans ht))
              rw [hwtEq]
              cases whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d sty with
              | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
              | ok wty =>
                try dsimp only
                cases exprAsSort? wty with
                | none => exact ⟨rfl, fun _ h => nomatch h⟩
                | some u =>
                  try dsimp only
                  have hsc' : allBVarClosedFO [Expr.fvar d ty] = true := by
                    simp [allBVarClosedFO, bvarBoundFO, exprMetaFO]
                  have hs' : ∀ x ∈ [Expr.fvar d ty], x.constsResolve env = true := by
                    intro x hx; rw [List.mem_singleton.mp hx]; exact he.1
                  rw [ih.inferForallTele (d + 1) body [Expr.fvar d ty] he.2 hsc' hs']
                  refine ⟨by close_at0, fun out hout => ?_⟩
                  cases hft : inferForallTeleFastP ctx.prim fuel (mkTrieOfEnv env) 0 (d + 1) body [Expr.fvar d ty] with
                  | error _ => (try simp only [hft] at hout); exact nomatch hout
                  | ok v =>
                    try dsimp only
                    try simp only [hft] at hout
                    split at hout
                    · obtain rfl := SilentM.ok.inj hout; rfl
                    · exact nomatch hout
        | lam ty body mb =>
          try dsimp only
          by_cases hreb : Nat.blt (clampDepthWithFO d (exprMetaFO (.lam ty body mb)).fvarBound (.lam ty body mb)) d = true
          · simp only [hreb, ↓reduceIte]
            obtain ⟨hiEq, hiRes⟩ := ih.infer (clampDepthWithFO d (exprMetaFO (.lam ty body mb)).fvarBound (.lam ty body mb)) (.lam ty body mb) he
            rw [hiEq]
            refine ⟨by close_at0, fun out hout => ?_⟩
            cases hi : inferFastP ctx.prim fuel (mkTrieOfEnv env) 0 (clampDepthWithFO d (exprMetaFO (.lam ty body mb)).fvarBound (.lam ty body mb)) (.lam ty body mb) with
            | error _ => (try simp only [hi] at hout); exact nomatch hout
            | ok o =>
              try dsimp only
              try simp only [hi] at hout
              split at hout
              · obtain rfl := SilentM.ok.inj hout; exact hiRes o (hiEq.trans hi)
              · exact nomatch hout
          · simp only [hreb, Bool.false_eq_true, ↓reduceIte]
            by_cases htele : (Nat.beq (exprMetaFO (.lam ty body mb)).bvarBound 0 &&
                Nat.ble (exprMetaFO (.lam ty body mb)).fvarBound d) = true
            · simp only [htele, ↓reduceIte]
              exact ih.inferLamTele d 0 (.lam ty body mb) [] he rfl (fun _ hx => nomatch hx)
            · simp only [htele, Bool.false_eq_true, ↓reduceIte]
              simp only [Expr.constsResolve, Bool.and_eq_true] at he
              obtain ⟨htEq, htRes⟩ := ih.infer d ty he.1
              rw [htEq]
              cases ht : inferFastP ctx.prim fuel (mkTrieOfEnv env) 0 d ty with
              | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
              | ok sty =>
                try dsimp only
                obtain ⟨hwtEq, _⟩ := hc.whnf d sty (htRes sty (htEq.trans ht))
                rw [hwtEq]
                cases whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d sty with
                | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                | ok wty =>
                  try dsimp only
                  cases exprAsSort? wty with
                  | none => exact ⟨rfl, fun _ h => nomatch h⟩
                  | some _ =>
                    try dsimp only
                    have hbodyRes : (instantiate1FO body (.fvar d ty) 0).constsResolve env = true := by
                      rw [instantiate1FO_eq]; exact Expr.constsResolve_instantiate1_gen (v := .fvar d ty) he.1 0 he.2
                    obtain ⟨hbEq, hbRes⟩ := ih.infer (d + 1) _ hbodyRes
                    rw [hbEq]
                    cases hb : inferFastP ctx.prim fuel (mkTrieOfEnv env) 0 (d + 1) _ with
                    | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                    | ok bt =>
                      try dsimp only
                      have hbtRes := hbRes bt (hbEq.trans hb)
                      have hresF : (Expr.forallE ty (abstract1FO bt d 0) mb).constsResolve env = true := by
                        simp only [Expr.constsResolve, Bool.and_eq_true, abstract1FO_eq]
                        exact ⟨he.1, constsResolve_abstract1 d bt 0 hbtRes⟩
                      cases body.lamPw with
                      | some pwI =>
                        try dsimp only
                        by_cases hpw : pwEqFO mb.pw pwI = true
                        · (rw [if_pos hpw] <;> try rw [if_pos hpw])
                          exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hresF⟩
                        · (rw [if_neg hpw] <;> try rw [if_neg hpw]); exact ⟨rfl, fun _ h => nomatch h⟩
                      | none =>
                        try dsimp only
                        obtain ⟨hbttEq, hbttRes⟩ := hc.inferIO (d + 1) bt hbtRes
                        rw [hbttEq]
                        cases hbtt : inferIOFastP ctx.prim fuel (mkTrieOfEnv env) 0 (d + 1) bt with
                        | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                        | ok btt =>
                          try dsimp only
                          obtain ⟨hwbEq, _⟩ := hc.whnf (d + 1) btt (hbttRes btt (hbttEq.trans hbtt))
                          rw [hwbEq]
                          cases whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 (d + 1) btt with
                          | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                          | ok wb =>
                            try dsimp only
                            cases exprAsSort? wb with
                            | none => exact ⟨rfl, fun _ h => nomatch h⟩
                            | some vb =>
                              try dsimp only
                              by_cases hpw : pwEqFO (Level.zeronessOf vb) mb.pw = true
                              · (rw [if_pos hpw] <;> try rw [if_pos hpw])
                                exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hresF⟩
                              · (rw [if_neg hpw] <;> try rw [if_neg hpw]); exact ⟨rfl, fun _ h => nomatch h⟩
        | proj sn i sub =>
          try dsimp only
          by_cases hreb : Nat.blt (clampDepthFO d (.proj sn i sub)) d = true
          · simp only [hreb, ↓reduceIte]
            obtain ⟨hiEq, hiRes⟩ := ih.infer (clampDepthFO d (.proj sn i sub)) (.proj sn i sub) he
            rw [hiEq]
            refine ⟨by close_at0, fun out hout => ?_⟩
            cases hi : inferFastP ctx.prim fuel (mkTrieOfEnv env) 0 (clampDepthFO d (.proj sn i sub)) (.proj sn i sub) with
            | error _ => (try simp only [hi] at hout); exact nomatch hout
            | ok o =>
              try dsimp only
              try simp only [hi] at hout
              split at hout
              · obtain rfl := SilentM.ok.inj hout; exact hiRes o (hiEq.trans hi)
              · exact nomatch hout
          · simp only [hreb, Bool.false_eq_true, ↓reduceIte]
            simp only [Expr.constsResolve, Bool.and_eq_true] at he
            obtain ⟨hiEq, hiRes⟩ := ih.infer d sub he.2
            rw [hiEq]
            cases hi : inferFastP ctx.prim fuel (mkTrieOfEnv env) 0 d sub with
            | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
            | ok ty =>
              try dsimp only
              obtain ⟨hwEq, hwRes⟩ := hc.whnf d ty (hiRes ty (hiEq.trans hi))
              rw [hwEq]
              cases hw : whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d ty with
              | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
              | ok wt =>
                try dsimp only
                have hwtRes := hwRes wt (hwEq.trans hw)
                have hsp := collectAppSpineAcc_eq wt []
                have hfnRes : (collectAppSpineAcc wt []).fn.constsResolve env = true := by
                  rw [hsp.1]; exact constsResolve_getAppFn hwtRes
                have hargsRes : ∀ x ∈ (collectAppSpineAcc wt []).args, x.constsResolve env = true := by
                  rw [hsp.2, List.append_nil]; exact constsResolve_getAppArgs hwtRes
                try dsimp only
                cases hfn : (collectAppSpineAcc wt []).fn with
                | const T us =>
                  try dsimp only
                  rw [hfn] at hfnRes
                  dsimp only [exprAsConst?]
                  rw [hfa.findProj hfnRes, EnvAgree.findProj?_eq hag]
                  cases hfp : env.findProj? T i with
                  | none => exact ⟨rfl, fun _ h => nomatch h⟩
                  | some entry =>
                    try dsimp only
                    by_cases hcond : (keyEqFO T sn &&
                        Nat.beq (collectAppSpineAcc wt []).args.length entry.numParams &&
                        Nat.beq us.length entry.levelParams.length &&
                        entry.fireOkPure fuel us) = true
                    · (rw [if_pos hcond] <;> try rw [if_pos hcond])
                      refine ⟨by close_at0, fun out hout => ?_⟩
                      cases hpe : projEntryTypeAtClosedFO? entry us (collectAppSpineAcc wt []).args sub with
                      | none => (try simp only [hpe] at hout); exact nomatch hout
                      | some r =>
                        try dsimp only
                        try simp only [hpe] at hout
                        obtain rfl := SilentM.ok.inj hout
                        rw [projEntryTypeAtClosedFO?_eq_some hpe]
                        exact constsResolve_projEntry_typeAt hwf hfp us _ sub hargsRes he.2
                    · (rw [if_neg hcond] <;> try rw [if_neg hcond]); exact ⟨rfl, fun _ h => nomatch h⟩
                | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
                | lit _ | proj _ _ _ => dsimp only [exprAsConst?]; exact ⟨rfl, fun _ h => nomatch h⟩
      inferAppSpine := fun d fnTy subsRev args hfnTy hsubsC hsubs hargs => by
        unfold inferAppSpineFinal inferAppSpineFastP
        cases args with
        | nil =>
          have hr := instantiateListClosedFO_constsResolve hsubsC 0 hfnTy hsubs
          exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hr⟩
        | cons arg rest =>
          try dsimp only
          have harg := hargs arg List.mem_cons_self
          have hrest : ∀ x ∈ rest, x.constsResolve env = true :=
            fun x hx => hargs x (List.mem_cons_of_mem arg hx)
          by_cases hargC : Nat.beq (bvarBoundFO arg) 0 = true
          · (rw [if_pos hargC] <;> try rw [if_pos hargC])
            have hsc1 : allBVarClosedFO [arg] = true := by
              simp only [allBVarClosedFO, hargC, Bool.and_true]
            have hs1 : ∀ x ∈ [arg], x.constsResolve env = true := by
              intro x hx; rw [List.mem_singleton.mp hx]; exact harg
            cases fnTy with
            | forallE dom body mb =>
              try dsimp only
              simp only [exprAsForall?, Expr.constsResolve, Bool.and_eq_true] at hfnTy ⊢
              have hsc' : allBVarClosedFO (arg :: subsRev) = true := by
                simp only [allBVarClosedFO, Bool.and_eq_true]; exact ⟨hargC, hsubsC⟩
              have hs' : ∀ x ∈ arg :: subsRev, x.constsResolve env = true := by
                intro x hx; rcases List.mem_cons.mp hx with rfl | h1
                · exact harg
                · exact hsubs x h1
              obtain ⟨hiEq, hiRes⟩ := ih.infer d arg harg
              rw [hiEq]
              cases hi : inferFastP ctx.prim fuel (mkTrieOfEnv env) 0 d arg with
              | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
              | ok ta =>
                try dsimp only
                have hdomSub := instantiateListClosedFO_constsResolve hsubsC 0 hfnTy.1 hsubs
                rw [hc.defeq d true ta _ (hiRes ta (hiEq.trans hi)) hdomSub]
                cases defeqFastP ctx.prim fuel (mkTrieOfEnv env) 0 d true ta _ with
                | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                | ok okd =>
                  try dsimp only
                  cases okd with
                  | true => exact ih.inferAppSpine d body (arg :: subsRev) rest hfnTy.2 hsc' hs' hrest
                  | false => exact ⟨rfl, fun _ h => nomatch h⟩
            | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
            | lit _ | proj _ _ _ =>
              dsimp only [exprAsForall?]
              have hcur := instantiateListClosedFO_constsResolve hsubsC 0 hfnTy hsubs
              obtain ⟨hwEq, hwRes⟩ := hc.whnf d _ hcur
              rw [hwEq]
              cases hw : whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d _ with
              | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
              | ok wty =>
                try dsimp only
                have hwty := hwRes wty (hwEq.trans hw)
                cases wty with
                | forallE dom body mb =>
                  try dsimp only
                  simp only [exprAsForall?, Expr.constsResolve, Bool.and_eq_true] at hwty ⊢
                  obtain ⟨hiEq, hiRes⟩ := ih.infer d arg harg
                  rw [hiEq]
                  cases hi : inferFastP ctx.prim fuel (mkTrieOfEnv env) 0 d arg with
                  | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                  | ok ta =>
                    try dsimp only
                    rw [hc.defeq d true ta dom (hiRes ta (hiEq.trans hi)) hwty.1]
                    cases defeqFastP ctx.prim fuel (mkTrieOfEnv env) 0 d true ta dom with
                    | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                    | ok okd =>
                      try dsimp only
                      cases okd with
                      | true => exact ih.inferAppSpine d body [arg] rest hwty.2 hsc1 hs1 hrest
                      | false => exact ⟨rfl, fun _ h => nomatch h⟩
                | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
                | lit _ | proj _ _ _ => dsimp only [exprAsForall?]; exact ⟨rfl, fun _ h => nomatch h⟩
          · (rw [if_neg hargC] <;> try rw [if_neg hargC])
            exact ⟨rfl, fun _ h => nomatch h⟩
      inferForallTele := fun d e fvsRev he hsubsC hsubs => by
        unfold inferForallTeleFinal inferForallTeleFastP
        cases e with
        | forallE ty body mb =>
          try dsimp only
          simp only [exprAsForall?, Expr.constsResolve, Bool.and_eq_true] at he ⊢
          have hty' := instantiateListClosedFO_constsResolve hsubsC 0 he.1 hsubs
          obtain ⟨htEq, htRes⟩ := ih.infer d _ hty'
          rw [htEq]
          cases ht : inferFastP ctx.prim fuel (mkTrieOfEnv env) 0 d _ with
          | error _ => rfl
          | ok sty =>
            try dsimp only
            obtain ⟨hwtEq, _⟩ := hc.whnf d sty (htRes sty (htEq.trans ht))
            rw [hwtEq]
            cases whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d sty with
            | error _ => rfl
            | ok wty =>
              try dsimp only
              cases exprAsSort? wty with
              | none => rfl
              | some u =>
                try dsimp only
                have hsc' : allBVarClosedFO (Expr.fvar d (instantiateListClosedFO ty fvsRev 0) :: fvsRev) = true := by
                  simp [allBVarClosedFO, bvarBoundFO, exprMetaFO, hsubsC]
                have hs' : ∀ x ∈ Expr.fvar d (instantiateListClosedFO ty fvsRev 0) :: fvsRev,
                    x.constsResolve env = true := by
                  intro x hx; rcases List.mem_cons.mp hx with rfl | h1
                  · exact hty'
                  · exact hsubs x h1
                rw [ih.inferForallTele (d + 1) body _ he.2 hsc' hs']; close_at0
        | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
        | lit _ | proj _ _ _ =>
          dsimp only [exprAsForall?]
          have he' := instantiateListClosedFO_constsResolve hsubsC 0 he hsubs
          obtain ⟨hbEq, hbRes⟩ := ih.infer d _ he'
          rw [hbEq]
          cases hb : inferFastP ctx.prim fuel (mkTrieOfEnv env) 0 d _ with
          | error _ => rfl
          | ok sb =>
            try dsimp only
            obtain ⟨hwbEq, _⟩ := hc.whnf d sb (hbRes sb (hbEq.trans hb))
            rw [hwbEq]; close_at0
      inferLamTele := fun baseDepth k e fvsRev he hsubsC hsubs => by
        unfold inferLamTeleFinal inferLamTeleFastP
        cases e with
        | lam ty body mb =>
          dsimp only [exprAsLam?]
          simp only [Expr.constsResolve, Bool.and_eq_true] at he
          have hty' := instantiateListClosedFO_constsResolve hsubsC 0 he.1 hsubs
          obtain ⟨htEq, htRes⟩ := ih.infer (baseDepth + k) _ hty'
          rw [htEq]
          cases ht : inferFastP ctx.prim fuel (mkTrieOfEnv env) 0 (baseDepth + k) _ with
          | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
          | ok sty =>
            try dsimp only
            obtain ⟨hwtEq, _⟩ := hc.whnf (baseDepth + k) sty (htRes sty (htEq.trans ht))
            rw [hwtEq]
            cases whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 (baseDepth + k) sty with
            | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
            | ok wty =>
              try dsimp only
              cases exprAsSort? wty with
              | none => exact ⟨rfl, fun _ h => nomatch h⟩
              | some _ =>
                try dsimp only
                have hsc' : allBVarClosedFO (Expr.fvar (baseDepth + k) (instantiateListClosedFO ty fvsRev 0) :: fvsRev) = true := by
                  simp [allBVarClosedFO, bvarBoundFO, exprMetaFO, hsubsC]
                have hs' : ∀ x ∈ Expr.fvar (baseDepth + k) (instantiateListClosedFO ty fvsRev 0) :: fvsRev,
                    x.constsResolve env = true := by
                  intro x hx; rcases List.mem_cons.mp hx with rfl | h1
                  · exact hty'
                  · exact hsubs x h1
                cases body.lamPw with
                | some pwI =>
                  try dsimp only
                  by_cases hpw : pwEqFO mb.pw pwI = true
                  · (rw [if_pos hpw] <;> try rw [if_pos hpw])
                    obtain ⟨hrEq, hrRes⟩ := ih.inferLamTele baseDepth (k + 1) body _ he.2 hsc' hs'
                    rw [hrEq]
                    cases hr : inferLamTeleFastP ctx.prim fuel (mkTrieOfEnv env) 0 baseDepth (k + 1) body
                        (Expr.fvar (baseDepth + k) (instantiateListClosedFO ty fvsRev 0) :: fvsRev) with
                    | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                    | ok resBody =>
                      try dsimp only
                      exact ⟨rfl, fun out hout => by
                        obtain rfl := SilentM.ok.inj hout
                        simp only [Expr.constsResolve, Bool.and_eq_true]
                        exact ⟨he.1, hrRes resBody (hrEq.trans hr)⟩⟩
                  · (rw [if_neg hpw] <;> try rw [if_neg hpw]); exact ⟨rfl, fun _ h => nomatch h⟩
                | none =>
                  try dsimp only
                  have hb' := instantiateListClosedFO_constsResolve hsc' 0 he.2 hs'
                  obtain ⟨hbtEq, hbtRes⟩ := ih.infer (baseDepth + k + 1) _ hb'
                  rw [hbtEq]
                  cases hbt : inferFastP ctx.prim fuel (mkTrieOfEnv env) 0 (baseDepth + k + 1) _ with
                  | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                  | ok bt =>
                    try dsimp only
                    have hbtR := hbtRes bt (hbtEq.trans hbt)
                    obtain ⟨hbttEq, hbttRes⟩ := hc.inferIO (baseDepth + k + 1) bt hbtR
                    rw [hbttEq]
                    cases hbtt : inferIOFastP ctx.prim fuel (mkTrieOfEnv env) 0 (baseDepth + k + 1) bt with
                    | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                    | ok btt =>
                      try dsimp only
                      obtain ⟨hwbEq, _⟩ := hc.whnf (baseDepth + k + 1) btt (hbttRes btt (hbttEq.trans hbtt))
                      rw [hwbEq]
                      cases whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 (baseDepth + k + 1) btt with
                      | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                      | ok wb =>
                        try dsimp only
                        cases exprAsSort? wb with
                        | none => exact ⟨rfl, fun _ h => nomatch h⟩
                        | some vb =>
                          try dsimp only
                          by_cases hpw : pwEqFO (Level.zeronessOf vb) mb.pw = true
                          · (rw [if_pos hpw] <;> try rw [if_pos hpw])
                            refine ⟨by close_at0, fun out hout => ?_⟩
                            obtain rfl := SilentM.ok.inj hout
                            simp only [Expr.constsResolve, Bool.and_eq_true, abstractRangeFO_eq]
                            exact ⟨he.1, constsResolve_abstractRange baseDepth (k + 1) bt 0 hbtR⟩
                          · (rw [if_neg hpw] <;> try rw [if_neg hpw]); exact ⟨rfl, fun _ h => nomatch h⟩
        | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | forallE _ _ _ | letE _ _ _ _
        | lit _ | proj _ _ _ => dsimp only [exprAsLam?]; exact ⟨rfl, fun _ h => nomatch h⟩ }

private theorem annotateFinal_sim {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env) :
    ∀ (fuel : Nat) (pre : Bool) (d : Nat) (e : Expr md),
      e.constsResolve env = true →
      annotateFinal fuel ctx pre d e = annotateFastP ctx.prim fuel (mkTrieOfEnv env) 0 pre d e ∧
      ∀ e', annotateFinal fuel ctx pre d e = .ok e' → e'.constsResolve env = true
  | 0, _, _, _, _ => ⟨by simp only [annotateFinal, annotateFastP], fun _ h => by (try simp only [annotateFinal] at h); exact nomatch h⟩
  | fuel + 1, pre, d, e, he => by
    have hag := mkTrieOfEnv_agree env
    have hnatE : ctx.hasNat = natLitSupportedIdx (mkTrieOfEnv env) 0 :=
      hfa.hasNat.trans (natLitSupportedIdx_eq hag).symm
    have hstrE : ctx.hasStr = strLitSupportedIdx (mkTrieOfEnv env) 0 :=
      hfa.hasStr.trans (strLitSupportedIdx_eq hag).symm
    let hc := coreFinal_sim hfa hwf hrc hnop fuel
    let hi := inferFinal_sim hfa hwf hrc hnop fuel
    unfold annotateFinal annotateFastP
    cases e with
    | bvar _ | sort _ | const _ _ =>
      exact ⟨rfl, fun e' h => by obtain rfl := SilentM.ok.inj h; exact he⟩
    | fvar idx ty =>
      try dsimp only
      by_cases hlt : idx < d
      · (rw [if_pos hlt] <;> try rw [if_pos hlt])
        exact ⟨rfl, fun e' h => by obtain rfl := SilentM.ok.inj h; exact he⟩
      · (rw [if_neg hlt] <;> try rw [if_neg hlt]); exact ⟨rfl, fun _ h => nomatch h⟩
    | lit l =>
      try dsimp only
      cases l with
      | natVal _ =>
        try dsimp only
        rw [hnatE]
        by_cases hn : natLitSupportedIdx (mkTrieOfEnv env) 0 = true
        · (rw [if_pos hn] <;> try rw [if_pos hn])
          exact ⟨rfl, fun e' h => by obtain rfl := SilentM.ok.inj h; exact he⟩
        · (rw [if_neg hn] <;> try rw [if_neg hn]); exact ⟨rfl, fun _ h => nomatch h⟩
      | strVal _ =>
        try dsimp only
        rw [hstrE]
        by_cases hs : strLitSupportedIdx (mkTrieOfEnv env) 0 = true
        · (rw [if_pos hs] <;> try rw [if_pos hs])
          exact ⟨rfl, fun e' h => by obtain rfl := SilentM.ok.inj h; exact he⟩
        · (rw [if_neg hs] <;> try rw [if_neg hs]); exact ⟨rfl, fun _ h => nomatch h⟩
    | app f a =>
      try dsimp only
      by_cases hsk : (pre && !(exprMetaFO (.app f a)).hasLetProj &&
          Nat.beq (exprMetaFO (.app f a)).bvarBound 0 &&
          Nat.ble (exprMetaFO (.app f a)).fvarBound d) = true
      · simp only [hsk, ↓reduceIte]
        exact ⟨trivial, fun e' h => by obtain rfl := SilentM.ok.inj h; exact he⟩
      · simp only [hsk, Bool.false_eq_true, ↓reduceIte]
        try dsimp only
        by_cases hreb : Nat.blt (clampDepthWithFO d (exprMetaFO (.app f a)).fvarBound (.app f a)) d = true
        · simp only [hreb, ↓reduceIte]
          obtain ⟨haEq, haRes⟩ := annotateFinal_sim hfa hwf hrc hnop fuel pre
            (clampDepthWithFO d (exprMetaFO (.app f a)).fvarBound (.app f a)) (.app f a) he
          rw [haEq]
          refine ⟨by close_at0, fun e' h => ?_⟩
          cases ha : annotateFastP ctx.prim fuel (mkTrieOfEnv env) 0 pre
              (clampDepthWithFO d (exprMetaFO (.app f a)).fvarBound (.app f a)) (.app f a) with
          | error _ => (try simp only [ha] at h); exact nomatch h
          | ok o =>
            try dsimp only
            try simp only [ha] at h
            split at h
            · obtain rfl := SilentM.ok.inj h; exact haRes o (haEq.trans ha)
            · exact nomatch h
        · simp only [hreb, Bool.false_eq_true, ↓reduceIte]
          simp only [Expr.constsResolve, Bool.and_eq_true] at he
          obtain ⟨hfEq, hfRes⟩ := annotateFinal_sim hfa hwf hrc hnop fuel pre d f he.1
          obtain ⟨haEq, haRes⟩ := annotateFinal_sim hfa hwf hrc hnop fuel pre d a he.2
          rw [hfEq, haEq]
          refine ⟨by close_at0, fun e' h => ?_⟩
          cases hf' : annotateFastP ctx.prim fuel (mkTrieOfEnv env) 0 pre d f with
          | error _ => (try simp only [hf'] at h); exact nomatch h
          | ok f' =>
            try dsimp only
            try simp only [hf'] at h
            cases ha' : annotateFastP ctx.prim fuel (mkTrieOfEnv env) 0 pre d a with
            | error _ => (try simp only [ha'] at h); exact nomatch h
            | ok a' =>
              try dsimp only
              try simp only [ha'] at h
              obtain rfl := SilentM.ok.inj h
              simp only [Expr.constsResolve, Bool.and_eq_true]
              exact ⟨hfRes f' (hfEq.trans hf'), haRes a' (haEq.trans ha')⟩
    | forallE ty body mb =>
      try dsimp only
      by_cases hsk : (pre && !(exprMetaFO (.forallE ty body mb)).hasLetProj &&
          Nat.beq (exprMetaFO (.forallE ty body mb)).bvarBound 0 &&
          Nat.ble (exprMetaFO (.forallE ty body mb)).fvarBound d) = true
      · simp only [hsk, ↓reduceIte]
        exact ⟨trivial, fun e' h => by obtain rfl := SilentM.ok.inj h; exact he⟩
      · simp only [hsk, Bool.false_eq_true, ↓reduceIte]
        try dsimp only
        by_cases hreb : Nat.blt (clampDepthWithFO d (exprMetaFO (.forallE ty body mb)).fvarBound (.forallE ty body mb)) d = true
        · simp only [hreb, ↓reduceIte]
          obtain ⟨haEq, haRes⟩ := annotateFinal_sim hfa hwf hrc hnop fuel pre
            (clampDepthWithFO d (exprMetaFO (.forallE ty body mb)).fvarBound (.forallE ty body mb)) (.forallE ty body mb) he
          rw [haEq]
          refine ⟨by close_at0, fun e' h => ?_⟩
          cases ha : annotateFastP ctx.prim fuel (mkTrieOfEnv env) 0 pre
              (clampDepthWithFO d (exprMetaFO (.forallE ty body mb)).fvarBound (.forallE ty body mb)) (.forallE ty body mb) with
          | error _ => (try simp only [ha] at h); exact nomatch h
          | ok o =>
            try dsimp only
            try simp only [ha] at h
            split at h
            · obtain rfl := SilentM.ok.inj h; exact haRes o (haEq.trans ha)
            · exact nomatch h
        · simp only [hreb, Bool.false_eq_true, ↓reduceIte]
          simp only [Expr.constsResolve, Bool.and_eq_true] at he
          obtain ⟨htEq, htRes⟩ := annotateFinal_sim hfa hwf hrc hnop fuel pre d ty he.1
          rw [htEq]
          cases ht' : annotateFastP ctx.prim fuel (mkTrieOfEnv env) 0 pre d ty with
          | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
          | ok ty' =>
            try dsimp only
            have hty'R := htRes ty' (htEq.trans ht')
            have hbIn : (instantiate1FO body (.fvar d ty') 0).constsResolve env = true := by
              rw [instantiate1FO_eq]; exact Expr.constsResolve_instantiate1_gen (v := .fvar d ty') hty'R 0 he.2
            obtain ⟨hbEq, hbRes⟩ := annotateFinal_sim hfa hwf hrc hnop fuel pre (d + 1) _ hbIn
            rw [hbEq]
            cases hb' : annotateFastP ctx.prim fuel (mkTrieOfEnv env) 0 pre (d + 1) _ with
            | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
            | ok body' =>
              try dsimp only
              have hbody'R := hbRes body' (hbEq.trans hb')
              have hmkR : ∀ pw : PropWhen,
                  (Expr.forallE ty' (abstract1FO body' d 0) { mb with pw }).constsResolve env = true := by
                intro pw
                simp only [Expr.constsResolve, Bool.and_eq_true, abstract1FO_eq]
                exact ⟨hty'R, constsResolve_abstract1 d body' 0 hbody'R⟩
              by_cases hpre : (pre || pwWritten mb.pw) = true
              · (rw [if_pos hpre] <;> try rw [if_pos hpre])
                try dsimp only
                exact ⟨rfl, fun e' h => by obtain rfl := SilentM.ok.inj h; exact hmkR mb.pw⟩
              · (rw [if_neg hpre] <;> try rw [if_neg hpre])
                rw [typeSortPWFinal_eq hfa hbody'R, typeSortPWIdx_eq hag]
                cases typeSortPW env.find? body' with
                | some pw =>
                  try dsimp only
                  exact ⟨rfl, fun e' h => by obtain rfl := SilentM.ok.inj h; exact hmkR pw⟩
                | none =>
                  try dsimp only
                  obtain ⟨hsbEq, hsbRes⟩ := hc.inferIO (d + 1) body' hbody'R
                  rw [hsbEq]
                  cases hsb : inferIOFastP ctx.prim fuel (mkTrieOfEnv env) 0 (d + 1) body' with
                  | error _ => (try dsimp only); exact ⟨rfl, fun _ h => nomatch h⟩
                  | ok sb =>
                    try dsimp only
                    rw [(hc.whnf (d + 1) sb (hsbRes sb (hsbEq.trans hsb))).1]
                    cases whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 (d + 1) sb with
                    | error _ => (try dsimp only); exact ⟨rfl, fun _ h => nomatch h⟩
                    | ok wb =>
                      try dsimp only
                      cases exprAsSort? wb with
                      | none => (try dsimp only); exact ⟨rfl, fun _ h => nomatch h⟩
                      | some v =>
                        try dsimp only
                        exact ⟨rfl, fun e' h => by
                          obtain rfl := SilentM.ok.inj h; exact hmkR (Level.zeronessOf v)⟩
    | lam ty body mb =>
      try dsimp only
      by_cases hsk : (pre && !(exprMetaFO (.lam ty body mb)).hasLetProj &&
          Nat.beq (exprMetaFO (.lam ty body mb)).bvarBound 0 &&
          Nat.ble (exprMetaFO (.lam ty body mb)).fvarBound d) = true
      · simp only [hsk, ↓reduceIte]
        exact ⟨trivial, fun e' h => by obtain rfl := SilentM.ok.inj h; exact he⟩
      · simp only [hsk, Bool.false_eq_true, ↓reduceIte]
        try dsimp only
        by_cases hreb : Nat.blt (clampDepthWithFO d (exprMetaFO (.lam ty body mb)).fvarBound (.lam ty body mb)) d = true
        · simp only [hreb, ↓reduceIte]
          obtain ⟨haEq, haRes⟩ := annotateFinal_sim hfa hwf hrc hnop fuel pre
            (clampDepthWithFO d (exprMetaFO (.lam ty body mb)).fvarBound (.lam ty body mb)) (.lam ty body mb) he
          rw [haEq]
          refine ⟨by close_at0, fun e' h => ?_⟩
          cases ha : annotateFastP ctx.prim fuel (mkTrieOfEnv env) 0 pre
              (clampDepthWithFO d (exprMetaFO (.lam ty body mb)).fvarBound (.lam ty body mb)) (.lam ty body mb) with
          | error _ => (try simp only [ha] at h); exact nomatch h
          | ok o =>
            try dsimp only
            try simp only [ha] at h
            split at h
            · obtain rfl := SilentM.ok.inj h; exact haRes o (haEq.trans ha)
            · exact nomatch h
        · simp only [hreb, Bool.false_eq_true, ↓reduceIte]
          simp only [Expr.constsResolve, Bool.and_eq_true] at he
          obtain ⟨htEq, htRes⟩ := annotateFinal_sim hfa hwf hrc hnop fuel pre d ty he.1
          rw [htEq]
          cases ht' : annotateFastP ctx.prim fuel (mkTrieOfEnv env) 0 pre d ty with
          | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
          | ok ty' =>
            try dsimp only
            have hty'R := htRes ty' (htEq.trans ht')
            have hbIn : (instantiate1FO body (.fvar d ty') 0).constsResolve env = true := by
              rw [instantiate1FO_eq]; exact Expr.constsResolve_instantiate1_gen (v := .fvar d ty') hty'R 0 he.2
            obtain ⟨hbEq, hbRes⟩ := annotateFinal_sim hfa hwf hrc hnop fuel pre (d + 1) _ hbIn
            rw [hbEq]
            cases hb' : annotateFastP ctx.prim fuel (mkTrieOfEnv env) 0 pre (d + 1) _ with
            | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
            | ok body' =>
              try dsimp only
              have hbody'R := hbRes body' (hbEq.trans hb')
              have hmkR : ∀ pw : PropWhen,
                  (Expr.lam ty' (abstract1FO body' d 0) { mb with pw }).constsResolve env = true := by
                intro pw
                simp only [Expr.constsResolve, Bool.and_eq_true, abstract1FO_eq]
                exact ⟨hty'R, constsResolve_abstract1 d body' 0 hbody'R⟩
              by_cases hpre : (pre || pwWritten mb.pw) = true
              · (rw [if_pos hpre] <;> try rw [if_pos hpre])
                try dsimp only
                exact ⟨rfl, fun e' h => by obtain rfl := SilentM.ok.inj h; exact hmkR mb.pw⟩
              · (rw [if_neg hpre] <;> try rw [if_neg hpre])
                rw [proofPWFinal_eq hfa hwf hbody'R, proofPWIdx_eq hag]
                cases proofPW env.find? body' with
                | some pw =>
                  try dsimp only
                  exact ⟨rfl, fun e' h => by obtain rfl := SilentM.ok.inj h; exact hmkR pw⟩
                | none =>
                  try dsimp only
                  obtain ⟨hbtEq, hbtRes⟩ := hc.inferIO (d + 1) body' hbody'R
                  rw [hbtEq]
                  cases hbt : inferIOFastP ctx.prim fuel (mkTrieOfEnv env) 0 (d + 1) body' with
                  | error _ => (try dsimp only); exact ⟨rfl, fun _ h => nomatch h⟩
                  | ok bt =>
                    try dsimp only
                    obtain ⟨hbttEq, hbttRes⟩ := hc.inferIO (d + 1) bt (hbtRes bt (hbtEq.trans hbt))
                    rw [hbttEq]
                    cases hbtt : inferIOFastP ctx.prim fuel (mkTrieOfEnv env) 0 (d + 1) bt with
                    | error _ => (try dsimp only); exact ⟨rfl, fun _ h => nomatch h⟩
                    | ok btt =>
                      try dsimp only
                      rw [(hc.whnf (d + 1) btt (hbttRes btt (hbttEq.trans hbtt))).1]
                      cases whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 (d + 1) btt with
                      | error _ => (try dsimp only); exact ⟨rfl, fun _ h => nomatch h⟩
                      | ok wb =>
                        try dsimp only
                        cases exprAsSort? wb with
                        | none => (try dsimp only); exact ⟨rfl, fun _ h => nomatch h⟩
                        | some vb =>
                          try dsimp only
                          exact ⟨rfl, fun e' h => by
                            obtain rfl := SilentM.ok.inj h; exact hmkR (Level.zeronessOf vb)⟩
    | letE ty v b lm =>
      try dsimp only
      by_cases hreb : Nat.blt (clampDepthFO d (.letE ty v b lm)) d = true
      · simp only [hreb, ↓reduceIte]
        obtain ⟨haEq, haRes⟩ := annotateFinal_sim hfa hwf hrc hnop fuel pre
          (clampDepthFO d (.letE ty v b lm)) (.letE ty v b lm) he
        rw [haEq]
        refine ⟨by close_at0, fun e' h => ?_⟩
        cases ha : annotateFastP ctx.prim fuel (mkTrieOfEnv env) 0 pre
            (clampDepthFO d (.letE ty v b lm)) (.letE ty v b lm) with
        | error _ => (try simp only [ha] at h); exact nomatch h
        | ok o =>
          try dsimp only
          try simp only [ha] at h
          split at h
          · obtain rfl := SilentM.ok.inj h; exact haRes o (haEq.trans ha)
          · exact nomatch h
      · simp only [hreb, Bool.false_eq_true, ↓reduceIte]
        simp only [Expr.constsResolve, Bool.and_eq_true] at he
        obtain ⟨htEq, htRes⟩ := annotateFinal_sim hfa hwf hrc hnop fuel pre d ty he.1.1
        rw [htEq]
        cases ht' : annotateFastP ctx.prim fuel (mkTrieOfEnv env) 0 pre d ty with
        | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
        | ok ty' =>
          try dsimp only
          have hty'R := htRes ty' (htEq.trans ht')
          obtain ⟨hityEq, hityRes⟩ := hi.infer d ty' hty'R
          rw [hityEq]
          cases hity : inferFastP ctx.prim fuel (mkTrieOfEnv env) 0 d ty' with
          | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
          | ok sty =>
            try dsimp only
            obtain ⟨hwsEq, _⟩ := hc.whnf d sty (hityRes sty (hityEq.trans hity))
            rw [hwsEq]
            cases whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d sty with
            | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
            | ok w =>
              try dsimp only
              cases exprAsSort? w with
              | none => exact ⟨rfl, fun _ h => nomatch h⟩
              | some _ =>
                try dsimp only
                obtain ⟨hvEq, hvRes⟩ := annotateFinal_sim hfa hwf hrc hnop fuel pre d v he.1.2
                rw [hvEq]
                cases hv' : annotateFastP ctx.prim fuel (mkTrieOfEnv env) 0 pre d v with
                | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                | ok v' =>
                  try dsimp only
                  have hv'R := hvRes v' (hvEq.trans hv')
                  obtain ⟨hivEq, hivRes⟩ := hi.infer d v' hv'R
                  rw [hivEq]
                  cases hiv : inferFastP ctx.prim fuel (mkTrieOfEnv env) 0 d v' with
                  | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                  | ok tv =>
                    try dsimp only
                    rw [hc.defeq d true tv ty' (hivRes tv (hivEq.trans hiv)) hty'R]
                    cases defeqFastP ctx.prim fuel (mkTrieOfEnv env) 0 d true tv ty' with
                    | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                    | ok ok =>
                      try dsimp only
                      cases ok with
                      | false => exact ⟨rfl, fun _ h => nomatch h⟩
                      | true =>
                        try dsimp only
                        have hbvR : (instantiate1FO b v 0).constsResolve env = true := by
                          rw [instantiate1FO_eq]; exact Expr.constsResolve_instantiate1_gen he.1.2 0 he.2
                        exact annotateFinal_sim hfa hwf hrc hnop fuel pre d _ hbvR
    | proj sn i pe =>
      try dsimp only
      by_cases hreb : Nat.blt (clampDepthFO d (.proj sn i pe)) d = true
      · simp only [hreb, ↓reduceIte]
        obtain ⟨haEq, haRes⟩ := annotateFinal_sim hfa hwf hrc hnop fuel pre
          (clampDepthFO d (.proj sn i pe)) (.proj sn i pe) he
        rw [haEq]
        refine ⟨by close_at0, fun e' h => ?_⟩
        cases ha : annotateFastP ctx.prim fuel (mkTrieOfEnv env) 0 pre
            (clampDepthFO d (.proj sn i pe)) (.proj sn i pe) with
        | error _ => (try simp only [ha] at h); exact nomatch h
        | ok o =>
          try dsimp only
          try simp only [ha] at h
          split at h
          · obtain rfl := SilentM.ok.inj h; exact haRes o (haEq.trans ha)
          · exact nomatch h
      · simp only [hreb, Bool.false_eq_true, ↓reduceIte]
        simp only [Expr.constsResolve, Bool.and_eq_true] at he
        obtain ⟨hpeEq, hpeRes⟩ := annotateFinal_sim hfa hwf hrc hnop fuel pre d pe he.2
        rw [hpeEq]
        cases hpe' : annotateFastP ctx.prim fuel (mkTrieOfEnv env) 0 pre d pe with
        | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
        | ok pe' =>
          try dsimp only
          have hpe'R := hpeRes pe' (hpeEq.trans hpe')
          obtain ⟨hiEq, hiRes⟩ := hc.inferIO d pe' hpe'R
          rw [hiEq]
          cases hi' : inferIOFastP ctx.prim fuel (mkTrieOfEnv env) 0 d pe' with
          | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
          | ok tpe =>
            try dsimp only
            obtain ⟨hwEq, hwRes⟩ := hc.whnf d tpe (hiRes tpe (hiEq.trans hi'))
            rw [hwEq]
            cases hw : whnfFastP ctx.prim fuel (mkTrieOfEnv env) 0 d tpe with
            | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
            | ok te =>
              try dsimp only
              have hteRes := hwRes te (hwEq.trans hw)
              have hsp := collectAppSpineAcc_eq te []
              have hfnRes : (collectAppSpineAcc te []).fn.constsResolve env = true := by
                rw [hsp.1]; exact constsResolve_getAppFn hteRes
              try dsimp only
              cases hfn : (collectAppSpineAcc te []).fn with
              | const T us =>
                try dsimp only
                rw [hfn] at hfnRes
                dsimp only [exprAsConst?]
                rw [hfa.findProj hfnRes, EnvAgree.findProj?_eq hag]
                cases env.findProj? T i with
                | none => exact ⟨rfl, fun _ h => nomatch h⟩
                | some entry =>
                  try dsimp only
                  by_cases hcond : (keyEqFO T sn &&
                      Nat.beq (collectAppSpineAcc te []).args.length entry.numParams) = true
                  · (rw [if_pos hcond] <;> try rw [if_pos hcond])
                    refine ⟨by close_at0, fun e' h => ?_⟩
                    obtain rfl := SilentM.ok.inj h
                    simp only [Expr.constsResolve, Bool.and_eq_true]
                    exact ⟨hfnRes, hpe'R⟩
                  · (rw [if_neg hcond] <;> try rw [if_neg hcond]); exact ⟨rfl, fun _ h => nomatch h⟩
              | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
              | lit _ | proj _ _ _ => dsimp only [exprAsConst?]; exact ⟨rfl, fun _ h => nomatch h⟩

/-! ## Part 3: Direct soundness corollaries into `Ix.Kernel.Rules` -/

theorem whnfCoreFinal_sound {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValid ctx.prim env)
    {fuel d : Nat} {e out : Expr md} (he : e.constsResolve env = true)
    (h : whnfCoreFinal fuel ctx d e = .ok out) :
    Rules.Red env d e out ∧ out.constsResolve env = true := by
  obtain ⟨heq, hres⟩ := (coreFinal_sim hfa hwf hrc hnop fuel).whnfCore d e he
  have hresOut := hres out h
  rw [heq] at h
  exact ⟨whnfCoreFast_soundP (mkTrieOfEnv_agree env) (StoreClosed.of_envWF hwf) hprim h, hresOut⟩

theorem whnfFinal_sound {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValid ctx.prim env)
    {fuel d : Nat} {e out : Expr md} (he : e.constsResolve env = true)
    (h : whnfFinal fuel ctx d e = .ok out) :
    Rules.Red env d e out ∧ out.constsResolve env = true := by
  obtain ⟨heq, hres⟩ := (coreFinal_sim hfa hwf hrc hnop fuel).whnf d e he
  have hresOut := hres out h
  rw [heq] at h
  exact ⟨whnfFast_soundP (mkTrieOfEnv_agree env) (StoreClosed.of_envWF hwf) hprim h, hresOut⟩

theorem inferIOFinal_sound {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValid ctx.prim env)
    {fuel d : Nat} {e ty : Expr md} (he : e.constsResolve env = true)
    (h : inferIOFinal fuel ctx d e = .ok ty) :
    Rules.Infer env .io d e ty ∧ ty.constsResolve env = true := by
  obtain ⟨heq, hres⟩ := (coreFinal_sim hfa hwf hrc hnop fuel).inferIO d e he
  have hresTy := hres ty h
  rw [heq] at h
  exact ⟨inferIOFast_soundP (mkTrieOfEnv_agree env) (StoreClosed.of_envWF hwf) hprim h, hresTy⟩

theorem inferFinal_sound {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValid ctx.prim env)
    {fuel d : Nat} {e ty : Expr md} (he : e.constsResolve env = true)
    (h : inferFinal fuel ctx d e = .ok ty) :
    Rules.Infer env .full d e ty ∧ ty.constsResolve env = true := by
  obtain ⟨heq, hres⟩ := (inferFinal_sim hfa hwf hrc hnop fuel).infer d e he
  have hresTy := hres ty h
  rw [heq] at h
  exact ⟨inferFast_soundP (mkTrieOfEnv_agree env) (StoreClosed.of_envWF hwf) hprim h, hresTy⟩

theorem isDefEqFinal_sound {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValid ctx.prim env)
    {fuel d : Nat} {a b : Expr md}
    (ha : a.constsResolve env = true) (hb : b.constsResolve env = true)
    (h : isDefEqFinal fuel ctx d a b = .ok true) :
    Rules.DefEq env d a b := by
  have heq := (coreFinal_sim hfa hwf hrc hnop fuel).defeq d true a b ha hb
  unfold isDefEqFinal at h
  rw [heq] at h
  exact defeqFast_soundP (mkTrieOfEnv_agree env) (StoreClosed.of_envWF hwf) hprim h

theorem ensureSortFinal_sound {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValid ctx.prim env)
    {fuel d : Nat} {e : Expr md} {u : Level} (he : e.constsResolve env = true)
    (h : ensureSortFinal fuel ctx d e = .ok u) :
    Rules.Red env d e (.sort u) := by
  unfold ensureSortFinal at h
  cases hw : whnfFinal fuel ctx d e with
  | error _ => (try simp only [hw] at h); exact nomatch h
  | ok w =>
    try dsimp only
    try simp only [hw] at h
    cases w with
    | sort u₀ =>
      dsimp only [exprAsSort?] at h
      obtain rfl := SilentM.ok.inj h
      exact (whnfFinal_sound hfa hwf hrc hnop hprim he hw).1
    | bvar _ | fvar _ _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => dsimp only [exprAsSort?] at h; exact nomatch h

theorem annotateFinal_sound {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    {fuel : Nat} {pre : Bool} {d : Nat} {e e' : Expr md}
    (he : e.constsResolve env = true)
    (h : annotateFinal fuel ctx pre d e = .ok e') :
    Rules.Annot d e e' ∧ e'.constsResolve env = true := by
  obtain ⟨heq, hres⟩ := annotateFinal_sim hfa hwf hrc hnop fuel pre d e he
  have hresE' := hres e' h
  rw [heq] at h
  exact ⟨annotateFast_soundP (mkTrieOfEnv_agree env) (StoreClosed.of_envWF hwf) h, hresE'⟩

end Ix.Kernel
