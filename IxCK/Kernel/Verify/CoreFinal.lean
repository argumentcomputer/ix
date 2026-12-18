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

private theorem unfoldConstHeadFinal_at0With (natOps : Bool) {t : FinalTrie md} (hz : AllZeroSlots t) (e : Expr md) :
    unfoldConstHeadFinal (mkFinalEnvAt0With natOps t) e = unfoldConstHeadIdx t 0 e := by
  cases e with
  | const n us =>
    unfold unfoldConstHeadFinal unfoldConstHeadIdx
    simp only [mkFinalEnvAt0With, mkFinalEnvWith, hz.finalFind?_eq]
    cases indexedFind? t 0 n with
    | none => rfl
    | some ci => cases ci <;> rfl
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => rfl

private theorem recArityFinal_at0With (natOps : Bool) {t : FinalTrie md} (hz : AllZeroSlots t)
    (n : Key md) (us : List Level) (nArgs : Nat) :
    recArityFinal (mkFinalEnvAt0With natOps t) n us nArgs = recArityIdx t 0 n us nArgs := by
  unfold recArityFinal recArityIdx
  simp only [mkFinalEnvAt0With, mkFinalEnvWith, hz.finalFind?_eq]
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

private theorem andRescueSlotsFinal_at0With (natOps : Bool) {t : FinalTrie md} (hz : AllZeroSlots t)
    (ctor : Key md) (nP : Nat) (ust : List Level) :
    andRescueSlotsFinal (mkFinalEnvAt0With natOps t) ctor nP ust =
      andRescueSlotsPure t 0 ctor nP ust := by
  unfold andRescueSlotsFinal andRescueSlotsPure andRescueSlotOkFinal andRescueSlotOkPure
  simp only [mkFinalEnvAt0With, mkFinalEnvWith, hz.finalFindProj?_eq]
  close_at0

private theorem andRescueSlotsFinal_eq {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hand : (env.find? andName).isSome = true)
    (ctor : Key md) (nP : Nat) (ust : List Level) :
    andRescueSlotsFinal ctx ctor nP ust =
      andRescueSlotsPure (mkTrieOfEnv env) 0 ctor nP ust := by
  unfold andRescueSlotsFinal andRescueSlotsPure andRescueSlotOkFinal andRescueSlotOkPure
  rw [hfa.findProj hand, hfa.findProj hand,
    EnvAgree.findProj?_eq (mkTrieOfEnv_agree env), EnvAgree.findProj?_eq (mkTrieOfEnv_agree env)]
  close_at0

private theorem rescuePlanFinal_at0With (natOps : Bool) {t : FinalTrie md} (hz : AllZeroSlots t)
    (rules : List (RecRule md)) (major : Expr md) :
    rescuePlanFinal (mkFinalEnvAt0With natOps t) rules major = rescuePlanIdx t 0 rules major := by
  unfold rescuePlanFinal rescuePlanIdx
  rw [isCtorAppFinal_at0With natOps hz major]
  simp only [mkFinalEnvAt0With, mkFinalEnvWith, hz.finalFind?_eq]
  close_at0

private theorem iotaRecHeadFinal_at0With (natOps : Bool) {t : FinalTrie md} (hz : AllZeroSlots t) (e : Expr md) :
    iotaRecHeadFinal (mkFinalEnvAt0With natOps t) e = iotaRecHeadIdx t 0 e := by
  unfold iotaRecHeadFinal iotaRecHeadIdx
  simp only [mkFinalEnvAt0With, mkFinalEnvWith, hz.finalFind?_eq]
  close_at0

private theorem iotaMajorRuleFinal_at0With (natOps : Bool) {t : FinalTrie md} (hz : AllZeroSlots t)
    (rules : List (RecRule md)) (major : Expr md) :
    iotaMajorRuleFinal (mkFinalEnvAt0With natOps t) rules major = iotaMajorRuleIdx t 0 rules major := by
  unfold iotaMajorRuleFinal iotaMajorRuleIdx
  simp only [mkFinalEnvAt0With, mkFinalEnvWith, hz.finalFind?_eq]
  close_at0

private theorem structEtaHeadFinal_at0With (natOps : Bool) {t : FinalTrie md} (hz : AllZeroSlots t)
    (a wtb : Expr md) :
    structEtaHeadFinal (mkFinalEnvAt0With natOps t) a wtb = structEtaHeadIdx t 0 a wtb := by
  unfold structEtaHeadFinal structEtaHeadIdx
  have h1 : ∀ k, finalFind? (mkFinalEnvAt0With natOps t).trie k = indexedFind? t 0 k := hz.finalFind?_eq
  simp only [h1, towerSlotsAllFinal_at0With natOps hz, recSlotsAllFinal_at0With natOps hz]
  close_at0

private theorem structUnitHeadFinal_at0With (natOps : Bool) {t : FinalTrie md} (hz : AllZeroSlots t)
    (wta : Expr md) :
    structUnitHeadFinal (mkFinalEnvAt0With natOps t) wta = structUnitHeadIdx t 0 wta := by
  unfold structUnitHeadFinal structUnitHeadIdx
  simp only [mkFinalEnvAt0With, mkFinalEnvWith, hz.finalFind?_eq]
  close_at0

private theorem natAddSuccStepFinal_at0With (natOps : Bool) {t : FinalTrie md} (hz : AllZeroSlots t) (e : Expr md) :
    natAddSuccStepFinal (mkFinalEnvAt0With natOps t) e =
      if natOps then natAddSuccStepIdx t 0 e else none := by
  unfold natAddSuccStepFinal natAddSuccStepIdx
  have hnat : (mkFinalEnvAt0With natOps t).hasNat = natLitSupportedIdx t 0 := rfl
  simp only [hnat, natAddTyOkFinal_at0With natOps hz]
  cases natOps <;> simp only [Bool.false_and, Bool.true_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte] <;> close_at0

private theorem recHeadFinal_at0With (natOps : Bool) {t : FinalTrie md} (hz : AllZeroSlots t)
    (n : Key md) (us : List Level) (args : List (Expr md)) :
    recHeadFinal (mkFinalEnvAt0With natOps t) n us args = recHeadIdx t 0 n us args := by
  unfold recHeadFinal recHeadIdx
  simp only [mkFinalEnvAt0With, mkFinalEnvWith, hz.finalFind?_eq]
  close_at0

private theorem closedCtorHeadFinal_at0With (natOps : Bool) {t : FinalTrie md} (hz : AllZeroSlots t) (e : Expr md) :
    closedCtorHeadFinal (mkFinalEnvAt0With natOps t) e = closedCtorHeadIdx t 0 e := by
  unfold closedCtorHeadFinal closedCtorHeadIdx
  simp only [ctorShortcutHeadFinal_at0With natOps hz]
  close_at0

private theorem classifyCtorPairFinal_at0With (natOps : Bool) {t : FinalTrie md} (hz : AllZeroSlots t)
    (a b : Expr md) :
    classifyCtorPairFinal (mkFinalEnvAt0With natOps t) a b = classifyCtorPairIdx t 0 a b := by
  unfold classifyCtorPairFinal classifyCtorPairIdx
  simp only [closedCtorHeadFinal_at0With natOps hz]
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

private theorem recHeadFinal_eq {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) {n : Key md} (hn : (env.find? n).isSome = true)
    (us : List Level) (args : List (Expr md)) :
    recHeadFinal ctx n us args = recHeadIdx (mkTrieOfEnv env) 0 n us args := by
  unfold recHeadFinal recHeadIdx
  rw [hfa.find_of_isSome hn, mkTrieOfEnv_agree env n]
  close_at0

private theorem closedCtorHeadFinal_eq {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env) {e : Expr md}
    (he : e.constsResolve env = true) :
    closedCtorHeadFinal ctx e = closedCtorHeadIdx (mkTrieOfEnv env) 0 e := by
  cases e with
  | const c us =>
    unfold closedCtorHeadFinal closedCtorHeadIdx
    dsimp only
    rw [ctorShortcutHeadFinal_eq hfa hwf he]
    close_at0
  | app f a =>
    unfold closedCtorHeadFinal closedCtorHeadIdx
    dsimp only
    have hsp := collectAppSpineRev_eq (.app f a)
    have hfn := constsResolve_getAppFn he
    rw [← hsp.1] at hfn
    cases hf : (collectAppSpineRev (.app f a)).fn with
    | const c us =>
      rw [hf] at hfn; dsimp only
      rw [ctorShortcutHeadFinal_eq hfa hwf hfn]
      close_at0
    | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl
  | bvar _ | fvar _ _ | sort _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _
  | proj _ _ _ => rfl

private theorem classifyCtorPairFinal_eq {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env) {a b : Expr md}
    (ha : a.constsResolve env = true) (hb : b.constsResolve env = true) :
    classifyCtorPairFinal ctx a b = classifyCtorPairIdx (mkTrieOfEnv env) 0 a b := by
  unfold classifyCtorPairFinal classifyCtorPairIdx
  rw [closedCtorHeadFinal_eq hfa hwf ha, closedCtorHeadFinal_eq hfa hwf hb]
  close_at0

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
  have hsp := collectAppSpineRev_eq wta
  have hfn := constsResolve_getAppFn hw
  rw [← hsp.1] at hfn
  cases hf : (collectAppSpineRev wta).fn with
  | const n us =>
    rw [hf] at hfn
    dsimp only [exprAsConst?]
    rw [hfa.find_of_isSome hfn, mkTrieOfEnv_agree env n]
    close_at0
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => rfl

/-! ## Part 1: Exact counter-`0` equivalence (`AllZeroSlots`) -/

private structure CoreFinalAt0 (natOps : Bool) (t : FinalTrie md) (fuel : Nat) : Prop where
  reduceNat : ∀ d e, reduceNatFinal fuel (mkFinalEnvAt0With natOps t) d e = reduceNatFastP { natOps } fuel t 0 d e
  iotaRec : ∀ d h, iotaRecFinal fuel (mkFinalEnvAt0With natOps t) d h = iotaRecFastP { natOps } fuel t 0 d h
  majorToCtor : ∀ d rules major,
    majorToCtorFinal fuel (mkFinalEnvAt0With natOps t) d rules major = majorToCtorFastP { natOps } fuel t 0 d rules major
  structEtaCertWith : ∀ d a b wtb,
    structEtaCertWithFinal fuel (mkFinalEnvAt0With natOps t) d a b wtb = structEtaCertWithFastP { natOps } fuel t 0 d a b wtb
  reduceProjCore : ∀ d sn i c,
    reduceProjCoreFinal fuel (mkFinalEnvAt0With natOps t) d sn i c =
      reduceProjCoreFastP { natOps } fuel t 0 d sn i c
  tryUnfoldProjApp : ∀ d e,
    tryUnfoldProjAppFinal fuel (mkFinalEnvAt0With natOps t) d e =
      tryUnfoldProjAppFastP { natOps } fuel t 0 d e
  lazyDeltaProj : ∀ d sn i a b,
    lazyDeltaProjFinal fuel (mkFinalEnvAt0With natOps t) d sn i a b =
      lazyDeltaProjFastP { natOps } fuel t 0 d sn i a b
  defeqCore : ∀ d r a b,
    defeqCoreFinal fuel (mkFinalEnvAt0With natOps t) d r a b = defeqCoreFastP { natOps } fuel t 0 d r a b
  whnfCore : ∀ d cheap e,
    whnfCoreFinal fuel (mkFinalEnvAt0With natOps t) d cheap e = whnfCoreFastP { natOps } fuel t 0 d cheap e
  inferIO : ∀ d e, inferIOFinal fuel (mkFinalEnvAt0With natOps t) d e = inferIOFastP { natOps } fuel t 0 d e
  structUnitCert : ∀ d a b,
    structUnitCertFinal fuel (mkFinalEnvAt0With natOps t) d a b = structUnitCertFastP { natOps } fuel t 0 d a b
  proofIrrel : ∀ d a b,
    proofIrrelFinal fuel (mkFinalEnvAt0With natOps t) d a b = proofIrrelFastP { natOps } fuel t 0 d a b
  propIrrel : ∀ d a b,
    propIrrelFinal fuel (mkFinalEnvAt0With natOps t) d a b = propIrrelFastP { natOps } fuel t 0 d a b
  stuckIrrel : ∀ d a b,
    stuckIrrelFinal fuel (mkFinalEnvAt0With natOps t) d a b = stuckIrrelFastP { natOps } fuel t 0 d a b
  defeqStuck : ∀ d a b,
    defeqStuckFinal fuel (mkFinalEnvAt0With natOps t) d a b = defeqStuckFastP { natOps } fuel t 0 d a b
  whnf : ∀ d e, whnfFinal fuel (mkFinalEnvAt0With natOps t) d e = whnfFastP { natOps } fuel t 0 d e
  iotaCertsSpine : ∀ d lic ty subsRev args,
    iotaCertsSpineFinal fuel (mkFinalEnvAt0With natOps t) d lic ty subsRev args =
      iotaCertsSpineFastP { natOps } fuel t 0 d lic ty subsRev args
  structEtaProjCerts : ∀ d T us' targs b lpsT idxs,
    structEtaProjCertsFinal fuel (mkFinalEnvAt0With natOps t) d T us' targs b lpsT idxs =
      structEtaProjCertsFastP { natOps } fuel t 0 d T us' targs b lpsT idxs
  etaCert : ∀ d ty₁ body₁ m₁ b,
    etaCertFinal fuel (mkFinalEnvAt0With natOps t) d ty₁ body₁ m₁ b =
      etaCertFastP { natOps } fuel t 0 d ty₁ body₁ m₁ b
  defEqList : ∀ d as bs,
    defEqListFinal fuel (mkFinalEnvAt0With natOps t) d as bs = defEqListFastP { natOps } fuel t 0 d as bs
  defeq : ∀ d r a b,
    defeqFinal fuel (mkFinalEnvAt0With natOps t) d r a b = defeqFastP { natOps } fuel t 0 d r a b
  whnfBetaSpine : ∀ d cheap fn subsRev args,
    whnfBetaSpineFinal fuel (mkFinalEnvAt0With natOps t) d cheap fn subsRev args =
      whnfBetaSpineFastP { natOps } fuel t 0 d cheap fn subsRev args
  inferIOAppSpine : ∀ d fnTy subsRev args,
    inferIOAppSpineFinal fuel (mkFinalEnvAt0With natOps t) d fnTy subsRev args =
      inferIOAppSpineFastP { natOps } fuel t 0 d fnTy subsRev args
  inferIOForallTele : ∀ d e fvsRev,
    inferIOForallTeleFinal fuel (mkFinalEnvAt0With natOps t) d e fvsRev =
      inferIOForallTeleFastP { natOps } fuel t 0 d e fvsRev
  inferIOLamTele : ∀ baseDepth k e fvsRev,
    inferIOLamTeleFinal fuel (mkFinalEnvAt0With natOps t) baseDepth k e fvsRev =
      inferIOLamTeleFastP { natOps } fuel t 0 baseDepth k e fvsRev
  defeqTele : ∀ d isForall a b fvsRev,
    defeqTeleFinal fuel (mkFinalEnvAt0With natOps t) d isForall a b fvsRev =
      defeqTeleFastP { natOps } fuel t 0 d isForall a b fvsRev

private theorem strLitWhnfStepFinal_at0With (natOps : Bool) {t : FinalTrie md} (hz : AllZeroSlots t) (s : String) :
    strLitWhnfStepFinal (mkFinalEnvAt0With natOps t) s = strLitWhnfStepIdx t 0 s := by
  unfold strLitWhnfStepFinal strLitWhnfStepIdx
  have hstr : (mkFinalEnvAt0With natOps t).hasStr = strLitSupportedIdx t 0 := rfl
  rw [hstr]
  by_cases hs : strLitSupportedIdx t 0 = true
  · rw [if_pos hs, if_pos hs]
    dsimp only
    rw [unfoldDefinitionFinal_at0With natOps hz]
    cases unfoldDefinitionIdx t 0 (strLitToConstructorFO s) <;> rfl
  · rw [if_neg hs, if_neg hs]

private theorem strLitDefEqStepLFinal_at0With (natOps : Bool) {t : FinalTrie md} (hz : AllZeroSlots t)
    (st : String) (b' : Expr md) :
    strLitDefEqStepLFinal (mkFinalEnvAt0With natOps t) st b' = strLitDefEqStepLIdx t 0 st b' := by
  unfold strLitDefEqStepLFinal strLitDefEqStepLIdx
  have hstr : (mkFinalEnvAt0With natOps t).hasStr = strLitSupportedIdx t 0 := rfl
  rw [hstr]
  by_cases hs : strLitSupportedIdx t 0 = true
  · rw [if_pos hs, if_pos hs]
    rw [unfoldDefinitionFinal_at0With natOps hz]
    cases unfoldDefinitionIdx t 0 (strLitToConstructorFO st) with
    | some _ => rfl
    | none => cases matchStringOfListFO b' <;> rfl
  · rw [if_neg hs, if_neg hs]

private theorem strLitDefEqStepRFinal_at0With (natOps : Bool) {t : FinalTrie md} (hz : AllZeroSlots t)
    (a' : Expr md) (st : String) :
    strLitDefEqStepRFinal (mkFinalEnvAt0With natOps t) a' st = strLitDefEqStepRIdx t 0 a' st := by
  unfold strLitDefEqStepRFinal strLitDefEqStepRIdx
  have hstr : (mkFinalEnvAt0With natOps t).hasStr = strLitSupportedIdx t 0 := rfl
  rw [hstr]
  by_cases hs : strLitSupportedIdx t 0 = true
  · rw [if_pos hs, if_pos hs]
    rw [unfoldDefinitionFinal_at0With natOps hz]
    cases unfoldDefinitionIdx t 0 (strLitToConstructorFO st) with
    | some _ => rfl
    | none => cases matchStringOfListFO a' <;> rfl
  · rw [if_neg hs, if_neg hs]

private theorem reducePrimFinal_at0With (natOps : Bool) (fuel : Nat) (t : FinalTrie md) (d : Nat) (e : Expr md) :
    reducePrimFinal fuel (mkFinalEnvAt0With natOps t) d e = reducePrimFastP { natOps } fuel t 0 d e := by
  cases fuel with
  | zero => simp only [reducePrimFinal, reducePrimFastP]
  | succ fuel =>
    unfold reducePrimFinal reducePrimFastP
    have hprim0 : (mkFinalEnvAt0With natOps t).prim = PrimEnable.none := rfl
    have hcl0 : classifyPrimRedFO { natOps } e = .none := by
      cases e with
      | app f _ =>
        unfold classifyPrimRedFO
        cases f with
        | const k us =>
          cases us with
          | nil =>
            cases k with
            | role r => cases r <;> rfl
            | id _ | aux _ _ => rfl
          | cons _ _ => rfl
        | app f1 _ =>
          cases f1 with
          | const k us =>
            cases us with
            | nil =>
              cases k with
              | role r => cases r <;> rfl
              | id _ | aux _ _ => rfl
            | cons _ _ => rfl
          | app f2 _ =>
            cases f2 with
            | const k us =>
              cases us with
              | nil =>
                cases k with
                | role r => cases r <;> rfl
                | id _ | aux _ _ => rfl
              | cons _ _ => rfl
            | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _
            | letE _ _ _ _ | lit _ | proj _ _ _ => rfl
          | bvar _ | fvar _ _ | sort _ | lam _ _ _ | forallE _ _ _
          | letE _ _ _ _ | lit _ | proj _ _ _ => rfl
        | bvar _ | fvar _ _ | sort _ | lam _ _ _ | forallE _ _ _
        | letE _ _ _ _ | lit _ | proj _ _ _ => rfl
      | bvar _ | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _
      | letE _ _ _ _ | lit _ | proj _ _ _ => rfl
    rw [hprim0, classifyPrimRedFO_none, hcl0]

private theorem coreFinal_at0With (natOps : Bool) {t : FinalTrie md} (hz : AllZeroSlots t) :
    ∀ fuel : Nat, CoreFinalAt0 natOps t fuel
  | 0 =>
    { reduceNat := fun _ _ => by simp only [reduceNatFinal, reduceNatFastP]
      iotaRec := fun _ _ => by simp only [iotaRecFinal, iotaRecFastP]
      majorToCtor := fun _ _ _ => by simp only [majorToCtorFinal, majorToCtorFastP]
      structEtaCertWith := fun _ _ _ _ => by simp only [structEtaCertWithFinal, structEtaCertWithFastP]
      reduceProjCore := fun _ _ _ _ => by simp only [reduceProjCoreFinal, reduceProjCoreFastP]
      tryUnfoldProjApp := fun _ _ => by simp only [tryUnfoldProjAppFinal, tryUnfoldProjAppFastP]
      lazyDeltaProj := fun _ _ _ _ _ => by simp only [lazyDeltaProjFinal, lazyDeltaProjFastP]
      defeqCore := fun _ _ _ _ => by simp only [defeqCoreFinal, defeqCoreFastP]
      whnfCore := fun _ _ _ => by simp only [whnfCoreFinal, whnfCoreFastP]
      inferIO := fun _ _ => by simp only [inferIOFinal, inferIOFastP]
      structUnitCert := fun _ _ _ => by simp only [structUnitCertFinal, structUnitCertFastP]
      proofIrrel := fun _ _ _ => by simp only [proofIrrelFinal, proofIrrelFastP]
      propIrrel := fun _ _ _ => by simp only [propIrrelFinal, propIrrelFastP]
      stuckIrrel := fun _ _ _ => by simp only [stuckIrrelFinal, stuckIrrelFastP]
      defeqStuck := fun _ _ _ => by simp only [defeqStuckFinal, defeqStuckFastP]
      whnf := fun _ _ => by simp only [whnfFinal, whnfFastP]
      iotaCertsSpine := fun _ _ _ _ _ => by simp only [iotaCertsSpineFinal, iotaCertsSpineFastP]
      structEtaProjCerts := fun _ _ _ _ _ _ _ => by simp only [structEtaProjCertsFinal, structEtaProjCertsFastP]
      etaCert := fun _ _ _ _ _ => by simp only [etaCertFinal, etaCertFastP]
      defEqList := fun _ _ _ => by simp only [defEqListFinal, defEqListFastP]
      defeq := fun _ _ _ _ => by simp only [defeqFinal, defeqFastP]
      whnfBetaSpine := fun _ _ _ _ _ => by simp only [whnfBetaSpineFinal, whnfBetaSpineFastP]
      inferIOAppSpine := fun _ _ _ _ => by simp only [inferIOAppSpineFinal, inferIOAppSpineFastP]
      inferIOForallTele := fun _ _ _ => by simp only [inferIOForallTeleFinal, inferIOForallTeleFastP]
      inferIOLamTele := fun _ _ _ _ => by simp only [inferIOLamTeleFinal, inferIOLamTeleFastP]
      defeqTele := fun _ _ _ _ _ => by simp only [defeqTeleFinal, defeqTeleFastP] }
  | fuel + 1 =>
    let ih := coreFinal_at0With natOps hz fuel
    have hff : ∀ k, finalFind? (mkFinalEnvAt0With natOps t).trie k = indexedFind? t 0 k := hz.finalFind?_eq
    have hfp : ∀ sn i, finalFindProj? (mkFinalEnvAt0With natOps t).trie sn i = indexedFindProj? t 0 sn i :=
      hz.finalFindProj?_eq
    have hnat : (mkFinalEnvAt0With natOps t).hasNat = natLitSupportedIdx t 0 := rfl
    have hstr : (mkFinalEnvAt0With natOps t).hasStr = strLitSupportedIdx t 0 := rfl
    { reduceNat := fun d e => by
        unfold reduceNatFinal reduceNatFastP
        simp only [hnat, natOpStoredFinal_at0With natOps hz, natAddTyOkFinal_at0With natOps hz, ih.whnf,
          reducePrimFinal_at0With]
        cases natOps <;> simp only [Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true] <;> close_at0
      iotaRec := fun d h => by
        unfold iotaRecFinal iotaRecFastP
        simp only [litToCtorIfNatFinal_at0With, natAddSuccStepFinal_at0With natOps hz,
          iotaMajorRuleFinal_at0With natOps hz, strLitWhnfStepFinal_at0With natOps hz, ih.whnf, ih.majorToCtor,
          ih.iotaCertsSpine, ih.defEqList]
        close_at0
      majorToCtor := fun d rules major => by
        unfold majorToCtorFinal majorToCtorFastP
        simp only [rescuePlanFinal_at0With natOps hz, towerSlotsAllFinal_at0With natOps hz, recSlotsAllFinal_at0With natOps hz,
          etaFabArgsEFinal_at0With natOps hz, andRescueSlotsFinal_at0With natOps hz, ih.inferIO, ih.whnf,
          ih.iotaCertsSpine, ih.defeq, ih.proofIrrel, ih.structEtaCertWith]
        close_at0
      structEtaCertWith := fun d a b wtb => by
        unfold structEtaCertWithFinal structEtaCertWithFastP
        simp only [structEtaHeadFinal_at0With natOps hz, towerSlotsAllFinal_at0With natOps hz, etaProjsFinal_at0With natOps hz,
          ih.iotaCertsSpine, ih.structEtaProjCerts, ih.defEqList]
        close_at0
      reduceProjCore := fun d sn i c => by
        unfold reduceProjCoreFinal reduceProjCoreFastP
        simp only [hfp, hff, strLitWhnfStepFinal_at0With natOps hz, ih.whnf, ih.iotaCertsSpine]
        close_at0
      tryUnfoldProjApp := fun d e => by
        unfold tryUnfoldProjAppFinal tryUnfoldProjAppFastP
        simp only [ih.whnfCore]
        close_at0
      lazyDeltaProj := fun d sn i a b => by
        unfold lazyDeltaProjFinal lazyDeltaProjFastP
        simp only [unfoldInfoFinal_at0With natOps hz, ih.tryUnfoldProjApp, ih.whnfCore,
          ih.lazyDeltaProj, ih.defEqList, ih.reduceProjCore, ih.defeq]
        close_at0
      defeqCore := fun d r a b => by
        unfold defeqCoreFinal defeqCoreFastP
        simp only [hnat, natAddTyOkFinal_at0With natOps hz, proofFastPairFinal_at0With natOps hz, unfoldInfoFinal_at0With natOps hz,
          ih.reduceNat, ih.whnfCore, ih.defeqCore, ih.defeq, ih.defEqList, ih.propIrrel,
          ih.stuckIrrel, ih.defeqStuck, ih.defeqTele, ih.tryUnfoldProjApp, ih.lazyDeltaProj]
        cases natOps <;> simp only [Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true] <;> close_at0
      whnfCore := fun d cheap e => by
        unfold whnfCoreFinal whnfCoreFastP
        cases e <;> simp only [recHeadFinal_at0With natOps hz,
          ih.whnfCore, ih.whnfBetaSpine, ih.iotaRec, ih.whnf, ih.reduceProjCore] <;> close_at0
      inferIO := fun d e => by
        unfold inferIOFinal inferIOFastP
        cases e <;> simp only [hff, hnat, hstr, hfp, hasFvarFO, bvarBoundFO, fvarBoundFO,
          Bool.not_not, typeSortPWFinal_at0With natOps hz, ih.inferIO, ih.whnf, ih.inferIOAppSpine,
          ih.inferIOForallTele, ih.inferIOLamTele] <;> close_at0
      structUnitCert := fun d a b => by
        unfold structUnitCertFinal structUnitCertFastP
        simp only [structUnitHeadFinal_at0With natOps hz, ih.inferIO, ih.whnf, ih.defeq, ih.iotaCertsSpine]
        close_at0
      proofIrrel := fun d a b => by
        unfold proofIrrelFinal proofIrrelFastP
        simp only [isUnitLikeTyFinal_at0With, ih.inferIO, ih.whnf, ih.defeq, ih.structUnitCert]
        close_at0
      propIrrel := fun d a b => by
        unfold propIrrelFinal propIrrelFastP
        simp only [proofFastPairFinal_at0With natOps hz, ih.inferIO, ih.whnf]
        close_at0
      stuckIrrel := fun d a b => by
        unfold stuckIrrelFinal stuckIrrelFastP
        simp only [etaCtorShapeFinal_at0With natOps hz, ih.inferIO, ih.whnf, ih.structEtaCertWith,
          ih.structUnitCert, ih.proofIrrel]
        close_at0
      defeqStuck := fun d a b => by
        unfold defeqStuckFinal defeqStuckFastP
        simp only [strLitDefEqStepLFinal_at0With natOps hz, strLitDefEqStepRFinal_at0With natOps hz,
          ih.defeq, ih.etaCert, ih.defEqList, ih.stuckIrrel, ih.defeqTele]
        close_at0
      whnf := fun d e => by
        unfold whnfFinal whnfFastP
        simp only [unfoldConstHeadFinal_at0With natOps hz, unfoldDefinitionFinal_at0With natOps hz, ih.whnf,
          ih.whnfCore, ih.reduceNat]
        close_at0
      iotaCertsSpine := fun d lic ty subsRev args => by
        unfold iotaCertsSpineFinal iotaCertsSpineFastP
        simp only [ih.whnf, ih.inferIO, ih.defeq, ih.iotaCertsSpine]
        close_at0
      structEtaProjCerts := fun d T us' targs b lpsT idxs => by
        unfold structEtaProjCertsFinal structEtaProjCertsFastP
        simp only [hff, ih.iotaCertsSpine, ih.structEtaProjCerts]
        close_at0
      etaCert := fun d ty₁ body₁ m₁ b => by
        unfold etaCertFinal etaCertFastP
        simp only [ih.inferIO, ih.whnf, ih.defeq]
        close_at0
      defEqList := fun d as bs => by
        unfold defEqListFinal defEqListFastP
        simp only [ih.defeq, ih.defEqList]
        close_at0
      defeq := fun d r a b => by
        unfold defeqFinal defeqFastP
        simp only [proofFastPairFinal_at0With natOps hz, classifyCtorPairFinal_at0With natOps hz,
          closedCtorHeadFinal_at0With natOps hz, ih.whnf, ih.whnfCore, ih.defeq, ih.defeqCore]
        close_at0
      whnfBetaSpine := fun d cheap fn subsRev args => by
        unfold whnfBetaSpineFinal whnfBetaSpineFastP
        simp only [ih.inferIO, ih.defeq, ih.whnfCore, ih.whnfBetaSpine]
        close_at0
      inferIOAppSpine := fun d fnTy subsRev args => by
        unfold inferIOAppSpineFinal inferIOAppSpineFastP
        simp only [ih.inferIO, ih.defeq, ih.whnf, ih.inferIOAppSpine]
        close_at0
      inferIOForallTele := fun d e fvsRev => by
        unfold inferIOForallTeleFinal inferIOForallTeleFastP
        simp only [ih.inferIO, ih.whnf, ih.inferIOForallTele]
        close_at0
      inferIOLamTele := fun baseDepth k e fvsRev => by
        unfold inferIOLamTeleFinal inferIOLamTeleFastP
        simp only [typeSortPWFinal_at0With natOps hz, ih.inferIOLamTele, ih.inferIO, ih.whnf]
        close_at0
      defeqTele := fun d isForall a b fvsRev => by
        unfold defeqTeleFinal defeqTeleFastP
        simp only [ih.defeq, ih.defeqTele]
        close_at0 }

private structure InferFinalAt0 (natOps : Bool) (t : FinalTrie md) (fuel : Nat) : Prop where
  infer : ∀ d e, inferFinal fuel (mkFinalEnvAt0With natOps t) d e = inferFastP { natOps } fuel t 0 d e
  inferAppSpine : ∀ d fnTy subsRev args,
    inferAppSpineFinal fuel (mkFinalEnvAt0With natOps t) d fnTy subsRev args =
      inferAppSpineFastP { natOps } fuel t 0 d fnTy subsRev args
  inferForallTele : ∀ d e fvsRev,
    inferForallTeleFinal fuel (mkFinalEnvAt0With natOps t) d e fvsRev =
      inferForallTeleFastP { natOps } fuel t 0 d e fvsRev
  inferLamTele : ∀ baseDepth k e fvsRev,
    inferLamTeleFinal fuel (mkFinalEnvAt0With natOps t) baseDepth k e fvsRev =
      inferLamTeleFastP { natOps } fuel t 0 baseDepth k e fvsRev

private theorem inferFinal_at0With (natOps : Bool) {t : FinalTrie md} (hz : AllZeroSlots t) :
    ∀ fuel : Nat, InferFinalAt0 natOps t fuel
  | 0 =>
    { infer := fun _ _ => by simp only [inferFinal, inferFastP]
      inferAppSpine := fun _ _ _ _ => by simp only [inferAppSpineFinal, inferAppSpineFastP]
      inferForallTele := fun _ _ _ => by simp only [inferForallTeleFinal, inferForallTeleFastP]
      inferLamTele := fun _ _ _ _ => by simp only [inferLamTeleFinal, inferLamTeleFastP] }
  | fuel + 1 =>
    let ih := inferFinal_at0With natOps hz fuel
    let hc := coreFinal_at0With natOps hz fuel
    have hff : ∀ k, finalFind? (mkFinalEnvAt0With natOps t).trie k = indexedFind? t 0 k := hz.finalFind?_eq
    have hfp : ∀ sn i, finalFindProj? (mkFinalEnvAt0With natOps t).trie sn i = indexedFindProj? t 0 sn i :=
      hz.finalFindProj?_eq
    have hnat : (mkFinalEnvAt0With natOps t).hasNat = natLitSupportedIdx t 0 := rfl
    have hstr : (mkFinalEnvAt0With natOps t).hasStr = strLitSupportedIdx t 0 := rfl
    { infer := fun d e => by
        unfold inferFinal inferFastP
        cases e <;> simp only [hff, hnat, hstr, hfp, hasFvarFO, bvarBoundFO, fvarBoundFO,
          Bool.not_not, typeSortPWFinal_at0With natOps hz, ih.infer, ih.inferAppSpine,
          ih.inferForallTele, ih.inferLamTele, hc.whnf, hc.defeq, hc.inferIO] <;> close_at0
      inferAppSpine := fun d fnTy subsRev args => by
        unfold inferAppSpineFinal inferAppSpineFastP
        simp only [hc.whnf, ih.infer, hc.defeq, ih.inferAppSpine]
        close_at0
      inferForallTele := fun d e fvsRev => by
        unfold inferForallTeleFinal inferForallTeleFastP
        simp only [ih.infer, hc.whnf, ih.inferForallTele]
        close_at0
      inferLamTele := fun baseDepth k e fvsRev => by
        unfold inferLamTeleFinal inferLamTeleFastP
        simp only [typeSortPWFinal_at0With natOps hz, ih.infer, hc.whnf, ih.inferLamTele, hc.inferIO]
        close_at0 }

theorem whnfFinal_at0With (natOps : Bool) {t : FinalTrie md} (hz : AllZeroSlots t) (fuel d : Nat) (e : Expr md) :
    whnfFinal fuel (mkFinalEnvAt0With natOps t) d e = whnfFastP { natOps } fuel t 0 d e :=
  (coreFinal_at0With natOps hz fuel).whnf d e

theorem whnfFinal_at0 {t : FinalTrie md} (hz : AllZeroSlots t) (fuel d : Nat) (e : Expr md) :
    whnfFinal fuel (mkFinalEnvAt0 t) d e = whnfFast fuel t 0 d e :=
  whnfFinal_at0With true hz fuel d e

theorem inferIOFinal_at0With (natOps : Bool) {t : FinalTrie md} (hz : AllZeroSlots t) (fuel d : Nat) (e : Expr md) :
    inferIOFinal fuel (mkFinalEnvAt0With natOps t) d e = inferIOFastP { natOps } fuel t 0 d e :=
  (coreFinal_at0With natOps hz fuel).inferIO d e

theorem inferIOFinal_at0 {t : FinalTrie md} (hz : AllZeroSlots t) (fuel d : Nat) (e : Expr md) :
    inferIOFinal fuel (mkFinalEnvAt0 t) d e = inferIOFast fuel t 0 d e :=
  inferIOFinal_at0With true hz fuel d e

theorem inferFinal_eq_at0With (natOps : Bool) {t : FinalTrie md} (hz : AllZeroSlots t) (fuel d : Nat) (e : Expr md) :
    inferFinal fuel (mkFinalEnvAt0With natOps t) d e = inferFastP { natOps } fuel t 0 d e :=
  (inferFinal_at0With natOps hz fuel).infer d e

theorem inferFinal_eq_at0 {t : FinalTrie md} (hz : AllZeroSlots t) (fuel d : Nat) (e : Expr md) :
    inferFinal fuel (mkFinalEnvAt0 t) d e = inferFast fuel t 0 d e :=
  inferFinal_eq_at0With true hz fuel d e

theorem isDefEqFinal_at0With (natOps : Bool) {t : FinalTrie md} (hz : AllZeroSlots t) (fuel d : Nat) (a b : Expr md) :
    isDefEqFinal fuel (mkFinalEnvAt0With natOps t) d a b = isDefEqFastP { natOps } fuel t 0 d a b :=
  (coreFinal_at0With natOps hz fuel).defeq d true a b

theorem isDefEqFinal_at0 {t : FinalTrie md} (hz : AllZeroSlots t) (fuel d : Nat) (a b : Expr md) :
    isDefEqFinal fuel (mkFinalEnvAt0 t) d a b = isDefEqFast fuel t 0 d a b :=
  isDefEqFinal_at0With true hz fuel d a b

theorem ensureSortFinal_at0With (natOps : Bool) {t : FinalTrie md} (hz : AllZeroSlots t) (fuel d : Nat) (e : Expr md) :
    ensureSortFinal fuel (mkFinalEnvAt0With natOps t) d e = ensureSortFastP { natOps } fuel t 0 d e := by
  unfold ensureSortFinal ensureSortFastP
  rw [whnfFinal_at0With natOps hz]
  close_at0

theorem ensureSortFinal_at0 {t : FinalTrie md} (hz : AllZeroSlots t) (fuel d : Nat) (e : Expr md) :
    ensureSortFinal fuel (mkFinalEnvAt0 t) d e = ensureSortFast fuel t 0 d e :=
  ensureSortFinal_at0With true hz fuel d e

theorem annotateFinal_at0With (natOps : Bool) {t : FinalTrie md} (hz : AllZeroSlots t) :
    ∀ (fuel : Nat) (pre : Bool) (d : Nat) (e : Expr md),
      annotateFinal fuel (mkFinalEnvAt0With natOps t) pre d e = annotateFastP { natOps } fuel t 0 pre d e
  | 0, _, _, _ => rfl
  | fuel + 1, pre, d, e => by
    unfold annotateFinal annotateFastP
    have hnat : (mkFinalEnvAt0With natOps t).hasNat = natLitSupportedIdx t 0 := rfl
    have hstr : (mkFinalEnvAt0With natOps t).hasStr = strLitSupportedIdx t 0 := rfl
    have hfp : ∀ sn i, finalFindProj? (mkFinalEnvAt0With natOps t).trie sn i = indexedFindProj? t 0 sn i :=
      hz.finalFindProj?_eq
    cases e <;> simp only [hnat, hstr, hfp, hasFvarFO, bvarBoundFO, fvarBoundFO, hasLetProjFO,
      Bool.not_not, typeSortPWFinal_at0With natOps hz, proofPWFinal_at0With natOps hz,
      annotateFinal_at0With natOps hz fuel, inferIOFinal_at0With natOps hz fuel, whnfFinal_at0With natOps hz fuel,
      inferFinal_eq_at0With natOps hz fuel, (coreFinal_at0With natOps hz fuel).defeq] <;> close_at0

theorem annotateFinal_at0 {t : FinalTrie md} (hz : AllZeroSlots t)
    (fuel : Nat) (pre : Bool) (d : Nat) (e : Expr md) :
    annotateFinal fuel (mkFinalEnvAt0 t) pre d e = annotateFast fuel t 0 pre d e :=
  annotateFinal_at0With true hz fuel pre d e

/-! ## Part 2: Simulation & `constsResolve` closure on prefix `env` (`FinalEnvAgree`) -/

private structure CoreFinalSim (env : Env md) (ctx : FinalEnv md) (fuel : Nat) : Prop where
  reduceNat : ∀ d e, e.constsResolve env = true →
    reduceNatFinal fuel ctx d e = reduceNatFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d e ∧
    ∀ r, reduceNatFinal fuel ctx d e = .ok (some r) → r.constsResolve env = true
  extractNat : ∀ d e, e.constsResolve env = true →
    extractNatFinal fuel ctx d e = extractNatFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d e
  extractInt : ∀ d e, e.constsResolve env = true →
    extractIntFinal fuel ctx d e = extractIntFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d e
  extractBvOfNat : ∀ d w e, e.constsResolve env = true →
    extractBvOfNatFinal fuel ctx d w e = extractBvOfNatFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d w e
  extractChar : ∀ d e, e.constsResolve env = true →
    extractCharFinal fuel ctx d e = extractCharFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d e
  foldCharList : ∀ d e, e.constsResolve env = true →
    foldCharListFinal fuel ctx d e = foldCharListFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d e
  reducePrimUn1 : ∀ d r a, isPrimArity1Role ctx.prim r = true → a.constsResolve env = true →
    reducePrimUn1Final fuel ctx d r a = reducePrimUn1FastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d r a ∧
    ∀ out, reducePrimUn1Final fuel ctx d r a = .ok (some out) → out.constsResolve env = true
  reducePrimBin2 : ∀ d r a b, isPrimArity2Role ctx.prim r = true →
    a.constsResolve env = true → b.constsResolve env = true →
    reducePrimBin2Final fuel ctx d r a b = reducePrimBin2FastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d r a b ∧
    ∀ out, reducePrimBin2Final fuel ctx d r a b = .ok (some out) → out.constsResolve env = true
  reducePrimTri3 : ∀ d r a b c, isPrimArity3Role ctx.prim r = true →
    a.constsResolve env = true → b.constsResolve env = true → c.constsResolve env = true →
    reducePrimTri3Final fuel ctx d r a b c = reducePrimTri3FastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d r a b c ∧
    ∀ out, reducePrimTri3Final fuel ctx d r a b c = .ok (some out) → out.constsResolve env = true
  reducePrim : ∀ d e, e.constsResolve env = true →
    reducePrimFinal fuel ctx d e = reducePrimFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d e ∧
    ∀ out, reducePrimFinal fuel ctx d e = .ok (some out) → out.constsResolve env = true
  iotaRec : ∀ d (h : IotaRecHead md),
    env.find? h.recName = some (.recInfo h.cv h.majorIdx h.ruleParams h.rules) →
    (∀ a ∈ h.args, a.constsResolve env = true) →
    iotaRecFinal fuel ctx d h = iotaRecFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d h ∧
    ∀ r, iotaRecFinal fuel ctx d h = .ok (some r) → r.constsResolve env = true
  majorToCtor : ∀ d rules major,
    (∀ rl ∈ rules, (env.find? rl.ctor).isSome = true) →
    major.constsResolve env = true →
    majorToCtorFinal fuel ctx d rules major = majorToCtorFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d rules major ∧
    ∀ out, majorToCtorFinal fuel ctx d rules major = .ok out → out.constsResolve env = true
  structEtaCertWith : ∀ d a b wtb,
    a.constsResolve env = true → b.constsResolve env = true → wtb.constsResolve env = true →
    structEtaCertWithFinal fuel ctx d a b wtb = structEtaCertWithFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d a b wtb
  reduceProjCore : ∀ d sn i c,
    (env.find? sn).isSome = true → c.constsResolve env = true →
    reduceProjCoreFinal fuel ctx d sn i c =
      reduceProjCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d sn i c ∧
    ∀ out, reduceProjCoreFinal fuel ctx d sn i c = .ok (some out) → out.constsResolve env = true
  tryUnfoldProjApp : ∀ d e, e.constsResolve env = true →
    tryUnfoldProjAppFinal fuel ctx d e =
      tryUnfoldProjAppFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d e ∧
    ∀ out, tryUnfoldProjAppFinal fuel ctx d e = .ok (some out) → out.constsResolve env = true
  lazyDeltaProj : ∀ d sn i a b,
    (env.find? sn).isSome = true → a.constsResolve env = true → b.constsResolve env = true →
    lazyDeltaProjFinal fuel ctx d sn i a b =
      lazyDeltaProjFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d sn i a b
  defeqCore : ∀ d r a b,
    a.constsResolve env = true → b.constsResolve env = true →
    defeqCoreFinal fuel ctx d r a b = defeqCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d r a b
  whnfCore : ∀ d cheap e, e.constsResolve env = true →
    whnfCoreFinal fuel ctx d cheap e = whnfCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d cheap e ∧
    ∀ out, whnfCoreFinal fuel ctx d cheap e = .ok out → out.constsResolve env = true
  inferIO : ∀ d e, e.constsResolve env = true →
    inferIOFinal fuel ctx d e = inferIOFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d e ∧
    ∀ ty, inferIOFinal fuel ctx d e = .ok ty → ty.constsResolve env = true
  structUnitCert : ∀ d a b,
    a.constsResolve env = true → b.constsResolve env = true →
    structUnitCertFinal fuel ctx d a b = structUnitCertFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d a b
  proofIrrel : ∀ d a b,
    a.constsResolve env = true → b.constsResolve env = true →
    proofIrrelFinal fuel ctx d a b = proofIrrelFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d a b
  propIrrel : ∀ d a b,
    a.constsResolve env = true → b.constsResolve env = true →
    propIrrelFinal fuel ctx d a b = propIrrelFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d a b
  stuckIrrel : ∀ d a b,
    a.constsResolve env = true → b.constsResolve env = true →
    stuckIrrelFinal fuel ctx d a b = stuckIrrelFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d a b
  defeqStuck : ∀ d a b,
    a.constsResolve env = true → b.constsResolve env = true →
    defeqStuckFinal fuel ctx d a b = defeqStuckFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d a b
  whnf : ∀ d e, e.constsResolve env = true →
    whnfFinal fuel ctx d e = whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d e ∧
    ∀ out, whnfFinal fuel ctx d e = .ok out → out.constsResolve env = true
  iotaCertsSpine : ∀ d lic ty subsRev args,
    ty.constsResolve env = true →
    allBVarClosedFO subsRev = true →
    (∀ s ∈ subsRev, s.constsResolve env = true) →
    (∀ a ∈ args, a.constsResolve env = true) →
    iotaCertsSpineFinal fuel ctx d lic ty subsRev args =
      iotaCertsSpineFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d lic ty subsRev args
  structEtaProjCerts : ∀ d T us' targs b lpsT idxs,
    (env.find? T).isSome = true →
    (∀ a ∈ targs, a.constsResolve env = true) →
    b.constsResolve env = true →
    structEtaProjCertsFinal fuel ctx d T us' targs b lpsT idxs =
      structEtaProjCertsFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d T us' targs b lpsT idxs
  etaCert : ∀ d ty₁ body₁ m₁ b,
    ty₁.constsResolve env = true → body₁.constsResolve env = true → b.constsResolve env = true →
    etaCertFinal fuel ctx d ty₁ body₁ m₁ b =
      etaCertFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d ty₁ body₁ m₁ b
  defEqList : ∀ d as bs,
    (∀ a ∈ as, a.constsResolve env = true) → (∀ b ∈ bs, b.constsResolve env = true) →
    defEqListFinal fuel ctx d as bs = defEqListFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d as bs
  defeq : ∀ d r a b,
    a.constsResolve env = true → b.constsResolve env = true →
    defeqFinal fuel ctx d r a b = defeqFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d r a b
  whnfBetaSpine : ∀ d cheap fn subsRev args,
    fn.constsResolve env = true →
    allBVarClosedFO subsRev = true →
    (∀ s ∈ subsRev, s.constsResolve env = true) →
    (∀ a ∈ args, a.constsResolve env = true) →
    whnfBetaSpineFinal fuel ctx d cheap fn subsRev args =
      whnfBetaSpineFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d cheap fn subsRev args ∧
    ∀ out, whnfBetaSpineFinal fuel ctx d cheap fn subsRev args = .ok out → out.constsResolve env = true
  inferIOAppSpine : ∀ d fnTy subsRev args,
    fnTy.constsResolve env = true →
    allBVarClosedFO subsRev = true →
    (∀ s ∈ subsRev, s.constsResolve env = true) →
    (∀ a ∈ args, a.constsResolve env = true) →
    inferIOAppSpineFinal fuel ctx d fnTy subsRev args =
      inferIOAppSpineFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d fnTy subsRev args ∧
    ∀ out, inferIOAppSpineFinal fuel ctx d fnTy subsRev args = .ok out → out.constsResolve env = true
  inferIOForallTele : ∀ d e fvsRev,
    e.constsResolve env = true →
    allBVarClosedFO fvsRev = true →
    (∀ s ∈ fvsRev, s.constsResolve env = true) →
    inferIOForallTeleFinal fuel ctx d e fvsRev =
      inferIOForallTeleFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d e fvsRev
  inferIOLamTele : ∀ baseDepth k e fvsRev,
    e.constsResolve env = true →
    allBVarClosedFO fvsRev = true →
    (∀ s ∈ fvsRev, s.constsResolve env = true) →
    inferIOLamTeleFinal fuel ctx baseDepth k e fvsRev =
      inferIOLamTeleFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 baseDepth k e fvsRev ∧
    ∀ out, inferIOLamTeleFinal fuel ctx baseDepth k e fvsRev = .ok out → out.constsResolve env = true
  defeqTele : ∀ d isForall a b fvsRev,
    a.constsResolve env = true → b.constsResolve env = true →
    allBVarClosedFO fvsRev = true →
    (∀ s ∈ fvsRev, s.constsResolve env = true) →
    defeqTeleFinal fuel ctx d isForall a b fvsRev =
      defeqTeleFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d isForall a b fvsRev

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
        · split at h
          · exact nomatch h
          · split at h <;> exact nomatch h
      | cons _ _ => exact nomatch h
    | app f₁ a =>
      cases f₁ with
      | const c us =>
        cases us with
        | nil =>
          unfold classifyNatRedFO at h; dsimp only at h
          split at h
          · exact nomatch h
          · split at h <;> exact nomatch h
        | cons _ _ => exact nomatch h
      | app f₂ _ =>
        cases f₂ with
        | const c us =>
          cases us with
          | nil =>
            unfold classifyNatRedFO at h; dsimp only at h
            split at h <;> exact nomatch h
          | cons _ _ => exact nomatch h
        | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
          exact nomatch h
      | bvar _ | fvar _ _ | sort _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
        exact nomatch h
    | bvar _ | fvar _ _ | sort _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      exact nomatch h
  | bvar _ | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
    exact nomatch h

private theorem classifyNatRedFO_pred_res {env : Env md} {e b : Expr md}
    (he : e.constsResolve env = true) (h : classifyNatRedFO e = .pred b) :
    (env.find? natPredName).isSome = true ∧ b.constsResolve env = true := by
  cases e with
  | app f arg =>
    simp only [Expr.constsResolve, Bool.and_eq_true] at he
    cases f with
    | const c us =>
      cases us with
      | nil =>
        unfold classifyNatRedFO at h; dsimp only at h
        by_cases h1 : keyEqFO c natSuccName = true
        · rw [if_pos h1] at h; exact nomatch h
        · rw [if_neg h1] at h
          by_cases h2 : keyEqFO c natPredName = true
          · rw [if_pos h2] at h
            obtain rfl := NatRedShape.pred.inj h
            have hceq : c = natPredName := eq_of_beq (by rwa [keyEqFO_eq] at h2)
            rw [← hceq]; exact ⟨he.1, he.2⟩
          · rw [if_neg h2] at h; split at h <;> exact nomatch h
      | cons _ _ => exact nomatch h
    | app f₁ a =>
      cases f₁ with
      | const c us =>
        cases us with
        | nil =>
          unfold classifyNatRedFO at h; dsimp only at h
          split at h
          · exact nomatch h
          · split at h <;> exact nomatch h
        | cons _ _ => exact nomatch h
      | app f₂ _ =>
        cases f₂ with
        | const c us =>
          cases us with
          | nil =>
            unfold classifyNatRedFO at h; dsimp only at h
            split at h <;> exact nomatch h
          | cons _ _ => exact nomatch h
        | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
          exact nomatch h
      | bvar _ | fvar _ _ | sort _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
        exact nomatch h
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
        split at h
        · exact nomatch h
        · split at h
          · exact nomatch h
          · split at h <;> exact nomatch h
      | cons _ _ => exact nomatch h
    | app f₁ a₁ =>
      simp only [Expr.constsResolve, Bool.and_eq_true] at he
      cases f₁ with
      | const n us =>
        cases us with
        | nil =>
          unfold classifyNatRedFO at h; dsimp only at h
          split at h
          · obtain ⟨rfl, rfl, rfl⟩ := NatRedShape.bin.inj h
            exact ⟨he.1.1, he.1.2, he.2⟩
          · split at h <;> exact nomatch h
        | cons _ _ => exact nomatch h
      | app f₂ _ =>
        cases f₂ with
        | const c' us =>
          cases us with
          | nil =>
            unfold classifyNatRedFO at h; dsimp only at h
            split at h <;> exact nomatch h
          | cons _ _ => exact nomatch h
        | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
          exact nomatch h
      | bvar _ | fvar _ _ | sort _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
        exact nomatch h
    | bvar _ | fvar _ _ | sort _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      exact nomatch h
  | bvar _ | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
    exact nomatch h

private theorem natAddSuccStepFinal_eq {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) {e : Expr md} (he : e.constsResolve env = true) :
    natAddSuccStepFinal ctx e =
      (if ctx.effectivePrim.natOps then natAddSuccStepIdx (mkTrieOfEnv env) 0 e else none) ∧
    ∀ r, natAddSuccStepFinal ctx e = some r → r.constsResolve env = true := by
  have hag := mkTrieOfEnv_agree env
  have hnatE : ctx.hasNat = natLitSupportedIdx (mkTrieOfEnv env) 0 :=
    hfa.hasNat.trans (natLitSupportedIdx_eq hag).symm
  unfold natAddSuccStepFinal natAddSuccStepIdx
  cases hm : matchNatAddSuccFO e with
  | none =>
    cases hno : ctx.effectivePrim.natOps <;> exact ⟨rfl, fun _ h => nomatch h⟩
  | step b k =>
    dsimp only
    have hshape : (env.find? natAddName).isSome = true ∧ b.constsResolve env = true := by
      cases e with
      | app f arg =>
        cases arg with
        | lit l =>
          cases l with
          | natVal n =>
            cases n with
            | zero => exact nomatch hm
            | succ k' =>
              cases f with
              | app fn b' =>
                cases fn with
                | const c us =>
                  unfold matchNatAddSuccFO at hm; dsimp only at hm
                  by_cases hc : keyEqFO c natAddName = true
                  · rw [if_pos hc] at hm
                    obtain ⟨rfl, rfl⟩ := NatAddSuccView.step.inj hm
                    have hceq : c = natAddName := eq_of_beq (by rwa [keyEqFO_eq] at hc)
                    simp only [Expr.constsResolve, Bool.and_eq_true] at he
                    rw [← hceq]; exact ⟨he.1.1, he.1.2⟩
                  · rw [if_neg hc] at hm; exact nomatch hm
                | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _
                | letE _ _ _ _ | lit _ | proj _ _ _ => exact nomatch hm
              | bvar _ | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _
              | letE _ _ _ _ | lit _ | proj _ _ _ => exact nomatch hm
          | strVal _ => exact nomatch hm
        | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
        | letE _ _ _ _ | proj _ _ _ => exact nomatch hm
      | bvar _ | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
      | lit _ | proj _ _ _ => exact nomatch hm
    have htyE : natAddTyOkFinal ctx = (ctx.effectivePrim.natOps && natAddTyOkIdx (mkTrieOfEnv env) 0) := by
      change natAddTyOkFinal ctx = (ctx.natOps && natAddTyOkIdx (mkTrieOfEnv env) 0)
      rw [natAddTyOkFinal_eq hfa hshape.1, natAddTyOkIdx_eq hag]
    rw [hnatE, htyE]
    cases hno : ctx.effectivePrim.natOps with
    | false =>
      simp only [Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, fun _ hr => nomatch hr⟩
    | true =>
      simp only [Bool.true_and, ↓reduceIte]
      refine ⟨trivial, fun r hr => ?_⟩
      by_cases hg : (natLitSupportedIdx (mkTrieOfEnv env) 0 && natAddTyOkIdx (mkTrieOfEnv env) 0) = true
      · rw [if_pos hg] at hr
        obtain rfl := Option.some.inj hr
        have hsup : natLitSupported env = true :=
          (natLitSupportedIdx_eq hag).symm.trans ((Bool.and_eq_true _ _).mp hg).1
        obtain ⟨hn, hnz, hnsu⟩ := constsResolve_natLit_of_supported hsup
        simp only [Expr.constsResolve, Bool.and_eq_true]
        refine ⟨hnsu, ?_⟩
        unfold natAddLitFO
        split
        · exact hshape.2
        · simp only [Expr.constsResolve, Bool.and_eq_true]
          exact ⟨⟨hshape.1, hshape.2⟩, ⟨hn, hnz⟩, hnsu⟩
      · rw [if_neg hg] at hr; exact nomatch hr

private theorem natOffsetViewFO_res {env : Env md} :
    ∀ {e b : Expr md} {k : Nat} {ua : Bool},
      e.constsResolve env = true → natOffsetViewFO e = .hit b k ua →
      (natLitSupported env = true → b.constsResolve env = true) ∧
      (ua = true → (env.find? natAddName).isSome = true)
  | .lit l, b, k, ua, he, h => by
    cases l with
    | natVal n =>
      unfold natOffsetViewFO at h; dsimp only at h
      obtain ⟨rfl, rfl, rfl⟩ := NatOffsetView.hit.inj h
      refine ⟨fun hsup => ?_, fun hf => nomatch hf⟩
      obtain ⟨hn, hnz, hnsu⟩ := constsResolve_natLit_of_supported hsup
      simp only [Expr.constsResolve, Bool.and_eq_true]; exact ⟨⟨hn, hnz⟩, hnsu⟩
    | strVal _ => exact nomatch h
  | .bvar _, _, _, _, _, h | .fvar _ _, _, _, _, _, h | .sort _, _, _, _, _, h
  | .const _ _, _, _, _, _, h | .lam _ _ _, _, _, _, _, h | .forallE _ _ _, _, _, _, _, h
  | .letE _ _ _ _, _, _, _, _, h | .proj _ _ _, _, _, _, _, h => nomatch h
  | .app f arg, b, k, ua, he, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at he
    cases f with
    | const c us =>
      unfold natOffsetViewFO at h; dsimp only at h
      by_cases hc : keyEqFO c natSuccName = true
      · rw [if_pos hc] at h
        cases harg : natOffsetViewFO arg with
        | hit ba ka uaa =>
          simp only [harg] at h
          obtain ⟨rfl, rfl, rfl⟩ := NatOffsetView.hit.inj h
          exact natOffsetViewFO_res he.2 harg
        | none =>
          simp only [harg] at h
          obtain ⟨rfl, rfl, rfl⟩ := NatOffsetView.hit.inj h
          exact ⟨fun _ => he.2, fun hf => nomatch hf⟩
      · rw [if_neg hc] at h; exact nomatch h
    | app fn x =>
      simp only [Expr.constsResolve, Bool.and_eq_true] at he
      cases fn with
      | const c us =>
        unfold natOffsetViewFO at h; dsimp only at h
        by_cases hc : keyEqFO c natAddName = true
        · rw [if_pos hc] at h
          have hceq : c = natAddName := eq_of_beq (by rwa [keyEqFO_eq] at hc)
          have hadd : (env.find? natAddName).isSome = true := by rw [← hceq]; exact he.1.1
          cases arg with
          | lit l =>
            cases l with
            | natVal m =>
              dsimp only at h
              cases hx : natOffsetViewFO x with
              | hit bx kx uax =>
                simp only [hx] at h
                obtain ⟨rfl, rfl, rfl⟩ := NatOffsetView.hit.inj h
                exact ⟨(natOffsetViewFO_res he.1.2 hx).1, fun _ => hadd⟩
              | none =>
                simp only [hx] at h
                obtain ⟨rfl, rfl, rfl⟩ := NatOffsetView.hit.inj h
                exact ⟨fun _ => he.1.2, fun _ => hadd⟩
            | strVal _ => exact nomatch h
          | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
          | letE _ _ _ _ | proj _ _ _ => exact nomatch h
        · rw [if_neg hc] at h; exact nomatch h
      | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
      | lit _ | proj _ _ _ => exact nomatch h
    | bvar _ | fvar _ _ | sort _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _
    | proj _ _ _ => exact nomatch h

private theorem matchNatOffsetPairFO_res {env : Env md} {a b : Expr md}
    (ha : a.constsResolve env = true) (hb : b.constsResolve env = true) :
    match matchNatOffsetPairFO a b with
    | .none => True
    | .eq ba bb needsAdd =>
      (natLitSupported env = true → ba.constsResolve env = true ∧ bb.constsResolve env = true) ∧
      (needsAdd = true → (env.find? natAddName).isSome = true)
    | .zeroL ba =>
      (natLitSupported env = true → ba.constsResolve env = true) ∧
      (env.find? natAddName).isSome = true
    | .zeroR bb =>
      (natLitSupported env = true → bb.constsResolve env = true) ∧
      (env.find? natAddName).isSome = true := by
  unfold matchNatOffsetPairFO
  cases hva : natOffsetViewFO a with
  | none =>
    cases hvb : natOffsetViewFO b with
    | none => trivial
    | hit bb kb uab =>
      dsimp only
      by_cases hz : (Nat.beq kb 0 && uab) = true
      · rw [if_pos hz]
        have hub : uab = true := ((Bool.and_eq_true _ _).mp hz).2
        have hrb := natOffsetViewFO_res hb hvb
        exact ⟨hrb.1, hrb.2 hub⟩
      · rw [if_neg hz]; trivial
  | hit ba ka uaa =>
    have hra := natOffsetViewFO_res ha hva
    cases hvb : natOffsetViewFO b with
    | none =>
      dsimp only
      by_cases hz : (Nat.beq ka 0 && uaa) = true
      · rw [if_pos hz]
        have hua : uaa = true := ((Bool.and_eq_true _ _).mp hz).2
        exact ⟨hra.1, hra.2 hua⟩
      · rw [if_neg hz]; trivial
    | hit bb kb uab =>
      have hrb := natOffsetViewFO_res hb hvb
      dsimp only
      by_cases hkk : Nat.beq ka kb = true
      · rw [if_pos hkk]
        refine ⟨fun hsup => ⟨hra.1 hsup, hrb.1 hsup⟩, fun hna => ?_⟩
        rcases (Bool.or_eq_true _ _).mp hna with hua | hub
        · exact hra.2 hua
        · exact hrb.2 hub
      · rw [if_neg hkk]
        by_cases hza : (Nat.beq ka 0 && uaa) = true
        · rw [if_pos hza]
          exact ⟨hra.1, hra.2 ((Bool.and_eq_true _ _).mp hza).2⟩
        · rw [if_neg hza]
          by_cases hzb : (Nat.beq kb 0 && uab) = true
          · rw [if_pos hzb]
            exact ⟨hrb.1, hrb.2 ((Bool.and_eq_true _ _).mp hzb).2⟩
          · rw [if_neg hzb]; trivial

private theorem classifyProjHeadFO_res {env : Env md} {fn' : Expr md} {argsRev : List (Expr md)}
    (hfn : fn'.constsResolve env = true) (hargs : ∀ a ∈ argsRev, a.constsResolve env = true) :
    match classifyProjHeadFO fn' argsRev with
    | .beta lamFn bArgs =>
      lamFn.constsResolve env = true ∧ ∀ a ∈ bArgs, a.constsResolve env = true
    | .constSpine n _ cArgsRev =>
      (env.find? n).isSome = true ∧ ∀ a ∈ cArgsRev, a.constsResolve env = true
    | .stuck => True := by
  cases fn' with
  | lam ty body mb =>
    exact ⟨hfn, fun x hx => hargs x (List.mem_reverse.mp (listRevFast_eq argsRev ▸ hx))⟩
  | const n us => exact ⟨hfn, hargs⟩
  | app f a =>
    unfold classifyProjHeadFO; dsimp only
    have hsp := collectAppSpineRev_eq (.app f a)
    have hfnR : (collectAppSpineRev (.app f a)).fn.constsResolve env = true := by
      rw [hsp.1]; exact constsResolve_getAppFn hfn
    have hargsR : ∀ x ∈ argsRev ++ (collectAppSpineRev (.app f a)).argsRev,
        x.constsResolve env = true := by
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hargs x h1
      · rw [hsp.2] at h2; exact constsResolve_getAppArgs hfn x (List.mem_reverse.mp h2)
    cases hhd : (collectAppSpineRev (.app f a)).fn with
    | const n us =>
      rw [hhd] at hfnR
      exact ⟨hfnR, hargsR⟩
    | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => trivial
  | bvar _ | fvar _ _ | sort _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ => trivial

private theorem peelBetaNeverFO_res {env : Env md} :
    ∀ (e : Expr md) (subsRev args : List (Expr md)),
      e.constsResolve env = true →
      (∀ s ∈ subsRev, s.constsResolve env = true) →
      (∀ a ∈ args, a.constsResolve env = true) →
      let bp := peelBetaNeverFO e subsRev args
      bp.expr.constsResolve env = true ∧
      (∀ s ∈ bp.subsRev, s.constsResolve env = true) ∧
      (∀ a ∈ bp.rest, a.constsResolve env = true)
  | e, subsRev, [], he, hsubs, _ => by cases e <;> exact ⟨he, hsubs, fun _ hx => nomatch hx⟩
  | e, subsRev, arg :: rest, he, hsubs, hargs => by
    cases e with
    | lam ty body mb =>
      unfold peelBetaNeverFO; dsimp only
      by_cases hnev : mb.pw.isNever = true
      · rw [if_pos hnev]
        simp only [Expr.constsResolve, Bool.and_eq_true] at he
        have hsubs' : ∀ s ∈ arg :: subsRev, s.constsResolve env = true := by
          intro s hs; rcases List.mem_cons.mp hs with rfl | h1
          · exact hargs s List.mem_cons_self
          · exact hsubs s h1
        cases rest with
        | nil => exact ⟨he.2, hsubs', fun _ hx => nomatch hx⟩
        | cons r rs =>
          exact peelBetaNeverFO_res body (arg :: subsRev) (r :: rs) he.2 hsubs'
            (fun a ha => hargs a (List.mem_cons_of_mem arg ha))
      · rw [if_neg hnev]; exact ⟨he, hsubs, hargs⟩
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => dsimp only [peelBetaNeverFO]; exact ⟨he, hsubs, hargs⟩

private theorem peelBetaNeverFO_closed :
    ∀ (e : Expr md) (subsRev args : List (Expr md)),
      allBVarClosedFO subsRev = true → allBVarClosedFO args = true →
      allBVarClosedFO (peelBetaNeverFO e subsRev args).subsRev = true
  | e, _, [], hs, _ => by cases e <;> exact hs
  | e, subsRev, arg :: rest, hs, ha => by
    simp only [allBVarClosedFO, Bool.and_eq_true] at ha
    cases e with
    | lam _ body mb =>
      unfold peelBetaNeverFO; dsimp only
      split
      · have hs' : allBVarClosedFO (arg :: subsRev) = true := by
          simp only [allBVarClosedFO, ha.1, hs, Bool.and_self]
        cases rest with
        | nil => exact hs'
        | cons r rs => exact peelBetaNeverFO_closed body (arg :: subsRev) (r :: rs) hs' ha.2
      · exact hs
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => dsimp only [peelBetaNeverFO]; exact hs

private theorem runBetaPeelNeverFO_res {env : Env md} {fn : Expr md} {args : List (Expr md)}
    (hfn : fn.constsResolve env = true) (hargsC : allBVarClosedFO args = true)
    (hargs : ∀ a ∈ args, a.constsResolve env = true) :
    match runBetaPeelNeverFO fn args with
    | .done e' => e'.constsResolve env = true
    | .cont e' => e'.constsResolve env = true
    | .cert lamFn subsRev rest =>
      lamFn.constsResolve env = true ∧
      allBVarClosedFO subsRev = true ∧
      (∀ s ∈ subsRev, s.constsResolve env = true) ∧
      (∀ a ∈ rest, a.constsResolve env = true) := by
  unfold runBetaPeelNeverFO; dsimp only
  have hres := peelBetaNeverFO_res fn [] args hfn (fun _ hx => nomatch hx) hargs
  dsimp only at hres
  have hcl := peelBetaNeverFO_closed fn [] args rfl hargsC
  cases hrest : (peelBetaNeverFO fn [] args).rest with
  | nil =>
    dsimp only
    have he' := instantiateListClosedFO_constsResolve hcl 0 hres.1 hres.2.1
    by_cases hlam : exprIsLamFO (instantiateListClosedFO (peelBetaNeverFO fn [] args).expr
        (peelBetaNeverFO fn [] args).subsRev) = true
    · rw [if_pos hlam]; dsimp only; exact he'
    · rw [if_neg hlam]; dsimp only; exact he'
  | cons arg rest =>
    rw [hrest] at hres
    dsimp only
    by_cases hlam : exprIsLamFO (peelBetaNeverFO fn [] args).expr = true
    · rw [if_pos hlam]; dsimp only
      exact ⟨hres.1, hcl, hres.2.1, hres.2.2⟩
    · rw [if_neg hlam]; dsimp only
      exact constsResolve_mkAppN _ _
        (instantiateListClosedFO_constsResolve hcl 0 hres.1 hres.2.1) hres.2.2

private theorem iotaApplyRhsFO_res {env : Env md} {rhsInst : Expr md} {rhsArgs : List (Expr md)}
    (hrhs : rhsInst.constsResolve env = true)
    (hargs : ∀ a ∈ rhsArgs, a.constsResolve env = true) :
    (iotaApplyRhsFO rhsInst rhsArgs).constsResolve env = true := by
  unfold iotaApplyRhsFO
  by_cases hc : (exprIsLamFO rhsInst && allBVarClosedFO rhsArgs) = true
  · rw [if_pos hc]; dsimp only
    have hcl0 : allBVarClosedFO rhsArgs = true := ((Bool.and_eq_true _ _).mp hc).2
    have hres := peelBetaNeverFO_res rhsInst [] rhsArgs hrhs (fun _ hx => nomatch hx) hargs
    dsimp only at hres
    have hcl := peelBetaNeverFO_closed rhsInst [] rhsArgs rfl hcl0
    have hbody := instantiateListClosedFO_constsResolve hcl 0 hres.1 hres.2.1
    cases hrest : (peelBetaNeverFO rhsInst [] rhsArgs).rest with
    | nil => exact hbody
    | cons r rs =>
      rw [hrest] at hres
      exact constsResolve_mkAppN _ _ hbody hres.2.2
  · rw [if_neg hc]; exact constsResolve_mkAppN _ _ hrhs hargs

private theorem recHeadIdx_res {env : Env md} {n : Key md} {us : List Level}
    {argsRev : List (Expr md)} {h : IotaRecHead md}
    (hargs : ∀ a ∈ argsRev, a.constsResolve env = true)
    (hrh : recHeadIdx (mkTrieOfEnv env) 0 n us argsRev = some h) :
    env.find? h.recName = some (.recInfo h.cv h.majorIdx h.ruleParams h.rules) ∧
    (∀ a ∈ h.args, a.constsResolve env = true) := by
  unfold recHeadIdx at hrh
  rw [mkTrieOfEnv_agree env n] at hrh
  cases hf : env.find? n with
  | none => simp only [hf] at hrh; exact nomatch hrh
  | some ci =>
    simp only [hf] at hrh
    cases ci with
    | recInfo cv mI rP rules =>
      dsimp only [ciAsRecInfo?] at hrh
      split at hrh
      · obtain rfl := Option.some.inj hrh
        dsimp only
        have hrev : ∀ a ∈ listRevFast argsRev, a.constsResolve env = true :=
          fun a ha => hargs a (List.mem_reverse.mp (listRevFast_eq argsRev ▸ ha))
        refine ⟨hf, ?_⟩
        split
        · exact hrev
        · exact take_constsResolve _ hrev
      · exact nomatch hrh
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _
    | projInfo _ => exact nomatch hrh

private theorem allBVarClosedFO_of_bvarBound_app (e : Expr md)
    (h : Nat.beq (bvarBoundFO e) 0 = true) :
    allBVarClosedFO e.getAppArgs = true := by
  have hb0 : e.bvarBound = 0 := by
    rw [← bvarBoundFO_eq]; exact Nat.eq_of_beq_eq_true h
  have hall : ∀ (e₀ : Expr md), e₀.bvarBound = 0 → ∀ x ∈ e₀.getAppArgs, x.bvarBound = 0 := by
    intro e₀
    induction e₀ with
    | app f a ihf _ =>
      intro hb x hx
      simp only [Expr.bvarBound] at hb
      simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hx
      rcases hx with hxf | rfl
      · exact ihf (by omega) x hxf
      · omega
    | bvar _ | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => intro _ _ hx; exact nomatch hx
  have hof : ∀ xs : List (Expr md), (∀ x ∈ xs, x.bvarBound = 0) → allBVarClosedFO xs = true := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro hx
      simp only [allBVarClosedFO, Bool.and_eq_true, natBeq_eq_beq, bvarBoundFO_eq, beq_iff_eq]
      exact ⟨hx x List.mem_cons_self, ih fun y hy => hx y (List.mem_cons_of_mem x hy)⟩
  exact hof e.getAppArgs (hall e hb0)

private theorem classifyProjHeadFO_beta_args {fn' lamFn : Expr md} {argsRev bArgs : List (Expr md)}
    (h : classifyProjHeadFO fn' argsRev = .beta lamFn bArgs) : bArgs = argsRev.reverse := by
  cases fn' with
  | lam _ _ _ => obtain ⟨_, rfl⟩ := ProjHeadAction.beta.inj h; exact listRevFast_eq _
  | app f a =>
    unfold classifyProjHeadFO at h; dsimp only at h
    cases hhd : exprAsConst? (collectAppSpineRev (.app f a)).fn with
    | none => simp only [hhd] at h; exact nomatch h
    | some hd => simp only [hhd] at h; exact nomatch h
  | bvar _ | fvar _ _ | sort _ | const _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
    exact nomatch h

private theorem sameHeadMatchFO_res {env : Env md} {a' b' : Expr md}
    (ha : a'.constsResolve env = true) (hb : b'.constsResolve env = true) :
    match sameHeadMatchFO a' b' with
    | .constEq _ _ as bs =>
      (∀ x ∈ as, x.constsResolve env = true) ∧ (∀ y ∈ bs, y.constsResolve env = true)
    | .fvarEq as bs =>
      (∀ x ∈ as, x.constsResolve env = true) ∧ (∀ y ∈ bs, y.constsResolve env = true)
    | .none => True := by
  unfold sameHeadMatchFO
  dsimp only
  have hspA := collectAppSpineRev_eq a'
  have hspB := collectAppSpineRev_eq b'
  have hargsA : ∀ x ∈ (collectAppSpineRev a').argsRev, x.constsResolve env = true := by
    rw [hspA.2]; intro x hx; exact constsResolve_getAppArgs ha x (List.mem_reverse.mp hx)
  have hargsB : ∀ y ∈ (collectAppSpineRev b').argsRev, y.constsResolve env = true := by
    rw [hspB.2]; intro y hy; exact constsResolve_getAppArgs hb y (List.mem_reverse.mp hy)
  cases (collectAppSpineRev a').fn with
  | const n us =>
    try dsimp only
    cases exprAsConst? (collectAppSpineRev b').fn with
    | none => trivial
    | some hd =>
      try dsimp only
      by_cases hc : (keyEqFO n hd.name &&
          Nat.beq (collectAppSpineRev a').argsRev.length
            (collectAppSpineRev b').argsRev.length) = true
      · rw [if_pos hc]; exact ⟨hargsA, hargsB⟩
      · rw [if_neg hc]; trivial
  | fvar i _ =>
    try dsimp only
    cases exprAsFvarIdx? (collectAppSpineRev b').fn with
    | none => trivial
    | some j =>
      try dsimp only
      by_cases hc : (Nat.beq i j &&
          Nat.beq (collectAppSpineRev a').argsRev.length
            (collectAppSpineRev b').argsRev.length) = true
      · rw [if_pos hc]; exact ⟨hargsA, hargsB⟩
      · rw [if_neg hc]; trivial
  | bvar _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
    trivial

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
    unfold classifyStuckFO classifyStuckLitLFO; try dsimp only
    cases l₁ with
    | strVal st =>
      try dsimp only
      cases b' with
      | lit l₂ =>
        try dsimp only
        by_cases hc : litEqFO (.strVal st) l₂ = true
        · rw [if_pos hc]; trivial
        · rw [if_neg hc]; trivial
      | lam ty₂ body₂ _ => simp only [Expr.constsResolve, Bool.and_eq_true] at hb; exact hb
      | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | forallE _ _ _ | letE _ _ _ _ | proj _ _ _ =>
        trivial
    | natVal n =>
      try dsimp only
      cases b' with
      | lit l₂ =>
        try dsimp only
        by_cases hc : litEqFO (.natVal n) l₂ = true
        · rw [if_pos hc]; trivial
        · rw [if_neg hc]; trivial
      | const c us =>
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
            cases n with
            | zero => trivial
            | succ k =>
              try dsimp only
              by_cases hc : keyEqFO hd.name natSuccName = true
              · rw [if_pos hc]; exact ⟨ha, hb.2⟩
              · rw [if_neg hc]; trivial
      | lam ty₂ body₂ _ => simp only [Expr.constsResolve, Bool.and_eq_true] at hb; exact hb
      | bvar _ | fvar _ _ | sort _ | forallE _ _ _ | letE _ _ _ _ | proj _ _ _ => trivial
  | const n us =>
    unfold classifyStuckFO classifyStuckConstFO; try dsimp only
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
    unfold classifyStuckFO stuckStrLitROrEtaROrIrrel; try dsimp only
    cases b' with
    | fvar j _ =>
      try dsimp only [exprAsFvarIdx?]
      by_cases hc : Nat.beq i j = true
      · rw [if_pos hc]; trivial
      · rw [if_neg hc]; trivial
    | lit l₂ => cases l₂ <;> trivial
    | lam ty₂ body₂ _ => simp only [Expr.constsResolve, Bool.and_eq_true] at hb; exact hb
    | bvar _ | sort _ | const _ _ | app _ _ | forallE _ _ _ | letE _ _ _ _ | proj _ _ _ =>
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
    unfold classifyStuckFO classifyStuckAppFO; try dsimp only
    cases b' with
    | lit l₂ =>
      try dsimp only
      simp only [Expr.constsResolve, Bool.and_eq_true] at ha
      cases l₂ with
      | strVal _ => trivial
      | natVal n =>
        try dsimp only
        cases exprAsConst? f₁ with
        | none => trivial
        | some hd =>
          try dsimp only
          cases hd.levels with
          | cons _ _ => trivial
          | nil =>
            try dsimp only
            cases n with
            | zero => trivial
            | succ k =>
              try dsimp only
              by_cases hc : keyEqFO hd.name natSuccName = true
              · rw [if_pos hc]; exact ⟨ha.2, hb⟩
              · rw [if_neg hc]; trivial
    | app f₂ a₂ =>
      try dsimp only
      by_cases hlen : Nat.beq (a₁ :: (collectAppSpineRev f₁).argsRev).length
          (collectAppSpineRev (.app f₂ a₂)).argsRev.length = true
      · rw [if_pos hlen]
        have hsp1 := collectAppSpineRev_eq (.app f₁ a₁)
        have hsp2 := collectAppSpineRev_eq (.app f₂ a₂)
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact hsp1.1 ▸ constsResolve_getAppFn ha
        · exact hsp2.1 ▸ constsResolve_getAppFn hb
        · intro x hx
          exact constsResolve_getAppArgs ha x (List.mem_reverse.mp (hsp1.2 ▸ hx))
        · intro y hy
          exact constsResolve_getAppArgs hb y (List.mem_reverse.mp (hsp2.2 ▸ hy))
      · rw [if_neg hlen]; trivial
    | lam ty₂ body₂ _ => simp only [Expr.constsResolve, Bool.and_eq_true] at hb; exact hb
    | bvar _ | fvar _ _ | sort _ | const _ _ | forallE _ _ _ | letE _ _ _ _ | proj _ _ _ => trivial
  | proj s₁ i₁ e₁ =>
    try dsimp only
    simp only [Expr.constsResolve, Bool.and_eq_true] at ha
    unfold classifyStuckFO stuckStrLitROrEtaROrIrrel; try dsimp only
    cases b' with
    | proj s₂ i₂ e₂ =>
      try dsimp only
      simp only [Expr.constsResolve, Bool.and_eq_true] at hb
      try dsimp only [exprAsProj?]
      by_cases hc : (keyEqFO s₁ s₂ && Nat.beq i₁ i₂) = true
      · rw [if_pos hc]; exact ⟨ha.2, hb.2⟩
      · rw [if_neg hc]; trivial
    | lit l₂ => cases l₂ <;> trivial
    | lam ty₂ body₂ _ => simp only [Expr.constsResolve, Bool.and_eq_true] at hb; exact hb
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | forallE _ _ _ | letE _ _ _ _ =>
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
    (hfa : FinalEnvAgree env ctx) (hnop : ctx.natOps = true → NatOpGuardInv env) {fuel : Nat}
    (ih : CoreFinalSim env ctx fuel) :
    ∀ d e, e.constsResolve env = true →
      reduceNatFinal (fuel + 1) ctx d e = reduceNatFastP ctx.effectivePrim (fuel + 1) (mkTrieOfEnv env) 0 d e ∧
      ∀ r, reduceNatFinal (fuel + 1) ctx d e = .ok (some r) → r.constsResolve env = true := by
  intro d e he
  have hag := mkTrieOfEnv_agree env
  have hnatE : ctx.hasNat = natLitSupportedIdx (mkTrieOfEnv env) 0 :=
    hfa.hasNat.trans (natLitSupportedIdx_eq hag).symm
  unfold reduceNatFinal reduceNatFastP
  cases hcl : classifyNatRedFO e with
  | none => exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩
  | prim => exact ih.reducePrim d e he
  | succ b =>
    try dsimp only
    have hb := classifyNatRedFO_succ_res he hcl
    rw [hnatE]
    by_cases hnat : natLitSupportedIdx (mkTrieOfEnv env) 0 = true
    · (rw [if_pos hnat] <;> try rw [if_pos hnat])
      obtain ⟨hwEq, hwRes⟩ := ih.whnf d b hb
      rw [hwEq]
      refine ⟨by close_at0, fun r hr => ?_⟩
      cases hw : whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d b with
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
  | pred b =>
    try dsimp only
    obtain ⟨hp, hb⟩ := classifyNatRedFO_pred_res he hcl
    have hps : natOpStoredFinal ctx natPredName =
        (ctx.effectivePrim.natOps && natOpStoredIdx (mkTrieOfEnv env) 0 natPredName) := by
      change natOpStoredFinal ctx natPredName = (ctx.natOps && natOpStoredIdx (mkTrieOfEnv env) 0 natPredName)
      rw [natOpStoredFinal_eq hfa hp, natOpStoredIdx_eq hag natPredName]
    rw [hps]
    by_cases hpred : (ctx.effectivePrim.natOps && natOpStoredIdx (mkTrieOfEnv env) 0 natPredName) = true
    · (rw [if_pos hpred] <;> try rw [if_pos hpred])
      obtain ⟨hwEq, _⟩ := ih.whnf d b hb
      rw [hwEq]
      refine ⟨by close_at0, fun r hr => ?_⟩
      cases hw : whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d b with
      | error _ => (try simp only [hw] at hr); exact nomatch hr
      | ok wa =>
        try dsimp only
        try simp only [hw] at hr
        cases hraw : rawNatLit?FO wa with
        | none => (try simp only [hraw] at hr); exact nomatch (SilentM.ok.inj hr)
        | some n =>
          try dsimp only
          try simp only [hraw] at hr
          obtain rfl := Option.some.inj (SilentM.ok.inj hr)
          have hstored : natOpStored env natPredName = true :=
            (natOpStoredIdx_eq hag natPredName).symm.trans ((Bool.and_eq_true _ _).mp hpred).2
          have hguard := hnop ((Bool.and_eq_true _ _).mp hpred).1 natPredName
            (Or.inl (by simp [natOpNames, natPredName])) hstored
          unfold natOpGuard at hguard
          have hns : natLitSupported env = true :=
            ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hguard).1).1
          obtain ⟨hn, hnz, hnsu⟩ := constsResolve_natLit_of_supported hns
          simp only [Expr.constsResolve, Bool.and_eq_true]; exact ⟨⟨hn, hnz⟩, hnsu⟩
    · (rw [if_neg hpred] <;> try rw [if_neg hpred])
      exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩
  | bin c a b =>
    try dsimp only
    obtain ⟨hc, ha, hb⟩ := classifyNatRedFO_bin_res he hcl
    have hbinEq : (isNatBinOp c && natOpStoredFinal ctx c) =
        (ctx.effectivePrim.natOps && isNatBinOp c && natOpStoredIdx (mkTrieOfEnv env) 0 c) := by
      change (isNatBinOp c && natOpStoredFinal ctx c) =
        (ctx.natOps && isNatBinOp c && natOpStoredIdx (mkTrieOfEnv env) 0 c)
      rw [natOpStoredFinal_eq hfa hc, natOpStoredIdx_eq hag c]
      cases ctx.natOps <;> cases isNatBinOp c <;> simp
    have haddCond :
        (keyEqFO c natAddName && natLitSupportedIdx (mkTrieOfEnv env) 0 && natAddTyOkFinal ctx) =
        (keyEqFO c natAddName && natLitSupportedIdx (mkTrieOfEnv env) 0 &&
          ctx.effectivePrim.natOps && natAddTyOkIdx (mkTrieOfEnv env) 0) := by
      by_cases hca : keyEqFO c natAddName = true
      · have hceq : c = natAddName := eq_of_beq (by rwa [keyEqFO_eq] at hca)
        rw [hceq] at hc
        have htyE : natAddTyOkFinal ctx = (ctx.effectivePrim.natOps && natAddTyOkIdx (mkTrieOfEnv env) 0) := by
          change natAddTyOkFinal ctx = (ctx.natOps && natAddTyOkIdx (mkTrieOfEnv env) 0)
          rw [natAddTyOkFinal_eq hfa hc, natAddTyOkIdx_eq hag]
        rw [htyE, ← Bool.and_assoc]
      · have hcf : keyEqFO c natAddName = false := Bool.eq_false_iff.mpr hca
        simp only [hcf, Bool.false_and]
    rw [hbinEq, hnatE]
    by_cases hbin : (ctx.effectivePrim.natOps && isNatBinOp c && natOpStoredIdx (mkTrieOfEnv env) 0 c) = true
    · (rw [if_pos hbin] <;> try rw [if_pos hbin])
      obtain ⟨hwaEq, _⟩ := ih.whnf d a ha
      obtain ⟨hwbEq, _⟩ := ih.whnf d b hb
      rw [hwaEq, hwbEq, haddCond]
      refine ⟨by close_at0, fun r hr => ?_⟩
      cases hwa : whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d a with
      | error _ => (try simp only [hwa] at hr); exact nomatch hr
      | ok wa =>
        try dsimp only
        try simp only [hwa] at hr
        cases hna : rawNatLit?FO wa with
        | none =>
          try dsimp only
          try simp only [hna] at hr
          split at hr
          · cases hnb : rawNatLit?FO b with
            | none => (try simp only [hnb] at hr); exact nomatch (SilentM.ok.inj hr)
            | some n₂ =>
              try dsimp only
              try simp only [hnb] at hr
              split at hr
              · obtain rfl := Option.some.inj (SilentM.ok.inj hr); exact ha
              · exact nomatch (SilentM.ok.inj hr)
          · exact nomatch (SilentM.ok.inj hr)
        | some n₁ =>
          try dsimp only
          try simp only [hna] at hr
          cases hwb : whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d b with
          | error _ => (try simp only [hwb] at hr); exact nomatch hr
          | ok wb =>
            try dsimp only
            try simp only [hwb] at hr
            cases hnb : rawNatLit?FO wb with
            | none => (try simp only [hnb] at hr); exact nomatch (SilentM.ok.inj hr)
            | some n₂ =>
              try dsimp only
              try simp only [hnb] at hr
              have hres : natOpResult c n₁ n₂ = some r :=
                natOpResultFO_sound (SilentM.ok.inj hr)
              have hstored : natOpStored env c = true := by
                rw [← natOpStoredIdx_eq hag c]
                exact (Bool.and_eq_true _ _ |>.mp hbin).2
              have hmemOp : c ∈ natOpNames ∨ c ∈ natDivModNames := by
                have his : isNatBinOp c = true :=
                  ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hbin).1).2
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
              exact constsResolve_natOpResult
                (hnop ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hbin).1).1 c hmemOp hstored) hres
    · (rw [if_neg hbin] <;> try rw [if_neg hbin])
      exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩

private theorem step_sim_extractNat {env : Env md} {ctx : FinalEnv md} {fuel : Nat}
    (ih : CoreFinalSim env ctx fuel) :
    ∀ d e, e.constsResolve env = true →
      extractNatFinal (fuel + 1) ctx d e = extractNatFastP ctx.effectivePrim (fuel + 1) (mkTrieOfEnv env) 0 d e := by
  intro d e he
  unfold extractNatFinal extractNatFastP
  cases rawNatLit?FO e with
  | some _ => rfl
  | none =>
    try dsimp only
    rw [(ih.whnf d e he).1]
    cases whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d e <;> rfl

private theorem step_sim_extractInt {env : Env md} {ctx : FinalEnv md} {fuel : Nat}
    (ih : CoreFinalSim env ctx fuel) :
    ∀ d e, e.constsResolve env = true →
      extractIntFinal (fuel + 1) ctx d e = extractIntFastP ctx.effectivePrim (fuel + 1) (mkTrieOfEnv env) 0 d e := by
  intro d e he
  unfold extractIntFinal extractIntFastP
  cases hm : matchIntCtorFO e with
  | ofNat a =>
    try dsimp only
    have h1 := matchIntCtorFO_ofNat hm
    rw [h1] at he
    have ha : a.constsResolve env = true := (Bool.and_eq_true _ _ |>.mp he).2
    rw [ih.extractNat d a ha]
    cases extractNatFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d a with
    | error _ => rfl
    | ok optN => cases optN <;> rfl
  | negSucc a =>
    try dsimp only
    have h1 := matchIntCtorFO_negSucc hm
    rw [h1] at he
    have ha : a.constsResolve env = true := (Bool.and_eq_true _ _ |>.mp he).2
    rw [ih.extractNat d a ha]
    cases extractNatFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d a with
    | error _ => rfl
    | ok optN => cases optN <;> rfl
  | none =>
    try dsimp only
    obtain ⟨hwEq, hwRes⟩ := ih.whnf d e he
    rw [hwEq]
    cases hw : whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d e with
    | error _ => rfl
    | ok w =>
      try dsimp only
      have hwR := hwRes w (hwEq.trans hw)
      cases hmw : matchIntCtorFO w with
      | ofNat a =>
        try dsimp only
        rw [matchIntCtorFO_ofNat hmw] at hwR
        rw [ih.extractNat d a (Bool.and_eq_true _ _ |>.mp hwR).2]
        cases extractNatFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d a with
        | error _ => rfl
        | ok optN => cases optN <;> rfl
      | negSucc a =>
        try dsimp only
        rw [matchIntCtorFO_negSucc hmw] at hwR
        rw [ih.extractNat d a (Bool.and_eq_true _ _ |>.mp hwR).2]
        cases extractNatFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d a with
        | error _ => rfl
        | ok optN => cases optN <;> rfl
      | none => rfl

private theorem step_sim_extractBvOfNat {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env) {fuel : Nat}
    (ih : CoreFinalSim env ctx fuel) :
    ∀ d w e, e.constsResolve env = true →
      extractBvOfNatFinal (fuel + 1) ctx d w e =
        extractBvOfNatFastP ctx.effectivePrim (fuel + 1) (mkTrieOfEnv env) 0 d w e := by
  intro d w e he
  have hag := mkTrieOfEnv_agree env
  unfold extractBvOfNatFinal extractBvOfNatFastP
  cases hm : matchBvOfNatFO e with
  | some p =>
    try dsimp only
    rw [matchBvOfNatFO_some hm] at he
    simp only [Expr.constsResolve, Bool.and_eq_true] at he
    rw [ih.extractNat d p.width he.1.2, ih.extractNat d p.val he.2]
    cases extractNatFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d p.width with
    | error _ => rfl
    | ok optW => cases optW <;> rfl
  | none =>
    try dsimp only
    obtain ⟨hwcEq, hwcRes⟩ := ih.whnfCore d false e he
    rw [hwcEq]
    cases hwc : whnfCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d false e with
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
        cases extractNatFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d p.width with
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
        extractCharFastP ctx.effectivePrim (fuel + 1) (mkTrieOfEnv env) 0 d e := by
  intro d e he
  have hag := mkTrieOfEnv_agree env
  unfold extractCharFinal extractCharFastP
  cases hm : matchCharOfNatFO e with
  | some a =>
    try dsimp only
    rw [matchCharOfNatFO_some hm] at he
    rw [ih.extractNat d a (Bool.and_eq_true _ _ |>.mp he).2]
    cases extractNatFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d a with
    | error _ => rfl
    | ok optCp => cases optCp <;> rfl
  | none =>
    try dsimp only
    obtain ⟨hwcEq, hwcRes⟩ := ih.whnfCore d false e he
    rw [hwcEq]
    cases hwc : whnfCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d false e with
    | error _ => rfl
    | ok w1 =>
      try dsimp only
      have hw1R := hwcRes w1 (hwcEq.trans hwc)
      cases hmw : matchCharOfNatFO w1 with
      | some a =>
        try dsimp only
        rw [matchCharOfNatFO_some hmw] at hw1R
        rw [ih.extractNat d a (Bool.and_eq_true _ _ |>.mp hw1R).2]
        cases extractNatFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d a with
        | error _ => rfl
        | ok optCp => cases optCp <;> rfl
      | none =>
        try dsimp only
        have hUnf : (match unfoldDefinitionFinal ctx w1 with
            | some w2 => extractCharFinal fuel ctx d w2
            | none => .ok none) =
            (match unfoldDefinitionIdx (mkTrieOfEnv env) 0 w1 with
            | some w2 => extractCharFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d w2
            | none => .ok none) := by
          rw [unfoldDefinitionFinal_eq hfa hw1R, unfoldDefinitionIdx_eq hag]
          cases hu : unfoldDefinition env w1 with
          | none => rfl
          | some w2 => exact ih.extractChar d w2 (constsResolve_unfoldDefinition hwf hw1R hu)
        have hpcE : (ctx.effectivePrim.any && isPrimRedCandidate ctx.effectivePrim w1) =
            (ctx.prim.any && isPrimRedCandidate ctx.prim w1) := rfl
        rw [hpcE]
        by_cases hpc : (ctx.prim.any && isPrimRedCandidate ctx.prim w1) = true
        · (rw [if_pos hpc] <;> try rw [if_pos hpc])
          obtain ⟨hrEq, hrRes⟩ := ih.reducePrim d w1 hw1R
          rw [hrEq]
          cases hr : reducePrimFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d w1 with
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
        foldCharListFastP ctx.effectivePrim (fuel + 1) (mkTrieOfEnv env) 0 d e := by
  intro d e he
  have hTyEq : ∀ tyE : Expr md, tyE.constsResolve env = true →
      (if isCharConstFO tyE then .ok true
       else match whnfFinal fuel ctx d tyE with
         | .error _ => .error () | .ok wTy => .ok (isCharConstFO wTy) : SilentM md Bool) =
      (if isCharConstFO tyE then .ok true
       else match whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d tyE with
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
           else match whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d tyE with
             | .error _ => .error () | .ok wTy => .ok (isCharConstFO wTy)
         match tyOk with
         | .error _ => .error ()
         | .ok ok => match ok with | true => .ok (some Utf8Buf.empty) | false => .ok none
       | .cons tyE chE tlE =>
         let tyOk : SilentM md Bool :=
           if isCharConstFO tyE then .ok true
           else match whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d tyE with
             | .error _ => .error () | .ok wTy => .ok (isCharConstFO wTy)
         match tyOk with
         | .error _ => .error ()
         | .ok ok =>
           match ok with
           | false => .ok none
           | true =>
             match extractCharFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d chE with
             | .error _ => .error ()
             | .ok optCp =>
               match optCp with
               | none => .ok none
               | some cp =>
                 match hcp : isValidCharScalarFO cp with
                 | false => .ok none
                 | true =>
                   match foldCharListFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d tlE with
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
    cases hw : whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d e with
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
        reducePrimUn1FastP ctx.effectivePrim (fuel + 1) (mkTrieOfEnv env) 0 d r a ∧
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
      cases hf : foldCharListFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d a with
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
  by_cases h2 : isIntUn1Role r = true
  · (rw [if_pos h2] <;> try rw [if_pos h2])
    have hpInt : ctx.prim.int = true := by
      unfold isIntUn1Role at h2
      simp only [roleEqFO_eq, Bool.or_eq_true, beq_iff_eq] at h2
      rcases h2 with rfl | rfl <;> exact hrole
    have hIntE : ctx.hasIntCtors = intCtorsSupportedIdx (mkTrieOfEnv env) 0 :=
      (hfa.hasIntCtors hpInt).trans (intCtorsSupportedIdx_eq hag).symm
    rw [hIntE, hnatE]
    by_cases hs : intUn1CapOk (intCtorsSupportedIdx (mkTrieOfEnv env) 0)
        (natLitSupportedIdx (mkTrieOfEnv env) 0) r = true
    · (rw [if_pos hs] <;> try rw [if_pos hs])
      rw [ih.extractInt d a ha]
      refine ⟨rfl, fun out hout => ?_⟩
      cases hf : extractIntFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d a with
      | error _ => simp only [hf] at hout; exact nomatch hout
      | ok optA =>
        simp only [hf] at hout
        cases optA with
        | none => exact nomatch (SilentM.ok.inj hout)
        | some sa =>
          try dsimp only at hout
          unfold intUn1CapOk at hs
          unfold evalIntUn1Prim at hout
          by_cases hneg : roleEqFO r .intNeg = true
          · rw [if_pos hneg] at hs hout
            obtain rfl := Option.some.inj (SilentM.ok.inj hout)
            exact constsResolve_mkIntExpr ((intCtorsSupportedIdx_eq hag).symm.trans hs) (primIntNeg sa)
          · rw [if_neg hneg] at hs hout
            obtain rfl := Option.some.inj (SilentM.ok.inj hout)
            exact constsResolve_natLit_expr ((natLitSupportedIdx_eq hag).symm.trans hs) (primIntNatAbs sa)
    · (rw [if_neg hs] <;> try rw [if_neg hs])
      exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩
  (rw [if_neg h2] <;> try rw [if_neg h2])
  by_cases h4 : roleEqFO r .charUtf8Size = true
  · (rw [if_pos h4] <;> try rw [if_pos h4])
    rw [hnatE]
    by_cases hs : natLitSupportedIdx (mkTrieOfEnv env) 0 = true
    · (rw [if_pos hs] <;> try rw [if_pos hs])
      rw [ih.extractChar d a ha]
      refine ⟨rfl, fun out hout => ?_⟩
      cases hf : extractCharFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d a with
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
  by_cases h5 : isStrLitUn1Role r = true
  · (rw [if_pos h5] <;> try rw [if_pos h5])
    have hpStr : ctx.prim.str = true := by
      unfold isStrLitUn1Role at h5
      simp only [roleEqFO_eq, Bool.or_eq_true, beq_iff_eq] at h5
      rcases h5 with (rfl | rfl) | rfl <;> exact hrole
    have hToBAE : ctx.hasStrToBA = strToBASupportedIdx (mkTrieOfEnv env) 0 :=
      (hfa.hasStrToBA hpStr).trans (strToBASupportedIdx_eq hag).symm
    rw [hnatE, hstrE, hToBAE]
    by_cases hs : strLitUn1CapOk (natLitSupportedIdx (mkTrieOfEnv env) 0)
        (strLitSupportedIdx (mkTrieOfEnv env) 0) (strToBASupportedIdx (mkTrieOfEnv env) 0) r = true
    · (rw [if_pos hs] <;> try rw [if_pos hs])
      rw [(ih.whnf d a ha).1]
      refine ⟨rfl, fun out hout => ?_⟩
      cases hw : whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d a with
      | error _ => simp only [hw] at hout; exact nomatch hout
      | ok wa =>
        simp only [hw] at hout
        cases hsl : exprAsStrLit? wa with
        | none => simp only [hsl] at hout; exact nomatch (SilentM.ok.inj hout)
        | some s =>
          simp only [hsl] at hout
          unfold strLitUn1CapOk at hs
          unfold evalStrLitUn1Prim at hout
          by_cases hub : roleEqFO r .stringUtf8ByteSize = true
          · rw [if_pos hub] at hs hout
            obtain rfl := Option.some.inj (SilentM.ok.inj hout)
            exact constsResolve_natLit_expr ((natLitSupportedIdx_eq hag).symm.trans hs) _
          · rw [if_neg hub] at hs hout
            by_cases hbk : roleEqFO r .stringBack = true
            · rw [if_pos hbk] at hs hout
              obtain rfl := Option.some.inj (SilentM.ok.inj hout)
              exact constsResolve_charOfNatLit ((strLitSupportedIdx_eq hag).symm.trans hs) _
            · rw [if_neg hbk] at hs hout
              by_cases hemp : primBytesIsEmpty s.toByteArray.data.toList = true
              · rw [if_pos hemp] at hout
                obtain rfl := Option.some.inj (SilentM.ok.inj hout)
                exact constsResolve_byteArrayEmpty ((strToBASupportedIdx_eq hag).symm.trans hs)
              · rw [if_neg hemp] at hout; exact nomatch (SilentM.ok.inj hout)
    · (rw [if_neg hs] <;> try rw [if_neg hs])
      exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩
  (rw [if_neg h5] <;> try rw [if_neg h5])
  exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩

private theorem step_sim_reducePrimBin2 {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) {fuel : Nat} (ih : CoreFinalSim env ctx fuel) :
    ∀ d r a b, isPrimArity2Role ctx.prim r = true →
      a.constsResolve env = true → b.constsResolve env = true →
      reducePrimBin2Final (fuel + 1) ctx d r a b =
        reducePrimBin2FastP ctx.effectivePrim (fuel + 1) (mkTrieOfEnv env) 0 d r a b ∧
      ∀ out, reducePrimBin2Final (fuel + 1) ctx d r a b = .ok (some out) →
        out.constsResolve env = true := by
  intro d r a b hrole ha hb
  have hag := mkTrieOfEnv_agree env
  have hnatE : ctx.hasNat = natLitSupportedIdx (mkTrieOfEnv env) 0 :=
    hfa.hasNat.trans (natLitSupportedIdx_eq hag).symm
  have hstrE : ctx.hasStr = strLitSupportedIdx (mkTrieOfEnv env) 0 :=
    hfa.hasStr.trans (strLitSupportedIdx_eq hag).symm
  unfold reducePrimBin2Final reducePrimBin2FastP
  by_cases hg1 : isIntBin2Role r = true
  · (rw [if_pos hg1] <;> try rw [if_pos hg1])
    have hpInt : ctx.prim.int = true := by
      unfold isIntBin2Role at hg1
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
      cases hfa' : extractIntFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d a with
      | error _ => simp only [hfa'] at hout; exact nomatch hout
      | ok optA =>
        simp only [hfa'] at hout
        cases optA with
        | none => exact nomatch (SilentM.ok.inj hout)
        | some sa =>
          cases hfb' : extractIntFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d b with
          | error _ => simp only [hfb'] at hout; exact nomatch hout
          | ok optB =>
            simp only [hfb'] at hout
            cases optB with
            | none => exact nomatch (SilentM.ok.inj hout)
            | some sb =>
              try dsimp only at hout
              unfold evalIntBin2Prim at hout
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
  by_cases hg2 : isIntNatRole r = true
  · (rw [if_pos hg2] <;> try rw [if_pos hg2])
    have hpInt : ctx.prim.int = true := by
      unfold isIntNatRole at hg2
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
      cases hfa' : extractIntFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d a with
      | error _ => simp only [hfa'] at hout; exact nomatch hout
      | ok optA =>
        simp only [hfa'] at hout
        cases optA with
        | none => exact nomatch (SilentM.ok.inj hout)
        | some sa =>
          cases hfb' : extractNatFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d b with
          | error _ => simp only [hfb'] at hout; exact nomatch hout
          | ok optN =>
            simp only [hfb'] at hout
            cases optN with
            | none => exact nomatch (SilentM.ok.inj hout)
            | some n =>
              try dsimp only at hout
              unfold evalIntNatPrim at hout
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
          extractBvOfNatFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d w b :=
        fun w => ih.extractBvOfNat d w b hb
      simp only [hBvE]
      refine ⟨rfl, fun out hout => ?_⟩
      cases hw : extractNatFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d a with
      | error _ => simp only [hw] at hout; exact nomatch hout
      | ok optW =>
        simp only [hw] at hout
        cases optW with
        | none => exact nomatch (SilentM.ok.inj hout)
        | some w =>
          dsimp only at hout
          by_cases hcap : Nat.ble w primCapMax = true
          · rw [if_pos hcap] at hout
            cases hn : extractBvOfNatFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d w b with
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
  by_cases hg4 : isStrLitBin2Role r = true
  · (rw [if_pos hg4] <;> try rw [if_pos hg4])
    have hpStr : ctx.prim.str = true := by
      unfold isStrLitBin2Role at hg4
      simp only [roleEqFO_eq, Bool.or_eq_true, beq_iff_eq] at hg4
      rcases hg4 with rfl | rfl <;> exact hrole
    have hDecE : ctx.hasStrDecEq = strDecEqSupportedIdx (mkTrieOfEnv env) 0 :=
      (hfa.hasStrDecEq hpStr).trans (strDecEqSupportedIdx_eq hag).symm
    rw [hstrE, hDecE]
    by_cases hs : strLitBin2CapOk (strLitSupportedIdx (mkTrieOfEnv env) 0)
        (strDecEqSupportedIdx (mkTrieOfEnv env) 0) r = true
    · (rw [if_pos hs] <;> try rw [if_pos hs])
      rw [(ih.whnf d a ha).1, (ih.whnf d b hb).1]
      refine ⟨rfl, fun out hout => ?_⟩
      cases hwa : whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d a with
      | error _ => simp only [hwa] at hout; exact nomatch hout
      | ok wa =>
        simp only [hwa] at hout
        cases hs1 : exprAsStrLit? wa with
        | none => simp only [hs1] at hout; exact nomatch (SilentM.ok.inj hout)
        | some s₁ =>
          simp only [hs1] at hout
          cases hwb : whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d b with
          | error _ => simp only [hwb] at hout; exact nomatch hout
          | ok wb =>
            simp only [hwb] at hout
            cases hs2 : exprAsStrLit? wb with
            | none => simp only [hs2] at hout; exact nomatch (SilentM.ok.inj hout)
            | some s₂ =>
              simp only [hs2] at hout
              unfold strLitBin2CapOk at hs
              unfold evalStrLitBin2Prim at hout
              by_cases hdeq : roleEqFO r .stringDecEq = true
              · rw [if_pos hdeq] at hs hout
                by_cases heq : primBytesEq s₁.toByteArray.data.toList s₂.toByteArray.data.toList = true
                · rw [if_pos heq] at hout
                  obtain rfl := Option.some.inj (SilentM.ok.inj hout)
                  exact constsResolve_mkStrDecEqReflExpr ((strDecEqSupportedIdx_eq hag).symm.trans hs) s₁
                · rw [if_neg heq] at hout; exact nomatch (SilentM.ok.inj hout)
              · rw [if_neg hdeq] at hs hout
                obtain rfl := Option.some.inj (SilentM.ok.inj hout)
                exact constsResolve_strLit_expr ((strLitSupportedIdx_eq hag).symm.trans hs) _
    · (rw [if_neg hs] <;> try rw [if_neg hs])
      exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩
  (rw [if_neg hg4] <;> try rw [if_neg hg4])
  exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩

private theorem step_sim_reducePrimTri3 {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) {fuel : Nat} (ih : CoreFinalSim env ctx fuel) :
    ∀ d r a b c, isPrimArity3Role ctx.prim r = true →
      a.constsResolve env = true → b.constsResolve env = true → c.constsResolve env = true →
      reducePrimTri3Final (fuel + 1) ctx d r a b c =
        reducePrimTri3FastP ctx.effectivePrim (fuel + 1) (mkTrieOfEnv env) 0 d r a b c ∧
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
          extractBvOfNatFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d w b :=
        fun w => ih.extractBvOfNat d w b hb
      have hBvC : ∀ w, extractBvOfNatFinal fuel ctx d w c =
          extractBvOfNatFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d w c :=
        fun w => ih.extractBvOfNat d w c hc
      simp only [hBvB, hBvC]
      refine ⟨rfl, fun out hout => ?_⟩
      cases hw : extractNatFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d a with
      | error _ => simp only [hw] at hout; exact nomatch hout
      | ok optW =>
        simp only [hw] at hout
        cases optW with
        | none => exact nomatch (SilentM.ok.inj hout)
        | some w =>
          dsimp only at hout
          by_cases hcap : Nat.ble w primCapMax = true
          · rw [if_pos hcap] at hout
            cases hl : extractBvOfNatFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d w b with
            | error _ => simp only [hl] at hout; exact nomatch hout
            | ok optL =>
              simp only [hl] at hout
              cases optL with
              | none => exact nomatch (SilentM.ok.inj hout)
              | some l =>
                cases hr : extractBvOfNatFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d w c with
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
        reducePrimFastP ctx.effectivePrim (fuel + 1) (mkTrieOfEnv env) 0 d e ∧
      ∀ out, reducePrimFinal (fuel + 1) ctx d e = .ok (some out) →
        out.constsResolve env = true := by
  intro d e he
  have hag := mkTrieOfEnv_agree env
  unfold reducePrimFinal reducePrimFastP
  have hclE : classifyPrimRedFO ctx.effectivePrim e = classifyPrimRedFO ctx.prim e := rfl
  rw [hclE]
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
    ∀ d (h : IotaRecHead md),
      env.find? h.recName = some (.recInfo h.cv h.majorIdx h.ruleParams h.rules) →
      (∀ a ∈ h.args, a.constsResolve env = true) →
      iotaRecFinal (fuel + 1) ctx d h = iotaRecFastP ctx.effectivePrim (fuel + 1) (mkTrieOfEnv env) 0 d h ∧
      ∀ r, iotaRecFinal (fuel + 1) ctx d h = .ok (some r) → r.constsResolve env = true := by
  intro d h hrecFind hargsRes
  have hag := mkTrieOfEnv_agree env
  have hstrE : ctx.hasStr = strLitSupportedIdx (mkTrieOfEnv env) 0 :=
    hfa.hasStr.trans (strLitSupportedIdx_eq hag).symm
  unfold iotaRecFinal iotaRecFastP
  try dsimp only
  have hrawRes : (h.args.getD h.majorIdx (.bvar 0)).constsResolve env = true :=
    getD_constsResolve h.majorIdx hargsRes
  have hFire : ∀ (hit : IotaMajorHit md),
      hit.major.constsResolve env = true →
      iotaMajorRuleIdx (mkTrieOfEnv env) 0 h.rules hit.major = some hit.mr →
      (if recRuleFireIsInertFO hit.mr.rule.fire then SilentM.error ()
       else
         let comps := recFireComparandsFO hit.mr.rule h.cv.levelParams h.us
           hit.mr.cvj.levelParams h.args h.ruleParams
         match liftOptSilent (md := md) (Level.isEquivListPure fuel hit.mr.usj comps.1) with
         | .error _ => .error ()
         | .ok oklev =>
           match oklev with
           | false => .ok none
           | true =>
             let paramOk : SilentM md Bool :=
               if hit.mr.rule.compareParams then
                 defEqListFinal fuel ctx d
                   (hit.mr.margs.take hit.mr.rule.ctorParams) comps.2
               else .ok true
             match paramOk with
             | .error _ => .error ()
             | .ok okp =>
               match okp with
               | false => .ok none
               | true =>
                 let recArity := h.majorIdx + 1
                 let ok1Step : SilentM md Bool :=
                   if slotsNeverFO h.cv.type recArity then .ok true
                   else
                     let recTyInst := exprInstLevelParamsFO h.cv.levelParams h.us h.cv.type
                     if slotsNeverFO recTyInst recArity then .ok true
                     else
                       iotaCertsSpineFinal fuel ctx d true recTyInst []
                         (h.args.take h.majorIdx ++ [hit.major])
                 match ok1Step with
                 | .error _ => .error ()
                 | .ok ok1 =>
                   match ok1 with
                   | false => .ok none
                   | true =>
                     let ctorArity := hit.mr.rule.ctorParams + hit.mr.rule.nfields
                     let needIdx := !Nat.beq h.majorIdx h.ruleParams
                     let ok2AndIdx : SilentM md Bool :=
                       if slotsNeverFO hit.mr.cvj.type ctorArity && !needIdx then .ok true
                       else
                         let ctorTyInst :=
                           exprInstLevelParamsFO hit.mr.cvj.levelParams hit.mr.usj hit.mr.cvj.type
                         let ok2Step : SilentM md Bool :=
                           if slotsNeverFO hit.mr.cvj.type ctorArity ||
                               slotsNeverFO ctorTyInst ctorArity then .ok true
                           else
                             iotaCertsSpineFinal fuel ctx d true ctorTyInst [] hit.mr.margs
                         match ok2Step with
                         | .error _ => .error ()
                         | .ok ok2 =>
                           match ok2 with
                           | false => .ok false
                           | true =>
                             if !needIdx then .ok true
                             else
                               match piResidualFO ctorTyInst hit.mr.margs with
                               | some residual =>
                                 defEqListFinal fuel ctx d
                                   (residual.getAppArgsFast.drop hit.mr.rule.ctorParams)
                                   ((h.args.take h.majorIdx).drop h.ruleParams)
                               | none => .ok false
                     match ok2AndIdx with
                     | .error _ => .error ()
                     | .ok ok2i =>
                       match ok2i with
                       | false => .ok none
                       | true =>
                         .ok (some (iotaApplyRhsFO
                           (exprInstLevelParamsFO h.cv.levelParams h.us hit.mr.rule.rhs)
                           (h.args.take h.ruleParams ++ hit.mr.margs.drop hit.mr.rule.ctorParams))) :
       SilentM md (Option (Expr md))) =
      (if recRuleFireIsInertFO hit.mr.rule.fire then SilentM.error ()
       else
         let comps := recFireComparandsFO hit.mr.rule h.cv.levelParams h.us
           hit.mr.cvj.levelParams h.args h.ruleParams
         match liftOptSilent (md := md) (Level.isEquivListPure fuel hit.mr.usj comps.1) with
         | .error _ => .error ()
         | .ok oklev =>
           match oklev with
           | false => .ok none
           | true =>
             let paramOk : SilentM md Bool :=
               if hit.mr.rule.compareParams then
                 defEqListFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d
                   (hit.mr.margs.take hit.mr.rule.ctorParams) comps.2
               else .ok true
             match paramOk with
             | .error _ => .error ()
             | .ok okp =>
               match okp with
               | false => .ok none
               | true =>
                 let recArity := h.majorIdx + 1
                 let ok1Step : SilentM md Bool :=
                   if slotsNeverFO h.cv.type recArity then .ok true
                   else
                     let recTyInst := exprInstLevelParamsFO h.cv.levelParams h.us h.cv.type
                     if slotsNeverFO recTyInst recArity then .ok true
                     else
                       iotaCertsSpineFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true recTyInst []
                         (h.args.take h.majorIdx ++ [hit.major])
                 match ok1Step with
                 | .error _ => .error ()
                 | .ok ok1 =>
                   match ok1 with
                   | false => .ok none
                   | true =>
                     let ctorArity := hit.mr.rule.ctorParams + hit.mr.rule.nfields
                     let needIdx := !Nat.beq h.majorIdx h.ruleParams
                     let ok2AndIdx : SilentM md Bool :=
                       if slotsNeverFO hit.mr.cvj.type ctorArity && !needIdx then .ok true
                       else
                         let ctorTyInst :=
                           exprInstLevelParamsFO hit.mr.cvj.levelParams hit.mr.usj hit.mr.cvj.type
                         let ok2Step : SilentM md Bool :=
                           if slotsNeverFO hit.mr.cvj.type ctorArity ||
                               slotsNeverFO ctorTyInst ctorArity then .ok true
                           else
                             iotaCertsSpineFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true ctorTyInst [] hit.mr.margs
                         match ok2Step with
                         | .error _ => .error ()
                         | .ok ok2 =>
                           match ok2 with
                           | false => .ok false
                           | true =>
                             if !needIdx then .ok true
                             else
                               match piResidualFO ctorTyInst hit.mr.margs with
                               | some residual =>
                                 defEqListFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d
                                   (residual.getAppArgsFast.drop hit.mr.rule.ctorParams)
                                   ((h.args.take h.majorIdx).drop h.ruleParams)
                               | none => .ok false
                     match ok2AndIdx with
                     | .error _ => .error ()
                     | .ok ok2i =>
                       match ok2i with
                       | false => .ok none
                       | true =>
                         .ok (some (iotaApplyRhsFO
                           (exprInstLevelParamsFO h.cv.levelParams h.us hit.mr.rule.rhs)
                           (h.args.take h.ruleParams ++ hit.mr.margs.drop hit.mr.rule.ctorParams)))) ∧
      ∀ r,
        (if recRuleFireIsInertFO hit.mr.rule.fire then SilentM.error ()
         else
           let comps := recFireComparandsFO hit.mr.rule h.cv.levelParams h.us
             hit.mr.cvj.levelParams h.args h.ruleParams
           match liftOptSilent (md := md) (Level.isEquivListPure fuel hit.mr.usj comps.1) with
           | .error _ => .error ()
           | .ok oklev =>
             match oklev with
             | false => .ok none
             | true =>
               let paramOk : SilentM md Bool :=
                 if hit.mr.rule.compareParams then
                   defEqListFinal fuel ctx d
                     (hit.mr.margs.take hit.mr.rule.ctorParams) comps.2
                 else .ok true
               match paramOk with
               | .error _ => .error ()
               | .ok okp =>
                 match okp with
                 | false => .ok none
                 | true =>
                   let recArity := h.majorIdx + 1
                   let ok1Step : SilentM md Bool :=
                     if slotsNeverFO h.cv.type recArity then .ok true
                     else
                       let recTyInst := exprInstLevelParamsFO h.cv.levelParams h.us h.cv.type
                       if slotsNeverFO recTyInst recArity then .ok true
                       else
                         iotaCertsSpineFinal fuel ctx d true recTyInst []
                           (h.args.take h.majorIdx ++ [hit.major])
                   match ok1Step with
                   | .error _ => .error ()
                   | .ok ok1 =>
                     match ok1 with
                     | false => .ok none
                     | true =>
                       let ctorArity := hit.mr.rule.ctorParams + hit.mr.rule.nfields
                       let needIdx := !Nat.beq h.majorIdx h.ruleParams
                       let ok2AndIdx : SilentM md Bool :=
                         if slotsNeverFO hit.mr.cvj.type ctorArity && !needIdx then .ok true
                         else
                           let ctorTyInst :=
                             exprInstLevelParamsFO hit.mr.cvj.levelParams hit.mr.usj hit.mr.cvj.type
                           let ok2Step : SilentM md Bool :=
                             if slotsNeverFO hit.mr.cvj.type ctorArity ||
                                 slotsNeverFO ctorTyInst ctorArity then .ok true
                             else
                               iotaCertsSpineFinal fuel ctx d true ctorTyInst [] hit.mr.margs
                           match ok2Step with
                           | .error _ => .error ()
                           | .ok ok2 =>
                             match ok2 with
                             | false => .ok false
                             | true =>
                               if !needIdx then .ok true
                               else
                                 match piResidualFO ctorTyInst hit.mr.margs with
                                 | some residual =>
                                   defEqListFinal fuel ctx d
                                     (residual.getAppArgsFast.drop hit.mr.rule.ctorParams)
                                     ((h.args.take h.majorIdx).drop h.ruleParams)
                                 | none => .ok false
                       match ok2AndIdx with
                       | .error _ => .error ()
                       | .ok ok2i =>
                         match ok2i with
                         | false => .ok none
                         | true =>
                           .ok (some (iotaApplyRhsFO
                             (exprInstLevelParamsFO h.cv.levelParams h.us hit.mr.rule.rhs)
                             (h.args.take h.ruleParams ++ hit.mr.margs.drop hit.mr.rule.ctorParams))) :
         SilentM md (Option (Expr md))) = .ok (some r) →
        r.constsResolve env = true := by
    intro hit hmRes himr
    have hmrl : ∃ nP nF, hit.mr.rule ∈ h.rules ∧
        env.find? hit.mr.ctorName = some (.ctorInfo hit.mr.cvj nP nF) ∧
        ∀ a ∈ hit.mr.margs, a.constsResolve env = true := by
      unfold iotaMajorRuleIdx at himr; dsimp only at himr
      cases hfne : exprAsConst? (collectAppSpineAcc hit.major []).fn with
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
              · have hmrEq := Option.some.inj himr
                have hmemR : rl ∈ h.rules := by
                  have : ∀ ls, findRecRuleByCtor hd.name ls = some rl → rl ∈ ls := by
                    intro ls; induction ls with
                    | nil => intro hx; unfold findRecRuleByCtor at hx; exact nomatch hx
                    | cons x xs ihx =>
                      try dsimp only
                      intro hx; unfold findRecRuleByCtor at hx
                      split at hx
                      · obtain rfl := Option.some.inj hx; exact List.mem_cons_self
                      · exact List.mem_cons_of_mem x (ihx hx)
                  exact this h.rules hfr
                rw [hag] at hfi
                have hspM := collectAppSpineAcc_eq hit.major []
                have hmA := constsResolve_getAppArgs hmRes
                rw [← List.append_nil hit.major.getAppArgs, ← hspM.2] at hmA
                rw [← hmrEq]
                exact ⟨nP, nF, hmemR, hfi, hmA⟩
              · exact nomatch himr
          | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | recInfo _ _ _ _
          | projInfo _ => exact nomatch himr
    obtain ⟨_, _, hrlMem, hcvjFind, hmargsRes⟩ := hmrl
    have hOutRes : (iotaApplyRhsFO
        (exprInstLevelParamsFO h.cv.levelParams h.us hit.mr.rule.rhs)
        (h.args.take h.ruleParams ++ hit.mr.margs.drop hit.mr.rule.ctorParams)).constsResolve env = true := by
      have hrhsRes : (exprInstLevelParamsFO h.cv.levelParams h.us hit.mr.rule.rhs).constsResolve env = true := by
        rw [exprInstLevelParamsFO_eq]
        exact (Expr.constsResolve_instantiateLevelParams _ _).trans
          ((hwf _ (List.mem_of_find?_eq_some hrecFind)).2.2.2.2.2.1
            h.cv h.majorIdx h.ruleParams h.rules rfl hit.mr.rule hrlMem).2.2.1
      refine iotaApplyRhsFO_res hrhsRes ?_
      intro a ha
      rcases List.mem_append.mp ha with h1 | h2
      · exact take_constsResolve _ hargsRes a h1
      · exact drop_constsResolve _ hmargsRes a h2
    by_cases hiner : recRuleFireIsInertFO hit.mr.rule.fire = true
    · (rw [if_pos hiner] <;> try rw [if_pos hiner])
      exact ⟨rfl, fun _ h' => nomatch h'⟩
    · (rw [if_neg hiner] <;> try rw [if_neg hiner])
      dsimp only
      cases hlvl : liftOptSilent (md := md)
          (Level.isEquivListPure fuel hit.mr.usj
            (recFireComparandsFO hit.mr.rule h.cv.levelParams h.us hit.mr.cvj.levelParams
              h.args h.ruleParams).1) with
      | error _ => exact ⟨rfl, fun _ h' => nomatch h'⟩
      | ok lvlOk =>
        try dsimp only
        cases lvlOk with
        | false => exact ⟨rfl, fun _ h' => nomatch (SilentM.ok.inj h')⟩
        | true =>
          try dsimp only
          have hcompRes := recFireComparandsFO_constsResolve hwf hrecFind hrlMem h.us
            hit.mr.cvj.levelParams hargsRes
          have hparamEq : (if hit.mr.rule.compareParams then
              defEqListFinal fuel ctx d (hit.mr.margs.take hit.mr.rule.ctorParams)
                (recFireComparandsFO hit.mr.rule h.cv.levelParams h.us hit.mr.cvj.levelParams
                  h.args h.ruleParams).2
            else .ok true) =
            (if hit.mr.rule.compareParams then
              defEqListFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d (hit.mr.margs.take hit.mr.rule.ctorParams)
                (recFireComparandsFO hit.mr.rule h.cv.levelParams h.us hit.mr.cvj.levelParams
                  h.args h.ruleParams).2
            else .ok true) := by
            cases hit.mr.rule.compareParams with
            | false => rfl
            | true =>
              try dsimp only
              exact ih.defEqList d _ _ (take_constsResolve _ hmargsRes) hcompRes
          try dsimp only
          rw [hparamEq]
          cases (if hit.mr.rule.compareParams then
              defEqListFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d (hit.mr.margs.take hit.mr.rule.ctorParams)
                (recFireComparandsFO hit.mr.rule h.cv.levelParams h.us hit.mr.cvj.levelParams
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
              have hmajArgsRes : ∀ a ∈ h.args.take h.majorIdx ++ [hit.major], a.constsResolve env = true := by
                intro a ha
                rcases List.mem_append.mp ha with h1 | h2
                · exact take_constsResolve _ hargsRes a h1
                · rw [List.mem_singleton.mp h2]; exact hmRes
              have hok1Eq :
                  (if slotsNeverFO h.cv.type (h.majorIdx + 1) then SilentM.ok true
                   else if slotsNeverFO (exprInstLevelParamsFO h.cv.levelParams h.us h.cv.type)
                       (h.majorIdx + 1) then .ok true
                   else iotaCertsSpineFinal fuel ctx d true
                     (exprInstLevelParamsFO h.cv.levelParams h.us h.cv.type) []
                     (h.args.take h.majorIdx ++ [hit.major])) =
                  (if slotsNeverFO h.cv.type (h.majorIdx + 1) then SilentM.ok true
                   else if slotsNeverFO (exprInstLevelParamsFO h.cv.levelParams h.us h.cv.type)
                       (h.majorIdx + 1) then .ok true
                   else iotaCertsSpineFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true
                     (exprInstLevelParamsFO h.cv.levelParams h.us h.cv.type) []
                     (h.args.take h.majorIdx ++ [hit.major])) := by
                rw [ih.iotaCertsSpine d true _ [] _ htyRecRes rfl (fun _ hx => nomatch hx) hmajArgsRes]
              try dsimp only
              rw [hok1Eq]
              cases (if slotsNeverFO h.cv.type (h.majorIdx + 1) then SilentM.ok true
                  else if slotsNeverFO (exprInstLevelParamsFO h.cv.levelParams h.us h.cv.type)
                      (h.majorIdx + 1) then .ok true
                  else iotaCertsSpineFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true
                    (exprInstLevelParamsFO h.cv.levelParams h.us h.cv.type) []
                    (h.args.take h.majorIdx ++ [hit.major])) with
              | error _ => exact ⟨rfl, fun _ h' => nomatch h'⟩
              | ok ok1 =>
                try dsimp only
                cases ok1 with
                | false => exact ⟨rfl, fun _ h' => nomatch (SilentM.ok.inj h')⟩
                | true =>
                  try dsimp only
                  have htyCRes : (exprInstLevelParamsFO hit.mr.cvj.levelParams hit.mr.usj hit.mr.cvj.type).constsResolve env = true := by
                    rw [exprInstLevelParamsFO_eq]
                    exact constsResolve_const_type hwf hcvjFind hit.mr.usj
                  by_cases hfast : (slotsNeverFO hit.mr.cvj.type (hit.mr.rule.ctorParams + hit.mr.rule.nfields) &&
                      !!Nat.beq h.majorIdx h.ruleParams) = true
                  · (rw [if_pos hfast] <;> try rw [if_pos hfast])
                    exact ⟨rfl, fun r hr => by obtain rfl := Option.some.inj (SilentM.ok.inj hr); exact hOutRes⟩
                  · (rw [if_neg hfast] <;> try rw [if_neg hfast])
                    rw [ih.iotaCertsSpine d true _ [] _ htyCRes rfl (fun _ hx => nomatch hx) hmargsRes]
                    cases (if slotsNeverFO hit.mr.cvj.type (hit.mr.rule.ctorParams + hit.mr.rule.nfields) ||
                        slotsNeverFO (exprInstLevelParamsFO hit.mr.cvj.levelParams hit.mr.usj hit.mr.cvj.type)
                          (hit.mr.rule.ctorParams + hit.mr.rule.nfields) then SilentM.ok true
                      else iotaCertsSpineFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true
                        (exprInstLevelParamsFO hit.mr.cvj.levelParams hit.mr.usj hit.mr.cvj.type)
                        [] hit.mr.margs) with
                    | error _ => exact ⟨rfl, fun _ h' => nomatch h'⟩
                    | ok ok2 =>
                      try dsimp only
                      cases ok2 with
                      | false => exact ⟨rfl, fun _ h' => nomatch (SilentM.ok.inj h')⟩
                      | true =>
                        try dsimp only
                        by_cases hni : (!!Nat.beq h.majorIdx h.ruleParams) = true
                        · (rw [if_pos hni] <;> try rw [if_pos hni])
                          exact ⟨rfl, fun r hr => by obtain rfl := Option.some.inj (SilentM.ok.inj hr); exact hOutRes⟩
                        · (rw [if_neg hni] <;> try rw [if_neg hni])
                          cases hpr : piResidualFO
                              (exprInstLevelParamsFO hit.mr.cvj.levelParams hit.mr.usj hit.mr.cvj.type)
                              hit.mr.margs with
                          | none => exact ⟨rfl, fun _ h' => nomatch (SilentM.ok.inj h')⟩
                          | some residual =>
                            try dsimp only
                            rw [piResidualFO_eq] at hpr
                            have hresR := constsResolve_piResidual _ _ _ htyCRes hmargsRes hpr
                            have hdropR : ∀ x ∈ residual.getAppArgsFast.drop hit.mr.rule.ctorParams,
                                x.constsResolve env = true := by
                              rw [Expr.getAppArgsFast_eq]
                              exact drop_constsResolve _ (constsResolve_getAppArgs hresR)
                            rw [ih.defEqList d _ _ hdropR (drop_constsResolve _ (take_constsResolve _ hargsRes))]
                            cases defEqListFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d
                                (residual.getAppArgsFast.drop hit.mr.rule.ctorParams)
                                ((h.args.take h.majorIdx).drop h.ruleParams) with
                            | error _ => exact ⟨rfl, fun _ h' => nomatch h'⟩
                            | ok ok2i =>
                              try dsimp only
                              cases ok2i with
                              | false => exact ⟨rfl, fun _ h' => nomatch (SilentM.ok.inj h')⟩
                              | true =>
                                exact ⟨rfl, fun r hr => by obtain rfl := Option.some.inj (SilentM.ok.inj hr); exact hOutRes⟩
  by_cases hk : recRuleKFO h.rules = true
  · (rw [if_pos hk] <;> try rw [if_pos hk])
    rw [iotaMajorRuleFinal_eq hfa h.rules hrawRes]
    cases himr0 : iotaMajorRuleIdx (mkTrieOfEnv env) 0 h.rules (h.args.getD h.majorIdx (.bvar 0)) with
    | some mr => try dsimp only; exact hFire ⟨_, mr⟩ hrawRes himr0
    | none =>
      try dsimp only
      obtain ⟨hmtcEq, hmtcRes⟩ := ih.majorToCtor d h.rules _ (hrc.of_find hrecFind) hrawRes
      rw [hmtcEq]
      cases hmtc : majorToCtorFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d h.rules _ with
      | error _ => exact ⟨rfl, fun _ h' => nomatch h'⟩
      | ok majorK =>
        try dsimp only
        by_cases heq : exprEqFO majorK (h.args.getD h.majorIdx (.bvar 0)) = true
        · (rw [if_pos heq] <;> try rw [if_pos heq])
          exact ⟨rfl, fun _ h' => nomatch (SilentM.ok.inj h')⟩
        · (rw [if_neg heq] <;> try rw [if_neg heq])
          have hmKRes := hmtcRes majorK (hmtcEq.trans hmtc)
          rw [iotaMajorRuleFinal_eq hfa h.rules hmKRes]
          cases himrK : iotaMajorRuleIdx (mkTrieOfEnv env) 0 h.rules majorK with
          | none => exact ⟨rfl, fun _ h' => nomatch (SilentM.ok.inj h')⟩
          | some mr => try dsimp only; exact hFire ⟨majorK, mr⟩ hmKRes himrK
  · (rw [if_neg hk] <;> try rw [if_neg hk])
    obtain ⟨hs1Eq, hs1Res⟩ := natAddSuccStepFinal_eq hfa hrawRes
    rw [hs1Eq]
    cases hs1 : (if ctx.effectivePrim.natOps then natAddSuccStepIdx (mkTrieOfEnv env) 0 _ else none) with
    | some majorS =>
      try dsimp only
      have hmSRes := hs1Res majorS (hs1Eq.trans hs1)
      rw [iotaMajorRuleFinal_eq hfa h.rules hmSRes]
      cases himrS : iotaMajorRuleIdx (mkTrieOfEnv env) 0 h.rules majorS with
      | none => exact ⟨rfl, fun _ h' => nomatch (SilentM.ok.inj h')⟩
      | some mr => try dsimp only; exact hFire ⟨majorS, mr⟩ hmSRes himrS
    | none =>
      try dsimp only
      obtain ⟨hwEq, hwRes⟩ := ih.whnf d _ hrawRes
      rw [hwEq]
      cases hw : whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d _ with
      | error _ => exact ⟨rfl, fun _ h' => nomatch h'⟩
      | ok major0 =>
        try dsimp only
        have hm0Res := hwRes major0 (hwEq.trans hw)
        obtain ⟨hs2Eq, hs2Res⟩ := natAddSuccStepFinal_eq hfa hm0Res
        rw [hs2Eq]
        cases hs2 : (if ctx.effectivePrim.natOps then natAddSuccStepIdx (mkTrieOfEnv env) 0 major0 else none) with
        | some majorS =>
          try dsimp only
          have hmSRes := hs2Res majorS (hs2Eq.trans hs2)
          rw [iotaMajorRuleFinal_eq hfa h.rules hmSRes]
          cases himrS : iotaMajorRuleIdx (mkTrieOfEnv env) 0 h.rules majorS with
          | none => exact ⟨rfl, fun _ h' => nomatch (SilentM.ok.inj h')⟩
          | some mr => try dsimp only; exact hFire ⟨majorS, mr⟩ hmSRes himrS
        | none =>
          try dsimp only
          have hTryM1 : ∀ (major1 : Expr md), major1.constsResolve env = true →
              (match (match iotaMajorRuleFinal ctx h.rules major1 with
                | some mr => SilentM.ok (some ⟨major1, mr⟩)
                | none =>
                  match majorToCtorFinal fuel ctx d h.rules major1 with
                  | .error _ => .error ()
                  | .ok major =>
                    if exprEqFO major major1 then .ok none
                    else
                      match iotaMajorRuleFinal ctx h.rules major with
                      | some mr => .ok (some ⟨major, mr⟩)
                      | none => .ok none : SilentM md (Option (IotaMajorHit md))) with
               | .error _ => .error ()
               | .ok hitOpt =>
                 match hitOpt with
                 | none => .ok none
                 | some hit =>
                   if recRuleFireIsInertFO hit.mr.rule.fire then .error ()
                   else
                     let comps := recFireComparandsFO hit.mr.rule h.cv.levelParams h.us
                       hit.mr.cvj.levelParams h.args h.ruleParams
                     match liftOptSilent (md := md) (Level.isEquivListPure fuel hit.mr.usj comps.1) with
                     | .error _ => .error ()
                     | .ok oklev =>
                       match oklev with
                       | false => .ok none
                       | true =>
                         let paramOk : SilentM md Bool :=
                           if hit.mr.rule.compareParams then
                             defEqListFinal fuel ctx d
                               (hit.mr.margs.take hit.mr.rule.ctorParams) comps.2
                           else .ok true
                         match paramOk with
                         | .error _ => .error ()
                         | .ok okp =>
                           match okp with
                           | false => .ok none
                           | true =>
                             let recArity := h.majorIdx + 1
                             let ok1Step : SilentM md Bool :=
                               if slotsNeverFO h.cv.type recArity then .ok true
                               else
                                 let recTyInst := exprInstLevelParamsFO h.cv.levelParams h.us h.cv.type
                                 if slotsNeverFO recTyInst recArity then .ok true
                                 else
                                   iotaCertsSpineFinal fuel ctx d true recTyInst []
                                     (h.args.take h.majorIdx ++ [hit.major])
                             match ok1Step with
                             | .error _ => .error ()
                             | .ok ok1 =>
                               match ok1 with
                               | false => .ok none
                               | true =>
                                 let ctorArity := hit.mr.rule.ctorParams + hit.mr.rule.nfields
                                 let needIdx := !Nat.beq h.majorIdx h.ruleParams
                                 let ok2AndIdx : SilentM md Bool :=
                                   if slotsNeverFO hit.mr.cvj.type ctorArity && !needIdx then .ok true
                                   else
                                     let ctorTyInst :=
                                       exprInstLevelParamsFO hit.mr.cvj.levelParams hit.mr.usj hit.mr.cvj.type
                                     let ok2Step : SilentM md Bool :=
                                       if slotsNeverFO hit.mr.cvj.type ctorArity ||
                                           slotsNeverFO ctorTyInst ctorArity then .ok true
                                       else
                                         iotaCertsSpineFinal fuel ctx d true ctorTyInst [] hit.mr.margs
                                     match ok2Step with
                                     | .error _ => .error ()
                                     | .ok ok2 =>
                                       match ok2 with
                                       | false => .ok false
                                       | true =>
                                         if !needIdx then .ok true
                                         else
                                           match piResidualFO ctorTyInst hit.mr.margs with
                                           | some residual =>
                                             defEqListFinal fuel ctx d
                                               (residual.getAppArgsFast.drop hit.mr.rule.ctorParams)
                                               ((h.args.take h.majorIdx).drop h.ruleParams)
                                           | none => .ok false
                                 match ok2AndIdx with
                                 | .error _ => .error ()
                                 | .ok ok2i =>
                                   match ok2i with
                                   | false => .ok none
                                   | true =>
                                     .ok (some (iotaApplyRhsFO
                                       (exprInstLevelParamsFO h.cv.levelParams h.us hit.mr.rule.rhs)
                                       (h.args.take h.ruleParams ++ hit.mr.margs.drop hit.mr.rule.ctorParams))) :
               SilentM md (Option (Expr md))) =
              (match (match iotaMajorRuleIdx (mkTrieOfEnv env) 0 h.rules major1 with
                | some mr => SilentM.ok (some ⟨major1, mr⟩)
                | none =>
                  match majorToCtorFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d h.rules major1 with
                  | .error _ => .error ()
                  | .ok major =>
                    if exprEqFO major major1 then .ok none
                    else
                      match iotaMajorRuleIdx (mkTrieOfEnv env) 0 h.rules major with
                      | some mr => .ok (some ⟨major, mr⟩)
                      | none => .ok none : SilentM md (Option (IotaMajorHit md))) with
               | .error _ => .error ()
               | .ok hitOpt =>
                 match hitOpt with
                 | none => .ok none
                 | some hit =>
                   if recRuleFireIsInertFO hit.mr.rule.fire then .error ()
                   else
                     let comps := recFireComparandsFO hit.mr.rule h.cv.levelParams h.us
                       hit.mr.cvj.levelParams h.args h.ruleParams
                     match liftOptSilent (md := md) (Level.isEquivListPure fuel hit.mr.usj comps.1) with
                     | .error _ => .error ()
                     | .ok oklev =>
                       match oklev with
                       | false => .ok none
                       | true =>
                         let paramOk : SilentM md Bool :=
                           if hit.mr.rule.compareParams then
                             defEqListFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d
                               (hit.mr.margs.take hit.mr.rule.ctorParams) comps.2
                           else .ok true
                         match paramOk with
                         | .error _ => .error ()
                         | .ok okp =>
                           match okp with
                           | false => .ok none
                           | true =>
                             let recArity := h.majorIdx + 1
                             let ok1Step : SilentM md Bool :=
                               if slotsNeverFO h.cv.type recArity then .ok true
                               else
                                 let recTyInst := exprInstLevelParamsFO h.cv.levelParams h.us h.cv.type
                                 if slotsNeverFO recTyInst recArity then .ok true
                                 else
                                   iotaCertsSpineFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true recTyInst []
                                     (h.args.take h.majorIdx ++ [hit.major])
                             match ok1Step with
                             | .error _ => .error ()
                             | .ok ok1 =>
                               match ok1 with
                               | false => .ok none
                               | true =>
                                 let ctorArity := hit.mr.rule.ctorParams + hit.mr.rule.nfields
                                 let needIdx := !Nat.beq h.majorIdx h.ruleParams
                                 let ok2AndIdx : SilentM md Bool :=
                                   if slotsNeverFO hit.mr.cvj.type ctorArity && !needIdx then .ok true
                                   else
                                     let ctorTyInst :=
                                       exprInstLevelParamsFO hit.mr.cvj.levelParams hit.mr.usj hit.mr.cvj.type
                                     let ok2Step : SilentM md Bool :=
                                       if slotsNeverFO hit.mr.cvj.type ctorArity ||
                                           slotsNeverFO ctorTyInst ctorArity then .ok true
                                       else
                                         iotaCertsSpineFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true ctorTyInst [] hit.mr.margs
                                     match ok2Step with
                                     | .error _ => .error ()
                                     | .ok ok2 =>
                                       match ok2 with
                                       | false => .ok false
                                       | true =>
                                         if !needIdx then .ok true
                                         else
                                           match piResidualFO ctorTyInst hit.mr.margs with
                                           | some residual =>
                                             defEqListFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d
                                               (residual.getAppArgsFast.drop hit.mr.rule.ctorParams)
                                               ((h.args.take h.majorIdx).drop h.ruleParams)
                                           | none => .ok false
                                 match ok2AndIdx with
                                 | .error _ => .error ()
                                 | .ok ok2i =>
                                   match ok2i with
                                   | false => .ok none
                                   | true =>
                                     .ok (some (iotaApplyRhsFO
                                       (exprInstLevelParamsFO h.cv.levelParams h.us hit.mr.rule.rhs)
                                       (h.args.take h.ruleParams ++ hit.mr.margs.drop hit.mr.rule.ctorParams))) :
               SilentM md (Option (Expr md))) ∧
              ∀ (r : Expr md),
                (match (match iotaMajorRuleFinal ctx h.rules major1 with
                  | some mr => SilentM.ok (some ⟨major1, mr⟩)
                  | none =>
                    match majorToCtorFinal fuel ctx d h.rules major1 with
                    | .error _ => .error ()
                    | .ok major =>
                      if exprEqFO major major1 then .ok none
                      else
                        match iotaMajorRuleFinal ctx h.rules major with
                        | some mr => .ok (some ⟨major, mr⟩)
                        | none => .ok none : SilentM md (Option (IotaMajorHit md))) with
                 | .error _ => .error ()
                 | .ok hitOpt =>
                   match hitOpt with
                   | none => .ok none
                   | some hit =>
                     if recRuleFireIsInertFO hit.mr.rule.fire then .error ()
                     else
                       let comps := recFireComparandsFO hit.mr.rule h.cv.levelParams h.us
                         hit.mr.cvj.levelParams h.args h.ruleParams
                       match liftOptSilent (md := md) (Level.isEquivListPure fuel hit.mr.usj comps.1) with
                       | .error _ => .error ()
                       | .ok oklev =>
                         match oklev with
                         | false => .ok none
                         | true =>
                           let paramOk : SilentM md Bool :=
                             if hit.mr.rule.compareParams then
                               defEqListFinal fuel ctx d
                                 (hit.mr.margs.take hit.mr.rule.ctorParams) comps.2
                             else .ok true
                           match paramOk with
                           | .error _ => .error ()
                           | .ok okp =>
                             match okp with
                             | false => .ok none
                             | true =>
                               let recArity := h.majorIdx + 1
                               let ok1Step : SilentM md Bool :=
                                 if slotsNeverFO h.cv.type recArity then .ok true
                                 else
                                   let recTyInst := exprInstLevelParamsFO h.cv.levelParams h.us h.cv.type
                                   if slotsNeverFO recTyInst recArity then .ok true
                                   else
                                     iotaCertsSpineFinal fuel ctx d true recTyInst []
                                       (h.args.take h.majorIdx ++ [hit.major])
                               match ok1Step with
                               | .error _ => .error ()
                               | .ok ok1 =>
                                 match ok1 with
                                 | false => .ok none
                                 | true =>
                                   let ctorArity := hit.mr.rule.ctorParams + hit.mr.rule.nfields
                                   let needIdx := !Nat.beq h.majorIdx h.ruleParams
                                   let ok2AndIdx : SilentM md Bool :=
                                     if slotsNeverFO hit.mr.cvj.type ctorArity && !needIdx then .ok true
                                     else
                                       let ctorTyInst :=
                                         exprInstLevelParamsFO hit.mr.cvj.levelParams hit.mr.usj hit.mr.cvj.type
                                       let ok2Step : SilentM md Bool :=
                                         if slotsNeverFO hit.mr.cvj.type ctorArity ||
                                             slotsNeverFO ctorTyInst ctorArity then .ok true
                                         else
                                           iotaCertsSpineFinal fuel ctx d true ctorTyInst [] hit.mr.margs
                                       match ok2Step with
                                       | .error _ => .error ()
                                       | .ok ok2 =>
                                         match ok2 with
                                         | false => .ok false
                                         | true =>
                                           if !needIdx then .ok true
                                           else
                                             match piResidualFO ctorTyInst hit.mr.margs with
                                             | some residual =>
                                               defEqListFinal fuel ctx d
                                                 (residual.getAppArgsFast.drop hit.mr.rule.ctorParams)
                                                 ((h.args.take h.majorIdx).drop h.ruleParams)
                                             | none => .ok false
                                   match ok2AndIdx with
                                   | .error _ => .error ()
                                   | .ok ok2i =>
                                     match ok2i with
                                     | false => .ok none
                                     | true =>
                                       .ok (some (iotaApplyRhsFO
                                         (exprInstLevelParamsFO h.cv.levelParams h.us hit.mr.rule.rhs)
                                         (h.args.take h.ruleParams ++ hit.mr.margs.drop hit.mr.rule.ctorParams))) :
                 SilentM md (Option (Expr md))) = .ok (some r) →
                r.constsResolve env = true := by
            intro major1 hm1Res
            rw [iotaMajorRuleFinal_eq hfa h.rules hm1Res]
            cases himr1 : iotaMajorRuleIdx (mkTrieOfEnv env) 0 h.rules major1 with
            | some mr => try dsimp only; exact hFire ⟨major1, mr⟩ hm1Res himr1
            | none =>
              try dsimp only
              obtain ⟨hmtcEq, hmtcRes⟩ := ih.majorToCtor d h.rules major1 (hrc.of_find hrecFind) hm1Res
              rw [hmtcEq]
              cases hmtc : majorToCtorFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d h.rules major1 with
              | error _ => exact ⟨rfl, fun _ h' => nomatch h'⟩
              | ok major =>
                try dsimp only
                by_cases heq : exprEqFO major major1 = true
                · (rw [if_pos heq] <;> try rw [if_pos heq])
                  exact ⟨rfl, fun _ h' => nomatch (SilentM.ok.inj h')⟩
                · (rw [if_neg heq] <;> try rw [if_neg heq])
                  have hmRes := hmtcRes major (hmtcEq.trans hmtc)
                  rw [iotaMajorRuleFinal_eq hfa h.rules hmRes]
                  cases himr2 : iotaMajorRuleIdx (mkTrieOfEnv env) 0 h.rules major with
                  | none => exact ⟨rfl, fun _ h' => nomatch (SilentM.ok.inj h')⟩
                  | some mr => try dsimp only; exact hFire ⟨major, mr⟩ hmRes himr2
          cases hcl : classifyLitFO major0 with
          | keep => try dsimp only; exact hTryM1 major0 hm0Res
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
            exact hTryM1 _ hm1Res
          | strExpand s =>
            try dsimp only
            unfold strLitWhnfStepFinal strLitWhnfStepIdx
            rw [hstrE]
            by_cases hs : strLitSupportedIdx (mkTrieOfEnv env) 0 = true
            · (rw [if_pos hs] <;> try rw [if_pos hs])
              try dsimp only
              have hsc : (strLitToConstructorFO (md := md) s).constsResolve env = true := by
                rw [strLitToConstructorFO_eq]
                exact constsResolve_strLitToConstructor ((strLitSupportedIdx_eq hag).symm.trans hs) s
              rw [unfoldDefinitionFinal_eq hfa hsc, unfoldDefinitionIdx_eq hag]
              cases hu : unfoldDefinition env (strLitToConstructorFO s) with
              | none =>
                try dsimp only
                exact hTryM1 (strLitToConstructorFO s) hsc
              | some eStr' =>
                try dsimp only
                have hsc' : eStr'.constsResolve env = true := constsResolve_unfoldDefinition hwf hsc hu
                obtain ⟨hwsEq, hwsRes⟩ := ih.whnf d eStr' hsc'
                rw [hwsEq]
                cases hws : whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d eStr' with
                | error _ => exact ⟨rfl, fun _ h' => nomatch h'⟩
                | ok major1 => try dsimp only; exact hTryM1 major1 (hwsRes major1 (hwsEq.trans hws))
            · (rw [if_neg hs] <;> try rw [if_neg hs])
              try dsimp only
              have hmLit : (Expr.lit (.strVal s) : Expr md).constsResolve env = true := by
                cases major0 with
                | lit l => cases l with | strVal st => obtain rfl := LitAction.strExpand.inj hcl; exact hm0Res | natVal _ => exact nomatch hcl
                | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | proj _ _ _ => exact nomatch hcl
              exact hTryM1 (.lit (.strVal s)) hmLit

private theorem step_sim_majorToCtor {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env) {fuel : Nat}
    (ih : CoreFinalSim env ctx fuel) :
    ∀ d rules major,
      (∀ rl ∈ rules, (env.find? rl.ctor).isSome = true) →
      major.constsResolve env = true →
      majorToCtorFinal (fuel + 1) ctx d rules major =
        majorToCtorFastP ctx.effectivePrim (fuel + 1) (mkTrieOfEnv env) 0 d rules major ∧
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
    cases hi : inferIOFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d major with
    | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
    | ok tm =>
      try dsimp only
      obtain ⟨hwEq, hwRes⟩ := ih.whnf d tm (hiRes tm (hiEq.trans hi))
      rw [hwEq]
      cases hw : whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d tm with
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
              cases iotaCertsSpineFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d false _ [] _ with
              | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
              | ok okic =>
                try dsimp only
                cases okic with
                | false => exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hm⟩
                | true =>
                  try dsimp only
                  obtain ⟨hifEq, hifRes⟩ := ih.inferIO d _ hfabRes
                  rw [hifEq]
                  cases hif : inferIOFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d _ with
                  | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                  | ok tf =>
                    try dsimp only
                    rw [ih.defeq d true tmaj tf htmajRes (hifRes tf (hifEq.trans hif))]
                    cases defeqFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true tmaj tf with
                    | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                    | ok okde =>
                      try dsimp only
                      cases okde with
                      | false => exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hm⟩
                      | true =>
                        try dsimp only
                        rw [ih.proofIrrel d _ major hfabRes hm]
                        cases proofIrrelFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d _ major with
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
    cases hi : inferIOFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d major with
    | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
    | ok tm =>
      try dsimp only
      obtain ⟨hwEq, hwRes⟩ := ih.whnf d tm (hiRes tm (hiEq.trans hi))
      rw [hwEq]
      cases hw : whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d tm with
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
              cases iotaCertsSpineFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d false _ [] _ with
              | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
              | ok okic =>
                try dsimp only
                cases okic with
                | false => exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hm⟩
                | true =>
                  try dsimp only
                  rw [ih.structEtaCertWith d _ major tmaj hfabRes hm htmajRes]
                  cases structEtaCertWithFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d _ major tmaj with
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
                        cases proofIrrelFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d _ major with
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
    cases hi : inferIOFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d major with
    | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
    | ok tm =>
      try dsimp only
      obtain ⟨hwEq, hwRes⟩ := ih.whnf d tm (hiRes tm (hiEq.trans hi))
      rw [hwEq]
      cases hw : whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d tm with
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
              andRescueSlotsPure (mkTrieOfEnv env) 0 rl.ctor cnP hd.levels) = true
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
              cases iotaCertsSpineFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d false _ [] _ with
              | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
              | ok okic =>
                try dsimp only
                cases okic with
                | false => exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hm⟩
                | true =>
                  try dsimp only
                  obtain ⟨hifEq, hifRes⟩ := ih.inferIO d _ hfabRes
                  rw [hifEq]
                  cases hif : inferIOFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d _ with
                  | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                  | ok tf =>
                    try dsimp only
                    rw [ih.defeq d true tmaj tf htmajRes (hifRes tf (hifEq.trans hif))]
                    cases defeqFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true tmaj tf with
                    | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                    | ok okde =>
                      try dsimp only
                      cases okde with
                      | false => exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hm⟩
                      | true =>
                        try dsimp only
                        rw [ih.proofIrrel d _ major hfabRes hm]
                        cases proofIrrelFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d _ major with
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
        structEtaCertWithFastP ctx.effectivePrim (fuel + 1) (mkTrieOfEnv env) 0 d a b wtb := by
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
        cases iotaCertsSpineFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d false _ [] h.wArgs with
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
                else structEtaProjCertsFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d h.T h.us' h.wArgs b
                  h.cvT.levelParams (List.range h.caps.etaFields)) := by
              by_cases ht : towerSlotsAll env h.T h.caps.etaFields = true
              · (rw [if_pos ht] <;> try rw [if_pos ht])
              · (rw [if_neg ht] <;> try rw [if_neg ht])
                exact ih.structEtaProjCerts d h.T h.us' h.wArgs b h.cvT.levelParams
                  (List.range h.caps.etaFields) hTin hwArgs hb
            try dsimp only
            rw [hprojEq]
            cases (if towerSlotsAll env h.T h.caps.etaFields then .ok true
                else structEtaProjCertsFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d h.T h.us' h.wArgs b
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
                cases defEqListFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d _ _ with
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

private theorem classifyLazyDeltaFO_spec_sim (optA optB : Option (UnfoldInfo md)) :
    match classifyLazyDeltaFO optA optB with
    | .neither => True
    | .onlyLeft infoA => optA = some infoA
    | .onlyRight infoB => optB = some infoB
    | .unfoldLeft infoA => optA = some infoA
    | .unfoldRight infoB => optB = some infoB
    | .sameRegular infoA infoB => optA = some infoA ∧ optB = some infoB
    | .unfoldBoth infoA infoB => optA = some infoA ∧ optB = some infoB := by
  unfold classifyLazyDeltaFO
  cases optA with
  | none => cases optB <;> trivial
  | some a =>
    cases optB with
    | none => rfl
    | some b =>
      dsimp only
      by_cases h1 : reducibilityHintLtFO b.hint a.hint = true
      · simp only [h1, ↓reduceIte]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : reducibilityHintLtFO a.hint b.hint = true
        · simp only [h2, ↓reduceIte]
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          by_cases h3 : reducibilityHintSameRegularFO a.hint b.hint = true <;> simp [h3]

private theorem unfoldInfoFinal_eq_sim {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) {e : Expr md} (he : e.constsResolve env = true) :
    unfoldInfoFinal ctx e = unfoldInfoIdx (mkTrieOfEnv env) 0 e := by
  have hag := mkTrieOfEnv_agree env
  unfold unfoldInfoFinal unfoldInfoIdx
  have hfn := constsResolve_getAppFn he
  cases hf : e.getAppFn with
  | const n us => dsimp only; rw [hf] at hfn; rw [hfa.find_of_isSome hfn, hag n]; close_at0
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _
  | letE _ _ _ _ | lit _ | proj _ _ _ => rfl

private theorem step_sim_reduceProjCore {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env) {fuel : Nat}
    (ih : CoreFinalSim env ctx fuel) :
    ∀ d sn i c,
      (env.find? sn).isSome = true → c.constsResolve env = true →
      reduceProjCoreFinal (fuel + 1) ctx d sn i c =
        reduceProjCoreFastP ctx.effectivePrim (fuel + 1) (mkTrieOfEnv env) 0 d sn i c ∧
      ∀ out, reduceProjCoreFinal (fuel + 1) ctx d sn i c = .ok (some out) →
        out.constsResolve env = true := by
  intro d sn i c hsn hc
  have hag := mkTrieOfEnv_agree env
  have hstrE : ctx.hasStr = strLitSupportedIdx (mkTrieOfEnv env) 0 :=
    hfa.hasStr.trans (strLitSupportedIdx_eq hag).symm
  unfold reduceProjCoreFinal reduceProjCoreFastP
  let projF (e₁ : Expr md) : SilentM md (Option (Expr md)) :=
    match finalFindProj? ctx.trie sn i with
    | none => .ok none
    | some entry =>
      let sp := collectAppSpineRev e₁
      match exprAsConst? sp.fn with
      | none => .ok none
      | some hd =>
        if keyEqFO hd.name entry.ctor && i < entry.numFields &&
            Nat.beq sp.argsRev.length (entry.numParams + entry.numFields) &&
            Nat.beq hd.levels.length entry.levelParams.length &&
            entry.fireOkPure hd.levels then
          match finalFind? ctx.trie hd.name with
          | none => .ok none
          | some ci =>
            match ciAsCtorInfo? ci with
            | none => .ok none
            | some cp =>
              let ctorArity := entry.numParams + entry.numFields
              let okicStep : SilentM md Bool :=
                if slotsNeverFO cp.cv.type ctorArity then .ok true
                else
                  let ctorTyInst :=
                    exprInstLevelParamsFO cp.cv.levelParams hd.levels cp.cv.type
                  if slotsNeverFO ctorTyInst ctorArity then .ok true
                  else
                    iotaCertsSpineFinal fuel ctx d true ctorTyInst []
                      (listRevFast sp.argsRev)
              match okicStep with
              | .error _ => .error ()
              | .ok okic =>
                match okic with
                | true => .ok (some (sp.argsRev.getD (entry.numFields - 1 - i) (.bvar 0)))
                | false => .ok none
        else .ok none
  let projS (e₁ : Expr md) : SilentM md (Option (Expr md)) :=
    match indexedFindProj? (mkTrieOfEnv env) 0 sn i with
    | none => .ok none
    | some entry =>
      let sp := collectAppSpineRev e₁
      match exprAsConst? sp.fn with
      | none => .ok none
      | some hd =>
        if keyEqFO hd.name entry.ctor && i < entry.numFields &&
            Nat.beq sp.argsRev.length (entry.numParams + entry.numFields) &&
            Nat.beq hd.levels.length entry.levelParams.length &&
            entry.fireOkPure hd.levels then
          match indexedFind? (mkTrieOfEnv env) 0 hd.name with
          | none => .ok none
          | some ci =>
            match ciAsCtorInfo? ci with
            | none => .ok none
            | some cp =>
              let ctorArity := entry.numParams + entry.numFields
              let okicStep : SilentM md Bool :=
                if slotsNeverFO cp.cv.type ctorArity then .ok true
                else
                  let ctorTyInst :=
                    exprInstLevelParamsFO cp.cv.levelParams hd.levels cp.cv.type
                  if slotsNeverFO ctorTyInst ctorArity then .ok true
                  else
                    iotaCertsSpineFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true ctorTyInst []
                      (listRevFast sp.argsRev)
              match okicStep with
              | .error _ => .error ()
              | .ok okic =>
                match okic with
                | true => .ok (some (sp.argsRev.getD (entry.numFields - 1 - i) (.bvar 0)))
                | false => .ok none
        else .ok none
  have hprojCont : ∀ (e₁ : Expr md), e₁.constsResolve env = true →
      projF e₁ = projS e₁ ∧
      ∀ out, projF e₁ = .ok (some out) → out.constsResolve env = true := by
    intro e₁ he₁
    dsimp only [projF, projS]
    rw [hfa.findProj hsn, EnvAgree.findProj?_eq hag]
    cases env.findProj? sn i with
    | none => exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩
    | some entry =>
      try dsimp only
      have hsp := collectAppSpineRev_eq e₁
      have hfnRes : (collectAppSpineRev e₁).fn.constsResolve env = true := by
        rw [hsp.1]; exact constsResolve_getAppFn he₁
      have hargsRevRes : ∀ x ∈ (collectAppSpineRev e₁).argsRev, x.constsResolve env = true := by
        rw [hsp.2]; intro x hx; exact constsResolve_getAppArgs he₁ x (List.mem_reverse.mp hx)
      have hargsFwdRes : ∀ x ∈ listRevFast (collectAppSpineRev e₁).argsRev, x.constsResolve env = true := by
        rw [listRevFast_eq, hsp.2, List.reverse_reverse]; exact constsResolve_getAppArgs he₁
      cases hfn : (collectAppSpineRev e₁).fn with
      | const cn cus =>
        try dsimp only
        rw [hfn] at hfnRes
        dsimp only [exprAsConst?]
        by_cases hcond : (keyEqFO cn entry.ctor && i < entry.numFields &&
            Nat.beq (collectAppSpineRev e₁).argsRev.length (entry.numParams + entry.numFields) &&
            Nat.beq cus.length entry.levelParams.length &&
            entry.fireOkPure cus) = true
        · (rw [if_pos hcond] <;> try rw [if_pos hcond])
          rw [hfa.find_of_isSome hfnRes, hag cn]
          cases hf : env.find? cn with
          | none => exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩
          | some cic =>
            try dsimp only
            cases cic with
            | ctorInfo cvC nP nF =>
              dsimp only [ciAsCtorInfo?]
              have hctRes : (exprInstLevelParamsFO cvC.levelParams cus cvC.type).constsResolve env = true := by
                rw [exprInstLevelParamsFO_eq]
                exact constsResolve_const_type hwf hf cus
              rw [ih.iotaCertsSpine d true _ [] _ hctRes rfl (fun _ hx => nomatch hx) hargsFwdRes]
              cases (if slotsNeverFO cvC.type (entry.numParams + entry.numFields) then SilentM.ok true
                  else if slotsNeverFO (exprInstLevelParamsFO cvC.levelParams cus cvC.type)
                      (entry.numParams + entry.numFields) then .ok true
                  else iotaCertsSpineFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true
                    (exprInstLevelParamsFO cvC.levelParams cus cvC.type) []
                    (listRevFast (collectAppSpineRev e₁).argsRev)) with
              | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
              | ok okic =>
                try dsimp only
                cases okic with
                | true =>
                  exact ⟨rfl, fun out h => by
                    obtain rfl := Option.some.inj (SilentM.ok.inj h)
                    exact getD_constsResolve (entry.numFields - 1 - i) hargsRevRes⟩
                | false => exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩
            | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | recInfo _ _ _ _
            | projInfo _ =>
              dsimp only [ciAsCtorInfo?]
              exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩
        · (rw [if_neg hcond] <;> try rw [if_neg hcond])
          exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩
      | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
      | lit _ | proj _ _ _ =>
        dsimp only [exprAsConst?]
        exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩
  cases hsl : exprAsStrLit? c with
  | none => exact hprojCont c hc
  | some s =>
    try dsimp only
    unfold strLitWhnfStepFinal strLitWhnfStepIdx
    rw [hstrE]
    by_cases hs : strLitSupportedIdx (mkTrieOfEnv env) 0 = true
    · (rw [if_pos hs] <;> try rw [if_pos hs])
      try dsimp only
      have hsc : (strLitToConstructorFO (md := md) s).constsResolve env = true := by
        rw [strLitToConstructorFO_eq]
        exact constsResolve_strLitToConstructor ((strLitSupportedIdx_eq hag).symm.trans hs) s
      rw [unfoldDefinitionFinal_eq hfa hsc, unfoldDefinitionIdx_eq hag]
      cases hu : unfoldDefinition env (strLitToConstructorFO s) with
      | none => try dsimp only; exact hprojCont (strLitToConstructorFO s) hsc
      | some eStr' =>
        try dsimp only
        have hsc' : eStr'.constsResolve env = true := constsResolve_unfoldDefinition hwf hsc hu
        obtain ⟨hw1Eq, hw1Res⟩ := ih.whnf d eStr' hsc'
        rw [hw1Eq]
        cases hw1 : whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d eStr' with
        | error _ => (try dsimp only); exact ⟨rfl, fun _ h => nomatch h⟩
        | ok e₁ => (try dsimp only); exact hprojCont e₁ (hw1Res e₁ (hw1Eq.trans hw1))
    · (rw [if_neg hs] <;> try rw [if_neg hs])
      try dsimp only
      have hsRes : (Expr.lit (.strVal s) : Expr md).constsResolve env = true := by
        cases c with
        | lit l => cases l with | strVal st => obtain rfl := Option.some.inj hsl; exact hc | natVal _ => exact nomatch hsl
        | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | proj _ _ _ => exact nomatch hsl
      exact hprojCont (.lit (.strVal s)) hsRes

private theorem step_sim_tryUnfoldProjApp {env : Env md} {ctx : FinalEnv md} {fuel : Nat}
    (ih : CoreFinalSim env ctx fuel) :
    ∀ d e, e.constsResolve env = true →
      tryUnfoldProjAppFinal (fuel + 1) ctx d e =
        tryUnfoldProjAppFastP ctx.effectivePrim (fuel + 1) (mkTrieOfEnv env) 0 d e ∧
      ∀ out, tryUnfoldProjAppFinal (fuel + 1) ctx d e = .ok (some out) →
        out.constsResolve env = true := by
  intro d e he
  unfold tryUnfoldProjAppFinal tryUnfoldProjAppFastP
  by_cases hp : headIsProjFO e = true
  · (rw [if_pos hp] <;> try rw [if_pos hp])
    obtain ⟨hwEq, hwRes⟩ := ih.whnfCore d false e he
    rw [hwEq]
    cases hw : whnfCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d false e with
    | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
    | ok e' =>
      try dsimp only
      by_cases heq : exprEqFO e' e = true
      · (rw [if_pos heq] <;> try rw [if_pos heq])
        exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩
      · (rw [if_neg heq] <;> try rw [if_neg heq])
        exact ⟨rfl, fun out h => by
          obtain rfl := Option.some.inj (SilentM.ok.inj h)
          exact hwRes e' (hwEq.trans hw)⟩
  · (rw [if_neg hp] <;> try rw [if_neg hp])
    exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩

private theorem step_sim_lazyDeltaProj {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env) {fuel : Nat}
    (ih : CoreFinalSim env ctx fuel) :
    ∀ d sn i a b,
      (env.find? sn).isSome = true → a.constsResolve env = true → b.constsResolve env = true →
      lazyDeltaProjFinal (fuel + 1) ctx d sn i a b =
        lazyDeltaProjFastP ctx.effectivePrim (fuel + 1) (mkTrieOfEnv env) 0 d sn i a b := by
  intro d sn i a b hsn ha hb
  have hag := mkTrieOfEnv_agree env
  unfold lazyDeltaProjFinal lazyDeltaProjFastP
  by_cases heq : exprEqFO a b = true
  · (rw [if_pos heq] <;> try rw [if_pos heq])
  · (rw [if_neg heq] <;> try rw [if_neg heq])
    try dsimp only
    by_cases hreb : Nat.blt (clampDepthPairFO d a b) d = true
    · simp only [hreb, ↓reduceIte]
      exact ih.lazyDeltaProj (clampDepthPairFO d a b) sn i a b hsn ha hb
    · simp only [hreb, Bool.false_eq_true, ↓reduceIte]
      rw [unfoldInfoFinal_eq_sim hfa ha, unfoldInfoFinal_eq_sim hfa hb]
      have hspec := classifyLazyDeltaFO_spec_sim (unfoldInfoIdx (mkTrieOfEnv env) 0 a)
        (unfoldInfoIdx (mkTrieOfEnv env) 0 b)
      cases hcld : classifyLazyDeltaFO (unfoldInfoIdx (mkTrieOfEnv env) 0 a)
          (unfoldInfoIdx (mkTrieOfEnv env) 0 b) with
      | onlyLeft infoA =>
        rw [hcld] at hspec; dsimp only at hspec
        have ha₂ := constsResolve_unfoldDefinition hwf ha (unfoldInfoIdx_unfold_eq hag hspec)
        have hps : (if headIsProjFO b then tryUnfoldProjAppFinal fuel ctx d b else .ok none) =
            (if headIsProjFO b then tryUnfoldProjAppFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d b else .ok none) ∧
            ∀ b₂, (if headIsProjFO b then tryUnfoldProjAppFinal fuel ctx d b else .ok none) = .ok (some b₂) →
              b₂.constsResolve env = true := by
          by_cases hp : headIsProjFO b = true
          · (rw [if_pos hp] <;> try rw [if_pos hp]); exact ih.tryUnfoldProjApp d b hb
          · (rw [if_neg hp] <;> try rw [if_neg hp]); exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩
        try dsimp only
        rw [hps.1]
        cases hopt : (if headIsProjFO b then tryUnfoldProjAppFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d b else .ok none) with
        | error _ => rfl
        | ok optB =>
          try dsimp only
          cases optB with
          | some b₂ => exact ih.lazyDeltaProj d sn i a b₂ hsn ha (hps.2 b₂ (hps.1.trans hopt))
          | none =>
            obtain ⟨hwEq, hwRes⟩ := ih.whnfCore d true (applyUnfoldInfo infoA a) ha₂
            rw [hwEq]
            cases hw : whnfCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true (applyUnfoldInfo infoA a) with
            | error _ => rfl
            | ok a₃ => exact ih.lazyDeltaProj d sn i a₃ b hsn (hwRes a₃ (hwEq.trans hw)) hb
      | onlyRight infoB =>
        rw [hcld] at hspec; dsimp only at hspec
        have hb₂ := constsResolve_unfoldDefinition hwf hb (unfoldInfoIdx_unfold_eq hag hspec)
        have hps : (if headIsProjFO a then tryUnfoldProjAppFinal fuel ctx d a else .ok none) =
            (if headIsProjFO a then tryUnfoldProjAppFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d a else .ok none) ∧
            ∀ a₂, (if headIsProjFO a then tryUnfoldProjAppFinal fuel ctx d a else .ok none) = .ok (some a₂) →
              a₂.constsResolve env = true := by
          by_cases hp : headIsProjFO a = true
          · (rw [if_pos hp] <;> try rw [if_pos hp]); exact ih.tryUnfoldProjApp d a ha
          · (rw [if_neg hp] <;> try rw [if_neg hp]); exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩
        try dsimp only
        rw [hps.1]
        cases hopt : (if headIsProjFO a then tryUnfoldProjAppFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d a else .ok none) with
        | error _ => rfl
        | ok optA =>
          try dsimp only
          cases optA with
          | some a₂ => exact ih.lazyDeltaProj d sn i a₂ b hsn (hps.2 a₂ (hps.1.trans hopt)) hb
          | none =>
            obtain ⟨hwEq, hwRes⟩ := ih.whnfCore d true (applyUnfoldInfo infoB b) hb₂
            rw [hwEq]
            cases hw : whnfCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true (applyUnfoldInfo infoB b) with
            | error _ => rfl
            | ok b₃ => exact ih.lazyDeltaProj d sn i a b₃ hsn ha (hwRes b₃ (hwEq.trans hw))
      | unfoldLeft infoA =>
        rw [hcld] at hspec; dsimp only at hspec ⊢
        have ha₂ := constsResolve_unfoldDefinition hwf ha (unfoldInfoIdx_unfold_eq hag hspec)
        obtain ⟨hwEq, hwRes⟩ := ih.whnfCore d true (applyUnfoldInfo infoA a) ha₂
        rw [hwEq]
        cases hw : whnfCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true (applyUnfoldInfo infoA a) with
        | error _ => rfl
        | ok a₃ => exact ih.lazyDeltaProj d sn i a₃ b hsn (hwRes a₃ (hwEq.trans hw)) hb
      | unfoldRight infoB =>
        rw [hcld] at hspec; dsimp only at hspec ⊢
        have hb₂ := constsResolve_unfoldDefinition hwf hb (unfoldInfoIdx_unfold_eq hag hspec)
        obtain ⟨hwEq, hwRes⟩ := ih.whnfCore d true (applyUnfoldInfo infoB b) hb₂
        rw [hwEq]
        cases hw : whnfCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true (applyUnfoldInfo infoB b) with
        | error _ => rfl
        | ok b₃ => exact ih.lazyDeltaProj d sn i a b₃ hsn ha (hwRes b₃ (hwEq.trans hw))
      | sameRegular infoA infoB =>
        rw [hcld] at hspec; dsimp only at hspec ⊢
        have ha₂ := constsResolve_unfoldDefinition hwf ha (unfoldInfoIdx_unfold_eq hag hspec.1)
        have hb₂ := constsResolve_unfoldDefinition hwf hb (unfoldInfoIdx_unfold_eq hag hspec.2)
        have hBoth :
            (match whnfCoreFinal fuel ctx d true (applyUnfoldInfo infoA a) with
             | .error _ => SilentM.error ()
             | .ok a₃ =>
               match whnfCoreFinal fuel ctx d true (applyUnfoldInfo infoB b) with
               | .error _ => SilentM.error ()
               | .ok b₃ => lazyDeltaProjFinal fuel ctx d sn i a₃ b₃) =
            (match whnfCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true (applyUnfoldInfo infoA a) with
             | .error _ => SilentM.error ()
             | .ok a₃ =>
               match whnfCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true (applyUnfoldInfo infoB b) with
               | .error _ => SilentM.error ()
               | .ok b₃ => lazyDeltaProjFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d sn i a₃ b₃) := by
          obtain ⟨hwAEq, hwARes⟩ := ih.whnfCore d true (applyUnfoldInfo infoA a) ha₂
          rw [hwAEq]
          cases hwA : whnfCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true (applyUnfoldInfo infoA a) with
          | error _ => rfl
          | ok a₃ =>
            obtain ⟨hwBEq, hwBRes⟩ := ih.whnfCore d true (applyUnfoldInfo infoB b) hb₂
            rw [hwBEq]
            cases hwB : whnfCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true (applyUnfoldInfo infoB b) with
            | error _ => rfl
            | ok b₃ =>
              exact ih.lazyDeltaProj d sn i a₃ b₃ hsn (hwARes a₃ (hwAEq.trans hwA)) (hwBRes b₃ (hwBEq.trans hwB))
        have hsh := sameHeadMatchFO_res ha hb
        cases hsm : sameHeadMatchFO a b with
        | none => try dsimp only; exact hBoth
        | fvarEq _ _ => try dsimp only; exact hBoth
        | constEq us us' as bs =>
          try dsimp only
          rw [hsm] at hsh
          cases Level.isEquivListPure fuel us us' with
          | none => try dsimp only; exact hBoth
          | some blv =>
            try dsimp only
            cases blv with
            | false => try dsimp only; exact hBoth
            | true =>
              try dsimp only
              rw [ih.defEqList d as bs hsh.1 hsh.2]
              cases defEqListFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d as bs with
              | error _ => rfl
              | ok bsh =>
                try dsimp only
                cases bsh with
                | true => rfl
                | false => exact hBoth
      | unfoldBoth infoA infoB =>
        rw [hcld] at hspec; dsimp only at hspec ⊢
        have ha₂ := constsResolve_unfoldDefinition hwf ha (unfoldInfoIdx_unfold_eq hag hspec.1)
        have hb₂ := constsResolve_unfoldDefinition hwf hb (unfoldInfoIdx_unfold_eq hag hspec.2)
        obtain ⟨hwAEq, hwARes⟩ := ih.whnfCore d true (applyUnfoldInfo infoA a) ha₂
        rw [hwAEq]
        cases hwA : whnfCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true (applyUnfoldInfo infoA a) with
        | error _ => rfl
        | ok a₃ =>
          obtain ⟨hwBEq, hwBRes⟩ := ih.whnfCore d true (applyUnfoldInfo infoB b) hb₂
          rw [hwBEq]
          cases hwB : whnfCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true (applyUnfoldInfo infoB b) with
          | error _ => rfl
          | ok b₃ =>
            exact ih.lazyDeltaProj d sn i a₃ b₃ hsn (hwARes a₃ (hwAEq.trans hwA)) (hwBRes b₃ (hwBEq.trans hwB))
      | neither =>
        try dsimp only
        obtain ⟨hrxEq, hrxRes⟩ := ih.reduceProjCore d sn i a hsn ha
        rw [hrxEq]
        cases hrx : reduceProjCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d sn i a with
        | error _ => rfl
        | ok optX =>
          try dsimp only
          cases optX with
          | none => exact ih.defeq d true a b ha hb
          | some x =>
            have hxR := hrxRes x (hrxEq.trans hrx)
            obtain ⟨hryEq, hryRes⟩ := ih.reduceProjCore d sn i b hsn hb
            rw [hryEq]
            cases hry : reduceProjCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d sn i b with
            | error _ => rfl
            | ok optY =>
              try dsimp only
              cases optY with
              | none => exact ih.defeq d true a b ha hb
              | some y => exact ih.defeq d true x y hxR (hryRes y (hryEq.trans hry))

private theorem coreFinal_sim {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env) :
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
      iotaRec := fun _ _ _ _ => ⟨by simp only [iotaRecFinal, iotaRecFastP], fun _ h => by (try simp only [iotaRecFinal] at h); exact nomatch h⟩
      majorToCtor := fun _ _ _ _ _ => ⟨by simp only [majorToCtorFinal, majorToCtorFastP], fun _ h => by (try simp only [majorToCtorFinal] at h); exact nomatch h⟩
      structEtaCertWith := fun _ _ _ _ _ _ _ => by simp only [structEtaCertWithFinal, structEtaCertWithFastP]
      reduceProjCore := fun _ _ _ _ _ _ => ⟨by simp only [reduceProjCoreFinal, reduceProjCoreFastP], fun _ h => by (try simp only [reduceProjCoreFinal] at h); exact nomatch h⟩
      tryUnfoldProjApp := fun _ _ _ => ⟨by simp only [tryUnfoldProjAppFinal, tryUnfoldProjAppFastP], fun _ h => by (try simp only [tryUnfoldProjAppFinal] at h); exact nomatch h⟩
      lazyDeltaProj := fun _ _ _ _ _ _ _ _ => by simp only [lazyDeltaProjFinal, lazyDeltaProjFastP]
      defeqCore := fun _ _ _ _ _ _ => by simp only [defeqCoreFinal, defeqCoreFastP]
      whnfCore := fun _ _ _ _ => ⟨by simp only [whnfCoreFinal, whnfCoreFastP], fun _ h => by (try simp only [whnfCoreFinal] at h); exact nomatch h⟩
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
      whnfBetaSpine := fun _ _ _ _ _ _ _ _ _ => ⟨by simp only [whnfBetaSpineFinal, whnfBetaSpineFastP], fun _ h => by (try simp only [whnfBetaSpineFinal] at h); exact nomatch h⟩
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
      reduceProjCore := step_sim_reduceProjCore hfa hwf ih
      tryUnfoldProjApp := step_sim_tryUnfoldProjApp ih
      lazyDeltaProj := step_sim_lazyDeltaProj hfa hwf ih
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
            rw [proofFastPairFinal_eq hfa hwf ha' hb']
            by_cases hfp : (r && !exprQuickPairFO a' b' &&
                proofFastIsYesFO (proofFastPairIdx (mkTrieOfEnv env) 0 a' b')) = true
            · (rw [if_pos hfp] <;> try rw [if_pos hfp])
            (rw [if_neg hfp] <;> try rw [if_neg hfp])
            have hpi : (if r && !exprQuickPairFO a' b' then propIrrelFinal fuel ctx d a' b'
                else .ok false) =
                (if r && !exprQuickPairFO a' b' then propIrrelFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d a' b'
                else .ok false) := by
              by_cases hp : (r && !exprQuickPairFO a' b') = true
              · (rw [if_pos hp] <;> try rw [if_pos hp]); exact ih.propIrrel d a' b' ha' hb'
              · (rw [if_neg hp] <;> try rw [if_neg hp])
            try dsimp only
            rw [hpi]
            cases (if r && !exprQuickPairFO a' b' then propIrrelFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d a' b'
                else .ok false) with
            | error _ => rfl
            | ok bpr =>
              try dsimp only
              cases bpr with
              | true => rfl
              | false =>
                try dsimp only
                have hredL : (if isNativeRedCandidate a' && Nat.beq (fvarBoundFO a') 0 then
                      reduceNatFinal fuel ctx 0 a'
                    else .ok none) =
                    (if isNativeRedCandidate a' && Nat.beq (fvarBoundFO a') 0 then
                      reduceNatFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 0 a'
                    else .ok none) ∧
                    ∀ a₂, (if isNativeRedCandidate a' && Nat.beq (fvarBoundFO a') 0 then
                        reduceNatFinal fuel ctx 0 a'
                      else .ok none) = .ok (some a₂) → a₂.constsResolve env = true := by
                  by_cases hc : (isNativeRedCandidate a' && Nat.beq (fvarBoundFO a') 0) = true
                  · (rw [if_pos hc] <;> try rw [if_pos hc]); exact ih.reduceNat 0 a' ha'
                  · (rw [if_neg hc] <;> try rw [if_neg hc]); exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩
                try dsimp only
                rw [hredL.1]
                cases hrl : (if isNativeRedCandidate a' && Nat.beq (fvarBoundFO a') 0 then
                    reduceNatFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 0 a'
                  else .ok none) with
                | error _ => rfl
                | ok resL =>
                  try dsimp only
                  cases resL with
                  | some a₂ =>
                    try dsimp only
                    have ha₂ := hredL.2 a₂ (hredL.1.trans hrl)
                    by_cases hlit : exprIsLitFO a₂ = true
                    · (rw [if_pos hlit] <;> try rw [if_pos hlit])
                      exact ih.defeqCore d true a₂ b' ha₂ hb'
                    · (rw [if_neg hlit] <;> try rw [if_neg hlit])
                      obtain ⟨hwEq, hwRes⟩ := ih.whnfCore d true a₂ ha₂
                      rw [hwEq]
                      cases hw : whnfCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true a₂ with
                      | error _ => rfl
                      | ok a₂' => exact ih.defeqCore d true a₂' b' (hwRes a₂' (hwEq.trans hw)) hb'
                  | none =>
                    try dsimp only
                    have hredR : (if isNativeRedCandidate b' && Nat.beq (fvarBoundFO b') 0 then
                          reduceNatFinal fuel ctx 0 b'
                        else .ok none) =
                        (if isNativeRedCandidate b' && Nat.beq (fvarBoundFO b') 0 then
                          reduceNatFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 0 b'
                        else .ok none) ∧
                        ∀ b₂, (if isNativeRedCandidate b' && Nat.beq (fvarBoundFO b') 0 then
                            reduceNatFinal fuel ctx 0 b'
                          else .ok none) = .ok (some b₂) → b₂.constsResolve env = true := by
                      by_cases hc : (isNativeRedCandidate b' && Nat.beq (fvarBoundFO b') 0) = true
                      · (rw [if_pos hc] <;> try rw [if_pos hc]); exact ih.reduceNat 0 b' hb'
                      · (rw [if_neg hc] <;> try rw [if_neg hc]); exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩
                    try dsimp only
                    rw [hredR.1]
                    cases hrr : (if isNativeRedCandidate b' && Nat.beq (fvarBoundFO b') 0 then
                        reduceNatFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 0 b'
                      else .ok none) with
                    | error _ => rfl
                    | ok resR =>
                      try dsimp only
                      cases resR with
                      | some b₂ =>
                        try dsimp only
                        have hb₂ := hredR.2 b₂ (hredR.1.trans hrr)
                        by_cases hlit : exprIsLitFO b₂ = true
                        · (rw [if_pos hlit] <;> try rw [if_pos hlit])
                          exact ih.defeqCore d true a' b₂ ha' hb₂
                        · (rw [if_neg hlit] <;> try rw [if_neg hlit])
                          obtain ⟨hwEq, hwRes⟩ := ih.whnfCore d true b₂ hb₂
                          rw [hwEq]
                          cases hw : whnfCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true b₂ with
                          | error _ => rfl
                          | ok b₂' => exact ih.defeqCore d true a' b₂' ha' (hwRes b₂' (hwEq.trans hw))
                      | none =>
                        try dsimp only
                        have hmpRes := matchNatOffsetPairFO_res ha' hb'
                        have hAfterOff :
                            (match classifyLazyDeltaFO (unfoldInfoFinal ctx a')
                                (unfoldInfoFinal ctx b') with
                             | .unfoldLeft infoA =>
                               match whnfCoreFinal fuel ctx d true (applyUnfoldInfo infoA a') with
                               | .error _ => SilentM.error ()
                               | .ok a₂' => defeqCoreFinal fuel ctx d false a₂' b'
                             | .unfoldRight infoB =>
                               match whnfCoreFinal fuel ctx d true (applyUnfoldInfo infoB b') with
                               | .error _ => SilentM.error ()
                               | .ok b₂' => defeqCoreFinal fuel ctx d false a' b₂'
                             | .sameRegular infoA infoB =>
                               let sameHeadStep : SilentM md Bool :=
                                 match sameHeadMatchFO a' b' with
                                 | .constEq us us' as bs =>
                                   match Level.isEquivListPure fuel us us' with
                                   | some blv =>
                                     match blv with
                                     | true => defEqListFinal fuel ctx d as bs
                                     | false => SilentM.ok false
                                   | none => SilentM.ok false
                                 | .fvarEq _ _ => SilentM.ok false
                                 | .none => SilentM.ok false
                               match sameHeadStep with
                               | .error _ => SilentM.error ()
                               | .ok bsh =>
                                 match bsh with
                                 | true => SilentM.ok true
                                 | false =>
                                   defeqFinal fuel ctx d false
                                     (applyUnfoldInfo infoA a') (applyUnfoldInfo infoB b')
                             | .unfoldBoth infoA infoB =>
                               defeqFinal fuel ctx d false
                                 (applyUnfoldInfo infoA a') (applyUnfoldInfo infoB b')
                             | .onlyLeft infoA =>
                               let projStep : SilentM md (Option (Expr md)) :=
                                 if headIsProjFO b' then tryUnfoldProjAppFinal fuel ctx d b'
                                 else SilentM.ok none
                               match projStep with
                               | .error _ => SilentM.error ()
                               | .ok optB =>
                                 match optB with
                                 | some b₂ => defeqCoreFinal fuel ctx d false a' b₂
                                 | none =>
                                   match whnfCoreFinal fuel ctx d true (applyUnfoldInfo infoA a') with
                                   | .error _ => SilentM.error ()
                                   | .ok a₂' => defeqCoreFinal fuel ctx d false a₂' b'
                             | .onlyRight infoB =>
                               let projStep : SilentM md (Option (Expr md)) :=
                                 if headIsProjFO a' then tryUnfoldProjAppFinal fuel ctx d a'
                                 else SilentM.ok none
                               match projStep with
                               | .error _ => SilentM.error ()
                               | .ok optA =>
                                 match optA with
                                 | some a₂ => defeqCoreFinal fuel ctx d false a₂ b'
                                 | none =>
                                   match whnfCoreFinal fuel ctx d true (applyUnfoldInfo infoB b') with
                                   | .error _ => SilentM.error ()
                                   | .ok b₂' => defeqCoreFinal fuel ctx d false a' b₂'
                             | .neither =>
                               let projPairStep : SilentM md Bool :=
                                 match exprAsProj? a' with
                                 | some pa =>
                                   match exprAsProj? b' with
                                   | some pb =>
                                     if keyEqFO pa.structName pb.structName && Nat.beq pa.idx pb.idx then
                                       lazyDeltaProjFinal fuel ctx d pa.structName pa.idx pa.sub pb.sub
                                     else SilentM.ok false
                                   | none => SilentM.ok false
                                 | none => SilentM.ok false
                               match projPairStep with
                               | .error _ => SilentM.error ()
                               | .ok bpp =>
                                 match bpp with
                                 | true => SilentM.ok true
                                 | false =>
                                   if !headIsProjFO a' && !headIsProjFO b' then
                                     defeqStuckFinal fuel ctx d a' b'
                                   else
                                     let fullA : SilentM md (Expr md) :=
                                       if headIsProjFO a' then whnfCoreFinal fuel ctx d false a'
                                       else SilentM.ok a'
                                     match fullA with
                                     | .error _ => SilentM.error ()
                                     | .ok a₂ =>
                                       let fullB : SilentM md (Expr md) :=
                                         if headIsProjFO b' then whnfCoreFinal fuel ctx d false b'
                                         else SilentM.ok b'
                                       match fullB with
                                       | .error _ => SilentM.error ()
                                       | .ok b₂ =>
                                         if exprEqFO a₂ a' && exprEqFO b₂ b' then
                                           defeqStuckFinal fuel ctx d a' b'
                                         else
                                           defeqFinal fuel ctx d true a₂ b₂) =
                            (match classifyLazyDeltaFO (unfoldInfoIdx (mkTrieOfEnv env) 0 a')
                                (unfoldInfoIdx (mkTrieOfEnv env) 0 b') with
                             | .unfoldLeft infoA =>
                               match whnfCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true (applyUnfoldInfo infoA a') with
                               | .error _ => SilentM.error ()
                               | .ok a₂' => defeqCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d false a₂' b'
                             | .unfoldRight infoB =>
                               match whnfCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true (applyUnfoldInfo infoB b') with
                               | .error _ => SilentM.error ()
                               | .ok b₂' => defeqCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d false a' b₂'
                             | .sameRegular infoA infoB =>
                               let sameHeadStep : SilentM md Bool :=
                                 match sameHeadMatchFO a' b' with
                                 | .constEq us us' as bs =>
                                   match Level.isEquivListPure fuel us us' with
                                   | some blv =>
                                     match blv with
                                     | true => defEqListFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d as bs
                                     | false => SilentM.ok false
                                   | none => SilentM.ok false
                                 | .fvarEq _ _ => SilentM.ok false
                                 | .none => SilentM.ok false
                               match sameHeadStep with
                               | .error _ => SilentM.error ()
                               | .ok bsh =>
                                 match bsh with
                                 | true => SilentM.ok true
                                 | false =>
                                   defeqFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d false
                                     (applyUnfoldInfo infoA a') (applyUnfoldInfo infoB b')
                             | .unfoldBoth infoA infoB =>
                               defeqFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d false
                                 (applyUnfoldInfo infoA a') (applyUnfoldInfo infoB b')
                             | .onlyLeft infoA =>
                               let projStep : SilentM md (Option (Expr md)) :=
                                 if headIsProjFO b' then
                                   tryUnfoldProjAppFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d b'
                                 else SilentM.ok none
                               match projStep with
                               | .error _ => SilentM.error ()
                               | .ok optB =>
                                 match optB with
                                 | some b₂ => defeqCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d false a' b₂
                                 | none =>
                                   match whnfCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true (applyUnfoldInfo infoA a') with
                                   | .error _ => SilentM.error ()
                                   | .ok a₂' => defeqCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d false a₂' b'
                             | .onlyRight infoB =>
                               let projStep : SilentM md (Option (Expr md)) :=
                                 if headIsProjFO a' then
                                   tryUnfoldProjAppFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d a'
                                 else SilentM.ok none
                               match projStep with
                               | .error _ => SilentM.error ()
                               | .ok optA =>
                                 match optA with
                                 | some a₂ => defeqCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d false a₂ b'
                                 | none =>
                                   match whnfCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true (applyUnfoldInfo infoB b') with
                                   | .error _ => SilentM.error ()
                                   | .ok b₂' => defeqCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d false a' b₂'
                             | .neither =>
                               let projPairStep : SilentM md Bool :=
                                 match exprAsProj? a' with
                                 | some pa =>
                                   match exprAsProj? b' with
                                   | some pb =>
                                     if keyEqFO pa.structName pb.structName && Nat.beq pa.idx pb.idx then
                                       lazyDeltaProjFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d
                                         pa.structName pa.idx pa.sub pb.sub
                                     else SilentM.ok false
                                   | none => SilentM.ok false
                                 | none => SilentM.ok false
                               match projPairStep with
                               | .error _ => SilentM.error ()
                               | .ok bpp =>
                                 match bpp with
                                 | true => SilentM.ok true
                                 | false =>
                                   if !headIsProjFO a' && !headIsProjFO b' then
                                     defeqStuckFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d a' b'
                                   else
                                     let fullA : SilentM md (Expr md) :=
                                       if headIsProjFO a' then
                                         whnfCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d false a'
                                       else SilentM.ok a'
                                     match fullA with
                                     | .error _ => SilentM.error ()
                                     | .ok a₂ =>
                                       let fullB : SilentM md (Expr md) :=
                                         if headIsProjFO b' then
                                           whnfCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d false b'
                                         else SilentM.ok b'
                                       match fullB with
                                       | .error _ => SilentM.error ()
                                       | .ok b₂ =>
                                         if exprEqFO a₂ a' && exprEqFO b₂ b' then
                                           defeqStuckFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d a' b'
                                         else
                                           defeqFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true a₂ b₂) := by
                          rw [unfoldInfoFinal_eq_sim hfa ha', unfoldInfoFinal_eq_sim hfa hb']
                          have hspec := classifyLazyDeltaFO_spec_sim (unfoldInfoIdx (mkTrieOfEnv env) 0 a')
                            (unfoldInfoIdx (mkTrieOfEnv env) 0 b')
                          cases hcld : classifyLazyDeltaFO (unfoldInfoIdx (mkTrieOfEnv env) 0 a')
                              (unfoldInfoIdx (mkTrieOfEnv env) 0 b') with
                          | unfoldLeft infoA =>
                            rw [hcld] at hspec; dsimp only at hspec ⊢
                            have ha₂ := constsResolve_unfoldDefinition hwf ha' (unfoldInfoIdx_unfold_eq hag hspec)
                            obtain ⟨hwEq, hwRes⟩ := ih.whnfCore d true (applyUnfoldInfo infoA a') ha₂
                            rw [hwEq]
                            cases hw : whnfCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true (applyUnfoldInfo infoA a') with
                            | error _ => rfl
                            | ok a₂' => exact ih.defeqCore d false a₂' b' (hwRes a₂' (hwEq.trans hw)) hb'
                          | unfoldRight infoB =>
                            rw [hcld] at hspec; dsimp only at hspec ⊢
                            have hb₂ := constsResolve_unfoldDefinition hwf hb' (unfoldInfoIdx_unfold_eq hag hspec)
                            obtain ⟨hwEq, hwRes⟩ := ih.whnfCore d true (applyUnfoldInfo infoB b') hb₂
                            rw [hwEq]
                            cases hw : whnfCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true (applyUnfoldInfo infoB b') with
                            | error _ => rfl
                            | ok b₂' => exact ih.defeqCore d false a' b₂' ha' (hwRes b₂' (hwEq.trans hw))
                          | sameRegular infoA infoB =>
                            rw [hcld] at hspec; dsimp only at hspec ⊢
                            have ha₂ := constsResolve_unfoldDefinition hwf ha' (unfoldInfoIdx_unfold_eq hag hspec.1)
                            have hb₂ := constsResolve_unfoldDefinition hwf hb' (unfoldInfoIdx_unfold_eq hag hspec.2)
                            have hsh := sameHeadMatchFO_res ha' hb'
                            have hboth := ih.defeq d false
                              (applyUnfoldInfo infoA a') (applyUnfoldInfo infoB b') ha₂ hb₂
                            cases hsm : sameHeadMatchFO a' b' with
                            | none => try dsimp only; exact hboth
                            | fvarEq _ _ => try dsimp only; exact hboth
                            | constEq us us' as bs =>
                              try dsimp only
                              rw [hsm] at hsh
                              cases Level.isEquivListPure fuel us us' with
                              | none => try dsimp only; exact hboth
                              | some blv =>
                                try dsimp only
                                cases blv with
                                | false => try dsimp only; exact hboth
                                | true =>
                                  try dsimp only
                                  rw [ih.defEqList d as bs hsh.1 hsh.2]
                                  cases defEqListFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d as bs with
                                  | error _ => rfl
                                  | ok bsh =>
                                    try dsimp only
                                    cases bsh with
                                    | true => rfl
                                    | false => exact hboth
                          | unfoldBoth infoA infoB =>
                            rw [hcld] at hspec; dsimp only at hspec
                            have ha₂ := constsResolve_unfoldDefinition hwf ha' (unfoldInfoIdx_unfold_eq hag hspec.1)
                            have hb₂ := constsResolve_unfoldDefinition hwf hb' (unfoldInfoIdx_unfold_eq hag hspec.2)
                            exact ih.defeq d false (applyUnfoldInfo infoA a') (applyUnfoldInfo infoB b') ha₂ hb₂
                          | onlyLeft infoA =>
                            rw [hcld] at hspec; dsimp only at hspec
                            have ha₂ := constsResolve_unfoldDefinition hwf ha' (unfoldInfoIdx_unfold_eq hag hspec)
                            have hps : (if headIsProjFO b' then tryUnfoldProjAppFinal fuel ctx d b' else .ok none) =
                                (if headIsProjFO b' then tryUnfoldProjAppFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d b' else .ok none) ∧
                                ∀ b₂, (if headIsProjFO b' then tryUnfoldProjAppFinal fuel ctx d b' else .ok none) = .ok (some b₂) →
                                  b₂.constsResolve env = true := by
                              by_cases hp : headIsProjFO b' = true
                              · (rw [if_pos hp] <;> try rw [if_pos hp]); exact ih.tryUnfoldProjApp d b' hb'
                              · (rw [if_neg hp] <;> try rw [if_neg hp]); exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩
                            try dsimp only
                            rw [hps.1]
                            cases hopt : (if headIsProjFO b' then tryUnfoldProjAppFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d b' else .ok none) with
                            | error _ => rfl
                            | ok optB =>
                              try dsimp only
                              cases optB with
                              | some b₂ => exact ih.defeqCore d false a' b₂ ha' (hps.2 b₂ (hps.1.trans hopt))
                              | none =>
                                obtain ⟨hwEq, hwRes⟩ := ih.whnfCore d true (applyUnfoldInfo infoA a') ha₂
                                rw [hwEq]
                                cases hw : whnfCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true (applyUnfoldInfo infoA a') with
                                | error _ => rfl
                                | ok a₂' => exact ih.defeqCore d false a₂' b' (hwRes a₂' (hwEq.trans hw)) hb'
                          | onlyRight infoB =>
                            rw [hcld] at hspec; dsimp only at hspec
                            have hb₂ := constsResolve_unfoldDefinition hwf hb' (unfoldInfoIdx_unfold_eq hag hspec)
                            have hps : (if headIsProjFO a' then tryUnfoldProjAppFinal fuel ctx d a' else .ok none) =
                                (if headIsProjFO a' then tryUnfoldProjAppFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d a' else .ok none) ∧
                                ∀ a₂, (if headIsProjFO a' then tryUnfoldProjAppFinal fuel ctx d a' else .ok none) = .ok (some a₂) →
                                  a₂.constsResolve env = true := by
                              by_cases hp : headIsProjFO a' = true
                              · (rw [if_pos hp] <;> try rw [if_pos hp]); exact ih.tryUnfoldProjApp d a' ha'
                              · (rw [if_neg hp] <;> try rw [if_neg hp]); exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩
                            try dsimp only
                            rw [hps.1]
                            cases hopt : (if headIsProjFO a' then tryUnfoldProjAppFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d a' else .ok none) with
                            | error _ => rfl
                            | ok optA =>
                              try dsimp only
                              cases optA with
                              | some a₂ => exact ih.defeqCore d false a₂ b' (hps.2 a₂ (hps.1.trans hopt)) hb'
                              | none =>
                                obtain ⟨hwEq, hwRes⟩ := ih.whnfCore d true (applyUnfoldInfo infoB b') hb₂
                                rw [hwEq]
                                cases hw : whnfCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true (applyUnfoldInfo infoB b') with
                                | error _ => rfl
                                | ok b₂' => exact ih.defeqCore d false a' b₂' ha' (hwRes b₂' (hwEq.trans hw))
                          | neither =>
                            try dsimp only
                            have hppEq :
                                (match exprAsProj? a' with
                                 | some pa =>
                                   match exprAsProj? b' with
                                   | some pb =>
                                     if keyEqFO pa.structName pb.structName && Nat.beq pa.idx pb.idx then
                                       lazyDeltaProjFinal fuel ctx d pa.structName pa.idx pa.sub pb.sub
                                     else SilentM.ok false
                                   | none => SilentM.ok false
                                 | none => SilentM.ok false) =
                                (match exprAsProj? a' with
                                 | some pa =>
                                   match exprAsProj? b' with
                                   | some pb =>
                                     if keyEqFO pa.structName pb.structName && Nat.beq pa.idx pb.idx then
                                       lazyDeltaProjFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d
                                         pa.structName pa.idx pa.sub pb.sub
                                     else SilentM.ok false
                                   | none => SilentM.ok false
                                 | none => SilentM.ok false) := by
                              cases a' with
                              | proj s₁ i₁ e₁ =>
                                cases b' with
                                | proj s₂ i₂ e₂ =>
                                  simp only [Expr.constsResolve, Bool.and_eq_true] at ha' hb'
                                  dsimp only [exprAsProj?]
                                  by_cases hsi : (keyEqFO s₁ s₂ && Nat.beq i₁ i₂) = true
                                  · (rw [if_pos hsi] <;> try rw [if_pos hsi])
                                    exact ih.lazyDeltaProj d s₁ i₁ e₁ e₂ ha'.1 ha'.2 hb'.2
                                  · (rw [if_neg hsi] <;> try rw [if_neg hsi])
                                | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ => rfl
                              | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ => rfl
                            rw [hppEq]
                            cases (match exprAsProj? a' with
                                | some pa =>
                                  match exprAsProj? b' with
                                  | some pb =>
                                    if keyEqFO pa.structName pb.structName && Nat.beq pa.idx pb.idx then
                                      lazyDeltaProjFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d
                                        pa.structName pa.idx pa.sub pb.sub
                                    else SilentM.ok false
                                  | none => SilentM.ok false
                                | none => SilentM.ok false) with
                            | error _ => rfl
                            | ok bpp =>
                              try dsimp only
                              cases bpp with
                              | true => rfl
                              | false =>
                                by_cases hnp : (!headIsProjFO a' && !headIsProjFO b') = true
                                · (rw [if_pos hnp] <;> try rw [if_pos hnp])
                                  exact ih.defeqStuck d a' b' ha' hb'
                                · (rw [if_neg hnp] <;> try rw [if_neg hnp])
                                  have hfaStep : (if headIsProjFO a' then whnfCoreFinal fuel ctx d false a' else .ok a') =
                                      (if headIsProjFO a' then whnfCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d false a' else .ok a') ∧
                                      ∀ a₂, (if headIsProjFO a' then whnfCoreFinal fuel ctx d false a' else .ok a') = .ok a₂ →
                                        a₂.constsResolve env = true := by
                                    by_cases hpa : headIsProjFO a' = true
                                    · (rw [if_pos hpa] <;> try rw [if_pos hpa]); exact ih.whnfCore d false a' ha'
                                    · (rw [if_neg hpa] <;> try rw [if_neg hpa])
                                      exact ⟨rfl, fun a₂ h' => by obtain rfl := SilentM.ok.inj h'; exact ha'⟩
                                  try dsimp only
                                  rw [hfaStep.1]
                                  cases hwa : (if headIsProjFO a' then whnfCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d false a' else .ok a') with
                                  | error _ => rfl
                                  | ok a₂ =>
                                    try dsimp only
                                    have ha₂R := hfaStep.2 a₂ (hfaStep.1.trans hwa)
                                    have hfbStep : (if headIsProjFO b' then whnfCoreFinal fuel ctx d false b' else .ok b') =
                                        (if headIsProjFO b' then whnfCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d false b' else .ok b') ∧
                                        ∀ b₂, (if headIsProjFO b' then whnfCoreFinal fuel ctx d false b' else .ok b') = .ok b₂ →
                                          b₂.constsResolve env = true := by
                                      by_cases hpb : headIsProjFO b' = true
                                      · (rw [if_pos hpb] <;> try rw [if_pos hpb]); exact ih.whnfCore d false b' hb'
                                      · (rw [if_neg hpb] <;> try rw [if_neg hpb])
                                        exact ⟨rfl, fun b₂ h' => by obtain rfl := SilentM.ok.inj h'; exact hb'⟩
                                    try dsimp only
                                    rw [hfbStep.1]
                                    cases hwb : (if headIsProjFO b' then whnfCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d false b' else .ok b') with
                                    | error _ => rfl
                                    | ok b₂ =>
                                      try dsimp only
                                      have hb₂R := hfbStep.2 b₂ (hfbStep.1.trans hwb)
                                      by_cases hsame : (exprEqFO a₂ a' && exprEqFO b₂ b') = true
                                      · (rw [if_pos hsame] <;> try rw [if_pos hsame])
                                        exact ih.defeqStuck d a' b' ha' hb'
                                      · (rw [if_neg hsame] <;> try rw [if_neg hsame])
                                        exact ih.defeq d true a₂ b₂ ha₂R hb₂R
                        cases hmp : matchNatOffsetPairFO a' b' with
                        | none => try dsimp only; exact hAfterOff
                        | eq ba bb needsAdd =>
                          try dsimp only
                          rw [hmp] at hmpRes; dsimp only at hmpRes
                          rw [hnatE]
                          have hnaEq : (!needsAdd || natAddTyOkFinal ctx) =
                              (!needsAdd || (ctx.effectivePrim.natOps && natAddTyOkIdx (mkTrieOfEnv env) 0)) := by
                            cases needsAdd with
                            | false => rfl
                            | true =>
                              simp only [Bool.not_true, Bool.false_or]
                              change natAddTyOkFinal ctx = (ctx.natOps && natAddTyOkIdx (mkTrieOfEnv env) 0)
                              rw [natAddTyOkFinal_eq hfa (hmpRes.2 rfl), natAddTyOkIdx_eq hag]
                          rw [hnaEq]
                          by_cases hg : (natLitSupportedIdx (mkTrieOfEnv env) 0 &&
                              (!needsAdd || (ctx.effectivePrim.natOps && natAddTyOkIdx (mkTrieOfEnv env) 0))) = true
                          · (rw [if_pos hg] <;> try rw [if_pos hg])
                            have hsup : natLitSupported env = true :=
                              (natLitSupportedIdx_eq hag).symm.trans ((Bool.and_eq_true _ _).mp hg).1
                            obtain ⟨hba, hbb⟩ := hmpRes.1 hsup
                            rw [ih.defeq d true ba bb hba hbb]
                            cases defeqFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true ba bb with
                            | error _ => rfl
                            | ok boff => cases boff with | true => rfl | false => exact hAfterOff
                          · (rw [if_neg hg] <;> try rw [if_neg hg])
                            exact hAfterOff
                        | zeroL ba =>
                          try dsimp only
                          rw [hmp] at hmpRes; dsimp only at hmpRes
                          have htyE : (natLitSupportedIdx (mkTrieOfEnv env) 0 && natAddTyOkFinal ctx) =
                              (natLitSupportedIdx (mkTrieOfEnv env) 0 && ctx.effectivePrim.natOps &&
                                natAddTyOkIdx (mkTrieOfEnv env) 0) := by
                            change (natLitSupportedIdx (mkTrieOfEnv env) 0 && natAddTyOkFinal ctx) =
                              (natLitSupportedIdx (mkTrieOfEnv env) 0 && ctx.natOps &&
                                natAddTyOkIdx (mkTrieOfEnv env) 0)
                            rw [natAddTyOkFinal_eq hfa hmpRes.2, natAddTyOkIdx_eq hag, ← Bool.and_assoc]
                          rw [hnatE, htyE]
                          by_cases hg : (natLitSupportedIdx (mkTrieOfEnv env) 0 &&
                              ctx.effectivePrim.natOps && natAddTyOkIdx (mkTrieOfEnv env) 0) = true
                          · (rw [if_pos hg] <;> try rw [if_pos hg])
                            have hsup : natLitSupported env = true :=
                              (natLitSupportedIdx_eq hag).symm.trans
                                ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hg).1).1
                            rw [ih.defeq d true ba b' (hmpRes.1 hsup) hb']
                            cases defeqFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true ba b' with
                            | error _ => rfl
                            | ok boff => cases boff with | true => rfl | false => exact hAfterOff
                          · (rw [if_neg hg] <;> try rw [if_neg hg])
                            exact hAfterOff
                        | zeroR bb =>
                          try dsimp only
                          rw [hmp] at hmpRes; dsimp only at hmpRes
                          have htyE : (natLitSupportedIdx (mkTrieOfEnv env) 0 && natAddTyOkFinal ctx) =
                              (natLitSupportedIdx (mkTrieOfEnv env) 0 && ctx.effectivePrim.natOps &&
                                natAddTyOkIdx (mkTrieOfEnv env) 0) := by
                            change (natLitSupportedIdx (mkTrieOfEnv env) 0 && natAddTyOkFinal ctx) =
                              (natLitSupportedIdx (mkTrieOfEnv env) 0 && ctx.natOps &&
                                natAddTyOkIdx (mkTrieOfEnv env) 0)
                            rw [natAddTyOkFinal_eq hfa hmpRes.2, natAddTyOkIdx_eq hag, ← Bool.and_assoc]
                          rw [hnatE, htyE]
                          by_cases hg : (natLitSupportedIdx (mkTrieOfEnv env) 0 &&
                              ctx.effectivePrim.natOps && natAddTyOkIdx (mkTrieOfEnv env) 0) = true
                          · (rw [if_pos hg] <;> try rw [if_pos hg])
                            have hsup : natLitSupported env = true :=
                              (natLitSupportedIdx_eq hag).symm.trans
                                ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hg).1).1
                            rw [ih.defeq d true a' bb ha' (hmpRes.1 hsup)]
                            cases defeqFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true a' bb with
                            | error _ => rfl
                            | ok boff => cases boff with | true => rfl | false => exact hAfterOff
                          · (rw [if_neg hg] <;> try rw [if_neg hg])
                            exact hAfterOff
      whnfCore := fun d cheap e he => by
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
            obtain ⟨hwEq, hwRes⟩ := ih.whnfCore (clampDepthFO d (.app f a)) cheap (.app f a) he
            rw [hwEq]
            refine ⟨by close_at0, fun out hout => ?_⟩
            cases hw : whnfCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 (clampDepthFO d (.app f a)) cheap (.app f a) with
            | error _ => (try simp only [hw] at hout); exact nomatch hout
            | ok o =>
              try dsimp only
              try simp only [hw] at hout
              split at hout
              · obtain rfl := SilentM.ok.inj hout; exact hwRes o (hwEq.trans hw)
              · exact nomatch hout
          · simp only [hreb, Bool.false_eq_true, ↓reduceIte]; try dsimp only
            have hsp := collectAppSpineRev_eq (.app f a)
            have hfnRes : (collectAppSpineRev (.app f a)).fn.constsResolve env = true := by
              rw [hsp.1]; exact constsResolve_getAppFn he
            have hargsRevRes : ∀ x ∈ (collectAppSpineRev (.app f a)).argsRev, x.constsResolve env = true := by
              rw [hsp.2]; intro x hx; exact constsResolve_getAppArgs he x (List.mem_reverse.mp hx)
            have hargsFwdRes : ∀ x ∈ listRevFast (collectAppSpineRev (.app f a)).argsRev, x.constsResolve env = true := by
              rw [listRevFast_eq, hsp.2, List.reverse_reverse]; exact constsResolve_getAppArgs he
            cases hfn : (collectAppSpineRev (.app f a)).fn with
            | lam ty body mb =>
              try dsimp only
              rw [hfn] at hfnRes
              by_cases hbb : Nat.beq (bvarBoundFO (.app f a)) 0 = true
              · (rw [if_pos hbb] <;> try rw [if_pos hbb])
                have hargsC : allBVarClosedFO (listRevFast (collectAppSpineRev (.app f a)).argsRev) = true := by
                  rw [listRevFast_eq, hsp.2, List.reverse_reverse]
                  exact allBVarClosedFO_of_bvarBound_app (.app f a) hbb
                have hbpRes := runBetaPeelNeverFO_res hfnRes hargsC hargsFwdRes
                cases hact : runBetaPeelNeverFO (.lam ty body mb) (listRevFast (collectAppSpineRev (.app f a)).argsRev) with
                | done e' =>
                  try dsimp only
                  rw [hact] at hbpRes
                  exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hbpRes⟩
                | cont e' =>
                  try dsimp only
                  rw [hact] at hbpRes
                  by_cases hnw : exprNeedsWhnfCoreFO e' = true
                  · (rw [if_pos hnw] <;> try rw [if_pos hnw])
                    exact ih.whnfCore d cheap e' hbpRes
                  · (rw [if_neg hnw] <;> try rw [if_neg hnw])
                    exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hbpRes⟩
                | cert lamFn subsRev rest =>
                  try dsimp only
                  rw [hact] at hbpRes
                  exact ih.whnfBetaSpine d cheap lamFn subsRev rest hbpRes.1 hbpRes.2.1 hbpRes.2.2.1 hbpRes.2.2.2
              · (rw [if_neg hbb] <;> try rw [if_neg hbb])
                exact ih.whnfBetaSpine d cheap (.lam ty body mb) [] _ hfnRes rfl (fun _ hx => nomatch hx) hargsFwdRes
            | const n us =>
              try dsimp only
              rw [hfn] at hfnRes
              rw [recHeadFinal_eq hfa hfnRes]
              cases hrh : recHeadIdx (mkTrieOfEnv env) 0 n us (collectAppSpineRev (.app f a)).argsRev with
              | none => exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact he⟩
              | some hd =>
                try dsimp only
                obtain ⟨hrecF, hdArgsRes⟩ := recHeadIdx_res hargsRevRes hrh
                obtain ⟨hiEq, hiRes⟩ := ih.iotaRec d hd hrecF hdArgsRes
                rw [hiEq]
                cases hi : iotaRecFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d hd with
                | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                | ok opt =>
                  try dsimp only
                  cases opt with
                  | none => exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact he⟩
                  | some r =>
                    try dsimp only
                    have hrRes := hiRes r (hiEq.trans hi)
                    by_cases hlen : Nat.beq (collectAppSpineRev (.app f a)).argsRev.length (hd.majorIdx + 1) = true
                    · (rw [if_pos hlen] <;> try rw [if_pos hlen])
                      by_cases hnw : exprNeedsWhnfCoreFO r = true
                      · (rw [if_pos hnw] <;> try rw [if_pos hnw])
                        exact ih.whnfCore d cheap r hrRes
                      · (rw [if_neg hnw] <;> try rw [if_neg hnw])
                        exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hrRes⟩
                    · (rw [if_neg hlen] <;> try rw [if_neg hlen])
                      exact ih.whnfCore d cheap _ (constsResolve_mkAppN _ _ hrRes (drop_constsResolve _ hargsFwdRes))
            | proj sn i pe =>
              try dsimp only
              rw [hfn] at hfnRes
              obtain ⟨hwEq, hwRes⟩ := ih.whnfCore d cheap (.proj sn i pe) hfnRes
              rw [hwEq]
              cases hw : whnfCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d cheap (.proj sn i pe) with
              | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
              | ok fn' =>
                try dsimp only
                have hfn'Res := hwRes fn' (hwEq.trans hw)
                have hclRes := classifyProjHeadFO_res hfn'Res hargsRevRes
                cases hcl : classifyProjHeadFO fn' (collectAppSpineRev (.app f a)).argsRev with
                | stuck =>
                  try dsimp only
                  exact ⟨rfl, fun out h => by
                    obtain rfl := SilentM.ok.inj h
                    exact constsResolve_mkAppN _ _ hfn'Res hargsFwdRes⟩
                | beta lamFn bArgs =>
                  try dsimp only
                  rw [hcl] at hclRes
                  have hbEq := classifyProjHeadFO_beta_args hcl
                  by_cases hbb : Nat.beq (bvarBoundFO (.app f a)) 0 = true
                  · (rw [if_pos hbb] <;> try rw [if_pos hbb])
                    have hargsC : allBVarClosedFO bArgs = true := by
                      rw [hbEq, hsp.2, List.reverse_reverse]
                      exact allBVarClosedFO_of_bvarBound_app (.app f a) hbb
                    have hbpRes := runBetaPeelNeverFO_res hclRes.1 hargsC hclRes.2
                    cases hact : runBetaPeelNeverFO lamFn bArgs with
                    | done e' =>
                      try dsimp only
                      rw [hact] at hbpRes
                      exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hbpRes⟩
                    | cont e' =>
                      try dsimp only
                      rw [hact] at hbpRes
                      by_cases hnw : exprNeedsWhnfCoreFO e' = true
                      · (rw [if_pos hnw] <;> try rw [if_pos hnw])
                        exact ih.whnfCore d cheap e' hbpRes
                      · (rw [if_neg hnw] <;> try rw [if_neg hnw])
                        exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hbpRes⟩
                    | cert lamFn' subsRev rest =>
                      try dsimp only
                      rw [hact] at hbpRes
                      exact ih.whnfBetaSpine d cheap lamFn' subsRev rest hbpRes.1 hbpRes.2.1 hbpRes.2.2.1 hbpRes.2.2.2
                  · (rw [if_neg hbb] <;> try rw [if_neg hbb])
                    exact ih.whnfBetaSpine d cheap lamFn [] bArgs hclRes.1 rfl (fun _ hx => nomatch hx) hclRes.2
                | constSpine n us cArgsRev =>
                  try dsimp only
                  rw [hcl] at hclRes
                  rw [recHeadFinal_eq hfa hclRes.1]
                  cases hrh : recHeadIdx (mkTrieOfEnv env) 0 n us cArgsRev with
                  | none =>
                    try dsimp only
                    exact ⟨rfl, fun out h => by
                      obtain rfl := SilentM.ok.inj h
                      exact constsResolve_mkAppN _ _ hfn'Res hargsFwdRes⟩
                  | some hd =>
                    try dsimp only
                    obtain ⟨hrecF, hdArgsRes⟩ := recHeadIdx_res hclRes.2 hrh
                    obtain ⟨hiEq, hiRes⟩ := ih.iotaRec d hd hrecF hdArgsRes
                    rw [hiEq]
                    cases hi : iotaRecFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d hd with
                    | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                    | ok opt =>
                      try dsimp only
                      cases opt with
                      | none =>
                        try dsimp only
                        exact ⟨rfl, fun out h => by
                          obtain rfl := SilentM.ok.inj h
                          exact constsResolve_mkAppN _ _ hfn'Res hargsFwdRes⟩
                      | some r =>
                        try dsimp only
                        have hrRes := hiRes r (hiEq.trans hi)
                        by_cases hlen : Nat.beq cArgsRev.length (hd.majorIdx + 1) = true
                        · (rw [if_pos hlen] <;> try rw [if_pos hlen])
                          by_cases hnw : exprNeedsWhnfCoreFO r = true
                          · (rw [if_pos hnw] <;> try rw [if_pos hnw])
                            exact ih.whnfCore d cheap r hrRes
                          · (rw [if_neg hnw] <;> try rw [if_neg hnw])
                            exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hrRes⟩
                        · (rw [if_neg hlen] <;> try rw [if_neg hlen])
                          have hcFwd : ∀ x ∈ listRevFast cArgsRev, x.constsResolve env = true :=
                            fun x hx => hclRes.2 x (List.mem_reverse.mp (listRevFast_eq _ ▸ hx))
                          exact ih.whnfCore d cheap _ (constsResolve_mkAppN _ _ hrRes (drop_constsResolve _ hcFwd))
            | fvar _ _ | sort _ | forallE _ _ _ | lit _ | app _ _ =>
              try dsimp only
              exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact he⟩
            | letE _ _ _ _ | bvar _ =>
              exact ⟨rfl, fun _ h => nomatch h⟩
        | proj sn i pe =>
          try dsimp only
          have heOrig := he
          simp only [Expr.constsResolve, Bool.and_eq_true] at he
          by_cases hreb : Nat.blt (clampDepthFO d (.proj sn i pe)) d = true
          · simp only [hreb, ↓reduceIte]
            obtain ⟨hwEq, hwRes⟩ := ih.whnfCore (clampDepthFO d (.proj sn i pe)) cheap (.proj sn i pe) heOrig
            rw [hwEq]
            refine ⟨by close_at0, fun out hout => ?_⟩
            cases hw : whnfCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 (clampDepthFO d (.proj sn i pe)) cheap (.proj sn i pe) with
            | error _ => (try simp only [hw] at hout); exact nomatch hout
            | ok o =>
              try dsimp only
              try simp only [hw] at hout
              split at hout
              · obtain rfl := SilentM.ok.inj hout; exact hwRes o (hwEq.trans hw)
              · exact nomatch hout
          · simp only [hreb, Bool.false_eq_true, ↓reduceIte]
            have hscrut :
                (if cheap then
                  if exprNeedsWhnfCoreFO pe then whnfCoreFinal fuel ctx d true pe else .ok pe
                else whnfFinal fuel ctx d pe) =
                (if cheap then
                  if exprNeedsWhnfCoreFO pe then whnfCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true pe else .ok pe
                else whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d pe) ∧
                ∀ c, (if cheap then
                  if exprNeedsWhnfCoreFO pe then whnfCoreFinal fuel ctx d true pe else .ok pe
                else whnfFinal fuel ctx d pe) = .ok c → c.constsResolve env = true := by
              cases cheap with
              | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih.whnf d pe he.2
              | true =>
                simp only [↓reduceIte]
                by_cases hnw : exprNeedsWhnfCoreFO pe = true
                · (rw [if_pos hnw] <;> try rw [if_pos hnw]); exact ih.whnfCore d true pe he.2
                · (rw [if_neg hnw] <;> try rw [if_neg hnw])
                  exact ⟨rfl, fun c h' => by obtain rfl := SilentM.ok.inj h'; exact he.2⟩
            try dsimp only
            rw [hscrut.1]
            cases hsc : (if cheap then
                if exprNeedsWhnfCoreFO pe then whnfCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true pe else .ok pe
              else whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d pe) with
            | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
            | ok c =>
              try dsimp only
              have hcRes := hscrut.2 c (hscrut.1.trans hsc)
              obtain ⟨hrcEq, hrcRes⟩ := ih.reduceProjCore d sn i c he.1 hcRes
              rw [hrcEq]
              cases hrc : reduceProjCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d sn i c with
              | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
              | ok opt =>
                try dsimp only
                cases opt with
                | none =>
                  exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact heOrig⟩
                | some projOut =>
                  try dsimp only
                  have hpo := hrcRes projOut (hrcEq.trans hrc)
                  by_cases hnw : exprNeedsWhnfCoreFO projOut = true
                  · (rw [if_pos hnw] <;> try rw [if_pos hnw])
                    exact ih.whnfCore d cheap projOut hpo
                  · (rw [if_neg hnw] <;> try rw [if_neg hnw])
                    exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hpo⟩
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
            cases hi : inferIOFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 (clampDepthFO d (.app f a)) (.app f a) with
            | error _ => (try simp only [hi] at hout); exact nomatch hout
            | ok o =>
              try dsimp only
              try simp only [hi] at hout
              split at hout
              · obtain rfl := SilentM.ok.inj hout; exact hiRes o (hiEq.trans hi)
              · exact nomatch hout
          · simp only [hreb, Bool.false_eq_true, ↓reduceIte]; try dsimp only
            have hsp := collectAppSpineRev_eq (.app f a)
            have hfnRes : (collectAppSpineRev (.app f a)).fn.constsResolve env = true := by
              rw [hsp.1]; exact constsResolve_getAppFn he
            have hargsRes : ∀ x ∈ listRevFast (collectAppSpineRev (.app f a)).argsRev, x.constsResolve env = true := by
              rw [listRevFast_eq, hsp.2, List.reverse_reverse]; exact constsResolve_getAppArgs he
            obtain ⟨hiEq, hiRes⟩ := ih.inferIO d _ hfnRes
            rw [hiEq]
            cases hi : inferIOFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d _ with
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
            cases hi : inferIOFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 (clampDepthFO d (.forallE ty body mb)) (.forallE ty body mb) with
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
            cases ht : inferIOFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d ty with
            | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
            | ok sty =>
              try dsimp only
              obtain ⟨hwtEq, _⟩ := ih.whnf d sty (htRes sty (htEq.trans ht))
              rw [hwtEq]
              cases hwt : whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d sty with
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
                  cases hft : inferIOForallTeleFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 (d + 1) body [Expr.fvar d ty] with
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
            cases hi : inferIOFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 (clampDepthWithFO d (exprMetaFO (.lam ty body mb)).fvarBound (.lam ty body mb)) (.lam ty body mb) with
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
              cases hb : inferIOFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 (d + 1) _ with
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
                  rw [typeSortPWFinal_eq hfa hbtRes, typeSortPWIdx_eq hag]
                  cases typeSortPW env.find? bt with
                  | some pw =>
                    try dsimp only
                    by_cases hpw : pwEqFO pw mb.pw = true
                    · (rw [if_pos hpw] <;> try rw [if_pos hpw])
                      exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hresF⟩
                    · (rw [if_neg hpw] <;> try rw [if_neg hpw]); exact ⟨rfl, fun _ h => nomatch h⟩
                  | none =>
                    try dsimp only
                    obtain ⟨hbttEq, hbttRes⟩ := ih.inferIO (d + 1) bt hbtRes
                    rw [hbttEq]
                    cases hbtt : inferIOFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 (d + 1) bt with
                    | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                    | ok btt =>
                      try dsimp only
                      obtain ⟨hwbEq, _⟩ := ih.whnf (d + 1) btt (hbttRes btt (hbttEq.trans hbtt))
                      rw [hwbEq]
                      cases hwb : whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 (d + 1) btt with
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
            cases hi : inferIOFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 (clampDepthFO d (.proj sn i sub)) (.proj sn i sub) with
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
            cases hi : inferIOFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d sub with
            | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
            | ok ty =>
              try dsimp only
              obtain ⟨hwEq, hwRes⟩ := ih.whnf d ty (hiRes ty (hiEq.trans hi))
              rw [hwEq]
              cases hw : whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d ty with
              | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
              | ok wt =>
                try dsimp only
                have hwtRes := hwRes wt (hwEq.trans hw)
                have hsp := collectAppSpineRev_eq wt
                have hfnRes : (collectAppSpineRev wt).fn.constsResolve env = true := by
                  rw [hsp.1]; exact constsResolve_getAppFn hwtRes
                have hargsRes : ∀ x ∈ wt.getAppArgs, x.constsResolve env = true :=
                  constsResolve_getAppArgs hwtRes
                try dsimp only
                cases hfn : (collectAppSpineRev wt).fn with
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
                        Nat.beq (collectAppSpineRev wt).argsRev.length entry.numParams &&
                        Nat.beq us.length entry.levelParams.length &&
                        entry.fireOkPure us) = true
                    · (rw [if_pos hcond] <;> try rw [if_pos hcond])
                      refine ⟨by close_at0, fun out hout => ?_⟩
                      cases hpe : projEntryTypeAtClosedRevFO? entry us (collectAppSpineRev wt).argsRev sub with
                      | none => (try simp only [hpe] at hout); exact nomatch hout
                      | some r =>
                        try dsimp only
                        try simp only [hpe] at hout
                        obtain rfl := SilentM.ok.inj hout
                        rw [hsp.2] at hpe
                        rw [projEntryTypeAtClosedRevFO?_eq_some hpe]
                        exact constsResolve_projEntry_typeAt hwf hfp us _ sub hargsRes he.2
                    · (rw [if_neg hcond] <;> try rw [if_neg hcond]); exact ⟨rfl, fun _ h => nomatch h⟩
                | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
                | lit _ | proj _ _ _ => dsimp only [exprAsConst?]; exact ⟨rfl, fun _ h => nomatch h⟩
      structUnitCert := fun d a b ha hb => by
        unfold structUnitCertFinal structUnitCertFastP
        obtain ⟨hiaEq, hiaRes⟩ := ih.inferIO d a ha
        rw [hiaEq]
        cases hia : inferIOFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d a with
        | error _ => rfl
        | ok ta =>
          try dsimp only
          obtain ⟨hwaEq, hwaRes⟩ := ih.whnf d ta (hiaRes ta (hiaEq.trans hia))
          rw [hwaEq]
          cases hwa : whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d ta with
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
                cases hfn : exprAsConst? (collectAppSpineRev wta).fn with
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
                        have hsp := collectAppSpineRev_eq wta
                        have hwA : ∀ x ∈ listRevFast (collectAppSpineRev wta).argsRev,
                            x.constsResolve env = true := by
                          rw [listRevFast_eq, hsp.2, List.reverse_reverse]
                          exact constsResolve_getAppArgs hwtaRes
                        exact ⟨(hwf _ (List.mem_of_find?_eq_some hft)).2.2.1, hwA⟩
                      · exact nomatch hhd
                    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _
                    | recInfo _ _ _ _ | projInfo _ => exact nomatch hhd
              obtain ⟨hibEq, hibRes⟩ := ih.inferIO d b hb
              rw [hibEq]
              cases hib : inferIOFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d b with
              | error _ => rfl
              | ok tb =>
                try dsimp only
                obtain ⟨hwbEq, hwbRes⟩ := ih.whnf d tb (hibRes tb (hibEq.trans hib))
                rw [hwbEq]
                cases hwb : whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d tb with
                | error _ => rfl
                | ok wtb =>
                  try dsimp only
                  rw [ih.defeq d true wta wtb hwtaRes (hwbRes wtb (hwbEq.trans hwb))]
                  cases defeqFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true wta wtb with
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
        cases hia : inferIOFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d a with
        | error _ => rfl
        | ok ta =>
          try dsimp only
          have htaRes := hiaRes ta (hiaEq.trans hia)
          obtain ⟨hwaEq, _⟩ := ih.whnf d ta htaRes
          rw [hwaEq]
          cases hwa : whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d ta with
          | error _ => rfl
          | ok wta =>
            try dsimp only
            rw [isUnitLikeTyFinal_eq hfa wta, isUnitLikeTyIdx_eq hag wta]
            by_cases hu : isUnitLikeTy env wta = true
            · (rw [if_pos hu] <;> try rw [if_pos hu])
              obtain ⟨hibEq, hibRes⟩ := ih.inferIO d b hb
              rw [hibEq]
              cases hib : inferIOFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d b with
              | error _ => rfl
              | ok tb =>
                try dsimp only
                obtain ⟨hwbEq, _⟩ := ih.whnf d tb (hibRes tb (hibEq.trans hib))
                rw [hwbEq]
                cases whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d tb with
                | error _ => rfl
                | ok wtb => (try dsimp only); rw [isUnitLikeTyFinal_eq hfa wtb, isUnitLikeTyIdx_eq hag wtb]
            · (rw [if_neg hu] <;> try rw [if_neg hu])
              obtain ⟨hsEq, hsRes⟩ := ih.inferIO d ta htaRes
              rw [hsEq]
              cases hs : inferIOFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d ta with
              | error _ => rfl
              | ok tta =>
                try dsimp only
                obtain ⟨hwsEq, _⟩ := ih.whnf d tta (hsRes tta (hsEq.trans hs))
                rw [hwsEq]
                cases whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d tta with
                | error _ => rfl
                | ok wa =>
                  try dsimp only
                  cases exprAsSort? wa with
                  | none => rfl
                  | some uT =>
                    try dsimp only
                    by_cases hz : Level.isAlwaysZero uT = true
                    · (rw [if_pos hz] <;> try rw [if_pos hz])
                      obtain ⟨hibEq, hibRes⟩ := ih.inferIO d b hb
                      rw [hibEq]
                      cases hib : inferIOFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d b with
                      | error _ => rfl
                      | ok tb =>
                        try dsimp only
                        obtain ⟨httbEq, httbRes⟩ := ih.inferIO d tb (hibRes tb (hibEq.trans hib))
                        rw [httbEq]
                        cases httb : inferIOFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d tb with
                        | error _ => rfl
                        | ok ttb =>
                          try dsimp only
                          obtain ⟨hwbEq, _⟩ := ih.whnf d ttb (httbRes ttb (httbEq.trans httb))
                          rw [hwbEq]; close_at0
                    · (rw [if_neg hz] <;> try rw [if_neg hz])
      propIrrel := fun d a b ha hb => by
        unfold propIrrelFinal propIrrelFastP
        rw [proofFastPairFinal_eq hfa hwf ha hb]
        cases proofFastPairIdx (mkTrieOfEnv env) 0 a b with
        | no => rfl
        | yes => rfl
        | slow =>
          try dsimp only
          obtain ⟨hiaEq, hiaRes⟩ := ih.inferIO d a ha
          rw [hiaEq]
          cases hia : inferIOFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d a with
          | error _ => rfl
          | ok ta =>
            try dsimp only
            have htaRes := hiaRes ta (hiaEq.trans hia)
            obtain ⟨hsEq, hsRes⟩ := ih.inferIO d ta htaRes
            rw [hsEq]
            cases hs : inferIOFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d ta with
            | error _ => rfl
            | ok tta =>
              try dsimp only
              obtain ⟨hwsEq, _⟩ := ih.whnf d tta (hsRes tta (hsEq.trans hs))
              rw [hwsEq]
              cases whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d tta with
              | error _ => rfl
              | ok wa =>
                try dsimp only
                cases exprAsSort? wa with
                | none => rfl
                | some uT =>
                  try dsimp only
                  by_cases hz : Level.isAlwaysZero uT = true
                  · (rw [if_pos hz] <;> try rw [if_pos hz])
                    obtain ⟨hibEq, hibRes⟩ := ih.inferIO d b hb
                    rw [hibEq]
                    cases hib : inferIOFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d b with
                    | error _ => rfl
                    | ok tb =>
                      try dsimp only
                      obtain ⟨httbEq, httbRes⟩ := ih.inferIO d tb (hibRes tb (hibEq.trans hib))
                      rw [httbEq]
                      cases httb : inferIOFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d tb with
                      | error _ => rfl
                      | ok ttb =>
                        try dsimp only
                        obtain ⟨hwbEq, _⟩ := ih.whnf d ttb (httbRes ttb (httbEq.trans httb))
                        rw [hwbEq]; close_at0
                  · (rw [if_neg hz] <;> try rw [if_neg hz])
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
            (match structUnitCertFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d a b with
            | .error _ => SilentM.error ()
            | .ok okU =>
              match okU with
              | true => SilentM.ok true
              | false => proofIrrelFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d a b) := by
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
                match inferIOFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d a with
                | .error _ => SilentM.error ()
                | .ok ta =>
                  match whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d ta with
                  | .error _ => SilentM.error ()
                  | .ok wta => structEtaCertWithFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d b a wta
              else SilentM.ok false
            match tryEtaR with
            | .error _ => SilentM.error ()
            | .ok okR =>
              match okR with
              | true => SilentM.ok true
              | false =>
                match structUnitCertFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d a b with
                | .error _ => SilentM.error ()
                | .ok okU =>
                  match okU with
                  | true => SilentM.ok true
                  | false => proofIrrelFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d a b) := by
          try dsimp only
          by_cases hcb : etaCtorShape env b = true
          · (rw [if_pos hcb] <;> try rw [if_pos hcb])
            obtain ⟨hiaEq, hiaRes⟩ := ih.inferIO d a ha
            rw [hiaEq]
            cases hia : inferIOFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d a with
            | error _ => rfl
            | ok ta =>
              try dsimp only
              obtain ⟨hwaEq, hwaRes⟩ := ih.whnf d ta (hiaRes ta (hiaEq.trans hia))
              rw [hwaEq]
              cases hwa : whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d ta with
              | error _ => rfl
              | ok wta =>
                try dsimp only
                rw [ih.structEtaCertWith d b a wta hb ha (hwaRes wta (hwaEq.trans hwa))]
                cases structEtaCertWithFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d b a wta with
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
          cases hib : inferIOFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d b with
          | error _ => rfl
          | ok tb =>
            try dsimp only
            obtain ⟨hwbEq, hwbRes⟩ := ih.whnf d tb (hibRes tb (hibEq.trans hib))
            rw [hwbEq]
            cases hwb : whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d tb with
            | error _ => rfl
            | ok wtb =>
              try dsimp only
              rw [ih.structEtaCertWith d a b wtb ha hb (hwbRes wtb (hwbEq.trans hwb))]
              cases structEtaCertWithFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d a b wtb with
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
          unfold strLitDefEqStepLFinal strLitDefEqStepLIdx
          rw [hstrE]
          by_cases hs : strLitSupportedIdx (mkTrieOfEnv env) 0 = true
          · (rw [if_pos hs] <;> try rw [if_pos hs])
            try dsimp only
            have hsc : (strLitToConstructorFO (md := md) s).constsResolve env = true := by
              rw [strLitToConstructorFO_eq]
              exact constsResolve_strLitToConstructor ((strLitSupportedIdx_eq hag).symm.trans hs) s
            rw [unfoldDefinitionFinal_eq hfa hsc, unfoldDefinitionIdx_eq hag]
            cases hu : unfoldDefinition env (strLitToConstructorFO s) with
            | some eStr' =>
              try dsimp only
              exact ih.defeq d true eStr' b (constsResolve_unfoldDefinition hwf hsc hu) hb
            | none =>
              try dsimp only
              cases hm : matchStringOfListFO b with
              | some x =>
                try dsimp only
                have hscL : (strLitToConstructorListNatFO (md := md) s).constsResolve env = true := by
                  simp only [strLitToConstructorFO, Expr.constsResolve, Bool.and_eq_true] at hsc
                  exact hsc.2
                have hx : x.constsResolve env = true := by
                  have hbEq := matchStringOfListFO_eq_some hm
                  rw [hbEq] at hb
                  simp only [Expr.constsResolve, Bool.and_eq_true] at hb
                  exact hb.2
                exact ih.defeq d true _ x hscL hx
              | none =>
                try dsimp only
                exact ih.stuckIrrel d a b ha hb
          · (rw [if_neg hs] <;> try rw [if_neg hs])
            try dsimp only
            exact ih.stuckIrrel d a b ha hb
        | strLitR s =>
          try dsimp only
          unfold strLitDefEqStepRFinal strLitDefEqStepRIdx
          rw [hstrE]
          by_cases hs : strLitSupportedIdx (mkTrieOfEnv env) 0 = true
          · (rw [if_pos hs] <;> try rw [if_pos hs])
            try dsimp only
            have hsc : (strLitToConstructorFO (md := md) s).constsResolve env = true := by
              rw [strLitToConstructorFO_eq]
              exact constsResolve_strLitToConstructor ((strLitSupportedIdx_eq hag).symm.trans hs) s
            rw [unfoldDefinitionFinal_eq hfa hsc, unfoldDefinitionIdx_eq hag]
            cases hu : unfoldDefinition env (strLitToConstructorFO s) with
            | some eStr' =>
              try dsimp only
              exact ih.defeq d true a eStr' ha (constsResolve_unfoldDefinition hwf hsc hu)
            | none =>
              try dsimp only
              cases hm : matchStringOfListFO a with
              | some x =>
                try dsimp only
                have hscL : (strLitToConstructorListNatFO (md := md) s).constsResolve env = true := by
                  simp only [strLitToConstructorFO, Expr.constsResolve, Bool.and_eq_true] at hsc
                  exact hsc.2
                have hx : x.constsResolve env = true := by
                  have haEq := matchStringOfListFO_eq_some hm
                  rw [haEq] at ha
                  simp only [Expr.constsResolve, Bool.and_eq_true] at ha
                  exact ha.2
                exact ih.defeq d true x _ hx hscL
              | none =>
                try dsimp only
                exact ih.stuckIrrel d a b ha hb
          · (rw [if_neg hs] <;> try rw [if_neg hs])
            try dsimp only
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
            cases hw : whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 0 e with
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
            cases hw : whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 (clampDepthFO d e) e with
            | error _ => (try simp only [hw] at hout); exact nomatch hout
            | ok o =>
              try dsimp only
              try simp only [hw] at hout
              split at hout
              · obtain rfl := SilentM.ok.inj hout; exact hwRes o (hwEq.trans hw)
              · exact nomatch hout
          · simp only [hreb, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨hwcEq, hwcRes⟩ := ih.whnfCore d false e he
            rw [hwcEq]
            cases hwc : whnfCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d false e with
            | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
            | ok e₁ =>
              try dsimp only
              have he₁ := hwcRes e₁ (hwcEq.trans hwc)
              have hnatStep : (if isNativeRedCandidate e₁ then reduceNatFinal fuel ctx d e₁ else .ok none) =
                  (if isNativeRedCandidate e₁ then
                    reduceNatFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d e₁
                  else .ok none) ∧
                  ∀ r, (if isNativeRedCandidate e₁ then reduceNatFinal fuel ctx d e₁ else .ok none) =
                    .ok (some r) → r.constsResolve env = true := by
                by_cases hcand : isNativeRedCandidate e₁ = true
                · (rw [if_pos hcand] <;> try rw [if_pos hcand]); exact ih.reduceNat d e₁ he₁
                · (rw [if_neg hcand] <;> try rw [if_neg hcand]); exact ⟨rfl, fun _ h => nomatch (SilentM.ok.inj h)⟩
              try dsimp only
              rw [hnatStep.1]
              cases hnr : (if isNativeRedCandidate e₁ then
                  reduceNatFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d e₁
                else .ok none) with
              | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
              | ok rn =>
                try dsimp only
                cases rn with
                | some e₂ =>
                  try dsimp only
                  have he₂ := hnatStep.2 e₂ (hnatStep.1.trans hnr)
                  by_cases hlit : exprIsLitFO e₂ = true
                  · (rw [if_pos hlit] <;> try rw [if_pos hlit])
                    exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact he₂⟩
                  · (rw [if_neg hlit] <;> try rw [if_neg hlit])
                    exact ih.whnf d e₂ he₂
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
                cases hi : inferIOFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d arg with
                | error _ => rfl
                | ok ta =>
                  try dsimp only
                  have hdomR := instantiateListClosedFO_constsResolve hsubsC 0 hty.1 hsubs
                  rw [ih.defeq d true ta _ (hiRes ta (hiEq.trans hi)) hdomR]
                  cases defeqFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true ta _ with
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
        cases hi : inferIOFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d b with
        | error _ => rfl
        | ok tb =>
          try dsimp only
          obtain ⟨hwEq, hwRes⟩ := ih.whnf d tb (hiRes tb (hiEq.trans hi))
          rw [hwEq]
          cases hw : whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d tb with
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
            rw [proofFastPairFinal_eq hfa hwf ha hb, classifyCtorPairFinal_eq hfa hwf ha hb]
            try dsimp only
            generalize (if r && !exprQuickPairFO a b then
              proofFastPairIdx (mkTrieOfEnv env) 0 a b else .slow) = piRes
            by_cases hy : proofFastIsYesFO piRes = true
            · (rw [if_pos hy] <;> try rw [if_pos hy])
            · (rw [if_neg hy] <;> try rw [if_neg hy])
              generalize (if proofFastIsNoFO piRes then false else r) = pi'
              cases (if Nat.beq d 0 then classifyCtorPairIdx (mkTrieOfEnv env) 0 a b else .neither) with
              | diffCtor => rfl
              | sameCtor => exact ih.defeqCore d pi' a b ha hb
              | rightCtor cB =>
                try dsimp only
                obtain ⟨hwEq, hwRes⟩ := ih.whnf 0 a ha
                rw [hwEq]
                cases hw : whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 0 a with
                | error _ => rfl
                | ok w =>
                  try dsimp only
                  have hwR := hwRes w (hwEq.trans hw)
                  by_cases hwb : exprEqFO w b = true
                  · (rw [if_pos hwb] <;> try rw [if_pos hwb])
                  · (rw [if_neg hwb] <;> try rw [if_neg hwb])
                    rw [closedCtorHeadFinal_eq hfa hwf hwR]
                    cases closedCtorHeadIdx (mkTrieOfEnv env) 0 w with
                    | none => exact ih.defeqCore 0 pi' w b hwR hb
                    | some cW =>
                      try dsimp only
                      by_cases hck : keyEqFO cW cB = true
                      · (rw [if_pos hck] <;> try rw [if_pos hck])
                        exact ih.defeqCore 0 pi' w b hwR hb
                      · (rw [if_neg hck] <;> try rw [if_neg hck])
              | leftCtor cA =>
                try dsimp only
                obtain ⟨hwEq, hwRes⟩ := ih.whnf 0 b hb
                rw [hwEq]
                cases hw : whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 0 b with
                | error _ => rfl
                | ok w =>
                  try dsimp only
                  have hwR := hwRes w (hwEq.trans hw)
                  by_cases haw : exprEqFO a w = true
                  · (rw [if_pos haw] <;> try rw [if_pos haw])
                  · (rw [if_neg haw] <;> try rw [if_neg haw])
                    rw [closedCtorHeadFinal_eq hfa hwf hwR]
                    cases closedCtorHeadIdx (mkTrieOfEnv env) 0 w with
                    | none => exact ih.defeqCore 0 pi' a w ha hwR
                    | some cW =>
                      try dsimp only
                      by_cases hck : keyEqFO cA cW = true
                      · (rw [if_pos hck] <;> try rw [if_pos hck])
                        exact ih.defeqCore 0 pi' a w ha hwR
                      · (rw [if_neg hck] <;> try rw [if_neg hck])
              | neither =>
                try dsimp only
                have hstepA : (if exprNeedsWhnfCoreFO a then whnfCoreFinal fuel ctx d true a else .ok a) =
                    (if exprNeedsWhnfCoreFO a then whnfCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true a else .ok a) ∧
                    ∀ a', (if exprNeedsWhnfCoreFO a then whnfCoreFinal fuel ctx d true a else .ok a) = .ok a' →
                      a'.constsResolve env = true := by
                  by_cases hn : exprNeedsWhnfCoreFO a = true
                  · (rw [if_pos hn] <;> try rw [if_pos hn]); exact ih.whnfCore d true a ha
                  · (rw [if_neg hn] <;> try rw [if_neg hn])
                    exact ⟨rfl, fun a' h' => by obtain rfl := SilentM.ok.inj h'; exact ha⟩
                rw [hstepA.1]
                cases hwa : (if exprNeedsWhnfCoreFO a then whnfCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true a else .ok a) with
                | error _ => rfl
                | ok a' =>
                  try dsimp only
                  have ha'R := hstepA.2 a' (hstepA.1.trans hwa)
                  have hstepB : (if exprNeedsWhnfCoreFO b then whnfCoreFinal fuel ctx d true b else .ok b) =
                      (if exprNeedsWhnfCoreFO b then whnfCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true b else .ok b) ∧
                      ∀ b', (if exprNeedsWhnfCoreFO b then whnfCoreFinal fuel ctx d true b else .ok b) = .ok b' →
                        b'.constsResolve env = true := by
                    by_cases hn : exprNeedsWhnfCoreFO b = true
                    · (rw [if_pos hn] <;> try rw [if_pos hn]); exact ih.whnfCore d true b hb
                    · (rw [if_neg hn] <;> try rw [if_neg hn])
                      exact ⟨rfl, fun b' h' => by obtain rfl := SilentM.ok.inj h'; exact hb⟩
                  rw [hstepB.1]
                  cases hwb : (if exprNeedsWhnfCoreFO b then whnfCoreFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true b else .ok b) with
                  | error _ => rfl
                  | ok b' =>
                    try dsimp only
                    exact ih.defeqCore d pi' a' b' ha'R (hstepB.2 b' (hstepB.1.trans hwb))
      whnfBetaSpine := fun d cheap fn subsRev args hfn hsubsC hsubs hargs => by
        unfold whnfBetaSpineFinal whnfBetaSpineFastP
        cases args with
        | nil =>
          have he' := instantiateListClosedFO_constsResolve hsubsC 0 hfn hsubs
          try dsimp only
          cases exprAsLam? (instantiateListClosedFO fn subsRev 0) with
          | some _ => exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact he'⟩
          | none => exact ih.whnfCore d cheap _ he'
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
                exact ih.whnfBetaSpine d cheap body (arg :: subsRev) rest hfn.2 hsc' hs' hrest
              · (rw [if_neg hnev] <;> try rw [if_neg hnev])
                obtain ⟨hiEq, hiRes⟩ := ih.inferIO d arg harg
                rw [hiEq]
                cases hi : inferIOFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d arg with
                | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                | ok ta =>
                  try dsimp only
                  have htySub := instantiateListClosedFO_constsResolve hsubsC 0 hfn.1 hsubs
                  rw [ih.defeq d true ta _ (hiRes ta (hiEq.trans hi)) htySub]
                  cases defeqFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true ta _ with
                  | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                  | ok okd =>
                    try dsimp only
                    cases okd with
                    | true => exact ih.whnfBetaSpine d cheap body (arg :: subsRev) rest hfn.2 hsc' hs' hrest
                    | false => exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hmkRes⟩
            · (rw [if_neg haC] <;> try rw [if_neg haC])
              exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hmkRes⟩
          | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | forallE _ _ _ | letE _ _ _ _
          | lit _ | proj _ _ _ =>
            dsimp only [exprAsLam?]
            exact ih.whnfCore d cheap _ hmkRes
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
                cases hi : inferIOFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d arg with
                | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                | ok ta =>
                  try dsimp only
                  have hdomSub := instantiateListClosedFO_constsResolve hsubsC 0 hfnTy.1 hsubs
                  rw [ih.defeq d true ta _ (hiRes ta (hiEq.trans hi)) hdomSub]
                  cases defeqFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true ta _ with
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
              cases hw : whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d _ with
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
                    cases hi : inferIOFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d arg with
                    | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                    | ok ta =>
                      try dsimp only
                      rw [ih.defeq d true ta dom (hiRes ta (hiEq.trans hi)) hwty.1]
                      cases defeqFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true ta dom with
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
          cases ht : inferIOFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d _ with
          | error _ => rfl
          | ok sty =>
            try dsimp only
            obtain ⟨hwtEq, _⟩ := ih.whnf d sty (htRes sty (htEq.trans ht))
            rw [hwtEq]
            cases whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d sty with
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
          cases hb : inferIOFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d _ with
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
              cases hr : inferIOLamTeleFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 baseDepth (k + 1) body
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
            cases hbt : inferIOFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 (baseDepth + k + 1) _ with
            | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
            | ok bt =>
              try dsimp only
              have hbtR := hbtRes bt (hbtEq.trans hbt)
              rw [typeSortPWFinal_eq hfa hbtR, typeSortPWIdx_eq hag]
              cases typeSortPW env.find? bt with
              | some pw =>
                try dsimp only
                by_cases hpw : pwEqFO pw mb.pw = true
                · (rw [if_pos hpw] <;> try rw [if_pos hpw])
                  refine ⟨by close_at0, fun out hout => ?_⟩
                  obtain rfl := SilentM.ok.inj hout
                  simp only [Expr.constsResolve, Bool.and_eq_true, abstractRangeFO_eq]
                  exact ⟨he.1, constsResolve_abstractRange baseDepth (k + 1) bt 0 hbtR⟩
                · (rw [if_neg hpw] <;> try rw [if_neg hpw]); exact ⟨rfl, fun _ h => nomatch h⟩
              | none =>
                try dsimp only
                obtain ⟨hbttEq, hbttRes⟩ := ih.inferIO (baseDepth + k + 1) bt hbtR
                rw [hbttEq]
                cases hbtt : inferIOFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 (baseDepth + k + 1) bt with
                | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                | ok btt =>
                  try dsimp only
                  obtain ⟨hwbEq, _⟩ := ih.whnf (baseDepth + k + 1) btt (hbttRes btt (hbttEq.trans hbtt))
                  rw [hwbEq]
                  cases whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 (baseDepth + k + 1) btt with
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
            have hdom : (if exprEqFO bp.ty₁ bp.ty₂ then SilentM.ok true
                else defeqFinal fuel ctx d true (instantiateListClosedFO bp.ty₁ fvsRev 0)
                  (instantiateListClosedFO bp.ty₂ fvsRev 0)) =
                (if exprEqFO bp.ty₁ bp.ty₂ then SilentM.ok true
                else defeqFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true (instantiateListClosedFO bp.ty₁ fvsRev 0)
                  (instantiateListClosedFO bp.ty₂ fvsRev 0)) := by
              by_cases hteq : exprEqFO bp.ty₁ bp.ty₂ = true
              · (rw [if_pos hteq] <;> try rw [if_pos hteq])
              · (rw [if_neg hteq] <;> try rw [if_neg hteq])
                exact ih.defeq d true _ _ hty₁' hty₂'
            try dsimp only
            rw [hdom]
            cases (if exprEqFO bp.ty₁ bp.ty₂ then SilentM.ok true
                else defeqFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true (instantiateListClosedFO bp.ty₁ fvsRev 0)
                  (instantiateListClosedFO bp.ty₂ fvsRev 0)) with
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
    inferFinal fuel ctx d e = inferFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d e ∧
    ∀ ty, inferFinal fuel ctx d e = .ok ty → ty.constsResolve env = true
  inferAppSpine : ∀ d fnTy subsRev args,
    fnTy.constsResolve env = true →
    allBVarClosedFO subsRev = true →
    (∀ s ∈ subsRev, s.constsResolve env = true) →
    (∀ a ∈ args, a.constsResolve env = true) →
    inferAppSpineFinal fuel ctx d fnTy subsRev args =
      inferAppSpineFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d fnTy subsRev args ∧
    ∀ out, inferAppSpineFinal fuel ctx d fnTy subsRev args = .ok out → out.constsResolve env = true
  inferForallTele : ∀ d e fvsRev,
    e.constsResolve env = true →
    allBVarClosedFO fvsRev = true →
    (∀ s ∈ fvsRev, s.constsResolve env = true) →
    inferForallTeleFinal fuel ctx d e fvsRev =
      inferForallTeleFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d e fvsRev
  inferLamTele : ∀ baseDepth k e fvsRev,
    e.constsResolve env = true →
    allBVarClosedFO fvsRev = true →
    (∀ s ∈ fvsRev, s.constsResolve env = true) →
    inferLamTeleFinal fuel ctx baseDepth k e fvsRev =
      inferLamTeleFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 baseDepth k e fvsRev ∧
    ∀ out, inferLamTeleFinal fuel ctx baseDepth k e fvsRev = .ok out → out.constsResolve env = true

private theorem inferFinal_sim {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env) :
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
            cases hi : inferFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 (clampDepthFO d (.app f a)) (.app f a) with
            | error _ => (try simp only [hi] at hout); exact nomatch hout
            | ok o =>
              try dsimp only
              try simp only [hi] at hout
              split at hout
              · obtain rfl := SilentM.ok.inj hout; exact hiRes o (hiEq.trans hi)
              · exact nomatch hout
          · simp only [hreb, Bool.false_eq_true, ↓reduceIte]; try dsimp only
            have hsp := collectAppSpineRev_eq (.app f a)
            have hfnRes : (collectAppSpineRev (.app f a)).fn.constsResolve env = true := by
              rw [hsp.1]; exact constsResolve_getAppFn he
            have hargsRes : ∀ x ∈ listRevFast (collectAppSpineRev (.app f a)).argsRev, x.constsResolve env = true := by
              rw [listRevFast_eq, hsp.2, List.reverse_reverse]; exact constsResolve_getAppArgs he
            obtain ⟨hiEq, hiRes⟩ := ih.infer d _ hfnRes
            rw [hiEq]
            cases hi : inferFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d _ with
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
            cases hi : inferFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 (clampDepthFO d (.forallE ty body mb)) (.forallE ty body mb) with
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
            cases ht : inferFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d ty with
            | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
            | ok sty =>
              try dsimp only
              obtain ⟨hwtEq, _⟩ := hc.whnf d sty (htRes sty (htEq.trans ht))
              rw [hwtEq]
              cases whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d sty with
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
                  cases hft : inferForallTeleFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 (d + 1) body [Expr.fvar d ty] with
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
            cases hi : inferFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 (clampDepthWithFO d (exprMetaFO (.lam ty body mb)).fvarBound (.lam ty body mb)) (.lam ty body mb) with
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
              cases ht : inferFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d ty with
              | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
              | ok sty =>
                try dsimp only
                obtain ⟨hwtEq, _⟩ := hc.whnf d sty (htRes sty (htEq.trans ht))
                rw [hwtEq]
                cases whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d sty with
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
                    cases hb : inferFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 (d + 1) _ with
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
                        rw [typeSortPWFinal_eq hfa hbtRes, typeSortPWIdx_eq hag]
                        cases typeSortPW env.find? bt with
                        | some pw =>
                          try dsimp only
                          by_cases hpw : pwEqFO pw mb.pw = true
                          · (rw [if_pos hpw] <;> try rw [if_pos hpw])
                            exact ⟨rfl, fun out h => by obtain rfl := SilentM.ok.inj h; exact hresF⟩
                          · (rw [if_neg hpw] <;> try rw [if_neg hpw]); exact ⟨rfl, fun _ h => nomatch h⟩
                        | none =>
                          try dsimp only
                          obtain ⟨hbttEq, hbttRes⟩ := hc.inferIO (d + 1) bt hbtRes
                          rw [hbttEq]
                          cases hbtt : inferIOFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 (d + 1) bt with
                          | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                          | ok btt =>
                            try dsimp only
                            obtain ⟨hwbEq, _⟩ := hc.whnf (d + 1) btt (hbttRes btt (hbttEq.trans hbtt))
                            rw [hwbEq]
                            cases whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 (d + 1) btt with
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
            cases hi : inferFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 (clampDepthFO d (.proj sn i sub)) (.proj sn i sub) with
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
            cases hi : inferFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d sub with
            | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
            | ok ty =>
              try dsimp only
              obtain ⟨hwEq, hwRes⟩ := hc.whnf d ty (hiRes ty (hiEq.trans hi))
              rw [hwEq]
              cases hw : whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d ty with
              | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
              | ok wt =>
                try dsimp only
                have hwtRes := hwRes wt (hwEq.trans hw)
                have hsp := collectAppSpineRev_eq wt
                have hfnRes : (collectAppSpineRev wt).fn.constsResolve env = true := by
                  rw [hsp.1]; exact constsResolve_getAppFn hwtRes
                have hargsRes : ∀ x ∈ wt.getAppArgs, x.constsResolve env = true :=
                  constsResolve_getAppArgs hwtRes
                try dsimp only
                cases hfn : (collectAppSpineRev wt).fn with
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
                        Nat.beq (collectAppSpineRev wt).argsRev.length entry.numParams &&
                        Nat.beq us.length entry.levelParams.length &&
                        entry.fireOkPure us) = true
                    · (rw [if_pos hcond] <;> try rw [if_pos hcond])
                      refine ⟨by close_at0, fun out hout => ?_⟩
                      cases hpe : projEntryTypeAtClosedRevFO? entry us (collectAppSpineRev wt).argsRev sub with
                      | none => (try simp only [hpe] at hout); exact nomatch hout
                      | some r =>
                        try dsimp only
                        try simp only [hpe] at hout
                        obtain rfl := SilentM.ok.inj hout
                        rw [hsp.2] at hpe
                        rw [projEntryTypeAtClosedRevFO?_eq_some hpe]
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
              cases hi : inferFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d arg with
              | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
              | ok ta =>
                try dsimp only
                have hdomSub := instantiateListClosedFO_constsResolve hsubsC 0 hfnTy.1 hsubs
                rw [hc.defeq d true ta _ (hiRes ta (hiEq.trans hi)) hdomSub]
                cases defeqFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true ta _ with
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
              cases hw : whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d _ with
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
                  cases hi : inferFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d arg with
                  | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                  | ok ta =>
                    try dsimp only
                    rw [hc.defeq d true ta dom (hiRes ta (hiEq.trans hi)) hwty.1]
                    cases defeqFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true ta dom with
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
          cases ht : inferFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d _ with
          | error _ => rfl
          | ok sty =>
            try dsimp only
            obtain ⟨hwtEq, _⟩ := hc.whnf d sty (htRes sty (htEq.trans ht))
            rw [hwtEq]
            cases whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d sty with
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
          cases hb : inferFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d _ with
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
          cases ht : inferFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 (baseDepth + k) _ with
          | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
          | ok sty =>
            try dsimp only
            obtain ⟨hwtEq, _⟩ := hc.whnf (baseDepth + k) sty (htRes sty (htEq.trans ht))
            rw [hwtEq]
            cases whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 (baseDepth + k) sty with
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
                    cases hr : inferLamTeleFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 baseDepth (k + 1) body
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
                  cases hbt : inferFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 (baseDepth + k + 1) _ with
                  | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                  | ok bt =>
                    try dsimp only
                    have hbtR := hbtRes bt (hbtEq.trans hbt)
                    rw [typeSortPWFinal_eq hfa hbtR, typeSortPWIdx_eq hag]
                    cases typeSortPW env.find? bt with
                    | some pw =>
                      try dsimp only
                      by_cases hpw : pwEqFO pw mb.pw = true
                      · (rw [if_pos hpw] <;> try rw [if_pos hpw])
                        refine ⟨by close_at0, fun out hout => ?_⟩
                        obtain rfl := SilentM.ok.inj hout
                        simp only [Expr.constsResolve, Bool.and_eq_true, abstractRangeFO_eq]
                        exact ⟨he.1, constsResolve_abstractRange baseDepth (k + 1) bt 0 hbtR⟩
                      · (rw [if_neg hpw] <;> try rw [if_neg hpw]); exact ⟨rfl, fun _ h => nomatch h⟩
                    | none =>
                      try dsimp only
                      obtain ⟨hbttEq, hbttRes⟩ := hc.inferIO (baseDepth + k + 1) bt hbtR
                      rw [hbttEq]
                      cases hbtt : inferIOFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 (baseDepth + k + 1) bt with
                      | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                      | ok btt =>
                        try dsimp only
                        obtain ⟨hwbEq, _⟩ := hc.whnf (baseDepth + k + 1) btt (hbttRes btt (hbttEq.trans hbtt))
                        rw [hwbEq]
                        cases whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 (baseDepth + k + 1) btt with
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
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env) :
    ∀ (fuel : Nat) (pre : Bool) (d : Nat) (e : Expr md),
      e.constsResolve env = true →
      annotateFinal fuel ctx pre d e = annotateFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 pre d e ∧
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
      by_cases hsk : (pre && !(exprMetaFO (.app f a)).hasLet &&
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
          cases ha : annotateFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 pre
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
          cases hf' : annotateFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 pre d f with
          | error _ => (try simp only [hf'] at h); exact nomatch h
          | ok f' =>
            try dsimp only
            try simp only [hf'] at h
            cases ha' : annotateFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 pre d a with
            | error _ => (try simp only [ha'] at h); exact nomatch h
            | ok a' =>
              try dsimp only
              try simp only [ha'] at h
              obtain rfl := SilentM.ok.inj h
              simp only [Expr.constsResolve, Bool.and_eq_true]
              exact ⟨hfRes f' (hfEq.trans hf'), haRes a' (haEq.trans ha')⟩
    | forallE ty body mb =>
      try dsimp only
      by_cases hsk : (pre && !(exprMetaFO (.forallE ty body mb)).hasLet &&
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
          cases ha : annotateFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 pre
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
          cases ht' : annotateFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 pre d ty with
          | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
          | ok ty' =>
            try dsimp only
            have hty'R := htRes ty' (htEq.trans ht')
            have hbIn : (instantiate1FO body (.fvar d ty') 0).constsResolve env = true := by
              rw [instantiate1FO_eq]; exact Expr.constsResolve_instantiate1_gen (v := .fvar d ty') hty'R 0 he.2
            obtain ⟨hbEq, hbRes⟩ := annotateFinal_sim hfa hwf hrc hnop fuel pre (d + 1) _ hbIn
            rw [hbEq]
            cases hb' : annotateFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 pre (d + 1) _ with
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
                  cases hsb : inferIOFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 (d + 1) body' with
                  | error _ => (try dsimp only); exact ⟨rfl, fun _ h => nomatch h⟩
                  | ok sb =>
                    try dsimp only
                    rw [(hc.whnf (d + 1) sb (hsbRes sb (hsbEq.trans hsb))).1]
                    cases whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 (d + 1) sb with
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
      by_cases hsk : (pre && !(exprMetaFO (.lam ty body mb)).hasLet &&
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
          cases ha : annotateFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 pre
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
          cases ht' : annotateFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 pre d ty with
          | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
          | ok ty' =>
            try dsimp only
            have hty'R := htRes ty' (htEq.trans ht')
            have hbIn : (instantiate1FO body (.fvar d ty') 0).constsResolve env = true := by
              rw [instantiate1FO_eq]; exact Expr.constsResolve_instantiate1_gen (v := .fvar d ty') hty'R 0 he.2
            obtain ⟨hbEq, hbRes⟩ := annotateFinal_sim hfa hwf hrc hnop fuel pre (d + 1) _ hbIn
            rw [hbEq]
            cases hb' : annotateFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 pre (d + 1) _ with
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
                  cases hbt : inferIOFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 (d + 1) body' with
                  | error _ => (try dsimp only); exact ⟨rfl, fun _ h => nomatch h⟩
                  | ok bt =>
                    try dsimp only
                    obtain ⟨hbttEq, hbttRes⟩ := hc.inferIO (d + 1) bt (hbtRes bt (hbtEq.trans hbt))
                    rw [hbttEq]
                    cases hbtt : inferIOFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 (d + 1) bt with
                    | error _ => (try dsimp only); exact ⟨rfl, fun _ h => nomatch h⟩
                    | ok btt =>
                      try dsimp only
                      rw [(hc.whnf (d + 1) btt (hbttRes btt (hbttEq.trans hbtt))).1]
                      cases whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 (d + 1) btt with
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
        cases ha : annotateFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 pre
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
        cases ht' : annotateFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 pre d ty with
        | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
        | ok ty' =>
          try dsimp only
          have hty'R := htRes ty' (htEq.trans ht')
          obtain ⟨hityEq, hityRes⟩ := hi.infer d ty' hty'R
          rw [hityEq]
          cases hity : inferFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d ty' with
          | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
          | ok sty =>
            try dsimp only
            obtain ⟨hwsEq, _⟩ := hc.whnf d sty (hityRes sty (hityEq.trans hity))
            rw [hwsEq]
            cases whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d sty with
            | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
            | ok w =>
              try dsimp only
              cases exprAsSort? w with
              | none => exact ⟨rfl, fun _ h => nomatch h⟩
              | some _ =>
                try dsimp only
                obtain ⟨hvEq, hvRes⟩ := annotateFinal_sim hfa hwf hrc hnop fuel pre d v he.1.2
                rw [hvEq]
                cases hv' : annotateFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 pre d v with
                | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                | ok v' =>
                  try dsimp only
                  have hv'R := hvRes v' (hvEq.trans hv')
                  obtain ⟨hivEq, hivRes⟩ := hi.infer d v' hv'R
                  rw [hivEq]
                  cases hiv : inferFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d v' with
                  | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                  | ok tv =>
                    try dsimp only
                    rw [hc.defeq d true tv ty' (hivRes tv (hivEq.trans hiv)) hty'R]
                    cases defeqFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d true tv ty' with
                    | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
                    | ok ok =>
                      try dsimp only
                      cases ok with
                      | false => exact ⟨rfl, fun _ h => nomatch h⟩
                      | true =>
                        try dsimp only
                        have hbvR : (instantiate1FO b v' 0).constsResolve env = true := by
                          rw [instantiate1FO_eq]; exact Expr.constsResolve_instantiate1_gen hv'R 0 he.2
                        exact annotateFinal_sim hfa hwf hrc hnop fuel pre d _ hbvR
    | proj sn i pe =>
      try dsimp only
      by_cases hsk : (pre && !(exprMetaFO (.proj sn i pe)).hasLet &&
          Nat.beq (exprMetaFO (.proj sn i pe)).bvarBound 0 &&
          Nat.ble (exprMetaFO (.proj sn i pe)).fvarBound d) = true
      · simp only [hsk, ↓reduceIte]
        exact ⟨trivial, fun e' h => by obtain rfl := SilentM.ok.inj h; exact he⟩
      · simp only [hsk, Bool.false_eq_true, ↓reduceIte]
        try dsimp only
        by_cases hreb : Nat.blt (clampDepthWithFO d (exprMetaFO (.proj sn i pe)).fvarBound (.proj sn i pe)) d = true
        · simp only [hreb, ↓reduceIte]
          obtain ⟨haEq, haRes⟩ := annotateFinal_sim hfa hwf hrc hnop fuel pre
            (clampDepthWithFO d (exprMetaFO (.proj sn i pe)).fvarBound (.proj sn i pe)) (.proj sn i pe) he
          rw [haEq]
          refine ⟨by close_at0, fun e' h => ?_⟩
          cases ha : annotateFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 pre
              (clampDepthWithFO d (exprMetaFO (.proj sn i pe)).fvarBound (.proj sn i pe)) (.proj sn i pe) with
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
          cases hpe' : annotateFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 pre d pe with
          | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
          | ok pe' =>
            try dsimp only
            have hpe'R := hpeRes pe' (hpeEq.trans hpe')
            obtain ⟨hiEq, hiRes⟩ := hc.inferIO d pe' hpe'R
            rw [hiEq]
            cases hi' : inferIOFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d pe' with
            | error _ => exact ⟨rfl, fun _ h => nomatch h⟩
            | ok tpe =>
              try dsimp only
              obtain ⟨hwEq, hwRes⟩ := hc.whnf d tpe (hiRes tpe (hiEq.trans hi'))
              rw [hwEq]
              cases hw : whnfFastP ctx.effectivePrim fuel (mkTrieOfEnv env) 0 d tpe with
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

private theorem primEnableValid_toEffective {env : Env md} {ctx : FinalEnv md}
    (hprim : PrimEnableValid ctx.prim env) : PrimEnableValid ctx.effectivePrim env :=
  ⟨hprim.1, hprim.2.1, hprim.2.2⟩

theorem whnfCoreFinal_sound_natOpt {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    (hprim : PrimEnableValid ctx.prim env)
    {fuel d : Nat} {cheap : Bool} {e out : Expr md} (he : e.constsResolve env = true)
    (h : whnfCoreFinal fuel ctx d cheap e = .ok out) :
    Rules.Red env d e out ∧ out.constsResolve env = true := by
  obtain ⟨heq, hres⟩ := (coreFinal_sim hfa hwf hrc hnop fuel).whnfCore d cheap e he
  have hresOut := hres out h
  rw [heq] at h
  exact ⟨whnfCoreFast_soundP (mkTrieOfEnv_agree env) (StoreClosed.of_envWF hwf)
    (primEnableValid_toEffective hprim) h, hresOut⟩

theorem whnfCoreFinal_sound {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValid ctx.prim env)
    {fuel d : Nat} {cheap : Bool} {e out : Expr md} (he : e.constsResolve env = true)
    (h : whnfCoreFinal fuel ctx d cheap e = .ok out) :
    Rules.Red env d e out ∧ out.constsResolve env = true :=
  whnfCoreFinal_sound_natOpt hfa hwf hrc (fun _ => hnop) hprim he h

theorem whnfFinal_sound_natOpt {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    (hprim : PrimEnableValid ctx.prim env)
    {fuel d : Nat} {e out : Expr md} (he : e.constsResolve env = true)
    (h : whnfFinal fuel ctx d e = .ok out) :
    Rules.Red env d e out ∧ out.constsResolve env = true := by
  obtain ⟨heq, hres⟩ := (coreFinal_sim hfa hwf hrc hnop fuel).whnf d e he
  have hresOut := hres out h
  rw [heq] at h
  exact ⟨whnfFast_soundP (mkTrieOfEnv_agree env) (StoreClosed.of_envWF hwf)
    (primEnableValid_toEffective hprim) h, hresOut⟩

theorem whnfFinal_sound {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValid ctx.prim env)
    {fuel d : Nat} {e out : Expr md} (he : e.constsResolve env = true)
    (h : whnfFinal fuel ctx d e = .ok out) :
    Rules.Red env d e out ∧ out.constsResolve env = true :=
  whnfFinal_sound_natOpt hfa hwf hrc (fun _ => hnop) hprim he h

theorem inferIOFinal_sound_natOpt {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    (hprim : PrimEnableValid ctx.prim env)
    {fuel d : Nat} {e ty : Expr md} (he : e.constsResolve env = true)
    (h : inferIOFinal fuel ctx d e = .ok ty) :
    Rules.Infer env .io d e ty ∧ ty.constsResolve env = true := by
  obtain ⟨heq, hres⟩ := (coreFinal_sim hfa hwf hrc hnop fuel).inferIO d e he
  have hresTy := hres ty h
  rw [heq] at h
  exact ⟨inferIOFast_soundP (mkTrieOfEnv_agree env) (StoreClosed.of_envWF hwf)
    (primEnableValid_toEffective hprim) h, hresTy⟩

theorem inferIOFinal_sound {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValid ctx.prim env)
    {fuel d : Nat} {e ty : Expr md} (he : e.constsResolve env = true)
    (h : inferIOFinal fuel ctx d e = .ok ty) :
    Rules.Infer env .io d e ty ∧ ty.constsResolve env = true :=
  inferIOFinal_sound_natOpt hfa hwf hrc (fun _ => hnop) hprim he h

theorem inferFinal_sound_natOpt {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    (hprim : PrimEnableValid ctx.prim env)
    {fuel d : Nat} {e ty : Expr md} (he : e.constsResolve env = true)
    (h : inferFinal fuel ctx d e = .ok ty) :
    Rules.Infer env .full d e ty ∧ ty.constsResolve env = true := by
  obtain ⟨heq, hres⟩ := (inferFinal_sim hfa hwf hrc hnop fuel).infer d e he
  have hresTy := hres ty h
  rw [heq] at h
  exact ⟨inferFast_soundP (mkTrieOfEnv_agree env) (StoreClosed.of_envWF hwf)
    (primEnableValid_toEffective hprim) h, hresTy⟩

theorem inferFinal_sound {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValid ctx.prim env)
    {fuel d : Nat} {e ty : Expr md} (he : e.constsResolve env = true)
    (h : inferFinal fuel ctx d e = .ok ty) :
    Rules.Infer env .full d e ty ∧ ty.constsResolve env = true :=
  inferFinal_sound_natOpt hfa hwf hrc (fun _ => hnop) hprim he h

theorem isDefEqFinal_sound_natOpt {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    (hprim : PrimEnableValid ctx.prim env)
    {fuel d : Nat} {a b : Expr md}
    (ha : a.constsResolve env = true) (hb : b.constsResolve env = true)
    (h : isDefEqFinal fuel ctx d a b = .ok true) :
    Rules.DefEq env d a b := by
  have heq := (coreFinal_sim hfa hwf hrc hnop fuel).defeq d true a b ha hb
  unfold isDefEqFinal at h
  rw [heq] at h
  exact defeqFast_soundP (mkTrieOfEnv_agree env) (StoreClosed.of_envWF hwf)
    (primEnableValid_toEffective hprim) h

theorem isDefEqFinal_sound {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValid ctx.prim env)
    {fuel d : Nat} {a b : Expr md}
    (ha : a.constsResolve env = true) (hb : b.constsResolve env = true)
    (h : isDefEqFinal fuel ctx d a b = .ok true) :
    Rules.DefEq env d a b :=
  isDefEqFinal_sound_natOpt hfa hwf hrc (fun _ => hnop) hprim ha hb h

theorem ensureSortFinal_sound_natOpt {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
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
      exact (whnfFinal_sound_natOpt hfa hwf hrc hnop hprim he hw).1
    | bvar _ | fvar _ _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => dsimp only [exprAsSort?] at h; exact nomatch h

theorem ensureSortFinal_sound {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValid ctx.prim env)
    {fuel d : Nat} {e : Expr md} {u : Level} (he : e.constsResolve env = true)
    (h : ensureSortFinal fuel ctx d e = .ok u) :
    Rules.Red env d e (.sort u) :=
  ensureSortFinal_sound_natOpt hfa hwf hrc (fun _ => hnop) hprim he h

theorem annotateFinal_sound_natOpt {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    {fuel : Nat} {pre : Bool} {d : Nat} {e e' : Expr md}
    (he : e.constsResolve env = true)
    (h : annotateFinal fuel ctx pre d e = .ok e') :
    Rules.Annot d e e' ∧ e'.constsResolve env = true := by
  obtain ⟨heq, hres⟩ := annotateFinal_sim hfa hwf hrc hnop fuel pre d e he
  have hresE' := hres e' h
  rw [heq] at h
  exact ⟨annotateFast_soundP (mkTrieOfEnv_agree env) (StoreClosed.of_envWF hwf) h, hresE'⟩

theorem annotateFinal_sound {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    {fuel : Nat} {pre : Bool} {d : Nat} {e e' : Expr md}
    (he : e.constsResolve env = true)
    (h : annotateFinal fuel ctx pre d e = .ok e') :
    Rules.Annot d e e' ∧ e'.constsResolve env = true :=
  annotateFinal_sound_natOpt hfa hwf hrc (fun _ => hnop) he h

/-! ## Part 4: Kernel-checked behavioral positive & negative controls for stuck-proj and cheap-proj -/

section ProjControls

@[expose] def projCtrlKey (n : Nat) : Key .source := .id (.num .anonymous n)

@[expose] def projCtrlTyK : Key .source := projCtrlKey 0
@[expose] def projCtrlAK : Key .source := projCtrlKey 1
@[expose] def projCtrlBK : Key .source := projCtrlKey 2
@[expose] def projCtrlPairK : Key .source := projCtrlKey 3
@[expose] def projCtrlMkK : Key .source := projCtrlKey 4
@[expose] def projCtrlOpaquePairK : Key .source := projCtrlKey 5
@[expose] def projCtrlWrapK : Key .source := projCtrlKey 6
@[expose] def projCtrlIdK : Key .source := projCtrlKey 7
@[expose] def projCtrlBigK : Key .source := projCtrlKey 8
@[expose] def projCtrlSpinK : Key .source := projCtrlKey 9
@[expose] def projCtrlPK : Key .source := projCtrlKey 10
@[expose] def projCtrlQK : Key .source := projCtrlKey 11
@[expose] def projCtrlQDiffK : Key .source := projCtrlKey 12
@[expose] def projCtrlLoopTK : Key .source := projCtrlKey 13
@[expose] def projCtrlBoxLoopK : Key .source := projCtrlKey 14

@[expose] def projCtrlTyE : Expr .source := .const projCtrlTyK []
@[expose] def projCtrlPairE : Expr .source := .const projCtrlPairK []
@[expose] def projCtrlAE : Expr .source := .const projCtrlAK []
@[expose] def projCtrlBE : Expr .source := .const projCtrlBK []

@[expose] def projCtrlTyToPair : Expr .source :=
  .forallE projCtrlTyE projCtrlPairE BinderMeta.leanNever

@[expose] def projCtrlTyToTy : Expr .source :=
  .forallE projCtrlTyE projCtrlTyE BinderMeta.leanNever

@[expose] def projCtrlMkTy : Expr .source :=
  .forallE projCtrlTyE (.forallE projCtrlTyE projCtrlPairE BinderMeta.leanNever) BinderMeta.leanNever

@[expose] def projCtrlDecls : List (ConstantInfo .source) :=
  [ .axiomInfo ⟨projCtrlTyK, [], .sort (.succ .zero)⟩
  , .axiomInfo ⟨projCtrlAK, [], projCtrlTyE⟩
  , .axiomInfo ⟨projCtrlBK, [], projCtrlTyE⟩
  , .indInfo ⟨projCtrlPairK, [], .sort (.succ .zero)⟩ {}
  , .ctorInfo ⟨projCtrlMkK, [], projCtrlMkTy⟩ 0 2
  , .projInfo
      { structName := projCtrlPairK
        levelParams := []
        numParams := 0
        ctor := projCtrlMkK
        numFields := 2
        structSort := .succ .zero
        bodies := #[projCtrlTyE, projCtrlTyE]
        guards := [.succ .zero, .succ .zero]
        off := 0 }
  , .axiomInfo ⟨projCtrlOpaquePairK, [], projCtrlTyToPair⟩
  , .defnInfo ⟨projCtrlWrapK, [], projCtrlTyToPair⟩
      (.lam projCtrlTyE (.app (.const projCtrlOpaquePairK []) (.bvar 0)) BinderMeta.leanNever)
      (.regular 1)
  , .defnInfo ⟨projCtrlIdK, [], projCtrlTyToTy⟩
      (.lam projCtrlTyE (.bvar 0) BinderMeta.leanNever)
      (.regular 1)
  , .defnInfo ⟨projCtrlBigK, [], projCtrlTyToPair⟩
      (.lam projCtrlTyE (.app (.const projCtrlBigK []) (.bvar 0)) BinderMeta.leanNever)
      (.regular 1)
  , .defnInfo ⟨projCtrlSpinK, [], projCtrlTyToTy⟩
      (.lam projCtrlTyE (.app (.const projCtrlSpinK []) (.bvar 0)) BinderMeta.leanNever)
      (.regular 1)
  , .defnInfo ⟨projCtrlPK, [], projCtrlTyToPair⟩
      (.lam projCtrlTyE (.app (.app (.const projCtrlMkK []) projCtrlAE) (.bvar 0)) BinderMeta.leanNever)
      (.regular 1)
  , .defnInfo ⟨projCtrlQK, [], projCtrlTyToPair⟩
      (.lam projCtrlTyE (.app (.app (.const projCtrlMkK []) projCtrlAE) (.bvar 0)) BinderMeta.leanNever)
      (.regular 1)
  , .defnInfo ⟨projCtrlQDiffK, [], projCtrlTyToPair⟩
      (.lam projCtrlTyE (.app (.app (.const projCtrlMkK []) projCtrlBE) (.bvar 0)) BinderMeta.leanNever)
      (.regular 1)
  , .defnInfo ⟨projCtrlLoopTK, [], projCtrlTyE⟩ (.const projCtrlLoopTK []) (.regular 1)
  , .defnInfo ⟨projCtrlBoxLoopK, [], projCtrlPairE⟩
      (.app (.app (.const projCtrlMkK []) (.const projCtrlLoopTK [])) projCtrlAE)
      (.regular 1)
  ]

@[expose] def projCtrlTrie : FinalTrie .source := mkTrieOfEnv ⟨projCtrlDecls⟩

@[expose] def projCtrlCtx : FinalEnv .source := mkFinalEnvAt0 projCtrlTrie

private theorem ctrl_pwIsProp_never : pwIsPropFO .never = false := by
  unfold pwIsPropFO; simp only [PropWhen.toList?_never]

private theorem ctrl_lam_beta (fuel : Nat) (cheap : Bool) (body arg : Expr .source)
    (h1 : bvarBoundFO (.app (.lam projCtrlTyE body BinderMeta.leanNever) arg) = 0)
    (h2 : clampDepthFO 0 (.app (.lam projCtrlTyE body BinderMeta.leanNever) arg) = 0) :
    whnfCoreFinal (fuel + 1) projCtrlCtx 0 cheap (.app (.lam projCtrlTyE body BinderMeta.leanNever) arg) =
      (let e' := instantiateListClosedFO body [arg] 0
       if exprIsLamFO e' then .ok e'
       else if exprNeedsWhnfCoreFO e' then whnfCoreFinal fuel projCtrlCtx 0 cheap e'
       else .ok e') := by
  conv => lhs; unfold whnfCoreFinal
  rw [h2]; dsimp only
  have hblt : Nat.blt 0 0 = false := rfl
  rw [hblt, h1]
  simp only [Bool.false_eq_true, ↓reduceIte, collectAppSpineRev, listRevFast, Nat.beq,
    runBetaPeelNeverFO, peelBetaNeverFO, BinderMeta.leanNever, PropWhen.isNever_never]
  by_cases hl : exprIsLamFO (instantiateListClosedFO body [arg] 0) = true <;>
    simp only [hl, Bool.false_eq_true, ↓reduceIte]

private theorem ctrl_reduceProj_mk0 (fuel : Nat) (x y : Expr .source) :
    reduceProjCoreFinal (fuel + 1) projCtrlCtx 0 projCtrlPairK 0
      (.app (.app (.const projCtrlMkK []) x) y) = .ok (some x) := by
  have hfP : finalFindProj? projCtrlCtx.trie projCtrlPairK 0 =
      some ⟨projCtrlPairK, 0, [], 0, projCtrlMkK, 2, projCtrlTyE, .succ .zero, .succ .zero, 0⟩ := rfl
  have hfM : finalFind? projCtrlCtx.trie projCtrlMkK = some (.ctorInfo ⟨projCtrlMkK, [], projCtrlMkTy⟩ 0 2) := rfl
  have hsn : slotsNeverFO projCtrlMkTy 2 = true := by
    simp only [slotsNeverFO, projCtrlMkTy, BinderMeta.leanNever, PropWhen.isNever_never]; rfl
  have hfe : (⟨projCtrlPairK, 0, [], 0, projCtrlMkK, 2, projCtrlTyE, .succ .zero, .succ .zero, 0⟩ :
      ProjEntry .source).fireOkPure [] = true := rfl
  unfold reduceProjCoreFinal
  simp only [exprAsStrLit?, hfP, collectAppSpineRev, exprAsConst?,
    Nat.beq, List.length_cons, List.length_nil, hfe, hfM, ciAsCtorInfo?, hsn,
    Nat.zero_lt_succ, decide_true, Bool.and_true, ↓reduceIte]
  rfl

private theorem ctrl_reduceProj_mk1 (fuel : Nat) (x y : Expr .source) :
    reduceProjCoreFinal (fuel + 1) projCtrlCtx 0 projCtrlPairK 1
      (.app (.app (.const projCtrlMkK []) x) y) = .ok (some y) := by
  have hfP : finalFindProj? projCtrlCtx.trie projCtrlPairK 1 =
      some ⟨projCtrlPairK, 1, [], 0, projCtrlMkK, 2, projCtrlTyE, .succ .zero, .succ .zero, 0⟩ := rfl
  have hfM : finalFind? projCtrlCtx.trie projCtrlMkK = some (.ctorInfo ⟨projCtrlMkK, [], projCtrlMkTy⟩ 0 2) := rfl
  have hsn : slotsNeverFO projCtrlMkTy 2 = true := by
    simp only [slotsNeverFO, projCtrlMkTy, BinderMeta.leanNever, PropWhen.isNever_never]; rfl
  have hfe : (⟨projCtrlPairK, 1, [], 0, projCtrlMkK, 2, projCtrlTyE, .succ .zero, .succ .zero, 0⟩ :
      ProjEntry .source).fireOkPure [] = true := rfl
  unfold reduceProjCoreFinal
  simp only [exprAsStrLit?, hfP, collectAppSpineRev, exprAsConst?,
    Nat.beq, List.length_cons, List.length_nil, hfe, hfM, ciAsCtorInfo?, hsn,
    Nat.lt_add_one, decide_true, Bool.and_true, ↓reduceIte]
  rfl

private theorem ctrl_inferIO_app1 (fuel : Nat) (fn arg outTy : Expr .source)
    (hcp : clampDepthFO 0 (.app fn arg) = 0)
    (hbv : bvarBoundFO arg = 0)
    (hfn : inferIOFinal (fuel + 2) projCtrlCtx 0 fn = .ok (.forallE projCtrlTyE outTy BinderMeta.leanNever))
    (hcol : collectAppSpineRev (.app fn arg) = ⟨fn, [arg]⟩)
    (hinst : instantiateListClosedFO outTy [arg] 0 = outTy) :
    inferIOFinal (fuel + 3) projCtrlCtx 0 (.app fn arg) = .ok outTy := by
  have hblt : Nat.blt 0 0 = false := rfl
  conv => lhs; unfold inferIOFinal
  rw [hcp]; dsimp only; rw [hblt]
  simp only [Bool.false_eq_true, ↓reduceIte, hcol, listRevFast, hfn]
  unfold inferIOAppSpineFinal
  simp only [hbv, Nat.beq, exprAsForall?, BinderMeta.leanNever, PropWhen.isNever_never, ↓reduceIte]
  unfold inferIOAppSpineFinal
  rw [hinst]

private theorem ctrl_inferIO_proj (fuel : Nat) (i : Nat) (pe : Expr .source) (hi : i < 2)
    (hcp : clampDepthFO 0 (.proj projCtrlPairK i pe) = 0)
    (hbv : bvarBoundFO pe = 0)
    (hpe : inferIOFinal (fuel + 1) projCtrlCtx 0 pe = .ok projCtrlPairE) :
    inferIOFinal (fuel + 2) projCtrlCtx 0 (.proj projCtrlPairK i pe) = .ok projCtrlTyE := by
  have hblt : Nat.blt 0 0 = false := rfl
  have hfP : finalFindProj? projCtrlCtx.trie projCtrlPairK i =
      some ⟨projCtrlPairK, i, [], 0, projCtrlMkK, 2, projCtrlTyE, .succ .zero, .succ .zero, 0⟩ := by
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> rfl
  have hwf : whnfFinal (fuel + 1) projCtrlCtx 0 projCtrlPairE = .ok projCtrlPairE := rfl
  have hkeq : keyEqFO projCtrlPairK projCtrlPairK = true := rfl
  have hfe : (⟨projCtrlPairK, i, [], 0, projCtrlMkK, 2, projCtrlTyE, .succ .zero, .succ .zero, 0⟩ :
      ProjEntry .source).fireOkPure [] = true := by
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> rfl
  have hsp : collectAppSpineRev projCtrlPairE = ⟨.const projCtrlPairK [], []⟩ := rfl
  conv => lhs; unfold inferIOFinal
  rw [hcp]; dsimp only; rw [hblt]
  simp only [Bool.false_eq_true, ↓reduceIte, hpe, hwf, hsp, exprAsConst?, hfP, hkeq, hfe,
    Nat.beq, List.length_nil, Bool.and_true, ↓reduceIte, projEntryTypeAtClosedRevFO?,
    allBVarClosedFO, hbv, liftOptSilent]
  rfl

private theorem ctrl_propIrrel_proj_false (fuel : Nat) (i : Nat) (pe b : Expr .source) (hi : i < 2)
    (hcp : clampDepthFO 0 (.proj projCtrlPairK i pe) = 0)
    (hbv : bvarBoundFO pe = 0)
    (hpe : inferIOFinal (fuel + 1) projCtrlCtx 0 pe = .ok projCtrlPairE)
    (hpf : proofFastPairFinal projCtrlCtx (.proj projCtrlPairK i pe) b = .slow) :
    propIrrelFinal (fuel + 3) projCtrlCtx 0 (.proj projCtrlPairK i pe) b = .ok false := by
  have hiP := ctrl_inferIO_proj fuel i pe hi hcp hbv hpe
  have hiTy : inferIOFinal (fuel + 2) projCtrlCtx 0 projCtrlTyE = .ok (.sort (.succ .zero)) := rfl
  have hwS : whnfFinal (fuel + 2) projCtrlCtx 0 (.sort (.succ .zero)) = .ok (.sort (.succ .zero)) := rfl
  unfold propIrrelFinal
  simp only [hpf, hiP, hiTy, hwS]
  rfl

private theorem ctrl_proofFastPair_neverL {a b : Expr .source}
    (ha : proofPWFinal projCtrlCtx a = some .never) :
    proofFastPairFinal projCtrlCtx a b = .no := by
  unfold proofFastPairFinal; simp only [ha, ctrl_pwIsProp_never, Bool.false_eq_true, ↓reduceIte]

private theorem ctrl_proofFastPair_neverR {a b : Expr .source}
    (hb : proofPWFinal projCtrlCtx b = some .never) :
    proofFastPairFinal projCtrlCtx a b = .no := by
  unfold proofFastPairFinal
  cases proofPWFinal projCtrlCtx a with
  | none => simp only [hb, ctrl_pwIsProp_never, Bool.false_eq_true, ↓reduceIte]
  | some pwa =>
    by_cases h : pwIsPropFO pwa = true <;>
      simp only [h, hb, ctrl_pwIsProp_never, Bool.false_eq_true, ↓reduceIte]

private theorem ctrl_typeSortPW_ty : typeSortPWFinal projCtrlCtx projCtrlTyE = some .never := by
  have hf : finalFind? projCtrlCtx.trie projCtrlTyK = some (.axiomInfo ⟨projCtrlTyK, [], .sort (.succ .zero)⟩) := rfl
  unfold typeSortPWFinal headTypePWFinal projCtrlTyE
  simp only [hf, ConstantInfo.isTowerEntry, ConstantInfo.toConstantVal, List.length_nil,
    Nat.beq, Bool.false_eq_true, ↓reduceIte, Expr.peelNeverPis, residualPW, Level.zeronessOf,
    substPWFO, PropWhen.toList?_never]

private theorem ctrl_proofPW_idA :
    proofPWFinal projCtrlCtx (.app (.const projCtrlIdK []) projCtrlAE) = some .never := by
  have hf : finalFind? projCtrlCtx.trie projCtrlIdK =
      some (.defnInfo ⟨projCtrlIdK, [], projCtrlTyToTy⟩
        (.lam projCtrlTyE (.bvar 0) BinderMeta.leanNever) (.regular 1)) := rfl
  unfold proofPWFinal headProofPWFinal
  simp only [Expr.getAppFn, hf, ConstantInfo.isTowerEntry, ConstantInfo.toConstantVal, List.length_nil]
  unfold typeSortPWFinal headTypePWFinal
  simp only [projCtrlTyToTy, projCtrlTyE, substPWFO, BinderMeta.leanNever, PropWhen.toList?_never]
  rfl

private theorem ctrl_proofPW_loopT : proofPWFinal projCtrlCtx (.const projCtrlLoopTK []) = some .never := by
  have hf : finalFind? projCtrlCtx.trie projCtrlLoopTK =
      some (.defnInfo ⟨projCtrlLoopTK, [], projCtrlTyE⟩ (.const projCtrlLoopTK []) (.regular 1)) := rfl
  unfold proofPWFinal headProofPWFinal
  simp only [hf, ConstantInfo.isTowerEntry, ConstantInfo.toConstantVal, List.length_nil,
    ctrl_typeSortPW_ty, substPWFO, PropWhen.toList?_never, Nat.beq, Bool.false_eq_true, ↓reduceIte]

private theorem ctrl_proofPW_a : proofPWFinal projCtrlCtx projCtrlAE = some .never := by
  have hf : finalFind? projCtrlCtx.trie projCtrlAK = some (.axiomInfo ⟨projCtrlAK, [], projCtrlTyE⟩) := rfl
  unfold proofPWFinal headProofPWFinal projCtrlAE
  simp only [hf, ConstantInfo.isTowerEntry, ConstantInfo.toConstantVal, List.length_nil,
    ctrl_typeSortPW_ty, substPWFO, PropWhen.toList?_never, Nat.beq, Bool.false_eq_true, ↓reduceIte]

private theorem ctrl_whnf_boxLoop (fuel : Nat) :
    whnfFinal (fuel + 3) projCtrlCtx 0 (.const projCtrlBoxLoopK []) =
      .ok (.app (.app (.const projCtrlMkK []) (.const projCtrlLoopTK [])) projCtrlAE) := by
  have hu : unfoldConstHeadFinal projCtrlCtx (.const projCtrlBoxLoopK []) =
      some (.app (.app (.const projCtrlMkK []) (.const projCtrlLoopTK [])) projCtrlAE) := rfl
  have hwc : whnfCoreFinal (fuel + 1) projCtrlCtx 0 false
      (.app (.app (.const projCtrlMkK []) (.const projCtrlLoopTK [])) projCtrlAE) =
      .ok (.app (.app (.const projCtrlMkK []) (.const projCtrlLoopTK [])) projCtrlAE) := rfl
  have hcp : clampDepthFO 0 (.app (.app (.const projCtrlMkK []) (.const projCtrlLoopTK [])) projCtrlAE) = 0 := rfl
  have hblt : Nat.blt 0 0 = false := rfl
  have hnat : isNativeRedCandidate (.app (.app (.const projCtrlMkK []) (.const projCtrlLoopTK [])) projCtrlAE) = false := rfl
  have huMk : unfoldDefinitionFinal projCtrlCtx
      (.app (.app (.const projCtrlMkK []) (.const projCtrlLoopTK [])) projCtrlAE) = none := rfl
  conv => lhs; unfold whnfFinal
  simp only [classifyWhnfKind, Nat.beq, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hu]
  conv => lhs; unfold whnfFinal
  simp only [classifyWhnfKind, Nat.beq, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hwc, hcp, hblt, hnat, huMk]

private theorem ctrl_whnfCore_full_boxLoop_proj0 (fuel : Nat) :
    whnfCoreFinal (fuel + 4) projCtrlCtx 0 false
      (.proj projCtrlPairK 0 (.const projCtrlBoxLoopK [])) =
      .ok (.const projCtrlLoopTK []) := by
  have hcp : clampDepthFO 0 (.proj projCtrlPairK 0 (.const projCtrlBoxLoopK [])) = 0 := rfl
  have hblt : Nat.blt 0 0 = false := rfl
  conv => lhs; unfold whnfCoreFinal
  rw [hcp]; dsimp only; rw [hblt]
  simp only [Bool.false_eq_true, ↓reduceIte, ctrl_whnf_boxLoop fuel,
    ctrl_reduceProj_mk0 (fuel + 2) (.const projCtrlLoopTK []) projCtrlAE]
  rfl

private theorem ctrl_defeq_a_b_false (fuel : Nat) :
    defeqFinal (fuel + 6) projCtrlCtx 0 true projCtrlAE projCtrlBE = .ok false := by
  have hpf : proofFastPairFinal projCtrlCtx projCtrlAE projCtrlBE = .no :=
    ctrl_proofFastPair_neverL ctrl_proofPW_a
  have hne : exprEqFO projCtrlAE projCtrlBE = false := rfl
  have hcp : clampDepthPairFO 0 projCtrlAE projCtrlBE = 0 := rfl
  have hqp : exprQuickPairFO projCtrlAE projCtrlBE = false := rfl
  have hblt : Nat.blt 0 0 = false := rfl
  have hcc : classifyCtorPairFinal projCtrlCtx projCtrlAE projCtrlBE = .neither := rfl
  have hncA : exprNeedsWhnfCoreFO projCtrlAE = false := rfl
  have hncB : exprNeedsWhnfCoreFO projCtrlBE = false := rfl
  have hcl : classifyLazyDeltaFO (unfoldInfoFinal projCtrlCtx projCtrlAE)
      (unfoldInfoFinal projCtrlCtx projCtrlBE) = .neither := rfl
  have hnatA : isNativeRedCandidate projCtrlAE = false := rfl
  have hnatB : isNativeRedCandidate projCtrlBE = false := rfl
  have hoff : matchNatOffsetPairFO projCtrlAE projCtrlBE = .none := rfl
  have hapA : exprAsProj? projCtrlAE = none := rfl
  have hipA : headIsProjFO projCtrlAE = false := rfl
  have hipB : headIsProjFO projCtrlBE = false := rfl
  have hst : classifyStuckFO projCtrlAE projCtrlBE = .irrel := rfl
  have hetaA : etaCtorShapeFinal projCtrlCtx projCtrlAE = false := rfl
  have hetaB : etaCtorShapeFinal projCtrlCtx projCtrlBE = false := rfl
  have hunit : structUnitCertFinal (fuel + 2) projCtrlCtx 0 projCtrlAE projCtrlBE = .ok false := by
    unfold structUnitCertFinal; rfl
  have hpir : proofIrrelFinal (fuel + 2) projCtrlCtx 0 projCtrlAE projCtrlBE = .ok false := by
    unfold proofIrrelFinal; rfl
  unfold defeqFinal
  simp only [hne, hcp, hblt, hqp, hpf, proofFastIsYesFO, proofFastIsNoFO, hcc,
    Nat.beq, Bool.not_false, Bool.false_eq_true, Bool.true_and, ↓reduceIte, hncA, hncB]
  unfold defeqCoreFinal
  simp only [hne, hcp, hblt, hnatA, hnatB, hoff, Bool.false_eq_true, Bool.false_and, Bool.not_false,
    Bool.true_and, ↓reduceIte, hcl, hapA, hipA, hipB]
  unfold defeqStuckFinal
  simp only [hst]
  unfold stuckIrrelFinal
  simp only [hetaA, hetaB, hunit, hpir, Bool.false_eq_true, ↓reduceIte]

private theorem ctrl_whnf_pair_def (fuel : Nat) (k : Key .source) (f0 arg : Expr .source)
    (hu : unfoldDefinitionFinal projCtrlCtx (.app (.const k []) arg) =
      some (.app (.lam projCtrlTyE (.app (.app (.const projCtrlMkK []) f0) (.bvar 0)) BinderMeta.leanNever) arg))
    (hcp0 : clampDepthFO 0 (.app (.const k []) arg) = 0)
    (hnat0 : isNativeRedCandidate (.app (.const k []) arg) = false)
    (hcp1 : clampDepthFO 0 (.app (.lam projCtrlTyE (.app (.app (.const projCtrlMkK []) f0) (.bvar 0)) BinderMeta.leanNever) arg) = 0)
    (hbv1 : bvarBoundFO (.app (.lam projCtrlTyE (.app (.app (.const projCtrlMkK []) f0) (.bvar 0)) BinderMeta.leanNever) arg) = 0)
    (hinst : instantiateListClosedFO (.app (.app (.const projCtrlMkK []) f0) (.bvar 0)) [arg] 0 =
      .app (.app (.const projCtrlMkK []) f0) arg)
    (hnatMk : isNativeRedCandidate (.app (.app (.const projCtrlMkK []) f0) arg) = false)
    (hwcK : whnfCoreFinal (fuel + 3) projCtrlCtx 0 false (.app (.const k []) arg) = .ok (.app (.const k []) arg))
    (hwcMk : whnfCoreFinal (fuel + 1) projCtrlCtx 0 false (.app (.app (.const projCtrlMkK []) f0) arg) =
      .ok (.app (.app (.const projCtrlMkK []) f0) arg)) :
    whnfFinal (fuel + 4) projCtrlCtx 0 (.app (.const k []) arg) =
      .ok (.app (.app (.const projCtrlMkK []) f0) arg) := by
  have hblt : Nat.blt 0 0 = false := rfl
  have huMk : unfoldDefinitionFinal projCtrlCtx (.app (.app (.const projCtrlMkK []) f0) arg) = none := by
    unfold unfoldDefinitionFinal
    have : (Expr.app (.app (.const projCtrlMkK []) f0) arg).getAppFn = .const projCtrlMkK [] := rfl
    rw [this]; rfl
  conv => lhs; unfold whnfFinal
  simp only [classifyWhnfKind, Nat.beq, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hwcK, hcp0, hblt, hnat0, hu]
  conv => lhs; unfold whnfFinal
  simp only [classifyWhnfKind, Nat.beq, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hcp1, hblt]
  rw [ctrl_lam_beta (fuel + 1) false _ arg hbv1 hcp1]
  simp only [hinst, exprIsLamFO, exprNeedsWhnfCoreFO, Bool.false_eq_true, ↓reduceIte,
    hwcMk, hnatMk, huMk]

/-- Stuck-projection control (`cheap = false`): when `wrap a` reduces to the non-constructor
`opaquePair a`, `whnfCoreFinal` returns the original input `.proj Pair 0 (wrap a)` verbatim. -/
theorem posControl_stuckProj_full_returns_original :
    whnfCoreFinal 10 projCtrlCtx 0 false
      (.proj projCtrlPairK 0 (.app (.const projCtrlWrapK []) projCtrlAE)) =
      .ok (.proj projCtrlPairK 0 (.app (.const projCtrlWrapK []) projCtrlAE)) := by
  have hblt : Nat.blt 0 0 = false := rfl
  have hw : whnfFinal 9 projCtrlCtx 0 (.app (.const projCtrlWrapK []) projCtrlAE) =
      .ok (.app (.const projCtrlOpaquePairK []) projCtrlAE) := by
    have hwc0 : whnfCoreFinal 8 projCtrlCtx 0 false (.app (.const projCtrlWrapK []) projCtrlAE) =
        .ok (.app (.const projCtrlWrapK []) projCtrlAE) := rfl
    have hwc1 : whnfCoreFinal 7 projCtrlCtx 0 false
        (.app (.lam projCtrlTyE (.app (.const projCtrlOpaquePairK []) (.bvar 0)) BinderMeta.leanNever) projCtrlAE) =
        .ok (.app (.const projCtrlOpaquePairK []) projCtrlAE) := by
      rw [ctrl_lam_beta 6 false _ _ rfl rfl]; rfl
    have hu : unfoldDefinitionFinal projCtrlCtx (.app (.const projCtrlWrapK []) projCtrlAE) =
        some (.app (.lam projCtrlTyE (.app (.const projCtrlOpaquePairK []) (.bvar 0)) BinderMeta.leanNever) projCtrlAE) := rfl
    have hcp0 : clampDepthFO 0 (.app (.const projCtrlWrapK []) projCtrlAE) = 0 := rfl
    have hnat0 : isNativeRedCandidate (.app (.const projCtrlWrapK []) projCtrlAE) = false := rfl
    conv => lhs; unfold whnfFinal
    simp only [classifyWhnfKind, Nat.beq, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hwc0, hcp0, hblt, hnat0, hu]
    conv => lhs; unfold whnfFinal
    simp only [classifyWhnfKind, Nat.beq, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hwc1]
    rfl
  conv => lhs; unfold whnfCoreFinal
  have hcp : clampDepthFO 0 (.proj projCtrlPairK 0 (.app (.const projCtrlWrapK []) projCtrlAE)) = 0 := rfl
  rw [hcp]; dsimp only; rw [hblt]
  simp only [Bool.false_eq_true, ↓reduceIte, hw]
  rfl

/-- Stuck-projection control (`cheap = true`): even when the scrutinee β-reduces under
`whnfCoreFinal ... true` to a stuck term, the stuck projection returns the original input. -/
theorem posControl_stuckProj_cheap_beta_returns_original :
    whnfCoreFinal 10 projCtrlCtx 0 true
      (.proj projCtrlPairK 0
        (.app (.lam projCtrlTyE (.app (.const projCtrlOpaquePairK []) (.bvar 0)) BinderMeta.leanNever)
          projCtrlAE)) =
      .ok (.proj projCtrlPairK 0
        (.app (.lam projCtrlTyE (.app (.const projCtrlOpaquePairK []) (.bvar 0)) BinderMeta.leanNever)
          projCtrlAE)) := by
  have hblt : Nat.blt 0 0 = false := rfl
  have hb : whnfCoreFinal 9 projCtrlCtx 0 true
      (.app (.lam projCtrlTyE (.app (.const projCtrlOpaquePairK []) (.bvar 0)) BinderMeta.leanNever) projCtrlAE) =
      .ok (.app (.const projCtrlOpaquePairK []) projCtrlAE) := by
    rw [ctrl_lam_beta 8 true _ _ rfl rfl]; rfl
  conv => lhs; unfold whnfCoreFinal
  have hcp : clampDepthFO 0 (.proj projCtrlPairK 0
      (.app (.lam projCtrlTyE (.app (.const projCtrlOpaquePairK []) (.bvar 0)) BinderMeta.leanNever) projCtrlAE)) = 0 := rfl
  rw [hcp]; dsimp only; rw [hblt]
  simp only [Bool.false_eq_true, ↓reduceIte, exprNeedsWhnfCoreFO, hb]
  rfl

/-- Witness that unfolding `big a` under full `whnfFinal` diverges for EVERY fuel budget `n`. -/
theorem posControl_cheapProj_big_diverges_under_full_whnf :
    ∀ n : Nat, whnfFinal n projCtrlCtx 0 (.app (.const projCtrlBigK []) projCtrlAE) = .error () := by
  have hblt : Nat.blt 0 0 = false := rfl
  have hu : unfoldDefinitionFinal projCtrlCtx (.app (.const projCtrlBigK []) projCtrlAE) =
      some (.app (.lam projCtrlTyE (.app (.const projCtrlBigK []) (.bvar 0)) BinderMeta.leanNever) projCtrlAE) := rfl
  have hcp0 : clampDepthFO 0 (.app (.const projCtrlBigK []) projCtrlAE) = 0 := rfl
  have hcp1 : clampDepthFO 0 (.app (.lam projCtrlTyE (.app (.const projCtrlBigK []) (.bvar 0)) BinderMeta.leanNever) projCtrlAE) = 0 := rfl
  have hnat0 : isNativeRedCandidate (.app (.const projCtrlBigK []) projCtrlAE) = false := rfl
  have hlam : ∀ m : Nat,
      whnfFinal m projCtrlCtx 0
        (.app (.lam projCtrlTyE (.app (.const projCtrlBigK []) (.bvar 0)) BinderMeta.leanNever) projCtrlAE) =
      .error () := by
    intro m
    induction m with
    | zero => rfl
    | succ r ih =>
      conv => lhs; unfold whnfFinal
      simp only [classifyWhnfKind, Nat.beq, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcp1, hblt]
      cases r with
      | zero => rfl
      | succ q =>
        cases q with
        | zero =>
          have hwc1 : whnfCoreFinal 1 projCtrlCtx 0 false
              (.app (.lam projCtrlTyE (.app (.const projCtrlBigK []) (.bvar 0)) BinderMeta.leanNever) projCtrlAE) =
              .error () := by
            rw [ctrl_lam_beta 0 false _ _ rfl rfl]; rfl
          rw [hwc1]
        | succ p =>
          have hwc1 : whnfCoreFinal (p + 2) projCtrlCtx 0 false
              (.app (.lam projCtrlTyE (.app (.const projCtrlBigK []) (.bvar 0)) BinderMeta.leanNever) projCtrlAE) =
              .ok (.app (.const projCtrlBigK []) projCtrlAE) := by
            rw [ctrl_lam_beta (p + 1) false _ _ rfl rfl]; rfl
          simp only [hwc1, hnat0, hu, Bool.false_eq_true, ↓reduceIte]
          exact ih
  intro n
  cases n with
  | zero => rfl
  | succ m =>
    cases m with
    | zero => rfl
    | succ k =>
      have hwc0 : whnfCoreFinal (k + 1) projCtrlCtx 0 false (.app (.const projCtrlBigK []) projCtrlAE) =
          .ok (.app (.const projCtrlBigK []) projCtrlAE) := rfl
      conv => lhs; unfold whnfFinal
      simp only [classifyWhnfKind, Nat.beq, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        hwc0, hcp0, hblt, hnat0, hu]
      exact hlam (k + 1)

/-- Cheap-projection control (`proj_cheap_struct`): `(big (idT a)).0 =?= (big a).0` accepts
in small fuel via same-regular scrutinee comparison without ever unfolding `big`. -/
theorem posControl_cheapProj_sameRegular_avoids_unfold :
    isDefEqFinal 12 projCtrlCtx 0
      (.proj projCtrlPairK 0 (.app (.const projCtrlBigK []) (.app (.const projCtrlIdK []) projCtrlAE)))
      (.proj projCtrlPairK 0 (.app (.const projCtrlBigK []) projCtrlAE)) = .ok true := by
  have hblt : Nat.blt 0 0 = false := rfl
  have hkeq : keyEqFO projCtrlPairK projCtrlPairK = true := rfl
  have hpi : propIrrelFinal 10 projCtrlCtx 0
      (.proj projCtrlPairK 0 (.app (.const projCtrlBigK []) (.app (.const projCtrlIdK []) projCtrlAE)))
      (.proj projCtrlPairK 0 (.app (.const projCtrlBigK []) projCtrlAE)) = .ok false :=
    ctrl_propIrrel_proj_false 7 0 _ _ (by omega) rfl rfl
      (ctrl_inferIO_app1 5 _ _ projCtrlPairE rfl rfl rfl rfl rfl) rfl
  have hpfId : proofFastPairFinal projCtrlCtx (.app (.const projCtrlIdK []) projCtrlAE) projCtrlAE = .no :=
    ctrl_proofFastPair_neverL ctrl_proofPW_idA
  have hbetaId : whnfCoreFinal 6 projCtrlCtx 0 true
      (.app (.lam projCtrlTyE (.bvar 0) BinderMeta.leanNever) projCtrlAE) = .ok projCtrlAE := by
    rw [ctrl_lam_beta 5 true _ _ rfl rfl]; rfl
  have hdeId : defeqFinal 8 projCtrlCtx 0 true (.app (.const projCtrlIdK []) projCtrlAE) projCtrlAE = .ok true := by
    have hne : exprEqFO (.app (.const projCtrlIdK []) projCtrlAE) projCtrlAE = false := rfl
    have hcp : clampDepthPairFO 0 (.app (.const projCtrlIdK []) projCtrlAE) projCtrlAE = 0 := rfl
    have hqp : exprQuickPairFO (.app (.const projCtrlIdK []) projCtrlAE) projCtrlAE = false := rfl
    have hcc : classifyCtorPairFinal projCtrlCtx (.app (.const projCtrlIdK []) projCtrlAE) projCtrlAE = .neither := rfl
    have hncL : exprNeedsWhnfCoreFO (.app (.const projCtrlIdK []) projCtrlAE) = true := rfl
    have hncA : exprNeedsWhnfCoreFO projCtrlAE = false := rfl
    have hwcL : whnfCoreFinal 7 projCtrlCtx 0 true (.app (.const projCtrlIdK []) projCtrlAE) =
        .ok (.app (.const projCtrlIdK []) projCtrlAE) := rfl
    have hnatL : isNativeRedCandidate (.app (.const projCtrlIdK []) projCtrlAE) = false := rfl
    have hnatR : isNativeRedCandidate projCtrlAE = false := rfl
    have hoff : matchNatOffsetPairFO (.app (.const projCtrlIdK []) projCtrlAE) projCtrlAE = .none := rfl
    have hcl : classifyLazyDeltaFO
        (unfoldInfoFinal projCtrlCtx (.app (.const projCtrlIdK []) projCtrlAE))
        (unfoldInfoFinal projCtrlCtx projCtrlAE) =
        .onlyLeft ⟨.regular 1, [], [], (.lam projCtrlTyE (.bvar 0) BinderMeta.leanNever)⟩ := rfl
    have hipA : headIsProjFO projCtrlAE = false := rfl
    have happ : applyUnfoldInfo ⟨.regular 1, [], [], (.lam projCtrlTyE (.bvar 0) BinderMeta.leanNever)⟩
        (.app (.const projCtrlIdK []) projCtrlAE) =
        .app (.lam projCtrlTyE (.bvar 0) BinderMeta.leanNever) projCtrlAE := rfl
    unfold defeqFinal
    simp only [hne, hcp, hblt, hqp, hpfId, proofFastIsYesFO, proofFastIsNoFO, hcc,
      Nat.beq, Bool.not_false, Bool.false_eq_true, Bool.true_and, ↓reduceIte,
      hncL, hncA, hwcL]
    unfold defeqCoreFinal
    simp only [hne, hcp, hblt, hnatL, hnatR, hoff, Bool.false_eq_true, Bool.false_and, ↓reduceIte,
      hcl, hipA, happ, hbetaId]
    rfl
  unfold isDefEqFinal defeqFinal
  have hne : exprEqFO
      (.proj projCtrlPairK 0 (.app (.const projCtrlBigK []) (.app (.const projCtrlIdK []) projCtrlAE)))
      (.proj projCtrlPairK 0 (.app (.const projCtrlBigK []) projCtrlAE)) = false := rfl
  have hcp : clampDepthPairFO 0
      (.proj projCtrlPairK 0 (.app (.const projCtrlBigK []) (.app (.const projCtrlIdK []) projCtrlAE)))
      (.proj projCtrlPairK 0 (.app (.const projCtrlBigK []) projCtrlAE)) = 0 := rfl
  have hqp : exprQuickPairFO
      (.proj projCtrlPairK 0 (.app (.const projCtrlBigK []) (.app (.const projCtrlIdK []) projCtrlAE)))
      (.proj projCtrlPairK 0 (.app (.const projCtrlBigK []) projCtrlAE)) = false := rfl
  have hcc : classifyCtorPairFinal projCtrlCtx
      (.proj projCtrlPairK 0 (.app (.const projCtrlBigK []) (.app (.const projCtrlIdK []) projCtrlAE)))
      (.proj projCtrlPairK 0 (.app (.const projCtrlBigK []) projCtrlAE)) = .neither := rfl
  have hwcL : whnfCoreFinal 11 projCtrlCtx 0 true
      (.proj projCtrlPairK 0 (.app (.const projCtrlBigK []) (.app (.const projCtrlIdK []) projCtrlAE))) =
      .ok (.proj projCtrlPairK 0 (.app (.const projCtrlBigK []) (.app (.const projCtrlIdK []) projCtrlAE))) := rfl
  have hwcR : whnfCoreFinal 11 projCtrlCtx 0 true
      (.proj projCtrlPairK 0 (.app (.const projCtrlBigK []) projCtrlAE)) =
      .ok (.proj projCtrlPairK 0 (.app (.const projCtrlBigK []) projCtrlAE)) := rfl
  have hoff : matchNatOffsetPairFO
      (.proj projCtrlPairK 0 (.app (.const projCtrlBigK []) (.app (.const projCtrlIdK []) projCtrlAE)))
      (.proj projCtrlPairK 0 (.app (.const projCtrlBigK []) projCtrlAE)) = .none := rfl
  have hclP : classifyLazyDeltaFO
      (unfoldInfoFinal projCtrlCtx (.proj projCtrlPairK 0 (.app (.const projCtrlBigK []) (.app (.const projCtrlIdK []) projCtrlAE))))
      (unfoldInfoFinal projCtrlCtx (.proj projCtrlPairK 0 (.app (.const projCtrlBigK []) projCtrlAE))) = .neither := rfl
  simp only [hne, hcp, hblt, hqp, proofFastPairFinal, proofPWFinal, proofFastIsYesFO,
    proofFastIsNoFO, hcc, Nat.beq, Bool.not_false, Bool.false_eq_true, Bool.true_and, ↓reduceIte,
    exprNeedsWhnfCoreFO, hwcL, hwcR]
  unfold defeqCoreFinal
  simp only [hne, hcp, hblt, hqp, Bool.not_false, Bool.false_eq_true, Bool.true_and, ↓reduceIte,
    proofFastIsYesFO, proofFastPairFinal, proofPWFinal, hpi, isNativeRedCandidate, hoff, hclP,
    exprAsProj?, hkeq, Nat.beq, Bool.and_true]
  unfold lazyDeltaProjFinal
  have hneS : exprEqFO (.app (.const projCtrlBigK []) (.app (.const projCtrlIdK []) projCtrlAE))
      (.app (.const projCtrlBigK []) projCtrlAE) = false := rfl
  have hcpS : clampDepthPairFO 0 (.app (.const projCtrlBigK []) (.app (.const projCtrlIdK []) projCtrlAE))
      (.app (.const projCtrlBigK []) projCtrlAE) = 0 := rfl
  have hclS : classifyLazyDeltaFO
      (unfoldInfoFinal projCtrlCtx (.app (.const projCtrlBigK []) (.app (.const projCtrlIdK []) projCtrlAE)))
      (unfoldInfoFinal projCtrlCtx (.app (.const projCtrlBigK []) projCtrlAE)) =
      .sameRegular ⟨.regular 1, [], [], (.lam projCtrlTyE (.app (.const projCtrlBigK []) (.bvar 0)) BinderMeta.leanNever)⟩
        ⟨.regular 1, [], [], (.lam projCtrlTyE (.app (.const projCtrlBigK []) (.bvar 0)) BinderMeta.leanNever)⟩ := rfl
  have hsh : sameHeadMatchFO (.app (.const projCtrlBigK []) (.app (.const projCtrlIdK []) projCtrlAE))
      (.app (.const projCtrlBigK []) projCtrlAE) =
      .constEq [] [] [.app (.const projCtrlIdK []) projCtrlAE] [projCtrlAE] := rfl
  simp only [hneS, hcpS, hblt, hclS, hsh, Bool.false_eq_true, ↓reduceIte, Level.isEquivListPure]
  unfold defEqListFinal
  simp only [hdeId]
  rfl

/-- Lazy-delta projection control (`proj_lazy_struct`): `(P (spin a)).0 =?= (Q (spin b)).0`
unfolds `P` and `Q` lazily, projects field 0 via `reduceProjCoreFinal`, and equates `a =?= a`
without touching the divergent unprojected field 1 (`spin a` vs `spin b`). -/
theorem posControl_lazyDeltaProj_skips_unprojected_field :
    isDefEqFinal 12 projCtrlCtx 0
      (.proj projCtrlPairK 0 (.app (.const projCtrlPK []) (.app (.const projCtrlSpinK []) projCtrlAE)))
      (.proj projCtrlPairK 0 (.app (.const projCtrlQK []) (.app (.const projCtrlSpinK []) projCtrlBE))) =
      .ok true := by
  have hblt : Nat.blt 0 0 = false := rfl
  have hkeq : keyEqFO projCtrlPairK projCtrlPairK = true := rfl
  have hpi : propIrrelFinal 10 projCtrlCtx 0
      (.proj projCtrlPairK 0 (.app (.const projCtrlPK []) (.app (.const projCtrlSpinK []) projCtrlAE)))
      (.proj projCtrlPairK 0 (.app (.const projCtrlQK []) (.app (.const projCtrlSpinK []) projCtrlBE))) =
      .ok false :=
    ctrl_propIrrel_proj_false 7 0 _ _ (by omega) rfl rfl
      (ctrl_inferIO_app1 5 _ _ projCtrlPairE rfl rfl rfl rfl rfl) rfl
  have hbetaP : whnfCoreFinal 9 projCtrlCtx 0 true
      (.app (.lam projCtrlTyE (.app (.app (.const projCtrlMkK []) projCtrlAE) (.bvar 0)) BinderMeta.leanNever)
        (.app (.const projCtrlSpinK []) projCtrlAE)) =
      .ok (.app (.app (.const projCtrlMkK []) projCtrlAE) (.app (.const projCtrlSpinK []) projCtrlAE)) := by
    rw [ctrl_lam_beta 8 true _ _ rfl rfl]; rfl
  have hbetaQ : whnfCoreFinal 9 projCtrlCtx 0 true
      (.app (.lam projCtrlTyE (.app (.app (.const projCtrlMkK []) projCtrlAE) (.bvar 0)) BinderMeta.leanNever)
        (.app (.const projCtrlSpinK []) projCtrlBE)) =
      .ok (.app (.app (.const projCtrlMkK []) projCtrlAE) (.app (.const projCtrlSpinK []) projCtrlBE)) := by
    rw [ctrl_lam_beta 8 true _ _ rfl rfl]; rfl
  have hne : exprEqFO
      (.proj projCtrlPairK 0 (.app (.const projCtrlPK []) (.app (.const projCtrlSpinK []) projCtrlAE)))
      (.proj projCtrlPairK 0 (.app (.const projCtrlQK []) (.app (.const projCtrlSpinK []) projCtrlBE))) = false := rfl
  have hcp : clampDepthPairFO 0
      (.proj projCtrlPairK 0 (.app (.const projCtrlPK []) (.app (.const projCtrlSpinK []) projCtrlAE)))
      (.proj projCtrlPairK 0 (.app (.const projCtrlQK []) (.app (.const projCtrlSpinK []) projCtrlBE))) = 0 := rfl
  have hqp : exprQuickPairFO
      (.proj projCtrlPairK 0 (.app (.const projCtrlPK []) (.app (.const projCtrlSpinK []) projCtrlAE)))
      (.proj projCtrlPairK 0 (.app (.const projCtrlQK []) (.app (.const projCtrlSpinK []) projCtrlBE))) = false := rfl
  have hcc : classifyCtorPairFinal projCtrlCtx
      (.proj projCtrlPairK 0 (.app (.const projCtrlPK []) (.app (.const projCtrlSpinK []) projCtrlAE)))
      (.proj projCtrlPairK 0 (.app (.const projCtrlQK []) (.app (.const projCtrlSpinK []) projCtrlBE))) = .neither := rfl
  have hwcL : whnfCoreFinal 11 projCtrlCtx 0 true
      (.proj projCtrlPairK 0 (.app (.const projCtrlPK []) (.app (.const projCtrlSpinK []) projCtrlAE))) =
      .ok (.proj projCtrlPairK 0 (.app (.const projCtrlPK []) (.app (.const projCtrlSpinK []) projCtrlAE))) := rfl
  have hwcR : whnfCoreFinal 11 projCtrlCtx 0 true
      (.proj projCtrlPairK 0 (.app (.const projCtrlQK []) (.app (.const projCtrlSpinK []) projCtrlBE))) =
      .ok (.proj projCtrlPairK 0 (.app (.const projCtrlQK []) (.app (.const projCtrlSpinK []) projCtrlBE))) := rfl
  have hoff : matchNatOffsetPairFO
      (.proj projCtrlPairK 0 (.app (.const projCtrlPK []) (.app (.const projCtrlSpinK []) projCtrlAE)))
      (.proj projCtrlPairK 0 (.app (.const projCtrlQK []) (.app (.const projCtrlSpinK []) projCtrlBE))) = .none := rfl
  have hclP : classifyLazyDeltaFO
      (unfoldInfoFinal projCtrlCtx (.proj projCtrlPairK 0 (.app (.const projCtrlPK []) (.app (.const projCtrlSpinK []) projCtrlAE))))
      (unfoldInfoFinal projCtrlCtx (.proj projCtrlPairK 0 (.app (.const projCtrlQK []) (.app (.const projCtrlSpinK []) projCtrlBE)))) = .neither := rfl
  unfold isDefEqFinal defeqFinal
  simp only [hne, hcp, hblt, hqp, proofFastPairFinal, proofPWFinal, proofFastIsYesFO,
    proofFastIsNoFO, hcc, Nat.beq, Bool.not_false, Bool.false_eq_true, Bool.true_and, ↓reduceIte,
    exprNeedsWhnfCoreFO, hwcL, hwcR]
  unfold defeqCoreFinal
  simp only [hne, hcp, hblt, hqp, Bool.not_false, Bool.false_eq_true, Bool.true_and, ↓reduceIte,
    proofFastIsYesFO, proofFastPairFinal, proofPWFinal, hpi, isNativeRedCandidate, hoff, hclP,
    exprAsProj?, hkeq, Nat.beq, Bool.and_true]
  conv => lhs; unfold lazyDeltaProjFinal
  have hneS : exprEqFO (.app (.const projCtrlPK []) (.app (.const projCtrlSpinK []) projCtrlAE))
      (.app (.const projCtrlQK []) (.app (.const projCtrlSpinK []) projCtrlBE)) = false := rfl
  have hcpS : clampDepthPairFO 0 (.app (.const projCtrlPK []) (.app (.const projCtrlSpinK []) projCtrlAE))
      (.app (.const projCtrlQK []) (.app (.const projCtrlSpinK []) projCtrlBE)) = 0 := rfl
  have hclS : classifyLazyDeltaFO
      (unfoldInfoFinal projCtrlCtx (.app (.const projCtrlPK []) (.app (.const projCtrlSpinK []) projCtrlAE)))
      (unfoldInfoFinal projCtrlCtx (.app (.const projCtrlQK []) (.app (.const projCtrlSpinK []) projCtrlBE))) =
      .sameRegular ⟨.regular 1, [], [], (.lam projCtrlTyE (.app (.app (.const projCtrlMkK []) projCtrlAE) (.bvar 0)) BinderMeta.leanNever)⟩
        ⟨.regular 1, [], [], (.lam projCtrlTyE (.app (.app (.const projCtrlMkK []) projCtrlAE) (.bvar 0)) BinderMeta.leanNever)⟩ := rfl
  have hsh : sameHeadMatchFO (.app (.const projCtrlPK []) (.app (.const projCtrlSpinK []) projCtrlAE))
      (.app (.const projCtrlQK []) (.app (.const projCtrlSpinK []) projCtrlBE)) = .none := rfl
  have huP : applyUnfoldInfo ⟨.regular 1, [], [], (.lam projCtrlTyE (.app (.app (.const projCtrlMkK []) projCtrlAE) (.bvar 0)) BinderMeta.leanNever)⟩
      (.app (.const projCtrlPK []) (.app (.const projCtrlSpinK []) projCtrlAE)) =
      .app (.lam projCtrlTyE (.app (.app (.const projCtrlMkK []) projCtrlAE) (.bvar 0)) BinderMeta.leanNever)
        (.app (.const projCtrlSpinK []) projCtrlAE) := rfl
  have huQ : applyUnfoldInfo ⟨.regular 1, [], [], (.lam projCtrlTyE (.app (.app (.const projCtrlMkK []) projCtrlAE) (.bvar 0)) BinderMeta.leanNever)⟩
      (.app (.const projCtrlQK []) (.app (.const projCtrlSpinK []) projCtrlBE)) =
      .app (.lam projCtrlTyE (.app (.app (.const projCtrlMkK []) projCtrlAE) (.bvar 0)) BinderMeta.leanNever)
        (.app (.const projCtrlSpinK []) projCtrlBE) := rfl
  simp only [hneS, hcpS, hblt, hclS, hsh, huP, huQ, Bool.false_eq_true, ↓reduceIte, hbetaP, hbetaQ]
  conv => lhs; unfold lazyDeltaProjFinal
  have hneM : exprEqFO
      (.app (.app (.const projCtrlMkK []) projCtrlAE) (.app (.const projCtrlSpinK []) projCtrlAE))
      (.app (.app (.const projCtrlMkK []) projCtrlAE) (.app (.const projCtrlSpinK []) projCtrlBE)) = false := rfl
  have hcpM : clampDepthPairFO 0
      (.app (.app (.const projCtrlMkK []) projCtrlAE) (.app (.const projCtrlSpinK []) projCtrlAE))
      (.app (.app (.const projCtrlMkK []) projCtrlAE) (.app (.const projCtrlSpinK []) projCtrlBE)) = 0 := rfl
  have hclM : classifyLazyDeltaFO
      (unfoldInfoFinal projCtrlCtx (.app (.app (.const projCtrlMkK []) projCtrlAE) (.app (.const projCtrlSpinK []) projCtrlAE)))
      (unfoldInfoFinal projCtrlCtx (.app (.app (.const projCtrlMkK []) projCtrlAE) (.app (.const projCtrlSpinK []) projCtrlBE))) =
      .neither := rfl
  simp only [hneM, hcpM, hblt, hclM, Bool.false_eq_true, ↓reduceIte, ctrl_reduceProj_mk0 7]
  rfl

/-- Witness that unfolding `loopT` under full `whnfFinal` diverges for EVERY fuel budget `n`. -/
theorem posControl_tryUnfoldProjApp_loopT_diverges_under_full_whnf :
    ∀ n : Nat, whnfFinal n projCtrlCtx 0 (.const projCtrlLoopTK []) = .error () := by
  intro n
  induction n with
  | zero => rfl
  | succ m ih =>
    have hu : unfoldConstHeadFinal projCtrlCtx (.const projCtrlLoopTK []) = some (.const projCtrlLoopTK []) := rfl
    conv => lhs; unfold whnfFinal
    simp only [classifyWhnfKind, Nat.beq, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hu]
    exact ih

/-- `tryUnfoldProjApp` control (`.onlyLeft`): `loopT =?= boxLoop.0` projects `boxLoop.0`
instead of unfolding `loopT`. -/
theorem posControl_tryUnfoldProjApp_onlyLeft :
    isDefEqFinal 12 projCtrlCtx 0
      (.const projCtrlLoopTK [])
      (.proj projCtrlPairK 0 (.const projCtrlBoxLoopK [])) = .ok true := by
  have hblt : Nat.blt 0 0 = false := rfl
  have htupa : tryUnfoldProjAppFinal 10 projCtrlCtx 0 (.proj projCtrlPairK 0 (.const projCtrlBoxLoopK [])) =
      .ok (some (.const projCtrlLoopTK [])) := by
    unfold tryUnfoldProjAppFinal
    simp only [headIsProjFO, ↓reduceIte, ctrl_whnfCore_full_boxLoop_proj0 5]
    rfl
  have hpf : proofFastPairFinal projCtrlCtx (.const projCtrlLoopTK [])
      (.proj projCtrlPairK 0 (.const projCtrlBoxLoopK [])) = .no :=
    ctrl_proofFastPair_neverL ctrl_proofPW_loopT
  have hne : exprEqFO (.const projCtrlLoopTK []) (.proj projCtrlPairK 0 (.const projCtrlBoxLoopK [])) = false := rfl
  have hcp : clampDepthPairFO 0 (.const projCtrlLoopTK []) (.proj projCtrlPairK 0 (.const projCtrlBoxLoopK [])) = 0 := rfl
  have hqp : exprQuickPairFO (.const projCtrlLoopTK []) (.proj projCtrlPairK 0 (.const projCtrlBoxLoopK [])) = false := rfl
  have hcc : classifyCtorPairFinal projCtrlCtx (.const projCtrlLoopTK [])
      (.proj projCtrlPairK 0 (.const projCtrlBoxLoopK [])) = .neither := rfl
  have hwcR : whnfCoreFinal 11 projCtrlCtx 0 true (.proj projCtrlPairK 0 (.const projCtrlBoxLoopK [])) =
      .ok (.proj projCtrlPairK 0 (.const projCtrlBoxLoopK [])) := rfl
  have hoff : matchNatOffsetPairFO (.const projCtrlLoopTK []) (.proj projCtrlPairK 0 (.const projCtrlBoxLoopK [])) = .none := rfl
  have hcl : classifyLazyDeltaFO
      (unfoldInfoFinal projCtrlCtx (.const projCtrlLoopTK []))
      (unfoldInfoFinal projCtrlCtx (.proj projCtrlPairK 0 (.const projCtrlBoxLoopK []))) =
      .onlyLeft ⟨.regular 1, [], [], (.const projCtrlLoopTK [])⟩ := rfl
  unfold isDefEqFinal defeqFinal
  simp only [hne, hcp, hblt, hqp, hpf, proofFastIsYesFO, proofFastIsNoFO, hcc,
    Nat.beq, Bool.not_false, Bool.false_eq_true, Bool.true_and, ↓reduceIte, exprNeedsWhnfCoreFO, hwcR]
  unfold defeqCoreFinal
  simp only [hne, hcp, hblt, Bool.false_eq_true, Bool.false_and, ↓reduceIte,
    isNativeRedCandidate, hoff, hcl, headIsProjFO, htupa]
  rfl

/-- `tryUnfoldProjApp` control (`.onlyRight`): `boxLoop.0 =?= loopT` projects `boxLoop.0`
instead of unfolding `loopT`. -/
theorem posControl_tryUnfoldProjApp_onlyRight :
    isDefEqFinal 12 projCtrlCtx 0
      (.proj projCtrlPairK 0 (.const projCtrlBoxLoopK []))
      (.const projCtrlLoopTK []) = .ok true := by
  have hblt : Nat.blt 0 0 = false := rfl
  have htupa : tryUnfoldProjAppFinal 10 projCtrlCtx 0 (.proj projCtrlPairK 0 (.const projCtrlBoxLoopK [])) =
      .ok (some (.const projCtrlLoopTK [])) := by
    unfold tryUnfoldProjAppFinal
    simp only [headIsProjFO, ↓reduceIte, ctrl_whnfCore_full_boxLoop_proj0 5]
    rfl
  have hpf : proofFastPairFinal projCtrlCtx (.proj projCtrlPairK 0 (.const projCtrlBoxLoopK []))
      (.const projCtrlLoopTK []) = .no :=
    ctrl_proofFastPair_neverR ctrl_proofPW_loopT
  have hne : exprEqFO (.proj projCtrlPairK 0 (.const projCtrlBoxLoopK [])) (.const projCtrlLoopTK []) = false := rfl
  have hcp : clampDepthPairFO 0 (.proj projCtrlPairK 0 (.const projCtrlBoxLoopK [])) (.const projCtrlLoopTK []) = 0 := rfl
  have hqp : exprQuickPairFO (.proj projCtrlPairK 0 (.const projCtrlBoxLoopK [])) (.const projCtrlLoopTK []) = false := rfl
  have hcc : classifyCtorPairFinal projCtrlCtx (.proj projCtrlPairK 0 (.const projCtrlBoxLoopK []))
      (.const projCtrlLoopTK []) = .neither := rfl
  have hwcL : whnfCoreFinal 11 projCtrlCtx 0 true (.proj projCtrlPairK 0 (.const projCtrlBoxLoopK [])) =
      .ok (.proj projCtrlPairK 0 (.const projCtrlBoxLoopK [])) := rfl
  have hoff : matchNatOffsetPairFO (.proj projCtrlPairK 0 (.const projCtrlBoxLoopK [])) (.const projCtrlLoopTK []) = .none := rfl
  have hcl : classifyLazyDeltaFO
      (unfoldInfoFinal projCtrlCtx (.proj projCtrlPairK 0 (.const projCtrlBoxLoopK [])))
      (unfoldInfoFinal projCtrlCtx (.const projCtrlLoopTK [])) =
      .onlyRight ⟨.regular 1, [], [], (.const projCtrlLoopTK [])⟩ := rfl
  unfold isDefEqFinal defeqFinal
  simp only [hne, hcp, hblt, hqp, hpf, proofFastIsYesFO, proofFastIsNoFO, hcc,
    Nat.beq, Bool.not_false, Bool.false_eq_true, Bool.true_and, ↓reduceIte, exprNeedsWhnfCoreFO, hwcL]
  unfold defeqCoreFinal
  simp only [hne, hcp, hblt, Bool.false_eq_true, Bool.false_and, ↓reduceIte,
    isNativeRedCandidate, hoff, hcl, headIsProjFO, htupa]
  rfl

/-- Negative control: same-slot projections with unequal field 0 (`a` vs `b`) reject. -/
theorem negControl_lazyDeltaProj_diff_field0 :
    isDefEqFinal 16 projCtrlCtx 0
      (.proj projCtrlPairK 0 (.app (.const projCtrlPK []) projCtrlAE))
      (.proj projCtrlPairK 0 (.app (.const projCtrlQDiffK []) projCtrlAE)) = .ok false := by
  have hblt : Nat.blt 0 0 = false := rfl
  have hkeq : keyEqFO projCtrlPairK projCtrlPairK = true := rfl
  have hpi : propIrrelFinal 14 projCtrlCtx 0
      (.proj projCtrlPairK 0 (.app (.const projCtrlPK []) projCtrlAE))
      (.proj projCtrlPairK 0 (.app (.const projCtrlQDiffK []) projCtrlAE)) = .ok false :=
    ctrl_propIrrel_proj_false 11 0 _ _ (by omega) rfl rfl
      (ctrl_inferIO_app1 9 _ _ projCtrlPairE rfl rfl rfl rfl rfl) rfl
  have hbetaP : whnfCoreFinal 13 projCtrlCtx 0 true
      (.app (.lam projCtrlTyE (.app (.app (.const projCtrlMkK []) projCtrlAE) (.bvar 0)) BinderMeta.leanNever)
        projCtrlAE) = .ok (.app (.app (.const projCtrlMkK []) projCtrlAE) projCtrlAE) := by
    rw [ctrl_lam_beta 12 true _ _ rfl rfl]; rfl
  have hbetaQ : whnfCoreFinal 13 projCtrlCtx 0 true
      (.app (.lam projCtrlTyE (.app (.app (.const projCtrlMkK []) projCtrlBE) (.bvar 0)) BinderMeta.leanNever)
        projCtrlAE) = .ok (.app (.app (.const projCtrlMkK []) projCtrlBE) projCtrlAE) := by
    rw [ctrl_lam_beta 12 true _ _ rfl rfl]; rfl
  have hfullP : whnfCoreFinal 14 projCtrlCtx 0 false
      (.proj projCtrlPairK 0 (.app (.const projCtrlPK []) projCtrlAE)) = .ok projCtrlAE := by
    have hcpP : clampDepthFO 0 (.proj projCtrlPairK 0 (.app (.const projCtrlPK []) projCtrlAE)) = 0 := rfl
    have hwf := ctrl_whnf_pair_def 9 projCtrlPK projCtrlAE projCtrlAE rfl rfl rfl rfl rfl rfl rfl rfl rfl
    conv => lhs; unfold whnfCoreFinal
    rw [hcpP]; dsimp only; rw [hblt]
    simp only [Bool.false_eq_true, ↓reduceIte, hwf, ctrl_reduceProj_mk0 12]
    rfl
  have hfullQ : whnfCoreFinal 14 projCtrlCtx 0 false
      (.proj projCtrlPairK 0 (.app (.const projCtrlQDiffK []) projCtrlAE)) = .ok projCtrlBE := by
    have hcpQ : clampDepthFO 0 (.proj projCtrlPairK 0 (.app (.const projCtrlQDiffK []) projCtrlAE)) = 0 := rfl
    have hwf := ctrl_whnf_pair_def 9 projCtrlQDiffK projCtrlBE projCtrlAE rfl rfl rfl rfl rfl rfl rfl rfl rfl
    conv => lhs; unfold whnfCoreFinal
    rw [hcpQ]; dsimp only; rw [hblt]
    simp only [Bool.false_eq_true, ↓reduceIte, hwf, ctrl_reduceProj_mk0 12]
    rfl
  have hne : exprEqFO
      (.proj projCtrlPairK 0 (.app (.const projCtrlPK []) projCtrlAE))
      (.proj projCtrlPairK 0 (.app (.const projCtrlQDiffK []) projCtrlAE)) = false := rfl
  have hcp : clampDepthPairFO 0
      (.proj projCtrlPairK 0 (.app (.const projCtrlPK []) projCtrlAE))
      (.proj projCtrlPairK 0 (.app (.const projCtrlQDiffK []) projCtrlAE)) = 0 := rfl
  have hqp : exprQuickPairFO
      (.proj projCtrlPairK 0 (.app (.const projCtrlPK []) projCtrlAE))
      (.proj projCtrlPairK 0 (.app (.const projCtrlQDiffK []) projCtrlAE)) = false := rfl
  have hcc : classifyCtorPairFinal projCtrlCtx
      (.proj projCtrlPairK 0 (.app (.const projCtrlPK []) projCtrlAE))
      (.proj projCtrlPairK 0 (.app (.const projCtrlQDiffK []) projCtrlAE)) = .neither := rfl
  have hwcL : whnfCoreFinal 15 projCtrlCtx 0 true
      (.proj projCtrlPairK 0 (.app (.const projCtrlPK []) projCtrlAE)) =
      .ok (.proj projCtrlPairK 0 (.app (.const projCtrlPK []) projCtrlAE)) := rfl
  have hwcR : whnfCoreFinal 15 projCtrlCtx 0 true
      (.proj projCtrlPairK 0 (.app (.const projCtrlQDiffK []) projCtrlAE)) =
      .ok (.proj projCtrlPairK 0 (.app (.const projCtrlQDiffK []) projCtrlAE)) := rfl
  have hoff : matchNatOffsetPairFO
      (.proj projCtrlPairK 0 (.app (.const projCtrlPK []) projCtrlAE))
      (.proj projCtrlPairK 0 (.app (.const projCtrlQDiffK []) projCtrlAE)) = .none := rfl
  have hclP : classifyLazyDeltaFO
      (unfoldInfoFinal projCtrlCtx (.proj projCtrlPairK 0 (.app (.const projCtrlPK []) projCtrlAE)))
      (unfoldInfoFinal projCtrlCtx (.proj projCtrlPairK 0 (.app (.const projCtrlQDiffK []) projCtrlAE))) = .neither := rfl
  unfold isDefEqFinal defeqFinal
  simp only [hne, hcp, hblt, hqp, proofFastPairFinal, proofPWFinal, proofFastIsYesFO,
    proofFastIsNoFO, hcc, Nat.beq, Bool.not_false, Bool.false_eq_true, Bool.true_and, ↓reduceIte,
    exprNeedsWhnfCoreFO, hwcL, hwcR]
  unfold defeqCoreFinal
  simp only [hne, hcp, hblt, hqp, Bool.not_false, Bool.false_eq_true, Bool.true_and, ↓reduceIte,
    proofFastIsYesFO, proofFastPairFinal, proofPWFinal, hpi, isNativeRedCandidate, hoff, hclP,
    exprAsProj?, hkeq, Nat.beq, Bool.and_true]
  have hldp : lazyDeltaProjFinal 14 projCtrlCtx 0 projCtrlPairK 0
      (.app (.const projCtrlPK []) projCtrlAE) (.app (.const projCtrlQDiffK []) projCtrlAE) = .ok false := by
    conv => lhs; unfold lazyDeltaProjFinal
    have hneS : exprEqFO (.app (.const projCtrlPK []) projCtrlAE) (.app (.const projCtrlQDiffK []) projCtrlAE) = false := rfl
    have hcpS : clampDepthPairFO 0 (.app (.const projCtrlPK []) projCtrlAE) (.app (.const projCtrlQDiffK []) projCtrlAE) = 0 := rfl
    have hclS : classifyLazyDeltaFO
        (unfoldInfoFinal projCtrlCtx (.app (.const projCtrlPK []) projCtrlAE))
        (unfoldInfoFinal projCtrlCtx (.app (.const projCtrlQDiffK []) projCtrlAE)) =
        .sameRegular ⟨.regular 1, [], [], (.lam projCtrlTyE (.app (.app (.const projCtrlMkK []) projCtrlAE) (.bvar 0)) BinderMeta.leanNever)⟩
          ⟨.regular 1, [], [], (.lam projCtrlTyE (.app (.app (.const projCtrlMkK []) projCtrlBE) (.bvar 0)) BinderMeta.leanNever)⟩ := rfl
    have hsh : sameHeadMatchFO (.app (.const projCtrlPK []) projCtrlAE)
        (.app (.const projCtrlQDiffK []) projCtrlAE) = .none := rfl
    have huP : applyUnfoldInfo ⟨.regular 1, [], [], (.lam projCtrlTyE (.app (.app (.const projCtrlMkK []) projCtrlAE) (.bvar 0)) BinderMeta.leanNever)⟩
        (.app (.const projCtrlPK []) projCtrlAE) =
        .app (.lam projCtrlTyE (.app (.app (.const projCtrlMkK []) projCtrlAE) (.bvar 0)) BinderMeta.leanNever) projCtrlAE := rfl
    have huQ : applyUnfoldInfo ⟨.regular 1, [], [], (.lam projCtrlTyE (.app (.app (.const projCtrlMkK []) projCtrlBE) (.bvar 0)) BinderMeta.leanNever)⟩
        (.app (.const projCtrlQDiffK []) projCtrlAE) =
        .app (.lam projCtrlTyE (.app (.app (.const projCtrlMkK []) projCtrlBE) (.bvar 0)) BinderMeta.leanNever) projCtrlAE := rfl
    simp only [hneS, hcpS, hblt, hclS, hsh, huP, huQ, Bool.false_eq_true, ↓reduceIte, hbetaP, hbetaQ]
    conv => lhs; unfold lazyDeltaProjFinal
    have hneM : exprEqFO (.app (.app (.const projCtrlMkK []) projCtrlAE) projCtrlAE)
        (.app (.app (.const projCtrlMkK []) projCtrlBE) projCtrlAE) = false := rfl
    have hcpM : clampDepthPairFO 0 (.app (.app (.const projCtrlMkK []) projCtrlAE) projCtrlAE)
        (.app (.app (.const projCtrlMkK []) projCtrlBE) projCtrlAE) = 0 := rfl
    have hclM : classifyLazyDeltaFO
        (unfoldInfoFinal projCtrlCtx (.app (.app (.const projCtrlMkK []) projCtrlAE) projCtrlAE))
        (unfoldInfoFinal projCtrlCtx (.app (.app (.const projCtrlMkK []) projCtrlBE) projCtrlAE)) = .neither := rfl
    simp only [hneM, hcpM, hblt, hclM, Bool.false_eq_true, ↓reduceIte,
      ctrl_reduceProj_mk0 11, ctrl_defeq_a_b_false 6]
  simp only [hldp, headIsProjFO, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    hfullP, hfullQ]
  have hchL : exprEqFO projCtrlAE (.proj projCtrlPairK 0 (.app (.const projCtrlPK []) projCtrlAE)) = false := rfl
  simp only [hchL, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ctrl_defeq_a_b_false 8]

/-- Negative control: projecting field 1 where `P a` has `a` and `Q b` has `b` rejects. -/
theorem negControl_lazyDeltaProj_diff_field1 :
    isDefEqFinal 16 projCtrlCtx 0
      (.proj projCtrlPairK 1 (.app (.const projCtrlPK []) projCtrlAE))
      (.proj projCtrlPairK 1 (.app (.const projCtrlQK []) projCtrlBE)) = .ok false := by
  have hblt : Nat.blt 0 0 = false := rfl
  have hkeq : keyEqFO projCtrlPairK projCtrlPairK = true := rfl
  have hpi : propIrrelFinal 14 projCtrlCtx 0
      (.proj projCtrlPairK 1 (.app (.const projCtrlPK []) projCtrlAE))
      (.proj projCtrlPairK 1 (.app (.const projCtrlQK []) projCtrlBE)) = .ok false :=
    ctrl_propIrrel_proj_false 11 1 _ _ (by omega) rfl rfl
      (ctrl_inferIO_app1 9 _ _ projCtrlPairE rfl rfl rfl rfl rfl) rfl
  have hbetaP : whnfCoreFinal 13 projCtrlCtx 0 true
      (.app (.lam projCtrlTyE (.app (.app (.const projCtrlMkK []) projCtrlAE) (.bvar 0)) BinderMeta.leanNever)
        projCtrlAE) = .ok (.app (.app (.const projCtrlMkK []) projCtrlAE) projCtrlAE) := by
    rw [ctrl_lam_beta 12 true _ _ rfl rfl]; rfl
  have hbetaQ : whnfCoreFinal 13 projCtrlCtx 0 true
      (.app (.lam projCtrlTyE (.app (.app (.const projCtrlMkK []) projCtrlAE) (.bvar 0)) BinderMeta.leanNever)
        projCtrlBE) = .ok (.app (.app (.const projCtrlMkK []) projCtrlAE) projCtrlBE) := by
    rw [ctrl_lam_beta 12 true _ _ rfl rfl]; rfl
  have hfullP : whnfCoreFinal 14 projCtrlCtx 0 false
      (.proj projCtrlPairK 1 (.app (.const projCtrlPK []) projCtrlAE)) = .ok projCtrlAE := by
    have hcpP : clampDepthFO 0 (.proj projCtrlPairK 1 (.app (.const projCtrlPK []) projCtrlAE)) = 0 := rfl
    have hwf := ctrl_whnf_pair_def 9 projCtrlPK projCtrlAE projCtrlAE rfl rfl rfl rfl rfl rfl rfl rfl rfl
    conv => lhs; unfold whnfCoreFinal
    rw [hcpP]; dsimp only; rw [hblt]
    simp only [Bool.false_eq_true, ↓reduceIte, hwf, ctrl_reduceProj_mk1 12]
    rfl
  have hfullQ : whnfCoreFinal 14 projCtrlCtx 0 false
      (.proj projCtrlPairK 1 (.app (.const projCtrlQK []) projCtrlBE)) = .ok projCtrlBE := by
    have hcpQ : clampDepthFO 0 (.proj projCtrlPairK 1 (.app (.const projCtrlQK []) projCtrlBE)) = 0 := rfl
    have hwf := ctrl_whnf_pair_def 9 projCtrlQK projCtrlAE projCtrlBE rfl rfl rfl rfl rfl rfl rfl rfl rfl
    conv => lhs; unfold whnfCoreFinal
    rw [hcpQ]; dsimp only; rw [hblt]
    simp only [Bool.false_eq_true, ↓reduceIte, hwf, ctrl_reduceProj_mk1 12]
    rfl
  have hne : exprEqFO
      (.proj projCtrlPairK 1 (.app (.const projCtrlPK []) projCtrlAE))
      (.proj projCtrlPairK 1 (.app (.const projCtrlQK []) projCtrlBE)) = false := rfl
  have hcp : clampDepthPairFO 0
      (.proj projCtrlPairK 1 (.app (.const projCtrlPK []) projCtrlAE))
      (.proj projCtrlPairK 1 (.app (.const projCtrlQK []) projCtrlBE)) = 0 := rfl
  have hqp : exprQuickPairFO
      (.proj projCtrlPairK 1 (.app (.const projCtrlPK []) projCtrlAE))
      (.proj projCtrlPairK 1 (.app (.const projCtrlQK []) projCtrlBE)) = false := rfl
  have hcc : classifyCtorPairFinal projCtrlCtx
      (.proj projCtrlPairK 1 (.app (.const projCtrlPK []) projCtrlAE))
      (.proj projCtrlPairK 1 (.app (.const projCtrlQK []) projCtrlBE)) = .neither := rfl
  have hwcL : whnfCoreFinal 15 projCtrlCtx 0 true
      (.proj projCtrlPairK 1 (.app (.const projCtrlPK []) projCtrlAE)) =
      .ok (.proj projCtrlPairK 1 (.app (.const projCtrlPK []) projCtrlAE)) := rfl
  have hwcR : whnfCoreFinal 15 projCtrlCtx 0 true
      (.proj projCtrlPairK 1 (.app (.const projCtrlQK []) projCtrlBE)) =
      .ok (.proj projCtrlPairK 1 (.app (.const projCtrlQK []) projCtrlBE)) := rfl
  have hoff : matchNatOffsetPairFO
      (.proj projCtrlPairK 1 (.app (.const projCtrlPK []) projCtrlAE))
      (.proj projCtrlPairK 1 (.app (.const projCtrlQK []) projCtrlBE)) = .none := rfl
  have hclP : classifyLazyDeltaFO
      (unfoldInfoFinal projCtrlCtx (.proj projCtrlPairK 1 (.app (.const projCtrlPK []) projCtrlAE)))
      (unfoldInfoFinal projCtrlCtx (.proj projCtrlPairK 1 (.app (.const projCtrlQK []) projCtrlBE))) = .neither := rfl
  unfold isDefEqFinal defeqFinal
  simp only [hne, hcp, hblt, hqp, proofFastPairFinal, proofPWFinal, proofFastIsYesFO,
    proofFastIsNoFO, hcc, Nat.beq, Bool.not_false, Bool.false_eq_true, Bool.true_and, ↓reduceIte,
    exprNeedsWhnfCoreFO, hwcL, hwcR]
  unfold defeqCoreFinal
  simp only [hne, hcp, hblt, hqp, Bool.not_false, Bool.false_eq_true, Bool.true_and, ↓reduceIte,
    proofFastIsYesFO, proofFastPairFinal, proofPWFinal, hpi, isNativeRedCandidate, hoff, hclP,
    exprAsProj?, hkeq, Nat.beq, Bool.and_true]
  have hldp : lazyDeltaProjFinal 14 projCtrlCtx 0 projCtrlPairK 1
      (.app (.const projCtrlPK []) projCtrlAE) (.app (.const projCtrlQK []) projCtrlBE) = .ok false := by
    conv => lhs; unfold lazyDeltaProjFinal
    have hneS : exprEqFO (.app (.const projCtrlPK []) projCtrlAE) (.app (.const projCtrlQK []) projCtrlBE) = false := rfl
    have hcpS : clampDepthPairFO 0 (.app (.const projCtrlPK []) projCtrlAE) (.app (.const projCtrlQK []) projCtrlBE) = 0 := rfl
    have hclS : classifyLazyDeltaFO
        (unfoldInfoFinal projCtrlCtx (.app (.const projCtrlPK []) projCtrlAE))
        (unfoldInfoFinal projCtrlCtx (.app (.const projCtrlQK []) projCtrlBE)) =
        .sameRegular ⟨.regular 1, [], [], (.lam projCtrlTyE (.app (.app (.const projCtrlMkK []) projCtrlAE) (.bvar 0)) BinderMeta.leanNever)⟩
          ⟨.regular 1, [], [], (.lam projCtrlTyE (.app (.app (.const projCtrlMkK []) projCtrlAE) (.bvar 0)) BinderMeta.leanNever)⟩ := rfl
    have hsh : sameHeadMatchFO (.app (.const projCtrlPK []) projCtrlAE)
        (.app (.const projCtrlQK []) projCtrlBE) = .none := rfl
    have huP : applyUnfoldInfo ⟨.regular 1, [], [], (.lam projCtrlTyE (.app (.app (.const projCtrlMkK []) projCtrlAE) (.bvar 0)) BinderMeta.leanNever)⟩
        (.app (.const projCtrlPK []) projCtrlAE) =
        .app (.lam projCtrlTyE (.app (.app (.const projCtrlMkK []) projCtrlAE) (.bvar 0)) BinderMeta.leanNever) projCtrlAE := rfl
    have huQ : applyUnfoldInfo ⟨.regular 1, [], [], (.lam projCtrlTyE (.app (.app (.const projCtrlMkK []) projCtrlAE) (.bvar 0)) BinderMeta.leanNever)⟩
        (.app (.const projCtrlQK []) projCtrlBE) =
        .app (.lam projCtrlTyE (.app (.app (.const projCtrlMkK []) projCtrlAE) (.bvar 0)) BinderMeta.leanNever) projCtrlBE := rfl
    simp only [hneS, hcpS, hblt, hclS, hsh, huP, huQ, Bool.false_eq_true, ↓reduceIte, hbetaP, hbetaQ]
    conv => lhs; unfold lazyDeltaProjFinal
    have hneM : exprEqFO (.app (.app (.const projCtrlMkK []) projCtrlAE) projCtrlAE)
        (.app (.app (.const projCtrlMkK []) projCtrlAE) projCtrlBE) = false := rfl
    have hcpM : clampDepthPairFO 0 (.app (.app (.const projCtrlMkK []) projCtrlAE) projCtrlAE)
        (.app (.app (.const projCtrlMkK []) projCtrlAE) projCtrlBE) = 0 := rfl
    have hclM : classifyLazyDeltaFO
        (unfoldInfoFinal projCtrlCtx (.app (.app (.const projCtrlMkK []) projCtrlAE) projCtrlAE))
        (unfoldInfoFinal projCtrlCtx (.app (.app (.const projCtrlMkK []) projCtrlAE) projCtrlBE)) = .neither := rfl
    simp only [hneM, hcpM, hblt, hclM, Bool.false_eq_true, ↓reduceIte,
      ctrl_reduceProj_mk1 11, ctrl_defeq_a_b_false 6]
  simp only [hldp, headIsProjFO, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    hfullP, hfullQ]
  have hchL : exprEqFO projCtrlAE (.proj projCtrlPairK 1 (.app (.const projCtrlPK []) projCtrlAE)) = false := rfl
  simp only [hchL, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ctrl_defeq_a_b_false 8]

/-- Direct `CoreFast` = `CoreFinal` parity on the stuck-proj, cheap-proj, lazy-delta,
and negative projection controls. -/
theorem posControl_proj_coreFast_parity :
    whnfCoreFast 10 projCtrlTrie 0 0 false
        (.proj projCtrlPairK 0 (.app (.const projCtrlWrapK []) projCtrlAE)) =
      .ok (.proj projCtrlPairK 0 (.app (.const projCtrlWrapK []) projCtrlAE)) ∧
    isDefEqFast 12 projCtrlTrie 0 0
        (.proj projCtrlPairK 0 (.app (.const projCtrlBigK []) (.app (.const projCtrlIdK []) projCtrlAE)))
        (.proj projCtrlPairK 0 (.app (.const projCtrlBigK []) projCtrlAE)) = .ok true ∧
    isDefEqFast 12 projCtrlTrie 0 0
        (.proj projCtrlPairK 0 (.app (.const projCtrlPK []) (.app (.const projCtrlSpinK []) projCtrlAE)))
        (.proj projCtrlPairK 0 (.app (.const projCtrlQK []) (.app (.const projCtrlSpinK []) projCtrlBE))) =
      .ok true ∧
    isDefEqFast 16 projCtrlTrie 0 0
        (.proj projCtrlPairK 0 (.app (.const projCtrlPK []) projCtrlAE))
        (.proj projCtrlPairK 0 (.app (.const projCtrlQDiffK []) projCtrlAE)) = .ok false := by
  have hz : AllZeroSlots projCtrlTrie := AllZeroSlots.mkTrieOfEnv ⟨projCtrlDecls⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · change whnfCoreFastP { natOps := true } 10 projCtrlTrie 0 0 false _ = _
    rw [← (coreFinal_at0With true hz 10).whnfCore]
    exact posControl_stuckProj_full_returns_original
  · rw [← isDefEqFinal_at0 hz 12 0]
    exact posControl_cheapProj_sameRegular_avoids_unfold
  · rw [← isDefEqFinal_at0 hz 12 0]
    exact posControl_lazyDeltaProj_skips_unprojected_field
  · rw [← isDefEqFinal_at0 hz 16 0]
    exact negControl_lazyDeltaProj_diff_field0

end ProjControls

end Ix.Kernel
