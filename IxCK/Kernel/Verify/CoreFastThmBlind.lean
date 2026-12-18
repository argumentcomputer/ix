module

public import IxCK.Kernel.Rules.ThmBlind
public import IxCK.Kernel.Verify.FinalCheck
public import IxCK.Kernel.Semantics.DeclWeaken

set_option maxHeartbeats 2400000

@[expose] public section

/-!
# Theorem-value blindness of `CoreFinal`, `CoreFast`, and `FinalCheck`

Proves that every reduction, definitional-equality, and type-inference routine in
`CoreFinal` (and via `AllZeroSlots.mkTrieOfEnv`, `CoreFast` / `fastOpsSilent`) is
completely invariant under replacing any stored theorem's value (`ConstantInfo.eraseThmVal`),
without unfolding `annotateFinal` / `annotateFastP` or inspecting `KeyTrie` internals.

Main exports:
* `FinalThmBlindEq ctx₁ ctx₂` and `coreFinal_thmBlind` / `inferFinal_thmBlind`:
  exact output equality across all 32 mutual functions of `CoreFinal` and all 4
  mutual functions of `inferFinal` whenever two `FinalEnv`s agree up to stored
  theorem values.
* `whnfCoreFinal_soundND`, `whnfFinal_soundND`, `inferIOFinal_soundND`,
  `inferFinal_soundND`, `isDefEqFinal_soundND`, `ensureSortFinal_soundND`, and
  their `*_sound_thmBlind` lifts directly into any `EnvExtThmBlind env X`.
* `Semantics.rulesJND` (`Red.deltaThm`-free judgement package),
  `Semantics.judgementsWeaken_rulesJND`, and `fastOpsPack_rulesJND`.
* `checkDeclTrieFinal_step_rulesJND`: per-declaration step soundness of
  `checkDeclTrieFinal` directly into `DeclRunJ rulesJND (DeclUniformRunJ rulesJND Rules.RedND env)`,
  requiring only syntactic leaf invariants (no `EnvModelT` or `ThmValOk` on the leaf).
-/

namespace Ix.Kernel

open Ix.Kernel.Semantics

/-! ## `Env.findCV?` invariance under theorem-value erasure -/

theorem Env.findCV?_eraseThmVals (env : Env md) (k : Key md) :
    env.eraseThmVals.findCV? k = env.findCV? k := by
  unfold Env.findCV?
  rw [Env.find?_eraseThmVals]
  cases env.find? k with
  | none => rfl
  | some c => exact congrArg some (ConstantInfo.eraseThmVal_toConstantVal c)

theorem EnvThmEquiv.findCV?_eq {env₁ env₂ : Env md} (h : EnvThmEquiv env₁ env₂) (k : Key md) :
    env₁.findCV? k = env₂.findCV? k := by
  rw [← Env.findCV?_eraseThmVals env₁, ← Env.findCV?_eraseThmVals env₂]
  unfold Env.findCV?
  rw [Env.find?_eraseThmVals, Env.find?_eraseThmVals, h k]

/-! ## Theorem-value-blind equivalence on `FinalEnv` -/

/-- Two shard-immutable `FinalEnv`s agree on every lookup up to stored theorem values
and carry identical capability flags. -/
structure FinalThmBlindEq (ctx₁ ctx₂ : FinalEnv md) : Prop where
  find : ∀ k : Key md,
    (finalFind? ctx₁.trie k).map ConstantInfo.eraseThmVal =
      (finalFind? ctx₂.trie k).map ConstantInfo.eraseThmVal
  hasNat : ctx₁.hasNat = ctx₂.hasNat
  caps : ctx₁.caps = ctx₂.caps

namespace FinalThmBlindEq

theorem symm {ctx₁ ctx₂ : FinalEnv md} (h : FinalThmBlindEq ctx₁ ctx₂) :
    FinalThmBlindEq ctx₂ ctx₁ where
  find := fun k => (h.find k).symm
  hasNat := h.hasNat.symm
  caps := h.caps.symm

theorem hasStr {ctx₁ ctx₂ : FinalEnv md} (h : FinalThmBlindEq ctx₁ ctx₂) :
    ctx₁.hasStr = ctx₂.hasStr := by
  unfold FinalEnv.hasStr; rw [h.caps]

theorem hasPUnit {ctx₁ ctx₂ : FinalEnv md} (h : FinalThmBlindEq ctx₁ ctx₂) :
    ctx₁.hasPUnit = ctx₂.hasPUnit := by
  unfold FinalEnv.hasPUnit; rw [h.caps]

theorem prim {ctx₁ ctx₂ : FinalEnv md} (h : FinalThmBlindEq ctx₁ ctx₂) :
    ctx₁.prim = ctx₂.prim := by
  unfold FinalEnv.prim; rw [h.caps]

theorem hasIntCtors {ctx₁ ctx₂ : FinalEnv md} (h : FinalThmBlindEq ctx₁ ctx₂) :
    ctx₁.hasIntCtors = ctx₂.hasIntCtors := by
  unfold FinalEnv.hasIntCtors; rw [h.caps]

theorem hasBoolCtors {ctx₁ ctx₂ : FinalEnv md} (h : FinalThmBlindEq ctx₁ ctx₂) :
    ctx₁.hasBoolCtors = ctx₂.hasBoolCtors := by
  unfold FinalEnv.hasBoolCtors; rw [h.caps]

theorem natOps {ctx₁ ctx₂ : FinalEnv md} (h : FinalThmBlindEq ctx₁ ctx₂) :
    ctx₁.natOps = ctx₂.natOps := by
  unfold FinalEnv.natOps; rw [h.caps]

theorem hasStrToBA {ctx₁ ctx₂ : FinalEnv md} (h : FinalThmBlindEq ctx₁ ctx₂) :
    ctx₁.hasStrToBA = ctx₂.hasStrToBA := by
  unfold FinalEnv.hasStrToBA; rw [h.caps]

theorem hasStrDecEq {ctx₁ ctx₂ : FinalEnv md} (h : FinalThmBlindEq ctx₁ ctx₂) :
    ctx₁.hasStrDecEq = ctx₂.hasStrDecEq := by
  unfold FinalEnv.hasStrDecEq; rw [h.caps]

/-- Case split on `finalFind?` agreement up to stored theorem values. -/
theorem find_cases {ctx₁ ctx₂ : FinalEnv md} (h : FinalThmBlindEq ctx₁ ctx₂) (k : Key md) :
    (finalFind? ctx₁.trie k = none ∧ finalFind? ctx₂.trie k = none) ∨
    (∃ cv v₁ v₂, finalFind? ctx₁.trie k = some (.thmInfo cv v₁) ∧
      finalFind? ctx₂.trie k = some (.thmInfo cv v₂)) ∨
    (∃ c, finalFind? ctx₁.trie k = some c ∧ finalFind? ctx₂.trie k = some c) := by
  have hk := h.find k
  cases h1 : finalFind? ctx₁.trie k with
  | none =>
    rw [h1] at hk
    cases h2 : finalFind? ctx₂.trie k with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some _ => rw [h2] at hk; exact nomatch hk
  | some c₁ =>
    rw [h1] at hk
    cases h2 : finalFind? ctx₂.trie k with
    | none => rw [h2] at hk; exact nomatch hk
    | some c₂ =>
      rw [h2] at hk
      simp only [Option.map_some, Option.some.injEq] at hk
      rcases ConstantInfo.eraseThmVal_eq_iff.mp hk with ⟨cv, v₁, v₂, rfl, rfl⟩ | rfl
      · exact Or.inr (Or.inl ⟨cv, v₁, v₂, rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨c₁, rfl, rfl⟩)

theorem findProj?_eq {ctx₁ ctx₂ : FinalEnv md} (h : FinalThmBlindEq ctx₁ ctx₂)
    (sn : Key md) (i : Nat) :
    finalFindProj? ctx₁.trie sn i = finalFindProj? ctx₂.trie sn i := by
  unfold finalFindProj?
  rcases h.find_cases (projTableName sn) with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, h1, h2⟩ <;>
    rw [h1, h2]

end FinalThmBlindEq

/-! ## Helper invariance for every `*Final` helper under `FinalThmBlindEq` -/

private theorem litToCtorIfNatFinal_tb {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalThmBlindEq ctx₁ ctx₂) (e : Expr md) :
    litToCtorIfNatFinal ctx₁ e = litToCtorIfNatFinal ctx₂ e := by
  cases e with
  | lit l =>
    cases l with
    | natVal _ => simp only [litToCtorIfNatFinal, h.hasNat]
    | strVal _ => rfl
  | _ => rfl

private theorem isCtorAppFinal_tb {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalThmBlindEq ctx₁ ctx₂) (e : Expr md) :
    isCtorAppFinal ctx₁ e = isCtorAppFinal ctx₂ e := by
  unfold isCtorAppFinal
  cases e.getAppFn with
  | const c _ =>
    dsimp only
    rcases h.find_cases c with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, h1, h2⟩ <;> rw [h1, h2]
  | _ => rfl

private theorem isUnitLikeTyFinal_tb {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalThmBlindEq ctx₁ ctx₂) (e : Expr md) :
    isUnitLikeTyFinal ctx₁ e = isUnitLikeTyFinal ctx₂ e := by
  cases e with
  | const _ _ => simp only [isUnitLikeTyFinal, h.hasPUnit]
  | _ => rfl

private theorem unfoldDefinitionFinal_tb {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalThmBlindEq ctx₁ ctx₂) (e : Expr md) :
    unfoldDefinitionFinal ctx₁ e = unfoldDefinitionFinal ctx₂ e := by
  unfold unfoldDefinitionFinal
  cases e.getAppFn with
  | const n _ =>
    dsimp only
    rcases h.find_cases n with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, h1, h2⟩ <;> rw [h1, h2]
  | _ => rfl

private theorem unfoldInfoFinal_tb {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalThmBlindEq ctx₁ ctx₂) (e : Expr md) :
    unfoldInfoFinal ctx₁ e = unfoldInfoFinal ctx₂ e := by
  unfold unfoldInfoFinal
  cases e.getAppFn with
  | const n _ =>
    dsimp only
    rcases h.find_cases n with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, h1, h2⟩ <;> rw [h1, h2]
  | _ => rfl

private theorem natOpStoredFinal_tb {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalThmBlindEq ctx₁ ctx₂) (c : Key md) :
    natOpStoredFinal ctx₁ c = natOpStoredFinal ctx₂ c := by
  unfold natOpStoredFinal
  rw [h.natOps]
  rcases h.find_cases c with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, h1, h2⟩ <;> rw [h1, h2]

private theorem natAddTyOkFinal_tb {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalThmBlindEq ctx₁ ctx₂) :
    natAddTyOkFinal ctx₁ = natAddTyOkFinal ctx₂ := by
  unfold natAddTyOkFinal
  rw [h.natOps]
  rcases h.find_cases natAddName with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]; rfl
  · rw [h1, h2]

private theorem towerSlotsAllFinal_tb {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalThmBlindEq ctx₁ ctx₂) (T : Key md) :
    ∀ n : Nat, towerSlotsAllFinal ctx₁ T n = towerSlotsAllFinal ctx₂ T n
  | 0 => rfl
  | n + 1 => by
    simp only [towerSlotsAllFinal, towerSlotsAllFinal_tb h T n, h.findProj?_eq T n]

private theorem recSlotsAllFinal_tb {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalThmBlindEq ctx₁ ctx₂) (T : Key md) :
    ∀ n : Nat, recSlotsAllFinal ctx₁ T n = recSlotsAllFinal ctx₂ T n
  | 0 => rfl
  | n + 1 => by
    simp only [recSlotsAllFinal, recSlotsAllFinal_tb h T n]
    rcases h.find_cases (projFnName T n) with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, h1, h2⟩ <;>
      rw [h1, h2]

private theorem etaProjsFinal_tb {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalThmBlindEq ctx₁ ctx₂) (T : Key md) (us : List Level)
    (targs : List (Expr md)) (b : Expr md) (nF : Nat) :
    etaProjsFinal ctx₁ T us targs b nF = etaProjsFinal ctx₂ T us targs b nF := by
  unfold etaProjsFinal
  rw [towerSlotsAllFinal_tb h]

private theorem etaCtorShapeFinal_tb {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalThmBlindEq ctx₁ ctx₂) (a : Expr md) :
    etaCtorShapeFinal ctx₁ a = etaCtorShapeFinal ctx₂ a := by
  unfold etaCtorShapeFinal
  cases a.getAppFn with
  | const c _ =>
    dsimp only
    rcases h.find_cases c with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, h1, h2⟩ <;> rw [h1, h2]
  | _ => rfl

private theorem etaFabArgsEFinal_tb {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalThmBlindEq ctx₁ ctx₂) (T : Key md) (ust : List Level)
    (targs : List (Expr md)) (major : Expr md) (nF : Nat) :
    etaFabArgsEFinal ctx₁ T ust targs major nF = etaFabArgsEFinal ctx₂ T ust targs major nF := by
  unfold etaFabArgsEFinal
  rw [etaProjsFinal_tb h]

private theorem headTypePWFinal_tb {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalThmBlindEq ctx₁ ctx₂) (e : Expr md) (n : Nat) :
    headTypePWFinal ctx₁ e n = headTypePWFinal ctx₂ e n := by
  cases e with
  | const I _ =>
    simp only [headTypePWFinal]
    rcases h.find_cases I with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; rfl
    · rw [h1, h2]
  | _ => rfl

private theorem typeSortPWFinal_tb {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalThmBlindEq ctx₁ ctx₂) (T : Expr md) :
    typeSortPWFinal ctx₁ T = typeSortPWFinal ctx₂ T := by
  cases T with
  | const I us => exact headTypePWFinal_tb h (.const I us) 0
  | fvar i ty => exact headTypePWFinal_tb h (.fvar i ty) 0
  | app f _ => exact headTypePWFinal_tb h f.getAppFn (f.numArgs + 1)
  | _ => rfl

private theorem headProofPWFinal_tb {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalThmBlindEq ctx₁ ctx₂) (e : Expr md) :
    headProofPWFinal ctx₁ e = headProofPWFinal ctx₂ e := by
  cases e with
  | const c _ =>
    simp only [headProofPWFinal]
    have hts : ∀ ty, typeSortPWFinal ctx₁ ty = typeSortPWFinal ctx₂ ty := typeSortPWFinal_tb h
    rcases h.find_cases c with ⟨h1, h2⟩ | ⟨cv, v₁, v₂, h1, h2⟩ | ⟨ci, h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]
      dsimp only
      have ht1 : (ConstantInfo.thmInfo cv v₁).isTowerEntry = false := rfl
      have ht2 : (ConstantInfo.thmInfo cv v₂).isTowerEntry = false := rfl
      have hcv1 : (ConstantInfo.thmInfo cv v₁).toConstantVal = cv := rfl
      have hcv2 : (ConstantInfo.thmInfo cv v₂).toConstantVal = cv := rfl
      rw [ht1, ht2, hcv1, hcv2, hts cv.type]
    · rw [h1, h2]
      dsimp only
      rw [hts ci.toConstantVal.type]
  | fvar _ ty =>
    simp only [headProofPWFinal]
    exact typeSortPWFinal_tb h ty
  | _ => rfl

private theorem proofPWFinal_tb {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalThmBlindEq ctx₁ ctx₂) (a : Expr md) :
    proofPWFinal ctx₁ a = proofPWFinal ctx₂ a := by
  cases a with
  | const c us => exact headProofPWFinal_tb h (.const c us)
  | fvar i ty => exact headProofPWFinal_tb h (.fvar i ty)
  | app f _ => exact headProofPWFinal_tb h f.getAppFn
  | _ => rfl

private theorem proofFastPairFinal_tb {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalThmBlindEq ctx₁ ctx₂) (a b : Expr md) :
    proofFastPairFinal ctx₁ a b = proofFastPairFinal ctx₂ a b := by
  unfold proofFastPairFinal
  rw [proofPWFinal_tb h a, proofPWFinal_tb h b]

private theorem ctorShortcutHeadFinal_tb {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalThmBlindEq ctx₁ ctx₂) (c : Key md) :
    ctorShortcutHeadFinal ctx₁ c = ctorShortcutHeadFinal ctx₂ c := by
  unfold ctorShortcutHeadFinal
  rcases h.find_cases c with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨ci, h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]
  · rw [h1, h2]
    cases ci with
    | ctorInfo cvc _ _ =>
      dsimp only
      cases (cvc.type.piResult).getAppFn with
      | const T _ =>
        dsimp only
        rcases h.find_cases T with ⟨ht1, ht2⟩ | ⟨_, _, _, ht1, ht2⟩ | ⟨_, ht1, ht2⟩ <;>
          rw [ht1, ht2]
      | _ => rfl
    | _ => rfl

private theorem unfoldConstHeadFinal_tb {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalThmBlindEq ctx₁ ctx₂) (e : Expr md) :
    unfoldConstHeadFinal ctx₁ e = unfoldConstHeadFinal ctx₂ e := by
  cases e with
  | const n _ =>
    simp only [unfoldConstHeadFinal]
    rcases h.find_cases n with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, h1, h2⟩ <;> rw [h1, h2]
  | _ => rfl

private theorem recArityFinal_tb {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalThmBlindEq ctx₁ ctx₂) (n : Key md) (us : List Level) (nArgs : Nat) :
    recArityFinal ctx₁ n us nArgs = recArityFinal ctx₂ n us nArgs := by
  unfold recArityFinal
  rcases h.find_cases n with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]; rfl
  · rw [h1, h2]

private theorem recHeadFinal_tb {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalThmBlindEq ctx₁ ctx₂) (n : Key md) (us : List Level) (args : List (Expr md)) :
    recHeadFinal ctx₁ n us args = recHeadFinal ctx₂ n us args := by
  unfold recHeadFinal
  rcases h.find_cases n with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]; rfl
  · rw [h1, h2]

private theorem iotaRecHeadFinal_tb {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalThmBlindEq ctx₁ ctx₂) (e : Expr md) :
    iotaRecHeadFinal ctx₁ e = iotaRecHeadFinal ctx₂ e := by
  unfold iotaRecHeadFinal
  dsimp only
  cases exprAsConst? (collectAppSpineAcc e []).fn with
  | none => rfl
  | some hd =>
    dsimp only
    rcases h.find_cases hd.name with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; rfl
    · rw [h1, h2]

private theorem iotaMajorRuleFinal_tb {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalThmBlindEq ctx₁ ctx₂) (rules : List (RecRule md)) (major : Expr md) :
    iotaMajorRuleFinal ctx₁ rules major = iotaMajorRuleFinal ctx₂ rules major := by
  unfold iotaMajorRuleFinal
  dsimp only
  cases exprAsConst? (collectAppSpineAcc major []).fn with
  | none => rfl
  | some hd =>
    dsimp only
    rcases h.find_cases hd.name with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; rfl
    · rw [h1, h2]

private theorem rescuePlanFinal_tb {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalThmBlindEq ctx₁ ctx₂) (rules : List (RecRule md)) (major : Expr md) :
    rescuePlanFinal ctx₁ rules major = rescuePlanFinal ctx₂ rules major := by
  unfold rescuePlanFinal
  rw [isCtorAppFinal_tb h major]
  split
  · rfl
  · cases rules with
    | nil => rfl
    | cons rl rest =>
      cases rest with
      | cons _ _ => rfl
      | nil =>
        dsimp only
        rcases h.find_cases rl.ctor with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨cic, h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2]; rfl
        · rw [h1, h2]
          dsimp only
          cases ciAsCtorInfo? cic with
          | none => rfl
          | some cp =>
            dsimp only
            cases exprAsConst? (cp.cv.type.piResult).getAppFn with
            | none => rfl
            | some hd =>
              dsimp only
              rcases h.find_cases hd.name with ⟨ht1, ht2⟩ | ⟨_, _, _, ht1, ht2⟩ | ⟨_, ht1, ht2⟩
              · rw [ht1, ht2]
              · rw [ht1, ht2]; rfl
              · rw [ht1, ht2]

private theorem structEtaHeadFinal_tb {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalThmBlindEq ctx₁ ctx₂) (a wtb : Expr md) :
    structEtaHeadFinal ctx₁ a wtb = structEtaHeadFinal ctx₂ a wtb := by
  unfold structEtaHeadFinal
  dsimp only
  cases exprAsConst? (collectAppSpineAcc a []).fn with
  | none => rfl
  | some hda =>
    dsimp only
    rcases h.find_cases hda.name with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨cic, h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; rfl
    · rw [h1, h2]
      dsimp only
      cases ciAsCtorInfo? cic with
      | none => rfl
      | some cp =>
        dsimp only
        split
        · cases exprAsConst? (collectAppSpineAcc wtb []).fn with
          | none => rfl
          | some hdw =>
            dsimp only
            rcases h.find_cases hdw.name with ⟨ht1, ht2⟩ | ⟨_, _, _, ht1, ht2⟩ | ⟨ciT, ht1, ht2⟩
            · rw [ht1, ht2]
            · rw [ht1, ht2]; rfl
            · rw [ht1, ht2]
              dsimp only
              cases ciAsIndInfo? ciT with
              | none => rfl
              | some ip =>
                dsimp only
                rw [towerSlotsAllFinal_tb h hdw.name ip.caps.etaFields,
                  recSlotsAllFinal_tb h hdw.name ip.caps.etaFields]
        · rfl

private theorem structUnitHeadFinal_tb {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalThmBlindEq ctx₁ ctx₂) (wta : Expr md) :
    structUnitHeadFinal ctx₁ wta = structUnitHeadFinal ctx₂ wta := by
  unfold structUnitHeadFinal
  dsimp only
  cases exprAsConst? (collectAppSpineRev wta).fn with
  | none => rfl
  | some hd =>
    dsimp only
    rcases h.find_cases hd.name with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; rfl
    · rw [h1, h2]

private theorem andRescueSlotsFinal_tb {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalThmBlindEq ctx₁ ctx₂) (ctor : Key md) (nP : Nat) (ust : List Level) :
    andRescueSlotsFinal ctx₁ ctor nP ust = andRescueSlotsFinal ctx₂ ctor nP ust := by
  unfold andRescueSlotsFinal andRescueSlotOkFinal
  rw [h.findProj?_eq andName 0, h.findProj?_eq andName 1]

private theorem closedCtorHeadFinal_tb {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalThmBlindEq ctx₁ ctx₂) (e : Expr md) :
    closedCtorHeadFinal ctx₁ e = closedCtorHeadFinal ctx₂ e := by
  cases e with
  | const c _ =>
    simp only [closedCtorHeadFinal, ctorShortcutHeadFinal_tb h c]
  | app f a =>
    simp only [closedCtorHeadFinal]
    cases (collectAppSpineRev (.app f a)).fn with
    | const c _ =>
      simp only [ctorShortcutHeadFinal_tb h c]
    | _ => rfl
  | _ => rfl

private theorem classifyCtorPairFinal_tb {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalThmBlindEq ctx₁ ctx₂) (a b : Expr md) :
    classifyCtorPairFinal ctx₁ a b = classifyCtorPairFinal ctx₂ a b := by
  unfold classifyCtorPairFinal
  rw [closedCtorHeadFinal_tb h a, closedCtorHeadFinal_tb h b]

private theorem natAddSuccStepFinal_tb {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalThmBlindEq ctx₁ ctx₂) (e : Expr md) :
    natAddSuccStepFinal ctx₁ e = natAddSuccStepFinal ctx₂ e := by
  unfold natAddSuccStepFinal
  cases matchNatAddSuccFO e with
  | none => rfl
  | step _ _ => rw [h.hasNat, natAddTyOkFinal_tb h]

private theorem strLitWhnfStepFinal_tb {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalThmBlindEq ctx₁ ctx₂) (s : String) :
    strLitWhnfStepFinal ctx₁ s = strLitWhnfStepFinal ctx₂ s := by
  unfold strLitWhnfStepFinal
  dsimp only
  rw [h.hasStr, unfoldDefinitionFinal_tb h]

private theorem strLitDefEqStepLFinal_tb {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalThmBlindEq ctx₁ ctx₂) (st : String) (b' : Expr md) :
    strLitDefEqStepLFinal ctx₁ st b' = strLitDefEqStepLFinal ctx₂ st b' := by
  unfold strLitDefEqStepLFinal
  rw [h.hasStr, unfoldDefinitionFinal_tb h]

private theorem strLitDefEqStepRFinal_tb {ctx₁ ctx₂ : FinalEnv md}
    (h : FinalThmBlindEq ctx₁ ctx₂) (a' : Expr md) (st : String) :
    strLitDefEqStepRFinal ctx₁ a' st = strLitDefEqStepRFinal ctx₂ a' st := by
  unfold strLitDefEqStepRFinal
  rw [h.hasStr, unfoldDefinitionFinal_tb h]

/-! ## Mutual theorem-value blindness across all of `CoreFinal` and `inferFinal` -/

private structure CoreFinalTB (ctx₁ ctx₂ : FinalEnv md) (fuel : Nat) : Prop where
  reduceNat : ∀ d e, reduceNatFinal fuel ctx₁ d e = reduceNatFinal fuel ctx₂ d e
  extractNat : ∀ d e, extractNatFinal fuel ctx₁ d e = extractNatFinal fuel ctx₂ d e
  extractInt : ∀ d e, extractIntFinal fuel ctx₁ d e = extractIntFinal fuel ctx₂ d e
  extractBvOfNat : ∀ d w e, extractBvOfNatFinal fuel ctx₁ d w e = extractBvOfNatFinal fuel ctx₂ d w e
  extractChar : ∀ d e, extractCharFinal fuel ctx₁ d e = extractCharFinal fuel ctx₂ d e
  foldCharList : ∀ d e, foldCharListFinal fuel ctx₁ d e = foldCharListFinal fuel ctx₂ d e
  reducePrimUn1 : ∀ d r a, reducePrimUn1Final fuel ctx₁ d r a = reducePrimUn1Final fuel ctx₂ d r a
  reducePrimBin2 : ∀ d r a b, reducePrimBin2Final fuel ctx₁ d r a b = reducePrimBin2Final fuel ctx₂ d r a b
  reducePrimTri3 : ∀ d r a b c, reducePrimTri3Final fuel ctx₁ d r a b c = reducePrimTri3Final fuel ctx₂ d r a b c
  reducePrim : ∀ d e, reducePrimFinal fuel ctx₁ d e = reducePrimFinal fuel ctx₂ d e
  iotaRec : ∀ d h, iotaRecFinal fuel ctx₁ d h = iotaRecFinal fuel ctx₂ d h
  majorToCtor : ∀ d rules major,
    majorToCtorFinal fuel ctx₁ d rules major = majorToCtorFinal fuel ctx₂ d rules major
  structEtaCertWith : ∀ d a b wtb,
    structEtaCertWithFinal fuel ctx₁ d a b wtb = structEtaCertWithFinal fuel ctx₂ d a b wtb
  reduceProjCore : ∀ d sn i c,
    reduceProjCoreFinal fuel ctx₁ d sn i c = reduceProjCoreFinal fuel ctx₂ d sn i c
  tryUnfoldProjApp : ∀ d e,
    tryUnfoldProjAppFinal fuel ctx₁ d e = tryUnfoldProjAppFinal fuel ctx₂ d e
  lazyDeltaProj : ∀ d sn i a b,
    lazyDeltaProjFinal fuel ctx₁ d sn i a b = lazyDeltaProjFinal fuel ctx₂ d sn i a b
  defeqCore : ∀ d r a b, defeqCoreFinal fuel ctx₁ d r a b = defeqCoreFinal fuel ctx₂ d r a b
  whnfCore : ∀ d cheap e, whnfCoreFinal fuel ctx₁ d cheap e = whnfCoreFinal fuel ctx₂ d cheap e
  inferIO : ∀ d e, inferIOFinal fuel ctx₁ d e = inferIOFinal fuel ctx₂ d e
  structUnitCert : ∀ d a b, structUnitCertFinal fuel ctx₁ d a b = structUnitCertFinal fuel ctx₂ d a b
  proofIrrel : ∀ d a b, proofIrrelFinal fuel ctx₁ d a b = proofIrrelFinal fuel ctx₂ d a b
  propIrrel : ∀ d a b, propIrrelFinal fuel ctx₁ d a b = propIrrelFinal fuel ctx₂ d a b
  stuckIrrel : ∀ d a b, stuckIrrelFinal fuel ctx₁ d a b = stuckIrrelFinal fuel ctx₂ d a b
  defeqStuck : ∀ d a b, defeqStuckFinal fuel ctx₁ d a b = defeqStuckFinal fuel ctx₂ d a b
  whnf : ∀ d e, whnfFinal fuel ctx₁ d e = whnfFinal fuel ctx₂ d e
  iotaCertsSpine : ∀ d lic ty subsRev args,
    iotaCertsSpineFinal fuel ctx₁ d lic ty subsRev args =
      iotaCertsSpineFinal fuel ctx₂ d lic ty subsRev args
  structEtaProjCerts : ∀ d T us' targs b lpsT idxs,
    structEtaProjCertsFinal fuel ctx₁ d T us' targs b lpsT idxs =
      structEtaProjCertsFinal fuel ctx₂ d T us' targs b lpsT idxs
  etaCert : ∀ d ty₁ body₁ m₁ b,
    etaCertFinal fuel ctx₁ d ty₁ body₁ m₁ b = etaCertFinal fuel ctx₂ d ty₁ body₁ m₁ b
  defEqList : ∀ d as bs, defEqListFinal fuel ctx₁ d as bs = defEqListFinal fuel ctx₂ d as bs
  defeq : ∀ d r a b, defeqFinal fuel ctx₁ d r a b = defeqFinal fuel ctx₂ d r a b
  whnfBetaSpine : ∀ d cheap fn subsRev args,
    whnfBetaSpineFinal fuel ctx₁ d cheap fn subsRev args = whnfBetaSpineFinal fuel ctx₂ d cheap fn subsRev args
  inferIOAppSpine : ∀ d fnTy subsRev args,
    inferIOAppSpineFinal fuel ctx₁ d fnTy subsRev args = inferIOAppSpineFinal fuel ctx₂ d fnTy subsRev args
  inferIOForallTele : ∀ d e fvsRev,
    inferIOForallTeleFinal fuel ctx₁ d e fvsRev = inferIOForallTeleFinal fuel ctx₂ d e fvsRev
  inferIOLamTele : ∀ baseDepth k e fvsRev,
    inferIOLamTeleFinal fuel ctx₁ baseDepth k e fvsRev = inferIOLamTeleFinal fuel ctx₂ baseDepth k e fvsRev
  defeqTele : ∀ d isForall a b fvsRev,
    defeqTeleFinal fuel ctx₁ d isForall a b fvsRev = defeqTeleFinal fuel ctx₂ d isForall a b fvsRev

private theorem coreFinal_thmBlind {ctx₁ ctx₂ : FinalEnv md} (h : FinalThmBlindEq ctx₁ ctx₂) :
    ∀ fuel : Nat, CoreFinalTB ctx₁ ctx₂ fuel
  | 0 =>
    { reduceNat := fun _ _ => by simp only [reduceNatFinal]
      extractNat := fun _ _ => by simp only [extractNatFinal]
      extractInt := fun _ _ => by simp only [extractIntFinal]
      extractBvOfNat := fun _ _ _ => by simp only [extractBvOfNatFinal]
      extractChar := fun _ _ => by simp only [extractCharFinal]
      foldCharList := fun _ _ => by simp only [foldCharListFinal]
      reducePrimUn1 := fun _ _ _ => by simp only [reducePrimUn1Final]
      reducePrimBin2 := fun _ _ _ _ => by simp only [reducePrimBin2Final]
      reducePrimTri3 := fun _ _ _ _ _ => by simp only [reducePrimTri3Final]
      reducePrim := fun _ _ => by simp only [reducePrimFinal]
      iotaRec := fun _ _ => by simp only [iotaRecFinal]
      majorToCtor := fun _ _ _ => by simp only [majorToCtorFinal]
      structEtaCertWith := fun _ _ _ _ => by simp only [structEtaCertWithFinal]
      reduceProjCore := fun _ _ _ _ => by simp only [reduceProjCoreFinal]
      tryUnfoldProjApp := fun _ _ => by simp only [tryUnfoldProjAppFinal]
      lazyDeltaProj := fun _ _ _ _ _ => by simp only [lazyDeltaProjFinal]
      defeqCore := fun _ _ _ _ => by simp only [defeqCoreFinal]
      whnfCore := fun _ _ _ => by simp only [whnfCoreFinal]
      inferIO := fun _ _ => by simp only [inferIOFinal]
      structUnitCert := fun _ _ _ => by simp only [structUnitCertFinal]
      proofIrrel := fun _ _ _ => by simp only [proofIrrelFinal]
      propIrrel := fun _ _ _ => by simp only [propIrrelFinal]
      stuckIrrel := fun _ _ _ => by simp only [stuckIrrelFinal]
      defeqStuck := fun _ _ _ => by simp only [defeqStuckFinal]
      whnf := fun _ _ => by simp only [whnfFinal]
      iotaCertsSpine := fun _ _ _ _ _ => by simp only [iotaCertsSpineFinal]
      structEtaProjCerts := fun _ _ _ _ _ _ _ => by simp only [structEtaProjCertsFinal]
      etaCert := fun _ _ _ _ _ => by simp only [etaCertFinal]
      defEqList := fun _ _ _ => by simp only [defEqListFinal]
      defeq := fun _ _ _ _ => by simp only [defeqFinal]
      whnfBetaSpine := fun _ _ _ _ _ => by simp only [whnfBetaSpineFinal]
      inferIOAppSpine := fun _ _ _ _ => by simp only [inferIOAppSpineFinal]
      inferIOForallTele := fun _ _ _ => by simp only [inferIOForallTeleFinal]
      inferIOLamTele := fun _ _ _ _ => by simp only [inferIOLamTeleFinal]
      defeqTele := fun _ _ _ _ _ => by simp only [defeqTeleFinal] }
  | fuel + 1 =>
    let ih := coreFinal_thmBlind h fuel
    { reduceNat := fun d e => by
        unfold reduceNatFinal
        simp only [h.hasNat, natOpStoredFinal_tb h, natAddTyOkFinal_tb h, ih.whnf, ih.reducePrim]
      extractNat := fun d e => by
        unfold extractNatFinal
        simp only [ih.whnf]
      extractInt := fun d e => by
        unfold extractIntFinal
        simp only [ih.extractNat, ih.whnf]
      extractBvOfNat := fun d w e => by
        unfold extractBvOfNatFinal
        simp only [ih.extractNat, ih.whnfCore, unfoldDefinitionFinal_tb h, ih.extractBvOfNat]
      extractChar := fun d e => by
        unfold extractCharFinal
        simp only [h.prim, ih.extractNat, ih.whnfCore, ih.reducePrim,
          unfoldDefinitionFinal_tb h, ih.extractChar]
      foldCharList := fun d e => by
        unfold foldCharListFinal
        simp only [ih.whnf, ih.extractChar, ih.foldCharList]
      reducePrimUn1 := fun d r a => by
        unfold reducePrimUn1Final
        simp only [h.hasStr, h.hasIntCtors, h.hasNat, h.hasStrToBA,
          ih.foldCharList, ih.extractInt, ih.extractChar, ih.whnf]
      reducePrimBin2 := fun d r a b => by
        unfold reducePrimBin2Final
        simp only [h.hasIntCtors, h.hasNat, h.hasStr, h.hasStrDecEq,
          ih.extractInt, ih.extractNat, ih.extractBvOfNat, ih.whnf]
      reducePrimTri3 := fun d r a b c => by
        unfold reducePrimTri3Final
        simp only [h.hasNat, h.hasBoolCtors, ih.extractNat, ih.extractBvOfNat]
      reducePrim := fun d e => by
        unfold reducePrimFinal
        simp only [h.prim, ih.reducePrimUn1, ih.reducePrimBin2, ih.reducePrimTri3]
      iotaRec := fun d hd => by
        unfold iotaRecFinal
        simp only [litToCtorIfNatFinal_tb h, natAddSuccStepFinal_tb h, iotaMajorRuleFinal_tb h,
          strLitWhnfStepFinal_tb h, ih.whnf, ih.majorToCtor, ih.iotaCertsSpine, ih.defEqList]
      majorToCtor := fun d rules major => by
        unfold majorToCtorFinal
        simp only [rescuePlanFinal_tb h, towerSlotsAllFinal_tb h, recSlotsAllFinal_tb h,
          etaFabArgsEFinal_tb h, andRescueSlotsFinal_tb h, ih.inferIO, ih.whnf,
          ih.iotaCertsSpine, ih.defeq, ih.proofIrrel, ih.structEtaCertWith]
      structEtaCertWith := fun d a b wtb => by
        unfold structEtaCertWithFinal
        simp only [structEtaHeadFinal_tb h, towerSlotsAllFinal_tb h, etaProjsFinal_tb h,
          ih.iotaCertsSpine, ih.structEtaProjCerts, ih.defEqList]
      reduceProjCore := fun d sn i c => by
        unfold reduceProjCoreFinal
        simp only [h.findProj?_eq, strLitWhnfStepFinal_tb h, ih.whnf, ih.iotaCertsSpine]
        cases exprAsStrLit? c with
        | none =>
          try dsimp only
          cases finalFindProj? ctx₂.trie sn i with
          | none => rfl
          | some entry =>
            try dsimp only
            cases exprAsConst? (collectAppSpineRev c).fn with
            | none => rfl
            | some hd =>
              try dsimp only
              split
              · rcases h.find_cases hd.name with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, h1, h2⟩
                · rw [h1, h2]
                · rw [h1, h2]; rfl
                · rw [h1, h2]
              · rfl
        | some s =>
          try dsimp only
          cases strLitWhnfStepFinal ctx₂ s with
          | done eStr =>
            try dsimp only
            cases finalFindProj? ctx₂.trie sn i with
            | none => rfl
            | some entry =>
              try dsimp only
              cases exprAsConst? (collectAppSpineRev eStr).fn with
              | none => rfl
              | some hd =>
                try dsimp only
                split
                · rcases h.find_cases hd.name with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, h1, h2⟩
                  · rw [h1, h2]
                  · rw [h1, h2]; rfl
                  · rw [h1, h2]
                · rfl
          | cont eStr' =>
            try dsimp only
            cases whnfFinal fuel ctx₂ d eStr' with
            | error _ => rfl
            | ok e' =>
              try dsimp only
              cases finalFindProj? ctx₂.trie sn i with
              | none => rfl
              | some entry =>
                try dsimp only
                cases exprAsConst? (collectAppSpineRev e').fn with
                | none => rfl
                | some hd =>
                  try dsimp only
                  split
                  · rcases h.find_cases hd.name with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, h1, h2⟩
                    · rw [h1, h2]
                    · rw [h1, h2]; rfl
                    · rw [h1, h2]
                  · rfl
      tryUnfoldProjApp := fun d e => by
        unfold tryUnfoldProjAppFinal
        simp only [ih.whnfCore]
      lazyDeltaProj := fun d sn i a b => by
        unfold lazyDeltaProjFinal
        simp only [unfoldInfoFinal_tb h, ih.tryUnfoldProjApp, ih.whnfCore, ih.lazyDeltaProj,
          ih.defEqList, ih.reduceProjCore, ih.defeq]
      defeqCore := fun d r a b => by
        unfold defeqCoreFinal
        simp only [h.hasNat, natAddTyOkFinal_tb h, proofFastPairFinal_tb h, unfoldInfoFinal_tb h,
          ih.reduceNat, ih.whnfCore, ih.defeqCore, ih.defeq, ih.defEqList, ih.propIrrel,
          ih.defeqStuck, ih.tryUnfoldProjApp, ih.lazyDeltaProj]
      whnfCore := fun d cheap e => by
        unfold whnfCoreFinal
        cases e with
        | proj sn i pe =>
          simp only [ih.whnfCore, ih.whnf, ih.reduceProjCore]
        | app _ _ =>
          simp only [recHeadFinal_tb h, ih.whnfCore, ih.whnfBetaSpine, ih.iotaRec]
        | _ => rfl
      inferIO := fun d e => by
        unfold inferIOFinal
        cases e with
        | const n _ =>
          dsimp only
          rcases h.find_cases n with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, h1, h2⟩
          · rw [h1, h2]
          · rw [h1, h2]; rfl
          · rw [h1, h2]
        | lit l =>
          cases l with
          | natVal _ => dsimp only; rw [h.hasNat]
          | strVal _ => dsimp only; rw [h.hasStr]
        | proj sn i pe =>
          simp only [h.findProj?_eq, ih.inferIO, ih.whnf]
        | forallE _ _ _ => simp only [ih.inferIO, ih.whnf, ih.inferIOForallTele]
        | lam _ _ _ => simp only [typeSortPWFinal_tb h, ih.inferIO, ih.whnf, ih.inferIOLamTele]
        | app _ _ => simp only [ih.inferIO, ih.inferIOAppSpine]
        | _ => rfl
      structUnitCert := fun d a b => by
        unfold structUnitCertFinal
        simp only [structUnitHeadFinal_tb h, ih.inferIO, ih.whnf, ih.defeq, ih.iotaCertsSpine]
      proofIrrel := fun d a b => by
        unfold proofIrrelFinal
        simp only [isUnitLikeTyFinal_tb h, ih.inferIO, ih.whnf]
      propIrrel := fun d a b => by
        unfold propIrrelFinal
        simp only [proofFastPairFinal_tb h, ih.inferIO, ih.whnf]
      stuckIrrel := fun d a b => by
        unfold stuckIrrelFinal
        simp only [etaCtorShapeFinal_tb h, ih.inferIO, ih.whnf, ih.structEtaCertWith,
          ih.structUnitCert, ih.proofIrrel]
      defeqStuck := fun d a b => by
        unfold defeqStuckFinal
        simp only [strLitDefEqStepLFinal_tb h, strLitDefEqStepRFinal_tb h,
          ih.defeq, ih.etaCert, ih.defEqList, ih.stuckIrrel, ih.defeqTele]
      whnf := fun d e => by
        unfold whnfFinal
        simp only [unfoldConstHeadFinal_tb h, unfoldDefinitionFinal_tb h, ih.whnf,
          ih.whnfCore, ih.reduceNat]
      iotaCertsSpine := fun d lic ty subsRev args => by
        unfold iotaCertsSpineFinal
        simp only [ih.inferIO, ih.defeq, ih.iotaCertsSpine]
      structEtaProjCerts := fun d T us' targs b lpsT idxs => by
        unfold structEtaProjCertsFinal
        cases idxs with
        | nil => rfl
        | cons i rest =>
          dsimp only
          simp only [ih.iotaCertsSpine, ih.structEtaProjCerts]
          rcases h.find_cases (projFnName T i) with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, h1, h2⟩
          · rw [h1, h2]
          · rw [h1, h2]; rfl
          · rw [h1, h2]
      etaCert := fun d ty₁ body₁ m₁ b => by
        unfold etaCertFinal
        simp only [ih.inferIO, ih.whnf, ih.defeq]
      defEqList := fun d as bs => by
        unfold defEqListFinal
        simp only [ih.defeq, ih.defEqList]
      defeq := fun d r a b => by
        unfold defeqFinal
        simp only [proofFastPairFinal_tb h, classifyCtorPairFinal_tb h,
          closedCtorHeadFinal_tb h, ih.whnf, ih.whnfCore, ih.defeq, ih.defeqCore]
      whnfBetaSpine := fun d cheap fn subsRev args => by
        unfold whnfBetaSpineFinal
        simp only [ih.inferIO, ih.defeq, ih.whnfCore, ih.whnfBetaSpine]
      inferIOAppSpine := fun d fnTy subsRev args => by
        unfold inferIOAppSpineFinal
        simp only [ih.inferIO, ih.defeq, ih.whnf, ih.inferIOAppSpine]
      inferIOForallTele := fun d e fvsRev => by
        unfold inferIOForallTeleFinal
        simp only [ih.inferIO, ih.whnf, ih.inferIOForallTele]
      inferIOLamTele := fun baseDepth k e fvsRev => by
        unfold inferIOLamTeleFinal
        simp only [typeSortPWFinal_tb h, ih.inferIOLamTele, ih.inferIO, ih.whnf]
      defeqTele := fun d isForall a b fvsRev => by
        unfold defeqTeleFinal
        simp only [ih.defeq, ih.defeqTele] }

private structure InferFinalTB (ctx₁ ctx₂ : FinalEnv md) (fuel : Nat) : Prop where
  infer : ∀ d e, inferFinal fuel ctx₁ d e = inferFinal fuel ctx₂ d e
  inferAppSpine : ∀ d fnTy subsRev args,
    inferAppSpineFinal fuel ctx₁ d fnTy subsRev args =
      inferAppSpineFinal fuel ctx₂ d fnTy subsRev args
  inferForallTele : ∀ d e fvsRev,
    inferForallTeleFinal fuel ctx₁ d e fvsRev =
      inferForallTeleFinal fuel ctx₂ d e fvsRev
  inferLamTele : ∀ baseDepth k e fvsRev,
    inferLamTeleFinal fuel ctx₁ baseDepth k e fvsRev =
      inferLamTeleFinal fuel ctx₂ baseDepth k e fvsRev

private theorem inferFinal_thmBlind {ctx₁ ctx₂ : FinalEnv md} (h : FinalThmBlindEq ctx₁ ctx₂) :
    ∀ fuel : Nat, InferFinalTB ctx₁ ctx₂ fuel
  | 0 =>
    { infer := fun _ _ => by simp only [inferFinal]
      inferAppSpine := fun _ _ _ _ => by simp only [inferAppSpineFinal]
      inferForallTele := fun _ _ _ => by simp only [inferForallTeleFinal]
      inferLamTele := fun _ _ _ _ => by simp only [inferLamTeleFinal] }
  | fuel + 1 =>
    let ih := inferFinal_thmBlind h fuel
    let hc := coreFinal_thmBlind h fuel
    { infer := fun d e => by
        unfold inferFinal
        cases e with
        | const n _ =>
          dsimp only
          rcases h.find_cases n with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, h1, h2⟩
          · rw [h1, h2]
          · rw [h1, h2]; rfl
          · rw [h1, h2]
        | lit l =>
          cases l with
          | natVal _ => dsimp only; rw [h.hasNat]
          | strVal _ => dsimp only; rw [h.hasStr]
        | proj sn i pe =>
          simp only [h.findProj?_eq, ih.infer, hc.whnf]
        | forallE _ _ _ => simp only [ih.infer, hc.whnf, ih.inferForallTele]
        | lam _ _ _ => simp only [typeSortPWFinal_tb h, ih.infer, hc.whnf, ih.inferLamTele, hc.inferIO]
        | app _ _ => simp only [ih.infer, ih.inferAppSpine]
        | _ => rfl
      inferAppSpine := fun d fnTy subsRev args => by
        unfold inferAppSpineFinal
        simp only [hc.whnf, ih.infer, hc.defeq, ih.inferAppSpine]
      inferForallTele := fun d e fvsRev => by
        unfold inferForallTeleFinal
        simp only [ih.infer, hc.whnf, ih.inferForallTele]
      inferLamTele := fun baseDepth k e fvsRev => by
        unfold inferLamTeleFinal
        simp only [typeSortPWFinal_tb h, ih.infer, hc.whnf, ih.inferLamTele, hc.inferIO] }

theorem whnfCoreFinal_thmBlind {ctx₁ ctx₂ : FinalEnv md} (h : FinalThmBlindEq ctx₁ ctx₂)
    (fuel d : Nat) (cheap : Bool) (e : Expr md) :
    whnfCoreFinal fuel ctx₁ d cheap e = whnfCoreFinal fuel ctx₂ d cheap e :=
  (coreFinal_thmBlind h fuel).whnfCore d cheap e

theorem whnfFinal_thmBlind {ctx₁ ctx₂ : FinalEnv md} (h : FinalThmBlindEq ctx₁ ctx₂)
    (fuel d : Nat) (e : Expr md) :
    whnfFinal fuel ctx₁ d e = whnfFinal fuel ctx₂ d e :=
  (coreFinal_thmBlind h fuel).whnf d e

theorem inferIOFinal_thmBlind {ctx₁ ctx₂ : FinalEnv md} (h : FinalThmBlindEq ctx₁ ctx₂)
    (fuel d : Nat) (e : Expr md) :
    inferIOFinal fuel ctx₁ d e = inferIOFinal fuel ctx₂ d e :=
  (coreFinal_thmBlind h fuel).inferIO d e

theorem inferFinal_thmBlind_eq {ctx₁ ctx₂ : FinalEnv md} (h : FinalThmBlindEq ctx₁ ctx₂)
    (fuel d : Nat) (e : Expr md) :
    inferFinal fuel ctx₁ d e = inferFinal fuel ctx₂ d e :=
  (inferFinal_thmBlind h fuel).infer d e

theorem isDefEqFinal_thmBlind {ctx₁ ctx₂ : FinalEnv md} (h : FinalThmBlindEq ctx₁ ctx₂)
    (fuel d : Nat) (a b : Expr md) :
    isDefEqFinal fuel ctx₁ d a b = isDefEqFinal fuel ctx₂ d a b :=
  (coreFinal_thmBlind h fuel).defeq d true a b

theorem ensureSortFinal_thmBlind {ctx₁ ctx₂ : FinalEnv md} (h : FinalThmBlindEq ctx₁ ctx₂)
    (fuel d : Nat) (e : Expr md) :
    ensureSortFinal fuel ctx₁ d e = ensureSortFinal fuel ctx₂ d e := by
  unfold ensureSortFinal
  rw [whnfFinal_thmBlind h]

/-! ## Syntactic invariants under `Env.eraseThmVals` -/

private theorem list_all_congr_cf {α : Type} {p q : α → Bool} :
    ∀ {xs : List α}, (∀ x ∈ xs, p x = q x) → xs.all p = xs.all q
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.all_cons, h x List.mem_cons_self,
      list_all_congr_cf (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem punitReady_eraseThmVals (env : Env md) :
    punitReady env.eraseThmVals = punitReady env := by
  unfold punitReady
  congr 1
  · rw [Env.find?_eraseThmVals]
    cases env.find? punitName with | none => rfl | some c => cases c <;> rfl
  · rw [Env.find?_eraseThmVals]
    cases env.find? punitRecName with | none => rfl | some c => cases c <;> rfl

theorem intCtorsSupported_eraseThmVals (env : Env md) :
    intCtorsSupported env.eraseThmVals = intCtorsSupported env := by
  unfold intCtorsSupported
  rw [natLitSupported_eraseThmVals, Env.find?_eraseThmVals_isSome, Env.find?_eraseThmVals_isSome]

theorem boolCtorsSupported_eraseThmVals (env : Env md) :
    boolCtorsSupported env.eraseThmVals = boolCtorsSupported env := by
  unfold boolCtorsSupported
  rw [Env.find?_eraseThmVals_isSome, Env.find?_eraseThmVals_isSome]

theorem strToBASupported_eraseThmVals (env : Env md) :
    strToBASupported env.eraseThmVals = strToBASupported env := by
  unfold strToBASupported
  rw [strLitSupported_eraseThmVals, Env.find?_eraseThmVals_isSome]

theorem strDecEqSupported_eraseThmVals (env : Env md) :
    strDecEqSupported env.eraseThmVals = strDecEqSupported env := by
  unfold strDecEqSupported
  rw [strLitSupported_eraseThmVals, Env.find?_eraseThmVals_isSome,
    Env.find?_eraseThmVals_isSome, Env.find?_eraseThmVals_isSome]

theorem natOpGuard_eraseThmVals (env : Env md) (c : Key md) :
    natOpGuard env.eraseThmVals c = natOpGuard env c := by
  unfold natOpGuard
  rw [natLitSupported_eraseThmVals]
  congr 1
  · congr 1
    apply list_all_congr_cf
    intro n _
    rw [Env.find?_eraseThmVals]
    cases env.find? n with | none => rfl | some ci => cases ci <;> rfl
  · split
    · congr 1
      · rw [Env.find?_eraseThmVals]
        cases env.find? boolTrueName with | none => rfl | some ci => cases ci <;> rfl
      · rw [Env.find?_eraseThmVals]
        cases env.find? boolFalseName with | none => rfl | some ci => cases ci <;> rfl
    · rfl

theorem EnvWF.eraseThmVals {env : Env md} (hwf : EnvWF env) : EnvWF env.eraseThmVals := by
  intro c' hc'
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
  obtain ⟨h1, h2, h3, h4, h5, h6, h8, h9⟩ := hwf c hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [ConstantInfo.eraseThmVal_toConstantVal] using h1
  · simpa only [ConstantInfo.eraseThmVal_toConstantVal] using h2
  · rw [ConstantInfo.eraseThmVal_toConstantVal, Expr.constsResolve_eraseThmVals]; exact h3
  · simpa only [ConstantInfo.eraseThmVal_toConstantVal] using h4
  · intro cv value hint heq
    have hcEq : c = .defnInfo cv value hint := ConstantInfo.eraseThmVal_eq_nonThm_mp heq rfl
    obtain ⟨g1, g2, g3, g4⟩ := h5 cv value hint hcEq
    exact ⟨g1, g2, by rw [Expr.constsResolve_eraseThmVals]; exact g3, g4⟩
  · intro cv mI rP rules heq r hr
    have hcEq : c = .recInfo cv mI rP rules := ConstantInfo.eraseThmVal_eq_nonThm_mp heq rfl
    obtain ⟨g1, g2, g3, g4, g5⟩ := h6 cv mI rP rules hcEq r hr
    refine ⟨g1, g2, by rw [Expr.constsResolve_eraseThmVals]; exact g3, g4, ?_⟩
    intro lvls pins hfr
    obtain ⟨n1, n2, n3, n4⟩ := g5 lvls pins hfr
    exact ⟨n1, n2, fun pin hpin =>
      let ⟨p1, p2, p3, p4⟩ := n3 pin hpin
      ⟨p1, p2, by rw [Expr.constsResolve_eraseThmVals]; exact p3, p4⟩, n4⟩
  · intro tbl heq
    have hcEq : c = .projInfo tbl := ConstantInfo.eraseThmVal_eq_nonThm_mp heq rfl
    obtain ⟨g0, g⟩ := h8 tbl hcEq
    exact ⟨g0, fun i b hb =>
      let ⟨g1, g2, g3, g4⟩ := g i b hb
      ⟨g1, g2, by rw [Expr.constsResolve_eraseThmVals]; exact g3, g4⟩⟩
  · intro cv caps heq
    have hcEq : c = .indInfo cv caps := ConstantInfo.eraseThmVal_eq_nonThm_mp heq rfl
    exact h9 cv caps hcEq

theorem RecCtorsResolved.eraseThmVals {env : Env md} (hrc : RecCtorsResolved env) :
    RecCtorsResolved env.eraseThmVals := by
  intro c' hc' cv mI rP rules heq rl hrl
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
  have hcEq : c = .recInfo cv mI rP rules := ConstantInfo.eraseThmVal_eq_nonThm_mp heq rfl
  rw [Env.find?_eraseThmVals_isSome]
  exact hrc c hc cv mI rP rules hcEq rl hrl

theorem NatOpGuardInv.eraseThmVals {env : Env md} (hnop : NatOpGuardInv env) :
    NatOpGuardInv env.eraseThmVals := by
  intro c hc hst
  rw [natOpGuard_eraseThmVals]
  rw [natOpStored_eraseThmVals] at hst
  exact hnop c hc hst

/-- Theorem-value-blind (`Red.deltaThm`-free) primitive-operation validity contract. -/
abbrev PrimEnableValidND (p : PrimEnable) (env : Env md) : Prop :=
  PrimEnableValid p env.eraseThmVals

theorem PrimEnableValidND.none (env : Env md) : PrimEnableValidND PrimEnable.none env :=
  PrimEnableValid.none env.eraseThmVals

theorem PrimEnableValidND.empty (p : PrimEnable) : PrimEnableValidND p (Env.empty : Env md) :=
  PrimEnableValid.empty p

theorem PrimEnableValidND.weaken_thmBlind {p : PrimEnable} {env env' : Env md}
    (hx : EnvExtThmBlind env env') (hpres : PrimOpsPreserved p env env')
    (h : PrimEnableValidND p env) : PrimEnableValidND p env' :=
  h.weaken hx.toEnvExt_eraseThmVals
    (fun hi k hk => by rw [Env.find?_eraseThmVals, Env.find?_eraseThmVals, hpres.1 hi k hk])
    (fun hb k hk => by rw [Env.find?_eraseThmVals, Env.find?_eraseThmVals, hpres.2.1 hb k hk])
    (fun hs k hk => by rw [Env.find?_eraseThmVals, Env.find?_eraseThmVals, hpres.2.2 hs k hk])

/-! ## Theorem-erased overlay `FinalEnv` and direct `CoreFinal` `ND` soundness -/

/-- Overlay `env.eraseThmVals.consts` at counter `0` onto `ctx.trie`, preserving
every future slot of `ctx.trie` outside `env` and erasing every stored theorem
value inside `env`, without inspecting `KeyTrie` constructors. -/
def eraseOverlayCtx (ctx : FinalEnv md) (env : Env md) : FinalEnv md :=
  { ctx with trie := ctx.trie.overlayList env.eraseThmVals.consts }

theorem finalFind?_overlayList {t : FinalTrie md} (hwf : t.WF) :
    ∀ (l : List (ConstantInfo md)) (k : Key md),
      finalFind? (t.overlayList l) k =
        match l.find? (·.name == k) with
        | some c => some c
        | none => finalFind? t k
  | [], _ => rfl
  | ci :: rest, k => by
    simp only [FinalTrie.overlayList, FinalTrie.overlay, finalFind?, List.find?_cons]
    rw [KeyTrie.find?_insert (FinalTrie.WF_overlayList hwf rest)]
    by_cases hck : ci.name = k
    · have h1 : (k == ci.name) = true := beq_iff_eq.mpr hck.symm
      have h2 : (ci.name == k) = true := beq_iff_eq.mpr hck
      simp only [h1, ↓reduceIte, h2]
    · have h1 : (k == ci.name) = false := beq_false_of_ne (Ne.symm hck)
      have h2 : (ci.name == k) = false := beq_false_of_ne hck
      simp only [h1, Bool.false_eq_true, ↓reduceIte, h2]
      exact finalFind?_overlayList hwf rest k

theorem finalThmBlindEq_eraseOverlayCtx {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF) :
    FinalThmBlindEq ctx (eraseOverlayCtx ctx env) where
  find := fun k => by
    unfold eraseOverlayCtx
    dsimp only
    rw [finalFind?_overlayList hwfT]
    change (finalFind? ctx.trie k).map ConstantInfo.eraseThmVal =
      (match env.eraseThmVals.find? k with
       | some c => some c
       | none => finalFind? ctx.trie k).map ConstantInfo.eraseThmVal
    rw [Env.find?_eraseThmVals]
    cases hf : env.find? k with
    | none => rfl
    | some c =>
      rw [hfa.find hf]
      exact congrArg some (ConstantInfo.eraseThmVal_idemp c).symm
  hasNat := rfl
  caps := rfl

theorem finalEnvAgree_eraseOverlayCtx {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF) :
    FinalEnvAgree env.eraseThmVals (eraseOverlayCtx ctx env) := by
  have htb := finalThmBlindEq_eraseOverlayCtx hfa hwfT
  refine
    { find := fun {k} {c} hf => by
        unfold eraseOverlayCtx; dsimp only
        rw [finalFind?_overlayList hwfT]
        change (match env.eraseThmVals.find? k with | some c' => some c' | none => finalFind? ctx.trie k) = some c
        rw [hf]
      findProj := fun {sn} {i} hsn => by
        rw [Env.find?_eraseThmVals_isSome] at hsn
        rw [← htb.findProj?_eq sn i, hfa.findProj hsn, Env.findProj?_eraseThmVals]
      projFn := fun {T} {j} hT => by
        rw [Env.find?_eraseThmVals_isSome] at hT
        have hrecEq : recInfoOnly (finalFind? (eraseOverlayCtx ctx env).trie (projFnName T j)) =
            recInfoOnly (finalFind? ctx.trie (projFnName T j)) := by
          rcases htb.find_cases (projFnName T j) with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, h1, h2⟩
          · rw [h1, h2]
          · rw [h1, h2]; rfl
          · rw [h1, h2]
        have hrecEnv : recInfoOnly (env.eraseThmVals.find? (projFnName T j)) =
            recInfoOnly (env.find? (projFnName T j)) := by
          rw [Env.find?_eraseThmVals]
          cases env.find? (projFnName T j) with
          | none => rfl
          | some c => cases c <;> rfl
        rw [hrecEq, hrecEnv]
        exact hfa.projFn hT
      hasNat := by rw [← htb.hasNat, hfa.hasNat, natLitSupported_eraseThmVals]
      hasStr := by rw [← htb.hasStr, hfa.hasStr, strLitSupported_eraseThmVals]
      hasPUnit := by rw [← htb.hasPUnit, hfa.hasPUnit, punitReady_eraseThmVals]
      hasIntCtors := fun hi => by
        rw [← htb.prim] at hi
        rw [← htb.hasIntCtors, hfa.hasIntCtors hi, intCtorsSupported_eraseThmVals]
      hasBoolCtors := fun hb => by
        rw [← htb.prim] at hb
        rw [← htb.hasBoolCtors, hfa.hasBoolCtors hb, boolCtorsSupported_eraseThmVals]
      hasStrToBA := fun hs => by
        rw [← htb.prim] at hs
        rw [← htb.hasStrToBA, hfa.hasStrToBA hs, strToBASupported_eraseThmVals]
      hasStrDecEq := fun hs => by
        rw [← htb.prim] at hs
        rw [← htb.hasStrDecEq, hfa.hasStrDecEq hs, strDecEqSupported_eraseThmVals] }

/-- Theorem-value-blind (`Red.deltaThm`-free) soundness of `whnfCoreFinal` (weakened `NatOpGuardInv`). -/
theorem whnfCoreFinal_soundND_natOpt {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    (hprim : PrimEnableValidND ctx.prim env)
    {fuel d : Nat} {cheap : Bool} {e out : Expr md} (he : e.constsResolve env = true)
    (h : whnfCoreFinal fuel ctx d cheap e = .ok out) :
    Rules.RedND env d e out ∧ out.constsResolve env = true := by
  have htb := finalThmBlindEq_eraseOverlayCtx hfa hwfT
  rw [whnfCoreFinal_thmBlind htb] at h
  have ⟨hr, hres⟩ := whnfCoreFinal_sound_natOpt (finalEnvAgree_eraseOverlayCtx hfa hwfT)
    hwf.eraseThmVals hrc.eraseThmVals (fun ho => (hnop (htb.natOps.trans ho)).eraseThmVals) (by exact hprim)
    (by rw [Expr.constsResolve_eraseThmVals]; exact he) h
  rw [Expr.constsResolve_eraseThmVals] at hres
  exact ⟨hr, hres⟩

/-- Theorem-value-blind (`Red.deltaThm`-free) soundness of `whnfCoreFinal`. -/
theorem whnfCoreFinal_soundND {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValidND ctx.prim env)
    {fuel d : Nat} {cheap : Bool} {e out : Expr md} (he : e.constsResolve env = true)
    (h : whnfCoreFinal fuel ctx d cheap e = .ok out) :
    Rules.RedND env d e out ∧ out.constsResolve env = true :=
  whnfCoreFinal_soundND_natOpt hfa hwfT hwf hrc (fun _ => hnop) hprim he h

/-- Theorem-value-blind (`Red.deltaThm`-free) soundness of `whnfFinal` (weakened `NatOpGuardInv`). -/
theorem whnfFinal_soundND_natOpt {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    (hprim : PrimEnableValidND ctx.prim env)
    {fuel d : Nat} {e out : Expr md} (he : e.constsResolve env = true)
    (h : whnfFinal fuel ctx d e = .ok out) :
    Rules.RedND env d e out ∧ out.constsResolve env = true := by
  have htb := finalThmBlindEq_eraseOverlayCtx hfa hwfT
  rw [whnfFinal_thmBlind htb] at h
  have ⟨hr, hres⟩ := whnfFinal_sound_natOpt (finalEnvAgree_eraseOverlayCtx hfa hwfT)
    hwf.eraseThmVals hrc.eraseThmVals (fun ho => (hnop (htb.natOps.trans ho)).eraseThmVals) (by exact hprim)
    (by rw [Expr.constsResolve_eraseThmVals]; exact he) h
  rw [Expr.constsResolve_eraseThmVals] at hres
  exact ⟨hr, hres⟩

/-- Theorem-value-blind (`Red.deltaThm`-free) soundness of `whnfFinal`. -/
theorem whnfFinal_soundND {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValidND ctx.prim env)
    {fuel d : Nat} {e out : Expr md} (he : e.constsResolve env = true)
    (h : whnfFinal fuel ctx d e = .ok out) :
    Rules.RedND env d e out ∧ out.constsResolve env = true :=
  whnfFinal_soundND_natOpt hfa hwfT hwf hrc (fun _ => hnop) hprim he h

/-- Theorem-value-blind (`Red.deltaThm`-free) soundness of `inferIOFinal` (weakened `NatOpGuardInv`). -/
theorem inferIOFinal_soundND_natOpt {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    (hprim : PrimEnableValidND ctx.prim env)
    {fuel d : Nat} {e ty : Expr md} (he : e.constsResolve env = true)
    (h : inferIOFinal fuel ctx d e = .ok ty) :
    Rules.InferND env .io d e ty ∧ ty.constsResolve env = true := by
  have htb := finalThmBlindEq_eraseOverlayCtx hfa hwfT
  rw [inferIOFinal_thmBlind htb] at h
  have ⟨hi, hres⟩ := inferIOFinal_sound_natOpt (finalEnvAgree_eraseOverlayCtx hfa hwfT)
    hwf.eraseThmVals hrc.eraseThmVals (fun ho => (hnop (htb.natOps.trans ho)).eraseThmVals) (by exact hprim)
    (by rw [Expr.constsResolve_eraseThmVals]; exact he) h
  rw [Expr.constsResolve_eraseThmVals] at hres
  exact ⟨hi, hres⟩

/-- Theorem-value-blind (`Red.deltaThm`-free) soundness of `inferIOFinal`. -/
theorem inferIOFinal_soundND {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValidND ctx.prim env)
    {fuel d : Nat} {e ty : Expr md} (he : e.constsResolve env = true)
    (h : inferIOFinal fuel ctx d e = .ok ty) :
    Rules.InferND env .io d e ty ∧ ty.constsResolve env = true :=
  inferIOFinal_soundND_natOpt hfa hwfT hwf hrc (fun _ => hnop) hprim he h

/-- Theorem-value-blind (`Red.deltaThm`-free) soundness of `inferFinal` (weakened `NatOpGuardInv`). -/
theorem inferFinal_soundND_natOpt {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    (hprim : PrimEnableValidND ctx.prim env)
    {fuel d : Nat} {e ty : Expr md} (he : e.constsResolve env = true)
    (h : inferFinal fuel ctx d e = .ok ty) :
    Rules.InferND env .full d e ty ∧ ty.constsResolve env = true := by
  have htb := finalThmBlindEq_eraseOverlayCtx hfa hwfT
  rw [inferFinal_thmBlind_eq htb] at h
  have ⟨hi, hres⟩ := inferFinal_sound_natOpt (finalEnvAgree_eraseOverlayCtx hfa hwfT)
    hwf.eraseThmVals hrc.eraseThmVals (fun ho => (hnop (htb.natOps.trans ho)).eraseThmVals) (by exact hprim)
    (by rw [Expr.constsResolve_eraseThmVals]; exact he) h
  rw [Expr.constsResolve_eraseThmVals] at hres
  exact ⟨hi, hres⟩

/-- Theorem-value-blind (`Red.deltaThm`-free) soundness of `inferFinal`. -/
theorem inferFinal_soundND {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValidND ctx.prim env)
    {fuel d : Nat} {e ty : Expr md} (he : e.constsResolve env = true)
    (h : inferFinal fuel ctx d e = .ok ty) :
    Rules.InferND env .full d e ty ∧ ty.constsResolve env = true :=
  inferFinal_soundND_natOpt hfa hwfT hwf hrc (fun _ => hnop) hprim he h

/-- Theorem-value-blind (`Red.deltaThm`-free) soundness of `isDefEqFinal` (weakened `NatOpGuardInv`). -/
theorem isDefEqFinal_soundND_natOpt {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    (hprim : PrimEnableValidND ctx.prim env)
    {fuel d : Nat} {a b : Expr md}
    (ha : a.constsResolve env = true) (hb : b.constsResolve env = true)
    (h : isDefEqFinal fuel ctx d a b = .ok true) :
    Rules.DefEqND env d a b := by
  have htb := finalThmBlindEq_eraseOverlayCtx hfa hwfT
  rw [isDefEqFinal_thmBlind htb] at h
  exact isDefEqFinal_sound_natOpt (finalEnvAgree_eraseOverlayCtx hfa hwfT)
    hwf.eraseThmVals hrc.eraseThmVals (fun ho => (hnop (htb.natOps.trans ho)).eraseThmVals) (by exact hprim)
    (by rw [Expr.constsResolve_eraseThmVals]; exact ha)
    (by rw [Expr.constsResolve_eraseThmVals]; exact hb) h

/-- Theorem-value-blind (`Red.deltaThm`-free) soundness of `isDefEqFinal`. -/
theorem isDefEqFinal_soundND {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValidND ctx.prim env)
    {fuel d : Nat} {a b : Expr md}
    (ha : a.constsResolve env = true) (hb : b.constsResolve env = true)
    (h : isDefEqFinal fuel ctx d a b = .ok true) :
    Rules.DefEqND env d a b :=
  isDefEqFinal_soundND_natOpt hfa hwfT hwf hrc (fun _ => hnop) hprim ha hb h

/-- Theorem-value-blind (`Red.deltaThm`-free) soundness of `ensureSortFinal` (weakened `NatOpGuardInv`). -/
theorem ensureSortFinal_soundND_natOpt {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    (hprim : PrimEnableValidND ctx.prim env)
    {fuel d : Nat} {e : Expr md} {u : Level} (he : e.constsResolve env = true)
    (h : ensureSortFinal fuel ctx d e = .ok u) :
    Rules.RedND env d e (.sort u) := by
  have htb := finalThmBlindEq_eraseOverlayCtx hfa hwfT
  rw [ensureSortFinal_thmBlind htb] at h
  exact ensureSortFinal_sound_natOpt (finalEnvAgree_eraseOverlayCtx hfa hwfT)
    hwf.eraseThmVals hrc.eraseThmVals (fun ho => (hnop (htb.natOps.trans ho)).eraseThmVals) (by exact hprim)
    (by rw [Expr.constsResolve_eraseThmVals]; exact he) h

/-- Theorem-value-blind (`Red.deltaThm`-free) soundness of `ensureSortFinal`. -/
theorem ensureSortFinal_soundND {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValidND ctx.prim env)
    {fuel d : Nat} {e : Expr md} {u : Level} (he : e.constsResolve env = true)
    (h : ensureSortFinal fuel ctx d e = .ok u) :
    Rules.RedND env d e (.sort u) :=
  ensureSortFinal_soundND_natOpt hfa hwfT hwf hrc (fun _ => hnop) hprim he h

/-- Direct lift of `whnfFinal` into full `Rules.Red X` at any `EnvExtThmBlind env X`. -/
theorem whnfFinal_sound_thmBlind {env X : Env md} {ctx : FinalEnv md}
    (hx : EnvExtThmBlind env X) (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValidND ctx.prim env)
    {fuel d : Nat} {e out : Expr md} (he : e.constsResolve env = true)
    (h : whnfFinal fuel ctx d e = .ok out) :
    Rules.Red X d e out :=
  Rules.redND_to_red hx (whnfFinal_soundND hfa hwfT hwf hrc hnop hprim he h).1

/-- Direct lift of `inferFinal` into full `Rules.Infer X .full` at any `EnvExtThmBlind env X`. -/
theorem inferFinal_sound_thmBlind {env X : Env md} {ctx : FinalEnv md}
    (hx : EnvExtThmBlind env X) (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValidND ctx.prim env)
    {fuel d : Nat} {e ty : Expr md} (he : e.constsResolve env = true)
    (h : inferFinal fuel ctx d e = .ok ty) :
    Rules.Infer X .full d e ty :=
  Rules.inferND_to_infer hx (inferFinal_soundND hfa hwfT hwf hrc hnop hprim he h).1

/-- Direct lift of `isDefEqFinal` into full `Rules.DefEq X` at any `EnvExtThmBlind env X`. -/
theorem isDefEqFinal_sound_thmBlind {env X : Env md} {ctx : FinalEnv md}
    (hx : EnvExtThmBlind env X) (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValidND ctx.prim env)
    {fuel d : Nat} {a b : Expr md}
    (ha : a.constsResolve env = true) (hb : b.constsResolve env = true)
    (h : isDefEqFinal fuel ctx d a b = .ok true) :
    Rules.DefEq X d a b :=
  Rules.defEqND_to_defEq hx (isDefEqFinal_soundND hfa hwfT hwf hrc hnop hprim ha hb h)

/-! ## `mkTrieOfEnv` `CoreFast` `ND` soundness, `rulesJND`, and `fastOpsPack_rulesJND` -/

theorem finalThmBlindEq_mkFinalEnvAt0With_erase (natOps : Bool) (env : Env md) :
    FinalThmBlindEq (mkFinalEnvAt0With natOps (mkTrieOfEnv env))
      (mkFinalEnvAt0With natOps (mkTrieOfEnv env.eraseThmVals)) := by
  have hz1 := AllZeroSlots.mkTrieOfEnv env
  have hz2 := AllZeroSlots.mkTrieOfEnv env.eraseThmVals
  have hag1 := mkTrieOfEnv_agree env
  have hag2 := mkTrieOfEnv_agree env.eraseThmVals
  refine
    { find := fun k => by
        dsimp only [mkFinalEnvAt0With, mkFinalEnvWith]
        rw [hz1.finalFind?_eq k, hz2.finalFind?_eq k, hag1 k, hag2 k, Env.find?_eraseThmVals]
        cases env.find? k with
        | none => rfl
        | some c => exact congrArg some (ConstantInfo.eraseThmVal_idemp c).symm
      hasNat := by
        dsimp only [mkFinalEnvAt0With, mkFinalEnvWith]
        rw [natLitSupportedIdx_eq hag1, natLitSupportedIdx_eq hag2, natLitSupported_eraseThmVals]
      caps := by
        dsimp only [mkFinalEnvAt0With, mkFinalEnvWith]
        rw [strLitSupportedIdx_eq hag1, strLitSupportedIdx_eq hag2, strLitSupported_eraseThmVals,
          punitReadyIdx_eq hag1, punitReadyIdx_eq hag2, punitReady_eraseThmVals] }

theorem finalThmBlindEq_mkFinalEnvAt0_erase (env : Env md) :
    FinalThmBlindEq (mkFinalEnvAt0 (mkTrieOfEnv env))
      (mkFinalEnvAt0 (mkTrieOfEnv env.eraseThmVals)) :=
  finalThmBlindEq_mkFinalEnvAt0With_erase true env

theorem whnfFastNat_mkTrie_soundND {natOps : Bool} {env : Env md} (hSC : StoreClosed env)
    {fuel d : Nat} {e out : Expr md}
    (h : whnfFastP { natOps } fuel (mkTrieOfEnv env) 0 d e = .ok out) :
    Rules.RedND env d e out := by
  rw [← whnfFinal_at0With natOps (AllZeroSlots.mkTrieOfEnv env)] at h
  rw [whnfFinal_thmBlind (finalThmBlindEq_mkFinalEnvAt0With_erase natOps env)] at h
  rw [whnfFinal_at0With natOps (AllZeroSlots.mkTrieOfEnv env.eraseThmVals)] at h
  exact whnfFast_soundP (mkTrieOfEnv_agree env.eraseThmVals) hSC.eraseThmVals
    (by simp [PrimEnableValid]) h

theorem whnfFast_mkTrie_soundND {env : Env md} (hSC : StoreClosed env)
    {fuel d : Nat} {e out : Expr md}
    (h : whnfFast fuel (mkTrieOfEnv env) 0 d e = .ok out) :
    Rules.RedND env d e out :=
  whnfFastNat_mkTrie_soundND (natOps := true) hSC h

theorem inferFastNat_mkTrie_soundND {natOps : Bool} {env : Env md} (hSC : StoreClosed env)
    {fuel d : Nat} {e ty : Expr md}
    (h : inferFastP { natOps } fuel (mkTrieOfEnv env) 0 d e = .ok ty) :
    Rules.InferND env .full d e ty := by
  rw [← inferFinal_eq_at0With natOps (AllZeroSlots.mkTrieOfEnv env)] at h
  rw [inferFinal_thmBlind_eq (finalThmBlindEq_mkFinalEnvAt0With_erase natOps env)] at h
  rw [inferFinal_eq_at0With natOps (AllZeroSlots.mkTrieOfEnv env.eraseThmVals)] at h
  exact inferFast_soundP (mkTrieOfEnv_agree env.eraseThmVals) hSC.eraseThmVals
    (by simp [PrimEnableValid]) h

theorem inferFast_mkTrie_soundND {env : Env md} (hSC : StoreClosed env)
    {fuel d : Nat} {e ty : Expr md}
    (h : inferFast fuel (mkTrieOfEnv env) 0 d e = .ok ty) :
    Rules.InferND env .full d e ty :=
  inferFastNat_mkTrie_soundND (natOps := true) hSC h

theorem isDefEqFastNat_mkTrie_soundND {natOps : Bool} {env : Env md} (hSC : StoreClosed env)
    {fuel d : Nat} {a b : Expr md}
    (h : isDefEqFastP { natOps } fuel (mkTrieOfEnv env) 0 d a b = .ok true) :
    Rules.DefEqND env d a b := by
  rw [← isDefEqFinal_at0With natOps (AllZeroSlots.mkTrieOfEnv env)] at h
  rw [isDefEqFinal_thmBlind (finalThmBlindEq_mkFinalEnvAt0With_erase natOps env)] at h
  rw [isDefEqFinal_at0With natOps (AllZeroSlots.mkTrieOfEnv env.eraseThmVals)] at h
  exact isDefEqFast_soundP (mkTrieOfEnv_agree env.eraseThmVals) hSC.eraseThmVals
    (by simp [PrimEnableValid]) h

theorem isDefEqFast_mkTrie_soundND {env : Env md} (hSC : StoreClosed env)
    {fuel d : Nat} {a b : Expr md}
    (h : isDefEqFast fuel (mkTrieOfEnv env) 0 d a b = .ok true) :
    Rules.DefEqND env d a b :=
  isDefEqFastNat_mkTrie_soundND (natOps := true) hSC h

theorem ensureSortFastNat_mkTrie_soundND {natOps : Bool} {env : Env md} (hSC : StoreClosed env)
    {fuel d : Nat} {e : Expr md} {u : Level}
    (h : ensureSortFastP { natOps } fuel (mkTrieOfEnv env) 0 d e = .ok u) :
    Rules.RedND env d e (.sort u) := by
  rw [← ensureSortFinal_at0With natOps (AllZeroSlots.mkTrieOfEnv env)] at h
  rw [ensureSortFinal_thmBlind (finalThmBlindEq_mkFinalEnvAt0With_erase natOps env)] at h
  rw [ensureSortFinal_at0With natOps (AllZeroSlots.mkTrieOfEnv env.eraseThmVals)] at h
  exact ensureSortFast_soundP (mkTrieOfEnv_agree env.eraseThmVals) hSC.eraseThmVals
    (by simp [PrimEnableValid]) h

theorem ensureSortFast_mkTrie_soundND {env : Env md} (hSC : StoreClosed env)
    {fuel d : Nat} {e : Expr md} {u : Level}
    (h : ensureSortFast fuel (mkTrieOfEnv env) 0 d e = .ok u) :
    Rules.RedND env d e (.sort u) :=
  ensureSortFastNat_mkTrie_soundND (natOps := true) hSC h

/-- **`Red.deltaThm`-free judgement package** (`rulesJND`): identical to `Model.rulesJ`
except every environment-dependent rules judgement runs over `env.eraseThmVals`
(where `Red.deltaThm` is vacuously uninhabited), while `thmValue` still stores
the real annotated proof term `v'`. -/
def Semantics.rulesJND : Semantics.Judgements md where
  annot _env d e e' := Rules.Annot d e e'
  infer env d e t := Rules.InferND env .full d e t
  defeq env d a b := Rules.DefEqND env d a b
  sort env d t u := Rules.RedND env d t (.sort u)
  isZero u := ∀ φ : LevelParam → Nat, Level.eval φ u = 0
  thmValue _ v' := v'

theorem Semantics.judgementsWeaken_rulesJND :
    Semantics.JudgementsWeaken (Semantics.rulesJND (md := md)) where
  annot := fun _ h => h
  infer := fun hx h => Rules.InferND.weaken_thmBlind (EnvExtThmBlind.of_envExt hx) h
  defeq := fun hx h => Rules.DefEqND.weaken_thmBlind (EnvExtThmBlind.of_envExt hx) h
  sort := fun hx h => Rules.RedND.weaken_thmBlind (EnvExtThmBlind.of_envExt hx) h

private theorem liftOptSilent_ok' {α : Type} {o : Option α} {a : α}
    (h : liftOptSilent (md := md) o = .ok a) : o = some a := by
  cases o with
  | none => exact nomatch h
  | some b => exact congrArg some (SilentM.ok.inj h)

private theorem fastOpsSilentNat_annotClosed {natOps : Bool} {fuel : Nat} {pre : Bool}
    {env : Env md} {e e' : Expr md} (hSC : StoreClosed env)
    (h : (fastOpsSilentNat (md := md) natOps fuel pre).annotate env 0 e = .ok e')
    (hfv : e.hasFvar = false) : e'.hasFvar = false :=
  let J0 : Semantics.Judgements md :=
    { annot := fun _ _ _ _ => True
      infer := fun _ _ _ _ => True
      defeq := fun _ _ _ _ => True
      sort := fun _ _ _ _ => True
      isZero := fun _ => True
      thmValue := fun _ v => v }
  let hJ0 : RulesPack J0 :=
    { annot := fun _ _ _ _ _ => trivial
      infer := fun _ _ _ _ _ => trivial
      defeq := fun _ _ _ _ _ => trivial
      sort := fun _ _ _ _ _ => trivial
      isZero := fun _ _ => trivial
      thmValue := fun _ _ => rfl }
  (fastOpsPackNat_of_rulesPack natOps hJ0 fuel pre).annotClosed env e e' hSC h hfv

/-- `fastOpsSilentNat natOps fuel pre` satisfies `FastOpsPack` directly for `Semantics.rulesJND`. -/
theorem fastOpsPackNat_rulesJND (natOps : Bool) (fuel : Nat) (pre : Bool) :
    FastOpsPack (fastOpsSilentNat (md := md) natOps fuel pre) Semantics.rulesJND where
  annot env _d _e _e' hSC h := annotateFast_soundP (mkTrieOfEnv_agree env) hSC h
  annotClosed _env _e _e' hSC h hfv := fastOpsSilentNat_annotClosed hSC h hfv
  infer _env _d _e _t hSC h := inferFastNat_mkTrie_soundND hSC h
  defeq _env _d _a _b hSC h := isDefEqFastNat_mkTrie_soundND hSC h
  sort _env _d _t _u hSC h := ensureSortFastNat_mkTrie_soundND hSC h
  leq _l _r h := Level.leqPure_sound (liftOptSilent_ok' h)

namespace BlockRun

/-- The first-order checker operations are sound theorem-blind, into
`Semantics.rulesJND` with weak-head reduction into `Rules.RedND`. -/
theorem opsPackW_fastNat_rulesJND (natOps : Bool) (fuel : Nat) (pre : Bool) :
    OpsPackW excObsSilent (fastOpsSilentNat (md := md) natOps fuel pre) Semantics.rulesJND
      Rules.RedND StoreClosed :=
  let hF := fastOpsPackNat_rulesJND (md := md) natOps fuel pre
  { pred := blockEnvPred_storeClosed
    annot := hF.annot
    annotClosed := hF.annotClosed
    infer := hF.infer
    defeq := hF.defeq
    defeqRefl := fun env d e _ => isDefEqFastP_refl_ne_false { natOps } fuel (mkTrieOfEnv env) 0 d e
    sort := hF.sort
    leq := hF.leq
    whnf := fun _ _ _ _ hSC h => whnfFastNat_mkTrie_soundND hSC h }

/-- **The first-order uniform installer is sound**, theorem-blind. -/
theorem checkBlockFast_rulesJND {natOps : Bool}
    {env env₂ : Env md} (hSC : StoreClosed env) {block : List (ConstantInfo md)} {nP : Nat}
    {p₀ : BlockParts md} (hparts : blockParts?FO nP block = some p₀)
    (h : checkBlockFast env block p₀ natOps = .ok env₂) :
    DeclUniformRunJ Semantics.rulesJND Rules.RedND env block nP env₂ ∧ StoreClosed env₂ := by
  rw [blockParts?FO_eq] at hparts
  rw [checkBlockFast_eq env block p₀ natOps] at h
  exact checkBlock_sound (opsPackW_fastNat_rulesJND natOps fastCheckFuel false) hSC hparts h

end BlockRun

/-- `fastOpsSilent fuel pre` satisfies `FastOpsPack` directly for `Semantics.rulesJND`. -/
theorem fastOpsPack_rulesJND (fuel : Nat) (pre : Bool) :
    FastOpsPack (fastOpsSilent (md := md) fuel pre) Semantics.rulesJND :=
  fastOpsPackNat_rulesJND true fuel pre

/-! ## `FinalCheck` declaration-step soundness directly into `Semantics.rulesJND` -/

theorem checkConstantValFinal_rulesJND_natOpt
    {ctx : FinalEnv md} {limit : Nat} {env : Env md}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF) (hag : EnvAgree ctx.trie limit env)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    (hprim : PrimEnableValidND ctx.prim env)
    {fuel : Nat} {pre : Bool} {cv cv' : ConstantVal md}
    (h : checkConstantValFinal fuel pre ctx limit cv = .ok cv') :
    ∃ type', cv' = { cv with type := type' } ∧ ConstantValRunJ Semantics.rulesJND env cv type' := by
  unfold checkConstantValFinal at h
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
  rw [constsResolveIdx_eq hag] at h
  by_cases hcr0 : cv.type.constsResolve env = true
  case neg => simp [hcr0] at h
  simp only [hcr0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  cases hann : annotateFinal fuel ctx pre 0 cv.type with
  | error _ => simp only [hann] at h; exact nomatch h
  | ok type' =>
    simp only [hann] at h
    by_cases hlp : (type'.allLevelParamsDefined cv.levelParams &&
        Bool.casesOn (motive := fun _ => Bool) pre
          (cv.type.allLevelParamsDefined cv.levelParams) true) = true
    case neg => simp [hlp] at h
    simp only [hlp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨hlp2, _⟩ := Bool.and_eq_true _ _ |>.mp hlp
    obtain ⟨hAnnR, hcr⟩ := annotateFinal_sound_natOpt hfa hwf hrc hnop hcr0 hann
    cases hinf : inferFinal fuel ctx 0 type' with
    | error _ => simp only [hinf] at h; exact nomatch h
    | ok stype =>
      simp only [hinf] at h
      obtain ⟨hInfR, hstRes⟩ := inferFinal_soundND_natOpt hfa hwfT hwf hrc hnop hprim hcr hinf
      cases hsort : ensureSortFinal fuel ctx 0 stype with
      | error _ => simp only [hsort] at h; exact nomatch h
      | ok u =>
        simp only [hsort] at h
        obtain rfl := SilentM.ok.inj h
        exact ⟨type', rfl, hnone, hresF, hpshF, hnd, hlb, hfvF,
          hAnnR, hlp2, hcr, stype, u, hInfR,
          ensureSortFinal_soundND_natOpt hfa hwfT hwf hrc hnop hprim hstRes hsort⟩

theorem checkConstantValFinal_rulesJND
    {ctx : FinalEnv md} {limit : Nat} {env : Env md}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF) (hag : EnvAgree ctx.trie limit env)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValidND ctx.prim env)
    {fuel : Nat} {pre : Bool} {cv cv' : ConstantVal md}
    (h : checkConstantValFinal fuel pre ctx limit cv = .ok cv') :
    ∃ type', cv' = { cv with type := type' } ∧ ConstantValRunJ Semantics.rulesJND env cv type' :=
  checkConstantValFinal_rulesJND_natOpt hfa hwfT hag hwf hrc (fun _ => hnop) hprim h

theorem certifyNatEqsFinal_rulesJND_natOpt
    {ctx : FinalEnv md} {env : Env md}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    (hprim : PrimEnableValidND ctx.prim env) {fuel : Nat} :
    ∀ {eqs : List (Expr md × Expr md)},
      (∀ eq ∈ eqs, eq.1.constsResolve env = true ∧ eq.2.constsResolve env = true) →
      certifyNatEqsFinal fuel ctx eqs = .ok true →
      NatEqsRunJ Semantics.rulesJND env eqs
  | [], _, _ => fun _ h => nomatch h
  | eq :: rest, hres, h => by
    unfold certifyNatEqsFinal at h
    cases hde : isDefEqFinal fuel ctx 2 eq.1 eq.2 with
    | error _ => simp only [hde] at h; exact nomatch h
    | ok b =>
      simp only [hde] at h
      cases b with
      | false => exact nomatch h
      | true =>
        intro e he
        rcases List.mem_cons.mp he with heq | he'
        · rw [heq]
          obtain ⟨h1, h2⟩ := hres eq List.mem_cons_self
          exact isDefEqFinal_soundND_natOpt hfa hwfT hwf hrc hnop hprim h1 h2 hde
        · exact certifyNatEqsFinal_rulesJND_natOpt hfa hwfT hwf hrc hnop hprim
            (fun x hx => hres x (List.mem_cons_of_mem eq hx)) h e he'

theorem certifyNatEqsFinal_rulesJND
    {ctx : FinalEnv md} {env : Env md}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValidND ctx.prim env) {fuel : Nat}
    {eqs : List (Expr md × Expr md)}
    (hres : ∀ eq ∈ eqs, eq.1.constsResolve env = true ∧ eq.2.constsResolve env = true)
    (h : certifyNatEqsFinal fuel ctx eqs = .ok true) :
    NatEqsRunJ Semantics.rulesJND env eqs :=
  certifyNatEqsFinal_rulesJND_natOpt hfa hwfT hwf hrc (fun _ => hnop) hprim hres h

private theorem constsResolve_divModCertApplied_nd {env : Env md} {proofS : Expr md}
    {hyps : List (Expr md)} (hnat : natLitSupported env = true)
    (hp : proofS.constsResolve env = true)
    (hh : hyps.all (·.constsResolve env) = true) :
    (divModCertApplied proofS hyps).constsResolve env = true := by
  have hn : (env.find? natName).isSome = true := (constsResolve_natLit_of_supported hnat).1
  have hbase : (Expr.app (.app proofS (.fvar 0 (.const natName [])))
      (.fvar 1 (.const natName []))).constsResolve env = true := by
    simp only [Expr.constsResolve, hp, hn, Bool.and_self]
  unfold divModCertApplied
  cases hyps with
  | nil => exact hbase
  | cons h1 rest =>
    cases rest with
    | nil =>
      simp only [List.all_cons, List.all_nil, Bool.and_true] at hh
      simp only [Expr.constsResolve, hp, hn, hh, Bool.and_self]
    | cons h2 rest2 =>
      cases rest2 with
      | nil =>
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hh
        simp only [Expr.constsResolve, hp, hn, hh.1, hh.2, Bool.and_self]
      | cons _ _ => exact hbase

private theorem checkDivModAppliedFinal_rulesJND
    {ctx : FinalEnv md} {env : Env md}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    (hprim : PrimEnableValidND ctx.prim env)
    {fuel : Nat} {pre : Bool} {applied rhs : Expr md}
    (hAppRes : applied.constsResolve env = true) (hRhsRes : rhs.constsResolve env = true)
    (h : checkDivModAppliedFinal fuel pre ctx applied rhs = .ok true) :
    ∃ appliedA tp,
      Semantics.rulesJND.annot env 4 applied appliedA ∧
      Semantics.rulesJND.infer env 4 appliedA tp ∧
      Semantics.rulesJND.defeq env 4 tp rhs := by
  unfold checkDivModAppliedFinal at h
  cases hann : annotateFinal fuel ctx pre 4 applied with
  | error _ => simp only [hann] at h; exact nomatch h
  | ok appliedA =>
    simp only [hann] at h
    obtain ⟨hAnnR, hAppARes⟩ := annotateFinal_sound_natOpt hfa hwf hrc hnop hAppRes hann
    cases hinf : inferFinal fuel ctx 4 appliedA with
    | error _ => simp only [hinf] at h; exact nomatch h
    | ok tp =>
      simp only [hinf] at h
      obtain ⟨hInfR, hTpRes⟩ := inferFinal_soundND_natOpt hfa hwfT hwf hrc hnop hprim hAppARes hinf
      exact ⟨appliedA, tp, hAnnR, hInfR,
        isDefEqFinal_soundND_natOpt hfa hwfT hwf hrc hnop hprim hTpRes hRhsRes h⟩

theorem checkDivModCertsFinal_rulesJND_natOpt
    {ctx : FinalEnv md} {limit : Nat} {env : Env md}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF) (hag : EnvAgree ctx.trie limit env)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    (hprim : PrimEnableValidND ctx.prim env)
    {fuel : Nat} {pre : Bool} {c : Key md} {annVal : Expr md}
    (hnat : natLitSupported env = true) :
    ∀ {stmts : List (List (Expr md) × Expr md)} {proofs : List (Expr md)},
      checkDivModCertsFinal fuel pre ctx limit c annVal stmts proofs = .ok true →
      (stmts.zip proofs).all (fun p => divModCertGuard env c annVal p.1.1 p.1.2 p.2) = true ∧
      DivModCertsJ Semantics.rulesJND env c annVal stmts proofs
  | [], [], _ => ⟨rfl, .nil⟩
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | (hyps, eqE) :: srest, proof :: prest, h => by
    unfold checkDivModCertsFinal at h
    simp only [exprSubstConstAllFO_eq, exprSubstConst0FO_eq, substConst0List_eq,
      looseBVarsBoundedFO_eq, hasFvarFO_eq, exprAllLevelParamsDefinedFO_eq,
      constsResolveIdx_eq hag, allExprsResolveIdx_eq hag] at h
    have hgd :
        ((Expr.substConstAll c annVal proof).looseBVarsBounded 0 &&
          !(Expr.substConstAll c annVal proof).hasFvar &&
          (Expr.substConstAll c annVal proof).allLevelParamsDefined [] &&
          (Expr.substConstAll c annVal proof).constsResolve env &&
          (hyps.map (Expr.substConst0 c annVal)).all (·.constsResolve env) &&
          (Expr.substConst0 c annVal eqE).constsResolve env) =
        divModCertGuard env c annVal hyps eqE proof := rfl
    rw [hgd] at h
    by_cases hg : divModCertGuard env c annVal hyps eqE proof = true
    case neg => simp [hg] at h
    rw [if_pos hg] at h
    have hspRes : (Expr.substConstAll c annVal proof).constsResolve env = true := by
      unfold divModCertGuard at hg
      simp only [Bool.and_eq_true] at hg; exact hg.1.1.2
    have hhypsRes : (hyps.map (Expr.substConst0 c annVal)).all (·.constsResolve env) = true := by
      unfold divModCertGuard at hg
      simp only [Bool.and_eq_true] at hg; exact hg.1.2
    have hRhsRes : (Expr.substConst0 c annVal eqE).constsResolve env = true := by
      unfold divModCertGuard at hg
      simp only [Bool.and_eq_true] at hg; exact hg.2
    have hAppRes : (divModCertApplied (Expr.substConstAll c annVal proof)
        (hyps.map (Expr.substConst0 c annVal))).constsResolve env = true :=
      constsResolve_divModCertApplied_nd hnat hspRes hhypsRes
    split at h
    · exact nomatch h
    · rename_i ok hst
      cases ok with
      | false => exact nomatch h
      | true =>
        have hstep : ∃ appliedA tp,
            Semantics.rulesJND.annot env 4
              (divModCertApplied (Expr.substConstAll c annVal proof)
                (hyps.map (Expr.substConst0 c annVal))) appliedA ∧
            Semantics.rulesJND.infer env 4 appliedA tp ∧
            Semantics.rulesJND.defeq env 4 tp (Expr.substConst0 c annVal eqE) := by
          cases ha1 : checkDivModAppliedFinal fuel pre ctx
              (divModCertApplied (Expr.substConstAll c annVal proof)
                (hyps.map (Expr.substConst0 c annVal)))
              (Expr.substConst0 c annVal eqE) with
          | error _ =>
            simp only [ha1] at hst
            by_cases hp : pre = true
            · rw [if_pos hp] at hst
              exact checkDivModAppliedFinal_rulesJND hfa hwfT hwf hrc hnop hprim hAppRes hRhsRes hst
            · rw [if_neg hp] at hst; exact nomatch hst
          | ok ok1 =>
            simp only [ha1] at hst
            cases ok1 with
            | true =>
              exact checkDivModAppliedFinal_rulesJND hfa hwfT hwf hrc hnop hprim hAppRes hRhsRes ha1
            | false =>
              dsimp only at hst
              by_cases hp : pre = true
              · rw [if_pos hp] at hst
                exact checkDivModAppliedFinal_rulesJND hfa hwfT hwf hrc hnop hprim hAppRes hRhsRes hst
              · rw [if_neg hp] at hst; exact nomatch hst
        obtain ⟨appliedA, tp, hA, hI, hD⟩ := hstep
        obtain ⟨hrestG, hrestJ⟩ :=
          checkDivModCertsFinal_rulesJND_natOpt hfa hwfT hag hwf hrc hnop hprim hnat h
        exact ⟨by simp only [List.zip_cons_cons, List.all_cons, hg, hrestG, Bool.and_self],
          .cons hg hA hI hD hrestJ⟩

theorem checkDivModCertsFinal_rulesJND
    {ctx : FinalEnv md} {limit : Nat} {env : Env md}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF) (hag : EnvAgree ctx.trie limit env)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValidND ctx.prim env)
    {fuel : Nat} {pre : Bool} {c : Key md} {annVal : Expr md}
    (hnat : natLitSupported env = true)
    {stmts : List (List (Expr md) × Expr md)} {proofs : List (Expr md)}
    (h : checkDivModCertsFinal fuel pre ctx limit c annVal stmts proofs = .ok true) :
    (stmts.zip proofs).all (fun p => divModCertGuard env c annVal p.1.1 p.1.2 p.2) = true ∧
    DivModCertsJ Semantics.rulesJND env c annVal stmts proofs :=
  checkDivModCertsFinal_rulesJND_natOpt hfa hwfT hag hwf hrc (fun _ => hnop) hprim hnat h

/-- **Per-declaration step soundness for `checkDeclTrieFinal` directly into `rulesJND`**
with weakened `NatOpGuardInv` (vacuous when `ctx.natOps = false`). -/
theorem checkDeclTrieFinal_step_rulesJND_natOpt
    {ctx ctx' : FinalEnv md} (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {limit limit' : Nat} {env env' : Env md} {d : Declaration md}
    (hag : EnvAgree ctx.trie limit env) (hnla : NoLateAux ctx.trie limit)
    (hcaps : FinalCapsMatch ctx env) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    (hprim : PrimEnableValidND ctx.prim env)
    (h : checkDeclTrieFinal fuel pre ev (ctx, limit, env) d = .ok (ctx', limit', env')) :
    ctx'.trie = ctx.trie ∧
    ctx'.prim = ctx.prim ∧
    limit ≤ limit' ∧
    EnvAgree ctx.trie limit' env' ∧
    FinalCapsMatch ctx' env' ∧
    RecCtorsResolved env' ∧
    PrimOpsPreserved ctx.prim env env' ∧
    (env' = env ∨
     DeclRunJ Semantics.rulesJND (DeclUniformRunJ Semantics.rulesJND Rules.RedND env) env d env') := by
  have hfa : FinalEnvAgree env ctx := FinalEnvAgree.of_caps hinv hag hnla hcaps
  have hSC : StoreClosed env := StoreClosed.of_envWF hwf
  unfold checkDeclTrieFinal at h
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
    by_cases hct : (cv.name.isCompilerTrust || (ctx.prim.any && keyIsEnabledPrimOpFO ctx.prim cv.name)) = true
    · rw [if_pos hct] at h; exact nomatch h
    rw [if_neg hct] at h
    have hnotPrim : ¬ (ctx.prim.any && keyIsEnabledPrimOpFO ctx.prim cv.name) = true :=
      fun hp => hct (Bool.or_eq_true _ _ |>.mpr (Or.inr hp))
    cases hccv : checkConstantValFinal fuel pre ctx limit cv with
    | error _ => simp only [hccv] at h; exact nomatch h
    | ok cv' =>
      simp only [hccv] at h
      obtain ⟨type', rfl, hcvJ⟩ :=
        checkConstantValFinal_rulesJND_natOpt hfa hwfT hag hwf hrc hnop hprim hccv
      have htypeRes : type'.constsResolve env = true := hcvJ.2.2.2.2.2.2.2.2.1
      cases hdef : checkDefnValFinal fuel pre ctx limit env
          { cv with type := type' } value hint with
      | error _ => simp only [hdef] at h; exact nomatch h
      | ok res =>
        obtain ⟨ctx2, limit2, env2, value'⟩ := res
        simp only [hdef] at h
        unfold checkDefnValFinal at hdef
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
        rw [constsResolveIdx_eq hag] at hdef
        by_cases hcr0 : value.constsResolve env = true
        case neg => simp [hcr0] at hdef
        simp only [hcr0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdef
        cases hannv : annotateFinal fuel ctx pre 0 value with
        | error _ => simp only [hannv] at hdef; exact nomatch hdef
        | ok jv =>
          simp only [hannv] at hdef
          by_cases hlpv : (jv.allLevelParamsDefined cv.levelParams &&
              Bool.casesOn (motive := fun _ => Bool) pre
                (value.allLevelParamsDefined cv.levelParams) true) = true
          case neg => simp [hlpv] at hdef
          simp only [hlpv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdef
          obtain ⟨hlpv2, _⟩ := Bool.and_eq_true _ _ |>.mp hlpv
          obtain ⟨hAnnV, hcrv⟩ := annotateFinal_sound_natOpt hfa hwf hrc hnop hcr0 hannv
          cases hinfv : inferFinal fuel ctx 0 jv with
          | error _ => simp only [hinfv] at hdef; exact nomatch hdef
          | ok vtype =>
            simp only [hinfv] at hdef
            obtain ⟨hInfV, hvtyRes⟩ := inferFinal_soundND_natOpt hfa hwfT hwf hrc hnop hprim hcrv hinfv
            cases hdev : isDefEqFinal fuel ctx 0 vtype type' with
            | error _ => simp only [hdev] at hdef; exact nomatch hdef
            | ok bde =>
              simp only [hdev] at hdef
              cases bde with
              | false => exact nomatch hdef
              | true =>
                cases hsl : slotAdvance? ctx.trie limit
                    (.defnInfo { cv with type := type' } jv hint) with
                | none => simp only [hsl] at hdef; exact nomatch hdef
                | some lim2 =>
                  simp only [hsl] at hdef
                  have hq := SilentM.ok.inj hdef
                  have hc2 : refreshFinalEnvCaps ctx lim2 = ctx2 := congrArg Prod.fst hq
                  have hl2 : lim2 = limit2 := congrArg (fun p => p.2.1) hq
                  have he2 : (⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩ : Env md) = env2 :=
                    congrArg (fun p => p.2.2.1) hq
                  have hv2 : jv = value' := congrArg (fun p => p.2.2.2) hq
                  subst hc2; subst hl2; subst he2; subst hv2
                  have hsucc := slotAdvance?_eq_succ hsl
                  subst hsucc
                  obtain ⟨_, hag2⟩ := hag.step_slot hinv hsl
                  obtain ⟨htrie2, hcaps2⟩ := FinalCapsMatch.refresh hag hag2 (Nat.le_succ limit) hcaps
                  have hrc2 : RecCtorsResolved ⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩ :=
                    hrc.cons_nonRec (fun _ _ _ _ h0 => nomatch h0)
                  have hpres2 : PrimOpsPreserved ctx.prim env ⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩ :=
                    PrimOpsPreserved.cons_of_guard (ci := .defnInfo { cv with type := type' } jv hint) hnotPrim
                  have hvfJ : ValueFrontRunJ Semantics.rulesJND env cv value type' jv :=
                    ⟨hlbv, hfvvF, hAnnV, hlpv2, hcrv, vtype, hInfV,
                      isDefEqFinal_soundND_natOpt hfa hwfT hwf hrc hnop hprim hvtyRes htypeRes hdev⟩
                  have hnat :
                      (natOpNames.contains cv.name = true →
                        natOpGuard ⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩ cv.name = true ∧
                        (natOpDeps cv.name).all
                          (natOpStoredOk ⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩) = true ∧
                        NatEqsRunJ Semantics.rulesJND env
                          ((natOpEquations 0 cv.name).map fun eq =>
                            (Expr.substConst0 cv.name jv eq.1,
                             Expr.substConst0 cv.name jv eq.2))) ∧
                      ((if natDivModNames.contains cv.name then
                        match checkDivModEvidenceFinal fuel pre ev ctx limit (limit + 1)
                            cv.name jv with
                        | .ok _ => .ok (refreshFinalEnvCaps ctx (limit + 1), limit + 1,
                            ⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩)
                        | .error _ => .error ()
                      else .ok (refreshFinalEnvCaps ctx (limit + 1), limit + 1,
                          ⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩)) :
                        SilentM md (FinalEnv md × Nat × Env md)) =
                        .ok (ctx', limit', env') := by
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
                      by_cases heqr : allNatOpEqsResolveIdx ctx.trie limit
                          ((natOpEquations 0 cv.name).map fun eq =>
                            (Expr.substConst0 cv.name jv eq.1,
                             Expr.substConst0 cv.name jv eq.2)) = true
                      case neg => simp [heqr] at h
                      simp only [heqr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                      cases hcert : certifyNatEqsFinal fuel ctx
                          ((natOpEquations 0 cv.name).map fun eq =>
                            (Expr.substConst0 cv.name jv eq.1,
                             Expr.substConst0 cv.name jv eq.2)) with
                      | error _ => simp only [hcert] at h; exact nomatch h
                      | ok okB =>
                        simp only [hcert] at h
                        cases okB with
                        | false => exact nomatch h
                        | true =>
                          exact ⟨fun _ => ⟨hg1, hg2,
                            certifyNatEqsFinal_rulesJND_natOpt hfa hwfT hwf hrc hnop hprim
                              (allNatOpEqsResolveIdx_spec hag heqr) hcert⟩, h⟩
                    · rw [if_neg hno] at h
                      exact ⟨fun hc => absurd hc hno, h⟩
                  obtain ⟨hnatJ, hdiv⟩ := hnat
                  by_cases hdm : natDivModNames.contains cv.name = true
                  · rw [if_pos hdm] at hdiv
                    cases hde2 : checkDivModEvidenceFinal fuel pre ev ctx limit (limit + 1)
                        cv.name jv with
                    | error _ => simp only [hde2] at hdiv; exact nomatch hdiv
                    | ok u =>
                      cases u; simp only [hde2] at hdiv
                      have ht := SilentM.ok.inj hdiv
                      have hcEq : refreshFinalEnvCaps ctx (limit + 1) = ctx' := congrArg Prod.fst ht
                      have hlEq : limit + 1 = limit' := congrArg (fun p => p.2.1) ht
                      have heEq : (⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩ : Env md) = env' :=
                        congrArg (fun p => p.2.2) ht
                      subst hcEq; subst hlEq; subst heEq
                      refine ⟨htrie2, refreshFinalEnvCaps_prim ctx (limit + 1), Nat.le_succ limit,
                        hag2, hcaps2, hrc2, hpres2,
                        Or.inr ⟨type', jv, hcvJ, hvfJ, rfl, hnatJ, fun _ => ?_⟩⟩
                      unfold checkDivModEvidenceFinal at hde2
                      simp only [evidenceProofsFO_eq, divModCertStmtsFO_eq] at hde2
                      rw [hcaps.1, divModEnvGuardIdx_eq hag2] at hde2
                      by_cases hdg : (natLitSupported env && divModEnvGuard
                          ⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩ cv.name) = true
                      case neg => simp [hdg] at hde2
                      rw [if_pos hdg] at hde2
                      obtain ⟨hnatEnv, hdg'⟩ := (Bool.and_eq_true _ _).mp hdg
                      cases hp : evidenceProofs ev cv.name with
                      | none => simp only [hp] at hde2; exact nomatch hde2
                      | some proofs =>
                        simp only [hp] at hde2
                        cases hcs : checkDivModCertsFinal fuel pre ctx limit cv.name jv
                            (divModCertStmts cv.name) proofs with
                        | error _ => simp only [hcs] at hde2; exact nomatch hde2
                        | ok okc =>
                          simp only [hcs] at hde2
                          cases okc with
                          | false => exact nomatch hde2
                          | true =>
                            obtain ⟨hcg, hcj⟩ :=
                              checkDivModCertsFinal_rulesJND_natOpt hfa hwfT hag hwf hrc hnop hprim hnatEnv hcs
                            exact ⟨hdg', proofs, hcg, hcj⟩
                  · rw [if_neg hdm] at hdiv
                    have ht := SilentM.ok.inj hdiv
                    have hcEq : refreshFinalEnvCaps ctx (limit + 1) = ctx' := congrArg Prod.fst ht
                    have hlEq : limit + 1 = limit' := congrArg (fun p => p.2.1) ht
                    have heEq : (⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩ : Env md) = env' :=
                      congrArg (fun p => p.2.2) ht
                    subst hcEq; subst hlEq; subst heEq
                    exact ⟨htrie2, refreshFinalEnvCaps_prim ctx (limit + 1), Nat.le_succ limit,
                      hag2, hcaps2, hrc2, hpres2,
                      Or.inr ⟨type', jv, hcvJ, hvfJ, rfl, hnatJ, fun hc => absurd hc hdm⟩⟩
  | thmDecl cv value =>
    dsimp only at h
    by_cases hct : (cv.name.isCompilerTrust || (ctx.prim.any && keyIsEnabledPrimOpFO ctx.prim cv.name)) = true
    · rw [if_pos hct] at h; exact nomatch h
    rw [if_neg hct] at h
    have hnotPrim : ¬ (ctx.prim.any && keyIsEnabledPrimOpFO ctx.prim cv.name) = true :=
      fun hp => hct (Bool.or_eq_true _ _ |>.mpr (Or.inr hp))
    cases hccv : checkConstantValFinal fuel pre ctx limit cv with
    | error _ => simp only [hccv] at h; exact nomatch h
    | ok cv' =>
      simp only [hccv] at h
      obtain ⟨type', rfl, hcvJ⟩ :=
        checkConstantValFinal_rulesJND_natOpt hfa hwfT hag hwf hrc hnop hprim hccv
      have htypeRes : type'.constsResolve env = true := hcvJ.2.2.2.2.2.2.2.2.1
      unfold checkThmValFinal at h
      simp only [looseBVarsBoundedFO_eq, hasFvarFO_eq, exprAllLevelParamsDefinedFO_eq] at h
      cases hst : inferFinal fuel ctx 0 type' with
      | error _ => simp only [hst] at h; exact nomatch h
      | ok stype =>
        simp only [hst] at h
        obtain ⟨hStR, hstRes⟩ := inferFinal_soundND_natOpt hfa hwfT hwf hrc hnop hprim htypeRes hst
        cases hsort : ensureSortFinal fuel ctx 0 stype with
        | error _ => simp only [hsort] at h; exact nomatch h
        | ok u =>
          simp only [hsort] at h
          by_cases hz0 : Level.isAlwaysZero u = true
          case neg => simp [hz0] at h
          case pos =>
            simp only [hz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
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
            rw [constsResolveIdx_eq hag] at h
            by_cases hcr0 : value.constsResolve env = true
            case neg => simp [hcr0] at h
            simp only [hcr0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            cases hannv : annotateFinal fuel ctx pre 0 value with
            | error _ => simp only [hannv] at h; exact nomatch h
            | ok jv =>
              simp only [hannv] at h
              by_cases hlpv : (jv.allLevelParamsDefined cv.levelParams &&
                  Bool.casesOn (motive := fun _ => Bool) pre
                    (value.allLevelParamsDefined cv.levelParams) true) = true
              case neg => simp [hlpv] at h
              simp only [hlpv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              obtain ⟨hlpv2, _⟩ := Bool.and_eq_true _ _ |>.mp hlpv
              obtain ⟨hAnnV, hcrv⟩ := annotateFinal_sound_natOpt hfa hwf hrc hnop hcr0 hannv
              cases hinfv : inferFinal fuel ctx 0 jv with
              | error _ => simp only [hinfv] at h; exact nomatch h
              | ok vtype =>
                simp only [hinfv] at h
                obtain ⟨hInfV, hvtyRes⟩ := inferFinal_soundND_natOpt hfa hwfT hwf hrc hnop hprim hcrv hinfv
                cases hdev : isDefEqFinal fuel ctx 0 vtype type' with
                | error _ => simp only [hdev] at h; exact nomatch h
                | ok bde =>
                  simp only [hdev] at h
                  cases bde with
                  | false => exact nomatch h
                  | true =>
                    cases hsl : slotAdvance? ctx.trie limit
                        (.thmInfo { cv with type := type' } jv) with
                    | none => simp only [hsl] at h; exact nomatch h
                    | some lim' =>
                      simp only [hsl] at h
                      have ht := SilentM.ok.inj h
                      have hcEq : refreshFinalEnvCaps ctx lim' = ctx' := congrArg Prod.fst ht
                      have hlEq : lim' = limit' := congrArg (fun p => p.2.1) ht
                      have heEq : (⟨.thmInfo { cv with type := type' } jv :: env.consts⟩ : Env md) = env' :=
                        congrArg (fun p => p.2.2) ht
                      subst hcEq; subst hlEq; subst heEq
                      have hsucc := slotAdvance?_eq_succ hsl
                      subst hsucc
                      obtain ⟨_, hag'⟩ := hag.step_slot hinv hsl
                      obtain ⟨htrie', hcaps'⟩ :=
                        FinalCapsMatch.refresh hag hag' (Nat.le_succ limit) hcaps
                      have hrc' : RecCtorsResolved ⟨.thmInfo { cv with type := type' } jv :: env.consts⟩ :=
                        hrc.cons_nonRec (fun _ _ _ _ h0 => nomatch h0)
                      have hpres' : PrimOpsPreserved ctx.prim env ⟨.thmInfo { cv with type := type' } jv :: env.consts⟩ :=
                        PrimOpsPreserved.cons_of_guard (ci := .thmInfo { cv with type := type' } jv) hnotPrim
                      refine ⟨htrie', refreshFinalEnvCaps_prim ctx (limit + 1), Nat.le_succ limit,
                        hag', hcaps', hrc', hpres',
                        Or.inr ⟨type', jv, hcvJ,
                          ⟨stype, u, hStR,
                            ensureSortFinal_soundND_natOpt hfa hwfT hwf hrc hnop hprim hstRes hsort,
                            Level.isAlwaysZero_sound hz0⟩,
                          ⟨hlbv, hfvvF, hAnnV, hlpv2, hcrv, vtype, hInfV,
                            isDefEqFinal_soundND_natOpt hfa hwfT hwf hrc hnop hprim hvtyRes htypeRes hdev⟩,
                          rfl⟩⟩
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
      cases hccv : checkConstantValFinal fuel pre ctx limit cv with
      | error _ => simp only [hccv] at h; exact nomatch h
      | ok _ =>
        simp only [hccv] at h
        have ht := SilentM.ok.inj h
        have hcEq : ctx = ctx' := congrArg Prod.fst ht
        have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
        have heEq : env = env' := congrArg (fun p => p.2.2) ht
        subst hcEq; subst hlEq; subst heEq
        exact ⟨rfl, rfl, Nat.le_refl _, hag, hcaps, hrc, PrimOpsPreserved.refl ctx.prim env, Or.inl rfl⟩
    · rw [if_neg hct] at h
      by_cases hcta : (cv.name.isCompilerTrustAxiom || (ctx.prim.any && keyIsEnabledPrimOpFO ctx.prim cv.name)) = true
      · rw [if_pos hcta] at h; exact nomatch h
      rw [if_neg hcta] at h
      have hnotPrim : ¬ (ctx.prim.any && keyIsEnabledPrimOpFO ctx.prim cv.name) = true :=
        fun hp => hcta (Bool.or_eq_true _ _ |>.mpr (Or.inr hp))
      cases hccv : checkConstantValFinal fuel pre ctx limit cv with
      | error _ => simp only [hccv] at h; exact nomatch h
      | ok cv' =>
        simp only [hccv] at h
        obtain ⟨type', rfl, hcvJ⟩ :=
          checkConstantValFinal_rulesJND_natOpt hfa hwfT hag hwf hrc hnop hprim hccv
        have htypeRes : type'.constsResolve env = true := hcvJ.2.2.2.2.2.2.2.2.1
        unfold checkOpaqueValFinal at h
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
        rw [constsResolveIdx_eq hag] at h
        by_cases hcr0 : value.constsResolve env = true
        case neg => simp [hcr0] at h
        simp only [hcr0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hannv : annotateFinal fuel ctx pre 0 value with
        | error _ => simp only [hannv] at h; exact nomatch h
        | ok jv =>
          simp only [hannv] at h
          by_cases hlpv : (jv.allLevelParamsDefined cv.levelParams &&
              Bool.casesOn (motive := fun _ => Bool) pre
                (value.allLevelParamsDefined cv.levelParams) true) = true
          case neg => simp [hlpv] at h
          simp only [hlpv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨hlpv2, _⟩ := Bool.and_eq_true _ _ |>.mp hlpv
          obtain ⟨hAnnV, hcrv⟩ := annotateFinal_sound_natOpt hfa hwf hrc hnop hcr0 hannv
          cases hinfv : inferFinal fuel ctx 0 jv with
          | error _ => simp only [hinfv] at h; exact nomatch h
          | ok vtype =>
            simp only [hinfv] at h
            obtain ⟨hInfV, hvtyRes⟩ := inferFinal_soundND_natOpt hfa hwfT hwf hrc hnop hprim hcrv hinfv
            cases hdev : isDefEqFinal fuel ctx 0 vtype type' with
            | error _ => simp only [hdev] at h; exact nomatch h
            | ok bde =>
              simp only [hdev] at h
              cases bde with
              | false => exact nomatch h
              | true =>
                cases hsl : slotAdvance? ctx.trie limit (.axiomInfo { cv with type := type' }) with
                | none => simp only [hsl] at h; exact nomatch h
                | some lim' =>
                  simp only [hsl] at h
                  have ht := SilentM.ok.inj h
                  have hcEq : refreshFinalEnvCaps ctx lim' = ctx' := congrArg Prod.fst ht
                  have hlEq : lim' = limit' := congrArg (fun p => p.2.1) ht
                  have heEq : (⟨.axiomInfo { cv with type := type' } :: env.consts⟩ : Env md) = env' :=
                    congrArg (fun p => p.2.2) ht
                  subst hcEq; subst hlEq; subst heEq
                  have hsucc := slotAdvance?_eq_succ hsl
                  subst hsucc
                  obtain ⟨_, hag'⟩ := hag.step_slot hinv hsl
                  obtain ⟨htrie', hcaps'⟩ :=
                    FinalCapsMatch.refresh hag hag' (Nat.le_succ limit) hcaps
                  have hrc' : RecCtorsResolved ⟨.axiomInfo { cv with type := type' } :: env.consts⟩ :=
                    hrc.cons_nonRec (fun _ _ _ _ h0 => nomatch h0)
                  have hpres' : PrimOpsPreserved ctx.prim env ⟨.axiomInfo { cv with type := type' } :: env.consts⟩ :=
                    PrimOpsPreserved.cons_of_guard (ci := .axiomInfo { cv with type := type' }) hnotPrim
                  exact ⟨htrie', refreshFinalEnvCaps_prim ctx (limit + 1), Nat.le_succ limit,
                    hag', hcaps', hrc', hpres',
                    Or.inr ⟨type', jv, hcvJ,
                      ⟨hlbv, hfvvF, hAnnV, hlpv2, hcrv, vtype, hInfV,
                        isDefEqFinal_soundND_natOpt hfa hwfT hwf hrc hnop hprim hvtyRes htypeRes hdev⟩,
                      rfl⟩⟩
  | axiomDecl cv =>
    dsimp only at h
    by_cases hqs : (cv.name == quotSoundName) = true
    · rw [if_pos hqs] at h
      by_cases hpin : ConstantInfo.canonEq (.axiomInfo cv)
          (quotBasis.getD 4 (.axiomInfo default)) = true
      · rw [if_pos hpin] at h
        have ht := SilentM.ok.inj h
        have hcEq : ctx = ctx' := congrArg Prod.fst ht
        have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
        have heEq : env = env' := congrArg (fun p => p.2.2) ht
        subst hcEq; subst hlEq; subst heEq
        exact ⟨rfl, rfl, Nat.le_refl _, hag, hcaps, hrc, PrimOpsPreserved.refl ctx.prim env, Or.inl rfl⟩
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
        cases hccv : checkConstantValFinal fuel pre ctx limit cv with
        | error _ => simp only [hccv] at h; exact nomatch h
        | ok _ =>
          simp only [hccv] at h
          have ht := SilentM.ok.inj h
          have hcEq : ctx = ctx' := congrArg Prod.fst ht
          have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
          have heEq : env = env' := congrArg (fun p => p.2.2) ht
          subst hcEq; subst hlEq; subst heEq
          exact ⟨rfl, rfl, Nat.le_refl _, hag, hcaps, hrc, PrimOpsPreserved.refl ctx.prim env, Or.inl rfl⟩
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
        have ht := SilentM.ok.inj h
        have hcEq : ctx = ctx' := congrArg Prod.fst ht
        have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
        have heEq : env = env' := congrArg (fun p => p.2.2) ht
        subst hcEq; subst hlEq; subst heEq
        exact ⟨rfl, rfl, Nat.le_refl _, hag, hcaps, hrc, PrimOpsPreserved.refl ctx.prim env, Or.inl rfl⟩
    rw [if_neg hct] at h
    by_cases hcto : cv.name.isCompilerTrustOpaque = true
    · rw [if_pos hcto] at h; exact nomatch h
    rw [if_neg hcto] at h
    cases hccv : checkConstantValFinal fuel pre ctx limit cv with
    | error _ => simp only [hccv] at h; exact nomatch h
    | ok cvA =>
      simp only [hccv] at h
      obtain ⟨type', rfl, hcvJ⟩ :=
        checkConstantValFinal_rulesJND_natOpt hfa hwfT hag hwf hrc hnop hprim hccv
      rw [stdAxiomOkIdx_eq hag] at h
      by_cases hstd : stdAxiomOk env { cv with type := type' } = true
      · rw [if_pos hstd] at h
        cases hsl : slotAdvance? ctx.trie limit (.axiomInfo { cv with type := type' }) with
        | none => simp only [hsl] at h; exact nomatch h
        | some lim' =>
          simp only [hsl] at h
          have ht := SilentM.ok.inj h
          have hcEq : refreshFinalEnvCaps ctx lim' = ctx' := congrArg Prod.fst ht
          have hlEq : lim' = limit' := congrArg (fun p => p.2.1) ht
          have heEq : (⟨.axiomInfo { cv with type := type' } :: env.consts⟩ : Env md) = env' :=
            congrArg (fun p => p.2.2) ht
          subst hcEq; subst hlEq; subst heEq
          have hsucc := slotAdvance?_eq_succ hsl
          subst hsucc
          obtain ⟨_, hag'⟩ := hag.step_slot hinv hsl
          obtain ⟨htrie', hcaps'⟩ :=
            FinalCapsMatch.refresh hag hag' (Nat.le_succ limit) hcaps
          have hrc' : RecCtorsResolved ⟨.axiomInfo { cv with type := type' } :: env.consts⟩ :=
            hrc.cons_nonRec (fun _ _ _ _ h0 => nomatch h0)
          exact ⟨htrie', refreshFinalEnvCaps_prim ctx (limit + 1), Nat.le_succ limit,
            hag', hcaps', hrc', PrimOpsPreserved.cons_stdAxiom hstd,
            Or.inr (Or.inr ⟨type', hcvJ, Or.inl ⟨hstd, rfl⟩⟩)⟩
      · rw [if_neg hstd] at h
        by_cases hpc : (cv.name == propextName || cv.name == choiceName) = true
        · rw [if_pos hpc] at h; exact nomatch h
        rw [if_neg hpc] at h
        by_cases htol : (cv.name == sorryAxName) = true
        · rw [if_pos htol] at h
          have ht := SilentM.ok.inj h
          have hcEq : ctx = ctx' := congrArg Prod.fst ht
          have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
          have heEq : env = env' := congrArg (fun p => p.2.2) ht
          subst hcEq; subst hlEq; subst heEq
          exact ⟨rfl, rfl, Nat.le_refl _, hag, hcaps, hrc, PrimOpsPreserved.refl ctx.prim env, Or.inl rfl⟩
        · rw [if_neg htol] at h; exact nomatch h
  | basisDecl kind =>
    dsimp only at h
    obtain ⟨htrie', hprim', hle', hag', hcaps', hrc', hpres', hbr⟩ :=
      checkBasisDeclFinal_sound hinv hag hcaps hrc h
    exact ⟨htrie', hprim', hle', hag', hcaps', hrc', hpres', Or.inr hbr⟩
  | indDecl block nP =>
    dsimp only at h
    rw [indShapeOkIdx_eq hag] at h
    by_cases hsh : indShapeOk env.find? block = true
    case neg => simp [hsh] at h
    simp only [hsh, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hpin : basisPinHit block with
    | some kind =>
      simp only [hpin] at h
      obtain ⟨htrie', hprim', hle', hag', hcaps', hrc', hpres', hbr⟩ :=
        checkBasisDeclFinal_sound hinv hag hcaps hrc h
      refine ⟨htrie', hprim', hle', hag', hcaps', hrc', hpres', Or.inr ?_⟩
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
          DeclUniformRunJ Semantics.rulesJND Rules.RedND env block nP e2 →
          ((let k := e2.consts.length - env.consts.length
           let added := e2.consts.take k
           if e2.consts.drop k == env.consts then
             if !addedNoBackAuxIdx ctx.trie limit added ||
                 (ctx.prim.any && constListTouchesPrimOpFO ctx.prim added) then .error ()
             else
               match slotAdvanceRev? ctx.trie limit added with
               | some limit' =>
                 if addedRecCtorsOkIdx ctx.trie limit' added then
                   .ok (refreshFinalEnvCaps ctx limit', limit', e2)
                 else .error ()
               | none => .error ()
           else .error ()) : SilentM md (FinalEnv md × Nat × Env md)) = .ok (ctx', limit', env') →
          ctx'.trie = ctx.trie ∧
          ctx'.prim = ctx.prim ∧
          limit ≤ limit' ∧
          EnvAgree ctx.trie limit' env' ∧
          FinalCapsMatch ctx' env' ∧
          RecCtorsResolved env' ∧
          PrimOpsPreserved ctx.prim env env' ∧
          (env' = env ∨
           DeclRunJ Semantics.rulesJND (DeclUniformRunJ Semantics.rulesJND Rules.RedND env) env (.indDecl block nP) env') := by
        intro e2 hind hfin
        dsimp only at hfin
        generalize e2.consts.length - env.consts.length = k at hfin
        by_cases hdrop : (e2.consts.drop k == env.consts) = true
        · rw [if_pos hdrop] at hfin
          by_cases hnb : addedNoBackAuxIdx ctx.trie limit (e2.consts.take k) = true
          case neg => simp [hnb] at hfin
          simp only [hnb, Bool.not_true, Bool.false_or] at hfin
          by_cases hpr : (ctx.prim.any && constListTouchesPrimOpFO ctx.prim (e2.consts.take k)) = true
          · rw [if_pos hpr] at hfin; exact nomatch hfin
          rw [if_neg hpr] at hfin
          cases hsl : slotAdvanceRev? ctx.trie limit (e2.consts.take k) with
          | none => simp only [hsl] at hfin; exact nomatch hfin
          | some lim' =>
            simp only [hsl] at hfin
            by_cases hrcOk : addedRecCtorsOkIdx ctx.trie lim' (e2.consts.take k) = true
            · rw [if_pos hrcOk] at hfin
              have ht := SilentM.ok.inj hfin
              have hcEq : refreshFinalEnvCaps ctx lim' = ctx' := congrArg Prod.fst ht
              have hlEq : lim' = limit' := congrArg (fun p => p.2.1) ht
              have heEq : e2 = env' := congrArg (fun p => p.2.2) ht
              subst hcEq; subst hlEq; subst heEq
              have hsplitConsts : e2.consts = e2.consts.take k ++ env.consts := by
                rw [← eq_of_beq hdrop, List.take_append_drop]
              have hsplit : e2 = ⟨e2.consts.take k ++ env.consts⟩ := by
                cases e2; simp only [Env.mk.injEq]; exact hsplitConsts
              have hle' : limit ≤ lim' := slotAdvanceList?_le hsl
              have hag' : EnvAgree ctx.trie lim' e2 := by
                rw [hsplit]
                exact hag.step_slots_rev hinv hsl
              obtain ⟨htrie', hcaps'⟩ := FinalCapsMatch.refresh hag hag' hle' hcaps
              have hpres' : PrimOpsPreserved ctx.prim env e2 := by
                rw [hsplit]; exact PrimOpsPreserved.append_of_guard hpr
              have hkeep : ∀ key, (env.find? key).isSome = true → (e2.find? key).isSome = true := by
                intro key hk
                cases hf : env.find? key with
                | none => rw [hf] at hk; exact nomatch hk
                | some ci => rw [envAgree_mono_find hag hag' hle' hf]; rfl
              have hrc' : RecCtorsResolved e2 :=
                RecCtorsResolved.of_added hag' hrc hsplitConsts hkeep hrcOk
              refine ⟨htrie', refreshFinalEnvCaps_prim ctx lim', hle', hag', hcaps', hrc', hpres', Or.inr ?_⟩
              show (match basisPinHit block with
                | some kind => DeclBasisRun env kind e2
                | none => DeclUniformRunJ Semantics.rulesJND Rules.RedND env block nP e2)
              rw [hpin]
              exact hind
            · rw [if_neg hrcOk] at hfin; exact nomatch hfin
        · rw [if_neg hdrop] at hfin; exact nomatch hfin
      cases hparts : blockParts?FO nP block with
      | none => simp only [hparts] at h; exact nomatch h
      | some p =>
        simp only [hparts] at h
        cases hres : checkBlockFast env block p ctx.natOps with
        | error _ => simp only [hres] at h; exact nomatch h
        | ok e2 =>
          simp only [hres] at h
          exact hfinish e2 (BlockRun.checkBlockFast_rulesJND hSC hparts hres).1 h
  | quotDecl k cv =>
    dsimp only at h
    by_cases hqp : quotPinHit k cv = true
    case neg => rw [if_neg hqp] at h; exact nomatch h
    rw [if_pos hqp] at h
    cases k with
    | type =>
      dsimp only at h
      obtain ⟨htrie', hprim', hle', hag', hcaps', hrc', hpres', hbr⟩ :=
        checkBasisDeclFinal_sound hinv hag hcaps hrc h
      exact ⟨htrie', hprim', hle', hag', hcaps', hrc', hpres', Or.inr hbr⟩
    | ctor | lift | ind | sound =>
      dsimp only at h
      have ht := SilentM.ok.inj h
      have hcEq : ctx = ctx' := congrArg Prod.fst ht
      have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
      have heEq : env = env' := congrArg (fun p => p.2.2) ht
      subst hcEq; subst hlEq; subst heEq
      exact ⟨rfl, rfl, Nat.le_refl _, hag, hcaps, hrc, PrimOpsPreserved.refl ctx.prim env, Or.inl rfl⟩

/-- **Per-declaration step soundness for `checkDeclTrieFinal` directly into `rulesJND`**:
using ONLY syntactic leaf invariants (`FinalTrieInv`, `ctx.trie.WF`, `EnvAgree`,
`NoLateAux`, `FinalCapsMatch`, `EnvWF`, `RecCtorsResolved`, `NatOpGuardInv`,
`PrimEnableValidND`) — with NO `EnvModelT` and NO `ThmValOk` on the leaf — every
accepted declaration step preserves the shard invariants and yields either a no-op
(`env' = env`) or a `Red.deltaThm`-free `DeclRunJ rulesJND (DeclUniformRunJ rulesJND Rules.RedND env)` step. -/
theorem checkDeclTrieFinal_step_rulesJND
    {ctx ctx' : FinalEnv md} (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {limit limit' : Nat} {env env' : Env md} {d : Declaration md}
    (hag : EnvAgree ctx.trie limit env) (hnla : NoLateAux ctx.trie limit)
    (hcaps : FinalCapsMatch ctx env) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValidND ctx.prim env)
    (h : checkDeclTrieFinal fuel pre ev (ctx, limit, env) d = .ok (ctx', limit', env')) :
    ctx'.trie = ctx.trie ∧
    ctx'.prim = ctx.prim ∧
    limit ≤ limit' ∧
    EnvAgree ctx.trie limit' env' ∧
    FinalCapsMatch ctx' env' ∧
    RecCtorsResolved env' ∧
    PrimOpsPreserved ctx.prim env env' ∧
    (env' = env ∨
     DeclRunJ Semantics.rulesJND (DeclUniformRunJ Semantics.rulesJND Rules.RedND env) env d env') :=
  checkDeclTrieFinal_step_rulesJND_natOpt hinv hwfT hag hnla hcaps hwf hrc (fun _ => hnop) hprim h

end Ix.Kernel
