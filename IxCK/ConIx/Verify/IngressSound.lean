import IxCK.ConIx.ABI
import IxCK.ConIx.Audit.CoreCapstone
import IxCK.Kernel.Audit.NativeAudit
import IxCK.Kernel.Verify.Cached.NativeABIRef

/-!
# Soundness of `ConIx-KHM` Ingress, Accept-Only Fallback, & 7-Root `ConIxABI` (`IxCK.ConIx.Verify.IngressSound`)

Seals Track 2 + Track 3 of `ConIx-KHM` (`Ix 0.6.0` "Bourbaki") end-to-end:
1. **`.olean` Packed-Region Disjointness (`P1-1`):** Proves `parseOleanRegionSet_disjoint` —
   every accepted `"OLPK"` multi-module region set yields in-bounds headers with strict
   pairwise disjointness (`regions[j].bufEnd ≤ regions[k].bufStart` for `j < k`).
2. **`arenaToHExpr_wf` & Accept-Only Fallback Soundness (`Fallback.lean`):**
   - Proves `(arenaToHExpr lvlFuel fuel a e).Wf` unconditionally;
   - Proves `checkValPairHExprNative_sound` and `checkTypeOnlyHExprNative_sound` by
     refining directly into `Ix.Kernel.checkHDeclPairCached_sound`, `hConstsResolveAtC_sound`,
     `annotateCached_sound`, `inferCached_sound`, and `ensureSortCached_sound`;
   - Proves `checkTaskFastWithFallback_accept_cases` and `checkTaskFastWithNativeCtx_accept_cases`:
     `FallbackAcceptOutcome` holds ONLY when either `ConIx-KHM`'s fast path returned
     `acceptVerdict32` (`FastAcceptOutcome`) OR verified `IxCK.Kernel.Checker.Native` accepted;
   - Proves `checkDeclSeqNativeFallback_envModelTU` via `checkDeclNativeSeq_envModelTU`.
3. **Radix Scheduler (`Order.lean`) & `ConIxABI` (`ABI.lean`) Soundness:**
   - Proves `checkConIxBatchLoop_all_accept`: a batch result `< conixDeclineBit` certifies
     that EVERY task in `[lo, hi)` returned `fallbackAccept (0)` (never `fallbackReject`,
     never `fallbackDecline`, never a deferred `taskFlagPhaseADecline` sentinel);
   - Proves exact `CFK1` equivalence `conixLoadChunks_cfk1_eq`, `conix_check_batch_cfk1_eq`,
     and `conix_check_batch_cached_cfk1_eq` delegating straight into `Ix.Kernel.nativeABI_envModelT`
     and `Ix.Kernel.nativeABICached_envModelT`!
-/

set_option autoImplicit false

namespace Ix.ConIx.Verify

open Ix.ConIx
open Ix.ConIx.Audit
open Ix.Kernel (CheckMode Env Expr HExpr Key Level LevelParam ConstantVal ConstantInfo
  Declaration ReducibilityHint FinalHEnv CheckCache WorkerCache Evidences CachedCheckState
  PhaseAEnv EnvWF RecCtorsResolved NatOpGuardInv FinalHEnvInv FinalHEnvAgree HEnvAgree
  FinalHCapsMatch EnvThmEquiv SetTheory reservedBasisNames falseName emptyName
  natOpNames natDivModNames natOpGuard natOpDeps natOpStoredOk natOpEquations
  cfk1Magic cfCheckErrBit nativeEnvEmpty nativeEnvAddBatch nativeLoadChunks
  nativeCheckBatch nativeCheckBatchCached nativeWorkerCacheEmpty nativeEnvTaskCount
  hConstsResolveAtC annotateCached inferCached ensureSortCached checkHDeclPairCached
  checkDeclNativeSeq checkHDeclPairCached_sound hConstsResolveAtC_sound
  annotateCached_sound inferCached_sound ensureSortCached_sound
  checkDeclNativeSeq_envModelTU nativeABI_envModelT nativeABICached_envModelT
  mkTrieOfEnv)
open Ix.Kernel.Semantics (ConstantValRunJ ValueFrontRunJ NatEqsRunJ DivModCertRunJ
  DeclDefnRunJ DeclThmRunJ DeclOpaqueRunJ DeclRunJ DeclsRunJ IndRoutesJ DeclUniformRunJ)
open Ix.Kernel.Model (rulesJ EnvModelT EnvModelTU)

universe w

private local instance (priority := high) : BEq UInt8 := ⟨beqU8⟩
private local instance (priority := high) : BEq UInt32 := ⟨beqU32⟩
private local instance (priority := high) : BEq UInt64 := ⟨beqU64⟩
private local instance (priority := high) : BEq Nat := ⟨Nat.beq⟩
private local instance (priority := high) : BEq Bool := ⟨beqBool⟩

/-! ## Section 1: `.olean` Bounds & Pairwise Disjointness (`P1-1` Formal Proof) -/

private theorem natBle_true_le {a b : Nat} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

private theorem natBlt_false_le {a b : Nat} (h : Nat.blt a b = false) : b ≤ a := by
  have hlt : ¬ (a < b) := by
    intro hlt
    have : Nat.blt a b = true := by
      unfold Nat.blt; exact Nat.ble_eq_true_of_le hlt
    rw [this] at h; exact Bool.noConfusion h
  omega

private theorem natBeq_true_eq {a b : Nat} (h : Nat.beq a b = true) : a = b :=
  Nat.eq_of_beq_eq_true h

private theorem olean_ite_ok_bounds :
    ∀ {c : Bool} {r : OleanRegionDesc},
      (if c = true then ({} : OleanRegionDesc) else r).ok = true →
      r.ok = true ∧ (if c = true then ({} : OleanRegionDesc) else r) = r := by
  intro c r h
  cases c with
  | true => exact Bool.noConfusion h
  | false => exact ⟨h, rfl⟩

/-- Every accepted `.olean` header (`parseOleanHeaderAt`) witnesses exact buffer bounds
`bufEnd ≤ bs.size`, `bufStart + 96 ≤ bufEnd`, and exact `(bufStart, bufEnd)` fields. -/
theorem parseOleanHeaderAt_bounds {bs : Array UInt8} {bufStart bufEnd : Nat}
    (hok : (parseOleanHeaderAt bs bufStart bufEnd).ok = true) :
    bufEnd ≤ bs.size ∧
    bufStart + 96 ≤ bufEnd ∧
    (parseOleanHeaderAt bs bufStart bufEnd).bufStart = bufStart ∧
    (parseOleanHeaderAt bs bufStart bufEnd).bufEnd = bufEnd := by
  unfold parseOleanHeaderAt at hok ⊢
  dsimp only at hok ⊢
  cases hG : (!Nat.ble bufEnd bs.size || Nat.blt (bufEnd - bufStart) (oleanBaseHeaderLen + 8)) with
  | true => rw [hG] at hok; exact Bool.noConfusion hok
  | false =>
    rw [hG] at hok
    simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
    obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hG
    have hEndLe : bufEnd ≤ bs.size := by
      cases hb : Nat.ble bufEnd bs.size with
      | true => exact natBle_true_le hb
      | false => rw [hb] at h1; exact Bool.noConfusion h1
    have hSzGe : 96 ≤ bufEnd - bufStart := natBlt_false_le h2
    have hStartEnd : bufStart + 96 ≤ bufEnd := by omega
    obtain ⟨hok1, heq1⟩ := olean_ite_ok_bounds hok
    rw [heq1]
    obtain ⟨hok2, heq2⟩ := olean_ite_ok_bounds hok1
    rw [heq2]
    obtain ⟨hok3, heq3⟩ := olean_ite_ok_bounds hok2
    rw [heq3]
    obtain ⟨hok4, heq4⟩ := olean_ite_ok_bounds hok3
    rw [heq4]
    obtain ⟨hok5, heq5⟩ := olean_ite_ok_bounds hok4
    rw [heq5]
    obtain ⟨_, heq6⟩ := olean_ite_ok_bounds hok5
    rw [heq6]
    exact ⟨hEndLe, hStartEnd, rfl, rfl⟩

/-- Inductive invariant for `parsePackedOleanLoop`: all accumulated regions are valid,
non-empty (`bufStart + 96 ≤ bufEnd`), bounded by `prevEnd ≤ bs.size`, and pairwise disjoint. -/
def OleanRegionsDisjoint (bsSize bound : Nat) (regs : Array OleanRegionDesc) : Prop :=
  (∀ (i : Nat) (hi : i < regs.size),
    regs[i].ok = true ∧
    regs[i].bufStart + 96 ≤ regs[i].bufEnd ∧
    regs[i].bufEnd ≤ bound ∧
    regs[i].bufEnd ≤ bsSize) ∧
  (∀ (j k : Nat) (hj : j < regs.size) (hk : k < regs.size),
    j < k → regs[j].bufEnd ≤ regs[k].bufStart)

private theorem oleanRegionsDisjoint_push {bsSize prevEnd mOff mEnd : Nat}
    {regs : Array OleanRegionDesc} {d : OleanRegionDesc}
    (hInv : OleanRegionsDisjoint bsSize prevEnd regs)
    (hPrev : prevEnd ≤ mOff)
    (hEndBs : mEnd ≤ bsSize)
    (hDok : d.ok = true)
    (hDspan : mOff + 96 ≤ mEnd)
    (hDs : d.bufStart = mOff) (hDe : d.bufEnd = mEnd) :
    OleanRegionsDisjoint bsSize mEnd (regs.push d) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    rw [Array.size_push] at hi
    by_cases hlt : i < regs.size
    · rw [Array.getElem_push_lt hlt]
      have hOld := hInv.1 i hlt
      exact ⟨hOld.1, hOld.2.1, by omega, hOld.2.2.2⟩
    · have hiEq : i = regs.size := by omega
      subst hiEq
      rw [Array.getElem_push_eq, hDs, hDe]
      exact ⟨hDok, hDspan, Nat.le_refl _, hEndBs⟩
  · intro j k hj hk hjk
    rw [Array.size_push] at hj hk
    by_cases hklt : k < regs.size
    · have hjlt : j < regs.size := by omega
      rw [Array.getElem_push_lt hjlt, Array.getElem_push_lt hklt]
      exact hInv.2 j k hjlt hklt hjk
    · have hkEq : k = regs.size := by omega
      have hjlt : j < regs.size := by omega
      subst hkEq
      rw [Array.getElem_push_lt hjlt, Array.getElem_push_eq, hDs]
      have hOld := hInv.1 j hjlt
      exact Nat.le_trans hOld.2.2.1 hPrev

theorem parsePackedOleanLoop_disjoint (bs : Array UInt8) (nMods dirBase dirStride : Nat) :
    ∀ (rem i prevEnd : Nat) (acc out : Array OleanRegionDesc),
      OleanRegionsDisjoint bs.size prevEnd acc →
      parsePackedOleanLoop bs nMods dirBase dirStride rem i prevEnd acc = (true, out) →
      ∃ endBound, OleanRegionsDisjoint bs.size endBound out
  | 0, _, prevEnd, acc, out, hInv, h => by
    cases h; exact ⟨prevEnd, hInv⟩
  | rem + 1, i, prevEnd, acc, out, hInv, h => by
    unfold parsePackedOleanLoop at h
    dsimp only at h
    split at h
    · cases h; exact ⟨prevEnd, hInv⟩
    · cases hCond : (!(bsReadU64LE bs bs.size (dirBase + i * dirStride)).1 ||
          !(bsReadU64LE bs bs.size (dirBase + i * dirStride + 8)).1 ||
          !Nat.ble prevEnd (bsReadU64LE bs bs.size (dirBase + i * dirStride)).2.toNat ||
          !Nat.ble ((bsReadU64LE bs bs.size (dirBase + i * dirStride)).2.toNat +
                    (bsReadU64LE bs bs.size (dirBase + i * dirStride + 8)).2.toNat) bs.size) with
      | true => rw [hCond] at h; cases h
      | false =>
        rw [hCond] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨h123, _⟩ := Bool.or_eq_false_iff.mp hCond
        obtain ⟨_, hPrevB⟩ := Bool.or_eq_false_iff.mp h123
        have hPrevLe : prevEnd ≤ (bsReadU64LE bs bs.size (dirBase + i * dirStride)).2.toNat := by
          cases hb : Nat.ble prevEnd (bsReadU64LE bs bs.size (dirBase + i * dirStride)).2.toNat with
          | true => exact natBle_true_le hb
          | false => rw [hb] at hPrevB; exact Bool.noConfusion hPrevB
        let mOffN := (bsReadU64LE bs bs.size (dirBase + i * dirStride)).2.toNat
        let mEndN := mOffN + (bsReadU64LE bs bs.size (dirBase + i * dirStride + 8)).2.toNat
        cases hDok : (parseOleanHeaderAt bs mOffN mEndN).ok with
        | false =>
          have hNotT : (!(parseOleanHeaderAt bs mOffN mEndN).ok) = true := by rw [hDok]; rfl
          change (if (!(parseOleanHeaderAt bs mOffN mEndN).ok) = true then _ else _) = _ at h
          rw [hNotT] at h; cases h
        | true =>
          have hNotF : (!(parseOleanHeaderAt bs mOffN mEndN).ok) = false := by rw [hDok]; rfl
          change (if (!(parseOleanHeaderAt bs mOffN mEndN).ok) = true then _ else _) = _ at h
          rw [hNotF] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨hBEnd, hBSpan, hBs, hBe⟩ := parseOleanHeaderAt_bounds hDok
          have hInv' := oleanRegionsDisjoint_push hInv hPrevLe hBEnd hDok hBSpan hBs hBe
          exact parsePackedOleanLoop_disjoint bs nMods dirBase dirStride rem (i + 1) mEndN _ out hInv' h

/-- **Pass-3 Sys `P1-1` Machine-Checked Disjointness Theorem (`parseOleanRegionSet_disjoint`):**
Whenever `parseOleanRegionSet bs` succeeds (`ok = true`), every returned `.olean` region is
valid, non-empty (`bufStart + 96 ≤ bufEnd ≤ bs.size`), and strictly pairwise disjoint
(`regions[j].bufEnd ≤ regions[k].bufStart` for all `j < k`). -/
theorem parseOleanRegionSet_disjoint {bs : Array UInt8}
    (hok : (parseOleanRegionSet bs).ok = true) :
    (∀ (i : Nat) (hi : i < (parseOleanRegionSet bs).regions.size),
      (parseOleanRegionSet bs).regions[i].ok = true ∧
      (parseOleanRegionSet bs).regions[i].bufStart + 96 ≤ (parseOleanRegionSet bs).regions[i].bufEnd ∧
      (parseOleanRegionSet bs).regions[i].bufEnd ≤ bs.size) ∧
    (∀ (j k : Nat) (hj : j < (parseOleanRegionSet bs).regions.size)
      (hk : k < (parseOleanRegionSet bs).regions.size),
      j < k → (parseOleanRegionSet bs).regions[j].bufEnd ≤ (parseOleanRegionSet bs).regions[k].bufStart) := by
  unfold parseOleanRegionSet at hok ⊢
  dsimp only at hok ⊢
  cases hSz : Nat.blt bs.size 8 with
  | true => rw [hSz] at hok; exact Bool.noConfusion hok
  | false =>
    rw [hSz] at hok
    simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
    cases hOkM : !(bsReadU32LE bs bs.size 0).1 with
    | true => rw [hOkM] at hok; exact Bool.noConfusion hok
    | false =>
      rw [hOkM] at hok
      simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
      cases hPack : ((bsReadU32LE bs bs.size 0).2 == oleanPackMagicLE) with
      | true =>
        rw [hPack] at hok
        simp only [↓reduceIte] at hok ⊢
        cases hBadN : (!(bsReadU32LE bs bs.size 4).1 || Nat.beq (bsReadU32LE bs bs.size 4).2.toNat 0) with
        | true => rw [hBadN] at hok; exact Bool.noConfusion hok
        | false =>
          rw [hBadN] at hok
          simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
          let isNative32 := (bsReadU64LE bs bs.size 8).1 && Nat.ble 64 bs.size &&
              Nat.beq (bsReadU64LE bs bs.size 8).2.toNat bs.size
          let dirBase := if isNative32 = true then 64 else 8
          let dirStride := if isNative32 = true then 32 else 16
          let nMods := (bsReadU32LE bs bs.size 4).2.toNat
          let dirEnd := dirBase + nMods * dirStride
          cases hDirOk : !Nat.ble dirEnd bs.size with
          | true =>
            change (if (!Nat.ble dirEnd bs.size) = true then ({} : OleanRegionSet) else _).ok = true at hok
            rw [hDirOk] at hok; exact Bool.noConfusion hok
          | false =>
            change (if (!Nat.ble dirEnd bs.size) = true then ({} : OleanRegionSet) else _).ok = true at hok
            rw [hDirOk] at hok
            simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
            generalize hLoop : parsePackedOleanLoop bs nMods dirBase dirStride nMods 0 dirEnd #[] = res at hok ⊢
            rcases res with ⟨okAll, regs⟩
            dsimp only at hok ⊢
            subst hok
            have hEmpty : OleanRegionsDisjoint bs.size dirEnd #[] :=
              ⟨fun _ hi => absurd hi (by simp), fun _ _ hj _ _ => absurd hj (by simp)⟩
            obtain ⟨_, hDisj⟩ := parsePackedOleanLoop_disjoint bs nMods dirBase dirStride nMods 0 dirEnd #[] regs hEmpty hLoop
            exact ⟨fun i hi => let h := hDisj.1 i hi; ⟨h.1, h.2.1, h.2.2.2⟩, hDisj.2⟩
      | false =>
        rw [hPack] at hok
        simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
        cases hDok : (parseOleanHeaderAt bs 0 bs.size).ok with
        | false =>
          have hNotT : (!(parseOleanHeaderAt bs 0 bs.size).ok) = true := by rw [hDok]; rfl
          rw [hNotT] at hok; exact Bool.noConfusion hok
        | true =>
          rw [hDok] at hok
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
          obtain ⟨hBEnd, hBSpan, hBs, hBe⟩ := parseOleanHeaderAt_bounds hDok
          refine ⟨fun i hi => ?_, fun j k hj hk hjk => by
            simp only [Array.size_singleton] at hj hk; omega⟩
          simp only [Array.size_singleton] at hi
          have hi0 : i = 0 := by omega
          subst hi0
          exact ⟨hDok, by simp only [Array.getElem_singleton]; rw [hBs, hBe]; exact hBSpan,
            by simp only [Array.getElem_singleton]; rw [hBe]; exact hBEnd⟩

/-! ## Section 2: `Fallback.lean` Accept-Only Fast-Path + Verified `IxCK.Native` Soundness -/

private theorem hexpr_wf_ite {c : Bool} {x y : HExpr .anon} (hx : x.Wf) (hy : y.Wf) :
    (if c = true then x else y).Wf := by
  cases c <;> assumption

/-- `arenaToHExpr` unconditionally builds a canonically well-formed `HExpr.Wf`. -/
theorem arenaToHExpr_wf (lvlFuel : Nat) : ∀ (fuel : Nat) (a : ConIxArena) (e : ExprId),
    (arenaToHExpr lvlFuel fuel a e).Wf
  | 0, _, _ => .sort .zero
  | fuel + 1, a, e => by
    unfold arenaToHExpr
    dsimp only
    exact hexpr_wf_ite (.bvar _)
      (hexpr_wf_ite (.fvar _ (arenaToHExpr_wf lvlFuel fuel a _))
        (hexpr_wf_ite (.sort _)
          (hexpr_wf_ite (.const _ _)
            (hexpr_wf_ite (.app (arenaToHExpr_wf lvlFuel fuel a _) (arenaToHExpr_wf lvlFuel fuel a _))
              (hexpr_wf_ite (.lam _ (arenaToHExpr_wf lvlFuel fuel a _) (arenaToHExpr_wf lvlFuel fuel a _))
                (hexpr_wf_ite (.forallE _ (arenaToHExpr_wf lvlFuel fuel a _) (arenaToHExpr_wf lvlFuel fuel a _))
                  (hexpr_wf_ite (.letE _ (arenaToHExpr_wf lvlFuel fuel a _) (arenaToHExpr_wf lvlFuel fuel a _)
                      (arenaToHExpr_wf lvlFuel fuel a _))
                    (hexpr_wf_ite (.lit _)
                      (hexpr_wf_ite (.lit _)
                        (hexpr_wf_ite (.proj _ _ (arenaToHExpr_wf lvlFuel fuel a _))
                          (.sort .zero)))))))))))

private theorem fallbackReject_ne_accept : fallbackReject ≠ fallbackAccept := by decide

/-- Exact deterministic `(tyA, valA)` annotated expressions produced by an accepting
`checkValPairHExprNative` (`checkHDeclPairCached`) run. -/
def fallbackAnnotatedPair (ctx : FinalHEnv .anon) (cache : CheckCache .anon)
    (declLimit _numLvls : Nat) (tyH valH : HExpr .anon) (fuel : Nat) :
    Option (Expr .anon × Expr .anon) :=
  let ⟨_, c0⟩ := hConstsResolveAtC ctx declLimit tyH cache.bumpIntern
  match annotateCached fuel ctx false 0 tyH c0 with
  | .err => none
  | .ok tyA c1 =>
    match inferCached fuel ctx 0 tyA c1 with
    | .err => none
    | .ok stype c2 =>
      match ensureSortCached fuel ctx 0 stype c2 with
      | .err => none
      | .ok _ c3 =>
        let ⟨_, c3a⟩ := hConstsResolveAtC ctx declLimit valH c3
        match annotateCached fuel ctx false 0 valH c3a with
        | .err => none
        | .ok valA _ => some (tyA.toExpr, valA.toExpr)

/-- Soundness of `checkValPairHExprNative`: returning `fallbackAccept (0)` implies full
`Ix.Kernel.Rules.{Annot, Infer, Red, DefEq}` typing, sort, `Prop`-level zero (for theorems),
constant resolution, and conversion judgements for the exact deterministic
`fallbackAnnotatedPair` `(tyA, valA)` via `IxCK.Kernel.Verify.Native`. -/
theorem checkValPairHExprNative_sound {env : Env .anon} {ctx : FinalHEnv .anon} {declLimit : Nat}
    (hfa : FinalHEnvAgree env ctx) (hag : HEnvAgree ctx declLimit env)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env)
    (hnop : ctx.natOps = true → NatOpGuardInv env)
    {cache : CheckCache .anon} {numLvls fuel : Nat} {isThm : Bool} {tyH valH : HExpr .anon}
    (htyW : tyH.Wf) (hvalW : valH.Wf) (hc : cache.Ok env)
    (hAcc : (checkValPairHExprNative ctx cache declLimit numLvls isThm tyH valH fuel).1 = fallbackAccept) :
    (checkValPairHExprNative ctx cache declLimit numLvls isThm tyH valH fuel).2.Ok env ∧
    LevelParam.nodup (mkLvlParamList numLvls) = true ∧
    tyH.toExpr.looseBVarsBounded 0 = true ∧ tyH.toExpr.hasFvar = false ∧
    valH.toExpr.looseBVarsBounded 0 = true ∧ valH.toExpr.hasFvar = false ∧
    ∃ tyA valA stype vtype : Expr .anon, ∃ u : Level,
      fallbackAnnotatedPair ctx cache declLimit numLvls tyH valH fuel = some (tyA, valA) ∧
      tyA.allLevelParamsDefined (mkLvlParamList numLvls) = true ∧
      tyA.constsResolve env = true ∧
      valA.allLevelParamsDefined (mkLvlParamList numLvls) = true ∧
      valA.constsResolve env = true ∧
      Ix.Kernel.Rules.Annot 0 tyH.toExpr tyA ∧
      Ix.Kernel.Rules.Infer env .full 0 tyA stype ∧
      Ix.Kernel.Rules.Red env 0 stype (.sort u) ∧
      (isThm = true → ∀ φ, Level.eval φ u = 0) ∧
      Ix.Kernel.Rules.Annot 0 valH.toExpr valA ∧
      Ix.Kernel.Rules.Infer env .full 0 valA vtype ∧
      Ix.Kernel.Rules.DefEq env 0 vtype tyA := by
  unfold checkValPairHExprNative at hAcc ⊢
  dsimp only at hAcc ⊢
  cases hcRes : checkHDeclPairCached fuel false isThm ctx declLimit (mkLvlParamList numLvls) tyH valH cache with
  | err =>
    rw [hcRes] at hAcc; exact absurd hAcc fallbackReject_ne_accept
  | ok b c' =>
    rw [hcRes] at hAcc
    cases b with
    | false => exact absurd hAcc fallbackReject_ne_accept
    | true =>
      dsimp only
      -- Replay `checkHDeclPairCached` steps so we retain both `tyA.constsResolve` & `valA.constsResolve`
      unfold checkHDeclPairCached at hcRes
      dsimp only at hcRes
      have hcB : cache.bumpIntern.Ok env := hc.bumpIntern
      rw [Ix.Kernel.natListNodupFO_eq] at hcRes
      cases hnd : LevelParam.nodup (mkLvlParamList numLvls) with
      | false =>
        simp only [hnd, Bool.not_false, ↓reduceIte] at hcRes; exact nomatch hcRes
      | true =>
        simp only [hnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcRes
        rw [htyW.looseBVarsBounded_eq 0, htyW.hasFvar_eq] at hcRes
        cases htyG : (!tyH.toExpr.looseBVarsBounded 0 || tyH.toExpr.hasFvar) with
        | true => simp only [htyG, ↓reduceIte] at hcRes; exact nomatch hcRes
        | false =>
          simp only [htyG, Bool.false_eq_true, ↓reduceIte] at hcRes
          obtain ⟨hlbT0, hfvT⟩ := Bool.or_eq_false_iff.mp htyG
          have hlbT : tyH.toExpr.looseBVarsBounded 0 = true := by
            cases h0 : tyH.toExpr.looseBVarsBounded 0 with
            | true => rfl
            | false => rw [h0] at hlbT0; exact Bool.noConfusion hlbT0
          obtain ⟨htyImp, hc0⟩ := hConstsResolveAtC_sound hag hfa.caps htyW hcB
          rcases hrc0 : hConstsResolveAtC ctx declLimit tyH cache.bumpIntern with ⟨tyOk, c0⟩
          simp only [hrc0] at htyImp hc0 hcRes
          cases tyOk with
          | false => simp only [Bool.not_false, ↓reduceIte] at hcRes; exact nomatch hcRes
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcRes
            have htyRes0 : tyH.toExpr.constsResolve env = true := htyImp rfl
            cases hannT : annotateCached fuel ctx false 0 tyH c0 with
            | err => simp only [hannT] at hcRes; exact nomatch hcRes
            | ok tyA c1 =>
              simp only [hannT] at hcRes
              obtain ⟨htyAW, htyARes, hAnnT, hc1⟩ :=
                annotateCached_sound hfa hwf hrc hnop htyW htyRes0 hc0 hannT
              rw [Ix.Kernel.hAllLevelParamsDefined_eq (mkLvlParamList numLvls) htyAW] at hcRes
              cases hlpT : tyA.toExpr.allLevelParamsDefined (mkLvlParamList numLvls) with
              | false => simp only [hlpT, Bool.not_false, ↓reduceIte] at hcRes; exact nomatch hcRes
              | true =>
                simp only [hlpT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcRes
                cases hinfT : inferCached fuel ctx 0 tyA c1 with
                | err => simp only [hinfT] at hcRes; exact nomatch hcRes
                | ok stype c2 =>
                  simp only [hinfT] at hcRes
                  obtain ⟨hstyW, hstyRes, hInfT, hc2⟩ :=
                    inferCached_sound hfa hwf hrc hnop htyAW htyARes hc1 hinfT
                  cases hso : ensureSortCached fuel ctx 0 stype c2 with
                  | err => simp only [hso] at hcRes; exact nomatch hcRes
                  | ok u c3 =>
                    simp only [hso] at hcRes
                    obtain ⟨hSortT, hc3⟩ :=
                      ensureSortCached_sound hfa hwf hrc hnop hstyW hstyRes hc2 hso
                    cases hthm : (isThm && !Level.isAlwaysZero u) with
                    | true => simp only [hthm, ↓reduceIte] at hcRes; exact nomatch hcRes
                    | false =>
                      simp only [hthm, Bool.false_eq_true, ↓reduceIte] at hcRes
                      have hthmZ : isThm = true → ∀ φ, Level.eval φ u = 0 := by
                        intro his
                        have hz : Level.isAlwaysZero u = true := by
                          cases h0 : Level.isAlwaysZero u with
                          | true => rfl
                          | false => rw [his, h0] at hthm; exact Bool.noConfusion hthm
                        exact Level.isAlwaysZero_sound hz
                      rw [hvalW.looseBVarsBounded_eq 0, hvalW.hasFvar_eq] at hcRes
                      cases hvalG : (!valH.toExpr.looseBVarsBounded 0 || valH.toExpr.hasFvar) with
                      | true => simp only [hvalG, ↓reduceIte] at hcRes; exact nomatch hcRes
                      | false =>
                        simp only [hvalG, Bool.false_eq_true, ↓reduceIte] at hcRes
                        obtain ⟨hlbV0, hfvV⟩ := Bool.or_eq_false_iff.mp hvalG
                        have hlbV : valH.toExpr.looseBVarsBounded 0 = true := by
                          cases h0 : valH.toExpr.looseBVarsBounded 0 with
                          | true => rfl
                          | false => rw [h0] at hlbV0; exact Bool.noConfusion hlbV0
                        obtain ⟨hvalImp, hc3a⟩ := hConstsResolveAtC_sound hag hfa.caps hvalW hc3
                        rcases hrcV : hConstsResolveAtC ctx declLimit valH c3 with ⟨valOk, c3a⟩
                        simp only [hrcV] at hvalImp hc3a hcRes
                        cases valOk with
                        | false => simp only [Bool.not_false, ↓reduceIte] at hcRes; exact nomatch hcRes
                        | true =>
                          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcRes
                          have hvalRes0 : valH.toExpr.constsResolve env = true := hvalImp rfl
                          cases hannV : annotateCached fuel ctx false 0 valH c3a with
                          | err => simp only [hannV] at hcRes; exact nomatch hcRes
                          | ok valA c4 =>
                            simp only [hannV] at hcRes
                            obtain ⟨hvalAW, hvalARes, hAnnV, hc4⟩ :=
                              annotateCached_sound hfa hwf hrc hnop hvalW hvalRes0 hc3a hannV
                            rw [Ix.Kernel.hAllLevelParamsDefined_eq (mkLvlParamList numLvls) hvalAW] at hcRes
                            cases hlpV : valA.toExpr.allLevelParamsDefined (mkLvlParamList numLvls) with
                            | false => simp only [hlpV, Bool.not_false, ↓reduceIte] at hcRes; exact nomatch hcRes
                            | true =>
                              simp only [hlpV, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcRes
                              cases hinfV : inferCached fuel ctx 0 valA c4 with
                              | err => simp only [hinfV] at hcRes; exact nomatch hcRes
                              | ok vtype c5 =>
                                simp only [hinfV] at hcRes
                                obtain ⟨hvtyW, hvtyRes, hInfV, hc5⟩ :=
                                  inferCached_sound hfa hwf hrc hnop hvalAW hvalARes hc4 hinfV
                                obtain ⟨hc', hDefV⟩ :=
                                  Ix.Kernel.isDefEqCached_sound hfa hwf hrc hnop hvtyW htyAW hvtyRes htyARes hc5 hcRes
                                have hPair : fallbackAnnotatedPair ctx cache declLimit numLvls tyH valH fuel =
                                    some (tyA.toExpr, valA.toExpr) := by
                                  unfold fallbackAnnotatedPair
                                  simp only [hrc0, hannT, hinfT, hso, hrcV, hannV]
                                exact ⟨hc', rfl, hlbT, hfvT, hlbV, hfvV,
                                  tyA.toExpr, valA.toExpr, stype.toExpr, vtype.toExpr, u,
                                  hPair, hlpT, htyARes, hlpV, hvalARes,
                                  hAnnT, hInfT, hSortT, hthmZ, hAnnV, hInfV, hDefV rfl⟩

/-- Soundness of `checkTypeOnlyHExprNative`: returning `fallbackAccept (0)` implies closedness,
constant resolution, annotation, full-grade type inference, and sort reduction in `Rules`. -/
theorem checkTypeOnlyHExprNative_sound {env : Env .anon} {ctx : FinalHEnv .anon} {declLimit : Nat}
    (hfa : FinalHEnvAgree env ctx) (hag : HEnvAgree ctx declLimit env)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env)
    (hnop : ctx.natOps = true → NatOpGuardInv env)
    {cache : CheckCache .anon} {numLvls fuel : Nat} {tyH : HExpr .anon}
    (htyW : tyH.Wf) (hc : cache.Ok env)
    (hAcc : (checkTypeOnlyHExprNative ctx cache declLimit numLvls tyH fuel).1 = fallbackAccept) :
    (checkTypeOnlyHExprNative ctx cache declLimit numLvls tyH fuel).2.Ok env ∧
    tyH.toExpr.looseBVarsBounded 0 = true ∧ tyH.toExpr.hasFvar = false ∧
    tyH.toExpr.constsResolve env = true ∧
    ∃ tyA stype : Expr .anon, ∃ u : Level,
      tyA.allLevelParamsDefined (mkLvlParamList numLvls) = true ∧
      tyA.constsResolve env = true ∧
      Ix.Kernel.Rules.Annot 0 tyH.toExpr tyA ∧
      Ix.Kernel.Rules.Infer env .full 0 tyA stype ∧
      Ix.Kernel.Rules.Red env 0 stype (.sort u) := by
  unfold checkTypeOnlyHExprNative at hAcc ⊢
  dsimp only at hAcc ⊢
  have hcB : cache.bumpIntern.Ok env := hc.bumpIntern
  rw [htyW.looseBVarsBounded_eq 0, htyW.hasFvar_eq] at hAcc ⊢
  cases hG : (!tyH.toExpr.looseBVarsBounded 0 || tyH.toExpr.hasFvar) with
  | true =>
    rw [hG] at hAcc; exact absurd hAcc fallbackReject_ne_accept
  | false =>
    rw [hG] at hAcc
    simp only [Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
    obtain ⟨hlb0, hfv⟩ := Bool.or_eq_false_iff.mp hG
    have hlb : tyH.toExpr.looseBVarsBounded 0 = true := by
      cases hb : tyH.toExpr.looseBVarsBounded 0 with
      | true => rfl
      | false => rw [hb] at hlb0; exact Bool.noConfusion hlb0
    obtain ⟨hResImp, hc1⟩ := hConstsResolveAtC_sound hag hfa.caps htyW hcB
    rcases hrc0 : hConstsResolveAtC ctx declLimit tyH cache.bumpIntern with ⟨tyOk, c1⟩
    simp only [hrc0] at hResImp hc1 hAcc ⊢
    cases tyOk with
    | false =>
      simp only [Bool.not_false, ↓reduceIte] at hAcc
      exact absurd hAcc fallbackReject_ne_accept
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
      have hRes : tyH.toExpr.constsResolve env = true := hResImp rfl
      cases hann : annotateCached fuel ctx false 0 tyH c1 with
      | err =>
        rw [hann] at hAcc; exact absurd hAcc fallbackReject_ne_accept
      | ok tyA c2 =>
        rw [hann] at hAcc
        dsimp only at hAcc ⊢
        obtain ⟨htyAW, htyARes, hAnn, hc2⟩ := annotateCached_sound hfa hwf hrc hnop htyW hRes hc1 hann
        rw [Ix.Kernel.hAllLevelParamsDefined_eq (mkLvlParamList numLvls) htyAW] at hAcc ⊢
        cases hlp : tyA.toExpr.allLevelParamsDefined (mkLvlParamList numLvls) with
        | false =>
          rw [hlp] at hAcc
          simp only [Bool.not_false, ↓reduceIte] at hAcc
          exact absurd hAcc fallbackReject_ne_accept
        | true =>
          rw [hlp] at hAcc
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
          cases hinf : inferCached fuel ctx 0 tyA c2 with
          | err =>
            rw [hinf] at hAcc; exact absurd hAcc fallbackReject_ne_accept
          | ok stype c3 =>
            rw [hinf] at hAcc
            dsimp only at hAcc ⊢
            obtain ⟨hstyW, hstyRes, hInf, hc3⟩ := inferCached_sound hfa hwf hrc hnop htyAW htyARes hc2 hinf
            cases hso : ensureSortCached fuel ctx 0 stype c3 with
            | err =>
              rw [hso] at hAcc; exact absurd hAcc fallbackReject_ne_accept
            | ok u c4 =>
              rw [hso] at hAcc
              dsimp only at hAcc ⊢
              obtain ⟨hRed, hc4⟩ := ensureSortCached_sound hfa hwf hrc hnop hstyW hstyRes hc3 hso
              exact ⟨hc4, hlb, hfv, hRes, tyA.toExpr, stype.toExpr, u, hlp, htyARes, hAnn, hInf, hRed⟩

/-- Lift an accepted `checkValPairHExprNative` run plus declaration front-door guards into
`DeclDefnRunJ rulesJ` for the exact deterministic `fallbackAnnotatedPair` `(tyA, valA)`. -/
theorem fallbackVal_defnRunJ {env : Env .anon} {ctx : FinalHEnv .anon} {declLimit : Nat}
    (hfa : FinalHEnvAgree env ctx) (hag : HEnvAgree ctx declLimit env)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env)
    (hnop : ctx.natOps = true → NatOpGuardInv env)
    {cache : CheckCache .anon} {numLvls fuel : Nat} {tyH valH : HExpr .anon}
    {cv : ConstantVal .anon} {val tyA valA : Expr .anon} {hint : ReducibilityHint}
    (htyW : tyH.Wf) (hvalW : valH.Wf) (hc : cache.Ok env)
    (hLpEq : cv.levelParams = mkLvlParamList numLvls)
    (hTyEq : tyH.toExpr = cv.type) (hValEq : valH.toExpr = val)
    (hAcc : (checkValPairHExprNative ctx cache declLimit numLvls false tyH valH fuel).1 = fallbackAccept)
    (hPair : fallbackAnnotatedPair ctx cache declLimit numLvls tyH valH fuel = some (tyA, valA))
    (hFresh : (env.find? cv.name).isNone = true)
    (hNoRes : reservedBasisNames.contains cv.name = false)
    (hNoProj : cv.name.isProjFnShape = false)
    (hNatOp : natOpNames.contains cv.name = true →
      let env₂ : Env .anon := ⟨.defnInfo ⟨cv.name, cv.levelParams, tyA⟩ valA hint :: env.consts⟩
      natOpGuard env₂ cv.name = true ∧
      (natOpDeps cv.name).all (natOpStoredOk env₂) = true ∧
      NatEqsRunJ rulesJ env
        ((natOpEquations 0 cv.name).map fun eq =>
          (Expr.substConst0 cv.name valA eq.1, Expr.substConst0 cv.name valA eq.2)))
    (hDivMod : natDivModNames.contains cv.name = true →
      let env₂ : Env .anon := ⟨.defnInfo ⟨cv.name, cv.levelParams, tyA⟩ valA hint :: env.consts⟩
      DivModCertRunJ rulesJ env env₂ cv.name valA) :
    DeclDefnRunJ rulesJ env cv val hint
      ⟨.defnInfo ⟨cv.name, cv.levelParams, tyA⟩ valA hint :: env.consts⟩ := by
  obtain ⟨_, hNodup, hTyB, hTyFV, hValB, hValFV,
          tyA', valA', stype, vtype, u, hPair', hTyLP, hTyRes, hValLP, hValRes,
          hAnnT, hInfT, hRedU, _, hAnnV, hInfV, hDefEq⟩ :=
    checkValPairHExprNative_sound hfa hag hwf hrc hnop htyW hvalW hc hAcc
  rw [hPair] at hPair'
  cases hPair'
  rw [hTyEq] at hTyB hTyFV hAnnT
  rw [hValEq] at hValB hValFV hAnnV
  rw [← hLpEq] at hNodup hTyLP hValLP
  exact ⟨tyA, valA,
    ⟨hFresh, hNoRes, hNoProj, hNodup, hTyB, hTyFV, hAnnT, hTyLP, hTyRes, ⟨stype, u, hInfT, hRedU⟩⟩,
    ⟨hValB, hValFV, hAnnV, hValLP, hValRes, ⟨vtype, hInfV, hDefEq⟩⟩,
    rfl, hNatOp, hDivMod⟩

/-- Lift an accepted `checkValPairHExprNative` (`isThm = true`) run into `DeclThmRunJ rulesJ`. -/
theorem fallbackVal_thmRunJ {env : Env .anon} {ctx : FinalHEnv .anon} {declLimit : Nat}
    (hfa : FinalHEnvAgree env ctx) (hag : HEnvAgree ctx declLimit env)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env)
    (hnop : ctx.natOps = true → NatOpGuardInv env)
    {cache : CheckCache .anon} {numLvls fuel : Nat} {tyH valH : HExpr .anon}
    {cv : ConstantVal .anon} {val tyA valA : Expr .anon}
    (htyW : tyH.Wf) (hvalW : valH.Wf) (hc : cache.Ok env)
    (hLpEq : cv.levelParams = mkLvlParamList numLvls)
    (hTyEq : tyH.toExpr = cv.type) (hValEq : valH.toExpr = val)
    (hAcc : (checkValPairHExprNative ctx cache declLimit numLvls true tyH valH fuel).1 = fallbackAccept)
    (hPair : fallbackAnnotatedPair ctx cache declLimit numLvls tyH valH fuel = some (tyA, valA))
    (hFresh : (env.find? cv.name).isNone = true)
    (hNoRes : reservedBasisNames.contains cv.name = false)
    (hNoProj : cv.name.isProjFnShape = false) :
    DeclThmRunJ rulesJ env cv val
      ⟨.thmInfo ⟨cv.name, cv.levelParams, tyA⟩ valA :: env.consts⟩ := by
  obtain ⟨_, hNodup, hTyB, hTyFV, hValB, hValFV,
          tyA', valA', stype, vtype, u, hPair', hTyLP, hTyRes, hValLP, hValRes,
          hAnnT, hInfT, hRedU, hZero, hAnnV, hInfV, hDefEq⟩ :=
    checkValPairHExprNative_sound hfa hag hwf hrc hnop htyW hvalW hc hAcc
  rw [hPair] at hPair'
  cases hPair'
  rw [hTyEq] at hTyB hTyFV hAnnT
  rw [hValEq] at hValB hValFV hAnnV
  rw [← hLpEq] at hNodup hTyLP hValLP
  exact ⟨tyA, valA,
    ⟨hFresh, hNoRes, hNoProj, hNodup, hTyB, hTyFV, hAnnT, hTyLP, hTyRes, ⟨stype, u, hInfT, hRedU⟩⟩,
    ⟨stype, u, hInfT, hRedU, hZero rfl⟩,
    ⟨hValB, hValFV, hAnnV, hValLP, hValRes, ⟨vtype, hInfV, hDefEq⟩⟩, rfl⟩

/-- Lift an accepted `checkValPairHExprNative` (`isThm = false`) run into `DeclOpaqueRunJ rulesJ`. -/
theorem fallbackVal_opaqueRunJ {env : Env .anon} {ctx : FinalHEnv .anon} {declLimit : Nat}
    (hfa : FinalHEnvAgree env ctx) (hag : HEnvAgree ctx declLimit env)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env)
    (hnop : ctx.natOps = true → NatOpGuardInv env)
    {cache : CheckCache .anon} {numLvls fuel : Nat} {tyH valH : HExpr .anon}
    {cv : ConstantVal .anon} {val tyA valA : Expr .anon}
    (htyW : tyH.Wf) (hvalW : valH.Wf) (hc : cache.Ok env)
    (hLpEq : cv.levelParams = mkLvlParamList numLvls)
    (hTyEq : tyH.toExpr = cv.type) (hValEq : valH.toExpr = val)
    (hAcc : (checkValPairHExprNative ctx cache declLimit numLvls false tyH valH fuel).1 = fallbackAccept)
    (hPair : fallbackAnnotatedPair ctx cache declLimit numLvls tyH valH fuel = some (tyA, valA))
    (hFresh : (env.find? cv.name).isNone = true)
    (hNoRes : reservedBasisNames.contains cv.name = false)
    (hNoProj : cv.name.isProjFnShape = false) :
    DeclOpaqueRunJ rulesJ env cv val
      ⟨.axiomInfo ⟨cv.name, cv.levelParams, tyA⟩ :: env.consts⟩ := by
  obtain ⟨_, hNodup, hTyB, hTyFV, hValB, hValFV,
          tyA', valA', stype, vtype, u, hPair', hTyLP, hTyRes, hValLP, hValRes,
          hAnnT, hInfT, hRedU, _, hAnnV, hInfV, hDefEq⟩ :=
    checkValPairHExprNative_sound hfa hag hwf hrc hnop htyW hvalW hc hAcc
  rw [hPair] at hPair'
  cases hPair'
  rw [hTyEq] at hTyB hTyFV hAnnT
  rw [hValEq] at hValB hValFV hAnnV
  rw [← hLpEq] at hNodup hTyLP hValLP
  exact ⟨tyA, valA,
    ⟨hFresh, hNoRes, hNoProj, hNodup, hTyB, hTyFV, hAnnT, hTyLP, hTyRes, ⟨stype, u, hInfT, hRedU⟩⟩,
    ⟨hValB, hValFV, hAnnV, hValLP, hValRes, ⟨vtype, hInfV, hDefEq⟩⟩, rfl⟩

/-- **Accept-Only Case Split (`checkTaskFastWithFallback`):**
`FallbackAcceptOutcome` holds ONLY when either `ConIx-KHM` returned `acceptVerdict32`
(`usedFallback = false ∧ FastAcceptOutcome`) OR verified `IxCK.Kernel.Checker.Native`
returned `fallbackAccept (0)` (`usedFallback = true`). -/
theorem checkTaskFastWithFallback_accept_cases
    {w : ConIxWorker} {nc : CheckCache .anon} {declLimit capsSnap : UInt32}
    {numLvls fastFuel nativeFuel : Nat} {isThm hasVal forceFallback : Bool}
    {tyId valId : ExprId}
    (hAcc : FallbackAcceptOutcome
      (checkTaskFastWithFallback w nc declLimit capsSnap numLvls isThm hasVal
        tyId valId fastFuel nativeFuel forceFallback)) :
    (let res := checkTaskFastWithFallback w nc declLimit capsSnap numLvls isThm hasVal
        tyId valId fastFuel nativeFuel forceFallback
     res.usedFallback = false ∧ forceFallback = false ∧
     (if hasVal then FastAcceptOutcome (checkValTaskFast w declLimit capsSnap isThm tyId valId fastFuel).2
      else FastAcceptOutcome (checkTypeFast w declLimit capsSnap tyId fastFuel).2)) ∨
    (let res := checkTaskFastWithFallback w nc declLimit capsSnap numLvls isThm hasVal
        tyId valId fastFuel nativeFuel forceFallback
     let ctx := projectConIxEnvToFinalHEnv res.worker.arena.env declLimit capsSnap
     res.usedFallback = true ∧
     (if hasVal then
        (checkValPairNativeFallback ctx nc res.worker.arena declLimit.toNat numLvls isThm tyId valId nativeFuel).1 = fallbackAccept
      else
        (checkTypeOnlyNativeFallback ctx nc res.worker.arena declLimit.toNat numLvls tyId nativeFuel).1 = fallbackAccept)) := by
  have hResCases :
      (forceFallback = false ∧
        (if hasVal then FastAcceptOutcome (checkValTaskFast w declLimit capsSnap isThm tyId valId fastFuel).2
         else FastAcceptOutcome (checkTypeFast w declLimit capsSnap tyId fastFuel).2) ∧
        checkTaskFastWithFallback w nc declLimit capsSnap numLvls isThm hasVal tyId valId fastFuel nativeFuel forceFallback =
          ⟨fallbackAccept, false,
            (if hasVal then (checkValTaskFast w declLimit capsSnap isThm tyId valId fastFuel).1
             else (checkTypeFast w declLimit capsSnap tyId fastFuel).1), nc⟩) ∨
      (∃ w1 v nc1,
        (v, nc1) = (let ctx := projectConIxEnvToFinalHEnv w1.arena.env declLimit capsSnap
          if hasVal then checkValPairNativeFallback ctx nc w1.arena declLimit.toNat numLvls isThm tyId valId nativeFuel
          else checkTypeOnlyNativeFallback ctx nc w1.arena declLimit.toNat numLvls tyId nativeFuel) ∧
        checkTaskFastWithFallback w nc declLimit capsSnap numLvls isThm hasVal tyId valId fastFuel nativeFuel forceFallback =
          ⟨v, true, w1, nc1⟩) := by
    unfold checkTaskFastWithFallback
    dsimp only
    cases hSkip : (forceFallback ||
        !(arenaExprLvlsBounded w.arena (UInt32.ofNat numLvls) 4096 tyId &&
          (!hasVal || arenaExprLvlsBounded w.arena (UInt32.ofNat numLvls) 4096 valId))) with
    | true =>
      have hNe : (fallbackVerdict32 == acceptVerdict32) = false := by decide
      simp only [↓reduceIte, hNe, Bool.false_eq_true]
      exact Or.inr ⟨w, _, _, rfl, rfl⟩
    | false =>
      have hF : forceFallback = false := by
        cases hf : forceFallback with
        | false => rfl
        | true => rw [hf] at hSkip; exact Bool.noConfusion hSkip
      cases hasVal with
      | true =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rcases hRun : checkValTaskFast w declLimit capsSnap isThm tyId valId fastFuel with ⟨w1, fv⟩
        dsimp only
        cases hHit : (fv == acceptVerdict32) with
        | true =>
          simp only [↓reduceIte]
          exact Or.inl ⟨hF, (beqU32_eq_true _ _).mp hHit, trivial⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact Or.inr ⟨w1, _, _, rfl, rfl⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rcases hRun : checkTypeFast w declLimit capsSnap tyId fastFuel with ⟨w1, fv⟩
        dsimp only
        cases hHit : (fv == acceptVerdict32) with
        | true =>
          simp only [↓reduceIte]
          exact Or.inl ⟨hF, (beqU32_eq_true _ _).mp hHit, trivial⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact Or.inr ⟨w1, _, _, rfl, rfl⟩
  rcases hResCases with ⟨hF, hFast, hEq⟩ | ⟨w1, v, nc1, hPair, hEq⟩
  · left
    dsimp only
    rw [hEq]
    exact ⟨rfl, hF, hFast⟩
  · right
    unfold FallbackAcceptOutcome at hAcc
    rw [hEq] at hAcc
    dsimp only at hAcc ⊢
    rw [hEq]
    dsimp only
    refine ⟨rfl, ?_⟩
    have hV : v = (let ctx := projectConIxEnvToFinalHEnv w1.arena.env declLimit capsSnap
        if hasVal then checkValPairNativeFallback ctx nc w1.arena declLimit.toNat numLvls isThm tyId valId nativeFuel
        else checkTypeOnlyNativeFallback ctx nc w1.arena declLimit.toNat numLvls tyId nativeFuel).1 :=
      congrArg Prod.fst hPair
    rw [hV] at hAcc
    cases hasVal <;> exact hAcc

/-- **Accept-Only Case Split (`checkTaskFastWithNativeCtx`, NDJSON `Export`):**
`FallbackAcceptOutcome` holds ONLY when either `ConIx-KHM` returned `acceptVerdict32`
OR verified `IxCK.Kernel.Checker.Native` accepted against `baseCtx` with exact `capsSnap`. -/
theorem checkTaskFastWithNativeCtx_accept_cases
    {w : ConIxWorker} {nc : CheckCache .anon} {baseCtx : FinalHEnv .anon}
    {declLimit capsSnap : UInt32} {numLvls fastFuel nativeFuel : Nat}
    {isThm hasVal forceFallback : Bool} {tyId valId : ExprId} {tyH valH : HExpr .anon}
    (hAcc : FallbackAcceptOutcome
      (checkTaskFastWithNativeCtx w nc baseCtx declLimit capsSnap numLvls isThm hasVal
        tyId valId tyH valH fastFuel nativeFuel forceFallback)) :
    (let res := checkTaskFastWithNativeCtx w nc baseCtx declLimit capsSnap numLvls isThm hasVal
        tyId valId tyH valH fastFuel nativeFuel forceFallback
     res.usedFallback = false ∧ forceFallback = false ∧
     (if hasVal then FastAcceptOutcome (checkValTaskFast w declLimit capsSnap isThm tyId valId fastFuel).2
      else FastAcceptOutcome (checkTypeFast w declLimit capsSnap tyId fastFuel).2)) ∨
    (let res := checkTaskFastWithNativeCtx w nc baseCtx declLimit capsSnap numLvls isThm hasVal
        tyId valId tyH valH fastFuel nativeFuel forceFallback
     let ctx : FinalHEnv .anon :=
       { baseCtx with
         hasNat := capsHasNat capsSnap
         hasStr := capsHasStr capsSnap
         hasPUnit := capsHasPUnit capsSnap
         natOps := !beqU32 (capsSnap &&& capBitNatOps) (0 : UInt32) }
     res.usedFallback = true ∧
     (if hasVal then
        (checkValPairHExprNative ctx nc declLimit.toNat numLvls isThm tyH valH nativeFuel).1 = fallbackAccept
      else
        (checkTypeOnlyHExprNative ctx nc declLimit.toNat numLvls tyH nativeFuel).1 = fallbackAccept)) := by
  let ctx : FinalHEnv .anon :=
    { baseCtx with
      hasNat := capsHasNat capsSnap
      hasStr := capsHasStr capsSnap
      hasPUnit := capsHasPUnit capsSnap
      natOps := !beqU32 (capsSnap &&& capBitNatOps) (0 : UInt32) }
  have hResCases :
      (forceFallback = false ∧
        (if hasVal then FastAcceptOutcome (checkValTaskFast w declLimit capsSnap isThm tyId valId fastFuel).2
         else FastAcceptOutcome (checkTypeFast w declLimit capsSnap tyId fastFuel).2) ∧
        checkTaskFastWithNativeCtx w nc baseCtx declLimit capsSnap numLvls isThm hasVal tyId valId tyH valH fastFuel nativeFuel forceFallback =
          ⟨fallbackAccept, false,
            (if hasVal then (checkValTaskFast w declLimit capsSnap isThm tyId valId fastFuel).1
             else (checkTypeFast w declLimit capsSnap tyId fastFuel).1), nc⟩) ∨
      (∃ w1 p,
        p = (if hasVal then checkValPairHExprNative ctx nc declLimit.toNat numLvls isThm tyH valH nativeFuel
          else checkTypeOnlyHExprNative ctx nc declLimit.toNat numLvls tyH nativeFuel) ∧
        checkTaskFastWithNativeCtx w nc baseCtx declLimit capsSnap numLvls isThm hasVal tyId valId tyH valH fastFuel nativeFuel forceFallback =
          ⟨p.1, true, w1, p.2⟩) := by
    unfold checkTaskFastWithNativeCtx
    simp only [bne, BEq.beq]
    cases hCan : (!forceFallback && isValidHandle32 tyId && (!hasVal || isValidHandle32 valId) &&
        arenaExprLvlsBounded w.arena (UInt32.ofNat numLvls) 4096 tyId &&
        (!hasVal || arenaExprLvlsBounded w.arena (UInt32.ofNat numLvls) 4096 valId)) with
    | false =>
      have hNe : beqU32 fallbackVerdict32 acceptVerdict32 = false := by decide
      simp only [Bool.not_false, ↓reduceIte, hNe, Bool.false_eq_true]
      exact Or.inr ⟨w, _, rfl, rfl⟩
    | true =>
      have hF : forceFallback = false := by
        cases hf : forceFallback with
        | false => rfl
        | true =>
          rw [hf] at hCan
          simp only [Bool.not_true, Bool.false_and] at hCan
          exact Bool.noConfusion hCan
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hasVal with
      | true =>
        simp only [↓reduceIte]
        rcases hRun : checkValTaskFast w declLimit capsSnap isThm tyId valId fastFuel with ⟨w1, fv⟩
        dsimp only
        cases hHit : beqU32 fv acceptVerdict32 with
        | true =>
          simp only [↓reduceIte]
          exact Or.inl ⟨hF, (beqU32_eq_true _ _).mp hHit, trivial⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact Or.inr ⟨w1, _, rfl, rfl⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rcases hRun : checkTypeFast w declLimit capsSnap tyId fastFuel with ⟨w1, fv⟩
        dsimp only
        cases hHit : beqU32 fv acceptVerdict32 with
        | true =>
          simp only [↓reduceIte]
          exact Or.inl ⟨hF, (beqU32_eq_true _ _).mp hHit, trivial⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact Or.inr ⟨w1, _, rfl, rfl⟩
  rcases hResCases with ⟨hF, hFast, hEq⟩ | ⟨w1, p, hPair, hEq⟩
  · left
    dsimp only
    rw [hEq]
    exact ⟨rfl, hF, hFast⟩
  · right
    unfold FallbackAcceptOutcome at hAcc
    rw [hEq] at hAcc
    dsimp only at hAcc ⊢
    rw [hEq]
    dsimp only
    refine ⟨rfl, ?_⟩
    rw [hPair] at hAcc
    dsimp only [ctx] at hAcc
    cases hasVal with
    | true => simp only [↓reduceIte] at hAcc ⊢; exact hAcc
    | false => simp only [Bool.false_eq_true, ↓reduceIte] at hAcc ⊢; exact hAcc

/-- Sequential synchronous fallback (`checkDeclSeqNativeFallback`) preserves `EnvModelTU V .verified`
(and all `FinalHEnv` / `CheckCache` invariants) via `Ix.Kernel.checkDeclNativeSeq_envModelTU`. -/
theorem checkDeclSeqNativeFallback_envModelTU {V : Type w} [SetTheory V]
    {ev : Evidences .anon} {st : CachedCheckState .anon} {d : Declaration .anon} {fuel : Nat}
    (hinv : FinalHEnvInv st.ctx)
    (hbd : ∀ k p, st.ctx.findSlot? k = some p → p.1.toNat ≤ st.limit)
    (hlen : st.ctx.table.len.toNat ≤ st.limit)
    (hag : HEnvAgree st.ctx st.limit st.env)
    (htrie : st.indTrie = mkTrieOfEnv st.env)
    (hcaps : FinalHCapsMatch st.ctx st.env)
    (hrc : RecCtorsResolved st.env)
    (hc : st.cache.Ok st.env) (hlc : st.lc.Sound) (huc : st.uc.Sound)
    (h0 : EnvModelTU V .verified st.env)
    (hOk : (checkDeclSeqNativeFallback ev st d fuel).1 = true) :
    let st' := (checkDeclSeqNativeFallback ev st d fuel).2
    FinalHEnvInv st'.ctx ∧ st'.ctx.natOps = st.ctx.natOps ∧
    st.limit ≤ st'.limit ∧
    (∀ k p, st'.ctx.findSlot? k = some p → p.1.toNat ≤ st'.limit) ∧
    st'.ctx.table.len.toNat ≤ st'.limit ∧
    HEnvAgree st'.ctx st'.limit st'.env ∧
    st'.indTrie = mkTrieOfEnv st'.env ∧ FinalHCapsMatch st'.ctx st'.env ∧
    RecCtorsResolved st'.env ∧ st'.cache.Ok st'.env ∧ st'.lc.Sound ∧ st'.uc.Sound ∧
    EnvModelTU V .verified st'.env := by
  unfold checkDeclSeqNativeFallback at hOk ⊢
  cases hSeq : checkDeclNativeSeq fuel false ev st d with
  | error _ => rw [hSeq] at hOk; exact Bool.noConfusion hOk
  | ok st' =>
    exact checkDeclNativeSeq_envModelTU hinv hbd hlen hag htrie hcaps hrc hc hlc huc h0 hSeq

/-! ## Section 3: `ConIxABI` Batch-Loop Completeness & Direct `CFK1` Refinement -/

/-- Whenever `checkConIxBatchLoop` completes with `result < conixDeclineBit` (no REJECT
bit `0x8000_0000` and no DECLINE bit `0x4000_0000`), EVERY task `k` checked in the slice
`[i, min (i + rem) hi)` returned `fallbackAccept (0)`! -/
theorem checkConIxBatchLoop_all_accept (env : ConIxPhaseAEnv) (hi fuel : Nat) :
    ∀ (rem i checked : Nat) (wc : ConIxWorkerCache),
      (checkConIxBatchLoop env hi fuel rem i checked wc).result < conixDeclineBit →
      ∀ k, i ≤ k → k < hi → k < i + rem →
        ∃ wcK, (checkOneConIxTask env wcK k fuel).1 = fallbackAccept
  | 0, i, _, _, _, k, hik, _, hkr => by omega
  | rem + 1, i, checked, wc, hLt, k, hik, hkh, hkr => by
    unfold checkConIxBatchLoop at hLt
    have hNotBle : Nat.ble hi i = false := by
      cases hb : Nat.ble hi i with
      | false => rfl
      | true => have := natBle_true_le hb; omega
    simp only [hNotBle, Bool.false_eq_true, ↓reduceIte] at hLt
    rcases hOne : checkOneConIxTask env wc i fuel with ⟨v, wc1⟩
    simp only [hOne] at hLt
    cases hvA : beqU32 v fallbackAccept with
    | true =>
      have hvA' : (v == fallbackAccept) = true := hvA
      simp only [hvA', ↓reduceIte] at hLt
      by_cases hki : k = i
      · subst hki
        exact ⟨wc, by rw [hOne]; exact (beqU32_eq_true _ _).mp hvA⟩
      · exact checkConIxBatchLoop_all_accept env hi fuel rem (i + 1) (checked + 1) wc1 hLt k
          (by omega) hkh (by omega)
    | false =>
      have hvA' : (v == fallbackAccept) = false := hvA
      simp only [hvA', Bool.false_eq_true, ↓reduceIte] at hLt
      cases hvD : beqU32 v fallbackDecline with
      | true =>
        have hvD' : (v == fallbackDecline) = true := hvD
        simp only [hvD', ↓reduceIte] at hLt
        omega
      | false =>
        have hvD' : (v == fallbackDecline) = false := hvD
        simp only [hvD', Bool.false_eq_true, ↓reduceIte] at hLt
        have hBits : conixDeclineBit < conixCheckErrBit := by
          unfold conixDeclineBit conixCheckErrBit; omega
        omega

/-- Any deferred Phase-A decline sentinel (`taskFlagPhaseADecline`) causes `checkOneConIxTask`
to return `fallbackDecline` (`≠ fallbackAccept`), so it can NEVER be accepted! -/
theorem checkOneConIxTask_phaseADecline_not_accept (env : ConIxPhaseAEnv) (wc : ConIxWorkerCache)
    (i fuel : Nat)
    (hDec : ((env.conixEnv.tasks.taskFlags.getD i 0) &&& taskFlagPhaseADecline) ≠ (0 : UInt32)) :
    (checkOneConIxTask env wc i fuel).1 = fallbackDecline := by
  unfold checkOneConIxTask
  rcases bindWorkerCache env.conixEnv wc with ⟨wcSmall, wPrev, ncPrev⟩
  cases ncPrev with
  | mk ncCache0 ncLimit0 =>
    have hNe : (((env.conixEnv.tasks.taskFlags.getD i 0) &&& taskFlagPhaseADecline) != (0 : UInt32)) = true := by
      change (!beqU32 ((env.conixEnv.tasks.taskFlags.getD i 0) &&& taskFlagPhaseADecline) (0 : UInt32)) = true
      cases hb : beqU32 ((env.conixEnv.tasks.taskFlags.getD i 0) &&& taskFlagPhaseADecline) (0 : UInt32) with
      | false => rfl
      | true => exact absurd ((beqU32_eq_true _ _).mp hb) hDec
    simp only [hNe, ↓reduceIte]

/-- Fold `conix_env_add_batch` over a list of `(words, byteLen)` chunks starting from `env`. -/
def conixLoadChunks (env : ConIxPhaseAEnv) : List (Array UInt32 × Nat) → ConIxPhaseAEnv
  | [] => env
  | (ws, bl) :: rest => conixLoadChunks (conix_env_add_batch env ws bl) rest

/-- Every chunk in `chunks` is a raw `CFK1` chunk (`4 ≤ byteLen ≤ words.size * 4`,
leading word `cfk1Magic = 0x314B4643`). -/
def AllCfk1Chunks (chunks : List (Array UInt32 × Nat)) : Prop :=
  ∀ p ∈ chunks, 4 ≤ p.2 ∧ p.2 ≤ p.1.size * 4 ∧
    ((p.1.getD 0 (0 : UInt32)) ||| (0 : UInt32)) = cfk1Magic

private theorem conix_env_add_batch_cfk1_step {env : ConIxPhaseAEnv} {ws : Array UInt32} {bl : Nat}
    (hMode : env.failed = true ∨ env.mode = modeEmpty ∨ env.mode = modeCfk1)
    (hFailSync : env.failed = env.nativeEnv.failed)
    (hGe4 : 4 ≤ bl) (hLeWs : bl ≤ ws.size * 4)
    (hMag : ((ws.getD 0 (0 : UInt32)) ||| (0 : UInt32)) = cfk1Magic) :
    let env' := conix_env_add_batch env ws bl
    (env'.failed = true ∨ env'.mode = modeEmpty ∨ env'.mode = modeCfk1) ∧
    env'.failed = (nativeEnvAddBatch env.nativeEnv ws bl).failed ∧
    (env'.failed = false → env'.nativeEnv = nativeEnvAddBatch env.nativeEnv ws bl ∧ env'.mode = modeCfk1) := by
  have hBlNe0 : Nat.beq bl 0 = false := by
    cases h0 : Nat.beq bl 0 with | false => rfl | true => have := natBeq_true_eq h0; omega
  have hNotLtWs : Nat.blt (ws.size * 4) bl = false := by
    cases h0 : Nat.blt (ws.size * 4) bl with
    | false => rfl
    | true =>
      have : ws.size * 4 < bl := by
        unfold Nat.blt at h0; exact Nat.le_of_ble_eq_true h0
      omega
  have hNotLt4 : Nat.blt bl 4 = false := by
    cases h0 : Nat.blt bl 4 with
    | false => rfl
    | true =>
      have : bl < 4 := by
        unfold Nat.blt at h0; exact Nat.le_of_ble_eq_true h0
      omega
  rcases env with ⟨curMode, curFailed, curDeclined, curConix, curNative, curRaw,
                   curSMagic, curSNext, curSTotal, curIxe, curExp, curOl⟩
  dsimp only at hMode hFailSync ⊢
  cases curFailed with
  | true =>
    have hNF : curNative.failed = true := by rw [← hFailSync]
    have hAddF : (nativeEnvAddBatch curNative ws bl).failed = true := by
      unfold nativeEnvAddBatch; simp [hNF]; rfl
    unfold conix_env_add_batch
    simp only [↓reduceIte, mkFailedConIxEnv, hAddF]
    exact ⟨Or.inl trivial, trivial, fun h => Bool.noConfusion h⟩
  | false =>
    rcases hMode with hFT | hME | hMC
    · exact Bool.noConfusion hFT
    · subst hME
      unfold conix_env_add_batch
      have hNotStr : (modeEmpty == modeStreaming) = false := by decide
      have hCfkEq : (cfk1Magic == cfk1Magic) = true := (beqU32_eq_true _ _).mpr rfl
      have hModeOk : (modeEmpty != modeEmpty && modeEmpty != modeCfk1) = false := by decide
      simp only [hBlNe0, hNotLtWs, hNotStr, hNotLt4, hMag, hCfkEq, hModeOk,
        Bool.false_eq_true, ↓reduceIte]
      cases hNF' : (nativeEnvAddBatch curNative ws bl).failed with
      | true =>
        simp only [↓reduceIte, mkFailedConIxEnv]
        exact ⟨Or.inl trivial, trivial, fun h => Bool.noConfusion h⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨Or.inr (Or.inr trivial), trivial, fun _ => ⟨trivial, trivial⟩⟩
    · subst hMC
      unfold conix_env_add_batch
      have hNotStr : (modeCfk1 == modeStreaming) = false := by decide
      have hCfkEq : (cfk1Magic == cfk1Magic) = true := (beqU32_eq_true _ _).mpr rfl
      have hModeOk : (modeCfk1 != modeEmpty && modeCfk1 != modeCfk1) = false := by decide
      simp only [hBlNe0, hNotLtWs, hNotStr, hNotLt4, hMag, hCfkEq, hModeOk,
        Bool.false_eq_true, ↓reduceIte]
      cases hNF' : (nativeEnvAddBatch curNative ws bl).failed with
      | true =>
        simp only [↓reduceIte, mkFailedConIxEnv]
        exact ⟨Or.inl trivial, trivial, fun h => Bool.noConfusion h⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨Or.inr (Or.inr trivial), trivial, fun _ => ⟨trivial, trivial⟩⟩

private theorem nativeLoadChunks_failed_stay :
    ∀ (nEnv : PhaseAEnv) (cs : List (Array UInt32 × Nat)),
      nEnv.failed = true → (nativeLoadChunks nEnv cs).failed = true
  | nEnv, [], h => h
  | nEnv, (ws, bl) :: rest, h => by
    apply nativeLoadChunks_failed_stay _ rest
    unfold nativeEnvAddBatch; simp [h]; rfl

private theorem conixLoadChunks_failed_stay :
    ∀ (env : ConIxPhaseAEnv) (cs : List (Array UInt32 × Nat)),
      env.failed = true → (conixLoadChunks env cs).failed = true
  | env, [], h => h
  | env, (ws, bl) :: rest, h => by
    apply conixLoadChunks_failed_stay _ rest
    unfold conix_env_add_batch; simp [h, mkFailedConIxEnv]

/-- Exact lockstep refinement of `conixLoadChunks` onto `Ix.Kernel.nativeLoadChunks` for
any stream of `CFK1` chunks! -/
theorem conixLoadChunks_cfk1_eq :
    ∀ (env : ConIxPhaseAEnv) (chunks : List (Array UInt32 × Nat)),
      (env.failed = true ∨ env.mode = modeEmpty ∨ env.mode = modeCfk1) →
      env.failed = env.nativeEnv.failed →
      AllCfk1Chunks chunks →
      let env' := conixLoadChunks env chunks
      (env'.failed = true ∨ env'.mode = modeEmpty ∨ env'.mode = modeCfk1) ∧
      env'.failed = (nativeLoadChunks env.nativeEnv chunks).failed ∧
      (env'.failed = false →
        env'.nativeEnv = nativeLoadChunks env.nativeEnv chunks ∧
        (chunks ≠ [] → env'.mode = modeCfk1))
  | env, [], hMode, hFS, _ =>
    ⟨hMode, hFS, fun _ => ⟨rfl, fun h => absurd rfl h⟩⟩
  | env, (ws, bl) :: rest, hMode, hFS, hAll => by
    have ⟨hGe4, hLeWs, hMag⟩ := hAll (ws, bl) (List.mem_cons_self ..)
    have hAllRest : AllCfk1Chunks rest := fun p hp => hAll p (List.mem_cons_of_mem _ hp)
    have ⟨hM1, hFS1, hEq1⟩ := conix_env_add_batch_cfk1_step hMode hFS hGe4 hLeWs hMag
    cases hF1 : (conix_env_add_batch env ws bl).failed with
    | true =>
      have hNF1 : (nativeEnvAddBatch env.nativeEnv ws bl).failed = true := by rw [← hFS1, hF1]
      have hFC := conixLoadChunks_failed_stay (conix_env_add_batch env ws bl) rest hF1
      have hFN := nativeLoadChunks_failed_stay (nativeEnvAddBatch env.nativeEnv ws bl) rest hNF1
      unfold conixLoadChunks nativeLoadChunks
      exact ⟨Or.inl hFC, by rw [hFC, hFN], fun hf => absurd hf (by rw [hFC]; decide)⟩
    | false =>
      have ⟨hNEq1, hMC1⟩ := hEq1 hF1
      have hFS1' : (conix_env_add_batch env ws bl).failed =
          (conix_env_add_batch env ws bl).nativeEnv.failed := by
        rw [hNEq1]; exact hFS1
      have ⟨hM2, hFS2, hEq2⟩ := conixLoadChunks_cfk1_eq (conix_env_add_batch env ws bl) rest hM1 hFS1' hAllRest
      unfold conixLoadChunks nativeLoadChunks
      rw [hNEq1] at hFS2 hEq2
      refine ⟨hM2, hFS2, fun hF2 => ?_⟩
      obtain ⟨hNEq2, hRestMode⟩ := hEq2 hF2
      refine ⟨hNEq2, fun _ => ?_⟩
      cases rest with
      | nil => exact hMC1
      | cons _ _ => exact hRestMode (by intro h; cases h)

/-- Exact equality between `conix_check_batch` and `Ix.Kernel.nativeCheckBatch` on `modeCfk1` batches. -/
theorem conix_check_batch_cfk1_eq {env : ConIxPhaseAEnv}
    (hf : env.failed = false) (hm : env.mode = modeCfk1)
    (hSmall : env.nativeEnv.tasks.size ≤ 8) (lo hi fuel : Nat) :
    conix_check_batch env lo hi fuel = nativeCheckBatch env.nativeEnv lo hi fuel := by
  unfold conix_check_batch
  have hNotStr : (modeCfk1 == modeStreaming) = false := by decide
  have hEqCfk : (modeCfk1 == modeCfk1) = true := by decide
  have hBle : Nat.ble env.nativeEnv.tasks.size 8 = true := Nat.ble_eq_true_of_le hSmall
  simp only [hf, hm, hNotStr, hEqCfk, hBle, Bool.false_eq_true, ↓reduceIte]

/-- Exact equality between `conix_check_batch_cached` and `Ix.Kernel.nativeCheckBatchCached`
on `modeCfk1` batches (preserving both `result` and `nativeCache`). -/
theorem conix_check_batch_cached_cfk1_full_eq {env : ConIxPhaseAEnv}
    (hf : env.failed = false) (hm : env.mode = modeCfk1)
    (wc : ConIxWorkerCache) (hWcSmall : wc.small = true) (hSmall : env.nativeEnv.tasks.size ≤ 8)
    (lo hi fuel : Nat) :
    conix_check_batch_cached env wc lo hi fuel =
      let r := nativeCheckBatchCached env.nativeEnv wc.nativeCache lo hi fuel
      ⟨r.result, { wc with nativeCache := r.cache }⟩ := by
  rcases wc with ⟨isSmall, isBound, w, cfkOpt, nc⟩
  dsimp only at hWcSmall ⊢
  unfold conix_check_batch_cached
  have hNotStr : (modeCfk1 == modeStreaming) = false := by decide
  have hEqCfk : (modeCfk1 == modeCfk1) = true := by decide
  have hBle : Nat.ble env.nativeEnv.tasks.size 8 = true := Nat.ble_eq_true_of_le hSmall
  simp only [hf, hm, hNotStr, hEqCfk, hWcSmall, hBle, Bool.true_or, Bool.false_eq_true, ↓reduceIte]

theorem conix_check_batch_cached_cfk1_eq {env : ConIxPhaseAEnv}
    (hf : env.failed = false) (hm : env.mode = modeCfk1)
    (wc : ConIxWorkerCache) (hWcSmall : wc.small = true) (hSmall : env.nativeEnv.tasks.size ≤ 8)
    (lo hi fuel : Nat) :
    (conix_check_batch_cached env wc lo hi fuel).result =
      (nativeCheckBatchCached env.nativeEnv wc.nativeCache lo hi fuel).result := by
  rw [conix_check_batch_cached_cfk1_full_eq hf hm wc hWcSmall hSmall lo hi fuel]

/-! ## Section 4: Unified Hybrid `ConIxStep` & `ConIxDeclsRun` (Fast Path + Fallback + Ingress) -/

/-- Unified single-declaration step accepted by `ConIx` across ALL execution routes:
1. `defnFast` / `thmFast` / `opaqueFast` — `ConIx-KHM` fast-path (`checkValTaskFast` returning `1`);
2. `fallbackDefn` / `fallbackThm` / `fallbackOpaque` — accept-only fallback into verified
   `IxCK.Kernel.Checker.Native` (`checkValPairHExprNative` returning `fallbackAccept = 0`);
3. `seqNative` — synchronous full-declaration fallback (`checkDeclSeqNativeFallback` returning
   `true`) for basis blocks, inductives, mutuals, quotients, axioms, and `natOp` definitions;
4. `rulesUniform` — any verified `DeclRunJ rulesJ (DeclUniformRunJ rulesJ Rules.Red env)` step. -/
inductive ConIxStep : Env .anon → Declaration .anon → Env .anon → Prop where
  | defnFast {envAt : UInt32 → Env .anon} {w : ConIxWorker} {declLimit capsSnap : UInt32}
      {tyId valId : ExprId} {fuel : Nat}
      {cv : ConstantVal .anon} {val : Expr .anon} {hint : ReducibilityHint}
      (hw : WorkerInv envAt w)
      (hcs : CapsSound w.arena.env envAt declLimit capsSnap)
      (hTy : ExprDenotes w.arena tyId cv.type)
      (hVal : ExprDenotes w.arena valId val)
      (hLiveTy : isScratchHandle tyId = false ∨ (w.arena.needsReset = false ∧ w.fvars.needsReset = false))
      (hLiveVal : isScratchHandle valId = false ∨ (w.arena.needsReset = false ∧ w.fvars.needsReset = false))
      (hAcc : FastAcceptOutcome (checkValTaskFast w declLimit capsSnap false tyId valId fuel).2)
      (hFresh : ((envAt declLimit).find? cv.name).isNone = true)
      (hNoRes : reservedBasisNames.contains cv.name = false)
      (hNoProj : cv.name.isProjFnShape = false)
      (hNodup : LevelParam.nodup cv.levelParams = true)
      (hTyLP : (zeta cv.type).allLevelParamsDefined cv.levelParams = true)
      (hTyRes : (zeta cv.type).constsResolve (envAt declLimit) = true)
      (hValLP : (zeta val).allLevelParamsDefined cv.levelParams = true)
      (hValRes : (zeta val).constsResolve (envAt declLimit) = true)
      (hNatOp : natOpNames.contains cv.name = true →
        let env₂ : Env .anon := ⟨.defnInfo ⟨cv.name, cv.levelParams, zeta cv.type⟩ (zeta val) hint :: (envAt declLimit).consts⟩
        natOpGuard env₂ cv.name = true ∧
        (natOpDeps cv.name).all (natOpStoredOk env₂) = true ∧
        NatEqsRunJ rulesJ (envAt declLimit)
          ((natOpEquations 0 cv.name).map fun eq =>
            (Expr.substConst0 cv.name (zeta val) eq.1,
             Expr.substConst0 cv.name (zeta val) eq.2)))
      (hDivMod : natDivModNames.contains cv.name = true →
        let env₂ : Env .anon := ⟨.defnInfo ⟨cv.name, cv.levelParams, zeta cv.type⟩ (zeta val) hint :: (envAt declLimit).consts⟩
        DivModCertRunJ rulesJ (envAt declLimit) env₂ cv.name (zeta val)) :
      ConIxStep (envAt declLimit) (.defnDecl cv val hint)
        ⟨.defnInfo ⟨cv.name, cv.levelParams, zeta cv.type⟩ (zeta val) hint :: (envAt declLimit).consts⟩
  | thmFast {envAt : UInt32 → Env .anon} {w : ConIxWorker} {declLimit capsSnap : UInt32}
      {tyId valId : ExprId} {fuel : Nat}
      {cv : ConstantVal .anon} {val : Expr .anon}
      (hw : WorkerInv envAt w)
      (hcs : CapsSound w.arena.env envAt declLimit capsSnap)
      (hTy : ExprDenotes w.arena tyId cv.type)
      (hVal : ExprDenotes w.arena valId val)
      (hLiveTy : isScratchHandle tyId = false ∨ (w.arena.needsReset = false ∧ w.fvars.needsReset = false))
      (hLiveVal : isScratchHandle valId = false ∨ (w.arena.needsReset = false ∧ w.fvars.needsReset = false))
      (hAcc : FastAcceptOutcome (checkValTaskFast w declLimit capsSnap true tyId valId fuel).2)
      (hFresh : ((envAt declLimit).find? cv.name).isNone = true)
      (hNoRes : reservedBasisNames.contains cv.name = false)
      (hNoProj : cv.name.isProjFnShape = false)
      (hNodup : LevelParam.nodup cv.levelParams = true)
      (hTyLP : (zeta cv.type).allLevelParamsDefined cv.levelParams = true)
      (hTyRes : (zeta cv.type).constsResolve (envAt declLimit) = true)
      (hValLP : (zeta val).allLevelParamsDefined cv.levelParams = true)
      (hValRes : (zeta val).constsResolve (envAt declLimit) = true) :
      ConIxStep (envAt declLimit) (.thmDecl cv val)
        ⟨.thmInfo ⟨cv.name, cv.levelParams, zeta cv.type⟩ (zeta val) :: (envAt declLimit).consts⟩
  | opaqueFast {envAt : UInt32 → Env .anon} {w : ConIxWorker} {declLimit capsSnap : UInt32}
      {tyId valId : ExprId} {fuel : Nat}
      {cv : ConstantVal .anon} {val : Expr .anon}
      (hw : WorkerInv envAt w)
      (hcs : CapsSound w.arena.env envAt declLimit capsSnap)
      (hTy : ExprDenotes w.arena tyId cv.type)
      (hVal : ExprDenotes w.arena valId val)
      (hLiveTy : isScratchHandle tyId = false ∨ (w.arena.needsReset = false ∧ w.fvars.needsReset = false))
      (hLiveVal : isScratchHandle valId = false ∨ (w.arena.needsReset = false ∧ w.fvars.needsReset = false))
      (hAcc : FastAcceptOutcome (checkValTaskFast w declLimit capsSnap false tyId valId fuel).2)
      (hFresh : ((envAt declLimit).find? cv.name).isNone = true)
      (hNoRes : reservedBasisNames.contains cv.name = false)
      (hNoProj : cv.name.isProjFnShape = false)
      (hNodup : LevelParam.nodup cv.levelParams = true)
      (hTyLP : (zeta cv.type).allLevelParamsDefined cv.levelParams = true)
      (hTyRes : (zeta cv.type).constsResolve (envAt declLimit) = true)
      (hValLP : (zeta val).allLevelParamsDefined cv.levelParams = true)
      (hValRes : (zeta val).constsResolve (envAt declLimit) = true) :
      ConIxStep (envAt declLimit) (.opaqueDecl cv val)
        ⟨.axiomInfo ⟨cv.name, cv.levelParams, zeta cv.type⟩ :: (envAt declLimit).consts⟩
  | fallbackDefn {env : Env .anon} {ctx : FinalHEnv .anon} {declLimit : Nat}
      {cache : CheckCache .anon} {numLvls fuel : Nat} {tyH valH : HExpr .anon}
      {cv : ConstantVal .anon} {val tyA valA : Expr .anon} {hint : ReducibilityHint}
      (hfa : FinalHEnvAgree env ctx) (hag : HEnvAgree ctx declLimit env)
      (hwf : EnvWF env) (hrc : RecCtorsResolved env)
      (hnop : ctx.natOps = true → NatOpGuardInv env)
      (htyW : tyH.Wf) (hvalW : valH.Wf) (hc : cache.Ok env)
      (hLpEq : cv.levelParams = mkLvlParamList numLvls)
      (hTyEq : tyH.toExpr = cv.type) (hValEq : valH.toExpr = val)
      (hAcc : (checkValPairHExprNative ctx cache declLimit numLvls false tyH valH fuel).1 = fallbackAccept)
      (hPair : fallbackAnnotatedPair ctx cache declLimit numLvls tyH valH fuel = some (tyA, valA))
      (hFresh : (env.find? cv.name).isNone = true)
      (hNoRes : reservedBasisNames.contains cv.name = false)
      (hNoProj : cv.name.isProjFnShape = false)
      (hNatOp : natOpNames.contains cv.name = true →
        let env₂ : Env .anon := ⟨.defnInfo ⟨cv.name, cv.levelParams, tyA⟩ valA hint :: env.consts⟩
        natOpGuard env₂ cv.name = true ∧
        (natOpDeps cv.name).all (natOpStoredOk env₂) = true ∧
        NatEqsRunJ rulesJ env
          ((natOpEquations 0 cv.name).map fun eq =>
            (Expr.substConst0 cv.name valA eq.1, Expr.substConst0 cv.name valA eq.2)))
      (hDivMod : natDivModNames.contains cv.name = true →
        let env₂ : Env .anon := ⟨.defnInfo ⟨cv.name, cv.levelParams, tyA⟩ valA hint :: env.consts⟩
        DivModCertRunJ rulesJ env env₂ cv.name valA) :
      ConIxStep env (.defnDecl cv val hint)
        ⟨.defnInfo ⟨cv.name, cv.levelParams, tyA⟩ valA hint :: env.consts⟩
  | fallbackThm {env : Env .anon} {ctx : FinalHEnv .anon} {declLimit : Nat}
      {cache : CheckCache .anon} {numLvls fuel : Nat} {tyH valH : HExpr .anon}
      {cv : ConstantVal .anon} {val tyA valA : Expr .anon}
      (hfa : FinalHEnvAgree env ctx) (hag : HEnvAgree ctx declLimit env)
      (hwf : EnvWF env) (hrc : RecCtorsResolved env)
      (hnop : ctx.natOps = true → NatOpGuardInv env)
      (htyW : tyH.Wf) (hvalW : valH.Wf) (hc : cache.Ok env)
      (hLpEq : cv.levelParams = mkLvlParamList numLvls)
      (hTyEq : tyH.toExpr = cv.type) (hValEq : valH.toExpr = val)
      (hAcc : (checkValPairHExprNative ctx cache declLimit numLvls true tyH valH fuel).1 = fallbackAccept)
      (hPair : fallbackAnnotatedPair ctx cache declLimit numLvls tyH valH fuel = some (tyA, valA))
      (hFresh : (env.find? cv.name).isNone = true)
      (hNoRes : reservedBasisNames.contains cv.name = false)
      (hNoProj : cv.name.isProjFnShape = false) :
      ConIxStep env (.thmDecl cv val)
        ⟨.thmInfo ⟨cv.name, cv.levelParams, tyA⟩ valA :: env.consts⟩
  | fallbackOpaque {env : Env .anon} {ctx : FinalHEnv .anon} {declLimit : Nat}
      {cache : CheckCache .anon} {numLvls fuel : Nat} {tyH valH : HExpr .anon}
      {cv : ConstantVal .anon} {val tyA valA : Expr .anon}
      (hfa : FinalHEnvAgree env ctx) (hag : HEnvAgree ctx declLimit env)
      (hwf : EnvWF env) (hrc : RecCtorsResolved env)
      (hnop : ctx.natOps = true → NatOpGuardInv env)
      (htyW : tyH.Wf) (hvalW : valH.Wf) (hc : cache.Ok env)
      (hLpEq : cv.levelParams = mkLvlParamList numLvls)
      (hTyEq : tyH.toExpr = cv.type) (hValEq : valH.toExpr = val)
      (hAcc : (checkValPairHExprNative ctx cache declLimit numLvls false tyH valH fuel).1 = fallbackAccept)
      (hPair : fallbackAnnotatedPair ctx cache declLimit numLvls tyH valH fuel = some (tyA, valA))
      (hFresh : (env.find? cv.name).isNone = true)
      (hNoRes : reservedBasisNames.contains cv.name = false)
      (hNoProj : cv.name.isProjFnShape = false) :
      ConIxStep env (.opaqueDecl cv val)
        ⟨.axiomInfo ⟨cv.name, cv.levelParams, tyA⟩ :: env.consts⟩
  | seqNative {ev : Evidences .anon} {st : CachedCheckState .anon} {d : Declaration .anon}
      {fuel : Nat}
      (hinv : FinalHEnvInv st.ctx)
      (hbd : ∀ k p, st.ctx.findSlot? k = some p → p.1.toNat ≤ st.limit)
      (hlen : st.ctx.table.len.toNat ≤ st.limit)
      (hag : HEnvAgree st.ctx st.limit st.env)
      (htrie : st.indTrie = mkTrieOfEnv st.env)
      (hcaps : FinalHCapsMatch st.ctx st.env)
      (hrc : RecCtorsResolved st.env)
      (hc : st.cache.Ok st.env) (hlc : st.lc.Sound) (huc : st.uc.Sound)
      (hOk : (checkDeclSeqNativeFallback ev st d fuel).1 = true) :
      ConIxStep st.env d (checkDeclSeqNativeFallback ev st d fuel).2.env
  | rulesUniform {env env₂ : Env .anon} {d : Declaration .anon} :
      DeclRunJ rulesJ (DeclUniformRunJ rulesJ Ix.Kernel.Rules.Red env) env d env₂ →
      ConIxStep env d env₂

/-- Full declaration stream accepted by `ConIx` (combining `ConIx-KHM` fast path,
accept-only per-decl `IxCK.Native` fallback, and synchronous Phase-A `checkDeclSeqNativeFallback`). -/
inductive ConIxDeclsRun : Env .anon → List (Declaration .anon) → Env .anon → Prop where
  | nil {env : Env .anon} : ConIxDeclsRun env [] env
  | cons {env env₁ env₂ : Env .anon} {d : Declaration .anon} {ds : List (Declaration .anon)} :
      ConIxStep env d env₁ →
      ConIxDeclsRun env₁ ds env₂ →
      ConIxDeclsRun env (d :: ds) env₂

/-! ## Section 5: Pass-4 `P0-1` & `P1-3` Machine-Checked Front-Door & Soundness Invariants -/

/-- **Pass-4 `P1-3` Theorem (`.ixe` v6 Phase A):**
Whenever `readUnivToEnv` decodes a universe parameter (`r.flag = 3`) and succeeds (`ok = true`),
its parameter index is strictly bounded by `numLvls` (`r.val < numLvls ∧ r.val < 65536`)! -/
theorem readUnivToEnv_param_lt {bs : Array UInt8} {endPos numLvls fuel pos : Nat}
    {lvls lvls' : EnvLevelSoA} {pos' : Nat} {u : LevelId}
    (hFlag : (bsReadTagN2 bs endPos pos).flag = (3 : UInt8))
    (hOk : readUnivToEnv bs endPos numLvls (fuel + 1) pos lvls = (true, pos', lvls', u)) :
    (bsReadTagN2 bs endPos pos).val < numLvls ∧ (bsReadTagN2 bs endPos pos).val < 65536 := by
  unfold readUnivToEnv at hOk
  generalize hR : bsReadTagN2 bs endPos pos = r at hFlag hOk ⊢
  rcases r with ⟨ok, flag, val, pos1⟩
  dsimp only at hFlag hOk ⊢
  subst hFlag
  cases ok with
  | false => cases hOk
  | true =>
    cases hBd : (Nat.ble 65536 val || !Nat.blt val numLvls) with
    | true =>
      have hFalse : (if (Nat.ble 65536 val || !Nat.blt val numLvls) = true then
          (false, pos1, lvls, (0 : UInt32))
        else let p := lvls.mkParam (UInt32.ofNat val); (!isSentinel32 p.2, pos1, p.1, p.2)) =
          (true, pos', lvls', u) := hOk
      rw [hBd] at hFalse; cases hFalse
    | false =>
      obtain ⟨h65, hNl⟩ := Bool.or_eq_false_iff.mp hBd
      have hLtNl : val < numLvls := by
        cases hb : Nat.blt val numLvls with
        | true => exact natBle_true_le (by simpa [Nat.blt] using hb)
        | false => rw [hb] at hNl; exact Bool.noConfusion hNl
      have hLt65 : val < 65536 := by
        have hNotGe : ¬ (65536 ≤ val) := by
          intro hge
          have : Nat.ble 65536 val = true := Nat.ble_eq_true_of_le hge
          rw [this] at h65; exact Bool.noConfusion h65
        omega
      exact ⟨hLtNl, hLt65⟩

/-- **Pass-4 `P1-3` Theorem (`.ixe` v6 Phase B):**
Whenever `readUnivToScratch` decodes a universe parameter (`r.flag = 3`) and succeeds (`ok = true`),
its parameter index is strictly bounded by `numLvls` (`r.val < numLvls ∧ r.val < 65536`)! -/
theorem readUnivToScratch_param_lt {bs : Array UInt8} {endPos numLvls fuel pos : Nat}
    {epoch : UInt32} {a a' : ConIxArena} {pos' : Nat} {u : LevelId}
    (hFlag : (bsReadTagN2 bs endPos pos).flag = (3 : UInt8))
    (hOk : readUnivToScratch bs endPos numLvls epoch (fuel + 1) pos a = (true, pos', a', u)) :
    (bsReadTagN2 bs endPos pos).val < numLvls ∧ (bsReadTagN2 bs endPos pos).val < 65536 := by
  unfold readUnivToScratch at hOk
  generalize hR : bsReadTagN2 bs endPos pos = r at hFlag hOk ⊢
  rcases r with ⟨ok, flag, val, pos1⟩
  dsimp only at hFlag hOk ⊢
  subst hFlag
  cases ok with
  | false => cases hOk
  | true =>
    cases hBd : (Nat.ble 65536 val || !Nat.blt val numLvls) with
    | true =>
      have hFalse : (if (Nat.ble 65536 val || !Nat.blt val numLvls) = true then
          (false, pos1, a, (0 : UInt32))
        else let p := a.mkLvlParam (UInt32.ofNat val) epoch; (!isSentinel32 p.2, pos1, p.1, p.2)) =
          (true, pos', a', u) := hOk
      rw [hBd] at hFalse; cases hFalse
    | false =>
      obtain ⟨h65, hNl⟩ := Bool.or_eq_false_iff.mp hBd
      have hLtNl : val < numLvls := by
        cases hb : Nat.blt val numLvls with
        | true => exact natBle_true_le (by simpa [Nat.blt] using hb)
        | false => rw [hb] at hNl; exact Bool.noConfusion hNl
      have hLt65 : val < 65536 := by
        have hNotGe : ¬ (65536 ≤ val) := by
          intro hge
          have : Nat.ble 65536 val = true := Nat.ble_eq_true_of_le hge
          rw [this] at h65; exact Bool.noConfusion h65
        omega
      exact ⟨hLtNl, hLt65⟩

/-- **Pass-4 `P0-1` Theorem (`.olean`):**
`processOleanSingleCI` NEVER accepts standalone `Induct` (`5`), `Ctor` (`6`), or `Rec` (`7`)
records — all inductive blocks MUST pass synchronous verified `processOleanIndBlock` /
`certifyParsedIndBlock` (`IxCK.Kernel.Checker.Native`)! -/
theorem processOleanSingleCI_rejects_ind_ctor_rec (bs : Array UInt8) (rs : OleanRegionSet)
    (ci : OleanParsedCI) (st : ExportLoadState)
    (hTag : ci.tag = 5 ∨ ci.tag = 6 ∨ ci.tag = 7) :
    (processOleanSingleCI bs rs ci st).status = arenaReject := by
  rcases ci with ⟨tag, valPtr, nmSlot, lpSlots, tyPtr, allHeadSlot⟩
  dsimp only at hTag
  rcases hTag with rfl | rfl | rfl <;> rfl

private theorem ite_some_none_eq_some {α : Type} {c : Bool} {r : Option α} {x : α}
    (h : (if c = true then r else none) = some x) : c = true ∧ r = some x := by
  cases c with
  | false => cases h
  | true => exact ⟨rfl, h⟩

theorem parseOneOleanCI_lps_nodup {bs : Array UInt8} {rs : OleanRegionSet} {cp : UInt64}
    {nt nt' : ExportNameTable} {seen seen' : Ix.Kernel.KeyTrie .anon UInt32} {accSize : Nat}
    {item : OleanParsedCI}
    (h : parseOneOleanCI bs rs cp nt seen accSize = some (nt', seen', item)) :
    u32ArrNodupLoop item.lpSlots item.lpSlots.size 0 = true := by
  unfold parseOneOleanCI at h
  cases hBase : parseOneOleanCIBase bs rs cp nt seen accSize with
  | none => rw [hBase] at h; cases h
  | some res =>
    rw [hBase] at h
    rcases res with ⟨nt1, seen1, it⟩
    obtain ⟨hNd, hEq⟩ := ite_some_none_eq_some h
    cases hEq
    exact hNd

/-- **Pass-4 `P1-3` Theorem (`.olean` `levelParams.Nodup`):**
Every `OleanParsedCI` accepted by `parseOleanModuleCIsLoop` satisfies `u32ArrNodupLoop ci.lpSlots ci.lpSlots.size 0 = true`! -/
theorem parseOleanModuleCIsLoop_lps_nodup (bs : Array UInt8) (rs : OleanRegionSet)
    (ciPtrs : Array UInt64) :
    ∀ (rem i : Nat) (nt nt' : ExportNameTable) (seen seen' : Ix.Kernel.KeyTrie .anon UInt32)
      (acc out : Array OleanParsedCI),
      (∀ (j : Nat) (hj : j < acc.size),
        u32ArrNodupLoop acc[j].lpSlots acc[j].lpSlots.size 0 = true) →
      parseOleanModuleCIsLoop bs rs ciPtrs rem i nt seen acc = (arenaAccept, nt', seen', out) →
      ∀ (j : Nat) (hj : j < out.size),
        u32ArrNodupLoop out[j].lpSlots out[j].lpSlots.size 0 = true
  | 0, _, _, _, _, _, acc, out, hInv, h => by
    cases h; exact hInv
  | rem + 1, i, nt, nt', seen, seen', acc, out, hInv, h => by
    unfold parseOleanModuleCIsLoop at h
    cases hDone : Nat.ble ciPtrs.size i with
    | true =>
      simp only [hDone, ↓reduceIte] at h; cases h; exact hInv
    | false =>
      simp only [hDone, Bool.false_eq_true, ↓reduceIte] at h
      cases hOne : parseOneOleanCI bs rs (ciPtrs.getD i 0) nt seen acc.size with
      | none =>
        rw [hOne] at h; cases h
      | some res =>
        rw [hOne] at h
        rcases res with ⟨nt1, seen1, item⟩
        have hNd := parseOneOleanCI_lps_nodup hOne
        have hInv' : ∀ (j : Nat) (hj : j < (acc.push item).size),
            u32ArrNodupLoop (acc.push item)[j].lpSlots (acc.push item)[j].lpSlots.size 0 = true := by
          intro j hj
          rw [Array.size_push] at hj
          by_cases hlt : j < acc.size
          · rw [Array.getElem_push_lt hlt]; exact hInv j hlt
          · have hEq : j = acc.size := by omega
            subst hEq; rw [Array.getElem_push_eq]; exact hNd
        exact parseOleanModuleCIsLoop_lps_nodup bs rs ciPtrs rem (i + 1) nt1 nt' seen1 seen'
          (acc.push item) out hInv' h

end Ix.ConIx.Verify
